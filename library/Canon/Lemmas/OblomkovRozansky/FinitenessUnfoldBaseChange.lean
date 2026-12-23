/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldPullback
import Canon.Lemmas.OblomkovRozansky.PushInvariants

/-!
# Base change for the push-forward along maps of copies

In a square of two projections and two maps of copies, which may change the strongly acting group,
with an identification of the fibres, pulling back the derived quotient of a factorization is the
derived quotient of its pullback.  The lifts of constants needed for the pullbacks are asked to be
fixed by the images of the root subgroups in the strongly acting group, as for any pullback.

## Main definitions

* `MatrixFactorization.BorelSpace.CopyBaseChange`: such a square.
* `MatrixFactorization.BorelSpace.CopyBaseChange.constantIso`: base change.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ m : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)}

namespace BorelSpace

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)

/-- A form of degree zero, flattened, is the sum of its components on the monomials of the
forgotten copy. -/
theorem flattenFibre_single_empty (f : S.Point → P.fibreModule ρ) :
    P.flattenFibre ρ (Forms.single ∅ f) = ∑ V : Finset (Root n 1),
      Forms.single (V.map (Root.inner P.copy)) fun z => (f (P.equiv z).1).1 V (P.equiv z).2 := by
  funext A z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = A := ⟨_, _, Root.join_parts P.copy A⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  rw [P.flatten_apply_join, Finset.sum_apply, Finset.sum_apply]
  have hV : V.map (Root.inner P.copy) = Root.join P.copy (∅ : Finset (Root n ℓ)) V := by
    simp [Root.join]
  by_cases hU : U = ∅
  · subst hU
    rw [Root.joinSign_empty, one_smul, Forms.single_apply_self, Finset.sum_eq_single V,
      hV, Forms.single_apply_self, Equiv.apply_symm_apply]
    · intro V' _ hne
      rw [Forms.single_apply_ne, Pi.zero_apply]
      intro h
      rw [← hV] at h
      exact hne (Finset.map_injective _ h).symm
    · exact fun h => absurd (Finset.mem_univ V) h
  · rw [Forms.single_apply_ne hU, Finset.sum_eq_zero fun V' _ => ?_]
    · simp
    rw [Forms.single_apply_ne, Pi.zero_apply]
    intro h
    refine hU ?_
    simpa using congrArg (Root.outerPart P.copy) (h.trans (by simp [Root.join] :
      V'.map (Root.inner P.copy) = Root.join P.copy (∅ : Finset (Root n ℓ)) V'))

end Projection

variable {T' : BorelSpace G' R₀' n (m + 1)} {T : BorelSpace G' R₀' n m}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}

/-- A square of two projections and two maps of copies with one fibre. -/
structure CopyBaseChange (Q : Projection T' T) (P : Projection S' S) where
  /-- The map of the targets. -/
  base : CopyMap T S
  /-- The map of the sources. -/
  total : CopyMap T' S'
  /-- The identification of the fibres. -/
  fibreMap : Q.fibre.Point ≃ P.fibre.Point
  equiv_total : ∀ z, P.equiv (total.toFun z) =
    (base.toFun (Q.equiv z).1, fibreMap (Q.equiv z).2)
  copies_outer : ∀ k, total.copies (P.copy.succAbove k) = Q.copy.succAbove (base.copies k)
  copies_inner : total.copies P.copy = Q.copy
  groupPart_restrict : ∀ h, total.groupPart h =
    base.groupPart (restrictHom G' n (Fin.succAboveOrderEmb Q.copy) h)
  fibre_smul : ∀ h y, fibreMap (h • y) = total.groupHom h • fibreMap y
  fibre_ring : ∀ a, a ∈ P.fibre.ring ↔ (fun y => a (fibreMap y)) ∈ Q.fibre.ring

namespace CopyBaseChange

variable {Q : Projection T' T} {P : Projection S' S} (c : CopyBaseChange Q P)

theorem groupHom_extendHom (h : EquivGroup G' n m) :
    c.total.groupHom (extendHom G' n Q.copy h) = extendHom G n P.copy (c.base.groupHom h) := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl)
  · show c.total.groupPart _ = c.base.groupPart h
    rw [c.groupPart_restrict, restrictHom_extendHom]
  · cases j using Fin.succAboveCases P.copy with
    | x => simp [CopyMap.groupHom, extendHom, c.copies_inner]
    | p j => simp [CopyMap.groupHom, extendHom, c.copies_outer]

theorem groupHom_copyTorus (d : Fin n → ℂˣ) :
    c.total.groupHom (strongIncl G' n (m + 1) (copyTorus G' Q.copy d)) =
      strongIncl G n (ℓ + 1) (copyTorus G P.copy d) := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl)
  · show c.total.groupPart _ = 1
    rw [c.groupPart_restrict, restrictHom_copyTorus, map_one]
  · cases j using Fin.succAboveCases P.copy with
    | x => simp [CopyMap.groupHom, strongIncl, copyTorus, c.copies_inner]
    | p j => simp [CopyMap.groupHom, strongIncl, copyTorus, c.copies_outer]

theorem monomialWeight_inner (V : Finset (Root n 1)) (d : Fin n → ℂˣ) :
    monomialWeight G' (V.map (Root.inner Q.copy)) (copyTorus G' Q.copy d) =
      monomialWeight G (V.map (Root.inner P.copy)) (copyTorus G P.copy d) := by
  simp only [monomialWeight, MonoidHom.finsetProd_apply, Finset.prod_map]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [rootWeight, copyTorus, Root.mapCopy, innerCopy]

theorem fibre_smul_inv (h : EquivGroup G' n (m + 1)) (y : Q.fibre.Point) :
    c.fibreMap (h⁻¹ • y) = (c.total.groupHom h)⁻¹ • c.fibreMap y := by
  rw [c.fibre_smul, map_inv]

theorem symm_smul_inv (h : EquivGroup G' n (m + 1)) (y : P.fibre.Point) :
    c.fibreMap.symm ((c.total.groupHom h)⁻¹ • y) = h⁻¹ • c.fibreMap.symm y := by
  rw [Equiv.symm_apply_eq, c.fibre_smul_inv, Equiv.apply_symm_apply]

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)

/-- The identification of the invariant forms on the two fibres. -/
def fibreEquiv : P.fibreModule ρ ≃ₗ[ℂ] Q.fibreModule (c.total.pullRep ρ) where
  toFun w := ⟨fun V y => w.1 V (c.fibreMap y),
    fun V => comp_mem_regularMaps c.fibreMap (fun a ha => (c.fibre_ring a).1 ha) (w.2.1 V),
    fun d => funext fun V => funext fun y => by
      have h := congrFun (congrFun (w.2.2 d) V) (c.fibreMap y)
      simp only [Projection.torusAction] at h ⊢
      rw [monomialWeight_inner (Q := Q) (P := P), MonoidHom.comp_apply, c.fibre_smul_inv,
        c.groupHom_copyTorus, h]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun V y => w.1 V (c.fibreMap.symm y),
    fun V => comp_mem_regularMaps c.fibreMap.symm
      (fun a ha => (c.fibre_ring _).2 (by simpa using ha)) (w.2.1 V),
    fun d => funext fun V => funext fun y => by
      have h := congrFun (congrFun (w.2.2 d) V) (c.fibreMap.symm y)
      simp only [Projection.torusAction, MonoidHom.comp_apply] at h ⊢
      rw [monomialWeight_inner (Q := Q) (P := P), ← c.symm_smul_inv, c.groupHom_copyTorus] at h
      exact h⟩
  left_inv w := Subtype.ext (funext fun V => funext fun y => by simp)
  right_inv w := Subtype.ext (funext fun V => funext fun y => by simp)

@[simp] theorem fibreEquiv_apply (w : P.fibreModule ρ) (V : Finset (Root n 1))
    (y : Q.fibre.Point) : (c.fibreEquiv ρ w).1 V y = w.1 V (c.fibreMap y) :=
  rfl

/-- The identification on values commutes with multiplication by scalar forms. -/
theorem fibreEquiv_scalarMul (α : Finset (Root n m) → T.Point → ℂ)
    (b : Finset (Root n m) → T.Point → P.fibreModule ρ) :
    (fun U x => c.fibreEquiv ρ (Forms.scalarMul α b U x)) =
      Forms.scalarMul α fun U x => c.fibreEquiv ρ (b U x) := by
  funext U x
  simp only [Forms.scalarMul, Forms.mul, map_sum, map_smul, Forms.id_pow, LinearMap.lsmul_apply]

/-- A monomial of the forgotten copy carried to the source. -/
theorem pull_single_inner {V : Finset (Root n 1)} (g : S'.Point → W) :
    c.total.pull (Forms.single (V.map (Root.inner P.copy)) g) =
      Forms.single (V.map (Root.inner Q.copy)) fun z => g (c.total.toFun z) := by
  have e := Root.mapCopy_strictMono (n := n) (innerCopy P.copy)
  have e' := Root.mapCopy_strictMono (n := n) (innerCopy Q.copy)
  rw [show Forms.single (V.map (Root.inner P.copy)) g =
      Forms.comap (Root.inner P.copy) id (Forms.single V g) by rw [Forms.comap_single]; rfl,
    Forms.comap_eq_reindex _ _ e, CopyMap.pull, Forms.reindex_reindex,
    show c.total.rootMap ∘ Root.inner P.copy = Root.inner Q.copy from funext fun b =>
      Root.ext' c.copies_inner rfl rfl,
    ← Forms.comap_eq_reindex _ _ e', Forms.comap_single]
  rfl

/-- Flattening commutes with carrying forms to the source. -/
theorem flattenFibre_pull (a : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    Q.flattenFibre (c.total.pullRep ρ) (fun U x => c.fibreEquiv ρ (c.base.pull a U x)) =
      c.total.pull (P.flattenFibre ρ a) := by
  classical
  refine Forms.eq_of_single
    (fun a => Q.flattenFibre (c.total.pullRep ρ) fun U x => c.fibreEquiv ρ (c.base.pull a U x))
    (fun a => c.total.pull (P.flattenFibre ρ a))
    (fun a b => ?_) (fun a b => by rw [P.flattenFibre_add, map_add]) (fun A f => ?_) a
  · rw [← Q.flattenFibre_add]
    congr 1
    funext U x
    simp
  have hpt : (P.toMorphism.toFun ∘ c.total.toFun) = c.base.toFun ∘ Q.toMorphism.toFun := by
    funext z
    exact congrArg Prod.fst (c.equiv_total z)
  have hroot : c.total.rootMap ∘ Root.mapCopy P.toMorphism.copies =
      Root.mapCopy Q.toMorphism.copies ∘ c.base.rootMap :=
    funext fun b => Root.ext' (c.copies_outer b.copy) rfl rfl
  have hs : Forms.single A f =
      Forms.scalarMul (Forms.single A fun _ => (1 : ℂ)) (Forms.single ∅ f) := by
    rw [Forms.scalarMul, Forms.mul_single, if_pos (Finset.disjoint_empty_right A),
      Finset.union_empty]
    congr 1
    funext z
    simp
  rw [hs, P.flattenFibre_scalarMul, Forms.scalarMul, Forms.scalarMul, CopyMap.pull, CopyMap.pull,
    Forms.reindex_mul, Forms.reindex_mul]
  refine (congrArg (Q.flattenFibre (c.total.pullRep ρ)) (c.fibreEquiv_scalarMul ρ _ _)).trans ?_
  rw [Q.flattenFibre_scalarMul, Morphism.comap, Morphism.comap,
    Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono _),
    Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono _), Forms.reindex_reindex,
    Forms.reindex_reindex, hroot, hpt]
  congr 1
  rw [Forms.reindex_single_empty,
    show (fun U x => c.fibreEquiv ρ ((Forms.single (∅ : Finset (Root n m))
        fun x => f (c.base.toFun x)) U x)) =
      Forms.single ∅ fun x => c.fibreEquiv ρ (f (c.base.toFun x)) from funext fun U => funext
        fun x => by
          by_cases hU : U = ∅
          · subst hU; simp [Forms.single_apply_self]
          · simp [Forms.single_apply_ne hU],
    Q.flattenFibre_single_empty, P.flattenFibre_single_empty, map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  refine Eq.trans ?_ (c.pull_single_inner _).symm
  congr 1
  funext z
  rw [c.equiv_total]
  rfl

variable {F : S.Point → ℂ} (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))

theorem potential_total (z : T'.Point) :
    F (P.toMorphism.toFun (c.total.toFun z)) = F (c.base.toFun (Q.toMorphism.toFun z)) := by
  show F (P.equiv (c.total.toFun z)).1 = F (c.base.toFun (Q.equiv z).1)
  rw [c.equiv_total]

variable
  (hbase : ∀ w, ∃ f ∈ regularMaps S.ring (P.pushObj X).carrier,
    (∀ r t, S.mapRep (P.pushObj X).rep (c.base.rootPart r t) f = f) ∧
      ∀ z, f (c.base.toFun z) = w)
  (htotal : ∀ w, ∃ f ∈ regularMaps S'.ring X.carrier,
    (∀ r t, S'.mapRep X.rep (c.total.rootPart r t) f = f) ∧ ∀ z, f (c.total.toFun z) = w)

/-- The pullback of a pushed factorization along the base. -/
abbrev basePullback : MixedFactorization T fun x => F (c.base.toFun x) :=
  c.base.pullbackObj (P.pushObj X) hbase

/-- The pullback to the source, over the potential that the projection pulls back. -/
abbrev totalPullback :
    MixedFactorization T' fun z => (fun x => F (c.base.toFun x)) (Q.toMorphism.toFun z) :=
  EquivariantFactorization.ofPotentialEqObj c.potential_total (c.total.pullbackObj X htotal)

include hbase in
theorem map_total_fibreEquiv (w : P.fibreModule X.rep) :
    Q.flattenFibre (c.total.pullRep X.rep) (fun U x => c.fibreEquiv X.rep
        ((c.basePullback X hbase).total (Forms.single ∅ fun _ => w) U x)) =
      T'.totalOp (c.total.pullRep X.rep) X.sign (c.total.pull X.diff)
        (Q.flattenFibre (c.total.pullRep X.rep)
          (Forms.single ∅ fun _ => c.fibreEquiv X.rep w)) := by
  obtain ⟨f, hf, hG, hw⟩ := hbase w
  let M : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep := Forms.single ∅ f
  have hM : M ∈ S.cochains (P.fibreModule X.rep) := single_mem_cochains _ hf
  have hfixM : c.base.IsRootFixed (P.pushObj X).rep M := c.base.isRootFixed_single hG
  have hpullM : c.base.pull M = Forms.single ∅ fun _ => w := by
    show c.base.pull (Forms.single ∅ f) = _
    rw [CopyMap.pull, Forms.reindex_single_empty]
    congr 1
    exact funext hw
  have hinc : ∀ g : G, strongIncl G n (ℓ + 1) ((g, 1, 1) : StrongGroup G n (ℓ + 1)) = (g, 1, 1) :=
    fun g => Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  have hfix' : c.total.IsRootFixed X.rep (P.flattenFibre X.rep M) := by
    intro r t U
    set g := c.total.groupPart (rootSubgroup r t) with hgdef
    have hg : S.mapRep (P.pushObj X).rep (g, 1, 1) f = f := by
      rw [hgdef, c.groupPart_restrict]
      by_cases h : r.copy ∈ Set.range (Fin.succAboveOrderEmb Q.copy)
      · obtain ⟨j, hj⟩ := h
        rw [show r = Root.mapCopy (Fin.succAboveOrderEmb Q.copy) (r.moveTo j) from
          Root.ext' hj.symm rfl rfl, restrictHom_rootSubgroup_map]
        exact hG _ t
      · rw [restrictHom_rootSubgroup_of_notMem _ h, map_one,
          show ((1, 1, 1) : EquivGroup G n ℓ) = 1 from rfl, map_one]
        rfl
    have hMg : S.formRep (P.fibreRep X.rep) (g, 1, 1) M = M := by
      funext V
      have h1 : monomialWeight G V ((g, 1, 1) : StrongGroup G n ℓ) = 1 := by
        simp [monomialWeight, rootWeight]
      have h2 : strongIncl G n ℓ ((g, 1, 1) : StrongGroup G n ℓ) = (g, 1, 1) :=
        Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
      simp only [formRep, h1, h2, Units.val_one, one_smul]
      show S.mapRep (P.pushObj X).rep (g, 1, 1) (Forms.single ∅ f V) = Forms.single ∅ f V
      by_cases hV : V = ∅
      · subst hV; rw [Forms.single_apply_self]; exact hg
      · rw [Forms.single_apply_ne hV]; exact map_zero _
    have h := congrFun (P.formRep_flattenFibre X.rep ((g, 1, 1) : StrongGroup G n ℓ) M) U
    rw [hMg, show extendStrong G n P.copy ((g, 1, 1) : StrongGroup G n ℓ) = (g, 1, 1) from
      Prod.ext rfl (Prod.ext (funext fun j => by
        cases j using Fin.succAboveCases P.copy <;> simp [extendStrong]) rfl)] at h
    have h1 : monomialWeight G U ((g, 1, 1) : StrongGroup G n (ℓ + 1)) = 1 := by
      simp [monomialWeight, rootWeight]
    simpa only [formRep, h1, hinc, Units.val_one, one_smul] using h
  have hsingle : Forms.single ∅ (fun _ => c.fibreEquiv X.rep w) =
      fun U x => c.fibreEquiv X.rep (c.base.pull M U x) := by
    rw [hpullM]
    funext U x
    by_cases hU : U = ∅
    · subst hU; simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne hU]
  have hb : (c.basePullback X hbase).total (c.base.pull M) =
      c.base.pull ((P.pushObj X).total M) :=
    c.base.totalOp_pull (P.pushObj X) (c.base.isRationalRep_pullRep (P.pushObj X).rational)
      (fun _ _ _ => rfl) rfl hM hfixM
  refine (congrArg (fun N => Q.flattenFibre (c.total.pullRep X.rep) fun U x =>
    c.fibreEquiv X.rep ((c.basePullback X hbase).total N U x)) hpullM.symm).trans ?_
  refine (congrArg (fun N => Q.flattenFibre (c.total.pullRep X.rep) fun U x =>
    c.fibreEquiv X.rep (N U x)) hb).trans ?_
  refine (c.flattenFibre_pull X.rep _).trans ?_
  rw [hsingle, c.flattenFibre_pull,
    c.total.totalOp_pull X (c.total.isRationalRep_pullRep X.rational) (fun _ _ _ => rfl) rfl
      (P.flatten_mem_cochains X.rep hM) hfix']
  exact congrArg c.total.pull (P.flatten_total X hM)

/-- **Base change.** -/
def constantIso : ConstantIso (c.basePullback X hbase)
    (Q.pushObj (F := fun x => F (c.base.toFun x)) (c.totalPullback X htotal)) where
  toEquiv := c.fibreEquiv X.rep
  isConstant :=
    { map_rep := fun h (w : P.fibreModule X.rep) => Subtype.ext (funext fun V => funext fun y => by
        show P.rawRep X.rep (c.base.groupHom h) w.1 V (c.fibreMap y) =
          Q.rawRep (c.total.pullRep X.rep) h (c.fibreEquiv X.rep w).1 V y
        rw [Projection.rawRep_apply, Projection.rawRep_apply, fibreEquiv_apply,
          MonoidHom.comp_apply, c.fibre_smul_inv, c.groupHom_extendHom]
        rfl)
      map_sign := fun (w : P.fibreModule X.rep) => Subtype.ext (funext fun V => funext fun y => rfl)
      map_total := fun (w : P.fibreModule X.rep) U x =>
        (congrFun (congrFun (Q.flattenFibre_injective (c.total.pullRep X.rep)
            ((c.map_total_fibreEquiv X hbase w).trans
              (Q.flatten_total (F := fun x => F (c.base.toFun x)) (c.totalPullback X htotal)
                (const_mem_cochains _)).symm)) U) x :) }

end CopyBaseChange

end BorelSpace

end MatrixFactorization
