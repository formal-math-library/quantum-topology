/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantMap
import Canon.Lemmas.OblomkovRozansky.PushInvariants

/-!
# Base change for the push-forward of equivariant factorizations

For a square of two projections and two maps of spaces with the same fibre, pulling back the
derived quotient of a factorization is the derived quotient of its pullback.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.BorelSpace.BaseChange.isConstantMap_fibreEquiv`: base change.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ m : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {T' : BorelSpace G R₀ n (m + 1)} {T : BorelSpace G R₀ n m}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}

/-- A Cartesian square of two projections. -/
structure BaseChange (Q : Projection T' T) (P : Projection S' S) where
  /-- The map of the targets. -/
  base : Morphism T S
  /-- The map of the sources. -/
  total : Morphism T' S'
  /-- The identification of the fibres. -/
  fibreMap : Q.fibre.Point ≃ P.fibre.Point
  equiv_total : ∀ z, P.equiv (total.toFun z) =
    (base.toFun (Q.equiv z).1, fibreMap (Q.equiv z).2)
  copies_outer : ∀ k, total.copies (P.copy.succAbove k) = Q.copy.succAbove (base.copies k)
  copies_inner : total.copies P.copy = Q.copy
  fibre_smul : ∀ h y, fibreMap (h • y) = restrictHom G n total.copies h • fibreMap y
  fibre_ring : ∀ a, a ∈ P.fibre.ring ↔ (fun y => a (fibreMap y)) ∈ Q.fibre.ring

namespace BaseChange

variable {Q : Projection T' T} {P : Projection S' S} (c : BaseChange Q P)

theorem restrictHom_extendHom (h : EquivGroup G n m) :
    restrictHom G n c.total.copies (extendHom G n Q.copy h) =
      extendHom G n P.copy (restrictHom G n c.base.copies h) := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  cases j using Fin.succAboveCases P.copy with
  | x => simp [extendHom, c.copies_inner]
  | p j => simp [extendHom, c.copies_outer]

theorem restrictStrong_copyTorus (d : Fin n → ℂˣ) :
    restrictStrong G n c.total.copies (copyTorus G Q.copy d) = copyTorus G P.copy d := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  cases j using Fin.succAboveCases P.copy with
  | x => simp [restrictStrong, copyTorus, c.copies_inner]
  | p j => simp [restrictStrong, copyTorus, c.copies_outer]

theorem map_inner (V : Finset (Root n 1)) :
    (V.map (Root.inner P.copy)).map (Root.mapCopy c.total.copies) = V.map (Root.inner Q.copy) := by
  rw [Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun b => Root.ext c.copies_inner rfl rfl

theorem map_join (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    (Root.join P.copy U V).map (Root.mapCopy c.total.copies) =
      Root.join Q.copy (U.map (Root.mapCopy c.base.copies)) V := by
  rw [Root.join, Finset.map_union, c.map_inner, Root.join, Finset.map_map, Finset.map_map]
  congr 2
  exact Function.Embedding.ext fun a => Root.ext (c.copies_outer a.copy) rfl rfl

include c in
theorem monomialWeight_inner (V : Finset (Root n 1)) (d : Fin n → ℂˣ) :
    monomialWeight G (V.map (Root.inner Q.copy)) (copyTorus G Q.copy d) =
      monomialWeight G (V.map (Root.inner P.copy)) (copyTorus G P.copy d) := by
  rw [← c.map_inner, monomialWeight_map, c.restrictStrong_copyTorus]

theorem fibre_smul_inv (h : EquivGroup G n (m + 1)) (y : Q.fibre.Point) :
    c.fibreMap (h⁻¹ • y) = (restrictHom G n c.total.copies h)⁻¹ • c.fibreMap y := by
  rw [c.fibre_smul, map_inv]

theorem symm_smul_inv (h : EquivGroup G n (m + 1)) (y : P.fibre.Point) :
    c.fibreMap.symm ((restrictHom G n c.total.copies h)⁻¹ • y) = h⁻¹ • c.fibreMap.symm y := by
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
      rw [c.monomialWeight_inner, MonoidHom.comp_apply, c.fibre_smul_inv, restrictHom_strongIncl,
        c.restrictStrong_copyTorus, h]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun V y => w.1 V (c.fibreMap.symm y),
    fun V => comp_mem_regularMaps c.fibreMap.symm
      (fun a ha => (c.fibre_ring _).2 (by simpa using ha)) (w.2.1 V),
    fun d => funext fun V => funext fun y => by
      have h := congrFun (congrFun (w.2.2 d) V) (c.fibreMap.symm y)
      simp only [Projection.torusAction, MonoidHom.comp_apply] at h ⊢
      rw [c.monomialWeight_inner, ← c.symm_smul_inv, restrictHom_strongIncl,
        c.restrictStrong_copyTorus] at h
      exact h⟩
  left_inv w := Subtype.ext (funext fun V => funext fun y => by simp)
  right_inv w := Subtype.ext (funext fun V => funext fun y => by simp)

@[simp] theorem fibreEquiv_apply (w : P.fibreModule ρ) (V : Finset (Root n 1))
    (y : Q.fibre.Point) : (c.fibreEquiv ρ w).1 V y = w.1 V (c.fibreMap y) :=
  rfl

/-- Flattening commutes with pulling back. -/
theorem flattenFibre_comap (a : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    Q.flattenFibre (c.total.pullRep ρ) (fun U x => c.fibreEquiv ρ (c.base.comap a U x)) =
      c.total.comap (P.flattenFibre ρ a) := by
  classical
  funext A z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join Q.copy U V = A := ⟨_, _, Root.join_parts Q.copy A⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := Q.equiv.symm.surjective z
  rw [Q.flatten_apply_join, fibreEquiv_apply]
  by_cases h : ∃ U₀ : Finset (Root n ℓ), U = U₀.map (Root.mapCopy c.base.copies)
  · obtain ⟨U₀, rfl⟩ := h
    rw [← c.map_join, Morphism.comap, Forms.comap_apply_map, Morphism.comap, Forms.comap_apply_map]
    show _ = P.flattenFibre ρ a (Root.join P.copy U₀ V) (c.total.toFun (Q.equiv.symm (x, y)))
    have hz : c.total.toFun (Q.equiv.symm (x, y)) =
        P.equiv.symm (c.base.toFun x, c.fibreMap y) := by
      apply P.equiv.injective
      rw [c.equiv_total, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hz, P.flatten_apply_join]
    congr 1
    rw [Root.joinSign, Root.joinSign,
      show (U₀.map (Root.mapCopy c.base.copies)).map (Root.outer Q.copy) =
        (U₀.map (Root.outer P.copy)).map (Root.mapCopy c.total.copies) by
        rw [Finset.map_map, Finset.map_map]
        congr 1
        exact Function.Embedding.ext fun b => Root.ext (c.copies_outer b.copy).symm rfl rfl,
      ← c.map_inner, Forms.shuffle_map (Root.mapCopy_strictMono c.total.copies)]
  · push Not at h
    rw [Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h, Morphism.comap,
      Forms.comap_apply_of_forall_ne _ _ fun A₀ hA => ?_]
    · simp
    · refine h (Root.outerPart P.copy A₀) ?_
      rw [← Root.join_parts P.copy A₀, c.map_join] at hA
      simpa using congrArg (Root.outerPart Q.copy) hA

variable {F : S.Point → ℂ} (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))

theorem potential_total (z : T'.Point) :
    F (P.toMorphism.toFun (c.total.toFun z)) = F (c.base.toFun (Q.toMorphism.toFun z)) := by
  show F (P.equiv (c.total.toFun z)).1 = F (c.base.toFun (Q.equiv z).1)
  rw [c.equiv_total]

/-- The pullback to the source of the square, over the potential that the projection pulls back. -/
abbrev pullbackTotal :
    MixedFactorization T' fun z => (fun x => F (c.base.toFun x)) (Q.toMorphism.toFun z) :=
  EquivariantFactorization.ofPotentialEqObj c.potential_total (c.total.pullbackObj X)

theorem map_total_fibreEquiv (w : P.fibreModule X.rep) :
    Q.flattenFibre (c.total.pullRep X.rep) (fun U x => c.fibreEquiv X.rep
        (T.totalOp (c.base.pullRep (P.fibreRep X.rep)) (P.fibreSign X.rep X.sign X.sign_rep)
          (c.base.comap (P.pushDiff X)) (Forms.single ∅ fun _ => w) U x)) =
      T'.totalOp (c.total.pullRep X.rep) X.sign (c.total.comap X.diff)
        (Q.flattenFibre (c.total.pullRep X.rep)
          (Forms.single ∅ fun _ => c.fibreEquiv X.rep w)) := by
  have hw := const_mem_cochains (S := S) (W := P.fibreModule X.rep) w
  have hsingle : ((fun U x => c.fibreEquiv X.rep (c.base.comap (Forms.single ∅ fun _ => w) U x)) :
      Finset (Root n m) → T.Point → _) = Forms.single ∅ fun _ => c.fibreEquiv X.rep w := by
    rw [c.base.comap_single_empty]
    funext U x
    by_cases hU : U = ∅
    · subst hU; simp [Forms.single_apply_self]
    · rw [Forms.single_apply_ne hU, Forms.single_apply_ne hU]
      exact (c.fibreEquiv X.rep).map_zero
  rw [← c.base.comap_single_empty w,
    c.base.comap_totalOp (P.isRationalRep_fibreRep X.rep X.rational) _ _ hw,
    c.flattenFibre_comap, P.flatten_total X hw]
  refine (c.total.comap_totalOp X.rational X.sign X.diff
    (P.flatten_mem_cochains X.rep hw)).symm.trans (congrArg _ ?_)
  rw [← c.flattenFibre_comap, hsingle]

/-- **Base change.** -/
theorem isConstantMap_fibreEquiv :
    EquivariantFactorization.IsConstantMap (c.base.pullbackObj (P.pushObj X))
      (Q.pushObj (F := fun x => F (c.base.toFun x)) (c.pullbackTotal X))
      (c.fibreEquiv X.rep).toLinearMap where
  map_rep h (w : P.fibreModule X.rep) := Subtype.ext (funext fun V => funext fun y => by
    show P.rawRep X.rep (restrictHom G n c.base.copies h) w.1 V (c.fibreMap y) =
      Q.rawRep (c.total.pullRep X.rep) h (c.fibreEquiv X.rep w).1 V y
    rw [Projection.rawRep_apply, Projection.rawRep_apply, fibreEquiv_apply, MonoidHom.comp_apply,
      c.fibre_smul_inv, c.restrictHom_extendHom]
    rfl)
  map_sign (w : P.fibreModule X.rep) := Subtype.ext (funext fun V => funext fun y => rfl)
  map_total (w : P.fibreModule X.rep) U x := by
    refine (congrFun (congrFun (Q.flattenFibre_injective (c.total.pullRep X.rep)
        ((c.map_total_fibreEquiv X w).trans
      (Q.flatten_total (F := fun x => F (c.base.toFun x)) (c.pullbackTotal X)
        (const_mem_cochains _)).symm)) U) x :)

end BaseChange

end BorelSpace

end MatrixFactorization
