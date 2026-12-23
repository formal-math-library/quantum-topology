/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.OblomkovRozansky.Markov.RankMap

/-!
# Push-forwards seen in one rank more

A projection that forgets a copy is one of the same spaces in one rank more.  The torus of the
forgotten copy gains a coordinate that acts on the fibre and on the values only through the roots
of the first row, so the invariant forms on the fibre only involve the roots of the other rows:
pushing forward commutes with passing to one rank more.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.BorelSpace.Projection.inflate`: a projection in one rank more.
* `MatrixFactorization.BorelSpace.Projection.inflatePushIso`: the two push-forwards agree.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace Root

theorem succ_strictMono : StrictMono (Root.succ (n := n) (ℓ := ℓ)) := fun a b h => by
  change a.succ.toLexTriple < b.succ.toLexTriple
  change a.toLexTriple < b.toLexTriple at h
  simpa [Root.toLexTriple, Root.succ, Prod.Lex.toLex_lt_toLex] using h

/-- A root in one rank more, as an embedding. -/
abbrev succEmb : Root n ℓ ↪ Root (n + 1) ℓ :=
  ⟨Root.succ, Root.succ_injective⟩

theorem map_succEmb_map {ℓ' : ℕ} (c : Fin ℓ ↪o Fin ℓ') (A : Finset (Root n ℓ)) :
    (A.map succEmb).map (Root.mapCopy c) = (A.map (Root.mapCopy c)).map succEmb := by
  rw [Finset.map_map, Finset.map_map]
  rfl

theorem exists_map_succEmb_eq {T : Finset (Root (n + 1) ℓ)} (h : ∀ r ∈ T, r.row ≠ 0) :
    ∃ A : Finset (Root n ℓ), A.map succEmb = T := by
  classical
  refine ⟨Finset.univ.filter fun a => a.succ ∈ T, Finset.ext fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hr
    exact (Finset.mem_filter.1 ha).2
  · obtain ⟨a, rfl⟩ := Root.exists_succ_eq (h r hr)
    exact Finset.mem_map.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩

variable (k : Fin (ℓ + 1))

theorem join_map_succEmb (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    join k (U.map succEmb) (V.map succEmb) = (join k U V).map succEmb := by
  rw [join, join, Finset.map_union, map_succEmb_map, map_succEmb_map]

theorem joinSign_map_succEmb (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    joinSign k (U.map succEmb) (V.map succEmb) = joinSign k U V := by
  rw [joinSign, joinSign, map_succEmb_map, map_succEmb_map,
    Forms.shuffle_map (e := succEmb) succ_strictMono]

end Root

namespace Forms

variable {Z V : Type*} [AddCommGroup V] [Module ℂ V] (m : Finset (Root n ℓ) → Z → V)

theorem reindex_succ_apply_map (A : Finset (Root n ℓ)) (z : Z) :
    reindex Root.succ id m (A.map Root.succEmb) z = m A z := by
  rw [show (Root.succ : Root n ℓ → Root (n + 1) ℓ) = Root.succEmb from rfl,
    ← comap_eq_reindex id Root.succEmb Root.succ_strictMono, comap_apply_map]
  rfl

theorem reindex_succ_apply_of_forall_ne {T : Finset (Root (n + 1) ℓ)}
    (h : ∀ A : Finset (Root n ℓ), T ≠ A.map Root.succEmb) (z : Z) :
    reindex Root.succ id m T z = 0 := by
  rw [reindex_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [reindexCoeff_eq_zero Root.succ (Or.inl fun e => h A ?_), zero_smul]
  rw [e, Finset.map_eq_image]
  rfl

end Forms

theorem dropHom_extendHom (k : Fin (ℓ + 1)) (h : EquivGroup G (n + 1) ℓ) :
    dropHom G n (ℓ + 1) (extendHom G (n + 1) k h) = extendHom G n k (dropHom G n ℓ h) := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  cases j using Fin.succAboveCases k with
  | x => simp [dropHom, extendHom]
  | p j => simp [dropHom, extendHom]

theorem dropStrong_copyTorus (k : Fin (ℓ + 1)) (c : Fin (n + 1) → ℂˣ) :
    dropStrong G n (ℓ + 1) (copyTorus G k c) = copyTorus G k fun i => c i.succ := by
  refine Prod.ext rfl (Prod.ext (funext fun j => funext fun i => ?_) rfl)
  by_cases h : j = k
  · subst h; simp [dropStrong, copyTorus]
  · simp [dropStrong, copyTorus, h]

theorem monomialWeight_map_succEmb (A : Finset (Root n ℓ)) (s : StrongGroup G (n + 1) ℓ) :
    monomialWeight G (A.map Root.succEmb) s = monomialWeight G A (dropStrong G n ℓ s) := by
  rw [monomialWeight, monomialWeight, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
    Finset.prod_map]
  rfl

/-- A root of the first row in a monomial of a copy is seen by the first coordinate of its torus. -/
theorem monomialWeight_copyTorus_ne_one (k : Fin (ℓ + 1)) {T : Finset (Root (n + 1) 1)}
    (hT : ∃ r ∈ T, r.row = 0) :
    ((monomialWeight G (T.map (Root.inner k))
        (copyTorus G k (Function.update 1 0 (Units.mk0 2 two_ne_zero))) : ℂˣ) : ℂ) ≠ 1 := by
  classical
  obtain ⟨r, hr, hr0⟩ := hT
  have hw : ∀ b : Root (n + 1) 1, ((rootWeight G (Root.inner k b)
      (copyTorus G k (Function.update 1 0 (Units.mk0 2 two_ne_zero))) : ℂˣ) : ℂ) =
        if b.row = 0 then 2⁻¹ else 1 := fun b => by
    have hb : (Root.inner k b).copy = k := rfl
    have hc : b.col ≠ 0 := Fin.ne_zero_of_lt b.row_lt_col
    by_cases h : b.row = 0 <;>
      simp [rootWeight, copyTorus, Root.mapCopy, innerCopy, hc, h]
  rw [monomialWeight, MonoidHom.finsetProd_apply, Finset.prod_map, Units.coe_prod,
    Finset.prod_congr rfl fun b _ => hw b, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, inv_pow, ne_eq, inv_eq_one]
  have hcard : (T.filter fun b => b.row = 0).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨r, Finset.mem_filter.2 ⟨hr, hr0⟩⟩
  exact_mod_cast (Nat.one_lt_pow hcard one_lt_two).ne'

namespace BorelSpace.Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)

/-- A projection in one rank more. -/
@[reducible]
def inflate : Projection S'.inflate S.inflate where
  copy := P.copy
  fibre := P.fibre.inflate
  equiv := P.equiv
  equiv_smul h z := P.equiv_smul (dropHom G n (ℓ + 1) h) z
  ring_iff := P.ring_iff

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)

theorem inflate_fibre_smul_inv (h : EquivGroup G (n + 1) (ℓ + 1)) (y : P.inflate.fibre.Point) :
    h⁻¹ • y = ((dropHom G n (ℓ + 1) h)⁻¹ • (show P.fibre.Point from y) : P.fibre.Point) :=
  (inflate_smul (S := P.fibre) h⁻¹ y).trans (by rw [map_inv])

theorem torusAction_inflate (c : Fin (n + 1) → ℂˣ)
    (w : Finset (Root (n + 1) 1) → P.fibre.Point → W) (A : Finset (Root n 1))
    (y : P.fibre.Point) :
    P.inflate.torusAction (ρ.comp (dropHom G n (ℓ + 1))) c w (A.map Root.succEmb) y =
      P.torusAction ρ (fun i => c i.succ) (fun B => w (B.map Root.succEmb)) A y := by
  simp only [torusAction, MonoidHom.comp_apply, dropHom_strongIncl]
  rw [Root.map_succEmb_map, monomialWeight_map_succEmb, dropStrong_copyTorus]
  refine congrArg (_ • ·) (congrArg (ρ _) (congrArg (w _) ?_))
  exact (P.inflate_fibre_smul_inv _ y).trans (by rw [dropHom_strongIncl, dropStrong_copyTorus])

/-- An invariant form on the fibre in one rank more only involves the roots of the other rows. -/
theorem apply_eq_zero_of_forall_ne (w : P.inflate.fibreModule (ρ.comp (dropHom G n (ℓ + 1))))
    {T : Finset (Root (n + 1) 1)} (hT : ∀ A : Finset (Root n 1), T ≠ A.map Root.succEmb)
    (y : P.fibre.Point) : w.1 T y = 0 := by
  have hrow : ∃ r ∈ T, r.row = 0 := by
    by_contra h
    push Not at h
    obtain ⟨A, hA⟩ := Root.exists_map_succEmb_eq h
    exact hT A hA.symm
  let c : Fin (n + 1) → ℂˣ := Function.update 1 0 (Units.mk0 2 two_ne_zero)
  have hc : dropHom G n (ℓ + 1) (strongIncl G (n + 1) (ℓ + 1) (copyTorus G P.copy c)) = 1 := by
    rw [dropHom_strongIncl, dropStrong_copyTorus,
      show (fun i : Fin n => c i.succ) = 1 from funext fun i => by simp [c],
      show copyTorus G P.copy (1 : Fin n → ℂˣ) = 1 from Prod.ext rfl (Prod.ext (by simp [copyTorus])
        rfl), map_one]
  have h := congrFun (congrFun (w.2.2 c) T) y
  simp only [torusAction, MonoidHom.comp_apply, hc, map_one, Module.End.one_apply] at h
  replace h : (monomialWeight G (T.map (Root.inner P.copy)) (copyTorus G P.copy c) : ℂ) •
      w.1 T y = w.1 T y :=
    (congrArg (fun z => _ • w.1 T z) ((P.inflate_fibre_smul_inv _ y).trans
      (by rw [hc, inv_one, one_smul])).symm).trans h
  refine (smul_eq_zero.1 (show ((monomialWeight G (T.map (Root.inner P.copy))
    (copyTorus G P.copy c) : ℂ) - 1) • w.1 T y = 0 by
      rw [sub_smul, one_smul, h, sub_self])).resolve_left ?_
  exact sub_ne_zero.2 (monomialWeight_copyTorus_ne_one P.copy hrow)

theorem reindex_succ_mem (w : P.fibreModule ρ) :
    Forms.reindex Root.succ id w.1 ∈ P.inflate.fibreModule (ρ.comp (dropHom G n (ℓ + 1))) := by
  refine ⟨fun T => ?_, fun c => funext fun T => funext fun y => ?_⟩
  · rw [show Forms.reindex Root.succ id w.1 T =
        ∑ A, Forms.reindexCoeff Root.succ A T • w.1 A from
      funext fun y => by rw [Finset.sum_apply, Forms.reindex_apply]; rfl]
    exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (w.2.1 A)
  · by_cases hT : ∃ A : Finset (Root n 1), T = A.map Root.succEmb
    · obtain ⟨A, rfl⟩ := hT
      rw [torusAction_inflate, Forms.reindex_succ_apply_map,
        show (fun B => Forms.reindex Root.succ id w.1 (B.map Root.succEmb)) = w.1 from
          funext fun B => funext fun z => Forms.reindex_succ_apply_map _ B z, w.2.2]
    · push Not at hT
      simp only [torusAction, Forms.reindex_succ_apply_of_forall_ne _ hT, map_zero, smul_zero]

theorem comp_succEmb_mem (w : P.inflate.fibreModule (ρ.comp (dropHom G n (ℓ + 1)))) :
    (fun A : Finset (Root n 1) => w.1 (A.map Root.succEmb)) ∈ P.fibreModule ρ := by
  refine ⟨fun A => w.2.1 _, fun c => funext fun A => funext fun y => ?_⟩
  have h := P.torusAction_inflate ρ (Fin.cons 1 c) w.1 A y
  rw [w.2.2] at h
  simpa using h.symm

/-- The invariant forms on the fibre in one rank more. -/
def inflateFibreEquiv :
    P.fibreModule ρ ≃ₗ[ℂ] P.inflate.fibreModule (ρ.comp (dropHom G n (ℓ + 1))) where
  toFun w := ⟨Forms.reindex Root.succ id w.1, P.reindex_succ_mem ρ w⟩
  map_add' v w := Subtype.ext (map_add (Forms.reindex Root.succ id) v.1 w.1)
  map_smul' c w := Subtype.ext (map_smul (Forms.reindex Root.succ id) c w.1)
  invFun w := ⟨fun A => w.1 (A.map Root.succEmb), P.comp_succEmb_mem ρ w⟩
  left_inv w := Subtype.ext (funext fun A => funext fun y => Forms.reindex_succ_apply_map w.1 A y)
  right_inv w := Subtype.ext (funext fun T => funext fun y => by
    by_cases hT : ∃ A : Finset (Root n 1), T = A.map Root.succEmb
    · obtain ⟨A, rfl⟩ := hT
      exact Forms.reindex_succ_apply_map _ A y
    · push Not at hT
      exact (Forms.reindex_succ_apply_of_forall_ne _ hT y).trans
        (P.apply_eq_zero_of_forall_ne ρ w hT y).symm)

theorem inflateFibreEquiv_apply (w : P.fibreModule ρ) :
    (P.inflateFibreEquiv ρ w).1 = Forms.reindex Root.succ id w.1 :=
  rfl

/-- Flattening commutes with passing to one rank more. -/
theorem flattenFibre_inflate (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    P.inflate.flattenFibre (ρ.comp (dropHom G n (ℓ + 1)))
        (fun U x => P.inflateFibreEquiv ρ (inflateForms m U x)) =
      inflateForms (P.flattenFibre ρ m) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  rw [flatten_apply_join P.inflate, inflateFibreEquiv_apply]
  by_cases hUV : (∃ U₀ : Finset (Root n ℓ), U = U₀.map Root.succEmb) ∧
      ∃ V₀ : Finset (Root n 1), V = V₀.map Root.succEmb
  · obtain ⟨⟨U₀, rfl⟩, V₀, rfl⟩ := hUV
    rw [Forms.reindex_succ_apply_map, inflateForms, Forms.reindex_succ_apply_map,
      Root.join_map_succEmb, Forms.reindex_succ_apply_map, P.flatten_apply_join,
      Root.joinSign_map_succEmb]
  · have hl : ∀ A : Finset (Root n (ℓ + 1)), Root.join P.copy U V ≠ A.map Root.succEmb := by
      intro A e
      obtain ⟨U₀, V₀, rfl⟩ : ∃ U₀ V₀, Root.join P.copy U₀ V₀ = A :=
        ⟨_, _, Root.join_parts P.copy A⟩
      rw [← Root.join_map_succEmb] at e
      exact hUV ⟨⟨U₀, by simpa using congrArg (Root.outerPart P.copy) e⟩,
        V₀, by simpa using congrArg (Root.innerPart P.copy) e⟩
    rw [inflateForms, Forms.reindex_succ_apply_of_forall_ne _ hl]
    by_cases hU : ∃ U₀ : Finset (Root n ℓ), U = U₀.map Root.succEmb
    · obtain ⟨U₀, rfl⟩ := hU
      have hV : ∀ V₀ : Finset (Root n 1), V ≠ V₀.map Root.succEmb :=
        fun V₀ e => hUV ⟨⟨U₀, rfl⟩, V₀, e⟩
      rw [Forms.reindex_succ_apply_of_forall_ne _ hV, smul_zero]
    · push Not at hU
      simp [Forms.reindex_succ_apply_of_forall_ne _ hU]

variable {F : S.Point → ℂ} (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))

/-- The total operators on flattened forms agree. -/
theorem flattenFibre_totalOp_inflate {M : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep}
    (hM : M ∈ S.cochains (P.fibreModule X.rep)) :
    P.inflate.flattenFibre (X.rep.comp (dropHom G n (ℓ + 1))) (fun U x =>
        P.inflateFibreEquiv X.rep (S.inflate.totalOp ((P.fibreRep X.rep).comp (dropHom G n ℓ))
          (P.fibreSign X.rep X.sign X.sign_rep) (inflateForms (P.pushDiff X))
          (inflateForms M) U x)) =
      inflateForms (X.total (P.flattenFibre X.rep M)) := by
  rw [totalOp_inflate (P.isRationalRep_fibreRep X.rep X.rational) _ _ hM, P.flattenFibre_inflate,
    P.flatten_total X hM]

/-- The factorization to be pushed forward in one rank more. -/
abbrev inflateSource :
    MixedFactorization S'.inflate fun z => F (P.inflate.toMorphism.toFun z) :=
  inflateObj X

/-- Pushing forward commutes with passing to one rank more. -/
def inflatePushIso : ConstantIso (inflateObj (P.pushObj X))
    (P.inflate.pushObj (F := F) (P.inflateSource X)) where
  toEquiv := P.inflateFibreEquiv X.rep
  isConstant :=
    { map_rep := fun h (w : P.fibreModule X.rep) => Subtype.ext (funext fun T => funext fun y => by
        show Forms.reindex Root.succ id (P.rawRep X.rep (dropHom G n ℓ h) w.1) T y =
          P.inflate.rawRep (X.rep.comp (dropHom G n (ℓ + 1))) h
            (Forms.reindex Root.succ id w.1) T y
        simp only [rawRep_apply, MonoidHom.comp_apply, dropHom_extendHom]
        by_cases hT : ∃ A : Finset (Root n 1), T = A.map Root.succEmb
        · obtain ⟨A, rfl⟩ := hT
          rw [Forms.reindex_succ_apply_map, Forms.reindex_succ_apply_map, rawRep_apply,
            Finset.card_map]
          refine congrArg (_ • ·) (congrArg (X.rep _) (congrArg (w.1 A) ?_))
          exact ((P.inflate_fibre_smul_inv _ y).trans (by rw [dropHom_extendHom])).symm
        · push Not at hT
          rw [Forms.reindex_succ_apply_of_forall_ne _ hT,
            Forms.reindex_succ_apply_of_forall_ne _ hT, map_zero, smul_zero])
      map_sign := fun (w : P.fibreModule X.rep) => Subtype.ext (funext fun T => funext fun y => by
        show Forms.reindex Root.succ id (P.fibreSign X.rep X.sign X.sign_rep w).1 T y =
          (-1 : ℂ) ^ T.card • X.sign (Forms.reindex Root.succ id w.1 T y)
        by_cases hT : ∃ A : Finset (Root n 1), T = A.map Root.succEmb
        · obtain ⟨A, rfl⟩ := hT
          rw [Forms.reindex_succ_apply_map, Forms.reindex_succ_apply_map, fibreSign_apply,
            Finset.card_map]
        · push Not at hT
          rw [Forms.reindex_succ_apply_of_forall_ne _ hT,
            Forms.reindex_succ_apply_of_forall_ne _ hT, map_zero, smul_zero])
      map_total := fun (v : P.fibreModule X.rep) T z => by
        set M : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep := Forms.single ∅ fun _ => v
        have hM : M ∈ S.cochains (P.fibreModule X.rep) := const_mem_cochains v
        have e : inflateForms M = Forms.single ∅ fun _ => v := Forms.reindex_single_empty _ _ _
        have hv : (fun U x => P.inflateFibreEquiv X.rep (inflateForms M U x)) =
            Forms.single ∅ fun _ => P.inflateFibreEquiv X.rep v := by
          rw [e]
          exact EquivariantFactorization.IsConstantMap.comp_single
            (X := inflateObj (P.pushObj X)) (Y := P.inflate.pushObj (F := F) (P.inflateSource X))
            (P.inflateFibreEquiv X.rep).toLinearMap v
        have h : (fun U x => P.inflateFibreEquiv X.rep
              ((inflateObj (P.pushObj X)).total (Forms.single ∅ fun _ => v) U x)) =
            (P.inflate.pushObj (F := F) (P.inflateSource X)).total
              (Forms.single ∅ fun _ => P.inflateFibreEquiv X.rep v) := by
          refine P.inflate.flattenFibre_injective _ ?_
          refine Eq.trans ?_ ((P.flattenFibre_totalOp_inflate X hM).trans ?_)
          · rw [e]
            rfl
          refine Eq.trans ?_ (P.inflate.flatten_total (F := F) (P.inflateSource X)
            (const_mem_cochains (P.inflateFibreEquiv X.rep v))).symm
          refine Eq.trans ?_ (congrArg (inflateObj X).total
            ((congrArg (P.inflate.flattenFibre (X.rep.comp (dropHom G n (ℓ + 1)))) hv.symm).trans
              (P.flattenFibre_inflate X.rep M))).symm
          exact (totalOp_inflate X.rational _ _ (P.flatten_mem_cochains X.rep hM)).symm
        exact congrFun (congrFun h T) z }

end BorelSpace.Projection

end MatrixFactorization
