/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CupProduct
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Surface.StandardGenerators.Generation

/-!
# The tangent vectors of the twisted representations are cocycles

The adjoint action of a twisted representation is defined on the fundamental group of the closed
surface, and the tangent vectors at the representation are its 1-cocycles with values in the
traceless matrices.  The infinitesimal conjugations are the coboundaries.

## Main results

* `FarTopology.SkeinFloer.existsUnique_adjoint`: the adjoint action.
* `FarTopology.SkeinFloer.mem_twistedTangent_iff`: the tangent vectors.
* `FarTopology.SkeinFloer.mem_coboundaries₁_iff`: the infinitesimal conjugations.
-/

open Matrix groupCohomology
open FurtherTheory.LagrangianFloer (twistedTangent mem_twistedTangent)
open LieAlgebra.SpecialLinear (sl)
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FarTopology.SkeinFloer

/-- A group of permutations acts by affine maps as soon as its generators do. -/
theorem apply_eq_add_apply_zero {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] {s : Set Γ}
    (hs : Subgroup.closure s = ⊤) {A : Representation ℂ Γ V} {Φ : Γ →* Equiv.Perm V}
    (h : ∀ g ∈ s, ∀ X, Φ g X = Φ g 0 + A g X) (g : Γ) : ∀ X, Φ g X = Φ g 0 + A g X := by
  have hg : g ∈ Subgroup.closure s := hs ▸ trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact fun X => by simp
  | mul g h _ _ hg hh =>
    exact fun X => by
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg (Φ h X), hg (Φ h 0),
        hh X, map_add, Module.End.mul_apply, add_assoc]
  | inv g _ hg =>
    exact fun X => (Φ g).injective (by
      rw [hg (_ + _), map_add, ← add_assoc, ← hg, ← Module.End.mul_apply, ← map_mul,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel]
      simp)

/-- The adjoint action of `SL₂(ℂ)` on the traceless matrices. -/
def slAction : Representation ℂ SL(2, ℂ) (sl (Fin 2) ℂ) where
  toFun g :=
    { toFun X := ⟨conjAction g X.1, (trace_conjAction g X.1).trans X.2⟩
      map_add' X Y := Subtype.ext (map_add (conjAction g) X.1 Y.1)
      map_smul' r X := Subtype.ext (map_smul (conjAction g) r X.1) }
  map_one' := LinearMap.ext fun X =>
    Subtype.ext (LinearMap.congr_fun (map_one conjAction) X.1)
  map_mul' g h := LinearMap.ext fun X =>
    Subtype.ext (LinearMap.congr_fun (map_mul conjAction g h) X.1)

/-- Conjugation by `-1` is the identity. -/
theorem slAction_neg_one : slAction (-1) = 1 := by
  ext X : 2
  change conjAction (-1) X.1 = X.1
  simp [conjAction_apply, FurtherTheory.LagrangianFloer.adjugate_neg_one]

variable {π : Type} [Group π] {n : ℕ} {a b : Fin n → π} {c : Fin 0 → π} {y v : SurfaceTuple n}

/-- The value of the relator at the matrices of a twisted representation. -/
theorem prod_commutator_specialAt (hy : y ∈ twistedRepresentations n) :
    (List.ofFn fun i => ⁅specialAt hy.1 (Sum.inl i), specialAt hy.1 (Sum.inr i)⁆).prod = -1 := by
  have h := commutatorProduct_tupleArray (specialAt hy.1)
  rw [Surface.surfaceRelator, map_list_prod, List.map_ofFn] at h
  refine Subtype.ext (Eq.trans ?_ (h.symm.trans hy.2))
  simp [Function.comp_def, commutatorElement_def]

/-- The inverses of the matrices of a twisted representation. -/
theorem inv_eq_adjugate (hy : y ∈ twistedRepresentations n) (s : Fin n ⊕ Fin n) :
    (Matrix.of (y s))⁻¹ = (matrixAt y s).adjugate := by
  rw [Matrix.inv_def, show (Matrix.of (y s)).det = 1 from hy.1 s, Ring.inverse_one, one_smul]
  rfl

/-- **The adjoint action of a twisted representation** is defined on the group of the closed
surface. -/
theorem existsUnique_adjoint (h : Surface.IsPresentedBySurfaceRelation a b c)
    (hy : y ∈ twistedRepresentations n) :
    ∃! A : Representation ℂ π (sl (Fin 2) ℂ),
      ∀ s X, (A (Sum.elim a b s) X).1 = Matrix.of (y s) * X.1 * (Matrix.of (y s))⁻¹ := by
  obtain ⟨φ, hφ⟩ := h.exists_hom (A := fun i => slAction.toHomUnits (specialAt hy.1 (Sum.inl i)))
    (B := fun i => slAction.toHomUnits (specialAt hy.1 (Sum.inr i))) (C := fun i => i.elim0) (by
      have h := congrArg slAction.toHomUnits (prod_commutator_specialAt hy)
      rw [map_list_prod, List.map_ofFn] at h
      rw [List.ofFn_zero, List.prod_nil, mul_one]
      refine Eq.trans ?_ (h.trans (Units.ext slAction_neg_one))
      simp [Function.comp_def, map_commutatorElement])
  have hA : ∀ s X, ((φ (Sum.elim a b s)).1 X).1 = Matrix.of (y s) * X.1 * (Matrix.of (y s))⁻¹ := by
    rintro (i | i) X
    all_goals rw [inv_eq_adjugate hy]
    exacts [congrArg Subtype.val
        (LinearMap.congr_fun (congrArg Units.val (hφ (Sum.inl (Sum.inl i)))) X),
      congrArg Subtype.val
        (LinearMap.congr_fun (congrArg Units.val (hφ (Sum.inl (Sum.inr i)))) X)]
  refine ⟨(Units.coeHom _).comp φ, hA, fun A' hA' => MonoidHom.eq_of_eqOn_dense h.closure_eq_top ?_⟩
  have e := fun s => LinearMap.ext fun X => Subtype.ext ((hA' s X).trans (hA s X).symm)
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [e (Sum.inl i), e (Sum.inr i), i.elim0]

/-- The relator of the free group, as a product of letters. -/
theorem prod_relatorLetters :
    ((relatorLetters a b).map Prod.fst).prod = (List.ofFn fun i => ⁅a i, b i⁆).prod := by
  rw [map_fst_relatorLetters]
  simp [List.prod_flatten, List.map_ofFn, Function.comp_def, commutatorElement_def, mul_assoc]

/-- Cocycles which agree at generators of the group agree. -/
theorem cocycle_eq_of_eqOn {s : Set π} (hs : Subgroup.closure s = ⊤)
    {A : Representation ℂ π (sl (Fin 2) ℂ)} {U W : π → sl (Fin 2) ℂ}
    (hU : ∀ g h, U (g * h) = U g + A g (U h)) (hW : ∀ g h, W (g * h) = W g + A g (W h))
    (h : s.EqOn U W) : U = W := by
  funext g
  have hg : g ∈ Subgroup.closure s := hs ▸ trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h hg
  | one => rw [cocycle_apply_one hU, cocycle_apply_one hW]
  | mul g h _ _ hg hh => rw [hU, hW, hg, hh]
  | inv g _ hg =>
    have h1 := hU g⁻¹ g
    have h2 := hW g⁻¹ g
    rw [inv_mul_cancel, cocycle_apply_one hU] at h1
    rw [inv_mul_cancel, cocycle_apply_one hW, ← hg] at h2
    exact add_right_cancel (h1.symm.trans h2)

/-- The relator has `4 n` letters. -/
theorem take_relatorLetters : ((relatorLetters a b).map Prod.fst).take (4 * n) =
    (relatorLetters a b).map Prod.fst :=
  List.take_of_length_le (by rw [List.length_map, length_relatorLetters])

variable {A : Representation ℂ π (sl (Fin 2) ℂ)}

omit [Group π] in
/-- A property of the standard generators is one of the elements of their set. -/
theorem forall_generators {p : π → Prop} (h : ∀ s, p (Sum.elim a b s)) :
    ∀ g ∈ Set.range a ∪ Set.range b ∪ Set.range c, p g := by
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [h (Sum.inl i), h (Sum.inr i), i.elim0]

/-- **The tangent vectors at a twisted representation are the 1-cocycles** of the group of the
closed surface for the adjoint action `A` on the traceless matrices. -/
theorem mem_twistedTangent_iff (h : Surface.IsPresentedBySurfaceRelation a b c)
    (hy : y ∈ twistedRepresentations n)
    (hA : ∀ s X, (A (Sum.elim a b s) X).1 = Matrix.of (y s) * X.1 * (Matrix.of (y s))⁻¹) :
    v ∈ twistedTangent y ↔ ∃! U : cocycles₁ (Rep.of A),
      ∀ s, (U (Sum.elim a b s)).1 = Matrix.of (v s) * (Matrix.of (y s))⁻¹ := by
  have hcl := h.closure_eq_top
  simp only [inv_eq_adjugate hy] at hA ⊢
  have hrel : ((relatorLetters a b).map Prod.fst).prod = 1 := by
    have h := h.relation
    rwa [List.ofFn_zero, List.prod_nil, mul_one, Goldman.commutatorPrefix_self,
      ← prod_relatorLetters] at h
  have hc : ∀ (U : cocycles₁ (Rep.of A)) g h, U (g * h) = U g + A g (U h) := fun U g h =>
    ((mem_cocycles₁_iff _).1 U.2 g h).trans (add_comm _ _)
  constructor
  · intro hv
    obtain ⟨ht, hR⟩ := mem_twistedTangent.1 hv
    let T : Fin n ⊕ Fin n → Equiv.Perm (sl (Fin 2) ℂ) := fun s =>
      Equiv.addLeft ⟨letterVariation y v s, ht s⟩ *
        MulAction.toPerm (slAction.toHomUnits (specialAt hy.1 s))
    have hT' : ∀ s X, T s X =
        ⟨letterVariation y v s, ht s⟩ + slAction (specialAt hy.1 s) X := fun _ _ => rfl
    have hT0 : ∀ s, T s 0 = ⟨letterVariation y v s, ht s⟩ := fun s => by
      rw [hT', map_zero, add_zero]
    have hT : ∀ s X, T s X = T s 0 + slAction (specialAt hy.1 s) X := fun s X => by
      rw [hT0, hT']
    -- the relation holds for the affine maps
    let Ψ : FreeGroup (Fin n ⊕ Fin n) →* Equiv.Perm (sl (Fin 2) ℂ) := FreeGroup.lift T
    let A₀ : Representation ℂ (FreeGroup (Fin n ⊕ Fin n)) (sl (Fin 2) ℂ) :=
      slAction.comp (FreeGroup.lift (specialAt hy.1))
    have hΨ := apply_eq_add_apply_zero (FreeGroup.closure_range_of _) (A := A₀) (Φ := Ψ) (by
      rintro _ ⟨s, rfl⟩ X
      simpa [Ψ, A₀] using hT s X)
    have hone : (List.ofFn fun i => ⁅T (Sum.inl i), T (Sum.inr i)⁆).prod = 1 := by
      let α : Fin n → FreeGroup (Fin n ⊕ Fin n) := fun i => FreeGroup.of (Sum.inl i)
      let β : Fin n → FreeGroup (Fin n ⊕ Fin n) := fun i => FreeGroup.of (Sum.inr i)
      let R := (List.ofFn fun i => ⁅α i, β i⁆).prod
      have h0 := relatorCocycle_eq_cocycle (a := α) (b := β) (A := A₀) (v := v)
        (U := fun g => Ψ g 0) hy.1 (by rintro (i | i) X <;> simp [A₀, α, β] <;> rfl)
        (fun g h => by rw [map_mul, Equiv.Perm.mul_apply, ← hΨ])
        (by rintro (i | i) <;> simp [Ψ, hT0, α, β]) le_rfl
      rw [hR, take_relatorLetters, prod_relatorLetters] at h0
      have h1 : A₀ R = 1 := by
        rw [← slAction_neg_one, ← prod_commutator_specialAt hy]
        simp [A₀, R, α, β, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]
      have h2 : Ψ R = 1 := Equiv.ext fun X => by
        rw [hΨ, show Ψ R 0 = 0 from Subtype.ext h0.symm, h1, zero_add]
        rfl
      rw [← h2]
      simp [Ψ, R, α, β, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]
    obtain ⟨Φ, hΦ⟩ := h.exists_hom (A := fun i => T (Sum.inl i)) (B := fun i => T (Sum.inr i))
      (C := fun i => i.elim0) (by rw [hone, List.ofFn_zero, List.prod_nil, mul_one])
    have hΦ : ∀ s, Φ (Sum.elim a b s) = T s := by
      rintro (i | i)
      exacts [hΦ (Sum.inl (Sum.inl i)), hΦ (Sum.inl (Sum.inr i))]
    have hΦA := apply_eq_add_apply_zero hcl (A := A) (Φ := Φ) (forall_generators fun s X => by
      rw [hΦ, hT]
      exact congrArg _ (Subtype.ext (hA s X).symm))
    have hmul : ∀ g h, Φ (g * h) 0 = Φ g 0 + A g (Φ h 0) := fun g h => by
      rw [map_mul, Equiv.Perm.mul_apply, ← hΦA]
    refine ⟨⟨fun g => Φ g 0, (mem_cocycles₁_iff _).2 fun g h => (hmul g h).trans (add_comm _ _)⟩,
      fun s => ?_, fun U hU => Subtype.ext (cocycle_eq_of_eqOn hcl (hc U) hmul
        (forall_generators fun s => Subtype.ext ((hU s).trans ?_)))⟩
    · change (Φ _ 0).1 = _
      rw [hΦ, hT0]
      rfl
    · change _ = (Φ (Sum.elim a b s) 0).1
      rw [hΦ, hT0]
      rfl
  · rintro ⟨U, hU, -⟩
    have ht : ∀ X : sl (Fin 2) ℂ, X.1.trace = 0 := fun X => X.2
    refine mem_twistedTangent.2 ⟨fun s => (congrArg Matrix.trace (hU s)).symm.trans (ht _), ?_⟩
    rw [relatorCocycle_eq_cocycle hy.1 hA (hc U) hU le_rfl, take_relatorLetters, hrel,
      cocycle_apply_one (hc U)]
    rfl

/-- **The infinitesimal conjugations are the coboundaries**: the tangent vectors modulo
conjugation are `H¹(Σ; Ad ρ)`. -/
theorem mem_coboundaries₁_iff (h : Surface.IsPresentedBySurfaceRelation a b c)
    (hy : y ∈ twistedRepresentations n)
    (hA : ∀ s X, (A (Sum.elim a b s) X).1 = Matrix.of (y s) * X.1 * (Matrix.of (y s))⁻¹)
    {U : cocycles₁ (Rep.of A)}
    (hU : ∀ s, (U (Sum.elim a b s)).1 = Matrix.of (v s) * (Matrix.of (y s))⁻¹) :
    U.1 ∈ coboundaries₁ (Rep.of A) ↔ ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      ∀ s, Matrix.of (v s) = X * Matrix.of (y s) - Matrix.of (y s) * X := by
  have hc : ∀ (U : cocycles₁ (Rep.of A)) g h, U (g * h) = U g + A g (U h) := fun U g h =>
    ((mem_cocycles₁_iff _).1 U.2 g h).trans (add_comm _ _)
  have hinv : ∀ s, (Matrix.of (y s))⁻¹ * Matrix.of (y s) = 1 := fun s => by
    rw [inv_eq_adjugate hy]
    exact (adjugate_mul _).trans (by rw [hy.1 s, one_smul])
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨-X.1, fun s => ?_⟩
    have h1 : (A (Sum.elim a b s) X).1 - X.1 = _ :=
      (congrArg Subtype.val (congrFun hX (Sum.elim a b s))).trans (hU s)
    have h2 := congrArg (· * Matrix.of (y s)) h1
    simp only [hA, Matrix.sub_mul, Matrix.mul_assoc, hinv, Matrix.mul_one] at h2
    rw [← h2, Matrix.neg_mul, Matrix.mul_neg]
    abel
  · rintro ⟨X, hX⟩
    let X₀ : sl (Fin 2) ℂ := ⟨(X.trace / 2) • 1 - X, by
      change ((X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X).trace = 0
      simp⟩
    refine ⟨X₀, cocycle_eq_of_eqOn h.closure_eq_top (hc ⟨_, d₀₁_apply_mem_cocycles₁ X₀⟩) (hc U)
      (forall_generators fun s => Subtype.ext ?_)⟩
    change (A (Sum.elim a b s) X₀).1 - X₀.1 = _
    refine Eq.trans ?_ (hU s).symm
    have hinv' : Matrix.of (y s) * (Matrix.of (y s))⁻¹ = 1 := mul_eq_one_comm.1 (hinv s)
    rw [hA, hX, Matrix.sub_mul, Matrix.mul_assoc X, hinv', Matrix.mul_one]
    change .of (y s) * ((X.trace / 2) • 1 - X) * _ - ((X.trace / 2) • 1 - X) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, hinv']
    abel

end FarTopology.SkeinFloer

end
