/-
The Mayer–Vietoris sequence of a space that consists of two pieces.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Gluing
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Ladder

/-!
# The Mayer–Vietoris sequence of a space that consists of two pieces

A space `Z` that consists of two pieces `S` and `T` with the common part `A` has the exact sequence
`0 → H⁰(Z) → H⁰(S) × H⁰(T) → H⁰(A) → H¹(Z) → H¹(S) × H¹(T) → H¹(A)`.

## Main definitions

* `RefinedNotions.DeterminantSequence.toPieces`, `toPart`, `fromPart`: the maps of the sequence.

## Main statements

* `RefinedNotions.DeterminantSequence.injective_toPieces`, `exact_toPieces_toPart`,
  `exact_toPart_fromPart`, `exact_fromPart_toPieces`: the sequence is exact.
-/

open AlgebraicTopology DetCohomology Function Module Set StatementNotions.OpenModuli Topology

universe u

noncomputable section

namespace RefinedNotions.DeterminantSequence

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}

/-- The space `S` is glued from itself and its part `A`: the integer cocycles of `A` extend. -/
abbrev HasPart (A : Set S) : Prop :=
  IsPairGluing A (∅ : Set A) (∅ : Set S) (.id S : C(S, S)) ((ContinuousMap.id S).restrict A)

variable (f : C(S, Z)) (g : C(T, Z)) (k : C(A, T))

/-- The restrictions of the classes of `Z` to the two pieces. -/
def toPieces (n : ℕ) : relativeCohomology ℤ Z ℤ ∅ n →ₗ[ℤ]
    relativeCohomology ℤ S ℤ ∅ n × relativeCohomology ℤ T ℤ ∅ n :=
  (relativeCohomology.map ℤ ℤ n f (mapsTo_empty f ∅)).prod
    (relativeCohomology.map ℤ ℤ n g (mapsTo_empty g ∅))

/-- The difference of the restrictions of classes of the two pieces to their common part. -/
def toPart (n : ℕ) : relativeCohomology ℤ S ℤ ∅ n × relativeCohomology ℤ T ℤ ∅ n →ₗ[ℤ]
    relativeCohomology ℤ A ℤ ∅ n :=
  (relativeCohomology.map ℤ ℤ n ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅)).coprod
    (-relativeCohomology.map ℤ ℤ n k (mapsTo_empty k ∅))

variable {f g k}

/-- The connecting map of the Mayer–Vietoris sequence: that of the pair `(S, A)`, followed by the
extension by zero. -/
def fromPart (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g) :
    relativeCohomology ℤ A ℤ ∅ 0 →ₗ[ℤ] relativeCohomology ℤ Z ℤ ∅ 1 :=
  extend h one_lt_two ∘ₗ relativeCohomology.connecting ℤ ℤ A ∅ 0

section Pair

theorem injective_map_id (A : Set S) : Injective
    (relativeCohomology.map ℤ ℤ 0 (.id S) (mapsTo_empty (ContinuousMap.id S) A)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => (relH0Equiv A).map_eq_zero_iff.1 ?_
  refine Subtype.ext (Subtype.ext (funext fun z => ?_))
  exact congrArg (fun c : relFunctions (∅ : Set S) => c.1 z) ((relH0Equiv_map x).symm.trans
    (congrArg (fun c => (relH0Equiv ∅ c).1) hx))

theorem exact_map_id (A : Set S) (n : ℕ) :
    Exact (relativeCohomology.map ℤ ℤ n (.id S) (mapsTo_empty (ContinuousMap.id S) A))
      (relativeCohomology.map ℤ ℤ n ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅)) :=
  fun x => ⟨relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ n _ _ x,
    fun ⟨y, hy⟩ => hy ▸ relativeCohomology.map_restrict_map_id ℤ ℤ n _ _ y⟩

theorem exact_map_restrict (A : Set S) :
    Exact (relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅))
      (relativeCohomology.connecting ℤ ℤ A ∅ 0) :=
  fun x => ⟨relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℤ ℤ 0
    (empty_subset A) _ x, fun ⟨y, hy⟩ => hy ▸ relativeCohomology.connecting_map_restrict ℤ ℤ 0 _ y⟩

theorem exact_connecting (A : Set S) : Exact (relativeCohomology.connecting ℤ ℤ A ∅ 0)
    (relativeCohomology.map ℤ ℤ 1 (.id S) (mapsTo_empty (ContinuousMap.id S) A)) :=
  fun x => ⟨relativeCohomology.exists_connecting_eq_of_map_id_eq_zero (T := ∅) ℤ ℤ 0 _ x, by
    rintro ⟨y, rfl⟩
    exact relativeCohomology.map_id_connecting (T := ∅) ℤ ℤ 0 _ y⟩

end Pair

section Exact

variable (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g)

include h

theorem map_extend {n : ℕ} (hn : n < 2) (x : relativeCohomology ℤ S ℤ A n) :
    relativeCohomology.map ℤ ℤ n f (mapsTo_empty f ∅) (extend h hn x) =
      relativeCohomology.map ℤ ℤ n (.id S) (mapsTo_empty (ContinuousMap.id S) A) x := by
  obtain ⟨hf, w, hw, hz⟩ := (isExtension_iff h hn).2 rfl
  rw [← hz, ← hw]
  exact map_map_eq (i := f) (f := .id Z) (f' := .id S) (j := f) _ _ _ _ rfl w

theorem map_restrict_eq (hk : ∀ x, g (k x) = f x) {n : ℕ} (z : relativeCohomology ℤ Z ℤ ∅ n) :
    relativeCohomology.map ℤ ℤ n ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅)
      (relativeCohomology.map ℤ ℤ n f (mapsTo_empty f ∅) z) =
        relativeCohomology.map ℤ ℤ n k (mapsTo_empty k ∅) (restrict h n z) :=
  map_map_eq (i := (ContinuousMap.id S).restrict A) (f := f) (f' := k) (j := g) (mapsTo_empty _ ∅)
    (mapsTo_empty _ ∅) (mapsTo_empty _ ∅) h.mapsTo_right (ContinuousMap.ext fun x => (hk x).symm) z

theorem connecting_map_eq (hk : ∀ x, g (k x) = f x) (t : relativeCohomology ℤ T ℤ ∅ 0) :
    relativeCohomology.connecting ℤ ℤ A ∅ 0 (relativeCohomology.map ℤ ℤ 0 k (mapsTo_empty k ∅) t) =
      connect h t := by
  obtain ⟨w, rfl⟩ := (h.bijective_map_toUnion 0 two_pos).2 t
  rw [connect_map, relativeCohomology.map_connecting ℤ ℤ f h.mapsTo_left
    ((toUnion ∅ g).comp k) hk (mapsTo_empty _ _) 0 w]
  exact congrArg _ (relativeCohomology.map_map ℤ ℤ 0 _ _ _ _ _ _)

theorem injective_toPieces : Injective (toPieces f g 0) :=
  injective_prod (exact_extend_restrict h two_pos) (injective_map_id A) (map_extend h two_pos)

theorem exact_toPieces_toPart (hk : ∀ x, g (k x) = f x) :
    Exact (toPieces f g 0) (toPart k 0) := by
  refine exact_prod_coprod (fun s t hst => (exact_restrict_connect h t).1 ?_)
    (exact_extend_restrict h two_pos) (exact_map_id A 0) (map_extend h two_pos)
      (map_restrict_eq h hk)
  rw [← connecting_map_eq h hk, ← hst]
  exact (exact_map_restrict A).apply_apply_eq_zero s

theorem exact_toPart_fromPart (hk : ∀ x, g (k x) = f x) : Exact (toPart k 0) (fromPart h) :=
  exact_coprod_comp (exact_connect_extend h) (exact_map_restrict A) (connecting_map_eq h hk)

theorem exact_fromPart_toPieces : Exact (fromPart h) (toPieces f g 1) :=
  exact_comp_prod (exact_extend_restrict h one_lt_two) (exact_connecting A)
    (map_extend h one_lt_two)

theorem exact_toPieces_toPart_one (hk : ∀ x, g (k x) = f x) :
    Exact (toPieces f g 1) (toPart k 1) :=
  exact_prod_coprod (fun _ t _ => surjective_restrict h t) (exact_extend_restrict h one_lt_two)
    (exact_map_id A 1) (map_extend h one_lt_two) (map_restrict_eq h hk)

omit h in
theorem surjective_toPart (hA : HasPart A) : Surjective (toPart k 1) := fun a =>
  (surjective_restrict hA a).imp' (·, 0) fun x hx => by
    rw [toPart, LinearMap.coprod_apply, map_zero, add_zero]
    exact hx

end Exact

section Value

theorem Corresponds.exists_adapted {A₀ B₀ C₀ A₁ B₁ C₁ : Type u} [AddCommGroup A₀] [AddCommGroup B₀]
    [AddCommGroup C₀] [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁] {f₀ : A₀ →ₗ[ℤ] C₀}
    {g₀ : C₀ →ₗ[ℤ] B₀} {δ : B₀ →ₗ[ℤ] A₁} {f₁ : A₁ →ₗ[ℤ] C₁} {g₁ : C₁ →ₗ[ℤ] B₁} {p q r t e : ℕ}
    {y₀ : Basis (Fin p) ℤ A₀} {y₁ : Basis (Fin (p + q)) ℤ C₀} {y₂ : Basis (Fin (r + q)) ℤ B₀}
    {y₃ : Basis (Fin (r + t)) ℤ A₁} {y₄ : Basis (Fin (t + e)) ℤ C₁} {y₅ : Basis (Fin e) ℤ B₁}
    (H : Corresponds f₀ g₀ δ f₁ g₁ y₀ y₁ y₂ y₃ y₄ y₅) (h₀ : Injective f₀) (h₁ : Exact f₀ g₀)
    (h₂ : Exact g₀ δ) (h₃ : Exact δ f₁) (h₄ : Exact f₁ g₁) (h₅ : Surjective g₁) :
    ∃ (x₀ : Basis (Fin p) ℤ A₀) (x₁ : Basis (Fin (p + q)) ℤ C₀) (x₂ : Basis (Fin (r + q)) ℤ B₀)
      (x₃ : Basis (Fin (r + t)) ℤ A₁) (x₄ : Basis (Fin (t + e)) ℤ C₁) (x₅ : Basis (Fin e) ℤ B₁),
      (∀ k, f₀ (x₀ k) = x₁ (k.castAdd q)) ∧ (∀ k : Fin q, g₀ (x₁ (k.natAdd p)) = x₂ (k.natAdd r)) ∧
      (∀ k : Fin r, δ (x₂ (k.castAdd q)) = x₃ (k.castAdd t)) ∧
      (∀ k : Fin t, f₁ (x₃ (k.natAdd r)) = x₄ (k.castAdd e)) ∧
      (∀ k, g₁ (x₄ (k.natAdd t)) = x₅ k) ∧
      x₁.det y₁ * x₄.det y₄ = x₂.det y₂ * x₅.det y₅ * (x₀.det y₀ * x₃.det y₃) := by
  have := Module.Finite.of_basis y₀
  have := Module.Finite.of_basis y₁
  have := Module.Finite.of_basis y₂
  have := Module.Finite.of_basis y₃
  have := Module.Finite.of_basis y₅
  have := Module.Free.of_basis y₀
  have := Module.Free.of_basis y₂
  have := Module.Free.of_basis y₃
  have := Module.Free.of_basis y₄
  have := Module.Free.of_basis y₅
  obtain ⟨p', q', r', t', e', x₀, x₃, x₂, x₅, x₁, x₄, k₀, k₁, k₂, k₃, k₄⟩ :=
    exists_bases_of_exact h₀ h₁ h₂ h₃ h₄ h₅
  obtain rfl := Fin.equiv_iff_eq.1 ⟨y₀.indexEquiv x₀⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨y₅.indexEquiv x₅⟩
  obtain rfl := Nat.add_left_cancel (Fin.equiv_iff_eq.1 ⟨y₁.indexEquiv x₁⟩)
  obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨y₄.indexEquiv x₄⟩)
  obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨y₂.indexEquiv x₂⟩)
  exact ⟨x₀, x₁, x₂, x₃, x₄, x₅, k₀, k₁, k₂, k₃, k₄, congrArg Units.val (H.unit_det_eq_of_adapted
    h₁.apply_apply_eq_zero h₂.apply_apply_eq_zero h₃.apply_apply_eq_zero h₄.apply_apply_eq_zero
    k₀ k₁ k₂ k₃ k₄)⟩

end Value

end RefinedNotions.DeterminantSequence

end
