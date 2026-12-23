import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Restriction of singular cochains to a subspace

Let `S` be a subset of a topological space `X`.  The inclusion of the subspace `S` pulls singular
cochains of `X` back to singular cochains of `S`.  This file describes the cochains of `X` whose
restriction to `S` vanishes, the relative cochains of the pair `(X, S)`, in terms of the singular
simplices of `X`: they are the cochains that vanish on every singular simplex with image in `S`.

## Main results

* `AlgebraicTopology.exists_map_restrict_eq`: a singular simplex of `X` with image in `S` comes
  from a singular simplex of the subspace `S`.
* `AlgebraicTopology.singularCochainMap_restrict_eq_zero_iff`: the restriction of a cochain to
  `S` vanishes exactly when the cochain vanishes on the simplices with image in `S`.
* `AlgebraicTopology.singularCochainMap_restrict_empty`: every cochain restricts to zero on the
  empty subspace.
* `AlgebraicTopology.singularCochainMap_restrict_eq_zero_iff_of_forall_mem`: a cochain that
  restricts to zero on a subset containing every point is zero.
* `AlgebraicTopology.singularCochainMap_restrict_zero_eq_zero_iff`: in degree `0`, the
  restriction vanishes exactly when the cochain vanishes at the points of `S`.
* `AlgebraicTopology.singularCochainMap_restrict_singularCoboundary_zero`: the coboundary of a
  `0`-cochain restricts to zero on a subspace in which paths are constant.
* `AlgebraicTopology.not_exists_restrict_eq_zero_and_singularCoboundary_eq`: a `0`-cochain with
  different values at two points of `S` joined in `X` has no primitive-preserving replacement
  that vanishes on `S`; this is why the connecting homomorphism of a pair can be non-zero.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- The singular simplex of the subspace `S` pushed into `X` by the inclusion has the same
underlying map, followed by the inclusion. -/
theorem toMap_map_restrict (S : Set X) (n : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌) (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap
        ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app (op ⦋n⦌) τ) s =
      (SingularSimplex.toMap τ s : X) :=
  rfl

/-- A singular simplex of `X` whose image lies in the subset `S` is the image of a singular
simplex of the subspace `S` under the inclusion. -/
theorem exists_map_restrict_eq {S : Set X} {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (h : ∀ s, SingularSimplex.toMap σ s ∈ S) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌,
      (TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app (op ⦋n⦌) τ = σ := by
  refine ⟨SingularSimplex.ofMap ⟨fun s => ⟨SingularSimplex.toMap σ s, h s⟩,
    (SingularSimplex.toMap σ).continuous.subtype_mk h⟩, SingularSimplex.ext_toMap fun s => ?_⟩
  rw [toMap_map_restrict, SingularSimplex.toMap_ofMap]
  rfl

variable (R) in
/-- The restriction of a singular cochain of `X` to the subspace `S` vanishes exactly when the
cochain vanishes on every singular simplex of `X` whose image lies in `S`. -/
theorem singularCochainMap_restrict_eq_zero_iff {S : Set X} {n : ℕ}
    {φ : singularCochain X A n} :
    singularCochainMap R A n ((ContinuousMap.id X).restrict S) φ = 0 ↔
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
        (∀ s, SingularSimplex.toMap σ s ∈ S) → φ σ = 0 := by
  constructor
  · intro h σ hσ
    obtain ⟨τ, rfl⟩ := exists_map_restrict_eq σ hσ
    exact congrFun h τ
  · intro h
    funext τ
    rw [singularCochainMap_apply]
    exact h _ fun s => by
      rw [toMap_map_restrict]
      exact (SingularSimplex.toMap τ s).2

variable (R) in
/-- Every singular cochain restricts to zero on the empty subspace, which has no singular
simplices. -/
theorem singularCochainMap_restrict_empty (n : ℕ) (φ : singularCochain X A n) :
    singularCochainMap R A n ((ContinuousMap.id X).restrict (∅ : Set X)) φ = 0 := by
  rw [singularCochainMap_restrict_eq_zero_iff]
  intro σ hσ
  obtain ⟨s⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  exact (hσ s).elim

variable (R) in
/-- A singular cochain whose restriction to a subset containing every point vanishes is zero. -/
theorem singularCochainMap_restrict_eq_zero_iff_of_forall_mem {S : Set X} (hS : ∀ x, x ∈ S)
    {n : ℕ} {φ : singularCochain X A n} :
    singularCochainMap R A n ((ContinuousMap.id X).restrict S) φ = 0 ↔ φ = 0 := by
  rw [singularCochainMap_restrict_eq_zero_iff]
  constructor
  · intro h
    funext σ
    exact h σ fun s => hS _
  · rintro rfl σ -
    rfl

variable (R) in
/-- In degree `0` the restriction of a cochain to the subspace `S` vanishes exactly when the
cochain vanishes at every point of `S`. -/
theorem singularCochainMap_restrict_zero_eq_zero_iff {S : Set X} {φ : singularCochain X A 0} :
    singularCochainMap R A 0 ((ContinuousMap.id X).restrict S) φ = 0 ↔
      ∀ x ∈ S, φ (SingularSimplex.vertexAt x) = 0 := by
  rw [singularCochainMap_restrict_eq_zero_iff]
  constructor
  · intro h x hx
    refine h _ fun s => ?_
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
    exact hx
  · intro h σ hσ
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    refine h a ?_
    have := hσ default
    rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at this

variable (R) in
/-- The coboundary of a `0`-cochain of `X` restricts to zero on every subspace `S` in which two
points joined by a path are equal, such as a discrete subspace: a singular `1`-simplex of `S`
has equal ends. -/
theorem singularCochainMap_restrict_singularCoboundary_zero {S : Set X}
    (hS : ∀ x y : S, Joined x y → x = y) (ψ : singularCochain X A 0) :
    singularCochainMap R A 1 ((ContinuousMap.id X).restrict S) (singularCoboundary R X A 0 ψ) =
      0 := by
  rw [singularCochainMap_singularCoboundary]
  funext τ
  obtain ⟨a, b, γ, -, h1, h0⟩ := SingularSimplex.exists_path_δ τ
  rw [singularCoboundary_zero_apply, h1, h0, hS a b ⟨γ⟩, sub_self]
  rfl

variable (R) in
/-- Let `a` and `b` be points of `S` that are joined by a path in `X`, and let `ψ` be a
`0`-cochain of `X` with different values at `a` and `b`.  Then no `0`-cochain that restricts to
zero on `S` has the same coboundary as `ψ`. -/
theorem not_exists_restrict_eq_zero_and_singularCoboundary_eq {S : Set X} {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) (hab : Joined a b) (ψ : singularCochain X A 0)
    (hψ : ψ (SingularSimplex.vertexAt a) ≠ ψ (SingularSimplex.vertexAt b)) :
    ¬ ∃ χ : singularCochain X A 0,
      singularCochainMap R A 0 ((ContinuousMap.id X).restrict S) χ = 0 ∧
        singularCoboundary R X A 0 χ = singularCoboundary R X A 0 ψ := by
  rintro ⟨χ, hχ, hδ⟩
  rw [singularCochainMap_restrict_zero_eq_zero_iff] at hχ
  have hcoc : ψ - χ ∈ singularCocyclesB R X A 0 := by
    rw [mem_singularCocycles_iff, map_sub, hδ, sub_self]
  have h := (mem_singularCocycles_zero_iff (R := R)).1 hcoc a b hab
  rw [Pi.sub_apply, Pi.sub_apply, hχ a ha, hχ b hb, sub_zero, sub_zero] at h
  exact hψ h

end AlgebraicTopology
