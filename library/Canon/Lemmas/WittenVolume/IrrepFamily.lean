/-
Complete families of irreducible representations and approximate units at the identity.
-/
import Canon.Lemmas.WittenVolume.MatrixAverage

/-!
# Irreducible families and approximate units

* `WittenVolume.IsIrrepSystem π`: the matrix representations `π j` are irreducible, no two of
  them are equivalent, and every irreducible one is equivalent to one of them.
* `WittenVolume.exists_irrepSystem`: such a family exists.
* `WittenVolume.IsApproxUnit μ χ`: nonnegative continuous functions of integral one whose
  supports shrink to the identity.
-/

open Matrix MeasureTheory Filter Topology

noncomputable section

namespace WittenVolume

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Two matrix representations are equivalent if a bijective matrix intertwines them. -/
def AreEquivalent {d e : ℕ} (π : G →* Matrix (Fin d) (Fin d) ℂ)
    (σ : G →* Matrix (Fin e) (Fin e) ℂ) : Prop :=
  ∃ M : Matrix (Fin d) (Fin e) ℂ, (∀ g, π g * M = M * σ g) ∧ Function.Bijective M.mulVec

/-- A complete system of pairwise inequivalent irreducible matrix representations. -/
structure IsIrrepSystem {J : Type*} {d : J → ℕ}
    (π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ) : Prop where
  /-- Every member is irreducible. -/
  irrep : ∀ j, MatrixIrrep (π j)
  /-- Distinct members are inequivalent. -/
  eq_of_areEquivalent : ∀ i j, AreEquivalent (π i) (π j) → i = j
  /-- Every irreducible representation is equivalent to a member. -/
  exists_areEquivalent : ∀ (k : ℕ) (σ : G →* Matrix (Fin k) (Fin k) ℂ), MatrixIrrep σ →
    ∃ j, AreEquivalent (π j) σ

/-- Nonnegative continuous functions of integral one whose supports shrink to `1`. -/
structure IsApproxUnit [MeasurableSpace G] {ι : Type*} (l : Filter ι) (μ : Measure G)
    (χ : ι → G → ℝ) : Prop where
  /-- The functions are continuous. -/
  continuous : ∀ i, Continuous (χ i)
  /-- The functions are nonnegative. -/
  nonneg : ∀ i g, 0 ≤ χ i g
  /-- The integrals are one. -/
  integral_eq_one : ∀ i, ∫ g, χ i g ∂μ = 1
  /-- The supports shrink to the identity. -/
  eventually_eq_zero : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ g ∉ U, χ i g = 0

omit [TopologicalSpace G] in
/-- Equivalent representations have the same degree. -/
theorem AreEquivalent.degree_eq {d e : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ}
    {σ : G →* Matrix (Fin e) (Fin e) ℂ} (h : AreEquivalent π σ) : d = e := by
  obtain ⟨M, -, hM⟩ := h
  simpa using (LinearEquiv.ofBijective M.mulVecLin hM).finrank_eq.symm

omit [TopologicalSpace G] in
/-- A representation is equivalent to itself. -/
theorem AreEquivalent.refl {d : ℕ} (π : G →* Matrix (Fin d) (Fin d) ℂ) : AreEquivalent π π :=
  ⟨1, fun g => by simp, by
    convert Function.bijective_id using 1
    exact funext one_mulVec⟩

omit [TopologicalSpace G] in
/-- A bijective intertwiner between representations is an invertible square matrix after
identifying the degrees. -/
theorem AreEquivalent.exists_inverse {d e : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ}
    {σ : G →* Matrix (Fin e) (Fin e) ℂ} (h : AreEquivalent π σ) :
    ∃ (M : Matrix (Fin d) (Fin e) ℂ) (N : Matrix (Fin e) (Fin d) ℂ),
      (∀ g, π g * M = M * σ g) ∧ M * N = 1 ∧ N * M = 1 := by
  obtain ⟨M, hM, hb⟩ := h
  let E := LinearEquiv.ofBijective M.mulVecLin hb
  refine ⟨M, LinearMap.toMatrix' E.symm.toLinearMap, hM, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => E.apply_symm_apply v
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => E.symm_apply_apply v

omit [TopologicalSpace G] in
/-- Equivalence of representations is symmetric. -/
theorem AreEquivalent.symm {d e : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ}
    {σ : G →* Matrix (Fin e) (Fin e) ℂ} (h : AreEquivalent π σ) : AreEquivalent σ π := by
  obtain ⟨M, N, hM, h1, h2⟩ := h.exists_inverse
  refine ⟨N, fun g => ?_, fun v w hvw => ?_, fun v => ⟨M *ᵥ v, ?_⟩⟩
  · calc σ g * N = (N * M) * (σ g * N) := by rw [h2, Matrix.one_mul]
      _ = N * (M * σ g) * N := by simp only [Matrix.mul_assoc]
      _ = N * π g := by rw [← hM]; simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
  · have := congrArg (M *ᵥ ·) hvw
    simpa [mulVec_mulVec, h1] using this
  · rw [mulVec_mulVec, h2, one_mulVec]

omit [TopologicalSpace G] in
/-- Equivalence of representations is transitive. -/
theorem AreEquivalent.trans {d e f : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ}
    {σ : G →* Matrix (Fin e) (Fin e) ℂ} {τ : G →* Matrix (Fin f) (Fin f) ℂ}
    (h : AreEquivalent π σ) (h' : AreEquivalent σ τ) : AreEquivalent π τ := by
  obtain ⟨M, hM, hb⟩ := h
  obtain ⟨M', hM', hb'⟩ := h'
  refine ⟨M * M', fun g => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc, hM', Matrix.mul_assoc]
  · convert hb.comp hb' using 1
    ext v : 1
    exact (mulVec_mulVec v M M').symm

omit [TopologicalSpace G] in
/-- Equivalent representations have the same character. -/
theorem AreEquivalent.trace_eq {d e : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ}
    {σ : G →* Matrix (Fin e) (Fin e) ℂ} (h : AreEquivalent π σ) (g : G) :
    (π g).trace = (σ g).trace := by
  obtain ⟨M, N, hM, h1, h2⟩ := h.exists_inverse
  calc (π g).trace = (π g * (M * N)).trace := by rw [h1, Matrix.mul_one]
    _ = ((M * σ g) * N).trace := by rw [← Matrix.mul_assoc, hM]
    _ = (σ g).trace := by rw [trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

variable (G) in
/-- Every topological group has a complete system of inequivalent irreducible matrix
representations. -/
theorem exists_irrepSystem : ∃ (J : Type u) (d : J → ℕ)
    (π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ), IsIrrepSystem π := by
  let R := {p : Σ k : ℕ, G →* Matrix (Fin k) (Fin k) ℂ // MatrixIrrep p.2}
  let s : Setoid R :=
    ⟨fun p q => AreEquivalent p.1.2 q.1.2,
      ⟨fun p => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩⟩
  let rep : Quotient s → R := Quotient.out
  let d : Quotient s → ℕ := fun j => (rep j).1.1
  let π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ := fun j => (rep j).1.2
  have hπ : ∀ j, MatrixIrrep (π j) := fun j => (rep j).2
  refine ⟨Quotient s, d, π, ?_⟩
  refine ⟨hπ, ?_, ?_⟩
  · intro i j h
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound h
  · intro k σ hσ
    exact ⟨Quotient.mk s ⟨⟨k, σ⟩, hσ⟩, Quotient.mk_out (s := s) (⟨⟨k, σ⟩, hσ⟩ : R)⟩

end WittenVolume
