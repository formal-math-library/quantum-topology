import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.StatementNotions.PLPolytope.Polyhedron
import Canon.Lemmas.StatementNotions.PLTopology.Affine

/-!
# Piecewise-linear functions on polytopes

A piecewise-linear map on a polytope is affine on each of finitely many smaller polytopes.  So a
nonnegative piecewise-linear function bounds, up to a factor, all piecewise-linear functions that
vanish with it.

## Main results

* `PLBlob.IsPolytope.exists_pieces`: the smaller polytopes.
* `PLBlob.IsPolytope.exists_forall_le_mul`: the bound.
-/

open Set LowDimensionalTopology.Tower PLTopology

namespace PLBlob.IsPolytope

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {P : Set V}

/-- A piecewise-linear map on a polytope is affine on each of finitely many smaller ones. -/
theorem exists_pieces (hP : IsPolytope P) {f : V → W} (hf : IsPLOn f P) :
    ∃ T : Finset (Finset V), P = ⋃ s ∈ T, convexHull ℝ (s : Set V) ∧
      ∀ s ∈ T, ∃ a : V →ᵃ[ℝ] W, EqOn f a (convexHull ℝ (s : Set V)) := by
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨hc, A, hA⟩ := hf
  have hp : HasPiecesOn A.card f (convexHull ℝ (S : Set V)) :=
    ⟨fun i => (A.equivFin.symm i).1, fun x hx => by
      obtain ⟨a, ha, h⟩ := hA x hx
      exact ⟨A.equivFin ⟨a, ha⟩, by simpa using h⟩⟩
  obtain ⟨φ, hφ⟩ := hp.exists_functions
  obtain ⟨T, -, hT, -, hun, -⟩ := exists_complex_of_hulls (fun _ : Unit => S) (fun _ => le_rfl) φ
  rw [iUnion_const] at hun
  refine ⟨T, hun, fun s hs => ?_⟩
  obtain ⟨-, -, -, -, a, ha, hsign⟩ := hT s hs
  have hsP : convexHull ℝ (s : Set V) ⊆ convexHull ℝ (S : Set V) :=
    hun ▸ subset_iUnion₂_of_subset s hs subset_rfl
  exact exists_affine_of_signs hφ (convex_convexHull ℝ _) hsP (hc.mono hsP)
    (subset_convexHull ℝ _ ha) fun x hx => (hsign x hx).1

/-- A nonnegative piecewise-linear function bounds, up to a factor, those that vanish with it. -/
theorem exists_forall_le_mul (hP : IsPolytope P) {f g : V → ℝ} (hf : IsPLOn f P) (hg : IsPLOn g P)
    (h0 : ∀ x ∈ P, 0 ≤ f x) (h : ∀ x ∈ P, f x = 0 → g x ≤ 0) :
    ∃ C : ℝ, ∀ x ∈ P, g x ≤ C * f x := by
  obtain ⟨T, rfl, hT⟩ := hP.exists_pieces (hf.prodMk hg)
  obtain ⟨C, hC⟩ := ((T.finite_toSet.biUnion fun s _ => s.finite_toSet).image
    fun v => g v / f v).bddAbove
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨s, hs, hx'⟩ := mem_iUnion₂.1 hx
  obtain ⟨a, ha⟩ := hT s hs
  let l : ℝ × ℝ →ₗ[ℝ] ℝ := .snd ℝ ℝ ℝ - C • .fst ℝ ℝ ℝ
  have hl (y) (hy : y ∈ convexHull ℝ (s : Set V)) : l (a y) = g y - C * f y := by
    rw [← ha hy]
    rfl
  refine sub_nonpos.1 ((hl x hx').symm.trans_le (convexHull_min (fun v hv => ?_)
    ((convex_halfSpace_le l.isLinear 0).affine_preimage a) hx'))
  have hv' := subset_convexHull ℝ (s : Set V) hv
  have hvP : v ∈ ⋃ s ∈ T, convexHull ℝ (s : Set V) := mem_biUnion hs hv'
  refine (hl v hv').trans_le (sub_nonpos.2 ?_)
  rcases (h0 v hvP).eq_or_lt with h' | h'
  · exact (h v hvP h'.symm).trans_eq (by rw [← h', mul_zero])
  · exact (div_le_iff₀ h').1 (hC (mem_image_of_mem _ (mem_biUnion hs hv)))

end PLBlob.IsPolytope
