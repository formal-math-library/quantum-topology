/-
The coefficient of the standard simplex in a chain of the simplex modulo its boundary.
-/
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.SimplexClass

/-!
# The standard simplex modulo its boundary

A continuous surjection of the standard simplex to a Hausdorff space that identifies nothing but
points of the boundary is, as a singular simplex, no torsion element of the local homology at an
interior point.

## Main results

* `SingularSubdivision.exists_eq_zero_of_smul_eq_sbdry_add`: a multiple of this simplex that is a
  boundary up to simplices which miss the image of the point is zero.
-/

open Set AlgebraicTopology CategoryTheory Finsupp

noncomputable section

universe u

namespace SingularSubdivision

/-- The contraction of the standard simplex towards its barycentre to half its size. -/
def halfContraction (d : ℕ) : C(Splx d × unitInterval, Splx d) where
  toFun p := ⟨(1 - (p.2 : ℝ) / 2) • (p.1 : Fin (d + 1) → ℝ) +
      ((p.2 : ℝ) / 2) • ((stdSimplex.barycenter : Splx d) : Fin (d + 1) → ℝ),
    convex_stdSimplex ℝ _ p.1.2 (stdSimplex.barycenter : Splx d).2
      (by linarith [p.2.2.2]) (by linarith [p.2.2.1]) (by ring)⟩
  continuous_toFun := by fun_prop

theorem halfContraction_apply (d : ℕ) (x : Splx d) (s : unitInterval) (i : Fin (d + 1)) :
    halfContraction d (x, s) i = (1 - (s : ℝ) / 2) * x i + (s : ℝ) / 2 * ((d : ℝ) + 1)⁻¹ := by
  show (1 - (s : ℝ) / 2) * x i + (s : ℝ) / 2 * (Fintype.card (Fin (d + 1)) : ℝ)⁻¹ = _
  simp

theorem halfContraction_zero (d : ℕ) (x : Splx d) : halfContraction d (x, 0) = x := by
  ext i
  rw [halfContraction_apply]
  simp

/-- **The simplex modulo its boundary.**  The standard simplex of dimension `d + 1` has an interior
point `q` with the following property.  If a continuous surjection `K` of the simplex to a Hausdorff
space identifies nothing but points of the boundary, and a multiple of the singular simplex `K` is a
boundary up to simplices which miss `K q`, then the factor is zero. -/
theorem exists_eq_zero_of_smul_eq_sbdry_add (d : ℕ) :
    ∃ q : Splx (d + 1), (∀ i, 0 < q i) ∧
      ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] (K : C(Splx (d + 1), Y)),
        Function.Surjective K →
        (∀ x y, K x = K y → x = y ∨ ((∃ i, x i = 0) ∧ ∃ i, y i = 0)) →
        ∀ (m : ℤ) (b : SChain Y (d + 2)) (e : SChain Y (d + 1)),
          (∀ τ ∈ e.support, K q ∉ range τ) → m • single K 1 = sbdry Y (d + 1) b + e → m = 0 := by
  obtain ⟨b₀, hb₀, hloc⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{u} d
  have hb₀' : ∀ i, 0 < b₀ i := fun i => (stdSimplex.zero_le b₀ i).lt_of_ne' (hb₀ i)
  set h := halfContraction (d + 1)
  have hc : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
  set q := h (b₀, 1) with hq
  have hqi : ∀ i, q i = b₀ i / 2 + (((d + 1 : ℕ) : ℝ) + 1)⁻¹ / 2 := fun i => by
    rw [hq, halfContraction_apply]
    show (1 - (1 : ℝ) / 2) * _ + (1 : ℝ) / 2 * _ = _
    ring
  have hq0 : ∀ i, 0 < q i := fun i => by
    rw [hqi]
    linarith [hb₀' i]
  refine ⟨q, hq0, fun {Y} _ _ K hK hKinj m b e he hm => ?_⟩
  have hface : ∀ i, range (face d i) ⊆ {x : Splx (d + 1) | ∃ i, x i = 0} := by
    rintro i _ ⟨t, rfl⟩
    exact ⟨i, stdFace_apply_self i t⟩
  have hKq : ∀ x, K x = K q → x = q := fun x hx =>
    (hKinj x q hx).resolve_right fun ⟨_, i, hi⟩ => (hq0 i).ne' hi
  set K₁ : C(Splx (d + 1), Y) :=
    K.comp (h.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))) with hK₁
  have hK₁b : K₁ b₀ = K q := rfl
  -- the half-sized simplex has the same class
  have hH₁ : MapsTo (K.comp h) ({x | ∃ i, x i = 0} ×ˢ univ) {K q}ᶜ := by
    rintro ⟨x, s⟩ ⟨⟨i, hi⟩, -⟩ hx
    have hxi := congrArg (fun z : Splx (d + 1) => z i) (hKq _ hx)
    simp only [h, halfContraction_apply, hi, hqi] at hxi
    nlinarith [hb₀' i, s.2.2]
  have hH₂ : MapsTo (K.comp ContinuousMap.fst : C(Splx (d + 1) × unitInterval, Y))
      ({x | ∃ i, x i = 0} ×ˢ univ) {K q}ᶜ := by
    rintro ⟨x, s⟩ ⟨⟨i, hi⟩, -⟩ hx
    have hxq : x = q := hKq _ hx
    exact (hq0 i).ne' (hxq ▸ hi)
  obtain ⟨b₁, e₁, h₁, he₁⟩ := exists_eq_sbdry_add_of_homotopy hface (K.comp h)
    (K.comp ContinuousMap.fst) (Or.inr ⟨hH₁, hH₂⟩) (H₀ := K) (H₁ := K₁) (K₀ := K) (K₁ := K)
    (fun x => congrArg K (halfContraction_zero _ x)) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  -- the half-sized simplex is embedded, and a neighbourhood of its point
  have hh : ∀ x i, h (x, 1) i = x i / 2 + (((d + 1 : ℕ) : ℝ) + 1)⁻¹ / 2 := fun x i => by
    rw [halfContraction_apply]
    show (1 - (1 : ℝ) / 2) * _ + (1 : ℝ) / 2 * _ = _
    ring
  have hemb : Topology.IsEmbedding K₁ := by
    refine (K₁.continuous.isClosedEmbedding fun x y hxy => ?_).isEmbedding
    rcases hKinj _ _ hxy with hxy | ⟨⟨i, hi⟩, -⟩
    · ext i
      have := (hh x i).symm.trans ((congrArg (fun z : Splx (d + 1) => z i) hxy).trans (hh y i))
      linarith
    · have := (hh x i).symm.trans hi
      linarith [stdSimplex.zero_le x i]
  have hnhds : range K₁ ∈ nhds (K₁ b₀) := by
    set O : Set (Splx (d + 1)) := {x | ∀ i, (((d + 1 : ℕ) : ℝ) + 1)⁻¹ / 2 < x i} with hO
    have hOopen : IsOpen O := by
      simp only [hO, ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        ((continuous_apply i).comp continuous_subtype_val)
    refine Filter.mem_of_superset
      ((K.continuous.isClosedMap _ hOopen.isClosed_compl).isOpen_compl.mem_nhds (x := K₁ b₀) ?_) ?_
    · rintro ⟨x, hx, hxq⟩
      refine hx fun i => ?_
      rw [hKq x hxq, hqi]
      linarith [hb₀' i]
    · intro y hy
      obtain ⟨x, rfl⟩ := hK y
      have hx : x ∈ O := by
        by_contra hx
        exact hy ⟨x, hx, rfl⟩
      refine ⟨⟨fun i => 2 * x i - (((d + 1 : ℕ) : ℝ) + 1)⁻¹, fun i => by linarith [hx i], ?_⟩, ?_⟩
      · have hd : ((d + 1 : ℕ) : ℝ) + 1 ≠ 0 := (inv_pos.1 hc).ne'
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ (d + 1),
          mul_inv_cancel₀ hd]
        norm_num
      · refine congrArg K (Subtype.ext (funext fun i => (hh _ i).trans ?_))
        show (2 * x i - _) / 2 + _ = x i
        ring
  have hz : ∀ τ ∈ (sbdry Y d (single K₁ 1)).support, range τ ⊆ {K q}ᶜ :=
    range_subset_of_mem_support_sbdry_single fun i => by
      rintro _ ⟨t, rfl⟩
      exact hH₁ (x := (face d i t, 1)) ⟨hface i (mem_range_self t), mem_univ _⟩
  have h0 : relativeClass {K q}ᶜ (m • single K₁ 1) = 0 := by
    refine (relativeClass_eq_zero_iff _ fun τ hτ => ?_).2 ⟨b + m • b₁, e + m • e₁, ?_,
      range_subset_of_mem_support_add (fun τ hτ y hy hyq => he τ hτ (hyq ▸ hy))
        fun τ hτ => he₁ τ (support_smul hτ)⟩
    · rw [map_zsmul] at hτ
      exact hz τ (support_smul hτ)
    · rw [sub_self, sub_zero, sub_eq_iff_eq_add] at h₁
      rw [h₁, smul_add, hm, smul_add, map_add, map_zsmul]
      abel
  have h2 : relativeClass {K q}ᶜ (m • single K₁ 1) = m • relativeClass {K q}ᶜ (single K₁ 1) := by
    rw [relativeClass, map_zsmul, map_zsmul]
    refine Eq.trans ?_ ((cycleClass_smul ℤ (d + 1) m _ (isCycle_univChain _ hz)).trans
      (int_smul_eq_zsmul _ _ _))
    exact congrArg _ (int_smul_eq_zsmul _ _ _).symm
  refine (hloc K₁ hemb hnhds).injective ?_
  show m • _ = (0 : ℤ) • _
  rw [zero_smul, ← relativeClass_single]
  exact h2.symm.trans h0

end SingularSubdivision
