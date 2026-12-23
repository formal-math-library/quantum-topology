import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Count
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Every triangulation of an ideal triangle is one face with three sides

The boundary of an ideal triangle is a circle with three marked points, so there are at least three
boundary edges. As a simply connected surface has fewer edges than faces and marked points
together, there is one face, and its sides are three different boundary edges.
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Canon

/-- Preconnected sets covering the unit circle less three points, none of which they contain, are
at least three. -/
theorem three_le_card_of_circle_cover {ι : Type*} [Fintype ι] {p₀ p₁ p₂ : ℂ}
    (h₀ : ‖p₀‖ = 1) (h₁ : ‖p₁‖ = 1) (h₂ : ‖p₂‖ = 1) (h₀₁ : p₁ ≠ p₀) (h₀₂ : p₂ ≠ p₀)
    (h₁₂ : p₁ ≠ p₂) (C : ι → Set ℂ) (hC : ∀ i, IsPreconnected (C i))
    (hsub : ∀ i, C i ⊆ sphere 0 1 \ {p₀, p₁, p₂})
    (hcov : sphere (0 : ℂ) 1 \ {p₀, p₁, p₂} ⊆ ⋃ i, C i) : 3 ≤ Fintype.card ι := by
  have hne : p₀ ≠ 0 := fun h => by simp [h] at h₀
  let θ : ℂ → ℝ := fun z => Complex.arg (-(z / p₀))
  have hexp : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (θ z * Complex.I) = -(z / p₀) := fun z hz => by
    have := Complex.norm_mul_exp_arg_mul_I (-(z / p₀))
    rwa [norm_neg, norm_div, hz, h₀, div_one, Complex.ofReal_one, one_mul] at this
  have hinj : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → θ z = θ w → z = w := fun z w hz hw h => by
    have h' := (hexp z hz).symm.trans ((congrArg (fun t : ℝ => Complex.exp (t * Complex.I)) h).trans
      (hexp w hw))
    have h'' := neg_injective h'
    field_simp at h''
    exact h''
  have hlt : ∀ z : ℂ, ‖z‖ = 1 → z ≠ p₀ → θ z ∈ Ioo (-Real.pi) Real.pi := fun z hz hz₀ =>
    ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun h => hz₀
      (hinj z p₀ hz h₀ (h.trans (by simp [θ, div_self hne])))⟩
  have hcont : ∀ z : ℂ, ‖z‖ = 1 → z ≠ p₀ → ContinuousAt θ z := fun z hz hz₀ => by
    refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨(hlt z hz hz₀).2.ne,
      neg_ne_zero.2 (div_ne_zero (fun h => by simp [h] at hz) hne)⟩)).comp
        (f := fun w : ℂ => -(w / p₀)) ?_
    exact ((continuous_id.div_const p₀).neg).continuousAt
  have hsurj : ∀ t ∈ Ioo (-Real.pi) Real.pi, ∃ z : ℂ, ‖z‖ = 1 ∧ θ z = t := fun t ht => by
    refine ⟨-(p₀ * Complex.exp (t * Complex.I)), by simp [h₀, Complex.norm_exp], ?_⟩
    show Complex.arg (-(-(p₀ * Complex.exp (t * Complex.I)) / p₀)) = t
    rw [neg_div, neg_neg, mul_div_cancel_left₀ _ hne, Complex.arg_exp]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
    exact (toIocMod_eq_self _).2 ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  have hne' : θ p₁ ≠ θ p₂ := fun h => h₁₂ (hinj p₁ p₂ h₁ h₂ h)
  let a : ℝ := min (θ p₁) (θ p₂)
  let b : ℝ := max (θ p₁) (θ p₂)
  have hab : a < b := min_lt_max.2 hne'
  have ha : -Real.pi < a := lt_min (hlt p₁ h₁ h₀₁).1 (hlt p₂ h₂ h₀₂).1
  have hb : b < Real.pi := max_lt (hlt p₁ h₁ h₀₁).2 (hlt p₂ h₂ h₀₂).2
  let t : Fin 3 → ℝ := ![(-Real.pi + a) / 2, (a + b) / 2, (b + Real.pi) / 2]
  have ht : ∀ k, t k ∈ Ioo (-Real.pi) Real.pi ∧ t k ≠ θ p₁ ∧ t k ≠ θ p₂ := fun k => by
    have hor : (θ p₁ = a ∧ θ p₂ = b) ∨ (θ p₁ = b ∧ θ p₂ = a) :=
      (le_total (θ p₁) (θ p₂)).imp (fun h => ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩)
        fun h => ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
    fin_cases k <;> rcases hor with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp only [t, e₁, e₂] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (try simp) <;> (try intro h) <;> linarith
  choose z hz hzt using fun k => hsurj (t k) (ht k).1
  have hzmem : ∀ k, z k ∈ sphere (0 : ℂ) 1 \ {p₀, p₁, p₂} := fun k => by
    refine ⟨mem_sphere_zero_iff_norm.2 (hz k), ?_⟩
    rintro (h | h | h)
    · have := (ht k).1.2
      rw [← hzt k, h] at this
      exact absurd this (by simp [θ, div_self hne])
    · exact (ht k).2.1 (h ▸ (hzt k).symm)
    · exact (ht k).2.2 ((mem_singleton_iff.1 h) ▸ (hzt k).symm)
  choose i hi using fun k => mem_iUnion.1 (hcov (hzmem k))
  refine (Fintype.card_fin 3).symm.trans_le (Fintype.card_le_of_injective i fun j k hjk => ?_)
  have hsub' : ∀ w ∈ C (i j), ‖w‖ = 1 ∧ w ≠ p₀ ∧ w ≠ p₁ ∧ w ≠ p₂ := fun w hw =>
    ⟨mem_sphere_zero_iff_norm.1 (hsub _ hw).1, fun h => (hsub _ hw).2 (Or.inl h),
      fun h => (hsub _ hw).2 (Or.inr (Or.inl h)), fun h => (hsub _ hw).2 (Or.inr (Or.inr h))⟩
  have himg : IsPreconnected (θ '' C (i j)) := (hC _).image θ fun w hw =>
    (hcont w (hsub' w hw).1 (hsub' w hw).2.1).continuousWithinAt
  have hav : ∀ s, s = θ p₁ ∨ s = θ p₂ → s ∉ θ '' C (i j) := by
    rintro s hs ⟨w, hw, rfl⟩
    rcases hs with h | h
    · exact (hsub' w hw).2.2.1 (hinj w p₁ (hsub' w hw).1 h₁ h)
    · exact (hsub' w hw).2.2.2 (hinj w p₂ (hsub' w hw).1 h₂ h)
  have hord := himg.ordConnected.uIcc_subset ⟨z j, hi j, hzt j⟩
    ⟨z k, hjk ▸ hi k, hzt k⟩
  have hA : a = θ p₁ ∨ a = θ p₂ := min_choice _ _
  have hB : b = θ p₁ ∨ b = θ p₂ := max_choice _ _
  by_contra hne₃
  have hmem : ∀ s, min (t j) (t k) ≤ s → s ≤ max (t j) (t k) → s ∈ θ '' C (i j) :=
    fun s h h' => hord ⟨h, h'⟩
  have hcases : (min (t j) (t k) ≤ a ∧ a ≤ max (t j) (t k)) ∨
      (min (t j) (t k) ≤ b ∧ b ≤ max (t j) (t k)) := by
    fin_cases j <;> fin_cases k <;> simp [t] at hne₃ ⊢ <;>
      first
        | left; constructor <;> (first | left; linarith | right; linarith)
        | right; constructor <;> (first | left; linarith | right; linarith)
  rcases hcases with h | h
  · exact hav a hA (hmem a h.1 h.2)
  · exact hav b hB (hmem b h.1 h.2)

namespace MarkedSurface.IsIdealTriangle

variable {S : MarkedSurface}

/-- An ideal triangle has at least three boundary edges. -/
theorem three_le_ncard_boundary (h : S.IsIdealTriangle) (T : IdealTriangulation S) :
    3 ≤ {i | (T.edge i).IsBoundary}.ncard := by
  classical
  obtain ⟨e⟩ := h.1
  let L := Complex.orthonormalBasisOneI.repr
  let e' : Metric.closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype fun z => by simp
  have hbd : ∀ x : S.carrier,
      x ∈ S.boundary ↔ ‖((e x : Metric.closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by
    intro x
    show x ∈ (𝓡∂ 2).boundary S.carrier ↔ _
    rw [← manifoldBoundary_eq_boundary, ← (e.trans e').injective.mem_set_image,
      image_manifoldBoundary, mem_manifoldBoundary_closedBall_iff]
    show ‖L (e x : ℂ)‖ = 1 ↔ _
    rw [L.norm_map]
  let g : S.carrier → ℂ := fun x => (e x : ℂ)
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have hgi : Function.Injective g := fun x y hxy => e.injective (Subtype.ext hxy)
  obtain ⟨x₀, x₁, x₂, h₀₁, h₀₂, h₁₂, hM⟩ := Finset.card_eq_three.1 h.2.2
  have hnorm : ∀ x ∈ S.marked, ‖g x‖ = 1 := fun x hx => (hbd x).1 (h.2.1 hx)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine three_le_card_of_circle_cover (hnorm x₀ (by simp [hM])) (hnorm x₁ (by simp [hM]))
    (hnorm x₂ (by simp [hM])) (hgi.ne h₀₁.symm) (hgi.ne h₀₂.symm) (hgi.ne h₁₂)
    (fun i : {i | (T.edge i).IsBoundary} => g '' (T.edge i.1).inner) (fun i => ?_) (fun i => ?_) ?_
  · exact (isPreconnected_Ioo.image _ ((T.edge i.1).continuousOn.mono Ioo_subset_Icc_self)).image g
      hg.continuousOn
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 ((hbd y).1 (i.2 hy)), ?_⟩
    obtain ⟨s, hs, rfl⟩ := hy
    have hn := (T.edge i.1).notMem_marked s hs
    rw [hM] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rintro (h' | h' | h')
    exacts [hn.1 (hgi h'), hn.2.1 (hgi h'), hn.2.2 (hgi h')]
  · rintro w ⟨hw, hwP⟩
    obtain ⟨x, rfl⟩ : ∃ x, g x = w :=
      ⟨e.symm ⟨w, sphere_subset_closedBall hw⟩, by simp [g]⟩
    have hxb : x ∈ S.boundary := (hbd x).2 (mem_sphere_zero_iff_norm.1 hw)
    have hint : x ∉ S.interior := fun h' =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left h' hxb
    rcases T.cover x with hx | ⟨i, hi⟩ | ⟨f, v, hv, rfl⟩
    · rw [hM] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [absurd (Or.inl rfl) hwP, absurd (Or.inr (Or.inl rfl)) hwP,
        absurd (Or.inr (Or.inr rfl)) hwP]
    · exact mem_iUnion.2 ⟨⟨i, (T.edge i).isInterior_or_isBoundary.resolve_left
        fun h' => hint (h' hi)⟩, x, hi, rfl⟩
    · exact absurd (T.face_mem_interior f hv) hint

/-- Every triangulation of an ideal triangle is one face with three different sides. -/
theorem numFaces_eq_one_and_side_injective (h : S.IsIdealTriangle) (T : IdealTriangulation S) :
    T.numFaces = 1 ∧ ∀ f, Function.Injective (T.side f) := by
  classical
  obtain ⟨e⟩ := h.1
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace S.carrier := e.contractibleSpace
  have hlt := T.numEdges_lt
  rw [h.2.2] at hlt
  let B := Finset.univ.filter fun i => (T.edge i).IsBoundary
  have hB : 3 ≤ B.card := by
    refine (h.three_le_ncard_boundary T).trans_eq ?_
    rw [← Set.ncard_coe_finset]
    simp [B]
  let c : Fin T.numEdges → ℕ := fun i =>
    (Finset.univ.filter fun p : Fin T.numFaces × Fin 3 => T.side p.1 p.2 = i).card
  have hc : ∀ i, c i + (if (T.edge i).IsBoundary then 1 else 0) = 2 := fun i => by
    have hcn : {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i}.ncard = c i :=
      (congrArg Set.ncard (by ext; simp)).trans (Set.ncard_coe_finset _)
    split_ifs with hb
    · rw [← hcn, T.ncard_boundary i hb]
    · rw [← hcn, T.ncard_interior i ((T.edge i).isInterior_or_isBoundary.resolve_right hb)]
  have hsum : 3 * T.numFaces + B.card = 2 * T.numEdges := by
    have h₁ : ∑ i, c i = Fintype.card (Fin T.numFaces × Fin 3) :=
      (Finset.card_eq_sum_card_fiberwise fun p _ => Finset.mem_univ _).symm.trans Finset.card_univ
    have h₂ : ∑ i, (c i + if (T.edge i).IsBoundary then 1 else 0) = 2 * T.numEdges := by
      simp [hc, mul_comm]
    rw [Finset.sum_add_distrib, h₁, Finset.sum_boole] at h₂
    simpa [B, mul_comm] using h₂
  have hBE : B.card ≤ T.numEdges := (Finset.card_le_univ B).trans_eq (Fintype.card_fin _)
  have hF : T.numFaces = 1 := by omega
  refine ⟨hF, fun f => ?_⟩
  have hE : T.numEdges = 3 := by omega
  have hs : Function.Surjective (T.side f) := fun i => by
    obtain ⟨⟨f', n⟩, hfn⟩ := Finset.card_pos.1 (show 0 < c i by
      have := hc i
      split_ifs at this <;> omega)
    rw [show f' = f from Fin.ext (by omega)] at hfn
    exact ⟨n, (Finset.mem_filter.1 hfn).2⟩
  exact ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hs, by simp [hE]⟩).1

end MarkedSurface.IsIdealTriangle

end Canon

end
