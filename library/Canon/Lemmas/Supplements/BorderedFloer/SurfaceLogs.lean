/-
Logarithms of a map of a bordered manifold to the circle on the curves of a diagram.
-/
import Canon.Lemmas.FurtherNotions.TypeDParity.ClosedCore

/-!
# Logarithms on the curves of a diagram

A map of a bordered manifold to the circle, read on the surface of a diagram of the manifold, has
logarithms on the β-circles and on the α-curves, since these bound discs.  The values of the second
at the two ends of an arc differ by the degree of the map along the closed core of its handle.

## Main definitions

* `Supplements.SurfaceLogs.IsLog`: logarithms on the curves of a diagram.

## Main results

* `Supplements.SurfaceLogs.exists_isLog`: the logarithms of a map of the manifold.
-/

open Set Filter Topology Metric Function BorderedFloer BorderedFloer.Gluing
open BorderedFloer.PointedMatchedCircle BorderedFloer.GeneratorCount
open FloerTheory.BorderedUniqueness.NiceCode
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements.SurfaceLogs

/-- Functions on finitely many closed sets that are disjoint in `S` are one function on `S`. -/
theorem exists_glue {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    [Finite ι] {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) {S : Set X} (hS : S ⊆ ⋃ i, C i)
    (hd : ∀ i j, ∀ x ∈ S, x ∈ C i → x ∈ C j → i = j) {g : ι → X → Y}
    (hg : ∀ i, ContinuousOn (g i) (S ∩ C i)) :
    ∃ A : X → Y, ContinuousOn A S ∧ ∀ i, ∀ x ∈ S ∩ C i, A x = g i x := by
  classical
  let A : X → Y := fun x => if h : ∃ i, x ∈ C i then g h.choose x else Classical.arbitrary Y
  have hA : ∀ i, ∀ x ∈ S ∩ C i, A x = g i x := fun i x hx => by
    have h : ∃ i, x ∈ C i := ⟨i, hx.2⟩
    rw [show A x = g h.choose x from dif_pos h, hd _ _ x hx.1 h.choose_spec hx.2]
  refine ⟨A, ?_, hA⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite fun i => ((↑) : S → X) ⁻¹' C i).continuous ?_
    (fun i => (hC i).preimage continuous_subtype_val) fun i => ?_
  · exact eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hS x.2)
      exact mem_iUnion.2 ⟨i, hi⟩
  · exact ((hg i).comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩).congr
      fun x hx => hA i x ⟨x.2, hx⟩

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The functions `B` and `A` are logarithms of the map `F` to the circle on the β-circles and on
the α-curves off the puncture, and `A` is `2π κ q` on the ray of the end `q`; about the puncture the
map is `1`. -/
structure IsLog (H : AnalyticBorderedDiagram Z) (F : C(H.Surface, Circle)) (A B : H.Surface → ℝ)
    (κ : Fin (4 * k) → ℤ) : Prop where
  /-- The logarithm on the β-circles. -/
  beta : ContinuousOn B H.betaSet ∧ ∀ a ∈ H.betaSet, Circle.exp (B a) = F a
  /-- The logarithm on the α-curves. -/
  alpha : ContinuousOn A (H.alphaSet \ {H.puncture}) ∧
    ∀ a ∈ H.alphaSet \ {H.puncture}, Circle.exp (A a) = F a
  /-- Its values on the rays. -/
  ray : ∀ q, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), A (rayPoint H q r) = κ q * (2 * π)
  /-- The map about the puncture. -/
  disc : ∀ a ∈ disc H (1 / 2), F a = 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {H : AnalyticBorderedDiagram Z} {φ : Z.Surface → M}
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **The logarithms.**  A map of the manifold to the circle has, on the surface of a diagram that
represents the manifold, logarithms on the β-circles and the α-curves.  Their values at the two ends
of an arc differ by the degree of the map along the closed core. -/
theorem exists_isLog (h : H.Represents o φ) (f : C(M, Circle)) :
    ∃ (F : C(H.Surface, Circle)) (A B : H.Surface → ℝ) (κ : Fin (4 * k) → ℤ), IsLog H F A B κ ∧
      ∀ q (γ : C(Circle, M)), IsClosedCore φ q γ →
        κ (Z.partner q) = κ q + Circle.degree (f.comp γ) := by
  obtain ⟨hB, e, Hα, Hβ, turn, hreg, hemb, hturn, hend, -, -, -, -, -, hβ, hα, harc, -⟩ := h
  have := hB.compactSpace
  have hφ := hB.isEmbedding_boundary.1
  have hc : ∀ x, x ≠ H.puncture → ContinuousAt e x := fun x hx => (hreg x hx).2.1.continuousAt
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hhalf : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ) / 2‖ ≤ 1 / 2 := fun z => by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (mem_closedBall_zero_iff.1 z.2) two_pos.le
  -- the map made one on the marked disc
  obtain ⟨G₀, hG₀⟩ := exists_log_on f (κ := ⟨fun z : closedBall (0 : ℂ) 1 =>
    φ (Z.planePoint (z / 2)), hφ.continuous.comp (Z.continuousOn_planePoint.comp_continuous
      (by fun_prop) fun z => mem_closedBall_zero_iff.2 ((hhalf z).trans (by norm_num)))⟩)
        fun z w hzw => by
    have := Z.eq_of_planePoint_eq ((hhalf z).trans_lt (by norm_num))
      ((hhalf w).trans (by norm_num)) (hφ.injective hzw)
    exact Subtype.ext ((div_left_inj' two_ne_zero).1 this)
  set f₁ := unwind f G₀
  have h1 : ∀ x ∈ Surface.markedDisc Z, f₁ (φ x) = 1 := by
    rintro _ ⟨r, t, hr, rfl⟩
    have hn : ‖2 * ((r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_ofNat, Gluing.norm_polar hr.1]
      linarith [hr.2]
    have := hG₀ ⟨_, mem_closedBall_zero_iff.2 hn⟩
    rw [Z.polar_eq_planePoint ⟨hr.1, by linarith [hr.2]⟩]
    refine unwind_eq_one ?_
    simpa only [ContinuousMap.coe_mk, mul_div_cancel_left₀ _ (two_ne_zero (α := ℂ))] using this
  let F₀ : C(H.Surface, Circle) := ⟨collapse H e f₁, continuous_collapse hc hturn hend h1⟩
  have hF₀ : ∀ x, x ≠ H.puncture → F₀ x = f₁ (e x) := fun x hx => if_neg hx
  have hF₀p : F₀ H.puncture = 1 := if_pos rfl
  -- and then one on a disc about the puncture
  have ht : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) / 2 ∈ H.endChart.target := fun z =>
    mem_endChart_target H ((hhalf z).trans_lt (by norm_num))
  obtain ⟨η, hη'⟩ := exists_log_on F₀ (κ := ⟨fun z : closedBall (0 : ℂ) 1 =>
    H.endChart.symm (z / 2),
      H.endChart.continuousOn_symm.comp_continuous (by fun_prop) ht⟩) fun z w hzw =>
      Subtype.ext ((div_left_inj' two_ne_zero).1 (H.endChart.symm.injOn (ht z) (ht w) hzw))
  have hη : ∀ x ∈ disc H (1 / 2), F₀ x = Circle.exp (η x) := by
    rintro _ ⟨z, hz, rfl⟩
    have hn : ‖2 * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [mem_closedBall_zero_iff.1 hz]
    have := hη' ⟨_, mem_closedBall_zero_iff.2 hn⟩
    simpa only [ContinuousMap.coe_mk, mul_div_cancel_left₀ _ (two_ne_zero (α := ℂ))] using this
  -- a logarithm on a curve that bounds a disc in the manifold
  have hlog : ∀ (D : closedBall (0 : ℂ) 1 → M), IsEmbedding D → ∃ G : C(M, ℝ),
      ∀ y ∈ D '' {z | ‖(z : ℂ)‖ = 1}, f₁ y = Circle.exp (G y) := fun D hD => by
    obtain ⟨G, hG⟩ := exists_log_on f₁ (κ := ⟨D, hD.continuous⟩) hD.injective
    exact ⟨G, by rintro _ ⟨z, -, rfl⟩; exact hG z⟩
  have hcurve : ∀ (G : C(M, ℝ)) (S : Set H.Surface), H.puncture ∉ S →
      (∀ y ∈ e '' S, f₁ y = Circle.exp (G y)) →
      ContinuousOn (fun x => G (e x) - η x) S ∧
        ∀ x ∈ S, Circle.exp (G (e x) - η x) = unwind F₀ η x := fun G S hS hG => by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact ((G.continuous.continuousAt.comp (hc x fun h => hS (h ▸ hx))).sub
        η.continuous.continuousAt).continuousWithinAt
    · rw [unwind_apply, hF₀ x fun h => hS (h ▸ hx), hG _ (mem_image_of_mem e hx),
        ← Circle.exp_add, ← sub_eq_add_neg]
  choose Gβ hGβ using fun j => let ⟨D, hD, _, _, hDa⟩ := hβ j; hDa ▸ hlog D hD
  choose Gα hGα using fun i => let ⟨D, hD, _, _, hDa⟩ := hα i; hDa ▸ hlog D hD
  choose Ga hGa using fun i => let ⟨D, hD, _, _, hDa⟩ := harc i; hDa ▸ hlog D hD
  -- the β-circles
  have hpβ : ∀ j, H.puncture ∉ range (H.beta j) := fun j hp =>
    disjoint_left.1 (H.circle_spec.1 j).2 hp H.endChart_spec.1
  obtain ⟨B, hBc, hB'⟩ := exists_glue (C := fun j => range (H.beta j))
    (fun j => (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed)
    (S := H.betaSet) subset_rfl (fun i j x _ hi hj => by_contra fun hne =>
      disjoint_left.1 (H.circle_spec.2.2.1 hne) hi hj) (g := fun j x => Gβ j (e x) - η x)
    fun j => (hcurve (Gβ j) _ (hpβ j) (hGβ j)).1.mono inter_subset_right
  -- the α-curves
  let C : Fin H.alphaCount ⊕ Fin (2 * k) → Set H.Surface :=
    Sum.elim (fun i => range (H.alpha i)) fun i => range (H.arc i)
  let G : Fin H.alphaCount ⊕ Fin (2 * k) → C(M, ℝ) := Sum.elim Gα Ga
  have hCG : ∀ a, ContinuousOn (fun x => G a (e x) - η x) (C a \ {H.puncture}) ∧
      ∀ x ∈ C a \ {H.puncture}, Circle.exp (G a (e x) - η x) = unwind F₀ η x := fun a =>
    hcurve (G a) _ (fun h => h.2 rfl) <| by
      rcases a with i | i
      · exact fun y hy => hGα i y (image_mono sdiff_subset hy)
      · exact fun y hy => hGa i y (.inl hy)
  have hCC : ∀ a a', ∀ x ∈ H.alphaSet \ {H.puncture}, x ∈ C a → x ∈ C a' → a = a' := by
    rintro (i | s) (i' | s') x ⟨-, hxp⟩ hx hx'
    · exact congrArg Sum.inl (by_contra fun h =>
        disjoint_left.1 (H.circle_spec.2.2.2 h) hx hx')
    · exact (disjoint_left.1 ((H.arc_spec.1 s').2.2.2 i) hx' hx).elim
    · exact (disjoint_left.1 ((H.arc_spec.1 s).2.2.2 i') hx hx').elim
    · exact congrArg Sum.inr (by_contra fun h => hxp ((H.arc_spec.2 s s' h).subset ⟨hx, hx'⟩))
  obtain ⟨A, hAc, hA'⟩ := exists_glue (C := C) (S := H.alphaSet \ {H.puncture}) (by
    rintro (i | i)
    · exact (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed
    · exact (isCompact_range (H.arc_spec.1 i).1.continuous).isClosed) (by
    rintro x ⟨(h | h) | h, hxp⟩
    · exact (hxp h).elim
    · exact (mem_iUnion.1 h).elim fun i hi => mem_iUnion.2 ⟨.inl i, hi⟩
    · exact (mem_iUnion.1 h).elim fun i hi => mem_iUnion.2 ⟨.inr i, hi⟩) hCC
    (g := fun a x => G a (e x) - η x) fun a =>
      (hCG a).1.mono fun x hx => ⟨hx.2, hx.1.2⟩
  -- the rays
  let c : Fin (4 * k) → ℝ := fun q =>
    Ga (Z.matching q) (φ (Surface.markedCircle Z (pointTurn q))) - η H.puncture
  have hκ : ∀ q, ∃ m : ℤ, c q = m * (2 * π) := fun q => Circle.exp_eq_one.1 <| by
    rw [Circle.exp_sub, ← hGa _ _ (.inr ⟨_, markedCircle_mem_handleCore q, rfl⟩),
      h1 _ (markedCircle_mem_markedDisc _), ← hη _ (puncture_mem_disc H (by norm_num)), hF₀p,
      div_one]
  choose κ hκ using hκ
  refine ⟨unwind F₀ η, A, B, κ, ⟨⟨hBc, fun x hx => ?_⟩, ⟨hAc, fun x hx => ?_⟩, fun q r hr => ?_,
    fun x hx => unwind_eq_one (hη x hx)⟩, fun q γ hγ => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [hB' j x ⟨hx, hj⟩]
    exact (hcurve (Gβ j) _ (hpβ j) (hGβ j)).2 x hj
  · obtain ⟨a, ha⟩ : ∃ a, x ∈ C a := by
      rcases hx with ⟨(h | h) | h, hxp⟩
      · exact (hxp h).elim
      · exact (mem_iUnion.1 h).elim fun i hi => ⟨.inl i, hi⟩
      · exact (mem_iUnion.1 h).elim fun i hi => ⟨.inr i, hi⟩
    rw [hA' a x ⟨hx, ha⟩]
    exact (hCG a).2 x ⟨ha, hx.2⟩
  · obtain ⟨-, h2, -, h3⟩ := rayPoint_spec H q (r := r) ⟨hr.1, by linarith [hr.2]⟩
    rw [hA' (.inr (Z.matching q)) _ ⟨⟨.inr (mem_iUnion.2 ⟨_, h3⟩), h2⟩, h3⟩, ← hκ q]
    exact log_ray hturn hend h1 hF₀ hF₀p hη (hGa _) hr
  · have h2 := log_core hγ h1 fun x hx => hGa _ _ (.inr (mem_image_of_mem φ hx))
    rw [degree_unwind] at h2
    have h3 := hκ (Z.partner q)
    simp only [c, Z.matching_partner, h2] at h3
    have h4 := hκ q
    simp only [c] at h4
    have h5 : ((κ (Z.partner q) : ℝ) - (κ q + Circle.degree (f.comp γ) : ℤ)) * (2 * π) = 0 := by
      push_cast
      linarith
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (by positivity))

end Supplements.SurfaceLogs
