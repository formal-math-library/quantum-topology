import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Part
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.MovedClasses
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftLoops

/-!
# Components off the sheet in lowered parts

A component of a lowered part off the sheet meets the body in one component off the sheet, and is
deformed into it along the sheet. So the class that dies there comes from a class of the piece
that dies on the whole component and not at the core.

## Main results

* `Canon.Sutured.Piece.IsCollaredPart.isLoweredOn`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A map to the circle with a lift on the range of a loop sends the loop to a null one. -/
private theorem map_loop_eq_one_of_lift {X : Type*} [TopologicalSpace X] (f : C(X, Circle))
    {a : X} (q : Path a a) (L : C(↥(range q), ℝ)) (hL : ∀ y, Circle.exp (L y) = f y) :
    FundamentalGroup.map f a (FundamentalGroup.fromPath (.mk q)) = 1 := by
  let l : ℝ := L ⟨a, 0, q.source⟩
  let P : Path l l :=
    ⟨⟨fun t => L ⟨q t, mem_range_self t⟩, by fun_prop⟩, by simp [l], by simp [l]⟩
  have he : Circle.exp l = f a := hL _
  have hP : (P.map Circle.exp.continuous).cast he.symm he.symm = q.map f.continuous :=
    Path.ext (funext fun t => hL ⟨q t, mem_range_self t⟩)
  show Path.Homotopic.Quotient.mk (q.map f.continuous) =
    Path.Homotopic.Quotient.mk (Path.refl (f a))
  rw [← hP, Path.Homotopic.Quotient.eq]
  have hnull := (SimplyConnectedSpace.paths_homotopic P (Path.refl l)).map
    ⟨Circle.exp, Circle.exp.continuous⟩
  have gen : ∀ {c : Circle} (e : f a = c) (p : Path c c), p.Homotopic (Path.refl c) →
      (p.cast e e).Homotopic (Path.refl (f a)) := by
    rintro c rfl p hp
    exact hp
  exact gen he.symm _ hnull

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {ψ φ : N → ℂ} {g k : N → ℝ} {δ : ℝ}

/-- A component off the sheet in a lowered part is lowered at its core. -/
theorem Piece.IsCollaredPart.isLoweredOn (h : P.IsCollaredPart ψ φ g k δ) (hψ : P.IsDiscSystem ψ)
    (hφ : Continuous φ) (F : Frame O P) {i : Fin F.card}
    (hV : F.MovesInto i {y | 0 < P.height y ∧ 0 < g y}) (hlow : IsLoweredPart φ k (δ / 2))
    {x : N} (hx : (0 < P.height x ∧ 0 < g x) ∧ φ x ≠ 1) :
    F.IsLoweredOn i
      (connectedComponentIn {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} x) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set U : Set N := {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} with hUdef
  set E := connectedComponentIn U x
  obtain ⟨⟨R, hR, hRφ⟩, hdie⟩ := hlow
  have hd : 0 ≤ δ / 2 := by linarith [h.pos]
  have hband : {y | -(δ / 2) ≤ k y} ⊆ P.side := fun y hy => (h.band_eq.le hy).1.1.le
  have hKband : {y | 0 ≤ k y} ⊆ {y | -(δ / 2) ≤ k y} := fun y (hy : 0 ≤ k y) =>
    show -(δ / 2) ≤ k y by linarith
  have hE : IsOpen E :=
    (h.isOpen_part.inter (isOpen_ne_fun hφ continuous_const)).connectedComponentIn
  have hEU : E ⊆ U := connectedComponentIn_subset _ _
  have hR₁ : ContinuousOn (fun z => R (1, z)) {y | -(δ / 2) ≤ k y} :=
    hR.continuousOn.comp (by fun_prop) fun z hz => ⟨right_mem_Icc.2 zero_le_one, hz⟩
  -- the push and the retraction stay in the component and end in the body
  have hend : ∀ Y ⊆ E, IsCompact Y → ∃ H : ℝ × N → N, Continuous H ∧ ∀ y ∈ Y,
      H (0, y) = y ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (t, y) ∈ E) ∧ -(δ / 2) ≤ k (H (1, y)) ∧
        R (1, H (1, y)) ∈ E ∧ 0 ≤ k (R (1, H (1, y))) := by
    intro Y hYE hY
    obtain ⟨H, hH, hpush⟩ := h.exists_pushToBand hψ hY fun y hy => (hEU (hYE hy)).1
    refine ⟨H, hH, fun y hy => ?_⟩
    obtain ⟨h0, h1, -, -, ht⟩ := hpush y hy
    have hsub : (fun t => H (t, y)) '' Icc 0 1 ⊆ E := by
      rintro _ ⟨t, hts, rfl⟩
      rw [show E = connectedComponentIn U y from connectedComponentIn_eq (hYE hy)]
      refine ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image _
        (by fun_prop : Continuous fun t => H (t, y)).continuousOn).subset_connectedComponentIn
        ⟨0, left_mem_Icc.2 zero_le_one, h0⟩ ?_ ⟨t, hts, rfl⟩
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨(ht s hs).1, fun he => (hEU (hYE hy)).2 ((ht s hs).2.1 he)⟩
    have hH1 := hsub ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    refine ⟨h0, fun t hts => hsub ⟨t, hts, rfl⟩, h1, ?_, hR.nonneg _ h1⟩
    have hmaps : MapsTo (fun t : ℝ => (t, H (1, y))) (Icc 0 1)
        (Icc (0 : ℝ) 1 ×ˢ {z | -(δ / 2) ≤ k z}) := fun t hts => ⟨hts, h1⟩
    rw [show E = connectedComponentIn U (H (1, y)) from connectedComponentIn_eq hH1]
    refine ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (fun t => R (t, H (1, y)))
      (hR.continuousOn.comp (by fun_prop) hmaps)).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, hR.zero _ h1⟩ ?_ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(h.band_eq.le (hR.mapsTo (hmaps hs))).1,
      fun he => (hEU hH1).2 ((hRφ _ h1 s hs).1 he)⟩
  -- the component of the body
  obtain ⟨H₀, -, hH₀⟩ := hend {x} (singleton_subset_iff.2 (mem_connectedComponentIn hx))
    isCompact_singleton
  obtain ⟨-, -, -, hx₁E, hx₁⟩ := hH₀ x rfl
  set x₁ := R (1, H₀ (1, x))
  set EK := connectedComponentIn {y | 0 ≤ k y ∧ φ y ≠ 1} x₁
  have hEK : ∀ z ∈ E, 0 ≤ k z → z ∈ EK := by
    intro z hzE hz
    have hband' : z ∈ connectedComponentIn {y | -(δ / 2) ≤ k y ∧ φ y ≠ 1} x₁ :=
      h.mem_component_band hψ hφ (hKband hx₁) (hEU hx₁E).2 (hKband hz)
        ((connectedComponentIn_eq hx₁E).le hzE)
    have hsubband : connectedComponentIn {y | -(δ / 2) ≤ k y ∧ φ y ≠ 1} x₁ ⊆
        {y | -(δ / 2) ≤ k y} :=
      (connectedComponentIn_subset _ _).trans fun _ hy => hy.1
    refine (isPreconnected_connectedComponentIn.image _
      (hR₁.mono hsubband)).subset_connectedComponentIn
      ⟨x₁, mem_connectedComponentIn ⟨hKband hx₁, (hEU hx₁E).2⟩,
        hR.fixed x₁ hx₁ 1 (right_mem_Icc.2 zero_le_one)⟩ ?_
      ⟨z, hband', hR.fixed z hz 1 (right_mem_Icc.2 zero_le_one)⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hwk, hwφ⟩ := connectedComponentIn_subset _ _ hw
    exact ⟨hR.nonneg w hwk, fun he => hwφ ((hRφ w hwk 1 (right_mem_Icc.2 zero_le_one)).1 he)⟩
  obtain ⟨c, hc, hcX, hcedge⟩ := hdie x₁ hx₁ (hEU hx₁E).2
  obtain ⟨G, hG, hGc⟩ := h.exists_class c hc
  have hGX : HasLiftOn G EK :=
    ((hGc.mono fun y hy => (connectedComponentIn_subset _ _ hy).1).mul hcX).congr fun y _ =>
      div_mul_cancel _ _
  -- the class has lifts on compact parts of the component
  have hY : ∀ Y ⊆ E, IsCompact Y → HasLiftOn G Y := by
    intro Y hYE hY
    obtain ⟨H, hH, hmove⟩ := hend Y hYE hY
    have h1 : HasLiftOn (fun y => G (H (1, y)) / G y) Y :=
      hasLiftOn_div_of_homotopy hG hH.continuousOn
        (fun p hp => (hEU ((hmove p.2 hp.2).2.1 p.1 hp.1)).1.1.le) fun y hy => (hmove y hy).1
    have h2 : HasLiftOn (fun y => G (R (1, H (1, y))) / G (H (1, y))) Y :=
      (hasLiftOn_div_of_homotopy hG hR.continuousOn (fun p hp => hband (hR.mapsTo hp))
        hR.zero).comp_mapsTo (by fun_prop : Continuous fun y => H (1, y)).continuousOn
        fun y hy => (hmove y hy).2.2.1
    have h3 : HasLiftOn (fun y => G (R (1, H (1, y)))) Y :=
      hGX.comp_mapsTo (hR₁.comp (by fun_prop : Continuous fun y => H (1, y)).continuousOn
        fun y hy => (hmove y hy).2.2.1) fun y hy =>
          hEK _ (hmove y hy).2.2.2.1 (hmove y hy).2.2.2.2
    refine (((h1.mul h2).zpow (-1)).mul h3).congr fun y _ => ?_
    simp only [zpow_neg, zpow_one, mul_inv, inv_div]
    rw [mul_assoc, div_mul_cancel, div_mul_cancel]
  refine ⟨G, hG, ?_, fun hl => hcedge ?_⟩
  · classical
    have := hE.locallyPathConnectedSpace
    let f : C(↥E, Circle) :=
      ⟨E.domRestrict G, (hG.mono fun y hy => (hEU hy).1.1.le).domRestrict⟩
    obtain ⟨θ, hθ⟩ := exists_circleLift_of_loops f fun a q => by
      obtain ⟨θ, hθ, hθG⟩ := hY (Subtype.val '' range q) (by rintro _ ⟨y, -, rfl⟩; exact y.2)
        ((isCompact_range q.continuous).image continuous_subtype_val)
      exact map_loop_eq_one_of_lift f q
        ⟨fun y => θ y.1.1, hθ.comp_continuous (by fun_prop) fun y => mem_image_of_mem _ y.2⟩
        fun y => hθG _ (mem_image_of_mem _ y.2)
    refine ⟨fun y => if hy : y ∈ E then θ ⟨y, hy⟩ else 0, ?_, fun y hy => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact θ.continuous.congr fun y => by simp [Set.domRestrict, y.2]
    · simp only [dif_pos hy]
      exact hθ ⟨y, hy⟩
  · have hGK : HasLiftOn G {y | 0 ≤ k y} :=
      hV.hasLiftOn hG hl (fun y hy => (h.band_eq.le (hKband hy)).1) (hKband.trans hband)
        h.isBody.isCompactSide.isCompact
    exact (((hGc.zpow (-1)).mul hGK).congr fun y _ => by
      simp [zpow_neg, inv_div, div_mul_cancel]).mono fun y (hy : k y = 0) => hy.ge

end Canon.Sutured

end
