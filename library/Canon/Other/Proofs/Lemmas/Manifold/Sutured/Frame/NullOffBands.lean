import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Regions
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftAcross

/-!
# A class that dies off the discs of index zero

Let a sheet miss the cores of a frame. Off the sheet its class has the lift `arg (-φ) + π`. If in
each region some preconnected main part off the sheet comes up to a point off the sheet of each
positive disc, then the lifts on the regions, which are simply connected, normalised on the main
parts, glue to one on the piece less the discs of index zero. Each core is taken along with a
constant, as its edge off the discs is connected, and each square glues at its bottom.

## Main definitions

* `Canon.Sutured.Frame.IsNullOffBands`

## Main results

* `Canon.Sutured.Frame.isNullOffBands_of_main`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} (F : Frame O P) {φ : N → ℂ}

/-- The class of `φ` vanishes on the piece less the discs of index zero. -/
def IsNullOffBands (φ : N → ℂ) : Prop :=
  ∃ θ : N → ℝ, ContinuousOn θ (P.side \ ⋃₀ (F.freeDiscs \ F.posDiscs)) ∧
    ∀ x ∈ P.side \ ⋃₀ (F.freeDiscs \ F.posDiscs), Complex.exp (θ x * Complex.I) = φ x

/-- The lift of a map to the unit circle off the value one. -/
private def argLift (φ : N → ℂ) (y : N) : ℝ := Complex.arg (-φ y) + Real.pi

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
private theorem exp_argLift {y : N} (h : ‖φ y‖ = 1) :
    Complex.exp (argLift φ y * Complex.I) = φ y := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (-φ y)
  rw [norm_neg, h, Complex.ofReal_one, one_mul] at h1
  rw [argLift, Complex.ofReal_add, add_mul, Complex.exp_add, h1, Complex.exp_pi_mul_I]
  ring

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
private theorem continuousOn_argLift (hc : Continuous φ) {S : Set N}
    (hn : ∀ y ∈ S, ‖φ y‖ = 1) (h1 : ∀ y ∈ S, φ y ≠ 1) : ContinuousOn (argLift φ) S := by
  refine fun y hy => (ContinuousAt.add ?_ continuousAt_const).continuousWithinAt
  refine (Complex.continuousAt_arg ?_).comp hc.neg.continuousAt
  rw [Complex.mem_slitPlane_iff]
  by_contra hh
  push Not at hh
  have hre : 0 ≤ (φ y).re := by simpa using hh.1
  have him : (φ y).im = 0 := by simpa using hh.2
  have hone : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn y hy, one_pow]
  refine h1 y hy (Complex.ext ?_ (by simpa using him))
  rw [Complex.one_re]
  nlinarith

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Two lifts in the plane are two lifts in the circle. -/
private theorem circleExp_eq_iff {θ : ℝ} {z : ℂ} {hz : ‖z‖ = 1} :
    Circle.exp θ = ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ ↔ Complex.exp (θ * Complex.I) = z := by
  rw [← Circle.coe_exp]
  exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] {M : Set N}
  (hφ : P.IsSheet φ)
  (hoff : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
  (hMU : M ⊆ F.regionSet) (hMφ : ∀ y ∈ M, φ y ≠ 1)
  (hM : ∀ y, IsPreconnected (M ∩ connectedComponentIn F.regionSet y))

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
include hφ hMU hMφ hM in
/-- The lifts on the regions, normalised on the main parts. -/
private theorem exists_lift_regionSet :
    ∃ θ : N → ℝ, ContinuousOn θ F.regionSet ∧
      (∀ y ∈ F.regionSet, Complex.exp (θ y * Complex.I) = φ y) ∧ EqOn θ (argLift φ) M := by
  classical
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have key : ∀ R ∈ F.regions, ∃ f : N → ℝ, ContinuousOn f R ∧
      (∀ y ∈ R, Complex.exp (f y * Complex.I) = φ y) ∧ EqOn f (argLift φ) (M ∩ R) := by
    rw [F.regions_eq]
    rintro _ ⟨x, hx, rfl⟩
    set R := connectedComponentIn F.regionSet x
    have hRs : R ⊆ F.regionSet := connectedComponentIn_subset _ _
    have : SimplyConnectedSpace R := F.simplyConnected x hx.1 hx.2.1 hx.2.2
    have : LocallyPathConnectedSpace R :=
      F.isOpen_regionSet.connectedComponentIn.locallyPathConnectedSpace
    let g : C(R, Circle) := ⟨fun y => ⟨φ y, mem_sphere_zero_iff_norm.2
      (hφ.norm_eq_one y (hRs y.2).1.le)⟩,
      (hφ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : R, (M ∩ R).Nonempty → (x₀ : N) ∈ M := by
      rcases (M ∩ R).eq_empty_or_nonempty with he | ⟨y, hyM, hyR⟩
      · exact ⟨⟨x, mem_connectedComponentIn hx⟩, fun h => absurd h (by simp [he])⟩
      · exact ⟨⟨y, hyR⟩, fun _ => hyM⟩
    obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g x₀
      (argLift φ x₀) ((circleExp_eq_iff (hz := hφ.norm_eq_one x₀ (hRs x₀.2).1.le)).2
        (exp_argLift (hφ.norm_eq_one x₀ (hRs x₀.2).1.le)))
    let f : N → ℝ := fun y => if hy : y ∈ R then L ⟨y, hy⟩ else 0
    have hfL : ∀ y : R, f y = L y := fun y => by simp [f, y.2]
    have hf : ContinuousOn f R := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact L.continuous.congr fun y => (hfL y).symm
    have hfe : ∀ y ∈ R, Complex.exp (f y * Complex.I) = φ y := fun y hy => by
      rw [hfL ⟨y, hy⟩]
      exact (circleExp_eq_iff (hz := hφ.norm_eq_one y (hRs hy).1.le)).1 (congrFun hL ⟨y, hy⟩)
    refine ⟨f, hf, hfe, fun y hy => ?_⟩
    let e : N → Circle := fun z => Circle.exp (argLift φ z)
    obtain ⟨a, ha⟩ := exists_sub_eq_const_of_circleLift (g := e) (hM x)
      (hf.mono inter_subset_right) (continuousOn_argLift hφ.contMDiff.continuous
        (fun z hz => hφ.norm_eq_one z (hMU hz.1).1.le) fun z hz => hMφ z hz.1)
      (fun z hz => by
        simp only [e]
        rw [Circle.ext_iff, Circle.coe_exp, Circle.coe_exp, hfe z hz.2,
          exp_argLift (hφ.norm_eq_one z (hMU hz.1).1.le)])
      fun z _ => rfl
    have ha₀ := ha x₀ ⟨hx₀ ⟨y, hy⟩, x₀.2⟩
    rw [hfL x₀, hL₀, sub_self] at ha₀
    linarith [ha y hy]
  choose! f hf hfe hfM using key
  have hmem : ∀ y ∈ F.regionSet, connectedComponentIn F.regionSet y ∈ F.regions := fun y hy =>
    F.regions_eq ▸ mem_image_of_mem _ hy
  refine ⟨fun y => f (connectedComponentIn F.regionSet y) y, fun y hy => ?_, fun y hy =>
    hfe _ (hmem y hy) y (mem_connectedComponentIn hy), fun y hy =>
    hfM _ (hmem y (hMU hy)) ⟨hy, mem_connectedComponentIn (hMU hy)⟩⟩
  have hnh := F.isOpen_regionSet.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)
  refine (((hf _ (hmem y hy)).continuousAt hnh).congr ?_).continuousWithinAt
  filter_upwards [hnh] with z hz
  rw [connectedComponentIn_eq hz]

omit [T2Space N] in
/-- Near a point of a disc the piece off the discs is two preconnected sides, which share the
points of the cores at which the imaginary part vanishes. -/
private theorem exists_disc_sides {z : N} (hz : z ∈ discSet P F.core F.disc) {U : Set N}
    (hU : U ∈ 𝓝 z) :
    ∃ W A B : Set N, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      (W ∩ P.side) \ discSet P F.core F.disc = A ∪ B ∧
      (∀ y ∈ W ∩ P.side, (F.disc y).im = 0 → (∃ i, 0 < F.core i y) → y ∈ A ∧ y ∈ B) ∧
      ∀ z' ∈ W ∩ discSet P F.core F.disc, z' ∈ closure A ∧ z' ∈ closure B := by
  have hre : {y | 0 < (F.disc y).re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)).mem_nhds
      (by simp [show F.disc z = 1 from hz.2])
  obtain ⟨W, hW, hzW, hWU, -, hside⟩ := F.exists_disc_box hz (inter_mem hU hre)
  obtain ⟨A, R, hA, -, -, hRA, hAeq, hAD, hcl⟩ := hside 1 one_ne_zero
  obtain ⟨B, R', hB, -, -, hRB, hBeq, hBD, hcl'⟩ := hside (-1) (by norm_num)
  refine ⟨W, A, B, hW, hzW, fun y hy => (hWU hy).1, hA, hB, ?_, fun y hy h0 hk =>
    ⟨hAeq ▸ ⟨hy, .inr ⟨h0, hk⟩⟩, hBeq ▸ ⟨hy, .inr ⟨h0, hk⟩⟩⟩, fun z' hz' =>
    ⟨closure_mono hRA (hcl z' hz'), closure_mono hRB (hcl' z' hz')⟩⟩
  refine Subset.antisymm (fun y ⟨hy, hyD⟩ => ?_) ?_
  · rcases lt_trichotomy 0 (F.disc y).im with h | h | h
    · exact .inl (hAeq ▸ ⟨hy, .inl (by linarith)⟩)
    · refine .inl (hAeq ▸ ⟨hy, .inr ⟨h.symm, ?_⟩⟩)
      by_contra! hk
      refine hyD ⟨⟨hy.2, hk⟩, ?_⟩
      -- on the part off the cores, near the disc, real part positive
      have hre' : 0 < (F.disc y).re := (hWU hy.1).2
      have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, F.norm_eq_one _ ⟨hy.2, hk⟩,
          one_pow]
      refine Complex.ext ?_ (by simpa using h.symm)
      rw [Complex.one_re]
      rw [← h] at h1
      nlinarith
    · exact .inr (hBeq ▸ ⟨hy, .inl (by linarith)⟩)
  · rintro y (hy | hy)
    exacts [⟨(hAeq ▸ hy).1, hAD y hy⟩, ⟨(hBeq ▸ hy).1, hBD y hy⟩]

omit [T2Space N] in
/-- Near a point at the bottom of a disc the core has points in the piece at which the imaginary
part vanishes. -/
private theorem exists_mem_core_near {z : N} (hz : z ∈ discSet P F.core F.disc) {i : Fin F.card}
    (hi : F.core i z = 0) {U : Set N} (hU : U ∈ 𝓝 z) :
    ∃ y ∈ U ∩ P.side, (F.disc y).im = 0 ∧ 0 < F.core i y := by
  have hk := (F.isStage i).isCompactSide.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have him : (F.disc z).im = 0 := by simp [show F.disc z = 1 from hz.2]
  rcases hz.1.1.eq_or_lt with h0 | h0
  · obtain ⟨W, -, hzW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space (hk.prodMk_space ht))
      (F.transverse_mouth i z hz h0.symm hi) hU
    obtain ⟨y, hy, hy0, hyk, hyt⟩ := closure_nonempty_iff.1 ⟨z, (hbox
      (({0} : Set ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ))
      ((convex_singleton 0).prod ((convex_Ioi 0).prod (convex_singleton 0)))).2 z hzW
      (by simp [closure_prod_eq, ← h0, hi, him])⟩
    exact ⟨y, ⟨hWU hy, (show P.height y = 0 from hy0).ge⟩, hyt, hyk⟩
  · obtain ⟨W, -, hzW, hWU, -, -, hbox⟩ := exists_submersion_box (hk.prodMk_space ht)
      (F.transverse_core i z hz hi)
      (inter_mem hU ((isOpen_lt continuous_const P.continuous_height).mem_nhds h0))
    obtain ⟨y, hy, hyk, hyt⟩ := closure_nonempty_iff.1 ⟨z, (hbox (Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ))
      ((convex_Ioi 0).prod (convex_singleton 0))).2 z hzW (by simp [closure_prod_eq, hi, him])⟩
    exact ⟨y, ⟨(hWU hy).1, (show 0 < P.height y from (hWU hy).2).le⟩, hyt, hyk⟩

include hφ hoff hMU hMφ hM in
/-- The lift off all the discs, on each core that of the class off the sheet plus a constant. -/
private theorem exists_lift_off_discs :
    ∃ (θ : N → ℝ) (c : Fin F.card → ℝ), ContinuousOn θ (P.side \ discSet P F.core F.disc) ∧
      (∀ y ∈ P.side \ discSet P F.core F.disc, Complex.exp (θ y * Complex.I) = φ y) ∧
      (∀ y ∈ M, θ y = argLift φ y) ∧ (∀ i, Complex.exp (c i * Complex.I) = 1) ∧
      ∀ i, ∀ y ∈ P.side, 0 < F.core i y → θ y = argLift φ y + c i := by
  classical
  obtain ⟨θ₀, hθ₀, hθ₀e, hθ₀M⟩ := F.exists_lift_regionSet hφ hMU hMφ hM
  have hn : ∀ y ∈ P.side, ‖φ y‖ = 1 := fun y hy => hφ.norm_eq_one y hy
  set X : Set N := offCores P F.core \ discSet P F.core F.disc
  have hXs : X ⊆ P.side := fun y hy => hy.1.1
  let g : X → Circle := fun y => ⟨φ y, mem_sphere_zero_iff_norm.2 (hn y (hXs y.2))⟩
  have hg : Continuous g := (hφ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨θ₁, hθ₁, hθ₁e, hθ₁U⟩ := exists_circleLift_extend hg
    (Z := Subtype.val ⁻¹' F.regionSetᶜ) (θ := θ₀ ∘ Subtype.val)
    (F.isOpen_regionSet.isClosed_compl.preimage continuous_subtype_val)
    (hθ₀.comp continuous_subtype_val.continuousOn fun y hy => not_not.1 hy)
    (fun y hy => (circleExp_eq_iff (hz := hn y (hXs y.2))).2 (hθ₀e _ (not_not.1 hy))) (by
      intro z _ U hU
      obtain ⟨U', hU', hUU⟩ := (mem_nhds_subtype _ _ _).1 hU
      obtain ⟨W, hW, hzW, hWU, hconn, hcl⟩ := F.exists_regionSet_box z.2.1 z.2.2 hU'
      have himg : Subtype.val '' ((Subtype.val ⁻¹' W : Set X) \ Subtype.val ⁻¹' F.regionSetᶜ) =
          W ∩ F.regionSet := by
        ext y
        refine ⟨?_, fun hy => ⟨⟨y, F.regionSet_subset hy.2⟩, ⟨hy.1, not_not.2 hy.2⟩, rfl⟩⟩
        rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
        exact ⟨hy₁, not_not.1 hy₂⟩
      refine ⟨Subtype.val ⁻¹' W, fun y hy => hUU (hWU hy), hW.preimage continuous_subtype_val,
        hzW, IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hconn), fun z' hz' => ?_⟩
      rw [closure_subtype, himg]
      exact hcl z' ⟨hz'.1, z'.2.1⟩)
  let θ₂ : N → ℝ := fun y => if hy : y ∈ X then θ₁ ⟨y, hy⟩ else 0
  have hθ₂c : ContinuousOn θ₂ X := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hθ₁.congr fun y => by simp [θ₂, y.2]
  have hθ₂e : ∀ y ∈ X, Complex.exp (θ₂ y * Complex.I) = φ y := fun y hy => by
    simp only [θ₂, dif_pos hy]
    exact (circleExp_eq_iff (hz := hn y (hXs hy))).1 (hθ₁e ⟨y, hy⟩)
  have hθ₂M : EqOn θ₂ (argLift φ) M := fun y hy => by
    have hyX : y ∈ X := F.regionSet_subset (hMU hy)
    simp only [θ₂, dif_pos hyX]
    exact (hθ₁U (show (⟨y, hyX⟩ : X) ∈ (Subtype.val ⁻¹' F.regionSetᶜ)ᶜ from not_not.2 (hMU hy))
      ).trans (hθ₀M hy)
  let K : Fin F.card → Set N := fun i => P.side ∩ {y | 0 ≤ F.core i y}
  have hl : ∀ i, ContinuousOn (argLift φ) (K i) := fun i =>
    continuousOn_argLift hφ.contMDiff.continuous (fun y hy => hn y hy.1)
      fun y hy => hoff i y hy.1 hy.2
  let C : Fin F.card → Set N := fun i =>
    {z | 0 < P.height z ∧ F.core i z = 0 ∧ F.disc z ≠ 1}
  have hCX : ∀ i, C i ⊆ X ∩ K i := fun i z ⟨hz0, hzi, hzd⟩ => by
    refine ⟨⟨⟨hz0.le, fun j => ?_⟩, fun h => hzd h.2⟩, hz0.le, hzi.ge⟩
    rcases eq_or_ne j i with rfl | hne
    · exact hzi.le
    · exact le_of_not_gt fun h => (F.disjoint hne).le_bot ⟨h.le, hzi.ge⟩
  -- on the collar of each core the two lifts differ by a constant
  have hc : ∀ i, ∃ a : ℝ, Complex.exp (a * Complex.I) = 1 ∧
      ∀ z ∈ C i, θ₂ z - argLift φ z = a := fun i => by
    rcases (C i).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · exact ⟨0, by simp, by simp [he]⟩
    let e : N → Circle := fun z => Circle.exp (argLift φ z)
    obtain ⟨a, ha⟩ := exists_sub_eq_const_of_circleLift (g := e) (F.isPreconnected_collar i)
      (hθ₂c.mono ((hCX i).trans inter_subset_left)) ((hl i).mono ((hCX i).trans inter_subset_right))
      (fun z hz => by
        simp only [e]
        rw [Circle.ext_iff, Circle.coe_exp, Circle.coe_exp, hθ₂e z (hCX i hz).1,
          exp_argLift (hn z (hXs (hCX i hz).1))])
      fun z _ => rfl
    refine ⟨a, ?_, ha⟩
    rw [← ha z₀ hz₀, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hθ₂e z₀ (hCX i hz₀).1,
      exp_argLift (hn z₀ (hXs (hCX i hz₀).1))]
    refine div_self fun h => ?_
    simpa [h] using hn z₀ (hXs (hCX i hz₀).1)
  choose c hc1 hc using hc
  -- the two lifts agree on the boundary of each core
  have hagree : ∀ i, ∀ y ∈ X ∩ K i, θ₂ y = argLift φ y + c i := by
    rintro i y ⟨hyX, hys, hi⟩
    have hi0 : F.core i y = 0 := le_antisymm (hyX.1.2 i) hi
    have hyC : y ∈ closure (C i) := by
      rcases (show 0 ≤ P.height y from hys).eq_or_lt with h0 | h0
      · -- at the mouth
        obtain ⟨W, hW, hyW, hWU, -, -, hbox⟩ := exists_submersion_box
          (P.isCompactSide.contMDiff.prodMk_space (F.isStage i).isCompactSide.contMDiff)
          (F.core_transverse i y h0.symm hi0)
          ((isOpen_ne.preimage F.contMDiff.continuous).mem_nhds
            (show F.disc y ≠ 1 from fun h => hyX.2 ⟨hyX.1, h⟩))
        refine closure_mono ?_ ((hbox (Ioi 0 ×ˢ {0}) ((convex_Ioi 0).prod
          (convex_singleton 0))).2 y hyW ?_)
        · rintro z ⟨hz, hz0, hzi⟩
          exact ⟨hz0, hzi, hWU hz⟩
        · rw [closure_prod_eq, closure_Ioi, closure_singleton]
          exact ⟨h0.le, hi0⟩
      · exact subset_closure ⟨h0, hi0, fun h => hyX.2 ⟨hyX.1, h⟩⟩
    have hcw : ContinuousWithinAt (fun z => θ₂ z - argLift φ z) (C i) y :=
      ((hθ₂c y hyX).mono ((hCX i).trans inter_subset_left)).sub
        ((hl i y ⟨hys, hi⟩).mono ((hCX i).trans inter_subset_right))
    have h1 := closure_mono
      (show (fun z => θ₂ z - argLift φ z) '' C i ⊆ {c i} by
        rintro _ ⟨z, hz, rfl⟩
        exact hc i z hz) (hcw.mem_closure_image hyC)
    rw [closure_singleton, mem_singleton_iff] at h1
    linarith
  let θ : N → ℝ := fun y => if h : ∃ i, y ∈ K i then argLift φ y + c h.choose else θ₂ y
  have hθK : ∀ i, EqOn θ (fun y => argLift φ y + c i) (K i) := fun i y hy => by
    have h : ∃ i, y ∈ K i := ⟨i, hy⟩
    have he : h.choose = i := by
      by_contra hne
      exact (F.disjoint hne).le_bot ⟨h.choose_spec.2, hy.2⟩
    simp only [θ, dif_pos h, he]
  have hθX : EqOn θ θ₂ X := fun y hy => by
    by_cases hK : ∃ i, y ∈ K i
    · obtain ⟨i, hi⟩ := hK
      rw [hagree i y ⟨hy, hi⟩]
      exact hθK i hi
    · exact dif_neg hK
  have hcov : P.side \ discSet P F.core F.disc ⊆ X ∪ ⋃ i, K i := fun y hy => by
    by_cases h : ∀ i, F.core i y ≤ 0
    · exact .inl ⟨⟨hy.1, h⟩, hy.2⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact .inr (mem_iUnion.2 ⟨i, hy.1, hi.le⟩)
  refine ⟨θ, c, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, hc1, fun i y hy hi =>
    hθK i ⟨hy, hi.le⟩⟩
  · have hsplit : P.side \ discSet P F.core F.disc =
        X ∪ ((⋃ i, K i) \ discSet P F.core F.disc) := by
      refine Subset.antisymm (fun z hz => (hcov hz).imp id fun h => ⟨h, hz.2⟩) ?_
      rintro z (hz | hz)
      · exact ⟨hXs hz, hz.2⟩
      · obtain ⟨i, hzi⟩ := mem_iUnion.1 hz.1
        exact ⟨hzi.1, hz.2⟩
    have hXc : IsClosed (offCores P F.core) := F.isCompact_offCores.isClosed
    have hKc : ∀ i, IsClosed (K i) := fun i =>
      P.isCompact_side.isClosed.inter (isClosed_le continuous_const (F.continuous_core i))
    have hθc : ContinuousOn θ (⋃ i, K i) := (locallyFinite_of_finite K).continuousOn_iUnion hKc
      fun i => ((hl i).add continuousOn_const).congr (hθK i)
    rw [hsplit]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hyX : y ∈ offCores P F.core
      · exact (hθ₂c.congr hθX) y ⟨hyX, hy.2⟩
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hyX (hXc.closure_subset_iff.2 sdiff_subset h)
    · by_cases hyK : y ∈ ⋃ i, K i
      · exact (hθc y hyK).mono sdiff_subset
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hyK ((isClosed_iUnion_of_finite hKc).closure_subset_iff.2 sdiff_subset h)
  · rcases hcov hy with h | h
    · exact (hθX h).symm ▸ hθ₂e y h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [hθK i hi, Complex.ofReal_add, add_mul, Complex.exp_add, hc1 i, mul_one,
        exp_argLift (hn y hi.1)]
  · exact (hθX (F.regionSet_subset (hMU hy))).trans (hθ₂M hy)

variable (hdiscs : ∀ D ∈ F.posDiscs, ∃ z ∈ D, φ z ≠ 1 ∧ ∀ᶠ y in 𝓝 z, y ∈ F.regionSet → y ∈ M)

include hφ hoff hMU hMφ hM hdiscs in
/-- If main parts of the regions reach each positive disc off the sheet, the class dies off the
discs of index zero. -/
theorem isNullOffBands_of_main : F.IsNullOffBands φ := by
  classical
  obtain ⟨θ₀, c, hθ₀, hθ₀e, hθ₀M, hc1, hθ₀K⟩ := F.exists_lift_off_discs hφ hoff hMU hMφ hM
  set 𝒵 := F.freeDiscs \ F.posDiscs
  have h𝒵 : 𝒵 ⊆ F.discs := sdiff_subset.trans sdiff_subset
  set Y : Set N := P.side \ ⋃₀ 𝒵
  let g : Y → Circle := fun y => ⟨φ y, mem_sphere_zero_iff_norm.2 (hφ.norm_eq_one y y.2.1)⟩
  have hg : Continuous g := (hφ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosed (⋃₀ 𝒵) := by
    rw [sUnion_eq_biUnion]
    exact (F.finite_discs.subset h𝒵).isClosed_biUnion fun D hD =>
      (F.isCompact_of_mem_discs (h𝒵 hD)).isClosed
  obtain ⟨θ₁, hθ₁, hθ₁e, -⟩ := exists_circleLift_across hg
    (Z := Subtype.val ⁻¹' discSet P F.core F.disc) (θ := θ₀ ∘ Subtype.val)
    (F.isCompact_discSet.isClosed.preimage continuous_subtype_val)
    (hθ₀.comp continuous_subtype_val.continuousOn fun y hy => ⟨y.2.1, hy⟩)
    (fun y hy => (circleExp_eq_iff (hz := hφ.norm_eq_one y y.2.1)).2
      (hθ₀e _ ⟨y.2.1, hy⟩)) (by
      intro z hz U hU
      obtain ⟨U', hU', hUU⟩ := (mem_nhds_subtype _ _ _).1 hU
      obtain ⟨W, A, B, hW, hzW, hWU, hA, hB, hAB, -, hcl⟩ :=
        F.exists_disc_sides hz (inter_mem hU' (hclosed.isOpen_compl.mem_nhds z.2.2))
      have hsub : ∀ {S : Set N}, S ⊆ W ∩ P.side →
          Subtype.val '' (Subtype.val ⁻¹' S : Set Y) = S := fun {S} hS => by
        rw [Subtype.image_preimage_coe, inter_eq_right]
        exact fun y hy => ⟨(hS hy).2, (hWU (hS hy).1).2⟩
      have hAs : A ⊆ W ∩ P.side := fun y hy => (hAB.ge (.inl hy)).1
      have hBs : B ⊆ W ∩ P.side := fun y hy => (hAB.ge (.inr hy)).1
      refine ⟨Subtype.val ⁻¹' W, Subtype.val ⁻¹' A, Subtype.val ⁻¹' B,
        fun y hy => hUU (hWU hy).1, hW.preimage continuous_subtype_val, hzW,
        IsInducing.subtypeVal.isPreconnected_image.1 ((hsub hAs).symm ▸ hA),
        IsInducing.subtypeVal.isPreconnected_image.1 ((hsub hBs).symm ▸ hB), ?_, fun z' hz' => ?_⟩
      · rw [← preimage_union, ← hAB]
        ext y
        exact ⟨fun h => ⟨⟨h.1, y.2.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      · rw [closure_subtype, closure_subtype, hsub hAs, hsub hBs]
        exact hcl z' ⟨hz'.1, hz'.2⟩)
    (by
      intro z hz
      set D := connectedComponentIn (discSet P F.core F.disc) (z : N)
      have hD : D ∈ F.discs := mem_image_of_mem _ hz
      have hD' : D ∈ F.posDiscs ∪ F.squares := by
        by_contra h
        rw [mem_union, not_or] at h
        exact z.2.2 ⟨D, ⟨⟨hD, h.2⟩, h.1⟩, mem_connectedComponentIn hz⟩
      have hDY : D ⊆ Y := fun y hy => by
        refine ⟨(F.subset_discSet hD hy).1.1, fun ⟨E, hE, hyE⟩ => ?_⟩
        rw [show E = D from (F.eq_of_mem_discs (h𝒵 hE) hyE).symm.trans (F.eq_of_mem_discs hD hy)]
          at hE
        exact hD'.elim hE.2 hE.1.2
      -- near a point of the disc the lift is that off the sheet plus a constant
      obtain ⟨z₀, hz₀D, W, a, hW, hWφ, ha, hWθ⟩ : ∃ z₀ ∈ D, ∃ W : Set N, ∃ a : ℝ, W ∈ 𝓝 z₀ ∧
          (∀ y ∈ W, φ y ≠ 1) ∧ Complex.exp (a * Complex.I) = 1 ∧
          ∀ y ∈ (W ∩ P.side) \ discSet P F.core F.disc, θ₀ y = argLift φ y + a := by
        have hcont : ∀ {z₀}, φ z₀ ≠ 1 → ∀ᶠ y in 𝓝 z₀, φ y ≠ 1 := fun h =>
          hφ.contMDiff.continuous.continuousAt.eventually (isOpen_ne.mem_nhds h)
        rcases hD' with hDp | hDs
        · obtain ⟨z₀, hz₀D, hz₀φ, hz₀M⟩ := hdiscs D hDp
          have hneg : ∀ i, F.core i z₀ < 0 := fun i => ((F.subset_discSet hD hz₀D).1.2 i).lt_of_ne
            fun h => hDp.1.2 ⟨hD, i, z₀, hz₀D, h⟩
          obtain ⟨W, hWM, hW, hzW⟩ := eventually_nhds_iff.1 ((hcont hz₀φ).and (hz₀M.and
            (eventually_all.2 fun i => (F.continuous_core i).continuousAt.eventually_lt
              continuousAt_const (hneg i))))
          refine ⟨z₀, hz₀D, W, 0, hW.mem_nhds hzW, fun y hy => (hWM y hy).1, by simp, ?_⟩
          rintro y ⟨⟨hy, hys⟩, hyD⟩
          rw [add_zero]
          set V := (P.side \ discSet P F.core F.disc) ∩ W
          have hcl : y ∈ closure (V ∩ F.regionSet) := by
            exact closure_mono (show W ∩ F.regionSet ⊆ V ∩ F.regionSet from
              fun x hx => ⟨⟨⟨hx.2.1.le, (F.regionSet_subset hx.2).2⟩, hx.1⟩, hx.2⟩)
              (hW.inter_closure ⟨hy, F.mem_closure_regionSet
                ⟨hys, fun i => ((hWM y hy).2.2 i).le⟩⟩)
          have hcw : ContinuousWithinAt (fun x => θ₀ x - argLift φ x) V y :=
            ((hθ₀ y ⟨hys, hyD⟩).mono inter_subset_left).sub
              (((continuousOn_argLift hφ.contMDiff.continuous (fun x hx => hφ.norm_eq_one x hx.1)
                fun x hx => hx.2 : ContinuousOn (argLift φ) {x | x ∈ P.side ∧ φ x ≠ 1}) y
                  ⟨hys, (hWM _ hy).1⟩).mono fun x hx => ⟨hx.1.1, (hWM x hx.2).1⟩)
          have h2 : (fun x => θ₀ x - argLift φ x) '' (V ∩ F.regionSet) ⊆ {0} := by
            rintro _ ⟨x, hx, rfl⟩
            exact sub_eq_zero.2 (hθ₀M x ((hWM x hx.1.2).2.1 hx.2))
          have := closure_mono h2 ((hcw.mono inter_subset_left).mem_closure_image hcl)
          rw [closure_singleton] at this
          exact sub_eq_zero.1 this
        · obtain ⟨-, i, z₀, hz₀D, hz₀i⟩ := hDs
          have hz₀ := F.subset_discSet hD hz₀D
          obtain ⟨W, A, B, hW, hzW, hWU, hA, hB, hAB, hmid, -⟩ :=
            F.exists_disc_sides hz₀ (hcont (hoff i z₀ hz₀.1.1 (Eq.ge hz₀i)))
          obtain ⟨y₁, hy₁, hy₁t, hy₁k⟩ := F.exists_mem_core_near hz₀ hz₀i (hW.mem_nhds hzW)
          obtain ⟨hy₁A, hy₁B⟩ := hmid y₁ hy₁ hy₁t ⟨i, hy₁k⟩
          have key : ∀ S ⊆ (W ∩ P.side) \ discSet P F.core F.disc, IsPreconnected S → y₁ ∈ S →
              ∀ y ∈ S, θ₀ y = argLift φ y + c i := fun S hS hSc hy₁S y hy => by
            let e : N → Circle := fun x => Circle.exp (argLift φ x + c i)
            obtain ⟨b, hb⟩ := exists_sub_eq_const_of_circleLift (g := e) hSc
              (hθ₀.mono fun x hx => ⟨(hS hx).1.2, (hS hx).2⟩)
              ((continuousOn_argLift hφ.contMDiff.continuous
                (fun x hx => hφ.norm_eq_one x (hS hx).1.2) fun x hx => hWU (hS hx).1.1).add
                  continuousOn_const)
              (fun x hx => by
                simp only [e]
                rw [Circle.ext_iff, Circle.coe_exp, Circle.coe_exp, hθ₀e x ⟨(hS hx).1.2, (hS hx).2⟩,
                  Complex.ofReal_add, add_mul, Complex.exp_add, hc1 i, mul_one,
                  exp_argLift (hφ.norm_eq_one x (hS hx).1.2)])
              fun x _ => rfl
            have h₁ := hb y₁ hy₁S
            simp only [Pi.add_apply, hθ₀K i y₁ hy₁.2 hy₁k] at h₁
            have h₂ := hb y hy
            simp only [Pi.add_apply] at h₂
            linarith
          refine ⟨z₀, hz₀D, W, c i, hW.mem_nhds hzW, fun y hy => hWU hy, hc1 i, fun y hy => ?_⟩
          rcases hAB.le hy with hy | hy
          exacts [key A (hAB.ge.trans' subset_union_left) hA hy₁A y hy,
            key B (hAB.ge.trans' subset_union_right) hB hy₁B y hy]
      refine ⟨⟨z₀, hDY hz₀D⟩, ?_, Subtype.val ⁻¹' W,
        fun y => argLift φ (y : N) + a, continuous_subtype_val.continuousAt.preimage_mem_nhds hW,
        ?_, ?_, ?_⟩
      · refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_ :
          IsPreconnected (Subtype.val ⁻¹' D : Set Y)).subset_connectedComponentIn
            (mem_connectedComponentIn hz : (z : N) ∈ D) (fun y hy => F.subset_discSet hD hy) hz₀D
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hDY]
        exact F.isPreconnected_of_mem_discs hD
      · exact ((continuousOn_argLift (S := {y | y ∈ P.side ∧ φ y ≠ 1}) hφ.contMDiff.continuous
          (fun y hy => hφ.norm_eq_one y hy.1) fun y hy => hy.2).comp
            continuous_subtype_val.continuousOn fun y hy => ⟨y.2.1, hWφ _ hy⟩).add
              continuousOn_const
      · refine fun y _ => (circleExp_eq_iff (hz := hφ.norm_eq_one y y.2.1)).2 ?_
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, ha, mul_one,
          exp_argLift (hφ.norm_eq_one y y.2.1)]
      · exact fun y hy => (hWθ _ ⟨⟨hy.1, y.2.1⟩, hy.2⟩).symm)
  refine ⟨fun y => if hy : y ∈ Y then θ₁ ⟨y, hy⟩ else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hθ₁.congr fun y => by simp
  · show Complex.exp (((if h : y ∈ Y then θ₁ ⟨y, h⟩ else 0 : ℝ) : ℂ) * Complex.I) = φ y
    rw [dif_pos (show y ∈ Y from hy)]
    exact (circleExp_eq_iff (hz := hφ.norm_eq_one y hy.1)).1 (hθ₁e ⟨y, hy⟩)

end Canon.Sutured.Frame

end
