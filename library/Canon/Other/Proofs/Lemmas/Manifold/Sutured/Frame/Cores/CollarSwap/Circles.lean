import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.InnermostRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.EdgeLines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SwapEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCharts
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.ReachFrontier
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat

/-!
# Circles of a sheet on the edge of a side in the piece

Let lines cross the edge of a side in the piece. The sheet meets the edge in circles, next to each
of which lie halves of the edge and of the sheet. If from every circle the sheet outside the side
leads to the edge of the piece and the open sheet is incompressible, a circle that bounds a disc in
the edge bounds one in the sheet inside the side, which is all of the sheet there about it.

## Main results

* `Canon.Sutured.IsEdgeLines.exists_retreat`
* `Canon.Sutured.IsEdgeLines.exists_halves`
* `Canon.Sutured.Piece.IsSheet.exists_sheetDisc`
-/

noncomputable section

open Set Metric Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {k θ : N → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N}
  {X : (x : N) → TangentSpace (𝓡 3) x}

/-- A small distance from a whole turn excludes the others. -/
theorem eq_of_turn_of_abs_sub_lt {n m : ℤ} {r : ℝ} (hr : r = 2 * π * m)
    (h : |r - 2 * π * n| < π) : m = n := by
  have h2 : |((m - n : ℤ) : ℝ)| < 1 := by
    have h1 : |r - 2 * π * n| = 2 * π * |((m - n : ℤ) : ℝ)| := by
      rw [hr, show 2 * π * (m : ℝ) - 2 * π * n = 2 * π * ((m - n : ℤ) : ℝ) by push_cast; ring,
        abs_mul, abs_of_pos two_pi_pos]
    nlinarith [pi_pos, abs_nonneg ((m - n : ℤ) : ℝ)]
  have h3 : |m - n| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h3
  omega

/-- In the band the sheet is where the lift has whole turns. -/
theorem mem_sheet_iff_turn (hband : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x})
    (hlift : ∀ x, -δ ≤ k x → φ x = Complex.exp (θ x * Complex.I)) {x : N} (hx : -δ ≤ k x) :
    x ∈ P.sheet φ ↔ ∃ n : ℤ, θ x = 2 * π * n := by
  rw [← exp_mul_I_eq_one_iff_turn, ← hlift x hx]
  exact ⟨And.right, fun h => ⟨le_of_lt (show 0 < P.height x from hband hx), h⟩⟩

namespace IsEdgeLines

/-- The part of the sheet outside the side retreats along the lines below a level in the band. -/
theorem exists_retreat (h : IsEdgeLines k θ δ η M Φ X) (hk : Continuous k)
    (hband : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x})
    (hlift : ∀ x, -δ ≤ k x → φ x = Complex.exp (θ x * Complex.I)) {d : ℝ} (hd : d ∈ Icc 0 δ) :
    ∃ R : N → N, Continuous R ∧ (∀ x, k x ≤ -d → R x = x) ∧
      (∀ x, -d ≤ k x → R x = Φ (-(k x + d)) x) ∧
      ∀ x ∈ P.sheet φ, k x ≤ 0 → R x ∈ P.sheet φ ∧ k (R x) ≤ -d := by
  refine ⟨fun x => Φ (-max 0 (k x + d)) x,
    h.continuous.comp (((continuous_const.max (hk.add continuous_const)).neg).prodMk continuous_id),
    fun x hx => ?_, fun x hx => ?_, fun x hx hk0 => ?_⟩
  · simp only [max_eq_left (show k x + d ≤ 0 by linarith), neg_zero, h.map_zero]
  · simp only [max_eq_right (show 0 ≤ k x + d by linarith)]
  · rcases le_total (k x + d) 0 with hle | hle
    · simp only [max_eq_left hle, neg_zero, h.map_zero]
      exact ⟨hx, by linarith⟩
    simp only [max_eq_right hle]
    have hx' : |k x| ≤ δ := abs_le.2 ⟨by linarith [hd.2], by linarith [hd.1, hd.2]⟩
    have hτ : |k x + -(k x + d)| ≤ δ := by
      rw [show k x + -(k x + d) = -d by ring, abs_neg, abs_of_nonneg hd.1]
      exact hd.2
    have hkR : k (Φ (-(k x + d)) x) = -d := by
      rw [h.height x _ hx' hτ]
      ring
    have hlow : -δ ≤ k x := by linarith [hd.2]
    obtain ⟨n, hn⟩ := (mem_sheet_iff_turn hband hlift hlow).1 hx
    exact ⟨(mem_sheet_iff_turn hband hlift (by rw [hkR]; linarith [hd.2])).2
      ⟨n, h.turn x _ n hx' hτ hn⟩, hkR.le⟩

/-- At a whole turn the joint differential of `k` and the angle is onto. -/
theorem transverse_turn (h : IsEdgeLines k θ δ η M Φ X) (hη : 0 ≤ η) {x : N} (hx : |k x| ≤ δ)
    {n : ℤ} (hn : θ x = 2 * π * n) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x) :=
  h.transverse x hx (by
    rw [hn, show 2 * π * n / 2 = n * π by ring, sin_int_mul_pi, abs_zero]
    exact hη)

variable [IsManifold (𝓡 3) ∞ N]

/-- About a turn in the band there are neighbourhoods in which both halves of its levels of `k`
and of `θ` are connected and reach it. -/
theorem exists_halves (h : IsEdgeLines k θ δ η M Φ X) (hη : 0 ≤ η)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {p : N}
    (hp : |k p| ≤ δ) {n : ℤ} (hn : θ p = 2 * π * n) {O : Set N} (hO : O ∈ 𝓝 p) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ ∀ T : Set (ℝ × ℝ), Convex ℝ T → (k p, θ p) ∈ closure T →
      IsPreconnected (W ∩ (fun y => (k y, θ y)) ⁻¹' T) ∧
      p ∈ closure (W ∩ (fun y => (k y, θ y)) ⁻¹' T) := by
  obtain ⟨W, hW, hpW, hWO, -, -, hC⟩ :=
    exists_submersion_box (hk.prodMk_space hθ) (h.transverse_turn hη hp hn) hO
  exact ⟨W, hW, hpW, hWO, fun T hT hpT => ⟨(hC T hT).1, (hC T hT).2 p hpW hpT⟩⟩

/-- The sheet meets the edge in a compact one-manifold. -/
theorem isCompact_hasArcs_edge [CompactSpace N] (h : IsEdgeLines k θ δ η M Φ X) (hη : 0 ≤ η)
    (hδ : 0 ≤ δ) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hband : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x})
    (hlift : ∀ x, -δ ≤ k x → φ x = Complex.exp (θ x * Complex.I)) :
    IsCompact ({x | k x = 0} ∩ P.sheet φ) ∧ HasArcs ↥({x | k x = 0} ∩ P.sheet φ) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => sin (θ x / 2) :=
    (contDiff_sin.comp (contDiff_id.div_const 2)).contMDiff.comp hθ
  have heq : {x | k x = 0} ∩ P.sheet φ = {x | x ∈ univ ∧ k x = 0 ∧ sin (θ x / 2) = 0} := by
    ext x
    refine ⟨fun ⟨hx, hs⟩ => ⟨mem_univ _, hx, ?_⟩, fun ⟨_, hx, hs⟩ => ⟨hx, ?_⟩⟩
    · obtain ⟨n, hn⟩ := (mem_sheet_iff_turn hband hlift
        (show -δ ≤ k x by rw [show k x = 0 from hx]; linarith)).1 hs
      rw [hn, show 2 * π * n / 2 = n * π by ring, sin_int_mul_pi]
    · obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
      exact (mem_sheet_iff_turn hband hlift (by linarith)).2 ⟨n, by linarith⟩
  rw [heq]
  refine ⟨IsClosed.isCompact ?_, hasArcs_pairZeros_inter hk hσ isOpen_univ fun x _ hx hs p => ?_⟩
  · simp only [mem_univ, true_and]
    exact (isClosed_eq hk.continuous continuous_const).inter
      (isClosed_eq hσ.continuous continuous_const)
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
  have hθd := (hθ x).mdifferentiableAt hd0
  have hkd := (hk x).mdifferentiableAt hd0
  have hcos : cos (θ x / 2) ≠ 0 := fun h0 => by
    have := sin_sq_add_cos_sq (θ x / 2)
    rw [hs, h0] at this
    norm_num at this
  obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair hkd hθd
    (h.transverse_turn hη (by rw [hx, abs_zero]; exact hδ) (n := n) (by linarith))
    (show ℝ × ℝ from p).1 ((show ℝ × ℝ from p).2 / (cos (θ x / 2) / 2))
  refine ⟨v, (mfderiv_pair_apply hkd ((hσ x).mdifferentiableAt hd0) v).trans
    (Prod.ext hv ?_)⟩
  have hF : HasDerivAt (fun r => sin (r / 2)) (cos (θ x / 2) * (1 / 2)) (θ x) :=
    ((hasDerivAt_id' (θ x)).div_const 2).sin
  refine (DFunLike.congr_fun (hF.hasFDerivAt.hasMFDerivAt.comp x hθd.hasMFDerivAt).mfderiv v).trans
    ?_
  show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v) * (cos (θ x / 2) * (1 / 2)) = _
  rw [hv']
  field_simp

end IsEdgeLines

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- **The disc in the sheet.** A circle of an incompressible sheet on the edge that bounds a disc
there bounds one in the sheet inside the side, which is all of the sheet there about it, when from
the edge the sheet leads outside the side to the edge of the piece. -/
theorem Piece.IsSheet.exists_sheetDisc (hφ : P.IsSheet φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (h : IsEdgeLines k θ δ η M Φ X) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hband : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x})
    (hlift : ∀ x, -δ ≤ k x → φ x = Complex.exp (θ x * Complex.I))
    (houter : ∀ x, k x = 0 → φ x = 1 →
      (connectedComponentIn (P.sheet φ ∩ {y | k y ≤ 0}) x ∩ P.edge).Nonempty)
    {g : ℂ → N} (hg : IsDiscMap g) (hgE : MapsTo g (closedBall 0 1) {x | k x = 0})
    (hgS : g '' sphere 0 1 ⊆ P.sheet φ) :
    ∃ G : ℂ → N, IsDiscMap G ∧ G '' sphere 0 1 = g '' sphere 0 1 ∧
      MapsTo G (closedBall 0 1) {x | 0 ≤ k x ∧ φ x = 1} ∧ MapsTo G (ball 0 1) {x | 0 < k x} ∧
      ∀ x ∈ G '' closedBall 0 1, ∀ᶠ y in 𝓝 x, 0 ≤ k y → φ y = 1 →
        y ∈ G '' closedBall 0 1 := by
  classical
  set Y : Set N := {y | 0 < P.height y ∧ φ y = 1}
  have hY : HasPlaneCharts Y := by
    have h := hφ.hasPlaneCharts_sheet
    rwa [show {x | x ∈ P.sheet φ ∧ 0 < P.height x} = Y from
      ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩] at h
  have hpos : ∀ x, -δ ≤ k x → 0 < P.height x := fun x hx => hband hx
  -- the loop is null in the open piece, so in the open sheet
  have hcir : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hgY : ∀ u : Circle, g u ∈ Y := fun u => by
    have := hgE (sphere_subset_closedBall (hcir u))
    exact ⟨hpos _ (by rw [show k (g u) = 0 from this]; linarith),
      (hgS (mem_image_of_mem g (hcir u))).2⟩
  let γ : C(Circle, Y) := ⟨fun u => ⟨g u, hgY u⟩, (hg.continuousOn.comp_continuous
    continuous_subtype_val fun u => sphere_subset_closedBall (hcir u)).subtype_mk _⟩
  have hnull : γ.Nullhomotopic := nullhomotopic_of_injective _ γ (hinc _)
    (Chartwise.nullhomotopic_of_disc hg.continuousOn
      (fun z hz => hpos _ (by rw [show k (g z) = 0 from hgE hz]; linarith)) _ fun u => rfl)
  obtain ⟨f, hf, hfY, hfe⟩ := Chartwise.exists_disc_of_nullhomotopic γ hnull
  let f' : ℂ → Y := fun z => if hz : f z ∈ Y then ⟨f z, hz⟩ else γ 1
  have hf' : ∀ z ∈ closedBall (0 : ℂ) 1, (f' z : N) = f z := fun z hz => by
    simp only [f', dif_pos (hfY hz)]
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, ∃ u : Circle, (u : ℂ) = z := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩, rfl⟩
  have hfs : ∀ z ∈ sphere (0 : ℂ) 1, (f' z : N) = g z := fun z hz => by
    obtain ⟨u, rfl⟩ := hsph z hz
    rw [hf' _ (sphere_subset_closedBall hz), hfe]
    rfl
  obtain ⟨G', hG', hG's⟩ := exists_isDiscMap_of_injOn_sphere hY
    (IsInducing.subtypeVal.continuousOn_iff.2 (hf.congr hf')) fun a ha b hb e =>
      hg.injOn (sphere_subset_closedBall ha) (sphere_subset_closedBall hb)
        (by rw [← hfs a ha, ← hfs b hb, e])
  set G : ℂ → N := fun z => (G' z : N)
  have hG : IsDiscMap G := ⟨continuous_subtype_val.comp_continuousOn hG'.continuousOn,
    Subtype.val_injective.comp_injOn hG'.injOn⟩
  have hGY : MapsTo G (closedBall 0 1) Y := fun z _ => (G' z).2
  have hGs : G '' sphere 0 1 = g '' sphere 0 1 := by
    rw [show G = Subtype.val ∘ G' from rfl, image_comp, hG's, ← image_comp]
    exact image_congr hfs
  have hrim : ∀ x ∈ G '' sphere 0 1, k x = 0 := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hGs.subset hx
    exact hgE (sphere_subset_closedBall hz)
  obtain ⟨O, hO, hOe⟩ := hG.exists_isOpen_inter_eq hY hGY
  have hsplit : ∀ x ∈ G '' closedBall 0 1, x ∈ G '' ball 0 1 ∨ x ∈ G '' sphere 0 1 := by
    rw [← ball_union_sphere, image_union]
    exact fun x hx => hx
  -- the disc is inside
  have hin : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ k (G z) := by
    intro z hz
    by_contra! hneg
    set S := G '' closedBall 0 1
    have hzS : G z ∈ S := mem_image_of_mem G (ball_subset_closedBall hz)
    have hX : IsClosed {y | k y ≤ 0} := isClosed_le hk.continuous continuous_const
    have hzC := mem_connectedComponentIn
      (show G z ∈ S ∩ {y | k y ≤ 0} from ⟨hzS, hneg.le⟩)
    set W := connectedComponentIn (S ∩ {y | k y ≤ 0}) (G z)
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, k w = 0 := by
      by_cases hsub : S ⊆ {y | k y ≤ 0}
      · have h1 : G 1 ∈ G '' sphere 0 1 := mem_image_of_mem G (by simp)
        refine ⟨G 1, hG.isPreconnected_image.subset_connectedComponentIn
          (F := S ∩ {y | k y ≤ 0}) hzS
          (fun y hy => ⟨hy, hsub hy⟩) (mem_image_of_mem G (by simp)), hrim _ h1⟩
      · obtain ⟨w, hw, hwf⟩ := connectedComponentIn_inter_frontier_nonempty
          hG.isPreconnected_image hG.isCompact_image hX hzS hneg.le hsub
        exact ⟨w, hw, frontier_le_subset_eq hk.continuous continuous_const hwf⟩
    have hWS : W ⊆ P.sheet φ ∩ {y | k y ≤ 0} := fun y hy => by
      obtain ⟨⟨v, hv, rfl⟩, hy0⟩ := connectedComponentIn_subset _ _ hy
      exact ⟨⟨(hGY hv).1.le, (hGY hv).2⟩, hy0⟩
    obtain ⟨e, heC, he⟩ := houter w hw0 (hWS hwW).1.2
    set d := min δ (-k (G z))
    have hd : d ∈ Ioc 0 δ := ⟨lt_min hδ (by linarith), min_le_left _ _⟩
    obtain ⟨R, hR, hRfix, -, hRS⟩ := h.exists_retreat (P := P) hk.continuous hband hlift
      (Ioc_subset_Icc_self hd)
    set U := W ∪ connectedComponentIn (P.sheet φ ∩ {y | k y ≤ 0}) w
    have hU : IsPreconnected U := isPreconnected_connectedComponentIn.union w hwW
      (mem_connectedComponentIn (hWS hwW)) isPreconnected_connectedComponentIn
    have hUS : ∀ y ∈ U, y ∈ P.sheet φ ∧ k y ≤ 0 :=
      union_subset hWS (connectedComponentIn_subset _ _)
    have hed : k e ≤ -d := by
      by_contra! hlt
      exact (hpos e (by linarith [hd.2])).ne' he
    obtain ⟨v, hv, ⟨hvO, hvh⟩, hvS⟩ := (hU.image R hR.continuousOn) (O ∩ {y | 0 < P.height y})
      Sᶜ (hO.inter (isOpen_lt continuous_const P.continuous_height))
      hG.isCompact_image.isClosed.isOpen_compl
      (fun v hv => by
        obtain ⟨y, hy, rfl⟩ := hv
        obtain ⟨hRy, hRk⟩ := hRS y (hUS y hy).1 (hUS y hy).2
        by_cases hS : R y ∈ S
        · rcases hsplit _ hS with hb | hs
          · exact .inl ⟨(hOe.superset hb).2, (hOe.superset hb).1.1⟩
          · linarith [hrim _ hs, hd.1]
        · exact .inr hS)
      ⟨G z, ⟨G z, .inl hzC, hRfix _ (by linarith [min_le_right δ (-k (G z))])⟩,
        (hOe.superset (mem_image_of_mem G hz)).2, (hOe.superset (mem_image_of_mem G hz)).1.1⟩
      ⟨e, ⟨e, .inr heC, hRfix e hed⟩, fun hS => by
        obtain ⟨v, hv, hve⟩ := hS
        exact (hGY hv).1.ne' (hve ▸ he)⟩
    obtain ⟨y, hy, rfl⟩ := hv
    exact hvS (image_mono ball_subset_closedBall
      (hOe.subset ⟨⟨hvh, (hRS y (hUS y hy).1 (hUS y hy).2).1.2⟩, hvO⟩))
  have hin' : MapsTo G (ball 0 1) {x | 0 < k x} := fun z hz => by
    refine (hin z hz).lt_of_ne fun h0 => ?_
    have hx : -δ ≤ k (G z) := by linarith
    obtain ⟨hGz, hGzO⟩ := hOe.superset (mem_image_of_mem G hz)
    obtain ⟨n, hn⟩ := (mem_sheet_iff_turn hband hlift hx).1 ⟨hGz.1.le, hGz.2⟩
    obtain ⟨W, hW, hzW, hWO, hhalf⟩ := h.exists_halves hη hk hθ (p := G z)
      (by rw [← h0, abs_zero]; exact hδ.le) hn
      ((hO.inter (isOpen_lt continuous_const hk.continuous)).mem_nhds
        (show G z ∈ O ∧ -δ < k (G z) from ⟨hGzO, by linarith⟩))
    obtain ⟨y, hyW, hyk, hyθ⟩ := (closure_nonempty_iff.1 ⟨_, (hhalf (Iio 0 ×ˢ {2 * π * n})
      ((convex_Iio 0).prod (convex_singleton _))
      (by rw [closure_prod_eq, closure_Iio]; exact ⟨h0.ge, by simp [hn]⟩)).2⟩)
    have hy1 : -δ ≤ k y := (hWO hyW).2.le
    have hyS := (mem_sheet_iff_turn hband hlift hy1).2 ⟨n, hyθ⟩
    obtain ⟨v, hv, rfl⟩ := hOe.subset (⟨⟨hpos y hy1, hyS.2⟩, (hWO hyW).1⟩ : y ∈ Y ∩ O)
    exact (hin v hv).not_gt hyk
  refine ⟨G, hG, hGs, fun z hz => ⟨?_, (hGY hz).2⟩, hin', fun x hx => ?_⟩
  · rcases hsplit _ (mem_image_of_mem G hz) with ⟨v, hv, hvz⟩ | hs
    · exact hvz ▸ hin v hv
    · exact (hrim _ hs).ge
  rcases hsplit x hx with hb | hs
  · obtain ⟨hxY, hxO⟩ := hOe.superset hb
    filter_upwards [hO.mem_nhds hxO,
      (isOpen_lt continuous_const P.continuous_height).mem_nhds hxY.1] with y hyO hyh _ hy1
    exact image_mono ball_subset_closedBall (hOe.subset ⟨⟨hyh, hy1⟩, hyO⟩)
  -- on the rim
  have hx0 := hrim x hs
  have hxS : x ∈ P.sheet φ := hgS (hGs.subset hs)
  obtain ⟨n, hn⟩ := (mem_sheet_iff_turn hband hlift (by linarith)).1 hxS
  obtain ⟨hC, hA⟩ := h.isCompact_hasArcs_edge hη hδ.le hk hθ hband hlift
  have hCrim := (hG.rim_eq_component hC hA (hGs.trans_subset fun y hy =>
    ⟨hrim y (hGs.superset hy), hgS hy⟩)).2 x hs
  obtain ⟨W, hW, hxW, hWO, hhalf⟩ := h.exists_halves hη hk hθ (by rw [hx0, abs_zero]; exact hδ.le)
    hn (inter_mem hCrim (inter_mem
      ((isOpen_lt (hθ.continuous.sub continuous_const).abs continuous_const).mem_nhds
        (show |θ x - 2 * π * n| < π by simp [hn, pi_pos]))
      ((isOpen_lt continuous_const hk.continuous).mem_nhds (show -δ < k x by linarith))))
  obtain ⟨hpre, hcl⟩ := hhalf (Ioi 0 ×ˢ {2 * π * n}) ((convex_Ioi 0).prod (convex_singleton _))
    (by rw [closure_prod_eq, closure_Ioi]; exact ⟨hx0.ge, by simp [hn]⟩)
  have hWY : W ∩ (fun y => (k y, θ y)) ⁻¹' (Ioi 0 ×ˢ {2 * π * n}) ⊆ Y := by
    rintro y ⟨hy, -, hyθ⟩
    have hy1 : -δ ≤ k y := (hWO hy).2.2.le
    exact ⟨hpos y hy1, ((mem_sheet_iff_turn hband hlift hy1).2 ⟨n, hyθ⟩).2⟩
  have hball : W ∩ (fun y => (k y, θ y)) ⁻¹' (Ioi 0 ×ˢ {2 * π * n}) ⊆ G '' ball 0 1 := by
    refine (hG.subset_or_disjoint_of_disjoint_rim hY hGY hpre hWY
      (disjoint_left.2 fun y hy hys => hy.2.1.ne' (hrim y hys))).resolve_right fun hd => ?_
    obtain ⟨z, hz, rfl⟩ := hs
    obtain ⟨y, hyW, v, hv, rfl⟩ := mem_closure_iff.1
      (hG.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le) W hW hxW
    have hy1 : -δ ≤ k (G v) := (hWO hyW).2.2.le
    obtain ⟨m, hm⟩ := (mem_sheet_iff_turn hband hlift hy1).1
      ⟨(hGY (ball_subset_closedBall hv)).1.le, (hGY (ball_subset_closedBall hv)).2⟩
    obtain rfl := eq_of_turn_of_abs_sub_lt hm (hWO hyW).2.1
    exact disjoint_left.1 hd ⟨hyW, hin' hv, hm⟩ (mem_image_of_mem G (ball_subset_closedBall hv))
  filter_upwards [hW.mem_nhds hxW] with y hy hk0 hy1
  have hyl : -δ ≤ k y := (hWO hy).2.2.le
  have hyS : y ∈ P.sheet φ := ⟨(hpos y hyl).le, hy1⟩
  rcases hk0.eq_or_lt with he | hlt
  · exact image_mono sphere_subset_closedBall ((hWO hy).1 ⟨he.symm, hyS⟩)
  · obtain ⟨m, hm⟩ := (mem_sheet_iff_turn hband hlift hyl).1 hyS
    obtain rfl := eq_of_turn_of_abs_sub_lt hm (hWO hy).2.1
    exact image_mono ball_subset_closedBall (hball ⟨hy, hlt, hm⟩)

end Canon.Sutured

end
