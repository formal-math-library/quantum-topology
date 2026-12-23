/-
Larger squares about discs with polygonal rims inside the square.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.SegmentGraphs
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Complement
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Crosscut
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Enlarge

/-!
# A disc inside the square is the middle of a larger square

A closed disc with polygonal rim inside the square is a cell.  With the square put into the top
face of the cube, the rest of the surface of the cube is a cell with the same rim, by the
Schoenflies theorem, so the disc is the middle half of a square which stays in the face.

## Main results

* `Manifold3.Hyperbolisation.exists_square_around`: the larger square.
-/

open Set Function Topology Filter Metric Geometry Canon

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polyhedral graph is a union of finitely many segments with ends in it. -/
theorem IsPolyhedralGraph.exists_segments [FiniteDimensional ℝ E] {B : Set E}
    (h : IsPolyhedralGraph B) :
    ∃ S : Finset (E × E), (∀ p ∈ S, p.1 ∈ B ∧ p.2 ∈ B) ∧ B = ⋃ p ∈ S, segment ℝ p.1 p.2 := by
  classical
  obtain ⟨⟨K, hK, hKB⟩, 𝒯, h𝒯, h2, hsub⟩ := id h
  have hcard : ∀ s ∈ K.faces, s.card ≤ 2 := fun s hs => card_le_two_of_subset_segments (K.indep hs)
    h𝒯 h2 ((hKB ▸ K.convexHull_subset_space hs).trans hsub)
  have hends : ∀ s ∈ K.faces, ∃ a b : E, a ∈ s ∧ b ∈ s ∧
      convexHull ℝ (s : Set E) = segment ℝ a b := fun s hs => by
    rcases Nat.lt_or_ge s.card 2 with h2' | h2'
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
        (le_antisymm (by omega) (K.nonempty_of_mem_faces hs).card_pos)
      exact ⟨a, a, by simp, by simp, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 (le_antisymm (hcard s hs) h2')
      exact ⟨a, b, by simp, by simp, by simp [convexHull_pair]⟩
  choose a b ha hb hab using hends
  let pick : {s // s ∈ hK.toFinset} → E × E :=
    fun s => (a s.1 (hK.mem_toFinset.1 s.2), b s.1 (hK.mem_toFinset.1 s.2))
  refine ⟨hK.toFinset.attach.image pick, fun p hp => ?_, ?_⟩
  · obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hKB ▸ K.convexHull_subset_space (hK.mem_toFinset.1 hs) (subset_convexHull ℝ _ (ha _ _)),
      hKB ▸ K.convexHull_subset_space (hK.mem_toFinset.1 hs) (subset_convexHull ℝ _ (hb _ _))⟩
  · ext x
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop,
      Subtype.exists, ← hKB, SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, hs, hx⟩
      exact ⟨_, ⟨s, hK.mem_toFinset.2 hs, rfl⟩, hab s hs ▸ hx⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
      exact ⟨s, hK.mem_toFinset.1 hs, (hab s (hK.mem_toFinset.1 hs)).symm ▸ hx⟩

/-- The surface of the cube is a surface. -/
theorem isTopologicalManifold_plSphere_two :
    TopManifold.IsTopologicalManifold 2 (plSphere 2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
    (n := 2) (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).of_homeomorph
      (plSphereHomeomorph 2).symm

/-- A homeomorphism of the plane carrying the disc to the square carries the open disc to the
open square. -/
theorem image_ball_eq {h : ℂ ≃ₜ (Fin 2 → ℝ)} (hh : h '' closedBall 0 1 = plBall 2)
    (hhs : h '' sphere 0 1 = plSphere 1) : h '' ball 0 1 = ball 0 1 := by
  rw [← closedBall_sdiff_sphere, image_sdiff h.injective, hh, hhs, plBall_eq_closedBall,
    plSphere_eq_sphere, closedBall_sdiff_sphere]

/-- Each closed disc inside the square is the image of the middle half square by a homeomorphism
of the plane which moves nothing outside the open square. -/
theorem exists_homeomorph_middle {G : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hG : ContinuousOn G (plBall 2)) (hGi : InjOn G (plBall 2))
    (hGm : MapsTo G (plBall 2) (ball 0 1)) :
    ∃ H : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ), (∀ x, x ∉ ball 0 1 → H x = x) ∧
      H '' closedBall 0 (1 / 2) = G '' plBall 2 ∧ H '' sphere 0 (1 / 2) = G '' plSphere 1 := by
  obtain ⟨h, hh, hhs⟩ := MarkedSphere.exists_homeomorph_disc_square
  have hball := image_ball_eq hh hhs
  have hhm : ∀ z ∈ closedBall (0 : ℂ) 1, h z ∈ plBall 2 := fun z hz => hh ▸ mem_image_of_mem h hz
  set γ₁ : ℂ → ℂ := fun z => h.symm (G (h z))
  set γ₂ : ℂ → ℂ := fun z => h.symm ((1 / 2 : ℝ) • h z)
  have hc₁ : ContinuousOn γ₁ (closedBall 0 1) := h.symm.continuous.comp_continuousOn
    (hG.comp h.continuous.continuousOn hhm)
  have hi₁ : InjOn γ₁ (closedBall 0 1) := fun z hz w hw e =>
    h.injective (hGi (hhm z hz) (hhm w hw) (h.symm.injective e))
  have hc₂ : ContinuousOn γ₂ (closedBall 0 1) :=
    (h.symm.continuous.comp (h.continuous.const_smul (1 / 2 : ℝ))).continuousOn
  have hi₂ : InjOn γ₂ (closedBall 0 1) := fun z _ w _ e =>
    h.injective (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) (h.symm.injective e))
  have hsymm : ∀ y ∈ ball (0 : Fin 2 → ℝ) 1, h.symm y ∈ ball (0 : ℂ) 1 := fun y hy => by
    rw [← hball] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa using hz
  have hm₁ : γ₁ '' closedBall 0 1 ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsymm _ (hGm (hhm z hz))
  have hm₂ : γ₂ '' closedBall 0 1 ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine hsymm _ (mem_ball_zero_iff.2 ?_)
    have := hhm z hz
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at this
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith
  obtain ⟨R, hR1, hR⟩ := exists_lt_subset_ball (((isCompact_closedBall _ _).image_of_continuousOn
    hc₁).union ((isCompact_closedBall _ _).image_of_continuousOn hc₂)).isClosed
      (union_subset hm₁ hm₂)
  have hR0 : 0 < R := Metric.pos_of_mem_ball (hR (Or.inl ⟨0, mem_closedBall_self zero_le_one, rfl⟩))
  obtain ⟨Ψ₁, hΨ₁, hb₁⟩ := Jordan.exists_homeomorph_image_ball (half_pos hR0) (by linarith) hc₁ hi₁
    fun z hz => hR (.inl (mem_image_of_mem _ hz))
  obtain ⟨Ψ₂, hΨ₂, hb₂⟩ := Jordan.exists_homeomorph_image_ball (half_pos hR0) (by linarith) hc₂ hi₂
    fun z hz => hR (.inr (mem_image_of_mem _ hz))
  set H := ((h.symm.trans Ψ₂).trans Ψ₁.symm).trans h
  have hHfix : ∀ x, x ∉ ball (0 : Fin 2 → ℝ) 1 → H x = x := fun x hx => by
    have hn : R ≤ ‖h.symm x‖ := by
      by_contra hlt
      refine hx (hball ▸ ⟨h.symm x, mem_ball_zero_iff.2 ?_, h.apply_symm_apply x⟩)
      linarith [not_le.1 hlt]
    simp only [H, Homeomorph.trans_apply]
    rw [hΨ₂ _ hn, show Ψ₁.symm (h.symm x) = h.symm x from Ψ₁.symm_apply_eq.2 (hΨ₁ _ hn).symm,
      h.apply_symm_apply]
  have hscale : (fun x : Fin 2 → ℝ => (1 / 2 : ℝ) • x) '' ball 0 1 = ball 0 (1 / 2) := by
    rw [image_smul, _root_.smul_ball (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  have hHopen : H '' ball 0 (1 / 2) = G '' ball 0 1 := by
    have h1 : h.symm '' ball 0 (1 / 2) = γ₂ '' ball 0 1 := by
      rw [← hscale, ← hball, image_image, image_image]
    rw [show ⇑H = h ∘ Ψ₁.symm ∘ Ψ₂ ∘ h.symm from rfl, image_comp, image_comp, image_comp, h1, hb₂,
      ← hb₁, image_image Ψ₁.symm, image_congr fun z _ => Ψ₁.symm_apply_apply z, image_id', image_image,
      ← hball, image_image]
    exact image_congr fun z _ => h.apply_symm_apply _
  have hHclosed : H '' closedBall 0 (1 / 2) = G '' plBall 2 := by
    rw [← closure_ball (0 : Fin 2 → ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0), H.image_closure, hHopen]
    refine Subset.antisymm (closure_minimal (image_mono (plBall_eq_closedBall 2 ▸
      ball_subset_closedBall)) ((isCompact_plBall 2).image_of_continuousOn hG).isClosed) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ((hG x hx).mono (plBall_eq_closedBall 2 ▸ ball_subset_closedBall)).mem_closure_image ?_
    rw [closure_ball _ one_ne_zero]
    exact plBall_eq_closedBall 2 ▸ hx
  have hGi' : InjOn G (closedBall 0 1) := plBall_eq_closedBall 2 ▸ hGi
  refine ⟨H, hHfix, hHclosed, ?_⟩
  rw [← closedBall_sdiff_ball, image_sdiff H.injective, hHclosed, hHopen, plBall_eq_closedBall,
    plSphere_eq_sphere, ← hGi'.image_sdiff_subset ball_subset_closedBall,
    closedBall_sdiff_ball]

/-- **A disc inside the square is the middle half of a square.** -/
theorem exists_square_around {G : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hG : ContinuousOn G (plBall 2)) (hGi : InjOn G (plBall 2))
    (hGm : MapsTo G (plBall 2) (ball 0 1)) {Γ : Set (Fin 2 → ℝ)} (hgraph : IsPolyhedralGraph Γ)
    (hΓ : Γ ⊆ plBall 2) (hrimΓ : G '' plSphere 1 ⊆ Γ) :
    ∃ j, IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2) ∧ j '' plBall 2 ⊆ ball 0 1 ∧
      j '' closedBall 0 (1 / 2) = G '' plBall 2 ∧ j '' sphere 0 (1 / 2) = G '' plSphere 1 := by
  classical
  have hball : plBall 2 = closedBall (0 : Fin 2 → ℝ) 1 := plBall_eq_closedBall 2
  have hB : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := hball ▸ ball_subset_closedBall
  obtain ⟨S, hS, hSeq⟩ := IsPolyhedralGraph.exists_segments hgraph
  have hrimsub : G '' plSphere 1 ⊆ ball 0 1 :=
    (image_mono (plSphere_subset_plBall 1)).trans hGm.image_subset
  have hD : Ends.IsPLCell 1 (G '' plBall 2) (G '' plSphere 1) :=
    MarkedSphere.isPLCell_of_disc hG hGi (fun x hx => hB (hGm hx))
      (fun p hp => ⟨hΓ (hS p hp).1, hΓ (hS p hp).2⟩) (hrimΓ.trans hSeq.le)
  -- the square in the top of the cube
  let w : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 3 → ℝ := (Ends.wallPoint 1).comp
    (((1 / 2 : ℝ) • ContinuousAffineMap.id ℝ (Fin 2 → ℝ)).prod
      (ContinuousAffineMap.const ℝ _ (1 / 2 : ℝ)))
  have hw : ∀ y, w y = Ends.wallPoint 1 ((1 / 2 : ℝ) • y, 1 / 2) := fun y => by simp [w]
  have hwi : Injective w := fun x y h => by
    rw [hw, hw] at h
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (congrArg Prod.fst (Ends.wallPoint_injective h))
  let u : (Fin 3 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ :=
    ((2 : ℝ) • ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i.castSucc).toContinuousAffineMap
  have huw : ∀ y, u (w y) = y := fun y => by
    rw [hw, Ends.wallPoint_apply]
    funext i
    simp [u]
  have hwS : MapsTo w (plBall 2) (plSphere 2) := fun y hy => by
    rw [← Ends.wallPoint_image_union (n := 1), hw]
    refine .inl ⟨_, ⟨fun i => ?_, mem_singleton _⟩, rfl⟩
    have := hy i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    norm_num
    linarith [abs_nonneg (y i)]
  have hscale : ∀ r : ℝ, w '' ball 0 r = (fun y => Ends.wallPoint 1 (y, 1 / 2)) '' ball 0 (r / 2) ∧
      w '' sphere 0 r = (fun y => Ends.wallPoint 1 (y, 1 / 2)) '' sphere 0 (r / 2) := fun r => by
    rw [← show (fun y : Fin 2 → ℝ => (1 / 2 : ℝ) • y) '' ball 0 r = ball 0 (r / 2) by
        rw [image_smul, _root_.smul_ball (by norm_num : (1 / 2 : ℝ) ≠ 0)]; norm_num; ring_nf,
      ← show (fun y : Fin 2 → ℝ => (1 / 2 : ℝ) • y) '' sphere 0 r = sphere 0 (r / 2) by
        rw [image_smul, smul_sphere' (by norm_num : (1 / 2 : ℝ) ≠ 0)]; norm_num; ring_nf,
      image_image, image_image]
    exact ⟨image_congr fun y _ => hw y, image_congr fun y _ => hw y⟩
  obtain ⟨H, hHfix, hH, hHs⟩ := exists_homeomorph_middle hG hGi hGm
  have hHball : MapsTo H (plBall 2) (plBall 2) := fun x hx => by
    by_contra h
    have h' := hHfix (H x) fun hb => h (hB hb)
    exact h (by rwa [H.injective h'])
  -- the topological disc outside
  have hC₀ : Ends.IsPLCell 1 (plSphere 2 \ w '' ball 0 (1 / 2)) (w '' sphere 0 (1 / 2)) := by
    rw [(hscale _).1, (hscale _).2]
    exact MarkedSphere.isPLCell_compl_top (by norm_num) (by norm_num)
  obtain ⟨g, hg, hgR⟩ := hC₀
  let W := w '' plBall 2
  let X := plSphere 2 \ w '' ball 0 1
  let T : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p => if p ∈ W then w (H (u p)) else p
  have hXW : ∀ p ∈ X ∩ W, w (H (u p)) = p := by
    rintro _ ⟨hp, y, hy, rfl⟩
    rw [huw, hHfix y fun h => hp.2 ⟨y, h, rfl⟩]
  have hTW : EqOn T (fun p => w (H (u p))) W := fun p hp => if_pos hp
  have hTw : ∀ y ∈ plBall 2, T (w y) = w (H y) := fun y hy => by
    simp only [hTW (mem_image_of_mem w hy), huw]
  have hTX : EqOn T id X := fun p hp => by
    by_cases h : p ∈ W
    · simp [T, h, hXW p ⟨hp, h⟩]
    · simp [T, h]
  have hcover : X ∪ W = plSphere 2 := Subset.antisymm
    (union_subset sdiff_subset hwS.image_subset) fun p hp =>
      (em (p ∈ w '' ball 0 1)).elim (fun h => .inr (image_mono hB h)) fun h => .inl ⟨hp, h⟩
  have hwopen : ∀ s : Set (Fin 2 → ℝ), s ⊆ plBall 2 → IsOpen s →
      IsClosed (plSphere 2 \ w '' s) := fun s hs hso => by
    have := MarkedSphere.isClosed_sdiff_image (S := plSphere 2)
      (φ := id) (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _))
      hso w.continuous.continuousOn hwi.injOn (fun y hy => hwS (hs hy))
    exact this
  have hTc : ContinuousOn T (plSphere 2) := hcover ▸ ContinuousOn.union_of_isClosed
    (continuousOn_id.congr hTX)
    ((w.continuous.comp (H.continuous.comp u.continuous)).continuousOn.congr hTW)
    (hwopen _ hB isOpen_ball) ((isCompact_plBall 2).image w.continuous).isClosed
  have hTi : InjOn T (plSphere 2) := by
    rw [← hcover]
    intro p hp q hq hpq
    have key : ∀ a ∈ X, ∀ y ∈ plBall 2, T a = T (w y) → a = w y := by
      intro a ha y hy he
      rw [hTX ha, hTw y hy, id] at he
      have hy' : y ∉ ball (0 : Fin 2 → ℝ) 1 := fun h => ha.2 ⟨H y, by_contra fun h' =>
        h' (by rwa [H.injective (hHfix _ h')]), he.symm⟩
      rw [he, hHfix y hy']
    rcases hp with hp | ⟨y, hy, rfl⟩ <;> rcases hq with hq | ⟨y', hy', rfl⟩
    · rwa [hTX hp, hTX hq] at hpq
    · exact key p hp y' hy' hpq
    · exact (key q hq y hy hpq.symm).symm
    · rw [hTw y hy, hTw y' hy'] at hpq
      rw [H.injective (hwi hpq)]
  have hTim : ∀ s ⊆ plBall 2, T '' (w '' s) = w '' (H '' s) := fun s hs => by
    rw [image_image, image_image]
    exact image_congr fun y hy => hTw y (hs hy)
  have hTS : T '' plSphere 2 = plSphere 2 := by
    have hHb : H '' plBall 2 = plBall 2 := by
      refine Subset.antisymm hHball.image_subset fun y hy => ?_
      obtain ⟨x, rfl⟩ := H.surjective y
      by_contra h
      refine h (mem_image_of_mem H (by_contra fun hx => hx ?_))
      rwa [hHfix x fun hb => hx (hB hb)] at hy
    rw [← hcover, image_union, hTX.image_eq, image_id, hTim _ Subset.rfl, hHb]
  have hsmall : closedBall (0 : Fin 2 → ℝ) (1 / 2) ⊆ plBall 2 :=
    hball ▸ closedBall_subset_closedBall (by norm_num)
  obtain ⟨h, hh, hhs⟩ := MarkedSphere.exists_homeomorph_disc_square
  obtain ⟨Q, hQ, hQs⟩ := Ends.exists_complex_plSphere 2
  obtain ⟨K, hK, hsub, hseg⟩ := NormalSurfaces.Conjugacy.exists_subdivision_edges hQ
    (S.image fun p => (w p.1, w p.2)) fun p hp => by
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
      show segment ℝ (w p.1) (w p.2) ⊆ _
      rw [show segment ℝ (w p.1) (w p.2) = w '' segment ℝ p.1 p.2 from
        (image_segment ℝ (w : (Fin 2 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ) p.1 p.2).symm, hQs]
      exact (image_mono ((convex_plBall 2).segment_subset (hΓ (hS p hp').1)
        (hΓ (hS p hp').2))).trans hwS.image_subset
  have hKs : K.space = plSphere 2 := hsub.space_eq.trans hQs
  have hgm : ∀ z : closedBall (0 : ℂ) 1, g (h z) ∈ plSphere 2 := fun z =>
    (hg.bijOn.mapsTo (hh ▸ mem_image_of_mem h z.2)).1
  let δ : C(closedBall (0 : ℂ) 1, K.space) :=
    ⟨fun z => ⟨T (g (h z)), hKs ▸ hTS ▸ mem_image_of_mem T (hgm z)⟩,
      (hTc.comp_continuous (hg.isPiecewiseAffineOn.1.comp_continuous
        (h.continuous.comp continuous_subtype_val) fun z => hh ▸ mem_image_of_mem h z.2)
          hgm).subtype_mk _⟩
  have hδi : Injective δ := fun z z' e => Subtype.ext (h.injective (hg.bijOn.injOn
    (hh ▸ mem_image_of_mem h z.2) (hh ▸ mem_image_of_mem h z'.2)
      (hTi (hgm z) (hgm z') (congrArg Subtype.val e))))
  have hrange : range (fun z => (δ z : Fin 3 → ℝ)) = plSphere 2 \ w '' (G '' ball 0 1) := by
    have h1 : range (fun z : closedBall (0 : ℂ) 1 => g (h z)) = g '' plBall 2 := by
      rw [← hh, image_image]
      ext x
      simp
    rw [show (fun z => (δ z : Fin 3 → ℝ)) = T ∘ fun z : closedBall (0 : ℂ) 1 => g (h z) from rfl,
      range_comp, h1, hg.bijOn.image_eq, hTi.image_sdiff_subset
        ((image_mono (hB.trans' (ball_subset_ball (by norm_num)))).trans hwS.image_subset),
      hTS, hTim _ ((ball_subset_closedBall).trans hsmall)]
    congr 2
    rw [← closedBall_sdiff_sphere, image_sdiff H.injective, hH, hHs,
      ← hGi.image_sdiff_subset (plSphere_subset_plBall 1), hball, plSphere_eq_sphere,
      closedBall_sdiff_sphere]
  have hrim : (fun z => (δ z : Fin 3 → ℝ)) '' {z | ‖(z : ℂ)‖ = 1} = w '' (G '' plSphere 1) := by
    have h1 : (fun z : closedBall (0 : ℂ) 1 => g (h z)) '' {z | ‖(z : ℂ)‖ = 1} =
        g '' plSphere 1 := by
      rw [← hhs, image_image]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
    rw [show (fun z => (δ z : Fin 3 → ℝ)) = T ∘ fun z : closedBall (0 : ℂ) 1 => g (h z) from rfl,
      image_comp, h1, hgR, hTim _ (sphere_subset_closedBall.trans hsmall), hHs]
  have hM : TopManifold.IsTopologicalManifold 2 K.space :=
    isTopologicalManifold_plSphere_two.of_homeomorph (Homeomorph.setCongr hKs.symm)
  obtain ⟨j₁, hj₁, hj₁r⟩ := NormalSurfaces.Conjugacy.exists_bijOn_plBall_of_disc hM hK hδi <| by
    rw [hrim]
    refine (image_mono (hrimΓ.trans hSeq.le)).trans ?_
    rw [image_iUnion₂]
    refine iUnion₂_subset fun p hp => ?_
    rw [show w '' segment ℝ p.1 p.2 = segment ℝ (w p.1) (w p.2) from
      image_segment ℝ (w : (Fin 2 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ) p.1 p.2]
    exact hseg _ (Finset.mem_image_of_mem _ hp)
  have hC : Ends.IsPLCell 1 (plSphere 2 \ w '' (G '' ball 0 1)) (w '' (G '' plSphere 1)) :=
    ⟨j₁, hrange ▸ hj₁, hj₁r.trans hrim⟩
  have hwD : Ends.IsPLCell 1 (w '' (G '' plBall 2)) (w '' (G '' plSphere 1)) :=
    hD.image (.of_affine w hwi.injOn.bijOn_image)
  have hG0 : G 0 ∉ G '' plSphere 1 := fun ⟨y, hy, he⟩ => (Ends.zero_mem_plBall_sdiff 1).2
    (hGi (plSphere_subset_plBall 1 hy) (Ends.zero_mem_plBall_sdiff 1).1 he ▸ hy)
  have hDC : w '' (G '' plBall 2) ∩ (plSphere 2 \ w '' (G '' ball 0 1)) ⊆
      w '' (G '' plSphere 1) := by
    rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy'⟩
    refine mem_image_of_mem w (mem_image_of_mem G ?_)
    rw [hball, mem_closedBall_zero_iff] at hx
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
    exact hx.antisymm (not_lt.1 fun h => hy'.2
      (mem_image_of_mem w (mem_image_of_mem G (mem_ball_zero_iff.2 h))))
  obtain ⟨j, hj, hjm, hjP, hjD, -⟩ := MarkedSphere.exists_enlarge hwD hC hDC
    (P := X) (((isCompact_plSphere 2).of_isClosed_subset (hwopen _ hB isOpen_ball) sdiff_subset))
    (sdiff_subset_sdiff_right (image_mono ((image_mono hB).trans hGm.image_subset)))
    (disjoint_left.2 fun p hp ⟨y, hy, he⟩ => hp.2 ⟨y, hrimsub hy, he⟩)
    (x₀ := w (G 0)) (mem_image_of_mem w (mem_image_of_mem G (Ends.zero_mem_plBall_sdiff 1).1))
    (fun ⟨y, hy, he⟩ => hG0 (hwi he ▸ hy))
  have hjW : ∀ x ∈ plBall 2, ∃ y ∈ ball (0 : Fin 2 → ℝ) 1, w y = j x := fun x hx => by
    by_contra h
    refine (disjoint_left.1 hjP (mem_image_of_mem j hx)) ⟨?_, fun ⟨y, hy, he⟩ => h ⟨y, hy, he⟩⟩
    rcases hjm hx with h' | h'
    · exact ((image_mono ((hGm.image_subset).trans hB)).trans hwS.image_subset) h'
    · exact h'.1
  have hui : InjOn u (j '' plBall 2) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
    obtain ⟨y, -, hy⟩ := hjW x hx
    obtain ⟨y', -, hy'⟩ := hjW x' hx'
    rw [← hy, ← hy', huw, huw] at e
    rw [← hy, ← hy', e]
  have hcomp : IsPiecewiseAffineBijOn (u ∘ j) (plBall 2) ((u ∘ j) '' plBall 2) := by
    rw [image_comp]
    exact (IsPiecewiseAffineBijOn.of_affine u hui.bijOn_image).comp hj
  have hback : ∀ s, u '' (w '' s) = s := fun s => by
    rw [image_image, image_congr fun y _ => huw y, image_id']
  refine ⟨u ∘ j, hcomp, ?_, by rw [image_comp, hjD, hback], ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hjW x hx
    rw [comp_apply, ← hy', huw]
    exact hy
  · have hD' : (u ∘ j) '' closedBall 0 (1 / 2) = H '' closedBall 0 (1 / 2) := by
      rw [image_comp, hjD, hback, hH]
    have hpl : IsPiecewiseAffineBijOn (u ∘ j) (plBall 2) ((u ∘ j) '' plBall 2) := hcomp
    have hint : interior (H '' closedBall 0 (1 / 2)) = H '' ball 0 (1 / 2) := by
      rw [← H.image_interior, interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hop : (u ∘ j) '' ball 0 (1 / 2) ⊆ H '' ball 0 (1 / 2) := by
      rw [← hint]
      refine interior_maximal ((image_mono ball_subset_closedBall).trans hD'.le)
        (isOpen_image_of_continuousOn_injOn isOpen_ball
          (hpl.isPiecewiseAffineOn.1.mono (ball_subset_closedBall.trans hsmall))
          (hpl.bijOn.injOn.mono (ball_subset_closedBall.trans hsmall)))
    have hsph : Disjoint ((u ∘ j) '' sphere 0 (1 / 2)) (H '' ball 0 (1 / 2)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hxH
      rw [← hint] at hxH
      have hxb : x ∈ ball (0 : Fin 2 → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm] at hx
        rw [mem_ball_zero_iff, hx]
        norm_num
      have hev : ∀ᶠ y in 𝓝 x, y ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2) := by
        filter_upwards [((hpl.isPiecewiseAffineOn.1.mono hB).continuousAt
          (isOpen_ball.mem_nhds hxb)).eventually (isOpen_interior.mem_nhds hxH),
          isOpen_ball.mem_nhds hxb] with y hy hyb
        obtain ⟨z, hz, he⟩ := hD'.ge (interior_subset hy)
        exact hpl.bijOn.injOn (hsmall hz) (hB hyb) he ▸ hz
      have : x ∈ interior (closedBall (0 : Fin 2 → ℝ) (1 / 2)) := mem_interior_iff_mem_nhds.2 hev
      rw [interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0), mem_ball_zero_iff] at this
      rw [mem_sphere_zero_iff_norm] at hx
      linarith
    rw [← hHs]
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨z, hz, rfl⟩ := hD'.le (image_mono sphere_subset_closedBall hy)
      refine mem_image_of_mem H ?_
      rcases (ball_union_sphere (x := (0 : Fin 2 → ℝ)) (ε := 1 / 2)).ge hz with h' | h'
      · exact absurd (mem_image_of_mem H h') (disjoint_left.1 hsph hy)
      · exact h'
    · obtain ⟨x, hx, rfl⟩ := hD'.ge (image_mono sphere_subset_closedBall hy)
      refine mem_image_of_mem _ ?_
      rcases (ball_union_sphere (x := (0 : Fin 2 → ℝ)) (ε := 1 / 2)).ge hx with h' | h'
      · obtain ⟨z, hz, he⟩ := hop (mem_image_of_mem _ h')
        obtain ⟨z', hz', he'⟩ := hy
        rw [H.injective (he.trans he'.symm)] at hz
        rw [mem_sphere_zero_iff_norm] at hz'
        rw [mem_ball_zero_iff] at hz
        linarith
      · exact h'

end Manifold3.Hyperbolisation
