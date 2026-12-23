import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CappedDisc
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.EnclosingCurve

/-!
# A surface with two circles which caps to a sphere is an annulus

The closed disc bounded in the plane by the outer circle holds the cap on the inner circle, and
what is left of it is an annulus.

## Main results

* `Canon.nonempty_homeomorph_annulus_sdiff`: a closed disc less an open disc inside it;
* `Canon.CircleBoundary.nonempty_homeomorph_annulus`: the surface.
-/

noncomputable section

open Set Function Topology Metric Bornology
open scoped unitInterval

namespace Canon

/-- The inversion of the plane in the unit circle. -/
private def inversion (z : ℂ) : ℂ := (‖z‖ ^ 2)⁻¹ • z

private theorem norm_inversion (z : ℂ) : ‖inversion z‖ = ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [inversion]
  · rw [inversion, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

private theorem inversion_inversion (z : ℂ) : inversion (inversion z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [inversion]
  · have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [inversion, norm_inversion, inversion, smul_smul,
      show ((‖z‖⁻¹ ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹ : ℝ) = 1 by field_simp, one_smul]

private theorem continuousOn_inversion : ContinuousOn inversion {z | z ≠ 0} := fun _ hz =>
  ((ContinuousAt.inv₀ (continuous_norm.continuousAt.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).smul continuousAt_id).continuousWithinAt

/-- A closed disc of the plane without an open disc that lies inside it is an annulus. -/
theorem nonempty_homeomorph_annulus_sdiff {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hgi : InjOn g (closedBall 0 1)) (hgm : MapsTo g (closedBall 0 1) (ball 0 1)) (hg0 : g 0 = 0) :
    Nonempty (Circle × I ≃ₜ ↥(closedBall (0 : ℂ) 1 \ g '' ball 0 1)) := by
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by simp [Circle.norm_coe]
  have hne : ∀ u : Circle, g u ≠ 0 := fun u h => by
    have := hgi (hcirc u) (mem_closedBall_self zero_le_one) (h.trans hg0.symm)
    simpa [this] using Circle.norm_coe u
  set γ : Circle → ℂ := fun u => inversion (g u) with hγ
  have hγc : Continuous γ := continuousOn_inversion.comp_continuous
    (hg.comp_continuous continuous_subtype_val hcirc) hne
  have hγi : Injective γ := fun u v h => Subtype.ext (hgi (hcirc u) (hcirc v) (by
    rw [← inversion_inversion (g u), ← inversion_inversion (g v)]
    exact congrArg inversion h))
  have hγ1 : ∀ u, 1 < ‖γ u‖ := fun u => by
    rw [hγ, norm_inversion, one_lt_inv₀ (norm_pos_iff.2 (hne u))]
    exact mem_ball_zero_iff.1 (hgm (hcirc u))
  obtain ⟨R, hR⟩ : ∃ R, ∀ u, 1 < ‖γ u‖ ∧ ‖γ u‖ < R := by
    obtain ⟨R, hR⟩ := (isCompact_range hγc).isBounded.subset_closedBall 0
    exact ⟨R + 1, fun u =>
      ⟨hγ1 u, by linarith [mem_closedBall_zero_iff.1 (hR (mem_range_self u))]⟩⟩
  have hsphere : inversion '' range γ = g '' sphere 0 1 := by
    rw [← range_comp]
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, by simp [Circle.norm_coe], (inversion_inversion _).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, inversion_inversion _⟩
  obtain ⟨F, hFc, hFi, hFs, hF⟩ | ⟨A, hAc, hAi, hA0, hA1, hAn⟩ :=
    exists_jordan_disc_or_annulus hγc hγi hR
  · -- the curve would bound a disc away from the centre
    exfalso
    have hF0 : ∀ x ∈ closedBall (0 : ℂ) 1, F x ≠ 0 := fun x hx h => by
      have := (hF x hx).1
      rw [h, norm_zero] at this
      linarith
    have heq := image_ball_eq_of_image_sphere (F := inversion ∘ F) (G := g) (R := 1)
      (continuousOn_inversion.comp hFc hF0) (fun x hx y hy h => hFi hx hy (by
        rw [← inversion_inversion (F x), ← inversion_inversion (F y)]
        exact congrArg inversion h)) hg hgi (by rw [image_comp, hFs, hsphere])
    obtain ⟨x, hx, hx0⟩ := heq.ge ⟨0, mem_ball_self one_pos, hg0⟩
    exact hF0 x (ball_subset_closedBall hx) (by
      rw [← inversion_inversion (F x), show inversion (F x) = 0 from hx0]
      simp [inversion])
  set A' : Circle × I → ℂ := inversion ∘ A with hA'
  have hA0' : ∀ x, A x ≠ 0 := fun x h => by
    have := (hAn x).1
    rw [h, norm_zero] at this
    linarith
  have hA'c : Continuous A' := continuousOn_inversion.comp_continuous hAc hA0'
  have hA'i : Injective A' := fun x y h => hAi (by
    rw [← inversion_inversion (A x), ← inversion_inversion (A y)]; exact congrArg inversion h)
  have hA'0 : ∀ u : Circle, A' (u, 0) = u := fun u => by
    simp [hA', hA0, inversion, Circle.norm_coe]
  have hA'1 : (range fun u => A' (u, 1)) = g '' sphere 0 1 := by
    rw [← hsphere, ← hA1, ← range_comp]; rfl
  have hA'm : ∀ x, A' x ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, hA', comp_apply, norm_inversion]
    exact inv_le_one_of_one_le₀ (hAn x).1
  -- the annulus stays off the inner disc
  have hout : ∀ u (t : I), t < 1 → A' (u, t) ∉ g '' closedBall 0 1 := by
    intro u t ht
    refine (IsPreconnected.image (isPreconnected_univ.prod isPreconnected_Iio) _
      hA'c.continuousOn).subset_left_of_subset_union
      ((isCompact_closedBall _ _).image_of_continuousOn hg).isClosed.isOpen_compl
      (isOpen_image_of_continuousOn_injOn isOpen_ball (hg.mono ball_subset_closedBall)
        (hgi.mono ball_subset_closedBall))
      (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)) ?_ ?_
      (mem_image_of_mem A' (show (u, t) ∈ (univ : Set Circle) ×ˢ Iio (1 : I) from ⟨trivial, ht⟩))
    · rintro _ ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩
      refine (em (A' (v, s) ∈ g '' closedBall 0 1)).symm.imp id fun h => ?_
      rw [← ball_union_sphere, image_union, ← hA'1] at h
      exact h.resolve_right fun ⟨w, hw⟩ => (ne_of_lt hs) (congrArg Prod.snd (hA'i hw)).symm
    · refine ⟨A' (1, 0), mem_image_of_mem A'
        ⟨trivial, (Subtype.mk_lt_mk.2 zero_lt_one : (0 : I) < 1)⟩, fun ⟨z, hz, hzv⟩ => ?_⟩
      have := mem_ball_zero_iff.1 (hgm hz)
      rw [hzv, hA'0] at this
      simp at this
  -- the inner disc and the annulus fill the disc
  have hemb : ∀ u : Circle, ∃ v, A' (v, 1) = g u := fun u =>
    hA'1.ge ⟨u, by simp [Circle.norm_coe], rfl⟩
  choose ω hω using hemb
  have hωc : Continuous ω := by
    have hc : Continuous fun v => A' (v, 1) := hA'c.comp (by fun_prop)
    refine ((hc.isClosedEmbedding fun a b h =>
      congrArg Prod.fst (hA'i h)).isEmbedding.isInducing.continuous_iff).2 ?_
    simp only [comp_def, hω]
    exact hg.comp_continuous continuous_subtype_val hcirc
  let r : ℂ → I := fun z => projIcc 0 1 zero_le_one (2 * (1 - ‖z‖))
  have hr : ∀ {z : ℂ}, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → (r z : ℝ) = 2 * (1 - ‖z‖) := fun {z} h₁ h₂ => by
    simp [r, projIcc_of_mem _ (⟨by linarith, by linarith⟩ : 2 * (1 - ‖z‖) ∈ Icc (0 : ℝ) 1)]
  let P : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 / 2 then g (2 * z) else A' (ω (circleDir z), r z)
  set R₂ : Set ℂ := closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z‖}
  have hPA : EqOn P (fun z => A' (ω (circleDir z), r z)) R₂ := fun z hz => by
    simp only [P]
    split
    · rename_i h
      have h' : ‖z‖ = 1 / 2 := le_antisymm h hz.2
      rw [show r z = 1 from Subtype.ext (by rw [hr hz.2 (by linarith), h']; norm_num), hω]
      congr 1
      conv_lhs => rw [← norm_mul_circleDir z, h']
      push_cast
      ring
    · rfl
  have hdom : MapsTo (fun z : ℂ => 2 * z) (closedBall 0 (1 / 2)) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_two]; linarith
  have hsplit : closedBall (0 : ℂ) 1 = closedBall 0 (1 / 2) ∪ R₂ :=
    Subset.antisymm (fun z hz => (le_total ‖z‖ (1 / 2)).imp mem_closedBall_zero_iff.2 fun h =>
      ⟨hz, h⟩) (union_subset (closedBall_subset_closedBall (by norm_num)) inter_subset_left)
  have hPc : ContinuousOn P (closedBall 0 1) := by
    rw [hsplit]
    refine ((hg.comp (by fun_prop) hdom).congr fun z hz =>
      if_pos (mem_closedBall_zero_iff.1 hz)).union_of_isClosed ?_ isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    refine ContinuousOn.congr (hA'c.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)) hPA
    · exact hωc.comp_continuousOn fun z hz => (continuousAt_circleDir fun h0 => by
        have : (1 : ℝ) / 2 ≤ ‖z‖ := hz.2
        rw [h0, norm_zero] at this; linarith).continuousWithinAt
    · exact (continuous_projIcc.comp (by fun_prop)).continuousOn
  have hωi : Injective ω := fun u v h => Subtype.ext (hgi (hcirc u) (hcirc v) (by rw [← hω, h, hω]))
  have hcase : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z‖ ≤ 1 / 2 ∨
      (z ∈ R₂ ∧ r z < 1 ∧ P z = A' (ω (circleDir z), r z)) := fun z hz =>
    (le_or_gt ‖z‖ (1 / 2)).imp id fun h => ⟨⟨hz, h.le⟩, Subtype.mk_lt_mk.2 (by
      show (r z : ℝ) < 1
      rw [hr h.le (mem_closedBall_zero_iff.1 hz)]; linarith), hPA ⟨hz, h.le⟩⟩
  have hPi : InjOn P (closedBall 0 1) := by
    intro z hz w hw h
    rcases hcase z hz with hz₁ | ⟨hz₁, hzr, hzg⟩ <;> rcases hcase w hw with hw₁ | ⟨hw₁, hwr, hwg⟩
    · simp only [P, if_pos hz₁, if_pos hw₁] at h
      exact mul_left_cancel₀ two_ne_zero (hgi (hdom (mem_closedBall_zero_iff.2 hz₁))
        (hdom (mem_closedBall_zero_iff.2 hw₁)) h)
    · rw [hwg, show P z = g (2 * z) from if_pos hz₁] at h
      exact absurd ⟨_, hdom (mem_closedBall_zero_iff.2 hz₁), h⟩ (hout _ _ hwr)
    · rw [hzg, show P w = g (2 * w) from if_pos hw₁] at h
      exact absurd ⟨_, hdom (mem_closedBall_zero_iff.2 hw₁), h.symm⟩ (hout _ _ hzr)
    · rw [hzg, hwg] at h
      have h' := hA'i h
      have e := congrArg (fun x : Circle × I => (x.2 : ℝ)) h'
      simp only [hr hz₁.2 (mem_closedBall_zero_iff.1 hz), hr hw₁.2 (mem_closedBall_zero_iff.1 hw)]
        at e
      rw [← norm_mul_circleDir z, ← norm_mul_circleDir w, hωi (congrArg Prod.fst h'),
        show ‖z‖ = ‖w‖ by linarith]
  have hPs : P '' sphere 0 1 = id '' sphere (0 : ℂ) 1 := by
    rw [image_id]
    have hP1 : ∀ z ∈ sphere (0 : ℂ) 1, P z = (ω (circleDir z) : ℂ) := fun z hz => by
      have hz' := mem_sphere_zero_iff_norm.1 hz
      rw [hPA ⟨sphere_subset_closedBall hz, show (1 : ℝ) / 2 ≤ ‖z‖ by linarith⟩, ← hA'0]
      show A' (ω (circleDir z), r z) = _
      rw [show r z = 0 from Subtype.ext (by rw [hr (by linarith) hz'.le, hz']; norm_num)]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [hP1 z hz]
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
    · obtain ⟨u, hu⟩ := surjective_of_injective_circle hωc hωi ⟨y, hy⟩
      refine ⟨(u : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), ?_⟩
      rw [hP1 _ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)),
        show circleDir (u : ℂ) = u by simpa using circleDir_mul one_pos u, hu]
  have hball := image_ball_eq_of_image_sphere hPc hPi continuousOn_id (injOn_id _) hPs
  have hrange : range A' = closedBall (0 : ℂ) 1 \ g '' ball 0 1 := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨u, t⟩, rfl⟩
      refine ⟨hA'm _, fun ⟨z, hz, he⟩ => ?_⟩
      rcases (le_top : t ≤ 1).eq_or_lt with rfl | ht
      · obtain ⟨w, hw, hw'⟩ := hA'1.le ⟨u, rfl⟩
        obtain rfl := hgi (ball_subset_closedBall hz) (sphere_subset_closedBall hw)
          (he.trans hw'.symm)
        exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
      · exact hout u t ht ⟨z, ball_subset_closedBall hz, he⟩
    · obtain ⟨z, hz, rfl⟩ : y ∈ P '' closedBall 0 1 := by
        rw [← ball_union_sphere, image_union, hball, hPs, image_id, image_id, ball_union_sphere]
        exact hy.1
      rcases hcase z hz with hz₁ | ⟨-, -, hzg⟩
      · rw [show P z = g (2 * z) from if_pos hz₁] at hy ⊢
        rcases hz₁.lt_or_eq with hlt | heq
        · exact absurd ⟨_, mem_ball_zero_iff.2 (by rw [norm_mul, Complex.norm_two]; linarith),
            rfl⟩ hy.2
        · obtain ⟨v, hv⟩ := hA'1.ge ⟨2 * z,
            mem_sphere_zero_iff_norm.2 (by rw [norm_mul, Complex.norm_two, heq]; norm_num), rfl⟩
          exact ⟨_, hv⟩
      · exact ⟨_, hzg.symm⟩
  exact ⟨(hA'c.isClosedEmbedding hA'i).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

namespace CircleBoundary

variable {S : Type*} [TopologicalSpace S] {κ : Type*} [Fintype κ] [CompactSpace S]
  (B : CircleBoundary S κ)

/-- A connected surface with two boundary circles whose capped surface is a sphere is an
annulus. -/
theorem nonempty_homeomorph_annulus [ConnectedSpace S] (h : IsTopologicalManifoldWithBoundary 2 S)
    (φ : B.cappedSet ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {i j : κ} (hij : i ≠ j)
    (hκ : ∀ k, k = i ∨ k = j) : Nonempty (Circle × I ≃ₜ S) := by
  classical
  have := h.t2Space
  obtain ⟨ψ, χ, hψ, hχ, hχψ⟩ := exists_plane_of_homeomorph_sphere φ (B.apex j)
  let E : S → ℂ := fun x => ψ (B.inclusion x)
  have hE : Continuous E :=
    hψ.comp_continuous B.inclusion.continuous fun x => B.inclusion_ne_apex j x
  have hEi : Injective E := fun x y hxy => B.isEmbedding_inclusion.injective (by
    rw [← hχψ _ (B.inclusion_ne_apex j x), ← hχψ _ (B.inclusion_ne_apex j y)]
    exact congrArg χ hxy)
  let p : ℂ → closedBall (0 : ℂ) 1 := fun d =>
    if hd : d ∈ closedBall (0 : ℂ) 1 then ⟨d, hd⟩ else ⟨0, by simp⟩
  let G : ℂ → ℂ := fun d => ψ (B.cap i (p d))
  have hp : ∀ d (hd : d ∈ closedBall (0 : ℂ) 1), p d = ⟨d, hd⟩ := fun d hd => dif_pos hd
  have hχG : ∀ d, χ (G d) = B.cap i (p d) := fun d => hχψ _ (B.apex_ne_cap hij _)
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hψ.comp_continuous (B.cap i).continuous fun d => B.apex_ne_cap hij d).congr fun d => ?_
    simp only [comp_apply, Set.domRestrict_apply, G, hp d d.2]
  have hGi : InjOn G (closedBall 0 1) := fun d hd e he hde => by
    have := (B.isEmbedding_cap i).injective
      (((hχG d).symm.trans (congrArg χ hde)).trans (hχG e))
    rw [hp d hd, hp e he] at this
    exact congrArg Subtype.val this
  have hGE : ∀ u : Circle, G u = E (B.circle i u) := fun u => by
    have hu : (u : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp [Circle.norm_coe]
    simp only [G, E, hp _ hu]
    rw [B.cap_of_norm_eq_one (d := ⟨u, hu⟩) (Circle.norm_coe u),
      show circleDir (u : ℂ) = u by simpa using circleDir_mul one_pos u]
  set γ := E ∘ B.circle j
  have hγc : Continuous γ := hE.comp (B.circle j).continuous
  set K := range E ∪ G '' closedBall 0 1
  set Q := χ ⁻¹' range (B.cap j)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hQ : IsClosed Q := (isCompact_range (B.cap j).continuous).isClosed.preimage χ.continuous
  have hK : IsCompact K :=
    (isCompact_range hE).union ((isCompact_closedBall _ _).image_of_continuousOn hGc)
  have hQK : ∀ w, w ∈ K → w ∈ Q → w ∈ range γ := by
    rintro w hw ⟨d, hd⟩
    rcases hw with ⟨x, rfl⟩ | ⟨e, he, rfl⟩
    · rw [hχψ _ (B.inclusion_ne_apex j x)] at hd
      obtain ⟨-, rfl⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val hd)
      exact mem_range_self (f := γ) _
    · rw [hχG] at hd
      have hd1 : ‖(d : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
      rcases hd1.lt_or_eq with hlt | heq
      · exact absurd (B.capPoint_inj hlt (congrArg Subtype.val hd)).1 hij.symm
      · refine ⟨circleDir d, ?_⟩
        show ψ _ = ψ _
        rw [← B.cap_of_norm_eq_one heq, hd]
  have hcov : ∀ w, w ∈ K ∨ w ∈ Q := fun w => by
    rcases B.exists_inclusion_or_cap (χ w) with ⟨x, hx⟩ | ⟨k, d, hd⟩
    · exact .inl (.inl ⟨x, by simp only [E, hx, (hχ w).2]⟩)
    · rcases hκ k with rfl | rfl
      · exact .inl (.inr ⟨d, d.2, by simp only [G, hp d d.2, hd, (hχ w).2]⟩)
      · exact .inr ⟨d, hd⟩
  have hKQ : range γ ⊆ Q := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨z, by simp [Circle.norm_coe]⟩, ?_⟩
    rw [B.cap_of_norm_eq_one (Circle.norm_coe z),
      show circleDir (z : ℂ) = z by simpa using circleDir_mul one_pos z]
    exact (hχψ _ (B.inclusion_ne_apex j _)).symm
  set a := G 0
  have haQ : a ∉ Q := fun ha => by
    obtain ⟨z, hz⟩ := hQK a (.inr ⟨0, mem_closedBall_self zero_le_one, rfl⟩) ha
    have e := congrArg χ hz
    simp only [γ, E, comp_apply, a, hχG, hχψ _ (B.inclusion_ne_apex j _)] at e
    exact B.inclusion_ne_apex i _ (e.trans (by rw [hp 0 (mem_closedBall_self zero_le_one)]; rfl))
  -- the points off the outer cap are connected
  have hQc : Qᶜ ⊆ connectedComponentIn (range γ)ᶜ a := by
    set J := manifoldInterior 2 S ∪ range (B.circle i)
    have hJ : IsPreconnected J := h.isPreconnected_manifoldInterior.subset_closure
      subset_union_left (by rw [h.dense_manifoldInterior.closure_eq]; exact subset_univ _)
    have hJG : IsPreconnected (E '' J ∪ G '' closedBall 0 1) :=
      IsPreconnected.union (G 1) ⟨B.circle i 1, .inr ⟨1, rfl⟩, by simpa using (hGE 1).symm⟩
        ⟨1, by simp, rfl⟩ (hJ.image E hE.continuousOn)
        ((convex_closedBall (0 : ℂ) 1).isPreconnected.image G hGc)
    refine Subset.trans ?_ (hJG.subset_connectedComponentIn (x := a) ?_ ?_)
    rotate_left
    · exact .inr ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    · rintro w hw ⟨z, rfl⟩
      rcases hw with ⟨x, hx, hxz⟩ | ⟨d, hd, hdz⟩
      · obtain rfl := hEi hxz
        rcases hx with hx | ⟨z', hz'⟩
        · exact B.iUnion_circle.le (mem_iUnion_of_mem j ⟨z, rfl⟩) hx
        · exact disjoint_left.1 (B.disjoint_circle hij) ⟨z', hz'⟩ ⟨z, rfl⟩
      · have e := congrArg χ hdz
        simp only [hχG, γ, E, comp_apply, hχψ _ (B.inclusion_ne_apex j _)] at e
        obtain ⟨-, e'⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val e)
        exact disjoint_left.1 (B.disjoint_circle hij) ⟨_, e'.symm⟩ ⟨z, rfl⟩
    · intro w hw
      rcases (hcov w).resolve_right hw with ⟨x, rfl⟩ | hw'
      · refine .inl ⟨x, ?_, rfl⟩
        by_cases hx : x ∈ manifoldInterior 2 S
        · exact .inl hx
        obtain ⟨k, hk⟩ := mem_iUnion.1 (B.iUnion_circle.ge (show x ∈ manifoldBoundary 2 S from hx))
        rcases hκ k with rfl | rfl
        · exact .inr hk
        · obtain ⟨z, rfl⟩ := hk
          exact absurd (hKQ ⟨z, rfl⟩) hw
      · exact .inr hw'
  have hsub : connectedComponentIn (range γ)ᶜ a ⊆ Qᶜ :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hQ.isOpen_compl
      hK.isClosed.isOpen_compl
      (disjoint_left.2 fun w h1 h2 => (hcov w).elim h2 h1)
      (fun w hw => by
        by_contra hw'
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hw'
        exact connectedComponentIn_subset _ _ hw (hQK w hw'.2 hw'.1))
      ⟨a, mem_connectedComponentIn fun ha => haQ (hKQ ha), haQ⟩
  obtain ⟨F, hFc, hFi, hFS, hFB, hF0⟩ := exists_jordan_disc_centred hγc
    (hEi.comp (B.circle_injective j)) (fun ha => haQ (hKQ ha))
    (hK.isBounded.subset fun w hw => (hcov w).resolve_right (hsub hw))
  have hFK : F '' closedBall 0 1 = K := by
    rw [← ball_union_sphere, image_union, hFB, hFS]
    refine Subset.antisymm (union_subset (fun w hw => (hcov w).resolve_right (hsub hw))
      fun w ⟨z, hz⟩ => .inl ⟨B.circle j z, hz⟩) fun w hw => ?_
    by_cases hwQ : w ∈ Q
    · exact .inr (hQK w hw hwQ)
    · exact .inl (hQc hwQ)
  -- the inner disc read in the coordinates of the outer one
  let g : ℂ → ℂ := invFunOn F (closedBall 0 1) ∘ G
  have hGK : MapsTo G (closedBall 0 1) (F '' closedBall 0 1) :=
    fun d hd => hFK.ge (.inr ⟨d, hd, rfl⟩)
  have hFg : ∀ d ∈ closedBall (0 : ℂ) 1, F (g d) = G d := fun d hd => invFunOn_eq (hGK hd)
  have hgm : MapsTo g (closedBall 0 1) (ball 0 1) := fun d hd => by
    have hm : g d ∈ closedBall (0 : ℂ) 1 := invFunOn_mem (hGK hd)
    rw [← ball_union_sphere] at hm
    refine hm.resolve_right fun hs => ?_
    have hmem : G d ∈ range γ := hFS.le ⟨g d, hs, hFg d hd⟩
    obtain ⟨z, hz⟩ := hmem
    have e := congrArg χ hz
    simp only [hχG, γ, E, comp_apply, hχψ _ (B.inclusion_ne_apex j _)] at e
    obtain ⟨-, e'⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val e.symm)
    exact disjoint_left.1 (B.disjoint_circle hij) ⟨_, e'.symm⟩ ⟨z, rfl⟩
  obtain ⟨θ⟩ := nonempty_homeomorph_annulus_sdiff (g := g)
    ((continuousOn_invFunOn (isCompact_closedBall _ _) hFc hFi).comp hGc hGK)
    (fun d hd e he hde => hGi hd he (by rw [← hFg d hd, ← hFg e he, hde]))
    hgm (by
      show invFunOn F (closedBall 0 1) a = 0
      rw [← hF0]; exact hFi.leftInvOn_invFunOn (mem_closedBall_self zero_le_one))
  let Ψ : Circle × I → ℂ := fun x => F (θ x).1
  have hΨc : Continuous Ψ :=
    hFc.comp_continuous (continuous_subtype_val.comp θ.continuous) fun x => (θ x).2.1
  have hΨi : Injective Ψ := fun x y hxy =>
    θ.injective (Subtype.ext (hFi (θ x).2.1 (θ y).2.1 hxy))
  have hΨ : range Ψ = range E := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rcases hFK.le ⟨_, (θ x).2.1, rfl⟩ with hE' | ⟨d, hd, hdx⟩
      · exact hE'
      · have e : g d = (θ x).1 :=
          hFi (ball_subset_closedBall (hgm hd)) (θ x).2.1 ((hFg d hd).trans hdx)
        rw [← ball_union_sphere] at hd
        rcases hd with hd | hd
        · exact absurd ⟨d, hd, e⟩ (θ x).2.2
        · exact ⟨B.circle i ⟨d, hd⟩, (hGE ⟨d, hd⟩).symm.trans hdx⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hFK.ge (.inl ⟨x, rfl⟩ : E x ∈ K)
      refine ⟨θ.symm ⟨z, hz, fun ⟨d, hd, hdz⟩ => ?_⟩, by simp [Ψ, hzx]⟩
      have e := congrArg χ (((hFg d (ball_subset_closedBall hd)).symm.trans
        (congrArg F hdz)).trans hzx)
      simp only [hχG, E, hχψ _ (B.inclusion_ne_apex j _)] at e
      rw [hp d (ball_subset_closedBall hd)] at e
      exact (mem_ball_zero_iff.1 hd).ne (B.capPoint_eq_surfacePoint (congrArg Subtype.val e)).1
  exact ⟨(hΨc.isClosedEmbedding hΨi).isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hΨ).trans
    (hE.isClosedEmbedding hEi).isEmbedding.toHomeomorph.symm)⟩

end CircleBoundary

end Canon

end
