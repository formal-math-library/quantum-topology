import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.GlueAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# The capped annulus at a rim circle parallel to a filled suture

The annulus from such a circle, moved in the band of the handle to a level on its side of the
sutures, and the disc of the handle at that level form a disc. Next to the sheet the annulus is on
one side of it; next to the disc it is on one side of the level.

## Main results

* `Canon.Sutured.exists_cappedEnd`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {φ : N → ℂ} {U : Set N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] in
/-- Next to a circle of the rim the imaginary part has one sign on an annulus that meets the rim
only there. -/
private theorem exists_side (hφ : P.IsSheet φ) {c : Circle × ℝ → N}
    (hc : ContinuousOn c (univ ×ˢ Icc 0 1)) (hcE : MapsTo c (univ ×ˢ Icc 0 1) P.edge)
    (h0 : ∀ z, φ (c (z, 0)) = 1) (hne : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, φ (c (z, t)) ≠ 1) :
    ∃ σ δ : ℝ, (σ = 1 ∨ σ = -1) ∧ δ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ z, ∀ t ∈ Icc 0 δ, 0 ≤ σ * (φ (c (z, t))).im := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hre : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : Circle,
      0 < (φ (c (z, (projIcc 0 1 zero_le_one t : ℝ)))).re := by
    have hcont : Continuous fun p : ℝ × Circle =>
        (φ (c (p.2, (projIcc 0 1 zero_le_one p.1 : ℝ)))).re :=
      Complex.continuous_re.comp (hφ.contMDiff.continuous.comp
        (hc.comp_continuous (f := fun p : ℝ × Circle => (p.2, (projIcc 0 1 zero_le_one p.1 : ℝ)))
          (continuous_snd.prodMk (continuous_subtype_val.comp
            ((continuous_projIcc (a := (0 : ℝ)) (b := 1)
              (h := zero_le_one)).comp continuous_fst)))
          fun p => ⟨trivial, (projIcc (0 : ℝ) 1 zero_le_one p.1).2⟩))
    refine (isCompact_univ (X := Circle).eventually_forall_of_forall_eventually
      (P := fun t z => 0 < (φ (c (z, (projIcc 0 1 zero_le_one t : ℝ)))).re) (x₀ := (0 : ℝ))
      fun z _ => hcont.continuousAt.eventually_const_lt (by simp [h0])).mono
      fun t ht z => ht z trivial
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.eventually_nhds_iff.1 hre
  set δ := min δ₀ 1 / 2 with hδdef
  have hδI : δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_right δ₀ 1]⟩
  have hIm : ∀ z, ∀ t ∈ Ioc 0 δ, (φ (c (z, t))).im ≠ 0 := fun z t ht h => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2, hδI.2]⟩
    have hr := hδ (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2, min_le_left δ₀ 1, hδdef]) z
    rw [projIcc_of_mem _ ht'] at hr
    exact hne z t ⟨ht.1, by linarith [ht.2, hδI.2]⟩ (hφ.eq_one_of_im_eq_zero
      (show P.height (c (z, t)) = 0 from hcE ⟨trivial, ht'⟩).ge h hr.le)
  have hS : IsPreconnected ((fun p : Circle × ℝ => (φ (c p)).im) '' (univ ×ˢ Ioc 0 δ)) :=
    (isPreconnected_univ.prod isPreconnected_Ioc).image _
      (Complex.continuous_im.comp_continuousOn (hφ.contMDiff.continuous.comp_continuousOn
        (hc.mono (prod_mono_right fun t ht => ⟨ht.1.le, by linarith [ht.2, hδI.2]⟩))))
  have hz : ∀ z, (φ (c (z, 0))).im = 0 := fun z => by simp [h0]
  by_cases hpos : ∃ y ∈ (fun p : Circle × ℝ => (φ (c p)).im) '' (univ ×ˢ Ioc 0 δ), 0 < y
  · refine ⟨1, δ, .inl rfl, hδI, fun z t ht => ?_⟩
    rw [one_mul]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [hz]
    by_contra! hlt
    obtain ⟨y, hy, hy0⟩ := hpos
    obtain ⟨p, hp, hp0⟩ := hS.ordConnected.out
      (mem_image_of_mem _ (show (z, t) ∈ (univ : Set Circle) ×ˢ Ioc 0 δ from ⟨trivial, ht0, ht.2⟩))
      hy (show (0 : ℝ) ∈ Icc _ _ from ⟨hlt.le, hy0.le⟩)
    exact hIm p.1 p.2 hp.2 hp0
  · refine ⟨-1, δ, .inr rfl, hδI, fun z t ht => ?_⟩
    rw [neg_one_mul, neg_nonneg]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [hz]
    exact not_lt.1 fun h => hpos ⟨_, mem_image_of_mem _
      (show (z, t) ∈ (univ : Set Circle) ×ˢ Ioc 0 δ from ⟨trivial, ht0, ht.2⟩), h⟩

/-- A parallel circle of the rim gives a disc of two parts, the moved annulus and a disc of the
handle, with functions that vanish on them and rise together in one direction where they meet. -/
theorem exists_cappedEnd (hφ : P.IsSheet φ) (hU : IsOpen U) (hPU : P.side ⊆ U)
    (hι : IsOpenEmbedding (U.domRestrict ι)) {g : M → N} (hg : ∀ y ∈ U, g (ι y) = y)
    (hdiff : ∀ {F : N → ℝ} {y : N}, y ∈ U → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F y → ∀ v,
      mvfderiv (𝓡 3) (F ∘ g) (ι y) (mfderiv (𝓡 3) (𝓡 3) ι y v) = mvfderiv (𝓡 3) F y v)
    (hgs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (ι '' U))
    {e : N → ℂ × ℝ → M} {η : N → ℝ} (he : ∀ x ∈ P.filled, IsHandle ι γ P Q x (e x) (η x))
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {c : Circle × ℝ → N}
    (hc : ContinuousOn c (univ ×ˢ Icc 0 1)) (hci : InjOn c (univ ×ˢ Icc 0 1))
    (hcE : MapsTo c (univ ×ˢ Icc 0 1) P.edge)
    (hc0 : c '' (univ ×ˢ {0}) = {y | y ∈ P.rim φ ∧ 0 < τ * P.sign y})
    (hc1 : ∀ z, c (z, 1) ∈ P.filled) (hcs : ∀ z, ∀ t ∈ Ico (0 : ℝ) 1, P.sign (c (z, t)) ≠ 0) :
    ∃ (x : N) (A D : Set M) (σ : ℝ) (gD : M → ℝ) (d : planeDisc → M), x ∈ P.filled ∧
      (σ = 1 ∨ σ = -1) ∧ IsEmbedding d ∧ range d = A ∪ D ∧
      d '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
        ι '' {y | y ∈ P.rim φ ∧ 0 < τ * P.sign y} ∧
      IsCompact A ∧ IsCompact D ∧ A ⊆ ι '' {y | y ∈ P.edge ∧ 0 < τ * P.sign y} ∧
      D ⊆ e x '' (handleSlab (η x) ∩ {p | 0 < τ * p.2}) ∧
      D ∩ ι '' P.side ⊆ A ∧ Disjoint D (ι '' P.sheet φ) ∧
      (∀ y ∈ ι '' {y | y ∈ P.rim φ ∧ 0 < τ * P.sign y},
        ∀ᶠ w in 𝓝 y, w ∈ A → 0 ≤ σ * (φ (g w)).im) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ gD (e x '' handleSlab (η x)) ∧
      (∀ w ∈ D, gD w = 0 ∧ ∃ v, 0 < mvfderiv (𝓡 3) gD w v) ∧
      ∀ w ∈ A ∩ D, (∃ v, 0 < mvfderiv (𝓡 3) (fun y => σ * P.height (g y)) w v ∧
          0 < mvfderiv (𝓡 3) gD w v) ∧
        ∃ W ∈ 𝓝 w, (∀ y ∈ (A ∪ D) ∩ W, min (σ * P.height (g y)) (gD y) = 0) ∨
          ∀ y ∈ (A ∪ D) ∩ W, max (σ * P.height (g y)) (gD y) = 0 := by
  classical
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hinj : InjOn ι U := injOn_iff_injective.2 hι.injective
  have hιc : ContinuousOn ι U := continuousOn_iff_continuous_domRestrict.2 hι.continuous
  have hEU : P.edge ⊆ U := fun y hy => hPU (Piece.edge_subset_side hy)
  set C := {y | y ∈ P.rim φ ∧ 0 < τ * P.sign y}
  have h01 : ∀ z : Circle, (z, (1 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun z =>
    ⟨trivial, zero_le_one, le_rfl⟩
  have h00 : ∀ z : Circle, (z, (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun z =>
    ⟨trivial, le_rfl, zero_le_one⟩
  have hC : ∀ z, c (z, 0) ∈ C := fun z => hc0 ▸ mem_image_of_mem c ⟨trivial, rfl⟩
  -- the side of the sutures and of the sheet
  have hsign : ∀ z, ∀ t ∈ Ico (0 : ℝ) 1, 0 < τ * P.sign (c (z, t)) := by
    intro z t ht
    by_contra! hle
    have hS : IsPreconnected ((fun p => τ * P.sign (c p)) '' (univ ×ˢ Ico (0 : ℝ) 1)) :=
      (isPreconnected_univ.prod isPreconnected_Ico).image _ (continuousOn_const.mul
        (P.continuous_sign.comp_continuousOn (hc.mono (prod_mono_right Ico_subset_Icc_self))))
    obtain ⟨p, hp, hp0⟩ := hS.ordConnected.out
      (mem_image_of_mem _ (show (z, t) ∈ (univ : Set Circle) ×ˢ Ico (0 : ℝ) 1 from ⟨trivial, ht⟩))
      (mem_image_of_mem _ (show (z, (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Ico (0 : ℝ) 1 from
        ⟨trivial, le_rfl, zero_lt_one⟩))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, (hC z).2.le⟩)
    exact hcs p.1 p.2 hp.2 ((mul_eq_zero.1 hp0).resolve_left hτ0)
  obtain ⟨σ, δ, hσ, hδ, hside⟩ := exists_side hφ hc hcE (fun z => (hC z).1.2) fun z t ht h => by
    obtain ⟨⟨z', t'⟩, ⟨-, rfl⟩, h'⟩ := hc0.ge (show c (z, t) ∈ C from
      ⟨⟨hcE ⟨trivial, Ioo_subset_Icc_self ht⟩, h⟩, hsign z t (Ioo_subset_Ico_self ht)⟩)
    exact ht.1.ne (Prod.ext_iff.1 (hci (h00 z') ⟨trivial, Ioo_subset_Icc_self ht⟩ h')).2
  -- the handle at the end
  set x := c (1, 1)
  have hx : x ∈ P.filled := hc1 1
  have h := he x hx
  have hη := h.pos
  have hend : ∀ z, ∃ u ∈ sphere (0 : ℂ) 1, e x (u, 0) = ι (c (z, 1)) := fun z => by
    have hK : c (z, 1) ∈ connectedComponentIn P.filled x :=
      (isPreconnected_univ.image (fun z => c (z, 1)) (hc.comp_continuous
        (continuous_id.prodMk continuous_const) h01).continuousOn).subset_connectedComponentIn
        ⟨1, trivial, rfl⟩ (by rintro _ ⟨z, -, rfl⟩; exact hc1 z) ⟨z, trivial, rfl⟩
    obtain ⟨⟨u, t⟩, ⟨hu, rfl⟩, hut⟩ := h.circle.ge (mem_image_of_mem ι hK)
    exact ⟨u, hu, hut⟩
  choose turn hturn hturne using hend
  have hιcc : ContinuousOn (ι ∘ c) (univ ×ˢ Icc 0 1) := hιc.comp hc fun p hp => hEU (hcE hp)
  have hsurj : ∀ u ∈ sphere (0 : ℂ) 1, ∃ z, e x (u, 0) = ι (c (z, 1)) := fun u hu => by
    have h0S : ∀ v ∈ sphere (0 : ℂ) 1, (v, (0 : ℝ)) ∈ handleSlab (η x) := fun v hv =>
      mem_handleSlab_of_norm_le (mem_sphere_zero_iff_norm.1 hv).le (by simpa using hη)
    let j : sphere (0 : ℂ) 1 → M := fun v => e x (v, 0)
    have hj : IsClosedEmbedding j := (h.contMDiffOn.continuousOn.comp_continuous
      (f := fun v : sphere (0 : ℂ) 1 => ((v : ℂ), (0 : ℝ))) (by fun_prop)
      fun v => h0S v v.2).isClosedEmbedding fun a b hab =>
        Subtype.ext (Prod.ext_iff.1 (h.injOn (h0S a a.2) (h0S b b.2) hab)).1
    let q : Circle → Circle := fun z => ⟨turn z, hturn z⟩
    have hqc : Continuous fun z => (⟨turn z, hturn z⟩ : sphere (0 : ℂ) 1) := by
      refine hj.isEmbedding.continuous_iff.2 ?_
      rw [show j ∘ (fun z => (⟨turn z, hturn z⟩ : sphere (0 : ℂ) 1)) = fun z => ι (c (z, 1)) from
        funext hturne]
      exact hιcc.comp_continuous (continuous_id.prodMk continuous_const) h01
    obtain ⟨z, hz⟩ := surjective_of_injective_circle (h := q) hqc (fun a b hab => by
      have : ι (c (a, 1)) = ι (c (b, 1)) := by
        rw [← hturne a, ← hturne b, show turn a = turn b from congrArg Subtype.val hab]
      exact (Prod.ext_iff.1 (hci (h01 a) (h01 b)
        (hinj (hEU (hcE (h01 a))) (hEU (hcE (h01 b))) this))).1) ⟨u, hu⟩
    exact ⟨z, (show turn z = u from congrArg Subtype.val hz) ▸ hturne z⟩
  -- a band that misses the rim
  obtain ⟨r, hr, hrη, hband⟩ : ∃ r, 0 < r ∧ r < η x ∧
      ∀ u ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-r) r, e x (u, t) ∉ ι '' P.rim φ := by
    have hrc : IsClosed (ι '' P.rim φ) := ((P.isCompact_edge.of_isClosed_subset
      ((isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_eq hφ.contMDiff.continuous continuous_const)) fun y hy => hy.1)
      |>.image_of_continuousOn (hιc.mono fun y hy => hEU hy.1)).isClosed
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ sphere (0 : ℂ) 1, e x (u, t) ∉ ι '' P.rim φ := by
      refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
        (P := fun t u => e x (u, t) ∉ ι '' P.rim φ) fun u hu => ?_
      have hs : (u, (0 : ℝ)) ∈ handleSlab (η x) :=
        mem_handleSlab_of_norm_le (mem_sphere_zero_iff_norm.1 hu).le (by simpa using hη)
      have hcont : ContinuousAt (fun p : ℝ × ℂ => e x (p.2, p.1)) (0, u) :=
        (h.contMDiffOn.continuousOn.continuousAt ((isOpen_handleSlab _).mem_nhds hs)).comp_of_eq
          (continuousAt_snd.prodMk continuousAt_fst) rfl
      refine hcont.eventually_mem (hrc.isOpen_compl.mem_nhds ?_)
      rintro ⟨y, hy, hye⟩
      obtain ⟨z, hz⟩ := hsurj u hu
      exact hφ.ne_one_of_filled _ (hc1 z)
        (hinj (hEU hy.1) (hEU (hcE (h01 z))) (hye.trans hz) ▸ hy.2)
    obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min r₀ (η x) / 2, by positivity, by linarith [min_le_right r₀ (η x)],
      fun u hu t ht => hr₀' ?_ u hu⟩
    rw [Real.dist_eq, sub_zero]
    linarith [abs_le.2 ht, min_le_left r₀ (η x)]
  set s := τ * (r / 2)
  have hs : |s| < r := by
    rw [abs_mul, abs_of_pos (half_pos hr)]
    rcases hτ with rfl | rfl <;> simp <;> linarith
  obtain ⟨T, hTc, hTi, hTm, hTout, hTin⟩ := h.exists_push hU hPU hι hr hrη hs
  set B := e x '' (sphere (0 : ℂ) 1 ×ˢ Icc (-r) r)
  have hBrim : ∀ y ∈ P.rim φ, ι y ∉ B := by
    rintro y hy ⟨⟨u, t⟩, ⟨hu, ht⟩, hut⟩
    exact hband u hu t ht ⟨y, hy, hut.symm⟩
  have hslab : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ t, |t| < η x → (u, t) ∈ handleSlab (η x) :=
    fun u hu t ht => mem_handleSlab_of_norm_le (mem_closedBall_zero_iff.1 hu) ht
  have hsη : |s| < η x := hs.trans hrη
  let F : Circle × ℝ → M := fun p => T (ι (c p))
  have hFm : MapsTo (ι ∘ c) (univ ×ˢ Icc 0 1) (ι '' P.edge) := fun p hp =>
    mem_image_of_mem ι (hcE hp)
  have hFc : ContinuousOn F (univ ×ˢ Icc 0 1) := hTc.comp hιcc hFm
  have hFi : InjOn F (univ ×ˢ Icc 0 1) := fun a ha b hb hab =>
    hci ha hb (hinj (hEU (hcE ha)) (hEU (hcE hb)) (hTi (hFm ha) (hFm hb) hab))
  have hF0 : ∀ z, F (z, 0) = ι (c (z, 0)) := fun z => hTout _ (hBrim _ (hC z).1)
  have hT0 : ∀ u ∈ sphere (0 : ℂ) 1, T (e x (u, 0)) = e x (u, s) := fun u hu => by
    simpa using (hTin u hu 0 ⟨by linarith, hr.le⟩).1
  have hF1 : ∀ z, F (z, 1) = e x (turn z, s) := fun z => by
    simp only [F, ← hturne z]
    exact hT0 _ (hturn z)
  -- what the moved annulus is
  have hA : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1,
      (F p = ι (c p) ∧ F p ∉ B ∧ p.2 < 1) ∨
      ∃ u ∈ sphere (0 : ℂ) 1, ∃ t ∈ Icc (-r) r, F p = e x (u, t) ∧ r / 2 ≤ τ * t := by
    intro p hp
    by_cases hB : ι (c p) ∈ B
    · obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hut⟩ := hB
      obtain ⟨hT, ht'⟩ := hTin u hu t ht
      refine .inr ⟨u, hu, _, ht', by simp only [F, ← hut]; exact hT, ?_⟩
      have h0t : 0 ≤ τ * t := by
        rcases hp.2.2.eq_or_lt with h1 | h1
        · have hp' : p = (p.1, 1) := Prod.ext rfl h1
          rw [hp', ← hturne] at hut
          have h2 : t = 0 := (Prod.ext_iff.1 (h.injOn (hslab u (sphere_subset_closedBall hu) t
            ((abs_le.2 ht).trans_lt hrη)) (hslab _ (sphere_subset_closedBall (hturn _)) 0
              (by simpa using hη)) hut)).2
          rw [h2, mul_zero]
        · have hsg := h.sign_edge (u, t) (hslab u (sphere_subset_closedBall hu) t
            ((abs_le.2 ht).trans_lt hrη)) (c p) (hcE hp) hut.symm
          have := hsign p.1 p.2 ⟨hp.2.1, h1⟩
          rcases hτ with rfl | rfl
          · simp only [one_mul] at this ⊢
            exact (hsg.1.1 this).le
          · simp only [neg_one_mul, neg_pos, neg_nonneg] at this ⊢
            exact not_lt.1 fun h0 => this.not_gt (hsg.1.2 h0)
      have habs : |t| = τ * t := by
        rcases hτ with rfl | rfl
        · rw [one_mul] at h0t ⊢
          exact abs_of_nonneg h0t
        · rw [neg_one_mul] at h0t ⊢
          exact abs_of_nonpos (by linarith)
      have : τ * (t + s * (1 - |t| / r)) = τ * t + r / 2 - |t| / 2 := by
        simp only [s]
        field_simp
        linear_combination (r - |t|) * hττ
      rw [this]
      linarith
    · refine .inl ⟨hTout _ hB,
        show T (ι (c p)) ∉ B by rw [hTout _ hB]; exact hB, hp.2.2.lt_of_ne fun h1 => hB ?_⟩
      rw [show p = (p.1, (1 : ℝ)) from Prod.ext rfl h1, ← hturne]
      exact ⟨_, ⟨hturn _, by linarith, hr.le⟩, rfl⟩
  set A := F '' (univ ×ˢ Icc 0 1)
  set D := e x '' (closedBall 0 1 ×ˢ {s})
  have hAc : IsCompact A := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hFc
  have hDc : IsCompact D := ((isCompact_closedBall _ _).prod isCompact_singleton)
    |>.image_of_continuousOn (h.contMDiffOn.continuousOn.mono fun p hp => by
      obtain ⟨hp1, hp2⟩ := hp
      rw [mem_singleton_iff] at hp2
      exact hslab p.1 hp1 p.2 (hp2 ▸ hsη))
  have hAE : A ⊆ ι '' {y | y ∈ P.edge ∧ 0 < τ * P.sign y} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, hyp⟩ := hTm (hFm hp)
    refine ⟨y, ⟨hy, ?_⟩, hyp⟩
    rcases hA p hp with ⟨h', -, h1⟩ | ⟨u, hu, t, ht, h', ht0⟩
    · rw [hinj (hEU hy) (hEU (hcE hp)) (hyp.trans h')]
      exact hsign p.1 p.2 ⟨hp.2.1, h1⟩
    · have hsg := h.sign_edge (u, t) (hslab u (sphere_subset_closedBall hu) t
        ((abs_le.2 ht).trans_lt hrη)) y hy (hyp.trans h')
      rcases hτ with rfl | rfl
      · simp only [one_mul] at ht0 ⊢
        exact hsg.1.2 (by linarith)
      · simp only [neg_one_mul, neg_pos] at ht0 ⊢
        exact lt_of_le_of_ne (not_lt.1 fun h0 => by linarith [hsg.1.1 h0])
          fun h0 => by linarith [hsg.2.1 h0]
  have hE : D ∩ ι '' P.side ⊆ e x '' (sphere 0 1 ×ˢ {s}) := by
    rintro _ ⟨⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩, hw⟩
    rw [mem_singleton_iff] at ht
    subst ht
    exact ⟨(u, s), ⟨mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hu)
      ((h.mem_side _ (hslab u hu s hsη)).1 hw)), rfl⟩, rfl⟩
  have hEA : ∀ w ∈ e x '' (sphere (0 : ℂ) 1 ×ˢ {s}), ∃ z, F (z, 1) = w := by
    rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    rw [mem_singleton_iff] at ht
    subst ht
    obtain ⟨z, hz⟩ := hsurj u hu
    exact ⟨z, by simp only [F, ← hz]; exact hT0 u hu⟩
  have hDS : Disjoint D (ι '' P.sheet φ) := disjoint_left.2 fun w hwD hwS => by
    obtain ⟨y, hy, rfl⟩ := hwS
    obtain ⟨⟨u, t⟩, ⟨hu, rfl⟩, hut⟩ := hE ⟨hwD, mem_image_of_mem ι hy.1⟩
    obtain ⟨z, hz⟩ := (h.mem_image_edge_iff hU hPU hι (hslab u (sphere_subset_closedBall hu) _
      hsη)).2 (mem_sphere_zero_iff_norm.1 hu)
    have : z = y := hinj (hEU hz.1) (hPU hy.1) (hz.2.trans hut)
    exact hband u hu s (abs_le.1 hs.le) ⟨y, ⟨this ▸ hz.1, hy.2⟩, hut.symm⟩
  -- the disc
  have hp1 : ∀ p : planeDisc, (⟨p.1 1, p.1 0⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun p => by
    have h' := mem_closedBall_zero_iff.1 p.2
    rw [EuclideanSpace.norm_eq] at h'
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
    simpa [Fin.sum_univ_two, add_comm] using h'
  let D₀ : planeDisc → M := fun p => e x (⟨p.1 1, p.1 0⟩, s)
  have hD₀c : Continuous D₀ := h.contMDiffOn.continuousOn.comp_continuous (by
    have h' : Continuous fun p : planeDisc => (p.1 1, p.1 0) := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp h').prodMk continuous_const)
    fun p => hslab _ (hp1 p) s hsη
  have hD₀i : Injective D₀ := fun p q hpq => by
    have := (Prod.ext_iff.1 (h.injOn (hslab _ (hp1 p) s hsη) (hslab _ (hp1 q) s hsη) hpq)).1
    simp only [Complex.mk.injEq] at this
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [this.2, this.1]
  have hD₀r : range D₀ = D := by
    refine subset_antisymm (range_subset_iff.2 fun p =>
      ⟨((⟨p.1 1, p.1 0⟩ : ℂ), s), ⟨hp1 p, rfl⟩, rfl⟩) ?_
    rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    rw [mem_singleton_iff] at ht
    subst ht
    refine ⟨⟨!₂[u.im, u.re], ?_⟩, by simp [D₀]⟩
    have h' := mem_closedBall_zero_iff.1 hu
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h'
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    simpa [Fin.sum_univ_two, add_comm] using h'
  let R : sphere (0 : E2) 1 × unitInterval → M := fun q =>
    F (circleToPlaneSphere.symm q.1, (q.2 : ℝ))
  have hRc : Continuous R := hFc.comp_continuous (by fun_prop) fun q => ⟨trivial, q.2.2⟩
  have hRi : Injective R := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hFi (x₁ := (circleToPlaneSphere.symm a.1, (a.2 : ℝ)))
      (x₂ := (circleToPlaneSphere.symm b.1, (b.2 : ℝ))) ⟨trivial, a.2.2⟩ ⟨trivial, b.2.2⟩ hab)
    exact Prod.ext (circleToPlaneSphere.symm.injective h1) (Subtype.ext h2)
  have hRr : range R = A := by
    refine subset_antisymm (range_subset_iff.2 fun q => ⟨_, ⟨trivial, q.2.2⟩, rfl⟩) ?_
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(circleToPlaneSphere z, ⟨t, ht⟩), by simp [R]⟩
  have hR1 : R '' {q | q.2 = 1} = e x '' (sphere (0 : ℂ) 1 ×ˢ {s}) := by
    refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨a, t⟩, rfl, rfl⟩
      exact ⟨(turn (circleToPlaneSphere.symm a), s), ⟨hturn _, rfl⟩, (hF1 _).symm⟩
    · obtain ⟨z, rfl⟩ := hEA w hw
      exact ⟨(circleToPlaneSphere z, 1), rfl, by simp [R]⟩
  have hrim : D₀ '' {p | ‖(p : E2)‖ = 1} = R '' {q | q.2 = 1} := by
    rw [hR1]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨((⟨p.1 1, p.1 0⟩ : ℂ), s), ⟨mem_sphere_zero_iff_norm.2 ?_, rfl⟩, rfl⟩
      rw [← hp, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
      simp [Fin.sum_univ_two, add_comm]
    · rintro _ ⟨⟨u, t⟩, ⟨hu, rfl⟩, rfl⟩
      have hn : ‖!₂[u.im, u.re]‖ = 1 := by
        rw [← mem_sphere_zero_iff_norm.1 hu, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
        simp [Fin.sum_univ_two, add_comm]
      exact ⟨⟨!₂[u.im, u.re], mem_closedBall_zero_iff.2 hn.le⟩, hn, by simp [D₀]⟩
  have hDA : D ∩ ι '' P.side ⊆ A := fun w hw => by
    obtain ⟨z, hz⟩ := hEA w (hE hw)
    exact hz ▸ mem_image_of_mem F (h01 z)
  obtain ⟨d, hdc, hdi, hdr, hd0⟩ := exists_disc_union_annulus hD₀c hD₀i hRc hRi hrim (by
    rw [hD₀r, hRr, hR1]
    rintro w ⟨hwD, hwA⟩
    obtain ⟨y, hy, rfl⟩ := hAE hwA
    exact hE ⟨hwD, mem_image_of_mem ι (Piece.edge_subset_side hy.1)⟩)
  rw [hD₀r, hRr, union_comm] at hdr
  have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hd : d '' {p | ‖(p : E2)‖ = 1} = ι '' C := by
    rw [← hc0, image_image]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(circleToPlaneSphere.symm ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, 0), ⟨trivial, rfl⟩,
        ((hd0 ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩).trans (hF0 _)).symm⟩
    · rintro _ ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      refine ⟨⟨circleToPlaneSphere z, sphere_subset_closedBall (circleToPlaneSphere z).2⟩,
        norm_eq_of_mem_sphere _, (hd0 _).trans ?_⟩
      simp [R, hF0]
  -- the level function
  obtain ⟨k, hk, -, hks, hkd⟩ := exists_leftInverse_mvfderiv (isOpen_handleSlab (η x))
    h.contMDiffOn h.injOn h.bijective
  set a := -σ * τ
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have haa : a * a = 1 := by simp only [a]; linear_combination τ * τ * hσσ + hττ
  let L : ℂ × ℝ → ℝ := fun p => a * (p.2 - s)
  have hL : ∀ p, HasFDerivAt L (a • ContinuousLinearMap.snd ℝ ℂ ℝ) p := fun p =>
    (hasFDerivAt_snd.sub_const s).const_smul a
  have hLv : ∀ p (v : ℂ × ℝ), mvfderiv 𝓘(ℝ, ℂ × ℝ) L p v = a * v.2 := fun p v => by
    show mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) L p v = a * v.2
    rw [mfderiv_eq_fderiv]
    exact (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A v) (hL p).fderiv).trans (by simp)
  have hLd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) L p := fun p =>
    (hL p).differentiableAt.mdifferentiableAt
  let gD : M → ℝ := L ∘ k
  have hgD : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ gD (e x '' handleSlab (η x)) :=
    (show ContDiff ℝ ∞ L by fun_prop).contMDiff.comp_contMDiffOn hks
  have hgDe : ∀ p ∈ handleSlab (η x), gD (e x p) = a * (p.2 - s) := fun p hp => by
    simp [gD, L, hk p hp]
  refine ⟨x, A, D, σ, gD, d, hx, hσ, (hdc.isClosedEmbedding hdi).isEmbedding, hdr, hd, hAc, hDc,
    hAE, ?_, hDA, hDS, ?_, hgD, ?_, ?_⟩
  · rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    rw [mem_singleton_iff] at ht
    subst ht
    refine ⟨_, ⟨hslab u hu s hsη, ?_⟩, rfl⟩
    show 0 < τ * (τ * (r / 2))
    rw [← mul_assoc, hττ]
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    have hK : IsClosed (B ∪ (ι ∘ c) '' (univ ×ˢ Icc δ 1)) := by
      refine (IsCompact.union ?_ ?_).isClosed
      · exact ((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
          (h.contMDiffOn.continuousOn.mono fun p hp =>
            hslab p.1 (sphere_subset_closedBall hp.1) p.2 ((abs_le.2 hp.2).trans_lt hrη))
      · exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
          (hιcc.mono (prod_mono_right (Icc_subset_Icc hδ.1.le le_rfl)))
    filter_upwards [hK.isOpen_compl.mem_nhds (fun hyK => by
      rcases hyK with hyB | ⟨p, hp, hpy⟩
      · exact hBrim y hy.1 hyB
      · obtain ⟨⟨z, t⟩, ⟨-, rfl⟩, hzy⟩ := hc0.ge hy
        have hp' : p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
          ⟨trivial, le_trans hδ.1.le hp.2.1, hp.2.2⟩
        have := (Prod.ext_iff.1 (hci hp' (h00 z) ((hinj (hEU (hcE hp')) (hEU hy.1.1) hpy).trans
          hzy.symm))).2
        linarith [hp.2.1, hδ.1])] with w hw hwA
    obtain ⟨p, hp, rfl⟩ := hwA
    rcases hA p hp with ⟨h', -, -⟩ | ⟨u, hu, t, ht, h', -⟩
    · rw [h', hg _ (hEU (hcE hp))]
      exact hside p.1 p.2 ⟨hp.2.1, not_lt.1 fun hlt =>
        hw (.inr ⟨p, ⟨trivial, hlt.le, hp.2.2⟩, h'.symm⟩)⟩
    · exact absurd (.inl ⟨(u, t), ⟨hu, ht⟩, h'.symm⟩) hw
  · rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    rw [mem_singleton_iff] at ht
    subst ht
    have hus := hslab u hu s hsη
    refine ⟨by simp [hgDe _ hus], mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e x) (u, s) ((0, a) : ℂ × ℝ), ?_⟩
    exact lt_of_lt_of_eq (show (0 : ℝ) < a * a by linarith)
      ((hkd hus (hLd _) ((0, a) : ℂ × ℝ)).trans (hLv (u, s) ((0, a) : ℂ × ℝ))).symm
  rintro w ⟨hwA, hwD⟩
  obtain ⟨y, ⟨hyE, -⟩, hyw⟩ := hAE hwA
  obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hut⟩ := hE ⟨hwD, hyw ▸ mem_image_of_mem ι (Piece.edge_subset_side hyE)⟩
  rw [mem_singleton_iff] at ht
  subst ht hut
  have hus := hslab u (sphere_subset_closedBall hu) s hsη
  have hyU := hEU hyE
  have hh := P.isCompactSide.contMDiff.mdifferentiableAt (x := y) (by simp)
  have hiU : IsOpen (ι '' U) := isOpen_image_of_domRestrict hι hU subset_rfl
  refine ⟨?_, ?_⟩
  · -- the direction
    set G : M → ℝ := fun y => σ * P.height (g y)
    have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => σ * P.height y) y :=
      mdifferentiableAt_const.mul hh
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, mvfderiv (𝓡 3) (fun y => σ * P.height y) y v₀ ≠ 0 := by
      by_contra! hall
      refine P.isCompactSide.regular y hyE (ContinuousLinearMap.ext fun v => ?_)
      have := hall v
      rw [mvfderiv_fun_mul mdifferentiableAt_const hh, mvfderiv_const] at this
      simp only [smul_zero, add_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_eq_zero] at this
      exact this.resolve_left (by rcases hσ with rfl | rfl <;> norm_num)
    set cc := (mvfderiv (𝓡 3) (fun y => σ * P.height y) y v₀)⁻¹
    have key : ∀ w, ι y = w → ∃ v : TangentSpace (𝓡 3) w, mvfderiv (𝓡 3) G w v = 1 := by
      rintro _ rfl
      refine ⟨mfderiv (𝓡 3) (𝓡 3) ι y (cc • v₀), ?_⟩
      rw [show G = (fun y => σ * P.height y) ∘ g from rfl, hdiff hyU hF, map_smul, smul_eq_mul,
        inv_mul_cancel₀ hv₀]
    obtain ⟨v₁, hv₁⟩ := key _ hyw
    set v₂ : TangentSpace (𝓡 3) (e x (u, s)) :=
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e x) (u, s) ((0, 1) : ℂ × ℝ)
    have hv₂ : mvfderiv (𝓡 3) gD (e x (u, s)) v₂ = a :=
      ((hkd hus (hLd _) _).trans (hLv _ _)).trans (mul_one a)
    have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (e x (u, s)) :=
      ((contMDiffOn_const.mul (P.isCompactSide.contMDiff.comp_contMDiffOn hgs)).contMDiffAt
        (hiU.mem_nhds (hyw ▸ mem_image_of_mem ι hyU))).mdifferentiableAt (by simp)
    have hGv₂ : mvfderiv (𝓡 3) G (e x (u, s)) v₂ = 0 := by
      have hcomp := mfderiv_comp (u, s) hGd ((h.contMDiffOn.contMDiffAt
        ((isOpen_handleSlab _).mem_nhds hus)).mdifferentiableAt (by simp))
      have hd' : DifferentiableAt ℝ (G ∘ e x) (u, s) := (hGd.comp (u, s)
        ((h.contMDiffOn.contMDiffAt ((isOpen_handleSlab _).mem_nhds hus)).mdifferentiableAt
          (by simp))).differentiableAt
      have hline : HasDerivAt (fun t : ℝ => ((u, t) : ℂ × ℝ)) (0, 1) s :=
        (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
      have hzero : (fun t : ℝ => G (e x (u, t))) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [(continuous_abs.tendsto s).eventually (eventually_lt_nhds hsη)] with t ht
        obtain ⟨z, hz, hzt⟩ := (h.mem_image_edge_iff hU hPU hι
          (hslab u (sphere_subset_closedBall hu) t ht)).2 (mem_sphere_zero_iff_norm.1 hu)
        simp [G, ← hzt, hg z (hEU hz), show P.height z = 0 from hz]
      have h0 := (hd'.hasFDerivAt.comp_hasDerivAt s hline).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hzero)
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (e x (u, s)) v₂ = (0 : ℝ)
      rw [← mfderiv_eq_fderiv, hcomp] at h0
      exact h0
    refine ⟨v₁ + (a * (1 - mvfderiv (𝓡 3) gD (e x (u, s)) v₁)) • v₂, ?_, ?_⟩
    · show 0 < mvfderiv (𝓡 3) G (e x (u, s)) _
      rw [map_add, map_smul, hGv₂, smul_zero, add_zero, hv₁]
      exact one_pos
    · rw [map_add, map_smul, hv₂, smul_eq_mul]
      have : ∀ X : ℝ, X + a * (1 - X) * a = 1 := fun X => by linear_combination (1 - X) * haa
      rw [this]
      exact one_pos
  · -- one of the two is zero
    refine ⟨e x '' (ball 0 2 ×ˢ Ioo (-r) r) ∩ ι '' U, inter_mem ((isOpen_image_of_domRestrict
      h.isOpenEmbedding (isOpen_ball.prod isOpen_Ioo)
      (prod_mono_right (Ioo_subset_Ioo (by linarith) hrη.le))).mem_nhds
        ⟨(u, s), ⟨sphere_subset_ball one_lt_two hu, abs_lt.1 hs⟩, rfl⟩)
      (hiU.mem_nhds (hyw ▸ mem_image_of_mem ι hyU)), ?_⟩
    have hcase : ∀ z ∈ (A ∪ D) ∩ (e x '' (ball 0 2 ×ˢ Ioo (-r) r) ∩ ι '' U),
        (P.height (g z) = 0 ∧ σ * gD z ≤ 0) ∨ (gD z = 0 ∧ P.height (g z) ≤ 0) := by
      rintro z ⟨hz, hzV, q, hq, rfl⟩
      rw [hg q hq]
      rcases hz with hz | hz
      · obtain ⟨y', hy', hy''⟩ := hAE hz
        obtain rfl := hinj hq (hEU hy'.1) hy''.symm
        refine .inl ⟨hy'.1, ?_⟩
        obtain ⟨p, hp, hpz⟩ := hz
        obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, hvt⟩ := hzV
        have hvs : (v, t) ∈ handleSlab (η x) :=
          ⟨hv, (Ioo_subset_Ioo (by linarith) hrη.le) ht⟩
        rcases hA p hp with ⟨h', hnB, -⟩ | ⟨u', hu', t', ht', h', ht0⟩
        · refine absurd ⟨(v, t), ⟨mem_sphere_zero_iff_norm.2 ?_, Ioo_subset_Icc_self ht⟩,
            hvt.trans hpz.symm⟩ hnB
          exact (h.mem_image_edge_iff hU hPU hι hvs).1 (hvt ▸ mem_image_of_mem ι hy'.1)
        · rw [← hpz, h', hgDe _ (hslab u' (sphere_subset_closedBall hu') t'
            ((abs_le.2 ht').trans_lt hrη))]
          have : σ * (a * (t' - s)) = -(τ * t' - r / 2) := by
            simp only [a, s]
            linear_combination (-(τ * t') + τ * τ * (r / 2)) * hσσ + r / 2 * hττ
          simp only [this]
          linarith
      · obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, hvt⟩ := hz
        rw [mem_singleton_iff] at ht
        subst ht
        refine .inr ⟨by rw [← hvt, hgDe _ (hslab v hv s hsη), sub_self, mul_zero],
          not_lt.1 fun hpos => ?_⟩
        have hn := (h.mem_side _ (hslab v hv s hsη)).1 (hvt ▸ mem_image_of_mem ι
          (show q ∈ P.side from hpos.le))
        obtain ⟨y', hy', hy''⟩ := (h.mem_image_edge_iff hU hPU hι (hslab v hv s hsη)).2
          (le_antisymm (mem_closedBall_zero_iff.1 hv) hn)
        obtain rfl := hinj (hEU hy') hq (hy''.trans hvt)
        exact hpos.ne' hy'
    rcases hσ with rfl | rfl
    · refine .inr fun z hz => ?_
      rcases hcase z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, mul_zero, max_eq_left (by linarith)]
      · rw [h1, max_eq_right (by linarith)]
    · refine .inl fun z hz => ?_
      rcases hcase z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, mul_zero, min_eq_left (by linarith)]
      · rw [h1, min_eq_right (by linarith)]

end Canon.Sutured

end
