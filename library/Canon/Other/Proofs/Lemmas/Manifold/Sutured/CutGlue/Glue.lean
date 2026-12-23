import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GlueFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.LevelSplit
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Glue
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Competitors of the children glued to one of the piece

Competitors of all children of an admissible width, joined across the gap under the cut by the
zeros of the suture function of the gap, give a competitor of the piece. Its Euler characteristic
is theirs together with that of the sheet, less the number of points in which the rim meets the
sutures.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.exists_isCompetitor_glue`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {P : Piece N} {φ : N → ℂ} {ε : ℝ}

omit [SigmaCompactSpace N] in
/-- A circle of the rim pushed within the piece into a sphere bounds a disc in the piece. -/
theorem IsSheet.exists_disc_of_pushed_circle (hφ : P.IsSheet φ) {l : P.rim φ} {Z : Set N}
    (hZ : Z ⊆ P.side) (e : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {γ : connectedComponent l × I → N} (hγ : Continuous γ) (h0 : ∀ k, γ (k, 0) = k.1.1)
    (hside : ∀ p, γ p ∈ P.side) (h1 : ∀ k, γ (k, 1) ∈ Z) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧ f '' sphere 0 1 = connectedComponentIn (P.rim φ) l.1 := by
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  obtain ⟨eK⟩ := (hφ.hasArcs_rim.connectedComponent_circle l).2
  let H : C(I × Circle, P.side) := ⟨fun q => ⟨γ (eK.symm q.2, q.1), hside _⟩, by fun_prop⟩
  let γ₀ : C(Circle, P.side) := H.comp ⟨fun z => (0, z), by fun_prop⟩
  let γ₁ : C(Circle, P.side) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  have hhom : γ₀.Homotopic γ₁ := ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩
  let loop : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun z => e ⟨γ (eK.symm z, 1), h1 _⟩, by fun_prop⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have hloop : loop.Nullhomotopic := nullhomotopic_of_injective (ContinuousMap.const _ ()) loop
    (Function.injective_of_subsingleton _) ⟨(), .refl _⟩
  have hnull : γ₁.Nullhomotopic := by
    have h := hloop.comp_right (⟨fun s => ⟨e.symm s, hZ (e.symm s).2⟩, by fun_prop⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, P.side))
    convert h using 1
    ext z
    simp [γ₁, H, loop]
  obtain ⟨y, hy⟩ := hnull
  obtain ⟨f, hf, hfs, hfz⟩ :=
    Chartwise.exists_disc_of_nullhomotopic γ₀ ⟨y, hhom.trans hy⟩
  have hval : ∀ z, ∀ hz : z ∈ sphere (0 : ℂ) 1,
      f z = (eK.symm ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩).1.1 :=
    fun z hz => (hfz ⟨z, _⟩).trans (h0 _)
  refine ⟨f, hf, hfs, fun z hz z' hz' h => ?_, ?_⟩
  · rw [hval z hz, hval z' hz'] at h
    exact congrArg Subtype.val (eK.symm.injective (Subtype.ext (Subtype.ext h)))
  rw [connectedComponentIn_eq_image l.2]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hval z hz]
    exact ⟨_, (eK.symm _).2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨eK ⟨k, hk⟩, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩
    rw [hfz]
    show γ (eK.symm (eK ⟨k, hk⟩), 0) = k.1
    rw [eK.symm_apply_apply, h0]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Near the edge a competitor crosses the levels of the height transversally. -/
theorem exists_pos_surjective_height {T : N → ℝ} (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T)
    (htr : ∀ x, P.height x = 0 → T x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, T y)) x)) :
    ∃ η > (0 : ℝ), ∀ x, P.height x ∈ Icc 0 η → T x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, T y)) x) := by
  set U := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, T y)) x)}
  have hK : IsCompact ((P.side ∩ T ⁻¹' {0}) \ U) :=
    (P.isCompact_side.inter_right (isClosed_singleton.preimage hT.continuous)).diff isOpen_interior
  rcases ((P.side ∩ T ⁻¹' {0}) \ U).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx h0 => ?_⟩
    have hxU : x ∈ U := by_contra fun h => (he.le ⟨⟨hx.1, h0⟩, h⟩ : x ∈ (∅ : Set N))
    exact (interior_subset hxU :)
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne P.continuous_height.continuousOn
  have hz0 : 0 < P.height z := lt_of_le_of_ne hz.1.1 fun h => hz.2
    (mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv_prod P.isCompactSide.contMDiff hT
      (htr z h.symm hz.1.2)))
  refine ⟨P.height z / 2, half_pos hz0, fun x hx h0 => ?_⟩
  have hxU : x ∈ U := by_contra fun h => by
    have hzx : P.height z ≤ P.height x := hmin ⟨⟨hx.1, h0⟩, h⟩
    linarith [hx.2]
  exact (interior_subset hxU :)

/-- Competitors of all children glue to one of the piece, if each component of the sheet meets the
edge and each of its boundary circles meets the sutures or is essential in the piece. -/
theorem IsAdmissibleWidth.exists_isCompetitor_glue (hε : P.IsAdmissibleWidth φ ε)
    (hφ : P.IsSheet φ) (hN : IsOrientableManifold 3 N) (hS : P.MeetsEdge φ)
    (hess : ∀ x ∈ P.rim φ, (connectedComponentIn (P.rim φ) x ∩ P.sutures).Nonempty ∨
      ¬ ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
        InjOn f (sphere 0 1) ∧ f '' sphere 0 1 = connectedComponentIn (P.rim φ) x)
    {m : ℕ} {Q : Fin m → Piece N} (hQ : ∀ i, P.IsChildOfWidth φ ε (Q i))
    (hd : Pairwise (Disjoint on fun i => (Q i).side))
    (hcover : ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x})
    {g : Fin m → N → ℝ} (hg : ∀ i, (Q i).IsCompetitor (g i)) :
    ∃ T, P.IsCompetitor T ∧
      eulerCharacteristic ↥(P.side ∩ T ⁻¹' {0}) =
        ∑ i, eulerCharacteristic ↥((Q i).side ∩ g i ⁻¹' {0}) +
          eulerCharacteristic (P.sheet φ) - (P.rim φ ∩ P.sutures).ncard := by
  classical
  obtain ⟨G, hG, hGi⟩ := exists_contMDiff_eq_near hd fun i => (hg i).contMDiff
  have hGat : ∀ {i x}, x ∈ (Q i).side → G =ᶠ[𝓝 x] g i := fun hx =>
    (hGi _).filter_mono (nhds_le_nhdsSet hx)
  have hcov : ∀ {x}, 0 ≤ P.cutHeight φ ε x → ∃ i, x ∈ (Q i).side := fun hx =>
    mem_iUnion.1 (hcover.ge hx)
  have hon : ∀ {i x}, x ∈ (Q i).side → P.cutHeight φ ε x = 0 → (Q i).height x = 0 :=
    fun {i x} hx h0 => ((hQ i).height_eq hx).trans h0
  have hzero : ∀ x, P.cutHeight φ ε x = 0 → (G x = 0 ↔ P.cutSign φ x = 0) := fun x hx => by
    obtain ⟨i, hi⟩ := hcov hx.ge
    rw [(hGat hi).eq_of_nhds, (hg i).zero_iff x (hon hi hx)]
    exact ((hQ i).2.2.2.1 x (hon hi hx)).2
  have hpos : ∀ x, P.cutHeight φ ε x = 0 → (0 < G x ↔ 0 < P.cutSign φ x) := fun x hx => by
    obtain ⟨i, hi⟩ := hcov hx.ge
    rw [(hGat hi).eq_of_nhds, (hg i).pos_iff x (hon hi hx)]
    exact ((hQ i).2.2.2.1 x (hon hi hx)).1
  have hpair : ∀ x, P.cutHeight φ ε x = 0 → G x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, G y)) x) := fun x hx h0 => by
    obtain ⟨i, hi⟩ := hcov hx.ge
    obtain ⟨U, hU, hsU, he⟩ := (hQ i).2.2.1
    have hev : (fun y => (P.cutHeight φ ε y, G y)) =ᶠ[𝓝 x]
        fun y => ((Q i).height y, g i y) := by
      filter_upwards [hU.mem_nhds (hsU hi), hGat hi] with y hy hy'
      rw [he hy, hy']
    rw [hev.mfderiv_eq]
    exact (hg i).transverse x (hon hi hx) ((hGat hi).eq_of_nhds ▸ h0)
  obtain ⟨δ₀, hδ₀, hgap⟩ := hφ.exists_gap hN hS
  obtain ⟨δ₁, hδ₁, hreg⟩ := hφ.exists_gapSign_regular
  set δ := min (min δ₀ δ₁) (ε / 2)
  have hδ : δ ∈ Ioo 0 ε :=
    ⟨lt_min (lt_min hδ₀ hδ₁) (half_pos hε.1), (min_le_right _ _).trans_lt (half_lt_self hε.1)⟩
  obtain ⟨hgapχ, hgapc⟩ := hgap δ ⟨hδ.1, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hgapreg := hreg δ ⟨hδ.1, (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨T, hT, hTgap, hTG, hband⟩ :=
    hε.exists_bandFunction hφ.contMDiff hG hzero hpos hpair hδ
  have hH : ∀ c, Continuous (P.cutHeight φ c) := fun c =>
    continuous_cutHeight hφ.contMDiff.continuous c
  have hsub : ∀ x, P.cutHeight φ δ x = P.cutHeight φ ε x + (ε - δ) := fun x => by
    simp only [cutHeight]
    ring
  -- the function near the three parts
  have hTlow : ∀ {x}, P.cutHeight φ δ x < 0 → T =ᶠ[𝓝 x] P.gapSign φ δ := fun hx =>
    ((hH δ).continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy => hTgap y hy.le
  have hedge : ∀ {x}, P.height x = 0 → P.cutHeight φ δ x < 0 := fun hx => by
    simp [cutHeight, hx, hδ.1]
  set Z := P.side ∩ T ⁻¹' {0}
  have hZc : IsClosed Z :=
    P.isCompact_side.isClosed.inter (isClosed_singleton.preimage hT.continuous)
  have htr : ∀ x, P.height x = 0 → T x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, T y)) x) := fun x hx h0 => by
    have hev : (fun y => (P.height y, T y)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.gapSign φ δ y) := (hTlow (hedge hx)).mono fun y hy => by
      simp only [hy]
    rw [hev.mfderiv_eq]
    exact surjective_mfderiv_gapSign_edge hφ.contMDiff hδ.1 hx
      ((hTgap x (hedge hx).le).symm.trans h0)
  have hregT : ∀ x, 0 ≤ P.height x → T x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) T x ≠ 0 := by
    intro x hx h0
    rcases lt_or_ge (P.cutHeight φ δ x) 0 with hlo | hlo
    · rw [(hTlow hlo).mfderiv_eq]
      exact hgapreg x hx (sub_nonpos.1 hlo.le) ((hTgap x hlo.le).symm.trans h0)
    rcases le_or_gt (P.cutHeight φ ε x) 0 with hhi | hhi
    · intro h
      obtain ⟨v, -, hv⟩ := exists_mvfderiv_eq_of_surjective
        (((contMDiff_cutHeight hφ.contMDiff ε) x).mdifferentiableAt (by simp))
        ((hT x).mdifferentiableAt (by simp)) (hband x hx hlo hhi h0) 0 1
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (hv.symm.trans (DFunLike.congr_fun h v))
    · obtain ⟨i, hi⟩ := hcov hhi.le
      have hev : T =ᶠ[𝓝 x] g i := by
        filter_upwards [(hH ε).continuousAt.eventually (lt_mem_nhds hhi), hGat hi] with y hy hy'
        rw [hTG y hy.le, hy']
      rw [hev.mfderiv_eq]
      exact (hg i).regular x hi (hev.eq_of_nhds ▸ h0)
  -- the parts of the zeros
  have hlowZ : Z ∩ {x | P.cutHeight φ δ x ≤ 0} = P.gapSurface φ δ := Set.ext fun x =>
    ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, sub_nonpos.1 h3, (hTgap x h3).symm.trans h2⟩,
      fun ⟨h1, h3, h2⟩ => ⟨⟨h1, (hTgap x (sub_nonpos.2 h3)).trans h2⟩, sub_nonpos.2 h3⟩⟩
  have hhighZ : Z ∩ {x | 0 ≤ P.cutHeight φ ε x} = ⋃ i, (Q i).side ∩ g i ⁻¹' {0} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Z]
    constructor
    · rintro ⟨⟨-, h0⟩, hx⟩
      obtain ⟨i, hi⟩ := hcov hx
      exact ⟨i, hi, ((hGat hi).eq_of_nhds.symm.trans (hTG x hx).symm).trans h0⟩
    · rintro ⟨i, hi, h0⟩
      have hx := (hQ i).cutHeight_nonneg hi
      exact ⟨⟨show 0 ≤ P.height x from ((hQ i).side_subset hi).1.le,
        ((hTG x hx).trans (hGat hi).eq_of_nhds).trans h0⟩, hx⟩
  have hpos' : ∀ {x}, 0 ≤ P.cutHeight φ δ x → 0 < P.height x := fun hx =>
    (P.cutHeight_nonneg_subset hδ.1 hx).1
  obtain ⟨Γ, hΓ, hΓ0, hΓfix, hΓZ, hΓ1, -⟩ := exists_levelRetraction (f := P.cutHeight φ ε)
    (G := T) (a := δ - ε) (b := 0) (contMDiff_cutHeight hφ.contMDiff ε) hT hZc (isOpen_univ)
    (fun y _ => mem_univ y)
    (fun y _ hy _ => ⟨fun h => h.2, fun h => ⟨(hpos' (by linarith [hsub y])).le, h⟩⟩)
    (P.isCompact_side.of_isClosed_subset (hZc.inter (isClosed_Icc.preimage (hH ε)))
      fun y hy => hy.1.1)
    (fun x ⟨hx, ha, hb⟩ => hband x hx.1 (by linarith [hsub x]) hb hx.2)
  refine ⟨T, ⟨hT, hregT, htr, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · rw [hTgap x (hedge hx).le, gapSign_of_mem_edge hx, mul_eq_zero,
      or_iff_left (show cutGauge φ x + δ ≠ 0 from
        (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) hδ.1).ne')]
  · rw [hTgap x (hedge hx).le, gapSign_of_mem_edge hx,
      mul_pos_iff_of_pos_right (show 0 < cutGauge φ x + δ from
        add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) hδ.1)]
  · -- no sphere
    set K := connectedComponentIn Z x
    have hKZ : K ⊆ Z := connectedComponentIn_subset _ _
    have hkeep : ∀ {Δ : ℝ × N → N}, Continuous Δ → (∀ y, Δ (0, y) = y) → ∀ y ∈ K,
        (∀ t ∈ Icc (0 : ℝ) 1, Δ (t, y) ∈ Z) → ∀ t ∈ Icc (0 : ℝ) 1, Δ (t, y) ∈ K := by
      intro Δ hΔ hΔ0 y hy hyZ t ht
      rw [show K = connectedComponentIn Z y from connectedComponentIn_eq hy]
      exact (isPreconnected_Icc.image (fun s => Δ (s, y))
        (hΔ.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
        ⟨0, left_mem_Icc.2 zero_le_one, hΔ0 y⟩ (image_subset_iff.2 hyZ) ⟨t, ht, rfl⟩
    by_cases hlow : ∃ y ∈ K, P.cutHeight φ δ y ≤ 0
    · obtain ⟨y, hy, hy0⟩ := hlow
      have hyX : y ∈ P.gapSurface φ δ := hlowZ.le ⟨hKZ hy, hy0⟩
      have hsubK : connectedComponentIn (P.gapSurface φ δ) y ⊆ K :=
        (connectedComponentIn_mono y (hlowZ.symm.subset.trans inter_subset_left)).trans
          (connectedComponentIn_eq hy).ge
      rcases hgapc y hyX with ⟨z, hz, hz0⟩ | ⟨l, hl, γ, hγ, hγ0, hγs, hγ1⟩
      · obtain ⟨η, hη, hreg'⟩ := exists_pos_surjective_height hT htr
        obtain ⟨Δ, hΔ, hΔ0, -, hΔZ, hΔ1, -⟩ := exists_levelRetraction (f := P.height) (G := T)
          (a := 0) (b := η) P.isCompactSide.contMDiff hT hZc isOpen_univ (fun y _ => mem_univ y)
          (fun y _ hy _ => ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩)
          (P.isCompact_side.of_isClosed_subset
            (hZc.inter (isClosed_Icc.preimage P.continuous_height)) fun y hy => hy.1.1)
          (fun y hy => hreg' y hy.2 hy.1.2)
        refine isEmpty_homeomorph_sphere_of_levelRetraction hΔ hΔ0
          (fun w hw => hkeep hΔ hΔ0 w hw fun t ht => (hΔZ w (hKZ hw) (hKZ hw).1 t ht).1)
          (hsubK hz) fun w hw he => ?_
        linarith [he ▸ hΔ1 w (hKZ hw) (hKZ hw).1]
      · refine ⟨fun e => ?_⟩
        rcases hess l.1 l.2 with ⟨k, hk, hks⟩ | hno
        · rw [connectedComponentIn_eq_image l.2] at hk
          obtain ⟨k', hk', rfl⟩ := hk
          exact hl k' hk' hks.2
        · exact hno (hφ.exists_disc_of_pushed_circle (fun w hw => (hKZ hw).1) e hγ hγ0 hγs
            fun k => hsubK (hγ1 k))
    push Not at hlow
    have hKa : ∀ y ∈ K, δ - ε ≤ P.cutHeight φ ε y := fun y hy => by
      linarith [hlow y hy, hsub y]
    by_cases hmid : ∃ z ∈ K, P.cutHeight φ ε z < 0
    · obtain ⟨z, hz, hz0⟩ := hmid
      refine isEmpty_homeomorph_sphere_of_levelRetraction hΓ hΓ0
        (fun w hw => hkeep hΓ hΓ0 w hw fun t ht => (hΓZ w (hKZ hw) (hKa w hw) t ht).1)
        hz fun w hw he => ?_
      linarith [he ▸ hΓ1 w (hKZ hw) (hKa w hw)]
    push Not at hmid
    obtain ⟨i, hi⟩ := hcov (hmid x (mem_connectedComponentIn hx))
    obtain ⟨x₀, -, hside⟩ := (hQ i).2.1
    have hKi : K ⊆ (Q i).side ∩ g i ⁻¹' {0} := fun y hy => by
      have hyi : y ∈ (Q i).side := by
        rw [hside, connectedComponentIn_eq (hside ▸ hi)]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx) hmid hy
      exact ⟨hyi, ((hTG y (hmid y hy)).trans (hGat hyi).eq_of_nhds).symm.trans (hKZ hy).2⟩
    have hiZ : (Q i).side ∩ g i ⁻¹' {0} ⊆ Z := fun y hy =>
      (hhighZ.ge (mem_iUnion.2 ⟨i, hy⟩)).1
    rw [show K =
        connectedComponentIn ((Q i).side ∩ g i ⁻¹' {0}) x from
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hKi).antisymm (connectedComponentIn_mono x hiZ)]
    exact (hg i).not_sphere x (hKi (mem_connectedComponentIn hx))
  -- the Euler characteristics
  obtain ⟨hHside, -⟩ := hε.2 ε ⟨hε.1, le_rfl⟩
  obtain ⟨-, b, hb, -⟩ := exists_hasEulerChar_levelPart hN hHside hG isOpen_univ
    (show (⋃ i, (Q i).side ∩ g i ⁻¹' {0}) = {x | x ∈ univ ∧ 0 ≤ P.cutHeight φ ε x ∧ G x = 0} from
      Set.ext fun x => by
        simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
          mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, h0⟩
          exact ⟨(hQ i).cutHeight_nonneg hi, (hGat hi).eq_of_nhds.trans h0⟩
        · rintro ⟨hx, h0⟩
          obtain ⟨i, hi⟩ := hcov hx
          exact ⟨i, hi, (hGat hi).eq_of_nhds.symm.trans h0⟩)
    (isCompact_iUnion fun i => (hg i).isCompact)
    (fun x hx => by
      obtain ⟨i, hi, h0⟩ := mem_iUnion.1 hx
      rw [(hGat hi).mfderiv_eq]
      exact (hg i).regular x hi h0)
    (fun x hx h0 => by
      obtain ⟨i, hi, hgx⟩ := mem_iUnion.1 hx
      exact surjective_mfderiv_swap_pair ((hG x).mdifferentiableAt (by simp))
        ((contMDiff_cutHeight hφ.contMDiff ε x).mdifferentiableAt (by simp))
        (hpair x h0 ((hGat hi).eq_of_nhds.trans hgx)))
  have hB : HasEulerChar ↥(Z ∩ {x | 0 ≤ P.cutHeight φ δ x}) b := by
    refine ((hb.of_homeomorph (Homeomorph.setCongr hhighZ.symm)).of_homotopyEquiv
      (homotopyEquivOfRetraction (fun x hx => ⟨hx.1, show 0 ≤ P.cutHeight φ δ x by
          linarith [hsub x, show 0 ≤ P.cutHeight φ ε x from hx.2, hδ.2]⟩) Γ hΓ
        (fun x _ => hΓ0 x) (fun x hx t ht => ?_) (fun x hx => ?_) (fun x hx => hΓfix x hx.2 1)))
    · have h0 : 0 ≤ P.cutHeight φ δ x := hx.2
      obtain ⟨h1, h2⟩ := hΓZ x hx.1 (by linarith [hsub x]) t ht
      exact ⟨h1, show 0 ≤ P.cutHeight φ δ (Γ (t, x)) by linarith [hsub x, hsub (Γ (t, x))]⟩
    · have h0 : 0 ≤ P.cutHeight φ δ x := hx.2
      exact ⟨(hΓZ x hx.1 (by linarith [hsub x]) 1 (right_mem_Icc.2 zero_le_one)).1,
        hΓ1 x hx.1 (by linarith [hsub x])⟩
  have hsplit : IsLevelSplit Z (Z ∩ {x | P.cutHeight φ δ x ≤ 0})
      (Z ∩ {x | 0 ≤ P.cutHeight φ δ x}) {x | 0 < P.height x} T (P.cutHeight φ δ) :=
    { isOpen := isOpen_lt continuous_const P.continuous_height
      contMDiff_fst := hT
      contMDiff_snd := contMDiff_cutHeight hφ.contMDiff δ
      isCompact := P.isCompact_side.inter_right (isClosed_singleton.preimage hT.continuous)
      isClosed_left := hZc.inter (isClosed_le (hH δ) continuous_const)
      isClosed_right := hZc.inter (isClosed_le continuous_const (hH δ))
      union_eq := Set.ext fun x => ⟨fun h => h.elim And.left And.left,
        fun h => (le_total (P.cutHeight φ δ x) 0).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩⟩
      inter_subset := fun x hx => hpos' hx.2.2
      mem_iff := fun x hx => ⟨fun h => h.2, fun h => ⟨show 0 ≤ P.height x from le_of_lt hx, h⟩⟩
      left_iff := fun x _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      right_iff := fun x _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      transverse := fun x hx => surjective_mfderiv_cutHeight_pair hφ.contMDiff hT ε δ
        (hband x hx.1.1.1 hx.2.2 (by
          have h0 : P.cutHeight φ δ x ≤ 0 := hx.1.2
          linarith [hsub x, hδ.2]) hx.1.1.2) }
  rw [(hsplit.hasEulerChar (hgapχ.of_homeomorph (Homeomorph.setCongr hlowZ.symm))
    hB).eulerCharacteristic_eq, ← IsCompetitor.eulerCharacteristic_iUnion hN hd hg,
    hb.eulerCharacteristic_eq]
  ring

end Canon.Sutured.Piece

end
