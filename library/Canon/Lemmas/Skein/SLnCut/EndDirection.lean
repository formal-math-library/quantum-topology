/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.LiftEnds
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The direction of an end is that of its image

If the oriented framed points of one web lie over those of another one under a map of the
thickened surfaces, then an end over the boundary that goes to an end over the boundary is a tail
exactly when its image is one: near the image there is only the one edge, and a regular curve
leaves its first point towards its velocity and reaches its last point from the opposite side.

## Main statements

* `Skein.IsWebParam.snd_eq_of_eventually_tangentPairMap`: the direction of an end is that of its
  image, from the framed points near it.
* `Skein.IsWebParam.snd_eq_of_tangentPairMap`: the same from all the framed points.
* `Skein.IsCutMap.sum_ends_boundary_eq`: the ends of a lift over a part of the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S₀ : Type*} [TopologicalSpace S₀]
  [ChartedSpace H S₀] [IsManifold I ∞ S₀] {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {n nC nE nC₀ nE₀ : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c₀ : Fin nC₀ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
  {e₀ : Fin nE₀ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}

/-- Near an end over the boundary a web has only the points of its edge near that end. -/
theorem IsWebParam.eventually_mem_edge (hp : IsWebParam n c e) {y : Fin nE × Bool}
    (hy : (endFrame e y).proj.1 ∈ I.boundary S) {N : Set ℝ} (hN : N ∈ 𝓝 (endTime y.2)) :
    ∀ᶠ p in 𝓝 (endFrame e y).proj, p ∈ Sigma.fst '' webFrames c e →
      ∃ τ ∈ Icc (0 : ℝ) 1 ∩ N, (e y.1 τ).proj = p := by
  set K : Set (S × ℝ) := (⋃ i, (fun t => (c i t).proj) '' Icc 0 1) ∪
    ((⋃ j : {j // j ≠ y.1}, (fun t => (e j.1 t).proj) '' Icc 0 1) ∪
      (fun t => (e y.1 t).proj) '' (Icc 0 1 \ interior N)) with hK
  have hKc : IsCompact K :=
    (isCompact_iUnion fun i => isCompact_Icc.image
      (contMDiffOn_univ.1 (hp.1 i).1.1).continuous).union
      ((isCompact_iUnion fun j : {j // j ≠ y.1} =>
        isCompact_Icc.image_of_continuousOn (hp.2.1 j.1).1.1.continuousOn).union
        ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn
          ((hp.2.1 y.1).1.1.continuousOn.mono sdiff_subset)))
  have hyI : endTime y.2 ∈ Icc (0 : ℝ) 1 := by cases y.2 <;> simp [endTime]
  have hnot : (endFrame e y).proj ∉ K := by
    have huniq : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj = (endFrame e y).proj →
        j = y.1 ∧ t = endTime y.2 := fun j t ht he => by
      rcases hp.2.2.2.2.1 j y.1 t ht _ hyI he with h | ⟨-, -, h⟩
      · exact h
      · exact absurd hy (disjoint_left.1 I.disjoint_interior_boundary (he ▸ h :))
    rintro (h | h | ⟨t, ⟨ht, htN⟩, he⟩)
    · obtain ⟨i, t, -, he⟩ := mem_iUnion.1 h
      exact hp.2.2.2.1 i y.1 t _ hyI he
    · obtain ⟨⟨j, hj⟩, t, ht, he⟩ := mem_iUnion.1 h
      exact hj (huniq j t ht he).1
    · exact htN ((huniq y.1 t ht he).2 ▸ mem_interior_iff_mem_nhds.2 hN)
  filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hnot] with p hpK
  rintro ⟨x, hx | hx, rfl⟩ <;> obtain ⟨i, t, ht, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
  · exfalso
    refine hpK (Or.inl (mem_iUnion.2 ⟨i, t - ⌊t⌋, ⟨Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩, ?_⟩))
    have hper : Function.Periodic (fun r => (c i r).proj) 1 := fun r =>
      congrArg Bundle.TotalSpace.proj ((hp.1 i).2.1 r)
    have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  · by_cases hi : i = y.1
    · subst hi
      by_cases htN : t ∈ interior N
      · exact ⟨t, ⟨ht, interior_subset htN⟩, rfl⟩
      · exact (hpK (Or.inr (Or.inr ⟨t, ⟨ht, htN⟩, rfl⟩))).elim
    · exact (hpK (Or.inr (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, t, ht, rfl⟩)))).elim

omit [IsManifold I ∞ S₀] [IsManifold I ∞ S] [T2Space S] in
/-- The derivative of a function along a curve on `[0, 1]`. -/
theorem hasDerivWithinAt_comp_Icc {g : S × ℝ → ℝ} {G : ℝ → S × ℝ} {t : ℝ}
    (hg : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g (G t))
    (hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) G (Icc 0 1) t) :
    HasDerivWithinAt (g ∘ G) (show ℝ from mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g (G t)
      (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) G (Icc 0 1) t (1 : ℝ))) (Icc 0 1) t := by
  have h1 := hg.hasMFDerivAt.comp_hasMFDerivWithinAt t hG.hasMFDerivWithinAt
  have h2 : ∀ M : ℝ →L[ℝ] ℝ, HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ G) (Icc 0 1) t M →
      HasDerivWithinAt (g ∘ G) (M 1) (Icc 0 1) t := fun M hM => by
    have h4 : HasFDerivWithinAt (g ∘ G) M (Icc 0 1) t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hM
    exact h4.hasDerivWithinAt
  exact h2 _ h1

omit [IsManifold I ∞ S₀] [T2Space S] in
/-- A function of a chart vanishes at a point and increases along a given vector there. -/
theorem exists_coord_pos (q : S × ℝ) {v : E × ℝ} (hv : v ≠ 0) :
    ∃ g : S × ℝ → ℝ, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g q ∧ g q = 0 ∧
      0 < (show ℝ from mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g q v) := by
  have hsrc : q ∈ (chartAt (ModelProd H ℝ) q).source := mem_chart_source _ q
  let D : E × ℝ →L[ℝ] E × ℝ :=
    mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) (extChartAt (I.prod 𝓘(ℝ, ℝ)) q) q
  have hD : D v ≠ 0 := by
    have h := (mdifferentiable_chart (I := I.prod 𝓘(ℝ, ℝ)) q).mfderiv_injective hsrc
    have he : D = mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (chartAt (ModelProd H ℝ) q) q :=
      (hasMFDerivAt_extChartAt (I := I.prod 𝓘(ℝ, ℝ)) hsrc).mfderiv
    intro h0
    exact hv (h (((congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L v) he).symm.trans h0).trans
      (map_zero (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (chartAt (ModelProd H ℝ) q) q)).symm))
  obtain ⟨L, -, hL⟩ := exists_dual_vector ℝ (D v) (norm_ne_zero_iff.2 hD)
  have h1 : HasMFDerivAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ)
      (fun z => L (z - extChartAt (I.prod 𝓘(ℝ, ℝ)) q q))
      (extChartAt (I.prod 𝓘(ℝ, ℝ)) q q) L :=
    (L.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).hasMFDerivAt
  have h2 := h1.comp q (mdifferentiableAt_extChartAt (I := I.prod 𝓘(ℝ, ℝ)) hsrc).hasMFDerivAt
  refine ⟨_, h2.mdifferentiableAt, (congrArg L (sub_self _)).trans (map_zero L), ?_⟩
  rw [h2.mfderiv]
  show 0 < L (D v)
  rw [hL]
  exact norm_pos_iff.2 hD

/-- **The direction of an end is that of its image**, if the oriented framed points near the end
go to those of the other web. -/
theorem IsWebParam.snd_eq_of_eventually_tangentPairMap (hp : IsWebParam n c e)
    (hp₀ : IsWebParam n c₀ e₀) {J : S₀ × ℝ → S × ℝ} {x : Fin nE₀ × Bool}
    (hsub : ∀ᶠ p in 𝓝 (endFrame e₀ x).proj, ∀ w ∈ webFrames c₀ e₀, w.1 = p →
      tangentPairMap J w ∈ webFrames c e)
    {y : Fin nE × Bool} (hJd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) J
      (endFrame e₀ x).proj)
    (hxy : J (endFrame e₀ x).proj = (endFrame e y).proj)
    (hy : (endFrame e y).proj.1 ∈ I.boundary S) : x.2 = y.2 := by
  set q := (endFrame e y).proj with hq
  let vW : E × ℝ := curveVelocity (e y.1) (Icc 0 1) (endTime y.2)
  have hyI : endTime y.2 ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc y.2
  have hxI : endTime x.2 ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc x.2
  obtain ⟨g, hgd, hg0, hpos⟩ := exists_coord_pos (I := I) q (v := vW) fun h0 =>
    ((hp.2.1 y.1).1.2.2 _ hyI).ne_zero 0 h0
  -- along the image of the other end
  let ve : E × ℝ := curveVelocity (e₀ x.1) (Icc 0 1) (endTime x.2)
  obtain ⟨a, ha, hav⟩ : ∃ a : ℝ, 0 < a ∧ @Eq (E × ℝ) (mfderiv (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, ℝ)) J (endFrame e₀ x).proj ve) (a • vW) := by
    let we : E × ℝ := (endFrame e₀ x).2
    have hm : (⟨(endFrame e₀ x).proj, ve, we⟩ :
        TangentPair (I.prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)) ∈ webFrames c₀ e₀ :=
      Or.inr (mem_iUnion.2 ⟨x.1, endTime x.2, hxI, 1, 1, 0, one_pos, one_pos,
        tangentPair_ext rfl (one_smul ℝ ve).symm
          (show we = (1 : ℝ) • we + (0 : ℝ) • ve by simp)⟩)
    rcases hsub.self_of_nhds _ hm rfl with hm' | hm' <;>
      obtain ⟨i, t', ht', a, b, d, ha, -, he⟩ := mem_iUnion.1 hm'
    · exact absurd ((congrArg Sigma.fst he).symm.trans hxy)
        (hp.2.2.2.1 i y.1 t' _ hyI)
    · rcases hp.2.2.2.2.1 i y.1 t' ht' _ hyI ((congrArg Sigma.fst he).symm.trans hxy) with
        ⟨rfl, rfl⟩ | ⟨-, -, h⟩
      · exact ⟨a, ha, (congrArg (fun w : TangentPair _ _ => (show E × ℝ from w.2.1)) he :)⟩
      · exact absurd hy (disjoint_left.1 I.disjoint_interior_boundary
          ((congrArg Prod.fst ((congrArg Sigma.fst he).symm.trans hxy)) ▸ h :))
  have hxd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun r => (e₀ x.1 r).proj) (Icc 0 1) (endTime x.2) :=
    ((hp₀.2.1 x.1).1.1 _ hxI).mdifferentiableWithinAt (by simp)
  have hI : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) (endTime x.2) :=
    (uniqueDiffOn_Icc zero_lt_one _ hxI).uniqueMDiffWithinAt
  have hgx := hasDerivWithinAt_comp_Icc (G := fun r => J (e₀ x.1 r).proj) (t := endTime x.2)
    (hxy ▸ hgd) (hJd.comp_mdifferentiableWithinAt (endTime x.2) hxd)
  have hgy := hasDerivWithinAt_comp_Icc (G := fun r => (e y.1 r).proj) (t := endTime y.2) hgd
    (((hp.2.1 y.1).1.1 _ hyI).mdifferentiableWithinAt (by simp))
  have hv : @Eq (E × ℝ) (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => J (e₀ x.1 r).proj)
      (Icc 0 1) (endTime x.2) (1 : ℝ)) (a • vW) :=
    (congrArg (fun M : ℝ →L[ℝ] E × ℝ => M 1)
      (mfderiv_comp_mfderivWithin (endTime x.2) hJd hxd hI)).trans hav
  have hsx := eventually_sign_of_hasDerivWithinAt hgx
    (show g (J (endFrame e₀ x).proj) = 0 by rw [hxy]; exact hg0) (by
      let G : E × ℝ →L[ℝ] ℝ := mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g q
      have hG : (0 : ℝ) < G vW := hpos
      refine lt_of_lt_of_eq (mul_pos ha hG) ((map_smul G a vW).symm.trans ?_)
      rw [← hv]
      show (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g q : E × ℝ →L[ℝ] ℝ) _ = _
      exact congrArg (fun z => (show E × ℝ →L[ℝ] ℝ from
        mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g z) _) hxy.symm)
  have hsy := eventually_sign_of_hasDerivWithinAt hgy (show g q = 0 from hg0) hpos
  simp only [eventually_nhdsWithin_iff, Function.comp_apply] at hsy
  have : (𝓝[Ioo (0 : ℝ) 1] endTime x.2).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact hxI)
  have hcont : ContinuousWithinAt (fun r => J (e₀ x.1 r).proj) (Ioo 0 1) (endTime x.2) :=
    (hJd.comp_mdifferentiableWithinAt (endTime x.2) hxd).continuousWithinAt.mono Ioo_subset_Icc_self
  have hev := hp.eventually_mem_edge hy (Filter.inter_mem hsy.1 hsy.2)
  rw [← hq, ← hxy] at hev
  have hnear := hcont.tendsto.eventually hev
  have hle : 𝓝[Ioo (0 : ℝ) 1] endTime x.2 ≤ 𝓝[Icc 0 1] endTime x.2 :=
    nhdsWithin_mono _ Ioo_subset_Icc_self
  have hloc := (hxd.continuousWithinAt.mono Ioo_subset_Icc_self).tendsto.eventually hsub
  obtain ⟨r, ⟨hr1, hr2, hr3, hr4⟩, hr5⟩ := (((hsx.1.filter_mono hle).and
    ((hsx.2.filter_mono hle).and (hnear.and self_mem_nhdsWithin))).and hloc).exists
  simp only [Function.comp_apply] at hr1 hr2
  obtain ⟨τ, ⟨hτ, hτ1, hτ2⟩, hτe⟩ := hr3
    ⟨_, hr5 _ (Or.inr (mem_iUnion.2 ⟨x.1, r, Ioo_subset_Icc_self hr4, 1, 1, 0, one_pos, one_pos,
      rfl⟩)) rfl, rfl⟩
  rw [← hτe] at hr1 hr2
  obtain ⟨j, b⟩ := x
  obtain ⟨i, b'⟩ := y
  by_contra hne
  cases b <;> cases b' <;> simp only [endTime, not_true_eq_false] at *
  · rcases eq_or_lt_of_le hτ.2 with h | h
    · exact (hr1 hr4.1).ne' (by rw [h]; exact hg0)
    · exact lt_irrefl (0 : ℝ) ((hr1 hr4.1).trans (hτ2 hτ h))
  · rcases eq_or_lt_of_le hτ.1 with h | h
    · exact (hr2 hr4.2).ne (by rw [← h]; exact hg0)
    · exact lt_irrefl (0 : ℝ) ((hτ1 hτ h).trans (hr2 hr4.2))

/-- The same, if all oriented framed points go to those of the other web. -/
theorem IsWebParam.snd_eq_of_tangentPairMap (hp : IsWebParam n c e) (hp₀ : IsWebParam n c₀ e₀)
    {J : S₀ × ℝ → S × ℝ}
    (hsub : webFrames c₀ e₀ ⊆ tangentPairMap J ⁻¹' webFrames c e) {x : Fin nE₀ × Bool}
    {y : Fin nE × Bool} (hJd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) J
      (endFrame e₀ x).proj)
    (hxy : J (endFrame e₀ x).proj = (endFrame e y).proj)
    (hy : (endFrame e y).proj.1 ∈ I.boundary S) : x.2 = y.2 :=
  hp.snd_eq_of_eventually_tangentPairMap hp₀
    (Filter.Eventually.of_forall fun _ _ hw _ => hsub hw) hJd hxy hy

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {pr : S₀ → S} {A : Set S} {n : ℕ}
  {W : FramedWeb (𝓡∂ 2) S n} {U : FramedWeb (𝓡∂ 2) S₀ n} {nC nE nC₀ nE₀ : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
  {c₀ : Fin nC₀ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
  {e₀ : Fin nE₀ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
  {s₀ : Fin nE₀ → Bool → Fin n}

open Classical in
/-- **The ends of a lift over the boundary.**  Over a part `a` of the boundary of the glued
surface a lift has the ends of the web, with the same states and directions. -/
theorem sum_ends_boundary_eq (hj : IsCutMap pr A) (hp : IsWebParam n c e)
    (hf : W.frames = webFrames c e) (hs : W.states = webStates e s) (hU : U ∈ W.lifts pr)
    (hp₀ : IsWebParam n c₀ e₀) (hf₀ : U.frames = webFrames c₀ e₀)
    (hs₀ : U.states = webStates e₀ s₀) {a₀ : Set S₀} {a : Set S} (himg : pr '' a₀ = a)
    (ha : a ⊆ (𝓡∂ 2).boundary S) {M : Type*} [AddCommMonoid M] (G : Fin n → Bool → M) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin nE₀ × Bool => (endFrame e₀ x).proj.1 ∈ a₀),
        G (s₀ x.1 x.2) x.2 =
      ∑ y ∈ Finset.univ.filter (fun y : Fin nE × Bool => (endFrame e y).proj.1 ∈ a),
        G (s y.1 y.2) y.2 := by
  have huniq : ∀ {y y' : Fin nE × Bool}, (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S →
      (endFrame e y').proj = (endFrame e y).proj → y' = y := fun hy he =>
    hp.2.2.2.2.2.2.1 _ _ (he ▸ hy) hy (by rw [he]) (congrArg Prod.snd he)
  have hmem : ∀ {x : Fin nE₀ × Bool}, (endFrame e₀ x).proj.1 ∈ a₀ →
      pr (endFrame e₀ x).proj.1 ∈ (𝓡∂ 2).boundary S := fun hx => ha (himg ▸ mem_image_of_mem pr hx)
  have hex : ∀ x : Fin nE₀ × Bool, (endFrame e₀ x).proj.1 ∈ a₀ →
      ∃ y, (endFrame e y).proj = Prod.map pr id (endFrame e₀ x).proj := fun x hx =>
    FramedWeb.exists_endFrame_eq hp hf
      ((hj.mem_carrier_of_mem_lifts hU).1 (FramedWeb.endFrame_mem_carrier hf₀ x)) (hmem hx)
  refine Finset.sum_bij (fun x hx => (hex x (Finset.mem_filter.1 hx).2).choose)
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) (fun x hx x' hx' he => ?_)
    (fun y hy => ?_) fun x hx => ?_
  · rw [(hex x (Finset.mem_filter.1 hx).2).choose_spec, ← himg]
    exact mem_image_of_mem pr (Finset.mem_filter.1 hx).2
  · have h1 := (hex x (Finset.mem_filter.1 hx).2).choose_spec
    have h2 := (hex x' (Finset.mem_filter.1 hx').2).choose_spec
    rw [he, h2] at h1
    have hb : ∀ {z : Fin nE₀ × Bool}, (endFrame e₀ z).proj.1 ∈ a₀ →
        (endFrame e₀ z).proj.1 ∈ (𝓡∂ 2).boundary S₀ := fun hz => hj.mem_boundary _ (hmem hz)
    have h3 : (endFrame e₀ x').proj.1 = (endFrame e₀ x).proj.1 :=
      hj.eq_of_notMem_wall (congrArg Prod.fst h1)
        fun hA => disjoint_left.1 hj.disjoint_wall_boundary hA
          (hmem (Finset.mem_filter.1 hx').2)
    exact hp₀.2.2.2.2.2.2.1 x x' (hb (Finset.mem_filter.1 hx).2) (hb (Finset.mem_filter.1 hx').2)
      (by rw [h3]) (congrArg Prod.snd h1).symm
  · have hya := (Finset.mem_filter.1 hy).2
    obtain ⟨z, hz, hzy⟩ := himg.symm ▸ hya
    obtain ⟨x, hx⟩ := FramedWeb.exists_endFrame_eq hp₀ hf₀
      ((hj.mem_carrier_of_mem_lifts hU (p := (z, (endFrame e y).proj.2))).2
        (by simpa [Prod.map, hzy] using FramedWeb.endFrame_mem_carrier hf y))
      (hj.mem_boundary z (hzy ▸ ha hya))
    have hxa : (endFrame e₀ x).proj.1 ∈ a₀ := by rw [hx]; exact hz
    refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxa⟩, huniq (ha hya) ?_⟩
    rw [(hex x hxa).choose_spec, hx]
    exact Prod.ext hzy rfl
  · have hxa := (Finset.mem_filter.1 hx).2
    have hy := (hex x hxa).choose_spec
    have hyb : (endFrame e (hex x hxa).choose).proj.1 ∈ (𝓡∂ 2).boundary S := by
      rw [hy]; exact hmem hxa
    have hdir := hp.snd_eq_of_tangentPairMap hp₀ (x := x) (J := Prod.map pr (id : ℝ → ℝ))
      (by rw [← hf₀, ← hf, hU.1])
      (MDifferentiableAt.prodMap' (hj.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      hy.symm hyb
    have hst : s (hex x hxa).choose.1 (hex x hxa).choose.2 = s₀ x.1 x.2 := by
      have h1 : (endFrame e₀ x).proj ∈ U.states (s₀ x.1 x.2) := by
        rw [hs₀]
        exact ⟨hj.mem_boundary _ (hmem hxa), x, rfl, rfl⟩
      rw [hU.2.2.1 _ _ (hmem hxa), hs] at h1
      obtain ⟨-, y, hy', hys⟩ := h1
      rwa [huniq hyb (hy'.trans hy.symm)] at hys
    rw [hst, hdir]

end IsCutMap

end Skein
