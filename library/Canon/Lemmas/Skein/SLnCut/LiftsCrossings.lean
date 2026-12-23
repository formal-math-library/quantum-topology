/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.Cut.WallHeights
import Canon.Lemmas.Skein.SLnCut.LiftsPieces

/-!
# The crossings of a web with lifts

A web with lifts along a cut of a surface at a wall need not be transverse to the wall, but every
drawing of it crosses the wall away from its ends, from side to side, with framing upward vertical
up to multiples of the velocity, and with distinct heights over each component of the wall.

## Main statements

* `Skein.eventually_exists_time_of_mem_image`: near a point passed once, only one piece of
  finitely many curves passes.
* `Skein.IsWebParam.eventually_exists_time`: the same for the circles and edges of a web.
* `Skein.IsWallCut.isCrossingDrawing_of_lifts_nonempty`: the crossings of a web with lifts.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

/-- If finitely many curves on compact sets of times pass the point `p` only once, near `p` their
images consist of the times near that one. -/
theorem eventually_exists_time_of_mem_image {X κ : Type*} [TopologicalSpace X] [T2Space X]
    [Finite κ] {γ : κ → ℝ → X} {D : κ → Set ℝ} (hD : ∀ k, IsCompact (D k))
    (hγ : ∀ k, ContinuousOn (γ k) (D k)) {p : X} {k₀ : κ} {t₀ : ℝ}
    (huniq : ∀ k, ∀ r ∈ D k, γ k r = p → k = k₀ ∧ r = t₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, q ∈ ⋃ k, γ k '' D k → ∃ r ∈ D k₀, |r - t₀| < δ ∧ γ k₀ r = q := by
  classical
  set D' : κ → Set ℝ := fun k => D k ∩ if k = k₀ then {r | δ ≤ |r - t₀|} else univ
  have hD' : ∀ k, IsCompact (D' k) := fun k => by
    refine (hD k).inter_right ?_
    split
    · exact isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    · exact isClosed_univ
  have hK : IsClosed (⋃ k, γ k '' D' k) :=
    isClosed_iUnion_of_finite fun k =>
      ((hD' k).image_of_continuousOn ((hγ k).mono inter_subset_left)).isClosed
  have hp : p ∉ ⋃ k, γ k '' D' k := by
    simp only [mem_iUnion, not_exists]
    rintro k ⟨r, ⟨hr, hr'⟩, hrp⟩
    obtain ⟨rfl, rfl⟩ := huniq k r hr hrp
    rw [if_pos rfl] at hr'
    have hr'' : δ ≤ |r - r| := hr'
    rw [sub_self, abs_zero] at hr''
    linarith
  filter_upwards [hK.isOpen_compl.mem_nhds hp] with q hq hq'
  obtain ⟨k, r, hr, rfl⟩ := mem_iUnion.1 hq'
  by_cases hk : k = k₀
  · subst hk
    refine ⟨r, hr, not_le.1 fun h => hq (mem_iUnion.2 ⟨k, r, ⟨hr, ?_⟩, rfl⟩), rfl⟩
    rw [if_pos rfl]
    exact h
  · refine (hq ?_).elim
    exact mem_iUnion.2 ⟨k, r, ⟨hr, by rw [if_neg hk]; trivial⟩, rfl⟩

section Web

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- The base curves of the circles and edges of a drawing. -/
def drawnCurve (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Fin nC ⊕ Fin nE → ℝ → S × ℝ :=
  Sum.elim (fun i t => (c i t).proj) fun j t => (e j t).proj

/-- The times of the curves of a drawing. -/
def drawnDomain : Fin nC ⊕ Fin nE → Set ℝ :=
  Sum.elim (fun _ => univ) fun _ => Icc 0 1

variable {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Near a point that a web passes away from its ends, at the time `t₀` of one of its curves, the
web consists of the times of this curve near `t₀`. -/
theorem IsWebParam.eventually_exists_time [T2Space S] (h : IsWebParam n c e) {W : FramedWeb I S n}
    (hf : W.frames = webFrames c e) {k₀ : Fin nC ⊕ Fin nE} {t₀ : ℝ}
    (ht₀ : t₀ ∈ drawnDomain k₀) (hend : ∀ x, (endFrame e x).proj ≠ drawnCurve c e k₀ t₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 (drawnCurve c e k₀ t₀), q ∈ W.carrier →
      ∃ r, |r - t₀| < δ ∧ drawnCurve c e k₀ r = q := by
  set D : Fin nC ⊕ Fin nE → Set ℝ :=
    Sum.elim (fun _ => Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) fun _ => Icc 0 1
  have hD : ∀ k, IsCompact (D k) := by rintro (i | j) <;> exact isCompact_Icc
  have hγ : ∀ k, ContinuousOn (drawnCurve c e k) (D k) := by
    rintro (i | j)
    · exact ((h.1 i).1.1.continuousOn).mono (subset_univ _)
    · exact (h.2.1 j).1.1.continuousOn
  have huniq : ∀ k, ∀ r ∈ D k, drawnCurve c e k r = drawnCurve c e k₀ t₀ → k = k₀ ∧ r = t₀ := by
    rintro (i | j) r hr he
    · rcases k₀ with i₀ | j₀
      · obtain ⟨rfl, m, hm⟩ := h.2.2.1 i i₀ r t₀ he
        refine ⟨rfl, ?_⟩
        have h1 : (m : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
          ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have h2 : (m : ℝ) < 1 := by linarith [h1.2]
        have h3 : (-1 : ℝ) < m := by linarith [h1.1]
        have h2' : m < 1 := by exact_mod_cast h2
        have h3' : -1 < m := by exact_mod_cast h3
        obtain rfl : m = 0 := by omega
        simp [hm]
      · exact absurd he (h.2.2.2.1 i j₀ r t₀ ht₀)
    · rcases k₀ with i₀ | j₀
      · exact absurd he.symm (h.2.2.2.1 i₀ j t₀ r hr)
      · rcases h.2.2.2.2.1 j j₀ r hr t₀ ht₀ he with ⟨rfl, rfl⟩ | ⟨-, h0, -⟩
        · exact ⟨rfl, rfl⟩
        · rcases h0 with rfl | rfl
          · exact absurd rfl (hend (j₀, false))
          · exact absurd rfl (hend (j₀, true))
  filter_upwards [eventually_exists_time_of_mem_image hD hγ huniq hδ] with q hq hqW
  obtain ⟨r, -, hr, hrq⟩ := hq (by
    rcases (FramedWeb.mem_carrier_iff_of_frames_eq hf).1 hqW with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
    · have hper : Function.Periodic (fun r => (c i r).proj) 1 := fun r => by
        simp only [(h.1 i).2.1 r]
      obtain ⟨s, hs, hse⟩ := hper.exists_mem_Ico one_pos t (t₀ - 1 / 2)
      exact mem_iUnion.2 ⟨Sum.inl i, s, ⟨hs.1, by linarith [hs.2]⟩, hse.symm⟩
    · exact mem_iUnion.2 ⟨Sum.inr j, t, ht, rfl⟩)
  exact ⟨r, hr, hrq⟩

end Web

namespace IsWallCut

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}

/-- Near a point of the wall both sides of a wall chart are seen, each from a point of the cut
surface over it. -/
theorem exists_sheet (h : IsWallCut o₀ o pr A)
    {ec : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : KRel.IsWallChart o A ec ψ) {z : S} (hz : z ∈ A)
    (hsrc : z ∈ ec.source) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ y, pr y = z ∧ ∀ᶠ y' in 𝓝 y, y' ∉ (𝓡∂ 2).boundary S₀ → 0 < σ * ec (pr y') 0 := by
  have hj := h.isCutMap
  obtain ⟨g, -, hgj⟩ := hj.exists_leftInverse
  set b := ec z with hb
  have hb0 : b 0 = 0 := (hψ.mem_wall_iff z hsrc).1 hz
  obtain ⟨y₁, y₂, -, hy₁, hy₂, ht₁, ht₂⟩ :=
    hj.exists_tendsto_of_wall hψ.isOrientedWallDisc hgj hb0
  have hzb : ec.symm b = z := ec.left_inv hsrc
  have key : ∀ (y : S₀) (τ : ℝ), τ ≠ 0 → pr y = ec.symm b →
      Tendsto (fun b' => g (ec.symm b')) (𝓝[{b' | 0 < τ * b' 0}] b) (𝓝 y) →
      ∀ᶠ y' in 𝓝 y, y' ∉ (𝓡∂ 2).boundary S₀ → 0 < τ * ec (pr y') 0 := by
    intro y τ hτ hy ht
    have hκ : ContinuousOn (fun w => τ * ec w 0) ec.source := continuousOn_const.mul
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn ec.continuousOn)
    obtain ⟨B, hB, hyB, -, hpos | hneg⟩ := hj.exists_isOpen_sign ec.open_source hκ
      (fun w hw h0 => (hψ.mem_wall_iff w hw).2 ((mul_eq_zero.1 h0).resolve_left hτ))
      (y := y) (by rw [hy, hzb]; exact hsrc)
    · filter_upwards [hB.mem_nhds hyB] with y' hy'
      exact hpos y' hy'
    · exfalso
      have hne : (𝓝[{b' : EuclideanSpace ℝ (Fin 2) | 0 < τ * b' 0}] b).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_setOf_pos_mul hτ (by rw [hb0, mul_zero]))
      obtain ⟨b', hb'B, hb'⟩ := ((ht.eventually_mem (hB.mem_nhds hyB)).and
        self_mem_nhdsWithin).exists
      have hbA : ec.symm b' ∉ A := fun hA => by
        rw [(hψ.symm_mem_wall_iff b').1 hA, mul_zero] at hb'
        exact lt_irrefl _ hb'
      have hprg : pr (g (ec.symm b')) = ec.symm b' := by
        obtain ⟨x, hx⟩ := hj.surjective (ec.symm b')
        rw [← hx, hgj x (by rw [hx]; exact hbA)]
      have hnb : g (ec.symm b') ∉ (𝓡∂ 2).boundary S₀ := fun hb1 => by
        rcases (hj.mem_boundary_iff _).1 hb1 with h1 | h1
        · rw [hprg] at h1
          exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
            (hψ.isOrientedWallDisc.isInteriorPoint b') h1
        · exact hbA (hprg ▸ h1)
      have h1 := hneg _ hb'B hnb
      rw [hprg, hψ.apply_symm] at h1
      linarith
  rcases hσ with rfl | rfl
  · exact ⟨y₁, hy₁.trans hzb, key y₁ 1 one_ne_zero hy₁ (by simpa using ht₁)⟩
  · exact ⟨y₂, hy₂.trans hzb, key y₂ (-1) (by norm_num) hy₂ (by simpa using ht₂)⟩

/-- **The crossings of a web with lifts.**  Every drawing of a web with lifts along a cut at a wall
crosses the wall from side to side, away from the ends, with framings upward vertical up to
multiples of the velocities and with distinct heights over each component of the wall. -/
theorem isCrossingDrawing_of_lifts_nonempty [T2Space S₀] [T2Space S] (h : IsWallCut o₀ o pr A)
    {n nC nE : ℕ} {W : FramedWeb (𝓡∂ 2) S n}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hp : IsWebParam n c e) (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hne : (W.lifts pr).Nonempty) : IsCrossingDrawing A c e := by
  have hj := h.isCutMap
  obtain ⟨V, hV⟩ := id hne
  obtain ⟨mC, mE, cV, eV, sV, hpV, hfV, hvV, -⟩ := V.exists_param
  have hdis := Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S₀))
  -- the points over the wall are ends of edges of the lift
  have hendV : ∀ y : S₀ × ℝ, Prod.map pr id y ∈ W.carrier → pr y.1 ∈ A →
      ∃ z, (endFrame eV z).proj = y := fun y hy hA =>
    FramedWeb.exists_endFrame_eq hpV hfV ((hj.mem_carrier_of_mem_lifts hV).2 hy)
      ((hj.mem_boundary_iff _).2 (Or.inr hA))
  have hend : ∀ x, (endFrame e x).proj.1 ∉ A := by
    intro x hA
    have hi : (endFrame e x).proj.1 ∈ (𝓡∂ 2).interior S :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right
        (Set.disjoint_left.1 hj.disjoint_wall_boundary hA)
    obtain ⟨y, hy⟩ := hj.surjective (endFrame e x).proj.1
    have hmem : ((y, (endFrame e x).proj.2) : S₀ × ℝ) ∈ V.vertices := by
      rw [hV.2.1, mem_preimage, hv]
      exact ⟨by show pr y ∈ _; rw [hy]; exact hi, x, Prod.ext hy.symm rfl⟩
    rw [hvV] at hmem
    exact hdis hmem.1 ((hj.mem_boundary_iff _).2 (Or.inr (hy ▸ hA)))
  -- the framing at a crossing
  have hframe : ∀ (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (D : Set ℝ) (t : ℝ),
      (⟨(F t).proj, curveVelocity F D t, (F t).2⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ W.frames →
      (F t).proj.1 ∈ A → ∃ a r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (F t).2
        (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F D t) + (0, r)) := by
    intro F D t hmem hA
    obtain ⟨y, hy⟩ := hj.surjective (F t).proj.1
    have hyp : Prod.map pr id (y, (F t).proj.2) = (F t).proj := Prod.ext hy rfl
    set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (y, (F t).proj.2) with hL
    obtain ⟨v', hv'⟩ : ∃ v', L v' = (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F D t) :=
      (hj.bijective_mfderiv_prodMap (y, (F t).proj.2)).2 _
    obtain ⟨f', hf'⟩ : ∃ f', L f' = (show EuclideanSpace ℝ (Fin 2) × ℝ from (F t).2) :=
      (hj.bijective_mfderiv_prodMap (y, (F t).proj.2)).2 _
    have hm : (⟨(y, (F t).proj.2), v', f'⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)) ∈
        V.frames := by
      rw [hV.1, mem_preimage]
      convert hmem using 1
      exact tangentPair_ext hyp hv' hf'
    have hyb : y ∈ (𝓡∂ 2).boundary S₀ := (hj.mem_boundary_iff y).2 (Or.inr (hy ▸ hA))
    rw [hfV] at hm
    rcases hm with hm | hm <;> obtain ⟨i, r, hr, α, β, γ, hα, hβ, he⟩ := mem_iUnion.1 hm
    · have h1 : (cV i r).proj = (y, (F t).proj.2) := (congrArg Sigma.fst he).symm
      exact absurd hyb (hdis (by simpa [h1] using (hpV.1 i).2.2 r))
    · have h1 : (eV i r).proj = (y, (F t).proj.2) := (congrArg Sigma.fst he).symm
      obtain ⟨b, rfl⟩ : ∃ b, r = endTime b := by
        rcases eq_or_lt_of_le hr.1 with h0 | h0
        · exact ⟨false, h0.symm⟩
        · rcases eq_or_lt_of_le hr.2 with h2 | h2
          · exact ⟨true, h2⟩
          · exact absurd hyb (hdis (by simpa [h1] using (hpV.2.1 i).2 r ⟨h0, h2⟩))
      obtain ⟨ρ, hρ, hρe⟩ := hpV.2.2.2.2.2.1 (i, b) (by
        show (eV i (endTime b)).proj.1 ∈ _
        rw [h1]
        exact hyb)
      have e1 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) v'
          (α • (show EuclideanSpace ℝ (Fin 2) × ℝ from
            curveVelocity (eV i) (Icc 0 1) (endTime b))) :=
        congrArg (fun w : TangentPair _ _ =>
          (show EuclideanSpace ℝ (Fin 2) × ℝ from w.2.1)) he
      have e2 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) f'
          (β • (show EuclideanSpace ℝ (Fin 2) × ℝ from (eV i (endTime b)).2) +
            γ • (show EuclideanSpace ℝ (Fin 2) × ℝ from
              curveVelocity (eV i) (Icc 0 1) (endTime b))) :=
        congrArg (fun w : TangentPair _ _ =>
          (show EuclideanSpace ℝ (Fin 2) × ℝ from w.2.2)) he
      have e3 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (eV i (endTime b)).2 (0, ρ) := hρe
      have key : ∀ (u v f w : EuclideanSpace ℝ (Fin 2) × ℝ), v = α • u → w = (0, ρ) →
          f = β • w + γ • u → f = (γ / α) • v + (0, β * ρ) := by
        rintro u _ _ _ rfl rfl rfl
        rw [smul_smul, div_mul_cancel₀ _ hα.ne', Prod.smul_mk, smul_zero, smul_eq_mul, add_comm]
      refine ⟨γ / α, β * ρ, mul_pos hβ hρ, ?_⟩
      have h4 := congrArg L (key _ _ _ _ e1 e3 e2)
      rw [map_add, map_smul, hv', hf'] at h4
      exact h4.trans (congrArg (_ + ·) (hj.mfderiv_prodMap_vertical _ _))
  -- the sides
  have hside : ∀ (k : Fin nC ⊕ Fin nE) (t : ℝ), drawnDomain k ∈ 𝓝 t →
      (drawnCurve c e k t).1 ∈ A → IsCrossingAtB A (fun r => (drawnCurve c e k r).1) t := by
    intro k t hD hA
    have hγc : ContinuousOn (drawnCurve c e k) (drawnDomain k) := by
      rcases k with i | j
      · exact (hp.1 i).1.1.continuousOn
      · exact (hp.2.1 j).1.1.continuousOn
    have hγmem : ∀ᶠ r in 𝓝 t, drawnCurve c e k r ∈ W.carrier := by
      filter_upwards [hD] with r hr
      rcases k with i | j
      · exact (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inl ⟨i, r, rfl⟩)
      · exact (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inr ⟨j, r, hr, rfl⟩)
    have hne' : ∀ x, (endFrame e x).proj ≠ drawnCurve c e k t := fun x hx =>
      hend x (by rw [hx]; exact hA)
    obtain ⟨ec, ψ, hψ, hsrc⟩ :=
      h.isWallCurve.exists_isWallChart (by simp) o (drawnCurve c e k t).1 hA
    set φ : S → ℝ := fun w => ec w 0 with hφdef
    have hφ : ContinuousOn φ ec.source :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn ec.continuousOn
    have hAU : A ∩ ec.source = {w ∈ ec.source | φ w = 0} := by
      ext w
      exact ⟨fun ⟨hw, hw'⟩ => ⟨hw', (hψ.mem_wall_iff w hw').1 hw⟩,
        fun ⟨hw', hw⟩ => ⟨(hψ.mem_wall_iff w hw').2 hw, hw'⟩⟩
    have hct : ContinuousAt (drawnCurve c e k) t := hγc.continuousAt hD
    -- nearby times are off the wall
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ r, |r - t| < ε →
        (drawnCurve c e k r).1 ∈ ec.source ∧ r ∈ drawnDomain k ∧
          (r ≠ t → (drawnCurve c e k r).1 ∉ A) := by
      have hfin : (W.crossings A \ {drawnCurve c e k t}).Finite := (hj.finite_crossings hne).sdiff
      have h1 : ∀ᶠ r in 𝓝 t, drawnCurve c e k r ∉ (W.crossings A) \ {drawnCurve c e k t} :=
        hct.eventually_mem (hfin.isClosed.isOpen_compl.mem_nhds
          fun hmem => hmem.2 rfl)
      have h2 : ∀ᶠ r in 𝓝 t, (drawnCurve c e k r).1 ∈ ec.source :=
        (continuous_fst.continuousAt.comp hct).eventually_mem (ec.open_source.mem_nhds hsrc)
      have h3 : ∀ᶠ r in 𝓝 t, |r - t| < 1 / 2 := by
        filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
        simpa [Real.dist_eq] using hr
      obtain ⟨ε, hε, hεs⟩ :=
        Metric.eventually_nhds_iff.1 (h1.and (h2.and (hγmem.and ((show ∀ᶠ r in 𝓝 t,
          r ∈ drawnDomain k from hD).and h3))))
      refine ⟨ε, hε, fun r hr => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5⟩ := hεs (y := r) (by rwa [Real.dist_eq])
      refine ⟨g2, g4, fun hrt hrA => g1 ⟨⟨g3, hrA⟩, fun he => hrt ?_⟩⟩
      have he' : drawnCurve c e k r = drawnCurve c e k t := he
      rcases k with i | j
      · obtain ⟨-, m, hm⟩ := hp.2.2.1 i i r t he'
        obtain ⟨g6, g7⟩ := abs_lt.1 g5
        have h2' : (m : ℝ) < 1 := by linarith
        have h3' : (-1 : ℝ) < m := by linarith
        have h2'' : m < 1 := by exact_mod_cast h2'
        have h3'' : -1 < m := by exact_mod_cast h3'
        obtain rfl : m = 0 := by omega
        simp [hm]
      · have ht : t ∈ drawnDomain (Sum.inr (α := Fin nC) j) := mem_of_mem_nhds hD
        rcases hp.2.2.2.2.1 j j r g4 t ht he' with ⟨-, hrt'⟩ | ⟨-, h0, -⟩
        · exact hrt'
        · rcases h0 with rfl | rfl
          · exact absurd rfl (hne' (j, false))
          · exact absurd rfl (hne' (j, true))
    -- on each side of the time the sign is constant
    have hconst : ∀ (s : Set ℝ), IsPreconnected s → (∀ r ∈ s, |r - t| < ε ∧ r ≠ t) →
        (∀ r ∈ s, 0 < φ (drawnCurve c e k r).1) ∨ ∀ r ∈ s, φ (drawnCurve c e k r).1 < 0 := by
      intro s hs hsub
      have hcont : ContinuousOn (fun r => φ (drawnCurve c e k r).1) s :=
        hφ.comp (continuous_fst.comp_continuousOn (hγc.mono fun r hr => (hεs r (hsub r hr).1).2.1))
          fun r hr => (hεs r (hsub r hr).1).1
      have h0 : ∀ r ∈ s, φ (drawnCurve c e k r).1 ≠ 0 := fun r hr h0 =>
        (hεs r (hsub r hr).1).2.2 (hsub r hr).2
          ((hψ.mem_wall_iff _ (hεs r (hsub r hr).1).1).2 h0)
      by_contra hcon
      rw [not_or] at hcon
      push Not at hcon
      obtain ⟨⟨r₁, hr₁, h1⟩, r₂, hr₂, h2⟩ := hcon
      obtain ⟨r, hr, hr0⟩ := hs.intermediate_value hr₁ hr₂ hcont ⟨h1, h2⟩
      exact h0 r hr hr0
    -- both signs occur
    have hboth : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∃ r, |r - t| < ε ∧ r ≠ t ∧ 0 < σ * φ (drawnCurve c e k r).1 := by
      intro σ hσ
      obtain ⟨y, hy, hys⟩ := h.exists_sheet hψ hA hsrc hσ
      have hyp : Prod.map pr id (y, (drawnCurve c e k t).2) = drawnCurve c e k t :=
        Prod.ext hy rfl
      obtain ⟨⟨j', b⟩, hz⟩ := hendV (y, (drawnCurve c e k t).2)
        (by rw [hyp]; exact hγmem.self_of_nhds) (by show pr y ∈ A; rw [hy]; exact hA)
      have hb : endTime b ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc b
      have := mem_closure_iff_nhdsWithin_neBot.1 (show endTime b ∈ closure (Ioo (0 : ℝ) 1) by
        rwa [closure_Ioo zero_ne_one])
      have hce : Tendsto (fun r => (eV j' r).proj) (𝓝[Ioo 0 1] endTime b)
          (𝓝 (y, (drawnCurve c e k t).2)) := by
        have h1 : Tendsto (fun r => (eV j' r).proj) (𝓝[Icc 0 1] endTime b)
            (𝓝 (eV j' (endTime b)).proj) := (hpV.2.1 j').1.1.continuousOn _ hb
        rw [← hz]
        exact h1.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      have hmapc : ContinuousAt (Prod.map pr (id : ℝ → ℝ)) (y, (drawnCurve c e k t).2) :=
        hj.contMDiff_prodMap.continuous.continuousAt
      have htime := hp.eventually_exists_time hf (k₀ := k) (mem_of_mem_nhds hD) hne' hε
      rw [← hyp] at htime
      obtain ⟨r', hr'i, hr't, hr's⟩ := ((show ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] endTime b, r ∈ Ioo (0 : ℝ) 1
        from self_mem_nhdsWithin).and
        ((hce.eventually (hmapc.tendsto.eventually htime)).and
          (((continuous_fst.tendsto _).comp hce).eventually hys))).exists
      have hnb : (eV j' r').proj.1 ∉ (𝓡∂ 2).boundary S₀ := hdis ((hpV.2.1 j').2 r' hr'i)
      obtain ⟨r, hr, hrq⟩ := hr't ((hj.mem_carrier_of_mem_lifts hV).1
        ((FramedWeb.mem_carrier_iff_of_frames_eq hfV).2
          (Or.inr ⟨j', r', Ioo_subset_Icc_self hr'i, rfl⟩)))
      have hval : 0 < σ * φ (drawnCurve c e k r).1 := by
        rw [hrq]
        exact hr's hnb
      refine ⟨r, hr, fun hrt => ?_, hval⟩
      rw [hrt, show φ (drawnCurve c e k t).1 = 0 from (hψ.mem_wall_iff _ hsrc).1 hA,
        mul_zero] at hval
      exact lt_irrefl _ hval
    have hL := hconst (Ioo (t - ε) t) isPreconnected_Ioo
      fun r hr => ⟨abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩, hr.2.ne⟩
    have hR := hconst (Ioo t (t + ε)) isPreconnected_Ioo
      fun r hr => ⟨abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩, hr.1.ne'⟩
    have hnot : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (∀ r ∈ Ioo (t - ε) t, σ * φ (drawnCurve c e k r).1 < 0) →
        (∀ r ∈ Ioo t (t + ε), σ * φ (drawnCurve c e k r).1 < 0) → False := by
      intro σ hσ h1 h2
      obtain ⟨r, hr, hrt, hpos⟩ := hboth σ hσ
      obtain ⟨g1, g2⟩ := abs_lt.1 hr
      rcases lt_or_gt_of_ne hrt with hlt | hlt
      · exact lt_irrefl _ (hpos.trans (h1 r ⟨by linarith, hlt⟩))
      · exact lt_irrefl _ (hpos.trans (h2 r ⟨hlt, by linarith⟩))
    refine ⟨ec.source, ec.open_source.mem_nhds hsrc, φ, hφ, hAU, ?_⟩
    have hnR : Ioo t (t + ε) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (by linarith)
    have hnL : Ioo (t - ε) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
    rcases hR with hR | hR <;> rcases hL with hL | hL
    · exact absurd (hnot (-1) (Or.inr rfl) (fun r hr => by linarith [hL r hr])
        (fun r hr => by linarith [hR r hr])) not_false
    · exact Or.inl ⟨eventually_of_mem hnL hL, eventually_of_mem hnR hR⟩
    · exact Or.inr ⟨eventually_of_mem hnL hL, eventually_of_mem hnR hR⟩
    · exact absurd (hnot 1 (Or.inl rfl) (fun r hr => by linarith [hL r hr])
        (fun r hr => by linarith [hR r hr])) not_false
  refine ⟨hend, fun i t hA => ⟨hside (Sum.inl i) t univ_mem hA, ?_⟩, fun j t ht hA =>
    ⟨hside (Sum.inr j) t (Icc_mem_nhds ht.1 ht.2) hA, ?_⟩, ?_⟩
  · refine hframe (c i) univ t ?_ hA
    rw [hf]
    exact Or.inl (mem_iUnion.2 ⟨i, t, mem_univ t, 1, 1, 0, one_pos, one_pos,
      tangentPair_ext rfl (one_smul ℝ _).symm (by simp; rfl)⟩)
  · refine hframe (e j) (Icc 0 1) t ?_ hA
    rw [hf]
    exact Or.inr (mem_iUnion.2 ⟨j, t, Ioo_subset_Icc_self ht, 1, 1, 0, one_pos, one_pos,
      tangentPair_ext rfl (one_smul ℝ _).symm (by simp; rfl)⟩)
  · intro p hpm q hqm hpA hqA hcc hh
    rw [← hf] at hpm hqm
    obtain ⟨yp, hyp⟩ := hj.surjective p.1
    obtain ⟨yq, hyqC, hyq⟩ : q.1 ∈ pr '' connectedComponentIn ((𝓡∂ 2).boundary S₀) yp := by
      rw [h.image_connectedComponentIn_boundary_eq (hyp ▸ hpA), hyp, hcc]
      exact mem_connectedComponentIn hqA
    have hpe : Prod.map pr id (yp, p.2) = p := Prod.ext hyp rfl
    have hqe : Prod.map pr id (yq, q.2) = q := Prod.ext hyq rfl
    obtain ⟨z, hz⟩ := hendV (yp, p.2) (by rw [hpe]; exact hpm) (by show pr yp ∈ A; rwa [hyp])
    obtain ⟨z', hz'⟩ := hendV (yq, q.2) (by rw [hqe]; exact hqm) (by show pr yq ∈ A; rwa [hyq])
    have hzb : yp ∈ (𝓡∂ 2).boundary S₀ := (hj.mem_boundary_iff yp).2 (Or.inr (hyp ▸ hpA))
    have hzb' : yq ∈ (𝓡∂ 2).boundary S₀ := (hj.mem_boundary_iff yq).2 (Or.inr (hyq ▸ hqA))
    obtain rfl := hpV.2.2.2.2.2.2.1 z z' (by rw [hz]; exact hzb) (by rw [hz']; exact hzb')
      (by rw [hz, hz']; exact connectedComponentIn_eq hyqC) (by rw [hz, hz']; exact hh)
    rw [← hpe, ← hqe, ← hz, ← hz']

end IsWallCut

end Skein
