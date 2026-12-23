/-
A collared framing of a multicurve in the section is joined to one with a regular germ.
-/
import Canon.Lemmas.Skein.RelFibred.TurnRect
import Canon.Lemmas.Skein.RelFibred.SectionShadow
import Canon.Lemmas.Skein.Relative.GermTubeCollar
import Canon.Lemmas.Skein.Relative.TaperCollar
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# Turning a collared framing into a regular one

Let `p : W → F` be a smoothly fibred map with a smooth section `s` from an oriented
three-manifold onto a surface with boundary, and let `b`, `a` parametrise a relative framed
link with ends in standard position and collars of size `δ₀`, whose centre lines lie in the
section.  The shadows of the centre lines are then regular, but the bands may be vertical
along whole pieces of their centre lines, so the half twists of the bands cannot be counted.

`Skein.RelFibred.exists_isRelFamily_isRegularGermOn` joins the link, by a family of relative
framed links all of which are collared of size `δ₀ / 4`, to a parametrised relative framed link
with the same centre lines whose germ is regular: the zeros of its twist function are simple.
The closed bands are turned about their centre lines as closed band germs
(`Skein.Fibred.exists_isGermFamily_isRegularGerm`); the rectangles are turned away from their
collars (`Skein.RelFibred.exists_turn_rect`); and the family of germs obtained is made a
family of relative framed links with fixed collars
(`Skein.exists_isRelFamily_of_germ_family_of_collar`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ₀ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **A collared framing of a multicurve in the section is joined to a regular one.**  Let
`b`, `a` parametrise a relative framed link with ends in standard position and collars of size
`δ₀`, whose centre lines lie in the section of a smoothly fibred map with a smooth section.
Then there is a family of relative framed links, all collared of size `δ₀ / 4`, which starts at
`(b, a)` and ends at a parametrised relative framed link with the same centre lines whose germ
is regular: the shadows of the centre lines are regular and the zeros of the twist function are
simple, in every fibre chart. -/
theorem exists_isRelFamily_isRegularGermOn (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (hsec : ∀ x ∈ relCoreSet b a, s (p x) = x) :
    ∃ (b' : ℝ → Fin n → ℝ × ℝ → W) (a' : ℝ → Fin m → ℝ × ℝ → W),
      IsRelFamily I univ ξ b' a' ∧ (∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ (δ₀ / 4) (a' u)) ∧
      b' 0 = b ∧ a' 0 = a ∧ (∀ i θ, b' 1 i (θ, 0) = b i (θ, 0)) ∧
      (∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a' 1 j (σ, 0) = a j (σ, 0)) ∧
      IsRegularGermOn o p (relGerm (b' 1) (a' 1)) (relPer n m) := by
  have hba : IsRelBandGerm I s χ δ₀ b a := h.isRelBandGerm hst hcol
  have hδ₀ : 0 < δ₀ := hcol.1
  have hδ₀' : δ₀ < 1 / 2 := hcol.2.1
  have hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ :=
    hba.isRegularOverOn_of_section hps hst hsec
  -- the closed bands are turned as closed band germs
  have hcs : ∀ i t, b i (t, 0) = s (p (b i (t, 0))) := fun i t =>
    (hsec _ (Or.inl ⟨i, t, rfl⟩)).symm
  have hregb : IsRegularOver o p (fun i s => b i (s, 0)) univ :=
    (isRegularOver_of_zeroSection hps o (isCoreSystem_of_isBandFamily h.1) hcs).1
  obtain ⟨G, hGfam, hG0, hGreg, hGcore⟩ :=
    exists_isGermFamily_isRegularGerm hp.1 h.1.isBandGerm hregb
  -- the rectangles are turned away from their collars
  choose ε₀ hε₀ hturn using fun j => exists_turn_rect hp hps hst h hcol hreg j
  obtain ⟨ε₁, hε₁, hε₁le, hε₁one⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ (∀ j, ε₁ ≤ ε₀ j) ∧ ε₁ ≤ 1 := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun j => isEmptyElim j, le_rfl⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ε₀
      exact ⟨min (ε₀ j₀) 1, lt_min (hε₀ j₀) one_pos, fun j => (min_le_left _ _).trans (hj₀ j),
        min_le_right _ _⟩
  obtain ⟨w₁, ht₁, hw₁one, hw₁mid⟩ := exists_isTaper_collar (c := 1) one_pos le_rfl hε₁ hε₁one
    (a₁ := δ₀ / 2) (a₂ := 5 * δ₀ / 8) (by positivity) (by linarith)
  choose A hAsm hAoff hA0 hAcore hAimm hAtw using fun j =>
    hturn j ε₁ ⟨hε₁, hε₁le j⟩ w₁ ht₁ fun σ hσ => hw₁mid σ hσ.1 hσ.2
  -- on the centre lines and on the collars of size `δ₀ / 2` the rectangles do not move
  have hAnear : ∀ u j, ∀ q ∈ rectNear (δ₀ / 2) 0, A j u q = a j q := by
    intro u j q hq
    rcases hq.2 with h0 | hc
    · have hq2 : q.2 = 0 := abs_nonpos_iff.1 h0
      obtain ⟨σ, t⟩ := q
      simp only at hq2
      subst hq2
      exact hAcore j u σ hq.1.1
    · have hnot : q.1 ∉ Ioo (3 * δ₀ / 4) (1 - 3 * δ₀ / 4) := fun hc' => by
        rcases hc with h1 | h1
        · linarith [hc'.1]
        · linarith [hc'.2]
      rw [hAoff j u q hq.1 hnot, hw₁one q.1 hc, one_mul]
  have hAcol : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ₀ / 2 ∨ 1 - δ₀ / 2 ≤ σ →
      ∀ t ∈ Icc (-1 : ℝ) 1, A j u (σ, t) = a j (σ, t) := fun u _ j σ hσ hc t ht =>
    hAnear u j (σ, t) ⟨⟨hσ, ht⟩, Or.inr hc⟩
  -- the turned closed bands and rectangles form a family of germs of relative framed links
  have hg : ∀ u ∈ Icc (0 : ℝ) 1,
      IsRelLinkParamOn I univ ξ (δ₀ / 2) 0 (G u) fun j => A j u := by
    intro u hu
    have hGu : IsBandGerm I (G u) := hGfam.2 u hu
    have h1 : IsRelLinkParamOn I univ ξ (δ₀ / 2) 1 b a := h.isRelLinkParamOn (δ₀ / 2)
    have ht0 : ∀ t : ℝ, |t| ≤ 0 → t = 0 := fun t ht => abs_nonpos_iff.1 ht
    have hmono : ∀ q ∈ rectNear (δ₀ / 2) 0, q ∈ rectNear (δ₀ / 2) 1 := fun q hq =>
      rectNear_mono _ zero_le_one hq
    refine ⟨hGu.1, hGu.2.1, fun i s t ht => ?_, fun i i' s t s' t' ht ht' heq => ?_,
      fun i s t ht => ?_, fun j => ?_, fun j q hq => ?_, fun j j' q hq q' hq' heq => ?_,
      fun i j s t ht q hq => ?_, fun j q hq => ?_, fun j => ?_, fun i => ?_⟩
    · rw [ht0 t ht]
      exact hGu.2.2.1 i s
    · rw [ht0 t ht, ht0 t' ht'] at heq ⊢
      obtain ⟨hi, hz⟩ := hGu.2.2.2.1 i i' s s' heq
      exact ⟨hi, rfl, hz⟩
    · rw [ht0 t ht, interior_univ]
      exact ⟨mem_univ _, hGu.2.2.2.2 i s⟩
    · exact (hAsm j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq⟩
    · refine hAimm j u q hq.1 ?_
      rcases hq.2 with h0 | hc | hc
      · exact Or.inl (ht0 _ h0)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · rw [hAnear u j q hq, hAnear u j' q' hq'] at heq
      exact h1.arc_injective j j' q (hmono q hq) q' (hmono q' hq') heq
    · rw [ht0 t ht, hGcore u i s, hAnear u j q hq]
      exact h1.band_ne_arc i j s 0 (by simp) q (hmono q hq)
    · rw [hAnear u j q hq]
      exact h1.arc_mem j q (hmono q hq)
    · obtain ⟨i, i', hends⟩ := h1.ends j
      refine ⟨i, i', fun t ht => ?_⟩
      rw [hAnear u j (0, t) ⟨⟨⟨le_rfl, zero_le_one⟩, ht⟩, Or.inr (Or.inl (by positivity))⟩,
        hAnear u j (1, t) ⟨⟨⟨zero_le_one, le_rfl⟩, ht⟩, Or.inr (Or.inr (by linarith))⟩]
      exact hends t ht
    · obtain ⟨j, hj⟩ := h1.surjective i
      have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      refine ⟨j, ?_⟩
      rw [hAnear u j (0, 0) ⟨⟨⟨le_rfl, zero_le_one⟩, h00⟩, Or.inl (by simp)⟩,
        hAnear u j (1, 0) ⟨⟨⟨zero_le_one, le_rfl⟩, h00⟩, Or.inl (by simp)⟩]
      exact hj
  -- the family of germs becomes a family of relative framed links with fixed collars
  obtain ⟨c, w, b', a', hc, hw, hwpos, hfam, hb'0, ha'0, hb'1, ha'1, hcollar⟩ :=
    exists_isRelFamily_of_germ_family_of_collar (b := G) (a := fun u j => A j u) hGfam.1 hAsm
      (by positivity : 0 < δ₀ / 2) hg h ht₁ hw₁one hG0 hA0 hAcol
  have hcollared : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ (δ₀ / 4) (a' u) := by
    intro u hu
    refine ⟨by positivity, by linarith, fun j => ?_⟩
    obtain ⟨i, i', hii⟩ := hcol.2.2 j
    refine ⟨i, i', fun σ hσ t ht => ?_⟩
    rw [hcollar u hu j σ ⟨hσ.1, by linarith [hσ.2]⟩ (Or.inl (by linarith [hσ.2])) t ht,
      hcollar u hu j (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
        (Or.inr (by linarith [hσ.2])) t ht]
    exact hii σ ⟨hσ.1, by linarith [hσ.2]⟩ t ht
  have hb'core : ∀ i θ, b' 1 i (θ, 0) = b i (θ, 0) := fun i θ => by
    rw [hb'1 i (θ, 0), mul_zero, hGcore]
  have ha'core : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a' 1 j (σ, 0) = a j (σ, 0) := fun j σ hσ => by
    rw [ha'1 j (σ, 0) ⟨hσ, by norm_num, by norm_num⟩, mul_zero, hAcore j 1 σ hσ]
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hba' : IsRelBandGerm I s χ (δ₀ / 4) (b' 1) (a' 1) :=
    (hfam.2.2 1 h1mem).isRelBandGerm hst (hcollared 1 h1mem)
  have hsec' : ∀ x ∈ relCoreSet (b' 1) (a' 1), s (p x) = x := by
    rintro x (⟨i, θ, rfl⟩ | ⟨j, σ, hσ0, hσ1, rfl⟩)
    · rw [hb'core]
      exact hsec _ (Or.inl ⟨i, θ, rfl⟩)
    · rw [ha'core j σ ⟨hσ0, hσ1⟩]
      exact hsec _ (Or.inr ⟨j, σ, hσ0, hσ1, rfl⟩)
  refine ⟨b', a', hfam, hcollared, hb'0, ha'0, hb'core, ha'core,
    hba'.isRegularOverOn_of_section hps hst hsec', fun e ψ hch x σ hσ hsrc h0 => ?_⟩
  induction x using Fin.addCases with
  | left i =>
    -- a closed band: the regular germ `G 1` of width `c`
    have hev : ∀ᶠ s' in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ),
        relGerm (b' 1) (a' 1) (Fin.castAdd m i) (s', t) = G 1 i (s', (fun _ : ℝ => c) s' * t) :=
      Eventually.of_forall fun s' => Eventually.of_forall fun t => by
        rw [relGerm_castAdd]
        exact hb'1 i (s', t)
    rw [twistDet_eq_mul_of_eventually_eq_narrow (g' := G 1) (x' := i) (w := fun _ => c)
      hev] at h0
    have hT0 : twistDet p e (G 1) i σ = 0 := (mul_eq_zero.1 h0).resolve_left hc.ne'
    rw [deriv_twistDet_eq_mul_of_eventually_eq_narrow (g' := G 1) (x' := i) (w := fun _ => c)
      (differentiableAt_const c) hc.ne' hev hT0]
    refine mul_ne_zero hc.ne' (hGreg.2.2 e ψ hch i σ ?_ hT0)
    have hpt : relGerm (b' 1) (a' 1) (Fin.castAdd m i) (σ, 0) = G 1 i (σ, 0) := by
      rw [relGerm_castAdd, hb'1 i (σ, 0), mul_zero]
    rw [← hpt]
    exact hsrc
  | right j =>
    -- a rectangle: the turned rectangle `A j 1` narrowed by `w`
    have hσI : σ ∈ Icc (0 : ℝ) 1 := by
      rwa [window_eq_Icc (relPer_natAdd j)] at hσ
    have hσo : σ ∈ Ioo (0 : ℝ) 1 := by
      rcases window_mem_nhds_iff.1
        (hba'.window_mem_nhds_of_mem_source hps hst hch hσ hsrc) with h1 | h1
      · rw [relPer_natAdd] at h1
        exact absurd h1 (by simp)
      · exact h1
    have hev : ∀ᶠ s' in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ),
        relGerm (b' 1) (a' 1) (Fin.natAdd n j) (s', t) =
          (fun _ : Fin 1 => A j 1) 0 (s', w s' * t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hσo] with s' hs'
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with t ht
      rw [relGerm_natAdd]
      exact ha'1 j (s', t) ⟨Ioo_subset_Icc_self hs', ht⟩
    rw [twistDet_eq_mul_of_eventually_eq_narrow (g' := fun _ : Fin 1 => A j 1) (x' := 0)
      (w := w) hev] at h0
    have hwσ : w σ ≠ 0 := (hwpos σ hσI).ne'
    have hT0 : twistDet p e (fun _ : Fin 1 => A j 1) 0 σ = 0 :=
      (mul_eq_zero.1 h0).resolve_left hwσ
    rw [deriv_twistDet_eq_mul_of_eventually_eq_narrow (g' := fun _ : Fin 1 => A j 1) (x' := 0)
      (w := w) (hw.differentiable (by simp) σ) hwσ hev hT0]
    refine mul_ne_zero hwσ (hAtw j e ψ hch σ hσI ?_ hT0)
    have hpt : relGerm (b' 1) (a' 1) (Fin.natAdd n j) (σ, 0) = a j (σ, 0) := by
      rw [relGerm_natAdd, ha'core j σ hσI]
    rw [← hpt]
    exact hsrc

end Skein.RelFibred
