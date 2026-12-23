/-
Maps which fix the points over a zone of the collars of a relative link.
-/
import Canon.Lemmas.Skein.Fibred.GermCongr
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.Skein.RelFibred.GeneralPosition

/-!
# Maps which fix the points over a zone

Let `p : W → F` be a map with a section `s` from a three-manifold to a surface with boundary,
and let the framed points be in standard position in half-plane charts `χ i` of the surface.
A parametrised relative link whose rectangles are collared is moved in `W` by diffeomorphisms
which fix every point over a zone of the charts (`Skein.RelFibred.zone`): these leave the
collars alone.  This file collects what such maps preserve.

## Main results

* `Skein.RelFibred.IsCollared.comp_of_fix`, `Skein.RelFibred.IsClean.comp_of_fix`: the image of
  collared rectangles is collared, and the image of a clean link is clean.
* `Skein.IsRelLinkParam.isRelFamily_comp`, `Skein.IsRelFamily.comp_diffeomorph`: the images of a
  parametrised relative link under a smooth family of diffeomorphisms which fix the framed
  points, and the images of a smooth family of such links under one such diffeomorphism, are
  smooth families of parametrised relative links.
* `Skein.RelFibred.isRegularGermOver_zone_comp`: over the zone, the image of a hybrid of thin
  germs under maps which fix the points over the larger zone is regular if the hybrid is.
* `Skein.RelFibred.SameGermsOver.comp_left`: a map carries systems with the same germs to
  systems with the same germs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}

/-! ### Collars and clean links -/

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- The system of the images of the closed germs and the rectangles under a map is the image of
their system. -/
theorem relGerm_comp_left_eq (f : W → W) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    relGerm (fun i q => f (b i q)) (fun j q => f (a j q)) = fun x q => f (relGerm b a x q) :=
  funext fun x => funext fun q => relGerm_comp_left f b a x q

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A collar point of depth at most `δ` lies over the zone of size `δ`. -/
theorem proj_collarBand_mem_zone (hps : ∀ y, p (s y) = y) (i : Fin k) {δ σ t : ℝ}
    (h0 : 0 ≤ σ) (hσ : σ ≤ δ) (ht : |t| ≤ 1) : p (collarBand s (χ i) (σ, t)) ∈ zone χ δ := by
  rw [proj_collarBand hps]
  exact symm_halfPoint_mem_zone i h0 hσ ht

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- The framed points in standard position lie over every zone. -/
theorem IsStandardEnds.proj_mem_zone (hst : IsStandardEnds s ξ χ) (hps : ∀ y, p (s y) = y)
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    p (ξ i t) ∈ zone χ δ := by
  rw [hst.apply_eq i t ht]
  exact proj_collarBand_mem_zone hps i le_rfl hδ (abs_le.2 ht)

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace F] in
/-- An injective map which fixes the points over a set fixes every point whose image lies over
the set. -/
theorem eq_of_proj_mem {Θ : W → W} (hΘ : Function.Injective Θ) {Q : Set F}
    (hfix : ∀ y, p y ∈ Q → Θ y = y) {y : W} (hy : p (Θ y) ∈ Q) : Θ y = y :=
  hΘ (hfix _ hy) ▸ hfix _ hy

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Rectangles collared of size `δ₀` stay collared of every smaller size `δ` under a map which
fixes the points over the zone of size `δ`. -/
theorem IsCollared.comp_of_fix (hps : ∀ y, p (s y) = y) {δ₀ δ : ℝ} {a : Fin m → ℝ × ℝ → W}
    (hcol : IsCollared s χ δ₀ a) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) {Θ : W → W}
    (hfix : ∀ y, p y ∈ zone χ δ → Θ y = y) : IsCollared s χ δ fun j q => Θ (a j q) := by
  obtain ⟨-, h1, hj⟩ := hcol
  refine ⟨hδ, by linarith, fun j => ?_⟩
  obtain ⟨i, i', hii⟩ := hj j
  refine ⟨i, i', fun σ hσ t ht => ?_⟩
  obtain ⟨e1, e2⟩ := hii σ ⟨hσ.1, hσ.2.trans hδ₀⟩ t ht
  constructor
  · change Θ (a j (σ, t)) = _
    rw [e1]
    exact hfix _ (proj_collarBand_mem_zone hps i hσ.1 hσ.2 (by rw [abs_neg]; exact abs_le.2 ht))
  · change Θ (a j (1 - σ, t)) = _
    rw [e2]
    exact hfix _ (proj_collarBand_mem_zone hps i' hσ.1 hσ.2 (abs_le.2 ht))

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Rectangles collared of some size are collared of every smaller size. -/
theorem IsCollared.mono {δ₀ δ : ℝ} {a : Fin m → ℝ × ℝ → W} (hcol : IsCollared s χ δ₀ a)
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) : IsCollared s χ δ a :=
  ⟨hδ, by linarith [hcol.2.1], fun j => by
    obtain ⟨i, i', hii⟩ := hcol.2.2 j
    exact ⟨i, i', fun σ hσ t ht => hii σ ⟨hσ.1, hσ.2.trans hδ₀⟩ t ht⟩⟩

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A clean link stays clean under an injective map which fixes the points over the zone. -/
theorem IsClean.comp_of_fix {δ : ℝ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hclean : IsClean p s χ δ b a) {Θ : W → W} (hΘ : Function.Injective Θ)
    (hfix : ∀ y, p y ∈ zone χ δ → Θ y = y) :
    IsClean p s χ δ (fun i q => Θ (b i q)) fun j q => Θ (a j q) := by
  intro x σ hσ hx
  rw [relGerm_comp_left] at hx ⊢
  have e : Θ (relGerm b a x (σ, 0)) = relGerm b a x (σ, 0) := eq_of_proj_mem hΘ hfix hx
  rw [e] at hx ⊢
  exact hclean x σ hσ hx

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace F] in
/-- Systems with the same germs over the whole surface are carried by a map to systems with the
same germs. -/
theorem SameGermsOver.comp_left {N N' : ℕ} {g : Fin N → ℝ × ℝ → W} {per : Fin N → Bool}
    {g' : Fin N' → ℝ × ℝ → W} {per' : Fin N' → Bool} (h : SameGermsOver p univ g per g' per')
    (Θ : W → W) :
    SameGermsOver p univ (fun x q => Θ (g x q)) per (fun x q => Θ (g' x q)) per' := by
  have key : ∀ {N N' : ℕ} {g : Fin N → ℝ × ℝ → W} {per : Fin N → Bool}
      {g' : Fin N' → ℝ × ℝ → W} {per' : Fin N' → Bool}, GermsOver p univ g per g' per' →
      GermsOver p univ (fun x q => Θ (g x q)) per (fun x q => Θ (g' x q)) per' := by
    intro N N' g per g' per' hg x σ hσ _
    obtain ⟨x', σ', hσ', θ, φ, h1, h2, h3, h4, h5, h6, h7⟩ := hg x σ hσ (mem_univ _)
    exact ⟨x', σ', hσ', θ, φ, h1, h2, h3, h4, h5, h6,
      h7.mono fun s hs => hs.mono fun t ht => congrArg Θ ht⟩
  exact ⟨key h.1, key h.2⟩

/-! ### Families of parametrised links from families of diffeomorphisms -/

/-- **The images of a parametrised relative link under a smooth family of diffeomorphisms.**  Let
`G u : W → W` depend smoothly on the real parameter `u` jointly with the point, and for `u` in
`[0, 1]` let `G u` be a diffeomorphism of `W` which fixes the framed points.  Then the images
under the `G u` of a parametrised relative link form a smooth family of parametrised relative
links. -/
theorem _root_.Skein.IsRelLinkParam.isRelFamily_comp [T2Space W] {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a) {G : ℝ → W → W}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => G z.1 z.2)
    (hG' : ∀ u ∈ Icc (0 : ℝ) 1, ∃ D : W ≃ₘ⟮I, I⟯ W, (∀ y, D y = G u y) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, G u (ξ i t) = ξ i t) :
    IsRelFamily I univ ξ (fun u i q => G u (b i q)) fun u j q => G u (a j q) := by
  refine ⟨fun i => ?_, fun j => ?_, fun u hu => ?_⟩
  · exact hG.comp (contDiff_fst.contMDiff.prodMk ((h.1.1 i).comp contDiff_snd.contMDiff))
  · exact hG.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  · obtain ⟨D, hD, hξ⟩ := hG' u hu
    have h' := h.image_diffeomorph D (ξ' := ξ) fun i t ht => by rw [hD]; exact hξ i t ht
    simpa only [hD] using h'

/-- The images of a smooth family of parametrised relative links under a diffeomorphism which
fixes the framed points form a smooth family of parametrised relative links. -/
theorem _root_.Skein.IsRelFamily.comp_diffeomorph [T2Space W] {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (h : IsRelFamily I univ ξ b a) (Θ : W ≃ₘ⟮I, I⟯ W)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t) :
    IsRelFamily I univ ξ (fun u i q => Θ (b u i q)) fun u j q => Θ (a u j q) :=
  ⟨fun i => Θ.contMDiff.comp (h.1 i), fun j => Θ.contMDiff.comp_contMDiffOn (h.2.1 j),
    fun u hu => (h.2.2 u hu).image_diffeomorph Θ hξ⟩

/-! ### Hybrids over the zone -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **Over the zone a family which moves nothing there has the hybrids of the family it comes
from.**  Let `b u`, `a u` be bands and rectangles depending on a time `u`, the rectangles
collared of size `2 * δ` at all times, such that at all times the centre lines of the thin germ
of sizes `δ`, `w` pass over the zone of size `δ` only in the collars.  Let `G v` be injective
maps which fix the points over the zone of size `2 * δ`.  If a hybrid of the thin germs, in
which the time depends on the parameter of the centre line, is regular over the zone of size
`δ`, so is its image under the maps `G v`, with `v` depending on the parameter of the centre
line. -/
theorem isRegularGermOver_zone_comp (hps : ∀ y, p (s y) = y) {δ w : ℝ} (hw : 0 < w)
    (hwδ : w ≤ δ / 4) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ (2 * δ) (a u))
    (hthin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
      ∃ j, x = Fin.natAdd n j ∧
        ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    {G : ℝ → W → W} (hGinj : ∀ v, Function.Injective (G v))
    (hGfix : ∀ v y, p y ∈ zone χ (2 * δ) → G v y = y)
    {τ τ' : Fin (n + m) → ℝ → ℝ} (hτ : ∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1)
    (hreg : IsRegularGermOver o p
      (fun x q => thinGerm δ w (b (τ x q.1)) (a (τ x q.1)) x q) (zone χ δ)) :
    IsRegularGermOver o p
      (fun x q => G (τ' x q.1) (thinGerm δ w (b (τ x q.1)) (a (τ x q.1)) x q)) (zone χ δ) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ : 0 < δ := by linarith [(hcol 0 h01).1]
  have hδ2 : 2 * δ < 1 / 2 := (hcol 0 h01).2.1
  refine hreg.congr_of_eventually fun x σ hx => ?_
  -- the point of the hybrid at the parameter lies over the zone
  have hfix : ∀ y, p y ∈ zone χ δ → G (τ' x σ) y = y := fun y hy =>
    hGfix _ y (zone_mono χ (by linarith) hy)
  have hx' : p (thinGerm δ w (b (τ x σ)) (a (τ x σ)) x (σ, 0)) ∈ zone χ δ := by
    have e := eq_of_proj_mem (hGinj (τ' x σ)) hfix hx
    simp only [e] at hx
    exact hx
  obtain ⟨j, rfl, hd⟩ := hthin _ (hτ x σ) x σ hx'
  -- near the parameter the stadium stays at depth less than `2 * δ` from the same end
  have hcont : Continuous fun q : ℝ × ℝ => (Real.stadium δ w q).1 :=
    (Real.contDiff_stadium hδ (by linarith) hw).continuous.fst
  have hev : ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ),
      (Real.stadium δ w q).1 < 2 * δ ∨ 1 - 2 * δ < (Real.stadium δ w q).1 := by
    rcases hd with hd | hd
    · exact (hcont.continuousAt.eventually_lt continuousAt_const
        (by linarith : (Real.stadium δ w (σ, 0)).1 < 2 * δ)).mono fun q hq => Or.inl hq
    · exact ((continuousAt_const (y := 1 - 2 * δ)).eventually_lt hcont.continuousAt
        (by linarith : 1 - 2 * δ < (Real.stadium δ w (σ, 0)).1)).mono fun q hq => Or.inr hq
  rw [nhds_prod_eq] at hev
  filter_upwards [hev.curry] with σ' hσ'
  filter_upwards [hσ'] with t ht
  -- so the point is a collar point, which lies over the larger zone
  show G (τ' (Fin.natAdd n j) σ') (thinGerm δ w (b (τ (Fin.natAdd n j) σ'))
    (a (τ (Fin.natAdd n j) σ')) (Fin.natAdd n j) (σ', t)) = thinGerm δ w
    (b (τ (Fin.natAdd n j) σ')) (a (τ (Fin.natAdd n j) σ')) (Fin.natAdd n j) (σ', t)
  apply hGfix
  rw [thinGerm_natAdd]
  obtain ⟨i, i', hii⟩ := (hcol _ (hτ (Fin.natAdd n j) σ')).2.2 j
  obtain ⟨hm1, hm2⟩ := Real.stadium_mem hδ (by linarith) hw hwδ (σ', t)
  have ht1 : (Real.stadium δ w (σ', t)).2 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
  rcases ht with ht | ht
  · have e := (hii (Real.stadium δ w (σ', t)).1 ⟨by linarith [hm1.1], ht.le⟩ _ ht1).1
    change p (a _ j ((Real.stadium δ w (σ', t)).1, (Real.stadium δ w (σ', t)).2)) ∈ _
    rw [e]
    exact proj_collarBand_mem_zone hps i (by linarith [hm1.1]) ht.le
      (by rw [abs_neg]; exact abs_le.2 ht1)
  · have e := (hii (1 - (Real.stadium δ w (σ', t)).1) ⟨by linarith [hm1.2], by linarith⟩ _ ht1).2
    rw [sub_sub_cancel] at e
    change p (a _ j ((Real.stadium δ w (σ', t)).1, (Real.stadium δ w (σ', t)).2)) ∈ _
    rw [e]
    exact proj_collarBand_mem_zone hps i' (by linarith [hm1.2]) (by linarith) (abs_le.2 ht1)

end Skein.RelFibred
