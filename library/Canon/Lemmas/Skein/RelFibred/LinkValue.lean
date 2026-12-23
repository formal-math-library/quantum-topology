/-
The value of a relative framed link of a fibred three-manifold with a section.
-/
import Canon.Lemmas.Skein.RelFibred.Invariance
import Canon.Lemmas.Skein.RelFibred.Junction
import Canon.Lemmas.Skein.RelFibred.LinkGerm
import Canon.Lemmas.Skein.RelFibred.SameGermsRel
import Canon.Lemmas.Skein.RelFibred.ShadowUnique
import Canon.Lemmas.Skein.RelFibred.ThinBack
import Canon.Lemmas.Skein.RelFibred.ZoneFix

/-!
# The value of a relative framed link

Let `p : W → F` be a smoothly fibred map with a section `s` from an oriented three-manifold to a
surface with boundary, and let the framed points be in standard position in half-plane charts
`χ i` of the surface.  A regular relative band germ has a value in the module of link diagrams
of the marked surface (`Skein.RelFibred.IsValueOn`).  This file extends the value to all
relative framed links which have a parametrisation with collared rectangles.

A collared parametrised link is put in general position by the end of a smooth family of
diffeomorphisms of `W` which fix the points over a zone of the charts; the position is good when
the thin germ of the image, in which every rectangle is replaced by a closed loop inside it, is
a regular band germ.  For all small sizes of the zone and of the loops the value read in such a
position is the same: two positions are joined by families of diffeomorphisms which fix the
points over the zone, along which the value is constant.  The value so obtained is constant
along smooth families of collared parametrised links, and two collared parametrisations of one
relative link have the same value, since they are joined, up to the order and the directions
of the bands, by such a family.

## Main definitions

* `Skein.RelFibred.IsParamValue`: the value of a parametrised relative link with collared
  rectangles.
* `Skein.RelFibred.IsRelLinkValue`: the value of a relative link.

## Main results

* `Skein.RelFibred.exists_isParamValue`: a collared parametrised relative link has a value.
* `Skein.IsRelFamily.isParamValue_eq`: the value is constant along a smooth family of collared
  parametrised relative links.
* `Skein.RelFibred.isParamValue_eq_of_sameGermsOver`, `Skein.RelFibred.isParamValue_eq_of_eq`:
  the value depends only on the germs of the bands along their centre lines, and two collared
  parametrisations of one relative link have the same value.
* `Skein.RelFibred.exists_isRelLinkValue`, `Skein.IsRelFamily.isRelLinkValue_eq`: a relative
  link with a collared parametrisation has a value, and the value is constant along smooth
  families of collared parametrised links.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space W] [T2Space F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-! ### Positions with a regular thin germ -/

section Position

/-- **A collared clean parametrised link with a regular thin germ has a value.**  Let the
rectangles of a parametrised relative link be collared of size `δ`, let the link be clean over
the zone of size `δ`, and let its thin germ of sizes `δ`, `w` be regular.  Then the link is a
regular relative band germ, and it has a value. -/
theorem exists_isValueOn_of_isRegularGerm_thinGerm (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a) {δ w : ℝ}
    (hcol : IsCollared s χ δ a) (hw : 0 < w) (hclean : IsClean p s χ δ b a)
    (hreg : IsRegularGerm o p (thinGerm δ w b a)) (R : Type*) [CommRing R] (A : Rˣ)
    (T : Set F → Prop) :
    IsRelBandGerm I s χ δ b a ∧ IsRegularGermOn o p (relGerm b a) (relPer n m) ∧
      ∃ x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
        IsValueOn R A T o p (relGerm b a) (relPer n m) x := by
  have hba : IsRelBandGerm I s χ δ b a := h.isRelBandGerm hst hcol
  have hregOn : IsRegularGermOn o p (relGerm b a) (relPer n m) :=
    isRegularGermOn_of_isRegularGerm_thinGerm hp hps hst hw hba hclean hreg
  exact ⟨hba, hregOn, hregOn.exists_isValueOn hp hps hst hba hclean R A T⟩

/-- **The image of a collared clean link under a diffeomorphism which fixes the points over the
zone.**  Let the rectangles of a parametrised relative link be collared of size at least
`2 * δ`, let the link be clean over the zone of size `δ`, and let `Θ` be a diffeomorphism which
fixes the points over the zone of size `2 * δ` and carries the thin germ of sizes `δ`, `w` to a
regular band germ.  Then the image of the link is a parametrised relative link which is a
regular relative band germ with collars of size `δ`, and it has a value. -/
theorem exists_isValueOn_comp (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I univ ξ b a) {δ₀ δ w : ℝ} (hcol : IsCollared s χ δ₀ a) (hδ : 0 < δ)
    (hδ₀ : 2 * δ ≤ δ₀) (hw : 0 < w) (hclean : IsClean p s χ δ b a) (Θ : W ≃ₘ⟮I, I⟯ W)
    (hfix : ∀ y, p y ∈ zone χ (2 * δ) → Θ y = y)
    (hreg : IsRegularGerm o p fun x q => Θ (thinGerm δ w b a x q)) (R : Type*) [CommRing R]
    (A : Rˣ) (T : Set F → Prop) :
    IsRelBandGerm I s χ δ (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) ∧
      IsRegularGermOn o p (fun x q => Θ (relGerm b a x q)) (relPer n m) ∧
      ∃ x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
        IsValueOn R A T o p (fun x q => Θ (relGerm b a x q)) (relPer n m) x := by
  have hfix' : ∀ y, p y ∈ zone χ δ → Θ y = y := fun y hy =>
    hfix y (zone_mono χ (by linarith) hy)
  have h' : IsRelLinkParam I univ ξ (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) :=
    h.image_diffeomorph Θ fun i t ht =>
      hfix _ (hst.proj_mem_zone hps.proj_section i ht (by linarith))
  have hcol' : IsCollared s χ δ fun j q => Θ (a j q) :=
    hcol.comp_of_fix hps.proj_section hδ (by linarith) hfix'
  have hclean' := hclean.comp_of_fix Θ.injective hfix'
  have key := exists_isValueOn_of_isRegularGerm_thinGerm hp hps hst h' hcol' hw hclean'
    (by rw [thinGerm_comp_left]; exact hreg) R A T
  rw [relGerm_comp_left_eq] at key
  exact key

end Position

/-! ### Invariance of the value along families of diffeomorphisms -/

section Value

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space W] [T2Space F] in
/-- The centre lines of the thin germ of the image of a link under an injective map which fixes
the points over a zone pass over the zone only where those of the thin germ of the link do. -/
theorem proj_thinGerm_mem_zone_of_comp {δ w δ' : ℝ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {Θ : W → W} (hΘ : Function.Injective Θ)
    (hfix : ∀ y, p y ∈ zone χ δ' → Θ y = y) {x : Fin (n + m)} {σ : ℝ}
    (hx : p (thinGerm δ w (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) x (σ, 0)) ∈ zone χ δ') :
    p (thinGerm δ w b a x (σ, 0)) ∈ zone χ δ' := by
  rw [thinGerm_comp_left] at hx
  have hx' : p (Θ (thinGerm δ w b a x (σ, 0))) ∈ zone χ δ' := hx
  rwa [eq_of_proj_mem hΘ hfix hx] at hx'

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Sizes of a collared link.**  For a parametrised relative link with collared rectangles
there are a size `δ₁`, a width `w₁` and an open set `Ω` containing the zone of size `δ₁` such
that the link is clean of every size `δ ≤ δ₁`, and for the thin germs of sizes `δ ≤ δ₁` and
widths `w ≤ w₁`, `w ≤ δ / 4`, the centre lines pass over the zone of size `δ` only in the
collars and the thin germ is regular over `Ω`. -/
theorem exists_thin_bound (hps : IsSectioned I (𝓡∂ 2) p s) (o : Manifold.Orientation I W)
    (hst : IsStandardEnds s ξ χ) {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I univ ξ b a) {δ₀ : ℝ} (hcol : IsCollared s χ δ₀ a) :
    ∃ (δ₁ w₁ : ℝ) (Ω : Set F), 0 < δ₁ ∧ δ₁ < δ₀ ∧ 0 < w₁ ∧ IsOpen Ω ∧ zone χ δ₁ ⊆ Ω ∧
      (∀ δ ∈ Ioc 0 δ₁, IsClean p s χ δ b a) ∧
      ∀ δ ∈ Ioc 0 δ₁, ∀ w ∈ Ioc 0 w₁, w ≤ δ / 4 →
        (∀ x σ, p (thinGerm δ w b a x (σ, 0)) ∈ zone χ δ → ∃ j, x = Fin.natAdd n j ∧
            ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1)) ∧
        IsRegularGermOver o p (thinGerm δ w b a) Ω := by
  obtain ⟨δ₁, w₁, Ω, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_thin_clean hps o hst h.isRelFamily_const fun _ _ => hcol
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨δ₁, w₁, Ω, h1, h2, h3, h4, h5, fun δ hδ => h6 δ hδ 0 h01, fun δ hδ w hw hwδ => ?_⟩
  obtain ⟨c2, -, c3⟩ := h7 δ hδ w hw hwδ
  exact ⟨c2 0 h01, c3 (fun _ _ => 0) fun _ _ => h01⟩

/-- **The value does not change along a family of diffeomorphisms which fix the points over
the zone.**  Let a parametrised relative link with rectangles collared of size at least `2 * δ`
be clean over the zone of size `δ`, let the centre lines of its thin germ of sizes `δ`, `w`
pass over this zone only in the collars, and let the thin germ be regular over it.  Let
`G u` be a smooth family of diffeomorphisms of `W` which fix the points over the zone of size
`2 * δ`, such that `G 0` and `G 1` carry the thin germ to regular band germs.  Then the images
of the link under `G 0` and `G 1` have the same value. -/
theorem isValueOn_eq_of_diffeomorph_family (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a) {δ₀ δ w : ℝ}
    (hcol : IsCollared s χ δ₀ a) (hδ : 0 < δ) (hδ₀ : 2 * δ ≤ δ₀) (hw : 0 < w)
    (hwδ : w ≤ δ / 4) (hclean : IsClean p s χ δ b a)
    (hthin : ∀ x σ, p (thinGerm δ w b a x (σ, 0)) ∈ zone χ δ → ∃ j, x = Fin.natAdd n j ∧
      ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    (hregz : IsRegularGermOver o p (thinGerm δ w b a) (zone χ δ)) {G : ℝ → W → W}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => G z.1 z.2)
    (hGd : ∀ v, ∃ D : W ≃ₘ⟮I, I⟯ W, ∀ y, D y = G v y)
    (hGfix : ∀ v y, p y ∈ zone χ (2 * δ) → G v y = y)
    (h0 : IsRegularGerm o p fun x q => G 0 (thinGerm δ w b a x q))
    (h1 : IsRegularGerm o p fun x q => G 1 (thinGerm δ w b a x q))
    {x₀ x₁ : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx₀ : IsValueOn R A T o p (fun x q => G 0 (relGerm b a x q)) (relPer n m) x₀)
    (hx₁ : IsValueOn R A T o p (fun x q => G 1 (relGerm b a x q)) (relPer n m) x₁) :
    x₀ = x₁ := by
  have hGinj : ∀ v, Function.Injective (G v) := fun v => by
    obtain ⟨D, hD⟩ := hGd v
    have e : G v = D := funext fun y => (hD y).symm
    rw [e]
    exact D.injective
  refine IsRelFamily.isValueOn_eq hp hps hst hT (b := fun u i q => G u (b i q))
    (a := fun u j q => G u (a j q)) (δ₀ := 2 * δ) (δ := δ) (w := w) ?_ ?_ hδ (by linarith) hw hwδ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine h.isRelFamily_comp hG fun u _ => ?_
    obtain ⟨D, hD⟩ := hGd u
    exact ⟨D, hD, fun i t ht =>
      hGfix u _ (hst.proj_mem_zone hps.proj_section i ht (by linarith))⟩
  · exact fun u _ => hcol.comp_of_fix hps.proj_section (by linarith) hδ₀ (hGfix u)
  · exact fun u _ => hclean.comp_of_fix (hGinj u) fun y hy =>
      hGfix u y (zone_mono χ (by linarith) hy)
  · exact fun u _ x σ hx => hthin x σ (proj_thinGerm_mem_zone_of_comp (hGinj u)
      (fun y hy => hGfix u y (zone_mono χ (by linarith) hy)) hx)
  · intro τ hτ
    have e : (fun x q => thinGerm δ w (fun i q' => G (τ x q.1) (b i q'))
        (fun j q' => G (τ x q.1) (a j q')) x q) =
        fun x q => G (τ x q.1) (thinGerm δ w b a x q) := by
      funext x q
      exact congrFun (congrFun (thinGerm_comp_left (G (τ x q.1)) δ w b a) x) q
    change IsRegularGermOver o p (fun x q => thinGerm δ w (fun i q' => G (τ x q.1) (b i q'))
        (fun j q' => G (τ x q.1) (a j q')) x q) (zone χ δ)
    rw [e]
    exact isRegularGermOver_zone_comp hps.proj_section hw hwδ (b := fun _ => b)
      (a := fun _ => a) (fun _ _ => hcol.mono (by linarith) hδ₀) (fun _ _ => hthin) hGinj hGfix
      (τ := τ) (τ' := τ) hτ hregz
  · show IsRegularGerm o p (thinGerm δ w (fun i q => G 0 (b i q)) fun j q => G 0 (a j q))
    rw [thinGerm_comp_left]
    exact h0
  · show IsRegularGerm o p (thinGerm δ w (fun i q => G 1 (b i q)) fun j q => G 1 (a j q))
    rw [thinGerm_comp_left]
    exact h1
  · show IsValueOn R A T o p (relGerm (fun i q => G 0 (b i q)) fun j q => G 0 (a j q)) _ _
    rw [relGerm_comp_left_eq]
    exact hx₀
  · show IsValueOn R A T o p (relGerm (fun i q => G 1 (b i q)) fun j q => G 1 (a j q)) _ _
    rw [relGerm_comp_left_eq]
    exact hx₁

/-- **Two positions of one link have the same value.**  In the setting of
`Skein.RelFibred.isValueOn_eq_of_diffeomorph_family`, let `Ψ` and `Θ` be smooth families of
diffeomorphisms of `W` which start at the identity and fix the points over the zone of size
`2 * δ`, such that `Ψ 1`, `Θ 1` and their composition carry the thin germ to regular band
germs.  Then the images of the link under `Ψ 1` and under `Θ 1` have the same value. -/
theorem isValueOn_eq_of_positions (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a)
    {δ₀ δ w : ℝ} (hcol : IsCollared s χ δ₀ a) (hδ : 0 < δ) (hδ₀ : 2 * δ ≤ δ₀) (hw : 0 < w)
    (hwδ : w ≤ δ / 4) (hclean : IsClean p s χ δ b a)
    (hthin : ∀ x σ, p (thinGerm δ w b a x (σ, 0)) ∈ zone χ δ → ∃ j, x = Fin.natAdd n j ∧
      ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    (hregz : IsRegularGermOver o p (thinGerm δ w b a) (zone χ δ)) {Ψ Θ : ℝ → W ≃ₘ⟮I, I⟯ W}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => Ψ q.1 q.2) (hΨ0 : ∀ y, Ψ 0 y = y)
    (hΨfix : ∀ v y, p y ∈ zone χ (2 * δ) → Ψ v y = y)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => Θ q.1 q.2) (hΘ0 : ∀ y, Θ 0 y = y)
    (hΘfix : ∀ v y, p y ∈ zone χ (2 * δ) → Θ v y = y)
    (hr1 : IsRegularGerm o p fun x q => Ψ 1 (thinGerm δ w b a x q))
    (hr2 : IsRegularGerm o p fun x q => Θ 1 (Ψ 1 (thinGerm δ w b a x q)))
    (hr3 : IsRegularGerm o p fun x q => Θ 1 (thinGerm δ w b a x q))
    {x y : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx : IsValueOn R A T o p (fun x q => Ψ 1 (relGerm b a x q)) (relPer n m) x)
    (hy : IsValueOn R A T o p (fun x q => Θ 1 (relGerm b a x q)) (relPer n m) y) : x = y := by
  -- a value at the intermediate position
  obtain ⟨-, -, z, hz⟩ := exists_isValueOn_comp hp hps hst h hcol hδ hδ₀ hw hclean
    ((Ψ 1).trans (Θ 1)) (fun y hy => by
      rw [Diffeomorph.coe_trans, Function.comp_apply, hΨfix 1 y hy, hΘfix 1 y hy]) hr2 R A T
  have hz' : IsValueOn R A T o p (fun x q => Θ 1 (Ψ 1 (relGerm b a x q))) (relPer n m) z := hz
  have e1 : x = z := by
    refine isValueOn_eq_of_diffeomorph_family hp hps hst hT h hcol hδ hδ₀ hw hwδ hclean hthin
      hregz (G := fun u y => Θ u (Ψ 1 y)) ?_ (fun v => ⟨(Ψ 1).trans (Θ v), fun y => rfl⟩)
      (fun v y hy => by rw [hΨfix 1 y hy, hΘfix v y hy]) ?_ hr2 ?_ hz'
    · exact hΘ.comp (contMDiff_fst.prodMk ((Ψ 1).contMDiff.comp contMDiff_snd))
    · simpa only [hΘ0] using hr1
    · simpa only [hΘ0] using hx
  have e2 : z = y := by
    refine isValueOn_eq_of_diffeomorph_family hp hps hst hT h hcol hδ hδ₀ hw hwδ hclean hthin
      hregz (G := fun u y => Θ 1 (Ψ (1 - u) y)) ?_
      (fun v => ⟨(Ψ (1 - v)).trans (Θ 1), fun y => rfl⟩)
      (fun v y hy => by rw [hΨfix _ y hy, hΘfix 1 y hy]) ?_ ?_ ?_ ?_
    · exact (Θ 1).contMDiff.comp (hΨ.comp
        (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    · simpa only [sub_zero] using hr2
    · simpa only [sub_self, hΨ0] using hr3
    · simpa only [sub_zero] using hz'
    · simpa only [sub_self, hΨ0] using hy
  exact e1.trans e2

end Value

/-! ### The value of a parametrised relative link -/

section ParamValue

variable (R A T) in
/-- The element `x` is the **value of the parametrised relative link** `(b, a)` with collared
rectangles: for all small sizes `δ` and `w`, whenever a smooth family of diffeomorphisms of `W`
which starts at the identity and fixes the points over the zone of size `2 * δ` ends at a
diffeomorphism `Ψ 1` which carries the thin germ of sizes `δ`, `w` to a regular band germ, `x`
is the value of the image of `(b, a)` under `Ψ 1`. -/
def IsParamValue (o : Manifold.Orientation I W) (p : W → F)
    (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) {Bd : Set F} (x : LoopSkein T R A Bd) : Prop :=
  ∃ δ₁ w₁ : ℝ, 0 < δ₁ ∧ 0 < w₁ ∧ ∀ δ ∈ Ioc 0 δ₁, ∀ w ∈ Ioc 0 w₁, w ≤ δ / 4 →
    ∀ Ψ : ℝ → W ≃ₘ⟮I, I⟯ W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Ψ q.1 q.2) →
      (∀ y, Ψ 0 y = y) → (∀ v y, p y ∈ zone χ (2 * δ) → Ψ v y = y) →
      IsRegularGerm o p (thinGerm δ w (fun i q => Ψ 1 (b i q)) fun j q => Ψ 1 (a j q)) →
      IsValueOn R A T o p (relGerm (fun i q => Ψ 1 (b i q)) fun j q => Ψ 1 (a j q))
        (relPer n m) x

/-- **Every collared parametrised relative link has a value.** -/
theorem exists_isParamValue (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a)
    {δ₀ : ℝ} (hcol : IsCollared s χ δ₀ a) :
    ∃ x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
      IsParamValue R A T o p χ b a x := by
  obtain ⟨δ₂, w₂, Ω, hδ₂, hδ₂₀, hw₂, hΩ, hzΩ, hcl, hth⟩ := exists_thin_bound hps o hst h hcol
  have hδ₀' : δ₀ < 1 / 2 := hcol.2.1
  have hQ : IsClosed (zone χ δ₂) := isClosed_zone hst (by linarith)
  -- a first position, of sizes `δ₂ / 2` and `c`
  obtain ⟨c, hcdef⟩ : ∃ c, c = min w₂ (δ₂ / 2 / 4) := ⟨_, rfl⟩
  have hc : 0 < c := hcdef ▸ lt_min hw₂ (by linarith)
  have hc2 : c ≤ w₂ := hcdef ▸ min_le_left _ _
  have hcδ : c ≤ δ₂ / 2 / 4 := hcdef ▸ min_le_right _ _
  have hd : 0 < δ₂ / 2 := half_pos hδ₂
  have hdm : δ₂ / 2 ∈ Ioc 0 δ₂ := ⟨hd, by linarith⟩
  obtain ⟨hthin₀, hregΩ₀⟩ := hth (δ₂ / 2) hdm c ⟨hc, hc2⟩ hcδ
  have hband₀ : IsBandGerm I (thinGerm (δ₂ / 2) c b a) :=
    isBandGerm_thinGerm h hd (by linarith) hc hcδ
  obtain ⟨Θ₀, hΘ₀, hΘ₀0, hΘ₀fix, -, hΘ₀reg, -⟩ := exists_diffeomorph_family_isRegularGerm hp
    (ι := Unit) (n := fun _ => n + m) (g := fun _ => thinGerm (δ₂ / 2) c b a)
    (fun _ => hband₀) (Q := zone χ δ₂) (W := Ω) hQ hΩ hzΩ (fun _ => hregΩ₀) (κ := Empty)
    (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    fun k => k.elim
  have hreg₀ : IsRegularGerm o p fun x q => Θ₀ 1 (thinGerm (δ₂ / 2) c b a x q) := hΘ₀reg ()
  have hΘ₀fix' : ∀ v y, p y ∈ zone χ (2 * (δ₂ / 2)) → Θ₀ v y = y := fun v y hy =>
    hΘ₀fix v y (zone_mono χ (by linarith) hy)
  obtain ⟨-, -, x, hx⟩ := exists_isValueOn_comp hp hps hst h hcol hd (by linarith) hc
    (hcl _ hdm) (Θ₀ 1) (hΘ₀fix' 1) hreg₀ R A T
  -- it is the value at every position of small sizes
  refine ⟨x, δ₂ / 2, w₂, hd, hw₂, fun δ hδ w hw hwδ Ψ hΨ hΨ0 hΨfix hreg => ?_⟩
  have hδm : δ ∈ Ioc 0 δ₂ := ⟨hδ.1, by linarith [hδ.2]⟩
  have hδ₀ : 2 * δ ≤ δ₀ := by linarith [hδ.2]
  have hreg' : IsRegularGerm o p fun x q => Ψ 1 (thinGerm δ w b a x q) := by
    rw [← thinGerm_comp_left]
    exact hreg
  obtain ⟨-, -, y, hy⟩ := exists_isValueOn_comp hp hps hst h hcol hδ.1 hδ₀ hw.1 (hcl δ hδm)
    (Ψ 1) (hΨfix 1) hreg' R A T
  obtain ⟨hthin, hregΩ⟩ := hth δ hδm w hw hwδ
  have hband : IsBandGerm I (thinGerm δ w b a) :=
    isBandGerm_thinGerm h hδ.1 (by linarith) hw.1 hwδ
  -- one family of diffeomorphisms which puts the four thin germs in general position
  obtain ⟨Θ, hΘ, hΘ0, hΘfix, -, hΘreg, -⟩ := exists_diffeomorph_family_isRegularGerm hp
    (ι := Fin 4) (n := fun _ => n + m)
    (g := ![fun x q => Ψ 1 (thinGerm δ w b a x q), thinGerm δ w b a,
      fun x q => Θ₀ 1 (thinGerm (δ₂ / 2) c b a x q), thinGerm (δ₂ / 2) c b a])
    (by
      intro j
      fin_cases j
      · exact hreg'.1
      · exact hband
      · exact hreg₀.1
      · exact hband₀)
    (Q := zone χ δ₂) (W := Ω) hQ hΩ hzΩ
    (by
      intro j
      fin_cases j
      · exact hreg'.isRegularGermOver_univ.mono (subset_univ _)
      · exact hregΩ
      · exact hreg₀.isRegularGermOver_univ.mono (subset_univ _)
      · exact hregΩ₀)
    (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) fun k => k.elim
  have r1 : IsRegularGerm o p fun x q => Θ 1 (Ψ 1 (thinGerm δ w b a x q)) := hΘreg 0
  have r2 : IsRegularGerm o p fun x q => Θ 1 (thinGerm δ w b a x q) := hΘreg 1
  have r3 : IsRegularGerm o p fun x q => Θ 1 (Θ₀ 1 (thinGerm (δ₂ / 2) c b a x q)) := hΘreg 2
  have r4 : IsRegularGerm o p fun x q => Θ 1 (thinGerm (δ₂ / 2) c b a x q) := hΘreg 3
  have hΘfix' : ∀ v y, p y ∈ zone χ (2 * δ) → Θ v y = y := fun v y hy =>
    hΘfix v y (zone_mono χ (by linarith [hδ.2]) hy)
  have hΘfix'' : ∀ v y, p y ∈ zone χ (2 * (δ₂ / 2)) → Θ v y = y := fun v y hy =>
    hΘfix v y (zone_mono χ (by linarith) hy)
  obtain ⟨-, -, v, hv⟩ := exists_isValueOn_comp hp hps hst h hcol hδ.1 hδ₀ hw.1 (hcl δ hδm)
    (Θ 1) (hΘfix' 1) r2 R A T
  have e1 : y = v := isValueOn_eq_of_positions hp hps hst hT h hcol hδ.1 hδ₀ hw.1 hwδ
    (hcl δ hδm) hthin (hregΩ.mono ((zone_mono χ hδm.2).trans hzΩ)) hΨ hΨ0 hΨfix hΘ hΘ0 hΘfix'
    hreg' r1 r2 hy hv
  have e2 : x = v := isValueOn_eq_of_positions hp hps hst hT h hcol hd (by linarith) hc hcδ
    (hcl _ hdm) hthin₀ (hregΩ₀.mono ((zone_mono χ hdm.2).trans hzΩ)) hΘ₀ hΘ₀0 hΘ₀fix' hΘ hΘ0
    hΘfix'' hreg₀ r3 r4 hx hv
  rw [relGerm_comp_left_eq, e2, ← e1]
  exact hy

/-- **The value is constant along a smooth family of collared parametrised relative links.** -/
theorem _root_.Skein.IsRelFamily.isParamValue_eq (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a) {δ₀ : ℝ}
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u))
    {x₀ x₁ : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx₀ : IsParamValue R A T o p χ (b 0) (a 0) x₀)
    (hx₁ : IsParamValue R A T o p χ (b 1) (a 1) x₁) : x₀ = x₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ₁, w₁, hδ₁, hw₁, hx₀⟩ := hx₀
  obtain ⟨δ₁', w₁', hδ₁', hw₁', hx₁⟩ := hx₁
  obtain ⟨δ₂, w₂, Ω, hδ₂, hδ₂₀, hw₂, hΩ, hzΩ, hcl, hth⟩ :=
    exists_thin_clean hps o hst hba hcol
  have hδ₀' : δ₀ < 1 / 2 := (hcol 0 h01).2.1
  -- sizes below all the bounds
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min δ₁ δ₁') (δ₂ / 2) := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = min (min w₁ w₁') (min w₂ (δ / 4)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min (lt_min hδ₁ hδ₁') (half_pos hδ₂)
  have hδ1 : δ ≤ δ₁ := hδdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδ1' : δ ≤ δ₁' := hδdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ δ₂ / 2 := hδdef ▸ min_le_right _ _
  have hw : 0 < w := hwdef ▸ lt_min (lt_min hw₁ hw₁') (lt_min hw₂ (by linarith))
  have hw1 : w ≤ w₁ := hwdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hw1' : w ≤ w₁' := hwdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hw2 : w ≤ w₂ := hwdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hwδ : w ≤ δ / 4 := hwdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hδm : δ ∈ Ioc 0 δ₂ := ⟨hδ, by linarith⟩
  have hδ₀ : 2 * δ ≤ δ₀ := by linarith
  obtain ⟨c2, -, c3⟩ := hth δ hδm w ⟨hw, hw2⟩ hwδ
  have hr0Ω : IsRegularGermOver o p (thinGerm δ w (b 0) (a 0)) Ω :=
    c3 (fun _ _ => 0) fun _ _ => h01
  have hr1Ω : IsRegularGermOver o p (thinGerm δ w (b 1) (a 1)) Ω :=
    c3 (fun _ _ => 1) fun _ _ => h11
  -- a general position of the two ends which fixes the points over the zone
  obtain ⟨Θ, hΘ, hΘ0, hΘfix, -, hΘreg, -⟩ := exists_diffeomorph_family_isRegularGerm hp
    (ι := Fin 2) (n := fun _ => n + m)
    (g := ![thinGerm δ w (b 0) (a 0), thinGerm δ w (b 1) (a 1)])
    (by
      intro j
      fin_cases j
      · exact isBandGerm_thinGerm (hba.2.2 0 h01) hδ (by linarith) hw hwδ
      · exact isBandGerm_thinGerm (hba.2.2 1 h11) hδ (by linarith) hw hwδ)
    (Q := zone χ (2 * δ)) (W := Ω) (isClosed_zone hst (by linarith)) hΩ
    ((zone_mono χ (by linarith)).trans hzΩ)
    (by
      intro j
      fin_cases j
      · exact hr0Ω
      · exact hr1Ω)
    (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) fun k => k.elim
  have r0 : IsRegularGerm o p
      (thinGerm δ w (fun i q => Θ 1 (b 0 i q)) fun j q => Θ 1 (a 0 j q)) := by
    rw [thinGerm_comp_left]
    exact hΘreg 0
  have r1 : IsRegularGerm o p
      (thinGerm δ w (fun i q => Θ 1 (b 1 i q)) fun j q => Θ 1 (a 1 j q)) := by
    rw [thinGerm_comp_left]
    exact hΘreg 1
  have v0 := hx₀ δ ⟨hδ, hδ1⟩ w ⟨hw, hw1⟩ hwδ Θ hΘ hΘ0 hΘfix r0
  have v1 := hx₁ δ ⟨hδ, hδ1'⟩ w ⟨hw, hw1'⟩ hwδ Θ hΘ hΘ0 hΘfix r1
  -- the invariance of the value along the image of the family
  have hξΘ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ 1 (ξ i t) = ξ i t := fun i t ht =>
    hΘfix 1 _ (hst.proj_mem_zone hps.proj_section i ht (by linarith))
  refine IsRelFamily.isValueOn_eq hp hps hst hT (hba.comp_diffeomorph (Θ 1) hξΘ)
    (δ₀ := 2 * δ) (δ := δ) (w := w)
    (fun u hu => (hcol u hu).comp_of_fix hps.proj_section (by linarith) hδ₀ (hΘfix 1)) hδ
    (by linarith) hw hwδ
    (fun u hu => (hcl δ hδm u hu).comp_of_fix (Θ 1).injective fun y hy =>
      hΘfix 1 y (zone_mono χ (by linarith) hy))
    (fun u hu x σ hx => c2 u hu x σ (proj_thinGerm_mem_zone_of_comp (Θ 1).injective
      (fun y hy => hΘfix 1 y (zone_mono χ (by linarith) hy)) hx)) ?_ r0 r1 v0 v1
  intro τ hτ
  have e : (fun x q => thinGerm δ w (fun i q' => Θ 1 (b (τ x q.1) i q'))
      (fun j q' => Θ 1 (a (τ x q.1) j q')) x q) =
      fun x q => Θ 1 (thinGerm δ w (b (τ x q.1)) (a (τ x q.1)) x q) := by
    funext x q
    exact congrFun (congrFun (thinGerm_comp_left (Θ 1) δ w (b (τ x q.1)) (a (τ x q.1))) x) q
  change IsRegularGermOver o p (fun x q => thinGerm δ w (fun i q' => Θ 1 (b (τ x q.1) i q'))
      (fun j q' => Θ 1 (a (τ x q.1) j q')) x q) (zone χ δ)
  rw [e]
  exact isRegularGermOver_zone_comp hps.proj_section hw hwδ (b := b) (a := a)
    (fun u hu => (hcol u hu).mono (by linarith) hδ₀) c2 (G := fun _ => Θ 1)
    (fun _ => (Θ 1).injective) (fun _ => hΘfix 1) (τ := τ) (τ' := τ) hτ
    ((c3 τ hτ).mono ((zone_mono χ hδm.2).trans hzΩ))

/-- **Collared parametrised links with the same germs have the same value.**  The framed points of
the two links may differ, as long as the zones of their charts are the same: for instance, they may
be run through in other directions. -/
theorem isParamValue_eq_of_sameGermsOver (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {ξ' : Fin k → ℝ → W}
    {χ' : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} (hst' : IsStandardEnds s ξ' χ')
    (hz : ∀ δ, zone χ' δ = zone χ δ) {n' m' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I univ ξ b a) (h' : IsRelLinkParam I univ ξ' b' a') {δ₀ δ₀' : ℝ}
    (hcol : IsCollared s χ δ₀ a) (hcol' : IsCollared s χ' δ₀' a')
    (hS : SameGermsOver p univ (relGerm b a) (relPer n m) (relGerm b' a') (relPer n' m'))
    {Bd : Set F} {x x' : LoopSkein T R A Bd} (hx : IsParamValue R A T o p χ b a x)
    (hx' : IsParamValue R A T o p χ' b' a' x') : x = x' := by
  obtain ⟨δ₁, w₁, hδ₁, hw₁, hx⟩ := hx
  obtain ⟨δ₁', w₁', hδ₁', hw₁', hx'⟩ := hx'
  obtain ⟨δ₂, w₂, Ω, hδ₂, hδ₂₀, hw₂, hΩ, hzΩ, hcl, hth⟩ := exists_thin_bound hps o hst h hcol
  obtain ⟨δ₂', w₂', Ω', hδ₂', hδ₂₀', hw₂', hΩ', hzΩ', hcl', hth'⟩ :=
    exists_thin_bound hps o hst' h' hcol'
  rw [hz] at hzΩ'
  -- sizes below all the bounds
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min δ₁ δ₁') (min (δ₂ / 2) (δ₂' / 2)) := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = min (min w₁ w₁') (min (min w₂ w₂') (δ / 4)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min (lt_min hδ₁ hδ₁') (lt_min (half_pos hδ₂) (half_pos hδ₂'))
  have hδ1 : δ ≤ δ₁ := hδdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδ1' : δ ≤ δ₁' := hδdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ δ₂ / 2 := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ2' : δ ≤ δ₂' / 2 := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hw : 0 < w :=
    hwdef ▸ lt_min (lt_min hw₁ hw₁') (lt_min (lt_min hw₂ hw₂') (by linarith))
  have hw1 : w ≤ w₁ := hwdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hw1' : w ≤ w₁' := hwdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hw2 : w ≤ w₂ :=
    hwdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw2' : w ≤ w₂' :=
    hwdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwδ : w ≤ δ / 4 := hwdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hδm : δ ∈ Ioc 0 δ₂ := ⟨hδ, by linarith⟩
  have hδm' : δ ∈ Ioc 0 δ₂' := ⟨hδ, by linarith⟩
  obtain ⟨-, hregΩ⟩ := hth δ hδm w ⟨hw, hw2⟩ hwδ
  obtain ⟨-, hregΩ'⟩ := hth' δ hδm' w ⟨hw, hw2'⟩ hwδ
  have hδ₀ : 2 * δ ≤ δ₀ := by linarith
  have hδ₀' : 2 * δ ≤ δ₀' := by linarith
  have hδh : δ < 1 / 2 := by linarith [hcol.2.1]
  -- a general position of the two thin germs which fixes the points over the zone
  obtain ⟨Θ, hΘ, hΘ0, hΘfix, -, hΘreg, -⟩ := exists_diffeomorph_family_isRegularGerm hp
    (ι := Bool) (n := fun j => cond j (n + m) (n' + m'))
    (g := fun j => match j with
      | true => thinGerm δ w b a
      | false => thinGerm δ w b' a')
    (by
      intro j
      cases j
      · exact isBandGerm_thinGerm h' hδ hδh hw hwδ
      · exact isBandGerm_thinGerm h hδ hδh hw hwδ)
    (Q := zone χ (2 * δ)) (W := Ω ∩ Ω') (isClosed_zone hst (by linarith)) (hΩ.inter hΩ')
    (subset_inter ((zone_mono χ (by linarith)).trans hzΩ)
      ((zone_mono χ (by linarith)).trans hzΩ'))
    (by
      intro j
      cases j
      · exact hregΩ'.mono inter_subset_right
      · exact hregΩ.mono inter_subset_left)
    (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) fun k => k.elim
  have r : IsRegularGerm o p fun x q => Θ 1 (thinGerm δ w b a x q) := hΘreg true
  have r' : IsRegularGerm o p fun x q => Θ 1 (thinGerm δ w b' a' x q) := hΘreg false
  have v := hx δ ⟨hδ, hδ1⟩ w ⟨hw, hw1⟩ hwδ Θ hΘ hΘ0 hΘfix (by rw [thinGerm_comp_left]; exact r)
  have hΘfix' : ∀ v y, p y ∈ zone χ' (2 * δ) → Θ v y = y := fun v y hy =>
    hΘfix v y (hz (2 * δ) ▸ hy)
  have v' := hx' δ ⟨hδ, hδ1'⟩ w ⟨hw, hw1'⟩ hwδ Θ hΘ hΘ0 hΘfix'
    (by rw [thinGerm_comp_left]; exact r')
  obtain ⟨hba, -, -⟩ := exists_isValueOn_comp hp hps hst h hcol hδ hδ₀ hw (hcl δ hδm)
    (Θ 1) (hΘfix 1) r R A T
  obtain ⟨hba', hregOn', -⟩ := exists_isValueOn_comp hp hps hst' h' hcol' hδ hδ₀' hw
    (hcl' δ hδm') (Θ 1) (hΘfix' 1) r' R A T
  rw [← relGerm_comp_left_eq] at hregOn'
  have hS' : SameGermsOver p univ (relGerm (fun i q => Θ 1 (b i q)) fun j q => Θ 1 (a j q))
      (relPer n m) (relGerm (fun i q => Θ 1 (b' i q)) fun j q => Θ 1 (a' j q))
      (relPer n' m') := by
    rw [relGerm_comp_left_eq, relGerm_comp_left_eq]
    exact hS.comp_left (Θ 1)
  exact IsValueOn.unique hp hps hst' hba' hregOn'.1
    ((hS'.isValueOn_iff hba.isGermSystem hba'.isGermSystem
      (fun _ _ hψ _ _ => hba.window_mem_nhds_of_mem_source hps hst hψ)
      (fun _ _ hψ _ _ => hba'.window_mem_nhds_of_mem_source hps hst' hψ)
      fun _ _ hψ _ _ => hba'.twistDet_eq_zero_of_isVerticalAt hps hst' hψ).1 v) v'

/-- **Two collared parametrisations of one relative link have the same value.** -/
theorem isParamValue_eq_of_eq (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (hξ : IsFramedPoints I univ ξ) {n' m' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I univ ξ b a) (h' : IsRelLinkParam I univ ξ b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') {δ δ' : ℝ}
    (hc : IsCollared s χ δ a) (hc' : IsCollared s χ δ' a')
    {x x' : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx : IsParamValue R A T o p χ b a x) (hx' : IsParamValue R A T o p χ b' a' x') :
    x = x' := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ₁, B, A', hBA, hBcol, hB0, hA0, hg1, hg2⟩ :=
    exists_collared_junction_germs hξ hst h h' hL hc hc'
  obtain ⟨y, hy⟩ := exists_isParamValue (R := R) (A := A) (T := T) hp hps hst hT
    (hBA.2.2 1 h11) (hBcol 1)
  have e1 : x' = y := hBA.isParamValue_eq hp hps hst hT (fun u _ => hBcol u)
    (by rw [hB0, hA0]; exact hx') hy
  have e2 : y = x := isParamValue_eq_of_sameGermsOver hp hps hst hst (fun _ => rfl) (hBA.2.2 1 h11)
    h (hBcol 1) hc ⟨fun x σ hσ _ => hg1 x σ hσ, fun x σ hσ _ => hg2 x σ hσ⟩ hy hx
  exact (e1.trans e2).symm

end ParamValue

/-! ### The value of a relative link -/

section LinkValue

variable (I R A T) in
/-- The element `x` is the **value of the relative link** `L`: it is the value of every
parametrisation of `L` with collared rectangles. -/
def IsRelLinkValue (o : Manifold.Orientation I W) (p : W → F) (s : F → W) (ξ : Fin k → ℝ → W)
    (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (L : Set W) {Bd : Set F}
    (x : LoopSkein T R A Bd) : Prop :=
  ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (δ : ℝ),
    IsRelLinkParam I univ ξ b a → IsCollared s χ δ a → L = bandSet b ∪ arcSet a →
    IsParamValue R A T o p χ b a x

/-- **Every relative link with a collared parametrisation has a value.** -/
theorem exists_isRelLinkValue (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (hξ : IsFramedPoints I univ ξ) {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I univ ξ b a) {δ₀ : ℝ} (hcol : IsCollared s χ δ₀ a) :
    ∃ x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
      IsRelLinkValue I R A T o p s ξ χ (bandSet b ∪ arcSet a) x := by
  obtain ⟨x, hx⟩ := exists_isParamValue (R := R) (A := A) (T := T) hp hps hst hT h hcol
  refine ⟨x, fun n' m' b' a' δ' h' hc' hL => ?_⟩
  obtain ⟨x', hx'⟩ := exists_isParamValue (R := R) (A := A) (T := T) hp hps hst hT h' hc'
  rw [isParamValue_eq_of_eq hp hps hst hT hξ h h' hL hcol hc' hx hx']
  exact hx'

/-- **The value of a relative link is constant along a smooth family of collared parametrised
relative links.** -/
theorem _root_.Skein.IsRelFamily.isRelLinkValue_eq (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a) {δ₀ : ℝ}
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u))
    {x₀ x₁ : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx₀ : IsRelLinkValue I R A T o p s ξ χ (bandSet (b 0) ∪ arcSet (a 0)) x₀)
    (hx₁ : IsRelLinkValue I R A T o p s ξ χ (bandSet (b 1) ∪ arcSet (a 1)) x₁) : x₀ = x₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact hba.isParamValue_eq hp hps hst hT hcol
    (hx₀ n m (b 0) (a 0) δ₀ (hba.2.2 0 h01) (hcol 0 h01) rfl)
    (hx₁ n m (b 1) (a 1) δ₀ (hba.2.2 1 h11) (hcol 1 h11) rfl)

end LinkValue

end Skein.RelFibred
