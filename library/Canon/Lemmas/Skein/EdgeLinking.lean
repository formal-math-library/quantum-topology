/-
The Gauss linking integrals of the edges of the bands of a framed link in Euclidean 3-space.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Topology.AnnulusEdges
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# Linking of the edges of a framed link in `ℝ³`

A band of a band family in Euclidean 3-space has two edges, the closed curves `s ↦ b i (s, 1)` and
`s ↦ b i (s, -1)`.  This file studies the Gauss linking integrals of these curves.

* `Skein.edgeCurve b i t`: the closed curve `s ↦ b i (s, t)` in coordinates.
* `GaussLinking.contDiff_of_comp_eq`: a continuous lift of a smooth curve through an immersed
  curve is smooth.
* `GaussLinking.gaussLinking_comp_reparam_of_degree`: reparametrising two closed curves by lifts
  of self-maps of the circle of degrees `±1` multiplies the Gauss linking integral by the product
  of the degrees.
-/

open Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace GaussLinking

/-- **A continuous lift through an immersed curve is smooth.**  If `e` is a curve of class `Cⁿ`
with nowhere vanishing velocity and `c = e ∘ Θ` is of class `Cⁿ` with `Θ` continuous, then `Θ` is
of class `Cⁿ`. -/
theorem contDiff_of_comp_eq {n : WithTop ℕ∞} (hn : n ≠ 0) {e c : ℝ → ℝ × ℝ × ℝ} {Θ : ℝ → ℝ}
    (he : ContDiff ℝ n e) (hde : ∀ x, deriv e x ≠ 0) (hc : ContDiff ℝ n c) (hΘ : Continuous Θ)
    (h : ∀ s, c s = e (Θ s)) : ContDiff ℝ n Θ := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  set x₀ := Θ s₀ with hx₀
  set v := deriv e x₀ with hv
  have hvv : dot3 v v ≠ 0 := (dot3_self_pos (hde x₀)).ne'
  have hn1 : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have hℓ : ContDiff ℝ n fun p : ℝ × ℝ × ℝ => dot3 v p := by
    unfold dot3
    fun_prop
  set g : ℝ → ℝ := fun x => dot3 v (e x) with hg
  have hgc : ContDiff ℝ n g := hℓ.comp he
  have hed : HasDerivAt e v x₀ := (he.differentiable hn x₀).hasDerivAt
  have hgd : HasDerivAt g (dot3 v v) x₀ := by
    have h1 := (hasDerivAt_c1 hed).const_mul v.1
    have h2 := (hasDerivAt_c2 hed).const_mul v.2.1
    have h3 := (hasDerivAt_c3 hed).const_mul v.2.2
    exact (h1.add h2).add h3
  have hgs : HasStrictDerivAt g (dot3 v v) x₀ := by
    have := (hgc.contDiffAt (x := x₀)).hasStrictDerivAt hn
    rwa [hgd.deriv] at this
  have hgf := (hgs.hasStrictFDerivAt_equiv hvv).hasFDerivAt
  have hψ := (hgc.contDiffAt (x := x₀)).to_localInverse hgf hn
  have hleft := (hgs.hasStrictFDerivAt_equiv hvv).eventually_left_inverse
  have hev : ∀ᶠ s in 𝓝 s₀, Θ s =
      ((hgc.contDiffAt (x := x₀)).localInverse hgf hn) (dot3 v (c s)) := by
    have := (hΘ.continuousAt (x := s₀)).eventually hleft
    filter_upwards [this] with s hs
    rw [h s]
    exact hs.symm
  have hcomp : ContDiffAt ℝ n
      (fun s => ((hgc.contDiffAt (x := x₀)).localInverse hgf hn) (dot3 v (c s))) s₀ := by
    have e1 : dot3 v (c s₀) = g x₀ := by rw [h s₀]
    have h1 : ContDiffAt ℝ n (fun s => dot3 v (c s)) s₀ := (hℓ.comp hc).contDiffAt
    rw [← e1] at hψ
    exact hψ.comp s₀ h1
  exact hcomp.congr_of_eventuallyEq hev

/-- **Reparametrisations of degree `±1`.**  If two disjoint closed curves of period `1` are
reparametrised by functions `Θ₁`, `Θ₂` with `Θ (s + 1) = Θ s + d`, `d = ±1` (lifts of self-maps
of the circle of degree `±1`), the Gauss linking integral is multiplied by `d₁ d₂`. -/
theorem gaussLinking_comp_reparam_of_degree {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : ∀ s, c₁ (s + 1) = c₁ s) (hp₂ : ∀ t, c₂ (t + 1) = c₂ t)
    (hne : ∀ s t, c₁ s ≠ c₂ t) {Θ₁ Θ₂ : ℝ → ℝ} (hΘ₁ : ContDiff ℝ 2 Θ₁) (hΘ₂ : ContDiff ℝ 2 Θ₂)
    {d₁ d₂ : ℤ} (hd₁ : d₁ = 1 ∨ d₁ = -1) (hd₂ : d₂ = 1 ∨ d₂ = -1)
    (hs₁ : ∀ s, Θ₁ (s + 1) = Θ₁ s + d₁) (hs₂ : ∀ t, Θ₂ (t + 1) = Θ₂ t + d₂) :
    gaussLinking 1 (fun s => c₁ (Θ₁ s)) (fun t => c₂ (Θ₂ t)) = d₁ * d₂ * gaussLinking 1 c₁ c₂ := by
  -- curves run backwards
  have hneg : ∀ {c : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 2 c → ContDiff ℝ 2 fun x => c (-x) :=
    fun hc => hc.comp contDiff_neg
  have hpn : ∀ {c : ℝ → ℝ × ℝ × ℝ}, (∀ s, c (s + 1) = c s) → ∀ s, c (-(s + 1)) = c (-s) := by
    intro c hc s
    rw [← hc (-(s + 1))]
    congr 1
    ring
  have hΘn : ∀ {Θ : ℝ → ℝ}, ContDiff ℝ 2 Θ → ContDiff ℝ 2 fun s => -Θ s := fun hΘ => hΘ.neg
  have hP₁ : Function.Periodic c₁ 1 := hp₁
  have hP₂ : Function.Periodic c₂ 1 := hp₂
  rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
  · have := gaussLinking_comp_reparam (T := 1) h₁ h₂ hp₁ hp₂ hne hΘ₁ hΘ₂
      (fun s => by rw [hs₁]; norm_num) (fun t => by rw [hs₂]; norm_num)
    rw [this]
    norm_num
  · have := gaussLinking_comp_reparam (T := 1) (c₂ := fun x => c₂ (-x)) h₁ (hneg h₂) hp₁
      (hpn hp₂) (fun s t => hne s (-t)) hΘ₁ (hΘn hΘ₂)
      (fun s => by rw [hs₁]; norm_num) (fun t => by rw [hs₂]; push_cast; ring)
    simp only [neg_neg] at this
    rw [this, gaussLinking_comp_neg_right c₁ hP₂]
    push_cast
    ring
  · have := gaussLinking_comp_reparam (T := 1) (c₁ := fun x => c₁ (-x)) (hneg h₁) h₂ (hpn hp₁)
      hp₂ (fun s t => hne (-s) t) (hΘn hΘ₁) hΘ₂
      (fun s => by rw [hs₁]; push_cast; ring) (fun t => by rw [hs₂]; norm_num)
    simp only [neg_neg] at this
    rw [this, gaussLinking_comp_neg_left c₂ hP₁]
    push_cast
    ring
  · have := gaussLinking_comp_reparam (T := 1) (c₁ := fun x => c₁ (-x)) (c₂ := fun x => c₂ (-x))
      (hneg h₁) (hneg h₂) (hpn hp₁) (hpn hp₂) (fun s t => hne (-s) (-t)) (hΘn hΘ₁) (hΘn hΘ₂)
      (fun s => by rw [hs₁]; push_cast; ring) (fun t => by rw [hs₂]; push_cast; ring)
    simp only [neg_neg] at this
    have hP₂' : Function.Periodic (fun x => c₂ (-x)) 1 := hpn hp₂
    rw [this, gaussLinking_comp_neg_left _ hP₁, gaussLinking_comp_neg_right c₁ hP₂]
    push_cast
    ring

end GaussLinking

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The closed curve `s ↦ b i (s, t)` of the `i`-th band of a family of bands in Euclidean
3-space, in coordinates.  For `t = 1` and `t = -1` these are the two edges of the band, and for
`t = 0` its core. -/
def edgeCurve (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t s : ℝ) : ℝ × ℝ × ℝ :=
  coords3 (b i (s, t))

namespace IsBandFamily

/-- The maps of a family of bands in a normed space are smooth in the usual sense. -/
theorem contDiff (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n) :
    ContDiff ℝ ∞ (b i) :=
  contMDiff_iff_contDiff.1 (hb.1 i)

/-- The curves `s ↦ b i (s, t)` depend smoothly on `(t, s)`. -/
theorem contDiff_edgeCurve (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n)
    {m : WithTop ℕ∞} (hm : m ≤ ∞) :
    ContDiff ℝ m fun p : ℝ × ℝ => edgeCurve b i p.1 p.2 :=
  (coords3.contDiff.comp ((hb.contDiff i).comp (contDiff_snd.prodMk contDiff_fst))).of_le hm

/-- Each curve `s ↦ b i (s, t)` is smooth. -/
theorem contDiff_edgeCurve_apply (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n)
    (t : ℝ) {m : WithTop ℕ∞} (hm : m ≤ ∞) : ContDiff ℝ m (edgeCurve b i t) :=
  (coords3.contDiff.comp ((hb.contDiff i).comp (contDiff_id.prodMk contDiff_const))).of_le hm

/-- The curves `s ↦ b i (s, t)` have period `1`. -/
theorem edgeCurve_add_one (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n)
    (t s : ℝ) : edgeCurve b i t (s + 1) = edgeCurve b i t s := by
  simp only [edgeCurve, hb.2.1 i s t]

/-- Two of the curves `s ↦ b i (s, t)`, `|t| ≤ 1`, are disjoint unless they are the same curve. -/
theorem edgeCurve_ne (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {i j : Fin n}
    {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : i ≠ j ∨ t ≠ t') (s s' : ℝ) :
    edgeCurve b i t s ≠ edgeCurve b j t' s' := by
  intro heq
  obtain ⟨hij, htt, -⟩ := hb.2.2.2.1 i j s t s' t' ht ht' (coords3_injective heq)
  rcases h with h | h
  · exact h hij
  · exact h htt

/-- The curves `s ↦ b i (s, t)`, `|t| ≤ 1`, have nowhere vanishing velocity. -/
theorem deriv_edgeCurve_ne_zero (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n)
    {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) : deriv (edgeCurve b i t) s ≠ 0 := by
  have hinj := hb.2.2.1 i s t ht
  rw [mfderiv_eq_fderiv] at hinj
  have hd : HasFDerivAt (b i) (fderiv ℝ (b i) (s, t)) (s, t) :=
    ((hb.contDiff i).differentiable (by simp) (s, t)).hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ => ((x, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hcomp : HasDerivAt (fun x : ℝ => b i (x, t)) (fderiv ℝ (b i) (s, t) (1, 0)) s :=
    hd.comp_hasDerivAt s hline
  have hc : HasDerivAt (edgeCurve b i t) (coords3 (fderiv ℝ (b i) (s, t) (1, 0))) s :=
    coords3.hasFDerivAt.comp_hasDerivAt s hcomp
  rw [hc.deriv]
  intro h0
  have h1 : fderiv ℝ (b i) (s, t) (1, 0) = 0 := coords3_injective (by rw [h0, map_zero])
  have h2 := hinj (h1.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h2)

/-- The Gauss linking integral of curves `s ↦ b i (s, t)`, `s ↦ b j (s, t')` of two different
bands does not depend on `t`, `t'` in `[-1, 1]`: it is the integral of the two cores. -/
theorem gaussLinking_edgeCurve_eq (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    {i j : Fin n} (hij : i ≠ j) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    gaussLinking 1 (edgeCurve b i t) (edgeCurve b j t') =
      gaussLinking 1 (edgeCurve b i 0) (edgeCurve b j 0) := by
  have hsub : ∀ {x : ℝ}, |x| ≤ 1 → ∀ v ∈ uIcc x 0, |v| ≤ 1 := by
    intro x hx v hv
    rw [abs_le] at hx ⊢
    rcases mem_uIcc.1 hv with h | h <;> constructor <;> linarith [h.1, h.2]
  have h1 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun v s => edgeCurve b i v s) (c₂ := fun _ s => edgeCurve b j t' s)
    (hb.contDiff_edgeCurve i ENat.LEInfty.out)
    ((hb.contDiff_edgeCurve_apply j t' ENat.LEInfty.out).comp contDiff_snd)
    (fun v s => hb.edgeCurve_add_one i v s) (fun _ s => hb.edgeCurve_add_one j t' s)
    (u := t) (u' := 0) (fun v hv s s' => hb.edgeCurve_ne (hsub ht v hv) ht' (Or.inl hij) s s')
  have h2 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun _ s => edgeCurve b i 0 s) (c₂ := fun v s => edgeCurve b j v s)
    ((hb.contDiff_edgeCurve_apply i 0 ENat.LEInfty.out).comp contDiff_snd)
    (hb.contDiff_edgeCurve j ENat.LEInfty.out)
    (fun _ s => hb.edgeCurve_add_one i 0 s) (fun v s => hb.edgeCurve_add_one j v s)
    (u := t') (u' := 0)
    (fun v hv s s' => hb.edgeCurve_ne (by simp) (hsub ht' v hv) (Or.inl hij) s s')
  exact h1.trans h2

/-- **The edges of an embedded annulus sweeping out a band.**  Let `β` be an injective continuous
map of the annulus `Circle × [-1, 1]` whose image is the `j`-th band of a family of bands.  Then
the two boundary circles of `β` are the two edges of the band, in some order, run once in a
common direction: there are a sign `τ`, a degree `d = ±1` and continuous functions `θp`, `θm`
with `θ (s + 1) = θ s + d` such that `β (exp (2πis), 1) = b j (θp s, τ)` and
`β (exp (2πis), -1) = b j (θm s, -τ)`. -/
theorem exists_edge_reparam (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (j : Fin n)
    (β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) (hβ : Function.Injective β)
    (hr : range β = band b j) :
    ∃ (τ : ℝ) (d : ℤ) (θp θm : ℝ → ℝ), (τ = 1 ∨ τ = -1) ∧ (d = 1 ∨ d = -1) ∧
      Continuous θp ∧ Continuous θm ∧ (∀ s, θp (s + 1) = θp s + d) ∧
      (∀ s, θm (s + 1) = θm s + d) ∧
      (∀ s, β (AnnulusCore.point (s, 1)) = b j (θp s, τ)) ∧
      ∀ s, β (AnnulusCore.point (s, -1)) = b j (θm s, -τ) := by
  have hr' : range β = range (hb.annulus j) := by rw [hr, hb.range_annulus]
  obtain ⟨h, hh⟩ := AnnulusCore.exists_transition β (hb.annulus j) (hb.annulus_injective j) hr'.le
  obtain ⟨h', hh'⟩ := AnnulusCore.exists_transition (hb.annulus j) β hβ hr'.ge
  have h₁ : ∀ a, h' (h a) = a := fun a => hβ (by rw [hh', hh])
  have h₂ : ∀ a, h (h' a) = a := fun a => hb.annulus_injective j (by rw [hh, hh'])
  obtain ⟨τ, d, θp, θm, hτ, hd, hθp, hθm, hsp, hsm, hp, hm⟩ :=
    AnnulusCore.exists_boundary_lifts h₁ h₂
  have hτm : τ ∈ Icc (-1 : ℝ) 1 := by
    rcases hτ with hx | hx <;> rw [hx] <;> constructor <;> norm_num
  have hτm' : -τ ∈ Icc (-1 : ℝ) 1 := by
    rcases hτ with hx | hx <;> rw [hx] <;> constructor <;> norm_num
  refine ⟨τ, d, θp, θm, hτ, hd, hθp, hθm, hsp, hsm, fun s => ?_, fun s => ?_⟩
  · rw [← hh, hp, AnnulusCore.point_of_mem _ hτm, hb.annulus_exp]
  · rw [← hh, hm, AnnulusCore.point_of_mem _ hτm', hb.annulus_exp]

end IsBandFamily

/-- For signs `d k = ±1` and a symmetric integer matrix `a`, the sum of `(d k * d l - 1) * a k l`
over all pairs is divisible by `4`. -/
theorem exists_four_mul_sum_eq {ι : Type*} [Fintype ι] (d : ι → ℤ) (hd : ∀ k, d k = 1 ∨ d k = -1)
    (a : ι → ι → ℤ) (ha : ∀ k l, a k l = a l k) :
    ∃ z : ℤ, ∑ k, ∑ l, (d k * d l - 1) * a k l = 4 * z := by
  set x : ι → ℤ := fun k => if d k = 1 then 0 else 1 with hx
  have hdx : ∀ k, d k = 1 - 2 * x k := by
    intro k
    rcases hd k with h | h <;> simp [hx, h]
  have hswap : ∑ k, ∑ l, x l * a k l = ∑ k, ∑ l, x k * a k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [ha]
  refine ⟨∑ k, ∑ l, (x k * x l - x k) * a k l, ?_⟩
  have hterm : ∀ k l, (d k * d l - 1) * a k l =
      4 * ((x k * x l - x k) * a k l) + 2 * (x k * a k l - x l * a k l) := by
    intro k l
    rw [hdx k, hdx l]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hswap]
  ring

/-- A family of embedded annuli `β k` in Euclidean 3-space with pairwise disjoint images, with
closed curves `P k`, `N k` of class `C²` running once around the two boundary circles of `β k`:
`P k s = β k (exp (2πi w s), 1)` for a continuous function `w` with `w (s + 1) = w s + 1`, and
likewise `N k` on the boundary circle `t = -1`.  The curves may stop on their way. -/
structure IsEdgePresentation {ι : Type*}
    (β : ι → C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)))
    (P N : ι → ℝ → ℝ × ℝ × ℝ) : Prop where
  injective : ∀ k, Function.Injective (β k)
  disjoint : ∀ k l, k ≠ l → Disjoint (range (β k)) (range (β l))
  contDiff_pos : ∀ k, ContDiff ℝ 2 (P k)
  contDiff_neg : ∀ k, ContDiff ℝ 2 (N k)
  exists_pos : ∀ k, ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s, w (s + 1) = w s + 1) ∧
    ∀ s, P k s = coords3 (β k (AnnulusCore.point (w s, 1)))
  exists_neg : ∀ k, ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s, w (s + 1) = w s + 1) ∧
    ∀ s, N k s = coords3 (β k (AnnulusCore.point (w s, -1)))

/-- The bands of a family of bands, with their two edges, form an edge presentation. -/
theorem IsBandFamily.isEdgePresentation (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    IsEdgePresentation (fun k => hb.annulus k) (fun k => edgeCurve b k 1)
      (fun k => edgeCurve b k (-1)) where
  injective k := hb.annulus_injective k
  disjoint k l hkl := by
    rw [hb.range_annulus, hb.range_annulus]
    exact hb.pairwise_disjoint_band hkl
  contDiff_pos k := hb.contDiff_edgeCurve_apply k 1 ENat.LEInfty.out
  contDiff_neg k := hb.contDiff_edgeCurve_apply k (-1) ENat.LEInfty.out
  exists_pos k := ⟨fun s => s, continuous_id, fun _ => rfl, fun s => by
    rw [AnnulusCore.point_of_mem s (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num),
      hb.annulus_exp]
    rfl⟩
  exists_neg k := ⟨fun s => s, continuous_id, fun _ => rfl, fun s => by
    rw [AnnulusCore.point_of_mem s (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num),
      hb.annulus_exp]
    rfl⟩

namespace IsEdgePresentation

variable {ι : Type*} [Fintype ι] {β : ι → C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))}
  {P N : ι → ℝ → ℝ × ℝ × ℝ}

/-- **Edge presentations of a family of bands.**  If the annuli of an edge presentation sweep out
the same set as a family of bands `b`, then they correspond bijectively to the bands, and each
curve of the presentation is an edge of the corresponding band, reparametrised by a function
`Θ` of class `C²` with `Θ (s + 1) = Θ s + d`; the degree `d = ±1` is the same for the two curves
of an annulus, which run along the two different edges of the band. -/
theorem exists_reparam (hP : IsEdgePresentation β P N)
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hU : ⋃ k, range (β k) = bandSet b) :
    ∃ (ε : ι ≃ Fin n) (τ : ι → ℝ) (d : ι → ℤ) (Θp Θm : ι → ℝ → ℝ),
      (∀ k, τ k = 1 ∨ τ k = -1) ∧ (∀ k, d k = 1 ∨ d k = -1) ∧
      (∀ k, ContDiff ℝ 2 (Θp k)) ∧ (∀ k, ContDiff ℝ 2 (Θm k)) ∧
      (∀ k s, Θp k (s + 1) = Θp k s + d k) ∧ (∀ k s, Θm k (s + 1) = Θm k s + d k) ∧
      (∀ k s, P k s = edgeCurve b (ε k) (τ k) (Θp k s)) ∧
      ∀ k s, N k s = edgeCurve b (ε k) (-τ k) (Θm k s) := by
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc (by norm_num))
  have hconn : ∀ k, IsConnected (range (β k)) := fun k => isConnected_range (β k).continuous
  have hclosed : ∀ k, IsClosed (range (β k)) := fun k =>
    (isCompact_range (β k).continuous).isClosed
  have hdisj : Pairwise (Function.onFun Disjoint fun k => range (β k)) :=
    fun k l hkl => hP.disjoint k l hkl
  obtain ⟨ε, hε⟩ := FinitePieces.exists_equiv hconn hclosed hdisj hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band
    (by rw [hU, bandSet_eq_iUnion])
  have key := fun k => hb.exists_edge_reparam (ε k) (β k) (hP.injective k) (hε k)
  choose τ d θp θm hτ hd hθp hθm hsp hsm hp hm using key
  choose wp hwpc hwp1 hwp using hP.exists_pos
  choose wm hwmc hwm1 hwm using hP.exists_neg
  have hτabs : ∀ k, |τ k| ≤ 1 := fun k => by
    rcases hτ k with hx | hx <;> rw [hx] <;> norm_num
  have hτabs' : ∀ k, |-τ k| ≤ 1 := fun k => by rw [abs_neg]; exact hτabs k
  have hPeq : ∀ k s, P k s = edgeCurve b (ε k) (τ k) (θp k (wp k s)) := fun k s => by
    rw [hwp k s, hp k]
    rfl
  have hNeq : ∀ k s, N k s = edgeCurve b (ε k) (-τ k) (θm k (wm k s)) := fun k s => by
    rw [hwm k s, hm k]
    rfl
  refine ⟨ε, τ, d, fun k s => θp k (wp k s), fun k s => θm k (wm k s), hτ, hd, fun k => ?_,
    fun k => ?_, fun k s => ?_, fun k s => ?_, hPeq, hNeq⟩
  · exact contDiff_of_comp_eq (by norm_num) (hb.contDiff_edgeCurve_apply (ε k) (τ k)
      ENat.LEInfty.out) (fun x => hb.deriv_edgeCurve_ne_zero (ε k) (hτabs k) x)
      (hP.contDiff_pos k) ((hθp k).comp (hwpc k)) (hPeq k)
  · exact contDiff_of_comp_eq (by norm_num) (hb.contDiff_edgeCurve_apply (ε k) (-τ k)
      ENat.LEInfty.out) (fun x => hb.deriv_edgeCurve_ne_zero (ε k) (hτabs' k) x)
      (hP.contDiff_neg k) ((hθm k).comp (hwmc k)) (hNeq k)
  · simp only [hwp1 k s, hsp k]
  · simp only [hwm1 k s, hsm k]

/-- The annuli of an edge presentation of a family of bands are as many as the bands. -/
theorem card_eq (hP : IsEdgePresentation β P N)
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hU : ⋃ k, range (β k) = bandSet b) :
    Fintype.card ι = n := by
  obtain ⟨ε, -⟩ := hP.exists_reparam hb hU
  rw [Fintype.card_congr ε, Fintype.card_fin]

end IsEdgePresentation

namespace IsBandFamily

/-- The Gauss linking integral of the two edges of a band does not depend on the order in which
the edges are taken. -/
theorem gaussLinking_edgeCurve_sign (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (i : Fin n) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    gaussLinking 1 (edgeCurve b i τ) (edgeCurve b i (-τ)) =
      gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) := by
  rcases hτ with rfl | rfl
  · rfl
  · rw [neg_neg]
    exact gaussLinking_symm zero_le_one (hb.contDiff_edgeCurve_apply i (-1) ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply i 1 ENat.LEInfty.out)
      (fun s t => hb.edgeCurve_ne (by norm_num) (by norm_num) (Or.inr (by norm_num)) s t)

/-- The Gauss linking integral of the cores of two different bands is an integer multiple of
`4π`, the same integer for the two orders of the bands. -/
theorem exists_int_gaussLinking_core (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ c : Fin n → Fin n → ℤ, (∀ i j, c i j = c j i) ∧ ∀ i j, i ≠ j →
      gaussLinking 1 (edgeCurve b i 0) (edgeCurve b j 0) = 4 * Real.pi * c i j := by
  have hex : ∀ i j, ∃ k : ℤ, i ≠ j →
      gaussLinking 1 (edgeCurve b i 0) (edgeCurve b j 0) = 4 * Real.pi * k := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨k, hk⟩ := exists_int_gaussLinking (T := 1)
        (hb.contDiff_edgeCurve_apply i 0 ENat.LEInfty.out)
        (hb.contDiff_edgeCurve_apply j 0 ENat.LEInfty.out)
        (fun s => hb.edgeCurve_add_one i 0 s) (fun s => hb.edgeCurve_add_one j 0 s)
        (fun s t => hb.edgeCurve_ne (by simp) (by simp) (Or.inl hij) s t)
      exact ⟨k, fun _ => hk⟩
  choose c hc using hex
  refine ⟨fun i j => if i = j then 0 else c i j, fun i j => ?_, fun i j hij => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [if_neg hij, if_neg hji]
      have h1 := hc i j hij
      have h2 := hc j i hji
      have hsym := gaussLinking_symm (T := 1) zero_le_one
        (hb.contDiff_edgeCurve_apply i 0 ENat.LEInfty.out)
        (hb.contDiff_edgeCurve_apply j 0 ENat.LEInfty.out)
        (fun s t => hb.edgeCurve_ne (by simp) (by simp) (Or.inl hij) s t)
      rw [h1, h2] at hsym
      have hpi : (4 * Real.pi) ≠ 0 := by positivity
      exact_mod_cast mul_left_cancel₀ hpi hsym
  · simp only [if_neg hij]
    exact hc i j hij

end IsBandFamily

namespace IsEdgePresentation

variable {ι : Type*} [Fintype ι] {β : ι → C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))}
  {P N : ι → ℝ → ℝ × ℝ × ℝ}

/-- **The framing integral from an edge presentation.**  For an edge presentation of a family of
bands `b`, the sum over the annuli of the Gauss linking integrals of the two boundary curves is
the sum over the bands of `b` of the Gauss linking integrals of the two edges. -/
theorem sum_gaussLinking_eq (hP : IsEdgePresentation β P N)
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hU : ⋃ k, range (β k) = bandSet b) :
    ∑ k, gaussLinking 1 (P k) (N k) =
      ∑ i, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) := by
  obtain ⟨ε, τ, d, Θp, Θm, hτ, hd, hΘp, hΘm, hsp, hsm, hPeq, hNeq⟩ := hP.exists_reparam hb hU
  have hτabs : ∀ k, |τ k| ≤ 1 := fun k => by
    rcases hτ k with hx | hx <;> rw [hx] <;> norm_num
  have hne : ∀ k, τ k ≠ -τ k := fun k => by
    rcases hτ k with hx | hx <;> rw [hx] <;> norm_num
  rw [← Equiv.sum_comp ε]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : P k = fun s => edgeCurve b (ε k) (τ k) (Θp k s) := funext (hPeq k)
  have e2 : N k = fun s => edgeCurve b (ε k) (-τ k) (Θm k s) := funext (hNeq k)
  rw [e1, e2, gaussLinking_comp_reparam_of_degree
    (hb.contDiff_edgeCurve_apply (ε k) (τ k) ENat.LEInfty.out)
    (hb.contDiff_edgeCurve_apply (ε k) (-τ k) ENat.LEInfty.out)
    (fun s => hb.edgeCurve_add_one _ _ s) (fun s => hb.edgeCurve_add_one _ _ s)
    (fun s t => hb.edgeCurve_ne (hτabs k) (by rw [abs_neg]; exact hτabs k) (Or.inr (hne k)) s t)
    (hΘp k) (hΘm k) (hd k) (hd k) (hsp k) (hsm k), hb.gaussLinking_edgeCurve_sign (ε k) (hτ k)]
  have : ((d k : ℝ)) * d k = 1 := by
    rcases hd k with hx | hx <;> rw [hx] <;> norm_num
  rw [this, one_mul]

/-- **The total linking integral from an edge presentation.**  For an edge presentation of a
family of bands `b`, the sum over all pairs of annuli of the Gauss linking integrals of a boundary
curve `P k` and a boundary curve `N l` differs from the corresponding sum for the edges of the
bands of `b` by an integer multiple of `16π`. -/
theorem exists_int_sum_gaussLinking_eq (hP : IsEdgePresentation β P N)
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hU : ⋃ k, range (β k) = bandSet b) :
    ∃ z : ℤ, ∑ k, ∑ l, gaussLinking 1 (P k) (N l) =
      ∑ i, ∑ j, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) + 16 * Real.pi * z := by
  obtain ⟨ε, τ, d, Θp, Θm, hτ, hd, hΘp, hΘm, hsp, hsm, hPeq, hNeq⟩ := hP.exists_reparam hb hU
  obtain ⟨c, hcsymm, hc⟩ := hb.exists_int_gaussLinking_core
  have hτabs : ∀ k, |τ k| ≤ 1 := fun k => by
    rcases hτ k with hx | hx <;> rw [hx] <;> norm_num
  have hτabs' : ∀ k, |-τ k| ≤ 1 := fun k => by rw [abs_neg]; exact hτabs k
  have hne : ∀ k, τ k ≠ -τ k := fun k => by
    rcases hτ k with hx | hx <;> rw [hx] <;> norm_num
  have hdd : ∀ k, ((d k : ℝ)) * d k = 1 := fun k => by
    rcases hd k with hx | hx <;> rw [hx] <;> norm_num
  classical
  set a : ι → ι → ℤ := fun k l => if k = l then 0 else c (ε k) (ε l) with ha
  have hasymm : ∀ k l, a k l = a l k := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      rfl
    · have hlk : l ≠ k := fun h => hkl h.symm
      simp only [ha, if_neg hkl, if_neg hlk]
      exact hcsymm _ _
  obtain ⟨z, hz⟩ := exists_four_mul_sum_eq d hd a hasymm
  -- the terms of the two sums
  have hterm : ∀ k l, gaussLinking 1 (P k) (N l) =
      gaussLinking 1 (edgeCurve b (ε k) 1) (edgeCurve b (ε l) (-1)) +
        4 * Real.pi * (((d k * d l - 1) * a k l : ℤ) : ℝ) := by
    intro k l
    have e1 : P k = fun s => edgeCurve b (ε k) (τ k) (Θp k s) := funext (hPeq k)
    have e2 : N l = fun s => edgeCurve b (ε l) (-τ l) (Θm l s) := funext (hNeq l)
    have hor : ε k ≠ ε l ∨ τ k ≠ -τ l := by
      by_cases hkl : k = l
      · subst hkl
        exact Or.inr (hne k)
      · exact Or.inl fun h => hkl (ε.injective h)
    rw [e1, e2, gaussLinking_comp_reparam_of_degree
      (hb.contDiff_edgeCurve_apply (ε k) (τ k) ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply (ε l) (-τ l) ENat.LEInfty.out)
      (fun s => hb.edgeCurve_add_one _ _ s) (fun s => hb.edgeCurve_add_one _ _ s)
      (fun s t => hb.edgeCurve_ne (hτabs k) (hτabs' l) hor s t)
      (hΘp k) (hΘm l) (hd k) (hd l) (hsp k) (hsm l)]
    by_cases hkl : k = l
    · subst hkl
      rw [hb.gaussLinking_edgeCurve_sign (ε k) (hτ k), hdd k, one_mul]
      simp [ha]
    · have hεkl : ε k ≠ ε l := fun h => hkl (ε.injective h)
      rw [hb.gaussLinking_edgeCurve_eq hεkl (hτabs k) (hτabs' l),
        hb.gaussLinking_edgeCurve_eq hεkl (t := 1) (t' := -1) (by norm_num) (by norm_num),
        hc _ _ hεkl]
      simp only [ha, if_neg hkl]
      push_cast
      ring
  refine ⟨z, ?_⟩
  have hsum : ∑ i, ∑ j, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) =
      ∑ k, ∑ l, gaussLinking 1 (edgeCurve b (ε k) 1) (edgeCurve b (ε l) (-1)) := by
    rw [← Equiv.sum_comp ε]
    exact Finset.sum_congr rfl fun k _ => (Equiv.sum_comp ε _).symm
  have hzr : ∑ k, ∑ l, (((d k * d l - 1) * a k l : ℤ) : ℝ) = ((4 * z : ℤ) : ℝ) := by
    rw [← hz]
    push_cast
    rfl
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, hzr]
  push_cast
  ring

end IsEdgePresentation


end Skein
