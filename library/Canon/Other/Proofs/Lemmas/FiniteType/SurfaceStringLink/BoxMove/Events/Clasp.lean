import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.Paths
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.Tangles
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeEquivalence

/-!
# A change of crossing is a box move

In a chart a strand runs past a straight component or fixed line. Whatever the side, the tangle is
isotopic to one with two straight slots in a small box, and the two sides then differ by the
insertion of a clasp, the component being kept straight: a box move of weight at least one.

## Main definitions

* `Canon.SlabTangle.IsCrossing`, `Canon.SlabTangle.pushedCurves`

## Main results

* `Canon.SlabTangle.exists_clasp_insertion`
* `Canon.SlabTangle.IsCrossing.isCongruent`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

open PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-! ### The clasp in a box -/

/-- The tracks of a clasp, moved so that the second is straight. -/
private def claspGraphs (s : ℝ) (p : Fin 2) (z : ℝ) : V :=
  point (if p = 0 then (1 - s) • (middle 0 + (1 / 2 : ℝ) • claspDiff z) + s • (2 + twistDiff z)
    else (1 - s) • (middle 0 - (1 / 2 : ℝ) • claspDiff z) + s • 2) z

private theorem claspGraphs_zero (p : Fin 2) (z : ℝ) :
    claspGraphs 0 p z = BraidWord.strand (BraidWord.brunnianWord 0) p z := by
  have e : BraidWord.Layer.ofWord (BraidWord.brunnianWord 0) =
      BraidWord.Layer.clasp (⟨0, by omega⟩ : Fin (2 - 1)) 1 := rfl
  have h := congrFun (layerTracks_clasp (⟨0, by omega⟩ : Fin (2 - 1)) p) z
  rw [← e, layerTracks_slot] at h
  simp only [BraidWord.Layer.ofWord, List.length_map] at h
  have hs : BraidWord.strand (BraidWord.brunnianWord 0) p z = point (pairTracks 0
      (fun z => (1 / 2 : ℝ) • claspDiff z) (fun z => -((1 / 2 : ℝ) • claspDiff z))
        (slotPoint p) z) z := by
    rw [← h]
    rfl
  rw [hs]
  fin_cases p
  · simp [claspGraphs, pairTracks_left]
  · have := pairTracks_right 0 (fun z => (1 / 2 : ℝ) • claspDiff z)
      (fun z => -((1 / 2 : ℝ) • claspDiff z)) z
    simp only [zero_add] at this
    simp [claspGraphs, sub_eq_add_neg] at this ⊢
    rw [this]

private theorem claspGraphs_ne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    Injective fun p => claspGraphs s p z := by
  have key : claspGraphs s 0 z ≠ claspGraphs s 1 z := fun e => by
    have h := (point_inj.1 e).1
    simp only [if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false] at h
    refine diff_ne_zero z hs ?_
    calc (1 - s : ℝ) • claspDiff z + s • twistDiff z
        = ((1 - s) • (middle 0 + (1 / 2 : ℝ) • claspDiff z) + s • (2 + twistDiff z)) -
          ((1 - s) • (middle 0 - (1 / 2 : ℝ) • claspDiff z) + s • 2) := by
          module
      _ = 0 := sub_eq_zero.2 h
  intro p q e
  fin_cases p <;> fin_cases q <;> first | rfl | exact absurd e key | exact absurd e.symm key

/-- The clasp or its inverse inserted with the second slot straight. -/
theorem exists_clasp_insertion {obst : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ obst) :
    ∃ X : Fin 2 → Set V, IsInsertion obst (BraidGroup.ofWord (BraidWord.brunnianWord 0)) X ∧
      X 0 = (fun z => point (2 + twistDiff z) z) '' Icc (-1) 2 ∧
        X 1 = slot (1 : Fin 2) := by
  have hsm : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => claspGraphs x.1 p x.2 := fun p => by
    refine contDiff_point.comp (ContDiff.prodMk ?_ contDiff_snd)
    fin_cases p
    · show ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        (1 - x.1) • (middle 0 + (1 / 2 : ℝ) • claspDiff x.2) + x.1 • (2 + twistDiff x.2)
      exact ((contDiff_const.sub contDiff_fst).smul (contDiff_const.add
        ((contDiff_claspDiff.comp contDiff_snd).const_smul (1 / 2 : ℝ)))).add
        (contDiff_fst.smul (contDiff_const.add (contDiff_twistDiff.comp contDiff_snd)))
    · show ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        (1 - x.1) • (middle 0 - (1 / 2 : ℝ) • claspDiff x.2) + x.1 • (2 : ℂ)
      exact ((contDiff_const.sub contDiff_fst).smul (contDiff_const.sub
        ((contDiff_claspDiff.comp contDiff_snd).const_smul (1 / 2 : ℝ)))).add
        (contDiff_fst.smul contDiff_const)
  obtain ⟨D, hD, hDP⟩ := exists_boxDiffeo_of_graphs hsm (fun s p z => point_two _ _)
    (fun s p z hz => by
      obtain ⟨h1, h2⟩ := diff_ends hz
      simp only [claspGraphs, h1, h2]
      congr 1
      fin_cases p <;> simp [middle, Complex.ext_iff] <;> ring)
    (fun s hs z _ => ⟨claspGraphs_ne s hs z, fun p => by
      obtain ⟨hc, hc'⟩ := claspDiff_bounds z
      obtain ⟨⟨ha, hb⟩, hi⟩ := twistDiff_bounds z
      rw [abs_le] at hc hc' hi
      obtain ⟨hs0, hs1⟩ := hs
      fin_cases p <;> simp [claspGraphs, point, middle] <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith⟩)
  refine ⟨fun p => D '' (BraidWord.strand (BraidWord.brunnianWord 0) p '' Icc (-1) 2),
    ⟨BraidWord.brunnianWord 0, D, rfl, fun x hx => hD x fun hb => hx
      ⟨hb.1, hb.2.1, ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩⟩, fun p => rfl,
      fun p hp => ?_⟩, ?_, ?_⟩
  · obtain rfl : p = 1 := by
      fin_cases p
      · exact absurd hp h0
      · rfl
    simp only [slot, image_image, ← claspGraphs_zero, hDP]
    refine image_congr' fun z => ?_
    rw [BraidWord.strand_nil]
    simp [claspGraphs, point]
    norm_num
  · simp only [image_image, ← claspGraphs_zero, hDP]
    simp [claspGraphs]
  · simp only [slot, image_image, ← claspGraphs_zero, hDP]
    refine image_congr' fun z => ?_
    rw [BraidWord.strand_nil]
    simp [claspGraphs, point]
    norm_num

/-! ### A strand past a component -/

variable {n h : ℕ}

/-- The cylinder of height `2r` round the axis of the chart. -/
def crossingCylinder (r : ℝ) : Set V := {x | ‖shadow x‖ ≤ 2 * r ∧ |x 2| ≤ r}

/-- The arc `i` of `f` crosses the component `l` in the middle of the chart `e`, in which it is
the line `(z, 0, z)` and the component the axis, and there is no other fault. -/
structure IsCrossing (e : V → V) (δ r : ℝ) (f : Fin n → ℝ → V) (i : Fin n) (t₀ : ℝ)
    (l : Fin n ⊕ Fin h) (t₁ : ℝ) : Prop where
  δ_pos : 0 < δ
  r_pos : 0 < r
  fst_mem : δ + r ≤ t₀ ∧ t₀ + r ≤ 1 - δ
  snd_mem : δ + r ≤ t₁ ∧ t₁ + r ≤ 1 - δ
  isPositiveEmbedding : Skein.IsPositiveEmbedding (standardOrientation 3) e
  contDiff : ∀ j, ContDiff ℝ ∞ (f j)
  vertical : IsVertical δ f
  deriv_ne_zero : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (f j) t ≠ 0
  mem_slab : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, f j t 2 ∈ Ioo (0 : ℝ) 1
  ne : (Sum.inl i : Fin n ⊕ Fin h) ≠ l ∨ t₀ ≠ t₁
  fst_eq : ∀ z : ℝ, |z| ≤ r → f i (t₀ + z) = e (point z z)
  snd_eq : ∀ z : ℝ, |z| ≤ r → withLines h f l (t₁ + z) = e (point 0 z)
  cylinder_slab : ∀ x ∈ crossingCylinder r, e x 2 ∈ Ioo (0 : ℝ) 1
  only : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, withLines h f a t ∈ e '' crossingCylinder r →
    (a = .inl i ∧ |t - t₀| ≤ r) ∨ (a = l ∧ |t - t₁| ≤ r)
  double : ∀ a b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, withLines h f a s = withLines h f b t →
    (a = b ∧ s = t) ∨ (a = .inl i ∧ s = t₀ ∧ b = l ∧ t = t₁) ∨
      (a = l ∧ s = t₁ ∧ b = .inl i ∧ t = t₀)

/-- The curves with the arc `i` pushed in the chart to the path `β`. -/
def pushedCurves (e : V → V) (f : Fin n → ℝ → V) (i : Fin n) (t₀ : ℝ) (β : ℝ → ℂ) :
    Fin n → ℝ → V :=
  update f i fun t => f i t +
    (e (point (β (t - t₀)) (t - t₀)) - e (point ((t - t₀ : ℝ) : ℂ) (t - t₀)))

theorem pushedCurves_of_ne {e : V → V} {f : Fin n → ℝ → V} {i j : Fin n} {t₀ : ℝ} (β : ℝ → ℂ)
    (hj : j ≠ i) : pushedCurves e f i t₀ β j = f j :=
  update_of_ne hj _ _

theorem pushedCurves_self (e : V → V) (f : Fin n → ℝ → V) (i : Fin n) (t₀ : ℝ) (β : ℝ → ℂ) :
    pushedCurves e f i t₀ β i = fun t =>
      f i t + (e (point (β (t - t₀)) (t - t₀)) - e (point ((t - t₀ : ℝ) : ℂ) (t - t₀))) :=
  update_self ..

namespace IsCrossing

variable {e : V → V} {δ r : ℝ} {f : Fin n → ℝ → V} {i : Fin n} {t₀ t₁ : ℝ} {l : Fin n ⊕ Fin h}
  (hc : IsCrossing e δ r f i t₀ l t₁) {β : ℝ → ℂ}

include hc

theorem contDiff_chart : ContDiff ℝ ∞ e := hc.isPositiveEmbedding.2.1.contDiff

omit hc in
theorem mem_cylinder (hβ : IsPassing r β) {z : ℝ} (hz : |z| ≤ r) :
    point (β z) z ∈ crossingCylinder r :=
  ⟨by simpa using hβ.norm_le z hz, by simpa using hz⟩

/-- Outside the crossing nothing is pushed. -/
theorem pushed_of_far (hends : ∀ z : ℝ, 3 * r / 4 ≤ |z| → β z = z) (j : Fin n) {t : ℝ}
    (ht : j ≠ i ∨ 3 * r / 4 ≤ |t - t₀|) : pushedCurves e f i t₀ β j t = f j t := by
  rcases eq_or_ne j i with rfl | hj
  · simp [pushedCurves_self, hends _ (ht.resolve_left (by simp))]
  · rw [pushedCurves_of_ne β hj]

theorem pushed_near (β : ℝ → ℂ) {t : ℝ} (ht : |t - t₀| ≤ r) :
    pushedCurves e f i t₀ β i t = e (point (β (t - t₀)) (t - t₀)) := by
  have h := hc.fst_eq (t - t₀) ht
  rw [add_sub_cancel] at h
  simp [pushedCurves_self, h]

theorem contDiff_pushed {β : ℝ → ℂ} (hβ : ContDiff ℝ ∞ β) (j : Fin n) :
    ContDiff ℝ ∞ (pushedCurves e f i t₀ β j) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [pushedCurves_self]
    have h : ContDiff ℝ ∞ fun t : ℝ => t - t₀ := contDiff_id.sub contDiff_const
    exact (hc.contDiff j).add ((hc.contDiff_chart.comp
      (contDiff_point.comp ((hβ.comp h).prodMk h))).sub (hc.contDiff_chart.comp
      (contDiff_point.comp ((Complex.ofRealCLM.contDiff.comp h).prodMk h))))
  · rw [pushedCurves_of_ne β hj]
    exact hc.contDiff j

theorem isVertical_pushed (hends : ∀ z : ℝ, 3 * r / 4 ≤ |z| → β z = z) :
    IsVertical δ (pushedCurves e f i t₀ β) := fun j t ht => by
  rw [hc.pushed_of_far hends j ?_, hc.vertical j t ht]
  refine .inr ?_
  have := hc.r_pos
  have := hc.fst_mem
  rcases ht with ht | ht
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- Pushed to a passing path the curves make a tangle. -/
theorem isTangleCurves_pushed (hβ : IsPassing r β) :
    IsTangleCurves h (pushedCurves e f i t₀ β) := by
  have hr := hc.r_pos
  have hinj : Injective e := hc.isPositiveEmbedding.1.injective
  refine ⟨hc.contDiff_pushed hβ.contDiff, fun j t ht => ?_, fun j t ht => ?_, ?_⟩
  · by_cases hn : j = i ∧ |t - t₀| < r
    · obtain ⟨rfl, hn⟩ := hn
      have hev : pushedCurves e f j t₀ β j =ᶠ[𝓝 t]
          fun t => e (point (β (t - t₀)) (t - t₀)) := by
        filter_upwards [
          (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt
          continuousAt_const hn] with u hu using hc.pushed_near β hu.le
      rw [hev.deriv_eq]
      set g : ℝ → V := fun t => point (β (t - t₀)) (t - t₀)
      have hg : ContDiff ℝ ∞ g := contDiff_point.comp
        ((hβ.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
          (contDiff_id.sub contDiff_const))
      have hd := (hc.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hg.differentiable (by simp) t).hasDerivAt
      rw [show deriv (fun t => e (g t)) t = _ from hd.deriv]
      intro e0
      have h2 := PureBraidClosure.fderiv_injective_of_isPositiveEmbedding hc.isPositiveEmbedding
        (g t) (a₁ := deriv g t) (a₂ := 0) (by rw [map_zero]; exact e0)
      have h3 := ((EuclideanSpace.proj 2 : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hg.differentiable (by simp) t).hasDerivAt).deriv
      rw [h2] at h3
      simp [g, comp_def] at h3
    · have hev : pushedCurves e f i t₀ β j =ᶠ[𝓝 t] f j := by
        rcases not_and_or.1 hn with hj | hn
        · exact Eventually.of_forall fun u => hc.pushed_of_far hβ.ends j (.inl hj)
        · filter_upwards [(continuous_abs.comp
            (continuous_id.sub continuous_const)).continuousAt.eventually_const_lt
            (show 3 * r / 4 < |t - t₀| by linarith [not_lt.1 hn])]
            with u hu using hc.pushed_of_far hβ.ends j (.inr hu.le)
      rw [hev.deriv_eq]
      exact hc.deriv_ne_zero j t ht
  · by_cases hn : j = i ∧ |t - t₀| ≤ r
    · obtain ⟨rfl, hn⟩ := hn
      rw [hc.pushed_near β hn]
      exact hc.cylinder_slab _ (mem_cylinder hβ hn)
    · rw [hc.pushed_of_far hβ.ends j ((not_and_or.1 hn).imp_right fun h' =>
        by linarith [not_le.1 h'])]
      exact hc.mem_slab j t ht
  -- no coincidences
  set g := pushedCurves e f i t₀ β
  have hcase : ∀ a t, (a = Sum.inl i ∧ |t - t₀| ≤ r ∧
      withLines h g a t = e (point (β (t - t₀)) (t - t₀))) ∨
      (¬(a = Sum.inl i ∧ |t - t₀| ≤ r) ∧ withLines h g a t = withLines h f a t) := fun a t => by
    by_cases hn : a = Sum.inl i ∧ |t - t₀| ≤ r
    · exact .inl ⟨hn.1, hn.2, by rw [hn.1]; exact hc.pushed_near β hn.2⟩
    · refine .inr ⟨hn, ?_⟩
      rcases a with j | j
      · exact hc.pushed_of_far hβ.ends j ((not_and_or.1 hn).imp (fun h' e' => h' (e' ▸ rfl))
          fun h' => by linarith [not_le.1 h'])
      · rfl
  have hmixed : ∀ s b t, t ∈ Icc (0 : ℝ) 1 → |s - t₀| ≤ r → ¬(b = Sum.inl i ∧ |t - t₀| ≤ r) →
      e (point (β (s - t₀)) (s - t₀)) ≠ withLines h f b t := fun s b t ht hs hb e' => by
    obtain ⟨rfl, htl⟩ :=
      (hc.only b t ht (e' ▸ mem_image_of_mem e (mem_cylinder hβ hs))).resolve_left hb
    have h := hc.snd_eq (t - t₁) htl
    rw [add_sub_cancel] at h
    exact hβ.ne_zero _ (point_inj.1 (hinj (e'.trans h))).1
  intro a b s hs t ht e'
  rcases hcase a s with ⟨rfl, hsa, ea⟩ | ⟨hsa, ea⟩ <;>
    rcases hcase b t with ⟨rfl, htb, eb⟩ | ⟨htb, eb⟩ <;> rw [ea, eb] at e'
  · exact ⟨rfl, by linarith [(point_inj.1 (hinj e')).2]⟩
  · exact absurd e' (hmixed s b t ht hsa htb)
  · exact absurd e'.symm (hmixed t a s hs htb hsa)
  · rcases hc.double a b s hs t ht e' with h' | ⟨h1, h2, -, -⟩ | ⟨-, -, h1, h2⟩
    · exact h'
    · exact absurd ⟨h1, by simpa [h2] using hr.le⟩ hsa
    · exact absurd ⟨h1, by simpa [h2] using hr.le⟩ htb

/-- The tangle pushed to a passing path. -/
def tangle (hβ : IsPassing r β) : SlabTangle n h :=
  ofCurves hc.δ_pos (hc.isVertical_pushed hβ.ends) (hc.isTangleCurves_pushed hβ)

/-- Joined paths give congruent tangles. -/
theorem isCongruent_of_passingJoined {β' : ℝ → ℂ} (hj : PassingJoined r β β') :
    (IsPassing r β ↔ IsPassing r β') ∧ ∀ (hβ : IsPassing r β) (hβ' : IsPassing r β'),
      IsCongruent 1 (hc.tangle hβ) (hc.tangle hβ') := by
  induction hj with
  | rel x y hxy =>
    obtain ⟨B, hB, hBp, rfl, rfl⟩ := hxy
    refine ⟨iff_of_true (hBp 0 (by simp)) (hBp 1 (by simp)), fun hx hy => .rel _ _ (.inr ?_)⟩
    refine joined_of_curves (Φ := fun u => pushedCurves e f i t₀ (B u)) hc.δ_pos (fun j => ?_)
      (fun u hu => hc.isVertical_pushed (hBp u hu).ends)
      (fun u hu => hc.isTangleCurves_pushed (hBp u hu)) (fun _ _ _ => rfl) fun _ _ _ => rfl
    rcases eq_or_ne j i with rfl | hj'
    · simp only [pushedCurves_self]
      have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - t₀ := contDiff_snd.sub contDiff_const
      exact ((hc.contDiff j).comp contDiff_snd).add ((hc.contDiff_chart.comp
        (contDiff_point.comp ((hB.comp (contDiff_fst.prodMk hd)).prodMk hd))).sub
        (hc.contDiff_chart.comp (contDiff_point.comp
          ((Complex.ofRealCLM.contDiff.comp hd).prodMk hd))))
    · simp only [pushedCurves_of_ne _ hj']
      exact (hc.contDiff j).comp contDiff_snd
  | refl x => exact ⟨Iff.rfl, fun hx _ => .refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => .symm _ _ (ih.2 hx hy)⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx hz =>
      .trans _ _ _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩

/-- The path that waits and the path that goes round differ by a clasp. -/
theorem isBoxMove_wait_loop (hw : IsPassing r (waitPath hc.r_pos))
    (hl : IsPassing r (loopPath hc.r_pos)) : IsBoxMove 1 (hc.tangle hw) (hc.tangle hl) := by
  have hr := hc.r_pos
  set a := r / 8 with ha
  have ha0 : 0 < a := by positivity
  have hinj : Injective e := hc.isPositiveEmbedding.1.injective
  set u : V := !₂[-(2 * a), 0, -(a / 2)]
  set b : V → V := fun x => e (u + a • x)
  have hb : Skein.IsPositiveEmbedding (standardOrientation 3) b :=
    BraidWord.isPositiveEmbedding_comp_homothety hc.isPositiveEmbedding u ha0
  have hcoord : ∀ w z, u + a • point w z =
      point ((a : ℂ) * (w - 2)) (a * (z - 1 / 2)) := fun w z => by
    ext c
    fin_cases c <;> simp [u, point] <;> ring
  have hmid : ∀ {z : ℝ}, z ∈ Icc (-1 : ℝ) 2 → |a * (z - 1 / 2)| ≤ r / 4 := fun {z} hz => by
    rw [abs_le]; constructor <;> nlinarith [hz.1, hz.2]
  have hcyl : ∀ x ∈ slotBox 2, u + a • x ∈ crossingCylinder r := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := hx
    norm_num at h0
    rw [← point_shadow x, hcoord]
    refine ⟨?_, by simpa using (hmid h2).trans (by linarith)⟩
    rw [shadow_point, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have h3 : ‖shadow x - 2‖ ≤ 3 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, shadow, Complex.re_ofNat, Complex.im_ofNat,
        sub_zero]
      have := abs_le.2 (show -2 ≤ x 0 - 2 ∧ x 0 - 2 ≤ 2 from
        ⟨by linarith [h0.1], by linarith [h0.2]⟩)
      have := abs_le.2 (show -1 ≤ x 1 ∧ x 1 ≤ 1 from h1)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 ha0.le]
  have hstrand : ∀ (p : Fin 2) (z : ℝ),
      BraidWord.strand ([] : BraidWord 2) p z = point ((((p : ℕ) : ℝ) + 1 : ℝ) : ℂ) z :=
        fun p z => by
    rw [BraidWord.strand_nil]; simp [point]
  have hslot : ∀ (p : Fin 2), ∀ z ∈ Icc (-1 : ℝ) 2,
      BraidWord.strand ([] : BraidWord 2) p z ∈ slotBox 2 := fun p z hz => by
    rw [BraidWord.strand_nil]
    fin_cases p <;> simp [slotBox, hz.1, hz.2]
  -- the parameters inside the box
  set tz : ℝ → ℝ := fun t => (t - t₀) / a + 1 / 2
  have htz : ∀ z, tz (t₀ + a * (z - 1 / 2)) = z := fun z => by
    simp [tz]; field_simp; ring
  obtain ⟨X, hX, hX0, hX1⟩ := exists_clasp_insertion (obst := if l.isRight then {1} else ∅)
    (by split_ifs <;> simp)
  refine ⟨0, BraidWord.brunnianWord 0, _, X, b, .inl .clasp, ?_, ?_, hX, ?_⟩
  · split_ifs <;> decide
  · split_ifs <;> simp
  -- the points of either tangle in the box
  have hpts : ∀ {β : ℝ → ℂ}, IsPassing r β → ∀ a', ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slotBox 2,
      withLines h (pushedCurves e f i t₀ β) a' t = b x →
      (a' = Sum.inl i ∧ tz t = x 2 ∧ (a : ℂ) * (shadow x - 2) = β (a * (x 2 - 1 / 2))) ∨
      (a' = l ∧ shadow x = 2) := fun {β} hβ a' t ht x hx e' => by
    have hx' : b x = e (point ((a : ℂ) * (shadow x - 2)) (a * (x 2 - 1 / 2))) := by
      rw [← hcoord, point_shadow]
    by_cases hn : a' = Sum.inl i ∧ |t - t₀| ≤ r
    · obtain ⟨rfl, hn⟩ := hn
      rw [hx'] at e'
      obtain ⟨h1, h2⟩ := point_inj.1 (hinj ((hc.pushed_near β hn).symm.trans e'))
      refine .inl ⟨rfl, ?_, by rw [← h2, h1]⟩
      simp only [tz, h2]; field_simp; ring
    · have hf : withLines h (pushedCurves e f i t₀ β) a' t = withLines h f a' t := by
        rcases a' with j | j
        · exact hc.pushed_of_far hβ.ends j ((not_and_or.1 hn).imp (fun h' e' => h' (e' ▸ rfl))
            fun h' => by linarith [not_le.1 h'])
        · rfl
      rw [hf] at e'
      obtain ⟨rfl, htl⟩ := (hc.only a' t ht (e' ▸ mem_image_of_mem e (hcyl x hx))).resolve_left hn
      have h := hc.snd_eq (t - t₁) htl
      rw [add_sub_cancel, e', hx'] at h
      refine .inr ⟨rfl, ?_⟩
      have h' := (point_inj.1 (hinj h)).1
      simpa [sub_eq_zero, ha0.ne'] using h'
  have hline : ∀ z ∈ Icc (-1 : ℝ) 2, ∀ β : ℝ → ℂ, IsPassing r β →
      withLines h (pushedCurves e f i t₀ β) l (t₁ + a * (z - 1 / 2)) = b (point 2 z) ∧
      t₁ + a * (z - 1 / 2) ∈ Icc (0 : ℝ) 1 := fun z hz β hβ => by
    have hm : |a * (z - 1 / 2)| ≤ r := (hmid hz).trans (by linarith)
    obtain ⟨hm1, hm2⟩ := abs_le.1 hm
    refine ⟨?_, by linarith [hc.snd_mem.1, hc.δ_pos], by linarith [hc.snd_mem.2, hc.δ_pos]⟩
    have h := hc.snd_eq _ hm
    show _ = e (u + a • _)
    rw [hcoord, sub_self, mul_zero, ← h]
    rcases l with j | j
    · rcases eq_or_ne j i with rfl | hj
      · refine hc.pushed_of_far hβ.ends j (.inr (le_of_not_gt fun hlt => ?_))
        have h' := hc.fst_eq (t₁ + a * (z - 1 / 2) - t₀) (by linarith)
        rw [add_sub_cancel] at h'
        obtain ⟨e1, e2⟩ := point_inj.1 (hinj (h'.symm.trans h))
        refine hc.ne.elim (fun h'' => h'' rfl) fun h'' => h'' ?_
        have : t₁ + a * (z - 1 / 2) - t₀ = 0 := by exact_mod_cast e1
        linarith
      · exact hc.pushed_of_far hβ.ends j (.inl hj)
    · rfl
  have hstrandP : ∀ z ∈ Icc (-1 : ℝ) 2, ∀ (β : ℝ → ℂ),
      pushedCurves e f i t₀ β i (t₀ + a * (z - 1 / 2)) =
        e (point (β (a * (z - 1 / 2))) (a * (z - 1 / 2)))
      ∧ t₀ + a * (z - 1 / 2) ∈ Icc (0 : ℝ) 1 := fun z hz β => by
    have hm : |a * (z - 1 / 2)| ≤ r := (hmid hz).trans (by linarith)
    obtain ⟨hm1, hm2⟩ := abs_le.1 hm
    refine ⟨?_, by linarith [hc.fst_mem.1, hc.δ_pos], by linarith [hc.fst_mem.2, hc.δ_pos]⟩
    rw [hc.pushed_near β (by rw [add_sub_cancel_left]; exact hm), add_sub_cancel_left]
  -- the box in either tangle
  have hbox : ∀ {β : ℝ → ℂ} (hβ : IsPassing r β) (c : ℝ → ℂ),
      (∀ z ∈ Icc (-1 : ℝ) 2, β (a * (z - 1 / 2)) = (a : ℂ) * (c z - 2)) →
      ∀ Y : Fin 2 → Set V, Y 0 = (fun z => point (c z) z) '' Icc (-1) 2 → Y 1 = slot (1 : Fin 2) →
      (∀ z ∈ Icc (-1 : ℝ) 2, point (c z) z ∈ slotBox 2) →
      (hc.tangle hβ).image ∩ b '' slotBox 2 =
        b '' ⋃ p ∉ (if l.isRight then {1} else ∅ : Finset (Fin 2)), Y p :=
    fun {β} hβ c hβc Y hY0 hY1 hcb => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hy, x, hx, rfl⟩
        obtain ⟨j, t, ht, e'⟩ := mem_iUnion.1 hy
        refine ⟨x, ?_, rfl⟩
        rcases hpts hβ (.inl j) t ht x hx e' with ⟨-, -, h2⟩ | ⟨h1, h2⟩
        · refine mem_iUnion₂.2 ⟨0, by split_ifs <;> simp, ?_⟩
          rw [hY0]
          refine ⟨x 2, hx.2.2, ?_⟩
          rw [hβc _ hx.2.2] at h2
          have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha0.ne') h2
          beta_reduce
          rw [← sub_left_inj.1 this, point_shadow]
        · refine mem_iUnion₂.2 ⟨1, by simp [← h1], ?_⟩
          rw [hY1]
          refine ⟨x 2, hx.2.2, ?_⟩
          rw [hstrand, show ((((1 : Fin 2) : ℕ) : ℝ) + 1 : ℝ) = 2 by norm_num]
          push_cast
          rw [← h2, point_shadow]
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
        fin_cases p
        · replace hxp : x ∈ Y 0 := hxp
          rw [hY0] at hxp
          obtain ⟨z, hz, rfl⟩ := hxp
          refine ⟨mem_iUnion.2 ⟨i, _, (hstrandP z hz β).2, ?_⟩, _, hcb z hz, rfl⟩
          show _ = e (u + a • _)
          rw [hcoord, ← hβc z hz]
          exact (hstrandP z hz β).1
        · replace hxp : x ∈ Y 1 := hxp
          rw [hY1] at hxp
          obtain ⟨z, hz, rfl⟩ := hxp
          refine ⟨?_, mem_image_of_mem b (hslot _ _ hz)⟩
          obtain ⟨h1, h2⟩ := hline z hz β hβ
          rcases l with j | j
          · refine mem_iUnion.2 ⟨j, _, h2, ?_⟩
            refine h1.trans ?_
            rw [hstrand]; norm_num
          · simp at hp
  refine ⟨hb, fun x hx => hc.cylinder_slab _ (hcyl x hx), ?_, ?_, ?_, fun j => ?_⟩
  · -- the fixed lines
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨j, hj0, hj1⟩, x, hx, rfl⟩
      have e' : withLines h (pushedCurves e f i t₀ (waitPath hr)) (.inr j) (b x 2) = b x := by
        ext c
        fin_cases c <;> simp [withLines, hj0, hj1]
      rcases hpts hw (.inr j) _ (Ioo_subset_Icc_self (hc.cylinder_slab _ (hcyl x hx))) x hx e'
        with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd h1 Sum.inr_ne_inl
      · refine mem_image_of_mem b (mem_iUnion₂.2 ⟨1, by simp [← h1], x 2, hx.2.2, ?_⟩)
        rw [hstrand, show ((((1 : Fin 2) : ℕ) : ℝ) + 1 : ℝ) = 2 by norm_num]
        push_cast
        rw [← h2, point_shadow]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      rcases l with j | j
      · simp at hp
      simp at hp
      subst hp
      obtain ⟨z, hz, rfl⟩ := hxp
      refine ⟨?_, mem_image_of_mem b (hslot _ _ hz)⟩
      have h1 := (hline z hz _ hw).1
      rw [hstrand, show ((((1 : Fin 2) : ℕ) : ℝ) + 1 : ℝ) = 2 by norm_num]
      push_cast
      rw [← h1]
      exact ⟨j, by simp [withLines], by simp [withLines]⟩
  · refine hbox hw (fun _ => 1) (fun z hz => ?_) slot ?_ rfl (fun z hz => ?_)
    · rw [waitPath_middle hr (hmid hz)]
      simp [ha]; ring
    · refine image_congr' fun z => ?_
      rw [hstrand]; simp
    · rw [show (1 : ℂ) = (((((0 : Fin 2) : ℕ) : ℝ) + 1 : ℝ) : ℂ) by simp, ← hstrand]
      exact hslot _ _ hz
  · refine hbox hl (fun z => 2 + twistDiff z) (fun z hz => ?_) X hX0 hX1 fun z hz => ?_
    · rw [loopPath_middle hr (hmid hz), ← ha, mul_div_cancel_left₀ _ ha0.ne', sub_add_cancel,
        add_sub_cancel_left]
    · obtain ⟨⟨h1, h2⟩, h3⟩ := twistDiff_bounds z
      rw [abs_le] at h3
      simp [slotBox, point]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩, hz⟩
  · -- outside the box
    have hpush : ∀ t, pushedCurves e f i t₀ (waitPath hr) j t ∉ b '' slotBox 2 ∨
        pushedCurves e f i t₀ (loopPath hr) j t ∉ b '' slotBox 2 →
        pushedCurves e f i t₀ (waitPath hr) j t = pushedCurves e f i t₀ (loopPath hr) j t :=
      fun t ht => by
      rcases eq_or_ne j i with rfl | hj
      · rcases lt_or_ge |t - t₀| (r / 16) with hlt | hge
        · exfalso
          have hm : tz t ∈ Icc (-1 : ℝ) 2 := by
            obtain ⟨h1, h2⟩ := abs_lt.1 hlt
            refine ⟨?_, ?_⟩ <;> simp only [tz] <;>
              nlinarith [div_mul_cancel₀ (t - t₀) ha0.ne']
          have hz : a * (tz t - 1 / 2) = t - t₀ := by simp [tz]; field_simp
          have hmem : ∀ β : ℝ → ℂ, ∀ c : ℂ, β (t - t₀) = (a : ℂ) * (c - 2) →
              point c (tz t) ∈ slotBox 2 → pushedCurves e f j t₀ β j t ∈ b '' slotBox 2 :=
            fun β c hβc hcb => ⟨_, hcb, by
              rw [hc.pushed_near β (by linarith)]
              show e (u + a • _) = _
              rw [hcoord, hz, ← hβc]⟩
          rcases ht with ht | ht
          · refine ht (hmem _ 1 ?_ ?_)
            · rw [waitPath_middle hr (by linarith)]
              simp [ha]; ring
            · simp [slotBox, point]; exact hm
          · refine ht (hmem _ (2 + twistDiff (tz t)) ?_ ?_)
            · rw [loopPath_middle hr (by linarith), ← ha, add_sub_cancel_left]
            · obtain ⟨⟨h1, h2⟩, h3⟩ := twistDiff_bounds (tz t)
              rw [abs_le] at h3
              simp [slotBox, point]
              exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩, hm⟩
        · simp [pushedCurves_self, loopPath_outside hr hge]
      · simp [pushedCurves_of_ne _ hj]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨⟨t, ht, rfl⟩, hout⟩
    · exact ⟨⟨t, ht, (hpush t (.inl hout)).symm⟩, hout⟩
    · exact ⟨⟨t, ht, hpush t (.inr hout)⟩, hout⟩

/-- Passing on the two sides gives congruent tangles. -/
theorem isCongruent {σ σ' : ℝ} (hσ : σ ∈ Ioc 0 r) (hσ' : σ' ∈ Ico (-r) 0) {γ γ' : SlabTangle n h}
    (hγ : γ.toFun = pushedCurves e f i t₀ (sidePath hc.r_pos σ))
    (hγ' : γ'.toFun = pushedCurves e f i t₀ (sidePath hc.r_pos σ')) : IsCongruent 1 γ γ' := by
  have hw := isPassing_waitPath hc.r_pos
  obtain ⟨h1, h1'⟩ :=
    hc.isCongruent_of_passingJoined (passingJoined_waitPath hc.r_pos hσ.1 hσ.2)
  obtain ⟨h2, h2'⟩ :=
    hc.isCongruent_of_passingJoined (passingJoined_loopPath hc.r_pos hσ'.2 hσ'.1)
  have hl : IsPassing r (loopPath hc.r_pos) := by
    refine ⟨hw.contDiff.mul (contDiff_twistDiff.comp ((contDiff_id.div_const _).add
      contDiff_const)).neg, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
    · rw [loopPath_outside hc.r_pos (by linarith [hc.r_pos]), hw.ends z hz]
    · refine le_trans ?_ (hw.norm_le z hz)
      rw [loopPath, norm_mul, norm_neg]
      refine mul_le_of_le_one_right (norm_nonneg _) ((norm_sub_le _ _).trans ?_)
      simp [Complex.norm_exp]
      norm_num
    · refine mul_ne_zero (hw.ne_zero z) (neg_ne_zero.2 ?_)
      simpa using diff_ne_zero (z / (r / 8) + 1 / 2) (s := 1) (by simp)
  have hg : γ = hc.tangle (h1.2 hw) := by
    cases γ; cases hγ; rfl
  have hg' : γ' = hc.tangle (h2.2 hl) := by
    cases γ'; cases hγ'; rfl
  rw [hg, hg']
  exact .trans _ _ _ (h1' _ hw)
    (.trans _ _ _ (.rel _ _ (.inl (hc.isBoxMove_wait_loop hw hl))) (.symm _ _ (h2' _ hl)))

end IsCrossing

end Canon.SlabTangle
