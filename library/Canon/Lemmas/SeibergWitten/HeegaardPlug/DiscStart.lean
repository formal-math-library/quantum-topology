/-
Families of paths of pairs whose zeros tend to a given disc, and their phases.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Level
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPhase
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences

/-!
# Paths that follow a given disc

## Main definitions

* `SeibergWitten.HeegaardPlug.IsDiscStart`: families of paths that follow a disc.
* `SeibergWitten.HeegaardPlug.squeezedDisc`: the map of the strip that they follow.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscStart.eventually_hasLogOn_div`: the phases of two members.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_eventually_hasLogOn_div`: the phases of
  solutions relative to the members.
-/

open Complex ContinuousLog EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory
open Metric Set FloerAnalysis.GenericCurves SeibergWitten.LargeField SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- For large `r` the zeros of the spinors of the paths `w r` are near the points of the map `q` of
the strip, on the pages near the middle page and also near the ends `y` and `x`. -/
structure IsDiscStart {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) (d : M → Fin 3 → ℝ)
    (y x : SymmetricProductSpace S g) (q : ℂ → SymmetricProductSpace S g)
    (w : ℝ → ℝ → MonopoleFloer.Field M) : Prop where
  followsPoints (s : ℝ) (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) (K : Set S) (hK : IsClosed K)
    (hK0 : c.symm 0 ∉ K) : FollowsPoints atTop (fun _ => F.toExactField) d F.pageMap s univ K
      (tuplePoints fun t => q (s + t * I)) w
  eventually_isClear (A : Set S) (hA : IsClosed A) (hA1 : Disjoint A (c.symm '' closedBall 0 1))
    (hy : ∀ p ∈ points y, p ∉ A) (hx : ∀ p ∈ points x, p ∉ A) (R : ℝ)
    (h : ∀ t, R ≤ |t| → ∀ s ∈ Icc (3 / 8 : ℝ) (5 / 8), ∀ p ∈ points (q (s + t * I)), p ∉ A) :
    ∀ᶠ r in atTop, ∀ t, R ≤ |t| → F.IsClear d A (w r t)

omit [ChartedSpace ℂ S] in
/-- A disc is continuous along the lines of the strip. -/
theorem continuous_stripForm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) :
    Continuous fun t => stripForm u (s, t) :=
  (StripDisc.continuousOn_stripForm u).comp_continuous (by fun_prop) fun _ => ⟨hs, trivial⟩

/-- The disc `u` as a map of a strip whose edges are the lines `re ζ = e` and `re ζ = 1 - e`. -/
def squeezedDisc (e : ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) :
    ℂ → SymmetricProductSpace S g :=
  narrowDisc e 0 fun ζ => stripForm u (ζ.re, ζ.im)

omit [ChartedSpace ℂ S] in
theorem squeezedDisc_add_mul_I (e s t : ℝ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) :
    squeezedDisc e u (s + t * I) = stripForm u ((s - e) / (1 - 2 * e), t / (1 - 2 * e)) := by
  have h : ((s + t * I - (e - 0 : ℝ)) / (1 - 2 * e + 2 * 0 : ℝ) : ℂ) =
      ((s - e) / (1 - 2 * e) : ℝ) + (t / (1 - 2 * e) : ℝ) * I := by
    push_cast
    ring
  rw [squeezedDisc, narrowDisc, h]
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add]

omit [ChartedSpace ℂ S] in
/-- Near the ends of the strip the points of nearby discs do not lie in a given closed set. -/
theorem exists_eventually_forall_notMem_points {Tα Tβ : Set (SymmetricProductSpace S g)}
    {y x : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk Tα Tβ y x u) {A : Set S} (hA : IsClosed A) (hy : ∀ p ∈ points y, p ∉ A)
    (hx : ∀ p ∈ points x, p ∉ A) : ∃ R : ℝ, ∀ᶠ v in 𝓝 u, ∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ points (stripForm v (s, t)), p ∉ A := by
  have hO : IsOpen (SymmetricProductSpace.mk '' univ.pi fun _ : Fin g => Aᶜ) :=
    isOpenQuotientMap_mk.isOpenMap _ (isOpen_set_pi finite_univ fun _ _ => hA.isOpen_compl)
  have hOA {q : SymmetricProductSpace S g} :
      q ∈ SymmetricProductSpace.mk '' univ.pi (fun _ : Fin g => Aᶜ) ↔ ∀ p ∈ points q, p ∉ A := by
    constructor
    · rintro ⟨q, hq, rfl⟩ p hp
      obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
      exact hq i trivial
    · intro hq
      obtain ⟨q, rfl⟩ := isOpenQuotientMap_mk.surjective q
      exact ⟨q, fun i _ => hq _ (mem_points_mk.2 ⟨i, rfl⟩), rfl⟩
  obtain ⟨R, hR⟩ := exists_eventually_forall_stripForm_mem hu hO (hOA.2 hy) (hOA.2 hx)
  exact ⟨R, by simpa only [hOA] using hR⟩

omit [ChartedSpace ℂ S] in
/-- Squeezed discs leave a set at the same time. -/
theorem notMem_of_mem_points_squeezedDisc {e R : ℝ} (he : e ∈ Icc (0 : ℝ) (1 / 4)) {A : Set S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (h : ∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ points (stripForm u (s, t)), p ∉ A) (t : ℝ)
    (ht : R ≤ |t|) (s : ℝ) (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) (p : S)
    (hp : p ∈ points (squeezedDisc e u (s + t * I))) : p ∉ A := by
  have he' : 0 < 1 - 2 * e := by linarith [he.2]
  rw [squeezedDisc_add_mul_I] at hp
  refine h _ (ht.trans ?_) _ ⟨div_nonneg (by linarith [hs.1, he.2]) he'.le,
    (div_le_one he').2 (by linarith [hs.2, he.2])⟩ p hp
  rw [abs_div, abs_of_pos he']
  exact le_div_self (abs_nonneg t) he' (by linarith [he.1])

variable [T2Space M] [CompactSpace M] [CompactSpace S] [RiemannSurface S] [Nonempty S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {d : M → Fin 3 → ℝ}
  {A : Set S} {y x : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {Tα : Set (SymmetricProductSpace S g)}

/-- **The phases of two members** of a family that follows a disc. -/
theorem IsDiscStart.eventually_hasLogOn_div (hF : IsThinning F) {n : ℕ} (hn : (F n).IsThin)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
    {w : ℝ → ℝ → MonopoleFloer.Field M} {e : ℝ} (he : e ∈ Icc (0 : ℝ) (1 / 4))
    (hw : IsDiscStart (F n) d y x (squeezedDisc e u) w)
    (hu : IsWhitneyDisk Tα (torus fun j => range (b j)) y x u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hb : ∀ j, c.symm 0 ∉ range (b j)) (hy0 : c.symm 0 ∉ points y) (hx0 : c.symm 0 ∉ points x)
    (hA : IsClosed A) (hA1 : Disjoint A (c.symm '' closedBall 0 1)) (hy : ∀ p ∈ points y, p ∉ A)
    (hx : ∀ p ∈ points x, p ∉ A) {R : ℝ}
    (h : ∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ points (stripForm u (s, t)), p ∉ A) :
    ∀ᶠ r in atTop ×ˢ atTop, HasLogOn (fun p => (F n).pagePhase d (w r.1 R) (w r.2 R) p /
      (F n).pagePhase d (w r.1 (-R)) (w r.2 (-R)) p) A := by
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  have he' : 0 < 1 - 2 * e := by linarith [he.2]
  obtain ⟨s', hs', h1⟩ := exists_forall_notMem_points hu hh hb countable_empty (r := 3 / 8)
    (r' := 5 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hs01 : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  obtain ⟨K, hK, hK0, hAK, hKu⟩ := exists_isClosed_forall_mem_interior hu hs01 hA hA0 hy0 hx0
    fun t => (h1 t).2
  -- the line of the squeezed disc
  set s := e + (1 - 2 * e) * s' with hs0
  have hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8) := ⟨by nlinarith [hs'.1, he.1, he.2],
    by nlinarith [hs'.2, he.1, he.2]⟩
  have hq (t : ℝ) : squeezedDisc e u (s + t * I) = stripForm u (s', t / (1 - 2 * e)) := by
    rw [squeezedDisc_add_mul_I, hs0, add_sub_cancel_left, mul_div_cancel_left₀ _ he'.ne']
  have h2 := hw.followsPoints s hs K hK hK0
  have h5 := notMem_of_mem_points_squeezedDisc he h
  have h3 := hw.eventually_isClear A hA hA1 hy hx R h5
  have h4 (t : ℝ) (ht : R ≤ |t|) (p) (hp : p ∈ A) :
      tuplePoints (fun t => squeezedDisc e u (s + t * I)) t p = 0 :=
    tuplePoints_eq_zero.2 fun h6 => h5 t ht s hs p h6 hp
  have hqc : Continuous fun t : ℝ => squeezedDisc e u (s + t * I) := by
    simp only [hq]
    exact (continuous_stripForm hs01 u).comp (continuous_id.div_const _)
  have hR1 : R ≤ |R| := le_abs_self R
  have hR2 : R ≤ |-R| := by rwa [abs_neg]
  rw [hF.pageMap_eq] at h2
  exact hF.eventually_hasLogOn_div (φ := fun _ => n) (.of_forall fun _ => hn) (fun p hp t ht =>
    ⟨(F n).field, (F n).contMDiff, _, (F n).isClosed_handles.isOpen_compl.mem_nhds
      (hF.page_eq n ▸ hn p hp t ht), .of_forall fun _ y hy => ⟨rfl, (F n).dotProduct_self y hy⟩⟩)
    hd hd1 hs hK hK0 hqc (fun t p hp => hKu _ p (hq t ▸ hp)) hA hAK hA1 (h2.comp tendsto_fst)
    (h2.comp tendsto_snd) (h4 _ hR2) (h4 _ hR1) ((h3.prod_mk h3).mono fun r hr =>
      ⟨hr.1 _ hR2, hr.1 _ hR1, hr.2 _ hR2, hr.2 _ hR1⟩)

omit [T2Space M] [CompactSpace M] [Nonempty S] in
/-- If families of paths follow nearby discs, then they follow the disc in the limit. -/
theorem IsThinning.followsPoints_curry (hF : IsThinning F) {s : ℝ}
    (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) {K : Set S} (hK : IsClosed K) (hK0 : c.symm 0 ∉ K)
    {C : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {κ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ → ℝ → MonopoleFloer.Field M}
    {e : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ}
    (hw : ∀ᶠ v in 𝓝[C] u, Tendsto (e v) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, IsDiscStart (F n) d y x (squeezedDisc (e v n) v) (w v n)) :
    FollowsPoints ((𝓝[C] u).curry (atTop.curry atTop)) (fun i : _ × ℕ × ℝ => (F i.2.1).toExactField)
      d (F 0).pageMap s univ K (tuplePoints fun t => stripForm u (s, t))
        fun i => w i.1 i.2.1 i.2.2 := by
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 (v) (hv : Tendsto (e v) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, IsDiscStart (F n) d y x (squeezedDisc (e v n) v) (w v n)) :
      FollowsPoints (atTop.curry atTop) (fun i => (F i.1).toExactField) d (F 0).pageMap s univ K
        (tuplePoints fun t => stripForm v (s, t)) fun i => w v i.1 i.2 := by
    refine FollowsPoints.curry_points (G := fun i => (F i.1).toExactField)
      (z := fun i => w v i.1 i.2) (v := fun n t => squeezedDisc (e v n) v (s + t * I))
      (v' := fun t => stripForm v (s, t)) isClosed_univ hK (fun t _ => ?_)
      (hv.2.mono fun n hn => hF.pageMap_eq n ▸ hn.followsPoints s hs K hK hK0)
    simp only [squeezedDisc_add_mul_I]
    have h2 : ContinuousAt (stripForm v) (s, t) := (StripDisc.continuousOn_stripForm v).continuousAt
      (prod_mem_nhds (Icc_mem_nhds hs'.1 hs'.2) univ_mem)
    have h3 : Tendsto (fun y : ℕ × ℝ => e v y.1) (atTop ×ˢ 𝓝 t) (𝓝 0) := hv.1.comp tendsto_fst
    have h4 := (h3.const_mul 2).const_sub 1
    have h5 := ((h3.const_sub s).div h4 (by norm_num)).prodMk_nhds
      (tendsto_snd.div h4 (by norm_num))
    rw [mul_zero, sub_zero, sub_zero, div_one, div_one] at h5
    exact h2.tendsto.comp h5
  exact FollowsPoints.curry_points (G := fun i : _ × ℕ × ℝ => (F i.2.1).toExactField)
    (z := fun i => w i.1 i.2.1 i.2.2) (v := fun v t => stripForm v (s, t))
    (v' := fun t => stripForm u (s, t)) isClosed_univ hK
    (fun t _ => (tendsto_stripForm (Ioo_subset_Icc_self hs') u t).mono_left
      (prod_mono nhdsWithin_le_nhds le_rfl))
    (hw.mono h1)

omit [T2Space M] [CompactSpace M] [CompactSpace S] [RiemannSurface S] [Nonempty S] in
/-- Near their ends families of paths that follow nearby discs have no zeros over a closed set. -/
private theorem eventually_isClear_curry
    {C : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ → ℝ → MonopoleFloer.Field M}
    {e : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ} (hA : IsClosed A)
    (hA1 : Disjoint A (c.symm '' closedBall 0 1)) (hy : ∀ p ∈ points y, p ∉ A)
    (hx : ∀ p ∈ points x, p ∉ A) {R : ℝ}
    (hw : ∀ᶠ v in 𝓝[C] u, (∀ n, 0 ≤ e v n) ∧ Tendsto (e v) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, IsDiscStart (F n) d y x (squeezedDisc (e v n) v) (w v n))
    (h : ∀ᶠ v in 𝓝[C] u, ∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ points (stripForm v (s, t)), p ∉ A) :
    ∀ᶠ i in (𝓝[C] u).curry (atTop.curry atTop), ∀ t, R ≤ |t| →
      (F i.2.1).IsClear d A (w i.1 i.2.1 i.2.2 t) :=
  eventually_curry_iff.2 ((hw.and h).mono fun v ⟨⟨h1, h2, h3⟩, hv⟩ => eventually_curry_iff.2
    ((h3.and (h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))).mono fun n hn =>
      hn.1.eventually_isClear A hA hA1 hy hx R
        (notMem_of_mem_points_squeezedDisc ⟨h1 n, hn.2⟩ hv)))

variable [MeasurableSpace M] [BorelSpace M] {A' : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {l k : ℕ}

omit [Nonempty S] in
/-- Where the limit has no points the spinors have no zeros. -/
theorem IsPlugSequence.eventually_isClear (h : IsPlugSequence F A' D P)
    (hL : HasLimit P (F 0) N B E) (hA : IsClosed A) (hA1 : Disjoint A (c.symm '' closedBall 0 1))
    {t : ℝ} (h0 : ∀ s ∈ Icc (3 / 8 : ℝ) (5 / 8), ∀ p ∈ A, N (s + t * I) p = 0) :
    ∀ᶠ n in atTop, (F n).IsClear P.direction A (P.path n t) := by
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  have h1 : ∀ᶠ n in atTop, ∀ q ∈ A ×ˢ Icc (11 / 8 : ℝ) (13 / 8),
      (t, (F 0).page q) ∉ P.smallSet n := by
    refine (Eventually.curry ((hA.isCompact.prod isCompact_Icc).mem_prod_nhdsSet_of_forall
      (s := {y | (t, (F 0).page y.2) ∉ P.smallSet y.1}) fun q hq => ?_)).mono
        fun n hn q hq => hn.self_of_nhdsSet q hq
    have h2 : q ∈ (F 0).page.source := (F 0).mk_mem_source (fun h => hA0 (h ▸ hq.1))
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    let ζ : ℂ := (2 - q.2 : ℝ) + t * I
    have h3 : 2 - ζ.re = q.2 := by simp [ζ]
    have h4 : (F 0).pageMap (ζ, q.1) = (t, (F 0).page q) := by
      refine Prod.ext ?_ (congrArg (fun s => (F 0).page (q.1, s)) h3)
      change ζ.im - (F 0).height q.1 = t
      rw [(F 0).height_eq_zero _ fun h => disjoint_left.1 hA1 hq.1 h]
      simp [ζ]
    have h5 : ((ζ, q.1).2, 2 - (ζ, q.1).1.re) ∈ (F 0).page.source := by
      change (q.1, 2 - ζ.re) ∈ _
      rwa [h3]
    have h6 := ((hL.page _ h5).eq_zero_iff (h.isSteadyAt (.inl (.inl ((F 0).page.map_source h5))))
      (h.isBoxAt_pageMap (q := (ζ, q.1)) h5).map_nhds).1 (h0 _ ⟨by linarith [hq.2.2],
        by linarith [hq.2.1]⟩ _ hq.1)
    rw [h4] at h6
    exact (tendsto_fst.prodMk ((tendsto_const_nhds.prodMk_nhds
      ((F 0).page.continuousAt h2)).comp tendsto_snd)).eventually h6
  filter_upwards [h1, h.eventually_isSmoothFamily] with n h1 h2
  refine ⟨h2.2.continuous.comp (Continuous.prodMk_right t), fun p hp t' ht' => ?_⟩
  have h3 := alphaPart_ne_zero_of_notMem_smallSet (P.direction_eq n) (h1 (p, t') ⟨hp, ht'⟩)
  rwa [h.field_eq, ← h.isThinning.page_eq n] at h3

/-- **The phases of solutions relative to families that follow nearby discs** are the same on both
sides of the limit disc. -/
theorem IsPlugSequence.exists_eventually_hasLogOn_div (hD : IsPlugDiagram a b c T)
    (h : IsPlugSequence F A' D P) (hL : HasLimit P (F 0) N B E)
    (hN : IsLevel (c.symm 0) a b N u y x l k) (hA : IsClosed A)
    (hA1 : Disjoint A (c.symm '' closedBall 0 1)) (hy : ∀ p ∈ points y, p ∉ A)
    (hx : ∀ p ∈ points x, p ∉ A) (hy0 : c.symm 0 ∉ points y) (hx0 : c.symm 0 ∉ points x)
    {C : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {κ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ → ℝ → MonopoleFloer.Field M}
    {e : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) → ℕ → ℝ}
    (hw : ∀ᶠ v in 𝓝[C] u, (∀ n, 0 ≤ e v n) ∧ Tendsto (e v) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, IsDiscStart (F n) P.direction y x (squeezedDisc (e v n) v) (w v n)) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, (∀ᶠ n in atTop, (F n).IsClear P.direction A (P.path n R) ∧
      (F n).IsClear P.direction A (P.path n (-R))) ∧ ∀ᶠ v in 𝓝[C] u,
        (∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ points (stripForm v (s, t)), p ∉ A) ∧
        ∀ᶠ n in atTop, ∀ᶠ r in atTop, HasLogOn (fun p =>
          (F n).pagePhase P.direction (P.path n R) (w v n r R) p /
            (F n).pagePhase P.direction (P.path n (-R)) (w v n r (-R)) p) A := by
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  obtain ⟨R₁, hR₁⟩ := exists_eventually_forall_notMem_points hN.isWhitneyDisk hA hy hx
  obtain ⟨R₂, hR₂⟩ := (hN.finite.image fun ζ => |ζ.im|).bddAbove
  refine ⟨max R₁ (R₂ + 1), fun R hR => ?_⟩
  have hR' := max_le_iff.1 hR
  have hI {s : ℝ} (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) : s ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI' {s : ℝ} (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) (t : ℝ) :
      (s + t * I : ℂ) ∈ Complex.HadamardThreeLines.verticalStrip 0 1 := by
    change (s + t * I : ℂ).re ∈ Ioo 0 1
    simpa using And.intro (by linarith [hs.1]) (by linarith [hs.2])
  have hR1 : R ≤ |R| := le_abs_self R
  have hR2 : R ≤ |-R| := by rwa [abs_neg]
  have h0 {s t : ℝ} (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) (ht : ∀ p, N (s + t * I) p ≠ ⊤) (p : S) :
      N (s + t * I) p = tuplePoints (fun t => stripForm u (s, t)) t p := by
    rw [← hN.count_eq _ (hI' hs t) ht p]
    simp [tuplePoints]
  have h1 {t : ℝ} (ht : R ≤ |t|) (s) (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) (p) (hp : p ∈ A) :
      N (s + t * I) p = 0 := by
    rw [h0 hs fun p hp => ?_, tuplePoints_eq_zero.2 fun h => hR₁.self_of_nhds t (hR'.1.trans ht) s
      (hI hs) p h hp, Nat.cast_zero]
    have h2 := hR₂ ⟨_, ⟨hI' hs t, p, hp⟩, rfl⟩
    simp only [add_im, ofReal_im, mul_im, I_im, ofReal_re, I_re] at h2
    norm_num at h2
    linarith
  have h2 := h.eventually_isClear hL hA hA1 (h1 hR1)
  have h3 := h.eventually_isClear hL hA hA1 (h1 hR2)
  refine ⟨h2.and h3, ?_⟩
  -- a line without the basepoint and without whole pages
  obtain ⟨s, hs, h4⟩ := exists_forall_notMem_points hN.isWhitneyDisk hN.isHolomorphicDisk
    (fun j h => disjoint_left.1 (hD.disjoint_upper j) h ⟨0, by simp, rfl⟩) hN.finite.countable
    (r := 3 / 8) (r' := 5 / 8) (by norm_num) (by norm_num) (by norm_num)
  replace hs := Ioo_subset_Icc_self hs
  obtain ⟨K, hK, hK0, hAK, hKu⟩ := exists_isClosed_forall_mem_interior hN.isWhitneyDisk (hI hs) hA
    hA0 hy0 hx0 fun t => (h4 t).2
  have h5 := h.followsPoints hL (x := s) (J := univ) (K := K) (fun p hp => (F 0).mk_mem_source
    (fun h => hK0 (h ▸ hp)) ⟨by linarith [hs.2], by linarith [hs.1]⟩) fun t _ p _ =>
      h0 hs (fun p hp => (h4 t).1 ⟨hI' hs t, p, hp⟩) p
  let m : Filter (C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) × ℕ × ℝ) :=
    (𝓝[C] u).curry (atTop.curry atTop)
  have h6 : Tendsto (fun i => i.2.1) m atTop := tendsto_atTop.2 fun n₀ => eventually_curry_iff.2
    (.of_forall fun v => eventually_curry_iff.2 ((eventually_ge_atTop n₀).mono fun n hn =>
      .of_forall fun r => hn))
  have h7 : ∀ᶠ v in 𝓝[C] u, ∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ points (stripForm v (s, t)), p ∉ A :=
    (hR₁.filter_mono nhdsWithin_le_nhds).mono fun v hv t ht s hs => hv t (hR'.1.trans ht) s hs
  have h8 := h.isThinning.followsPoints_curry (κ := κ) hs hK hK0 (hw.mono fun v hv => hv.2)
  have h9 : FollowsPoints m (fun i => (F i.2.1).toExactField) P.direction (F 0).pageMap s univ K
      (tuplePoints fun t => stripForm u (s, t)) fun i => P.path i.2.1 := by
    have h9 := h5.comp h6
    rwa [show P.field = fun n => (F n).toExactField from funext h.field_eq] at h9
  have h10 {t : ℝ} (ht : R ≤ |t|) (p) (hp : p ∈ A) :
      tuplePoints (fun t => stripForm u (s, t)) t p = 0 :=
    tuplePoints_eq_zero.2 fun h => hR₁.self_of_nhds t (hR'.1.trans ht) s (hI hs) p h hp
  have h11 := eventually_isClear_curry hA hA1 hy hx hw h7
  have h12 := h.isThinning.eventually_hasLogOn_div (φ := fun i => i.2.1) (l := m)
    (h6.eventually (h.isThinning.eventually_isThin hD.lt)) (fun p hp t ht => by
      obtain ⟨v, hv, U, hU, h12⟩ := h.isThinning.exists_eventually_field_eq (y := (F 0).page (p, t))
        ((F 0).page.map_source ((F 0).mk_mem_source hp ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ⟨v, hv, U, hU, h6.eventually h12⟩)
    P.contMDiff_direction P.direction_self hs hK hK0 (continuous_stripForm (hI hs) u) hKu hA hAK hA1
    h9 h8 (h10 hR2) (h10 hR1) (((h6.eventually h2).and ((h6.eventually h3).and h11)).mono fun i hi =>
      ⟨hi.2.1, hi.1, hi.2.2 _ hR2, hi.2.2 _ hR1⟩)
  exact h7.and ((eventually_curry_iff.1 h12).mono fun v hv => eventually_curry_iff.1 hv)

end SeibergWitten.HeegaardPlug
