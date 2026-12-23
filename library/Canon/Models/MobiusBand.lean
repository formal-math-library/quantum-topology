import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Calculus.FDeriv.Mul

open Set Topology Manifold Module Filter
open scoped ContDiff

noncomputable section

namespace Canon.Models.MobiusBand

/-- The deck map `(t, y) ↦ (t + n, (-1)^n y)`. Ours. Witness: uncited. -/
def deck (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + n, (-1 : ℝ) ^ n * p.2)

/-- Deck maps compose by adding their indices. Ours. Witness: uncited. -/
theorem deck_deck (m n : ℤ) (p : ℝ × ℝ) : deck m (deck n p) = deck (n + m) p := by
  refine Prod.ext ?_ ?_
  · simp [deck]; ring
  · simp only [deck]; rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

/-- The deck map of index `0` is the identity. Ours. Witness: uncited. -/
theorem deck_zero (p : ℝ × ℝ) : deck 0 p = p := by simp [deck]

/-- Every deck map is continuous. Ours. Witness: uncited. -/
theorem continuous_deck (n : ℤ) : Continuous (deck n) := by unfold deck; fun_prop

/-- Every deck map is smooth. Ours. Witness: uncited. -/
theorem contDiff_deck (n : ℤ) : ContDiff ℝ ∞ (deck n) := by unfold deck; fun_prop

/-- The deck relation: `p ∼ q` iff `q = deck n p` for some integer `n`. Ours. Witness: uncited. -/
def setoid : Setoid (ℝ × ℝ) where
  r p q := ∃ n : ℤ, q = deck n p
  iseqv := ⟨fun p => ⟨0, (deck_zero p).symm⟩,
    fun ⟨n, h⟩ => ⟨-n, by rw [h, deck_deck, add_neg_cancel, deck_zero]⟩,
    fun ⟨m, h⟩ ⟨n, h'⟩ => ⟨m + n, by rw [h', h, deck_deck]⟩⟩

/-- The open Möbius band `ℝ × ℝ / (t, y) ∼ (t + n, (-1)^n y)`. Ours. Witness: uncited. -/
def Band : Type := Quotient setoid

/-- The quotient topology of the band. Ours. Witness: uncited. -/
instance : TopologicalSpace Band := inferInstanceAs (TopologicalSpace (Quotient setoid))

/-- The quotient map `ℝ × ℝ → Band`. Ours. Witness: uncited. -/
def mk : ℝ × ℝ → Band := Quotient.mk setoid

/-- Two points have the same image iff a deck map carries one to the other. Ours.
Witness: uncited. -/
theorem mk_eq_mk {p q : ℝ × ℝ} : mk p = mk q ↔ ∃ n : ℤ, q = deck n p := Quotient.eq

/-- The quotient map is continuous. Ours. Witness: uncited. -/
theorem continuous_mk : Continuous mk := continuous_quotient_mk'

/-- The quotient map is open: the saturation of an open set is a union of deck images. Ours.
Witness: uncited. -/
theorem isOpenMap_mk : IsOpenMap mk := fun U hU => by
  have hq : IsQuotientMap mk := isQuotientMap_quotient_mk'
  refine hq.isOpen_preimage.1 ?_
  have : mk ⁻¹' (mk '' U) = ⋃ n : ℤ, deck n ⁻¹' U := by
    ext q; simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨n, rfl⟩ := mk_eq_mk.1 h
      exact ⟨-n, by rwa [deck_deck, add_neg_cancel, deck_zero]⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, hn, mk_eq_mk.2 ⟨-n, by rw [deck_deck, add_neg_cancel, deck_zero]⟩⟩
  rw [this]; exact isOpen_iUnion fun n => hU.preimage (continuous_deck n)

/-- The strip `(a - 1/2, a + 1/2) × ℝ`. Ours. Witness: uncited. -/
def strip (a : ℝ) : Set (ℝ × ℝ) := Ioo (a - 1/2) (a + 1/2) ×ˢ univ

/-- Every strip is open. Ours. Witness: uncited. -/
theorem isOpen_strip (a : ℝ) : IsOpen (strip a) := isOpen_Ioo.prod isOpen_univ

/-- The quotient map is injective on every strip (a strip has width `1`). Ours.
Witness: uncited. -/
theorem injOn_mk (a : ℝ) : InjOn mk (strip a) := by
  intro p hp q hq h
  obtain ⟨n, rfl⟩ := mk_eq_mk.1 h
  have h1 := hp.1; have h2 := hq.1
  simp only [deck, mem_Ioo] at h1 h2
  have hn : n = 0 := by
    have e1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [h1.1, h2.2]
    have e2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.2, h2.1]
    have := Int.cast_lt.1 e1; have := Int.cast_lt.1 e2; omega
  rw [hn, deck_zero]

/-- The chart at `a`: the inverse of `mk` on `strip a`. Ours. Witness: uncited. -/
def chart (a : ℝ) : OpenPartialHomeomorph Band (ℝ × ℝ) :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict ((injOn_mk a).toPartialEquiv mk (strip a))
    continuous_mk.continuousOn (isOpenMap_mk.domRestrict (isOpen_strip a)) (isOpen_strip a)).symm

/-- The atlas of strip charts; the chart at `q` is centred at the first coordinate of the chosen
representative of `q`. Ours. Witness: uncited. -/
instance : ChartedSpace (ℝ × ℝ) Band where
  atlas := range chart
  chartAt q := chart (Quotient.out q).1
  mem_chart_source q := ⟨Quotient.out q, ⟨⟨by linarith, by linarith⟩, trivial⟩,
    Quotient.out_eq q⟩
  chart_mem_atlas q := mem_range_self _

/-- The chart at `a` inverts `mk` on the strip. Ours. Witness: uncited. -/
theorem chart_mk (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip a) : chart a (mk p) = p :=
  (chart a).right_inv hp

/-- The band is a smooth manifold over `𝓘(ℝ, ℝ × ℝ)`: transitions are locally deck maps. Ours.
Witness: uncited. -/
instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Band := isManifold_of_contDiffOn _ _ _ (by
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.id_comp, Function.comp_id]
  intro x hx
  obtain ⟨-, p, hp, hpx⟩ := hx
  obtain ⟨n, rfl⟩ := mk_eq_mk.1 hpx
  have hx' : deck (-n) (deck n p) ∈ strip b := by rwa [deck_deck, add_neg_cancel, deck_zero]
  refine ContDiffAt.contDiffWithinAt ((contDiff_deck (-n)).contDiffAt.congr_of_eventuallyEq ?_)
  filter_upwards [((isOpen_strip b).preimage (continuous_deck (-n))).mem_nhds hx'] with y hy
  show chart b (mk y) = deck (-n) y
  rw [show mk y = mk (deck (-n) y) from mk_eq_mk.2 ⟨-n, rfl⟩, chart_mk b hy])

/-- The linear part of `deck n`: `diag(1, (-1)^n)`. Ours. Witness: uncited. -/
def lin (n : ℤ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (((-1 : ℝ) ^ n) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `deck n` has derivative `lin n` everywhere. Ours. Witness: uncited. -/
theorem hasFDerivAt_deck (n : ℤ) (p : ℝ × ℝ) : HasFDerivAt (deck n) (lin n) p :=
  (hasFDerivAt_fst.add_const (n : ℝ)).prodMk (hasFDerivAt_snd.const_mul ((-1 : ℝ) ^ n))

/-- The linear parts compose by adding indices. Ours. Witness: uncited. -/
theorem lin_comp (j k : ℤ) : (lin j).comp (lin k) = lin (k + j) := by
  ext <;> simp [lin, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

/-- Read through `mk`, the chart at `b` is near every point of its source a deck map. Ours.
Witness: uncited. -/
theorem eventually_chart_mk (b : ℝ) {p : ℝ × ℝ} (hp : mk p ∈ (chart b).source) :
    ∃ n : ℤ, chart b (mk p) = deck n p ∧ (fun q => chart b (mk q)) =ᶠ[𝓝 p] deck n := by
  obtain ⟨p', hp', hpp⟩ := hp
  obtain ⟨n, rfl⟩ := mk_eq_mk.1 hpp
  have hx' : deck (-n) (deck n p') ∈ strip b := by rwa [deck_deck, add_neg_cancel, deck_zero]
  refine ⟨-n, ?_, ?_⟩
  · rw [show mk (deck n p') = mk (deck (-n) (deck n p')) from mk_eq_mk.2 ⟨-n, rfl⟩,
      chart_mk b hx']
  · filter_upwards [((isOpen_strip b).preimage (continuous_deck (-n))).mem_nhds hx'] with y hy
    rw [show mk y = mk (deck (-n) y) from mk_eq_mk.2 ⟨-n, rfl⟩, chart_mk b hy]

/-- Deck maps of different indices differ at every point. Ours. Witness: uncited. -/
theorem deck_inj {m n : ℤ} {p : ℝ × ℝ} (h : deck m p = deck n p) : m = n := by
  have := congrArg Prod.fst h; simp [deck] at this; exact_mod_cast this

/-- The constant vector `w` of `chart c`, read in the chart at each point `x`: a section of the
tangent bundle. Ours. Witness: uncited. -/
def frame (c : ℝ) (w : ℝ × ℝ) (x : Band) : TangentBundle 𝓘(ℝ, ℝ × ℝ) Band :=
  ⟨x, fderiv ℝ (fun q => chartAt (ℝ × ℝ) x (mk q)) (chart c x) w⟩

/-- On the source of `chart c`, `frame c w x` is `lin k w`, `k` the deck index from `chart c` to
the chart at `x`. Ours. Witness: uncited. -/
theorem frame_eq (c : ℝ) (w : ℝ × ℝ) {x : Band} (hx : x ∈ (chart c).source) :
    ∃ k : ℤ, chartAt (ℝ × ℝ) x x = deck k (chart c x) ∧ (frame c w x).2 = lin k w := by
  have hm : mk (chart c x) = x := (chart c).left_inv hx
  obtain ⟨k, hk, hev⟩ := eventually_chart_mk (Quotient.out x).1
    (p := chart c x) (by rw [hm]; exact mem_chart_source (ℝ × ℝ) x)
  refine ⟨k, by rw [← hk, hm]; rfl, ?_⟩
  show fderiv ℝ (fun q => chart (Quotient.out x).1 (mk q)) (chart c x) w = lin k w
  rw [((hasFDerivAt_deck k _).congr_of_eventuallyEq hev).fderiv]

/-- The frame of `chart c` is continuous on the chart's source. Ours. Witness: uncited. -/
theorem continuousOn_frame (c : ℝ) (w : ℝ × ℝ) :
    ContinuousOn (frame c w) (chart c).source := by
  intro x₀ hx₀
  refine ((FiberBundle.continuousAt_totalSpace (ℝ × ℝ) (frame c w)).2
    ⟨continuousAt_id, ?_⟩).continuousWithinAt
  have hm₀ : mk (chart c x₀) = x₀ := (chart c).left_inv hx₀
  obtain ⟨m, -, hev⟩ := eventually_chart_mk (Quotient.out x₀).1 (p := chart c x₀)
    (by rw [hm₀]; exact mem_chart_source (ℝ × ℝ) x₀)
  have hc : ContinuousAt (chart c) x₀ := (chart c).continuousAt hx₀
  refine (continuousAt_const (y := lin m w)).congr ?_
  filter_upwards [(chart c).open_source.mem_nhds hx₀, hc.preimage_mem_nhds hev,
    (chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx hx' hx₀'
  obtain ⟨k, hk, hf⟩ := frame_eq c w hx
  have hmx : mk (chart c x) = x := (chart c).left_inv hx
  have hsrc : mk (chartAt (ℝ × ℝ) x x) ∈ (chart (Quotient.out x₀).1).source := by
    rw [show mk (chartAt (ℝ × ℝ) x x) = x from (chartAt (ℝ × ℝ) x).left_inv
      (mem_chart_source _ x)]
    exact hx₀'
  obtain ⟨j, hj, hev'⟩ := eventually_chart_mk (Quotient.out x₀).1 hsrc
  have hjk : k + j = m := by
    refine deck_inj (p := chart c x) ?_
    rw [← deck_deck, ← hk, ← hj, ← hx', hmx,
      show mk (chartAt (ℝ × ℝ) x x) = x from (chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)]
  change lin m w = fderivWithin ℝ (fun q => chart (Quotient.out x₀).1 (mk q))
    (range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x) (frame c w x).2
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    ((hasFDerivAt_deck j _).congr_of_eventuallyEq hev').fderiv, hf,
    ← ContinuousLinearMap.comp_apply, lin_comp, hjk]

/-- `ℝ × ℝ` has dimension `2`. Ours. Witness: uncited. -/
theorem two_eq_finrank : 2 = finrank ℝ (ℝ × ℝ) := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- The standard basis of `ℝ × ℝ`, indexed by `Fin (finrank ℝ (ℝ × ℝ))`. Ours.
Witness: uncited. -/
def stdB : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) :=
  (Basis.finTwoProd ℝ).reindex (finCongr two_eq_finrank)

/-- The standard orientation of `ℝ × ℝ`. Ours. Witness: uncited. -/
def stdO : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) := stdB.orientation

/-- The index of the second vector of `stdB`. Ours. Witness: uncited. -/
def i₁ : Fin (finrank ℝ (ℝ × ℝ)) := finCongr two_eq_finrank 1

/-- The vectors of `stdB` are `(1, 0)` and, at `i₁`, `(0, 1)`. Ours. Witness: uncited. -/
theorem stdB_apply (i : Fin (finrank ℝ (ℝ × ℝ))) :
    stdB i = if i = i₁ then ((0 : ℝ), (1 : ℝ)) else (1, 0) := by
  obtain ⟨j, rfl⟩ := (finCongr two_eq_finrank).surjective i
  simp only [stdB, Basis.reindex_apply, Equiv.symm_apply_apply, i₁,
    (finCongr two_eq_finrank).injective.eq_iff]
  fin_cases j <;> simp [Basis.finTwoProd]

/-- `lin k v = (v.1, (-1)^k v.2)`. Ours. Witness: uncited. -/
theorem lin_apply (k : ℤ) (v : ℝ × ℝ) : lin k v = (v.1, (-1 : ℝ) ^ k * v.2) := by
  simp [lin]

/-- The basis `lin k (stdB i)`, written without `lin`. Ours. Witness: uncited. -/
def bk (k : ℤ) : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) := by
  classical
  exact if Even k then stdB else stdB.unitsSMul (Function.update 1 i₁ (-1))

/-- The vectors of `bk k` are `lin k (stdB i)`. Ours. Witness: uncited. -/
theorem bk_apply (k : ℤ) (i : Fin (finrank ℝ (ℝ × ℝ))) : bk k i = lin k (stdB i) := by
  classical
  rw [lin_apply, stdB_apply]
  rcases Int.even_or_odd k with hk | hk
  · simp only [bk, if_pos hk, hk.neg_one_zpow, one_mul, stdB_apply]
  · simp only [bk, if_neg (Int.not_even_iff_odd.2 hk), Basis.unitsSMul_apply, stdB_apply,
      hk.neg_one_zpow]
    by_cases h : i = i₁ <;> simp [h]

/-- The orientation of `bk k` is `stdO` for even `k` and `-stdO` for odd `k`. Ours.
Witness: uncited. -/
theorem bk_orientation (k : ℤ) : (bk k).orientation = if Even k then stdO else -stdO := by
  classical
  by_cases hk : Even k
  · simp only [bk, if_pos hk]; rfl
  · simp only [bk, if_neg hk, Basis.orientation_neg_single]; rfl

/-- At `x` in the source of `chart c`, the frame of `chart c` is a basis of `T_x Band` with
orientation `(-1)^k stdO`, where the chosen representative of `x` is `chart c x` shifted by
`k`. Ours. Witness: uncited. -/
theorem frame_basis (c : ℝ) {x : Band} (hx : x ∈ (chart c).source) :
    ∃ k : ℤ, (Quotient.out x).1 = (chart c x).1 + k ∧
      ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (∀ i, (frame c (stdB i) x).proj = x ∧ b i = (frame c (stdB i) x).2) ∧
        b.orientation = if Even k then stdO else -stdO := by
  obtain ⟨k, hk, -⟩ := frame_eq c (stdB i₁) hx
  have hout : chartAt (ℝ × ℝ) x x = Quotient.out x := by
    have h := chart_mk (Quotient.out x).1 (p := Quotient.out x)
      ⟨⟨by linarith, by linarith⟩, trivial⟩
    rw [show mk (Quotient.out x) = x from Quotient.out_eq x] at h
    exact h
  refine ⟨k, by rw [← hout, hk]; rfl, bk k, fun i => ⟨rfl, ?_⟩, bk_orientation k⟩
  obtain ⟨k', hk', hf⟩ := frame_eq c (stdB i) hx
  have : k' = k := deck_inj (p := chart c x) (hk'.symm.trans hk)
  rw [hf, this]; exact bk_apply k i

end Canon.Models.MobiusBand
