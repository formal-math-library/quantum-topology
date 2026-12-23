/-
The sign of topological coordinates of an oriented manifold.
-/
import Canon.Lemmas.OrientedStratified.LocalDegreeSign

/-!
# The sign of topological coordinates

Injective continuous functions on an open set of an oriented manifold have a sign at each point,
which is the same on connected sets.

## Main definition and results

* `MaximalAtlas.HasSign`: topological coordinates of a given sign.
* `MaximalAtlas.exists_hasSign`, `MaximalAtlas.HasSign.unique`, `MaximalAtlas.HasSign.eventually`,
  `MaximalAtlas.exists_hasSign_of_isPreconnected`
-/

open Set Filter Topology SignedModel OrientedStratified

universe u

namespace MaximalAtlas

variable {j : ℕ} {Y : Type u} [TopologicalSpace Y]
  {G : StructureGroupoid (SignedModel (fullSpace j))} {a : MaximalAtlas G Y} {σ τ : ℤˣ}
  {q : Y → Fin j → ℝ} {U : Set Y} {x : Y}

/-- Near `x` the functions `q` are topological coordinates whose frame has the sign `σ`. -/
def HasSign (a : MaximalAtlas G Y) (σ : ℤˣ) (q : Y → Fin j → ℝ) (x : Y) : Prop :=
  ∃ c ∈ a.charts, x ∈ c.source ∧ ∃ g, HasLocalDegree (σ * (c x).1) g (c x).2 ∧
    ∀ᶠ y in 𝓝 x, q y = g (c y).2

/-- The function `q` read in the sheet of sign `s` of the chart `c`. -/
def readSheet (q : Y → Fin j → ℝ) (c : OpenPartialHomeomorph Y (SignedModel (fullSpace j)))
    (s : ℤˣ) (t : Fin j → ℝ) : Fin j → ℝ :=
  q (c.symm (s, ⟨t, trivial⟩))

/-- The sign may be read off in one sheet of one chart. -/
theorem hasSign_of_readSheet {c : OpenPartialHomeomorph Y (SignedModel (fullSpace j))}
    (hcm : c ∈ a.charts) (hx : x ∈ c.source) {s : ℤˣ} (hs : (c x).1 = s)
    (h : HasLocalDegree (σ * s) (readSheet q c s) (c x).2) : a.HasSign σ q x := by
  refine ⟨c, hcm, hx, readSheet q c s, hs ▸ h, ?_⟩
  filter_upwards [c.open_source.mem_nhds hx, (c.continuousAt hx).fst.eventually
    ((isOpen_discrete {(c x).1}).mem_nhds rfl)] with y hy hy'
  have h1 : ((s, ⟨(c y).2, trivial⟩) : SignedModel (fullSpace j)) = c y :=
    Prod.ext (hs.symm.trans (mem_singleton_iff.1 hy').symm) rfl
  rw [readSheet, h1, c.left_inv hy]

theorem HasSign.congr {q' : Y → Fin j → ℝ} (h : a.HasSign σ q x) (hq : q' =ᶠ[𝓝 x] q) :
    a.HasSign σ q' x := by
  obtain ⟨c, hc, hxc, g, hg, hqg⟩ := h
  exact ⟨c, hc, hxc, g, hg, hq.trans hqg⟩

/-- Coordinates may be changed by a map with a sign. -/
theorem HasSign.comp {r : (Fin j → ℝ) → Fin j → ℝ} (h : a.HasSign σ q x)
    (hr : HasLocalDegree τ r (q x)) : a.HasSign (σ * τ) (r ∘ q) x := by
  obtain ⟨c, hc, hxc, g, hg, hqg⟩ := h
  refine ⟨c, hc, hxc, r ∘ g, ?_, hqg.mono fun y hy => congrArg r hy⟩
  rw [hqg.self_of_nhds] at hr
  have := hg.comp hr
  rwa [mul_right_comm] at this

/-- Topological coordinates have one sign. -/
theorem HasSign.unique (hG : G ≤ degreeGroupoid (fullSpace j)) (h : a.HasSign σ q x)
    (h' : a.HasSign τ q x) : σ = τ := by
  obtain ⟨c, hcm, hxc, g, hg, hq⟩ := h
  obtain ⟨c', hcm', hxc', g', hg', hq'⟩ := h'
  have hp : c x ∈ (c.symm.trans c').source :=
    ⟨c.map_source hxc, by change c.symm (c x) ∈ c'.source; rwa [c.left_inv hxc]⟩
  obtain ⟨r, hr, hrd⟩ := ((hG (a.compatible c hcm c' hcm')).1 (c x) hp).2 (by simp [fullSpace])
  have hcx : (c.symm.trans c') (c x) = c' x := congrArg c' (c.left_inv hxc)
  rw [one_mul, hcx] at hrd
  have hrx : ((c' x).2 : Fin j → ℝ) = r (c x).2 := by rw [← hr.apply_eq, hcx]
  rw [hrx] at hg'
  -- points near `c x` in its sheet
  have hι : Tendsto (fun t : Fin j → ℝ => (((c x).1, ⟨t, trivial⟩) : SignedModel (fullSpace j)))
      (𝓝 (c x).2) (𝓝 (c x)) := by
    have : Continuous fun t : Fin j → ℝ =>
      (((c x).1, ⟨t, trivial⟩) : SignedModel (fullSpace j)) := by fun_prop
    exact this.tendsto _
  have hs : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hxc)).tendsto
    rwa [c.left_inv hxc] at this
  have h1 : g =ᶠ[𝓝 ((c x).2 : Fin j → ℝ)] g' ∘ r := by
    filter_upwards [hι.eventually (hs.eventually (hq.and hq')), hι.eventually hr, hι.eventually
      (c.open_target.mem_nhds (c.map_source hxc))] with t ht ht' ht''
    rw [c.right_inv ht''] at ht
    exact (ht.1.symm.trans ht.2).trans (congrArg g' ht'.2)
  have h3 := (hg.congr h1).unique (hrd.comp hg')
  have h4 : (c x).1 * (c' x).1 * (τ * (c' x).1) = τ * (c x).1 := by
    rw [mul_mul_mul_comm, mul_comm (c x).1, Int.units_mul_self, mul_one]
  exact mul_right_cancel (h3.trans h4)

variable (hU : IsOpen U) (hc : ContinuousOn q U) (hi : InjOn q U)

include hU hc hi

theorem readSheet_props (c : OpenPartialHomeomorph Y (SignedModel (fullSpace j))) (s : ℤˣ) :
    ∃ W : Set (Fin j → ℝ), IsOpen W ∧ ContinuousOn (readSheet q c s) W ∧
      InjOn (readSheet q c s) W ∧
      ∀ y ∈ U, y ∈ c.source → (c y).1 = s → ((c y).2 : Fin j → ℝ) ∈ W := by
  let ι : (Fin j → ℝ) → SignedModel (fullSpace j) := fun t => (s, ⟨t, trivial⟩)
  have hι : Continuous ι := by fun_prop
  refine ⟨ι ⁻¹' (c.target ∩ c.symm ⁻¹' U), (c.isOpen_inter_preimage_symm hU).preimage hι, ?_, ?_,
    ?_⟩
  · exact hc.comp (c.continuousOn_symm.comp hι.continuousOn fun t ht => ht.1) fun t ht => ht.2
  · intro a ha b hb e
    have h1 := c.symm.injOn ha.1 hb.1 (hi ha.2 hb.2 e)
    exact congrArg (fun p : SignedModel (fullSpace j) => (p.2 : Fin j → ℝ)) h1
  · intro y hy hyc hs
    have h1 : ι (c y).2 = c y := Prod.ext hs.symm rfl
    refine ⟨?_, ?_⟩
    · rw [h1]; exact c.map_source hyc
    · rw [mem_preimage, h1, c.left_inv hyc]; exact hy

/-- Injective continuous functions have a sign at every point. -/
theorem exists_hasSign (hx : x ∈ U) : ∃ σ, a.HasSign σ q x := by
  obtain ⟨c, hcm, hxc⟩ := a.exists_mem_source x
  obtain ⟨W, hW, hWc, hWi, h⟩ := readSheet_props hU hc hi c (c x).1
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hW hWc hWi (h x hx hxc rfl)
  refine ⟨τ * (c x).1, hasSign_of_readSheet hcm hxc rfl ?_⟩
  rwa [mul_assoc, Int.units_mul_self, mul_one]

variable (hG : G ≤ degreeGroupoid (fullSpace j))

include hG

/-- Injective continuous functions have the same sign around a point. -/
theorem HasSign.eventually (h : a.HasSign σ q x) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, a.HasSign σ q y := by
  obtain ⟨c, hcm, hxc⟩ := a.exists_mem_source x
  obtain ⟨W, hW, hWc, hWi, hWU⟩ := readSheet_props hU hc hi c (c x).1
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hW hWc hWi (hWU x hx hxc rfl)
  have h1 : a.HasSign (τ * (c x).1) q x := hasSign_of_readSheet hcm hxc rfl
    (by rwa [mul_assoc, Int.units_mul_self, mul_one])
  obtain rfl := h.unique hG h1
  have h2 : ContinuousAt (fun y => ((c y).2 : Fin j → ℝ)) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hxc).snd
  filter_upwards [c.open_source.mem_nhds hxc, (c.continuousAt hxc).fst.eventually
    ((isOpen_discrete {(c x).1}).mem_nhds rfl),
    h2.eventually (hτ.eventually hW hWc hWi (hWU x hx hxc rfl))] with y hy hy' hy2
  refine hasSign_of_readSheet hcm hy (mem_singleton_iff.1 hy') ?_
  rwa [mul_assoc, Int.units_mul_self, mul_one]

/-- Injective continuous functions have one sign on a connected set. -/
theorem exists_hasSign_of_isPreconnected (hp : IsPreconnected U) :
    ∃ σ, ∀ x ∈ U, a.HasSign σ q x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, fun x hx => hx.elim⟩
  obtain ⟨σ, hσ⟩ := exists_hasSign (a := a) hU hc hi hx
  have ho : ∀ τ, IsOpen {y | y ∈ U ∧ a.HasSign τ q y} := fun τ =>
    isOpen_iff_mem_nhds.2 fun y hy =>
      (hU.eventually_mem hy.1).and (hy.2.eventually hU hc hi hG hy.1)
  refine ⟨σ, fun y hy => ?_⟩
  have := hp.subset_left_of_subset_union (ho σ) (ho (-σ)) ?_ ?_ ⟨x, hx, hx, hσ⟩
  · exact (this hy).2
  · exact disjoint_left.2 fun z hz hz' =>
      units_ne_neg_self σ (hz.2.unique hG hz'.2)
  · intro z hz
    obtain ⟨τ, hτ⟩ := exists_hasSign (a := a) hU hc hi hz
    rcases eq_or_ne τ σ with h | h
    · exact Or.inl ⟨hz, h ▸ hτ⟩
    · exact Or.inr ⟨hz, Int.units_ne_iff_eq_neg.1 h ▸ hτ⟩

end MaximalAtlas
