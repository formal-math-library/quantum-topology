/-
A graph of arcs on a surface seen from a solid torus on one side of them.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Parallel.Cover
import Canon.Lemmas.Surface.GraphFaces
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# One side of a graph of arcs

A surface lies in a space, and the arcs of a graph on it lie on the boundary of an open part `U`
which is the interior of a solid torus glued to the space along its boundary; the boundary covers
an arc once and a vertex as often as arcs start at it. Then at each point of the solid torus over
the graph the part of the surface in `U` is one sector: it has small connected neighbourhoods.

## Main definitions

* `Manifold3.SeifertIsotopy.IsGraphSide`: such a side, with the lifts of the arcs to the cover.

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_isPreconnected_nhds`: one sector at each point.
-/

noncomputable section

open Set Function Topology Metric Filter Port Surface
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- The open solid torus inside the closed one. -/
def openSolidTorus : Set SolidTorus :=
  {x | ‖(x.2 : ℂ)‖ < 1}

theorem isOpen_openSolidTorus : IsOpen openSolidTorus :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]

/-- A side `U` of the graph of the arcs `c`, glued from the solid torus by `Φ`: the lifts `b l`
of the arcs follow one another by the shift `sh` with a turn `t`, and after `n` arcs there are `q`
turns. -/
structure IsGraphSide {n : ℕ} (j : C(S, M)) (P : Finset S) (c : ZMod n → C(I, S)) (U : Set M)
    (Φ : C(SolidTorus, M)) (b : ℤ → C(I, Cover)) (sh q t : ℤ) : Prop where
  isOpenEmbedding : IsOpenEmbedding fun x : openSolidTorus => Φ x
  image_eq : Φ '' openSolidTorus = U
  boundary_notMem : ∀ x ∉ openSolidTorus, Φ x ∉ U
  boundary : ∀ l s, coverMap (b l s) ∉ openSolidTorus
  lift : ∀ (l : ℤ) s, Φ (coverMap (b l s)) = j (c l s)
  glue : ∀ l, b l 1 = shift t (b (l + sh) 0)
  period : ∀ l s, b (l + n) s = shift q (b l s)
  fibre_arc : ∀ (l : ℤ) (s : I), 0 < s → s < 1 → ∀ x, Φ x = j (c l s) → x = coverMap (b l s)
  fibre_vertex : ∀ v ∈ P, ∀ x, Φ x = j v → ∃ l : ℤ, x = coverMap (b l 0)
  ends_injective : ∀ l l' : ℤ, coverMap (b l 0) = coverMap (b l' 0) → (l : ZMod n) = l'
  side : ∀ (l : ℤ) (s : I), 0 < s → s < 1 →
    c l s ∈ closure (j ⁻¹' U) ∧ c l s ∈ closure (j ⁻¹' U ∪ graph P c)ᶜ
  near : ∀ y ∈ graph P c, ∀ᶠ z in 𝓝 y, j z ∈ frontier U → z ∈ graph P c

variable {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

namespace IsGraphSide

variable (h : IsGraphSide j P c U Φ b sh q t)
include h

theorem isOpen : IsOpen U :=
  h.image_eq ▸ (image_eq_range Φ openSolidTorus).symm ▸ h.isOpenEmbedding.isOpen_range

/-- The lifts are periodic in the arcs up to translations. -/
theorem exists_shift_period (l : ℤ) (i : ℤ) : ∃ k : ℤ, ∀ s, b (l + i * n) s = shift k (b l s) := by
  induction i using Int.induction_on with
  | zero => exact ⟨0, fun s => by simp [shift_zero]⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨q + k, fun s => ?_⟩
    rw [add_mul, one_mul, ← add_assoc, h.period, hk, shift_shift]
  | pred i ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k - q, fun s => ?_⟩
    have e := h.period (l + (-(i : ℤ) - 1) * n) s
    rw [show l + (-(i : ℤ) - 1) * n + n = l + -(i : ℤ) * n by ring, hk] at e
    apply (shift q).injective
    rw [← e, shift_shift, add_sub_cancel]

/-- Lifts of one arc lie over one arc of the boundary. -/
theorem coverMap_congr {l l' : ℤ} (hl : (l : ZMod n) = l') (s : I) :
    coverMap (b l s) = coverMap (b l' s) := by
  obtain ⟨i, hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub l l' n).1 hl
  obtain ⟨k, hk⟩ := h.exists_shift_period l i
  rw [show l' = l + i * n by linarith [hi, mul_comm (n : ℤ) i], hk, coverMap_shift]

/-- The graph misses the side. -/
theorem notMem_of_mem_graph {y : S} (hy : y ∈ graph P c)
    (hends : ∀ v ∈ P, ∃ l, c l 0 = v) : j y ∉ U := by
  obtain ⟨l, s, rfl⟩ : ∃ (l : ℤ) (s : I), c l s = y := by
    rcases hy with hy | hy
    · obtain ⟨l, hl⟩ := hends y hy
      exact ⟨l.cast, 0, by rw [ZMod.intCast_zmod_cast]; exact hl⟩
    · obtain ⟨l, s, hs⟩ := mem_iUnion.1 hy
      exact ⟨l.cast, s, by rw [ZMod.intCast_zmod_cast]; exact hs⟩
  rw [← h.lift]
  exact h.boundary_notMem _ (h.boundary l s)

end IsGraphSide

/-- A preconnected set in finitely many disjoint balls lies in one of them. -/
theorem exists_subset_ball {X : Type*} [MetricSpace X] {C : Finset X} {δ : ℝ}
    (hsep : ∀ a ∈ C, ∀ a' ∈ C, a ≠ a' → Disjoint (ball a δ) (ball a' δ)) {L : Set X}
    (hL : IsPreconnected L) (hne : L.Nonempty) (hsub : L ⊆ ⋃ a ∈ C, ball a δ) :
    ∃ a ∈ C, L ⊆ ball a δ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hsub hx)
  refine ⟨a, ha, hL.subset_left_of_subset_union isOpen_ball
    (isOpen_biUnion (s := {a' | a' ∈ C ∧ a' ≠ a}) (f := fun a' => ball a' δ) fun _ _ => isOpen_ball) ?_ ?_ ⟨x, hx, hxa⟩⟩
  · exact disjoint_iUnion₂_right.2 fun a' ha' => hsep a ha a' ha'.1 (Ne.symm ha'.2)
  · intro y hy
    obtain ⟨a', ha', hya⟩ := mem_iUnion₂.1 (hsub hy)
    by_cases he : a' = a
    · exact Or.inl (he ▸ hya)
    · exact Or.inr (mem_biUnion (show a' ∈ {a' | a' ∈ C ∧ a' ≠ a} from ⟨ha', he⟩) hya)

variable [T2Space M] [T2Space S]

/-- **One sector over each point of the boundary.** Over the graph the trace of the surface in
the open solid torus has small neighbourhoods in which it is connected and not empty. -/
theorem IsGraphSide.exists_isPreconnected_nhds [NeZero n]
    (h : IsGraphSide j P c U Φ b sh q t) (hP : IsArcGraph P c) (hj : IsEmbedding j)
    (hends : ∀ v ∈ P, ∃ l, c l 0 = v) (l₀ : ℤ) (s₀ : I) {N : Set SolidTorus}
    (hN : N ∈ 𝓝 (coverMap (b l₀ s₀))) :
    ∃ W ⊆ N, IsOpen W ∧ coverMap (b l₀ s₀) ∈ W ∧
      IsPreconnected (W ∩ openSolidTorus ∩ Φ ⁻¹' range j) ∧
      (W ∩ openSolidTorus ∩ Φ ⁻¹' range j).Nonempty := by
  classical
  set w₀ := coverMap (b l₀ s₀)
  set y := c l₀ s₀ with hy_def
  have hyG : y ∈ graph P c := Or.inr (mem_iUnion.2 ⟨_, mem_range_self s₀⟩)
  -- the fibre
  set C : Finset SolidTorus := if y ∈ P then
      (Finset.univ : Finset (ZMod n)).image fun l => coverMap (b l.cast 0)
    else {w₀} with hC
  have hfib : ∀ x, Φ x = j y → x ∈ C := fun x hx => by
    rw [hC]
    split_ifs with hyP
    · obtain ⟨l, hl⟩ := h.fibre_vertex y hyP x hx
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ _,
        (h.coverMap_congr (ZMod.intCast_zmod_cast _) 0).trans hl.symm⟩
    · refine Finset.mem_singleton.2 (h.fibre_arc l₀ s₀ ?_ ?_ x hx)
      · refine lt_of_le_of_ne s₀.2.1 fun h0 => hyP ?_
        rw [hy_def, ← h0]
        exact (hP.ends _).1
      · refine lt_of_le_of_ne s₀.2.2 fun h1 => hyP ?_
        rw [hy_def, h1]
        exact (hP.ends _).2
  have hw₀C : w₀ ∈ C := hfib _ (h.lift l₀ s₀)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hδε, hsep⟩ : ∃ δ > 0, δ ≤ ε ∧
      ∀ a ∈ C, ∀ a' ∈ C, a ≠ a' → Disjoint (ball a (2 * δ)) (ball a' (2 * δ)) := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ C ×ˢ C,
        p.1 ≠ p.2 → Disjoint (ball p.1 (2 * δ)) (ball p.2 (2 * δ)) := by
      refine (Finset.eventually_all _).2 fun p _ => ?_
      by_cases hp : p.1 = p.2
      · exact .of_forall fun δ hne => absurd hp hne
      have hlim : Tendsto (fun δ : ℝ => 2 * δ + 2 * δ) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun δ : ℝ => 2 * δ + 2 * δ).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      filter_upwards [hlim.eventually (gt_mem_nhds (dist_pos.2 hp))] with δ hd _
      exact ball_disjoint_ball hd.le
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((hev.and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (gt_mem_nhds hε))).exists
    exact ⟨δ, h2, le_of_lt h3, fun a ha a' ha' => h1 (a, a') (Finset.mem_product.2 ⟨ha, ha'⟩)⟩
  have hsep1 : ∀ a ∈ C, ∀ a' ∈ C, a ≠ a' → Disjoint (ball a δ) (ball a' δ) := fun a ha a' ha' hne =>
    (hsep a ha a' ha' hne).mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  -- a neighbourhood whose points come from the balls
  set V : Set M := (Φ '' (⋃ a ∈ C, ball a δ)ᶜ)ᶜ
  have hV : IsOpen V := ((isOpen_biUnion fun a _ => isOpen_ball).isClosed_compl.isCompact.image
    Φ.continuous).isClosed.isOpen_compl
  have hyV : j y ∈ V := fun ⟨x, hx, hxy⟩ => hx (mem_biUnion (hfib x hxy) (mem_ball_self hδ))
  have hVball : ∀ x, Φ x ∈ V → x ∈ ⋃ a ∈ C, ball a δ := fun x hx => by
    by_contra hc
    exact hx ⟨x, hc, rfl⟩
  obtain ⟨e₀, k, hfan₀, he₀, hk2, hP₀⟩ := hP.fan y hyG
  obtain ⟨e, hfan, hee, heU, -, hrad⟩ := hfan₀.exists_subset (e := e₀)
    (U := j ⁻¹' V ∩ {z | j z ∈ frontier U → z ∈ graph P c}) (by
      rw [he₀]
      exact inter_mem (j.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hyV))
        (h.near y hyG))
  have hey : e 0 = y := hee.trans he₀
  have heP : ∀ z, e z ∈ P → z = 0 := fun z hz => by
    obtain ⟨r, hr, hrz⟩ := hrad z
    exact (mul_eq_zero.1 (hP₀ _ (hrz ▸ hz))).resolve_left (Complex.ofReal_ne_zero.2 hr.ne')
  have hk := hfan.two_le
  have hk0 : k ≠ 0 := by omega
  -- a sector is in the side or out of it
  let In : ℂ → Prop := fun u => j '' (e '' sector k u) ⊆ U
  have hout : ∀ u : ℂ, u ^ k = 1 → ¬In u → ∀ z ∈ sector k u, j (e z) ∉ U := fun u hu hn z hz hzU => by
    refine hn ((((convex_sector k u).isPreconnected.image e
      hfan.isOpenEmbedding.continuous.continuousOn).image j j.continuous.continuousOn)
        |>.subset_left_of_subset_union h.isOpen isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) ?_ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hzU⟩)
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    by_contra hc
    rw [mem_union, not_or, mem_compl_iff, not_not] at hc
    exact notMem_star_of_mem_sector hk hu hw ((hfan.mem_iff w).1 ((heU (mem_range_self w)).2
      ⟨hc.2, fun hi => hc.1 (interior_subset hi)⟩))
  have hrayG : ∀ (u : ℂ), u ^ k = 1 → ∀ x : ℝ, 0 < x →
      ∃ (l : ℤ) (s : I), 0 < s ∧ s < 1 ∧ c l s = e ((x : ℂ) * u) := fun u hu x hx => by
    have hstar : e ((x : ℂ) * u) ∈ graph P c := (hfan.mem_iff _).2 ((smul_mem_star_iff hx).2 (by
      simp [Surface.star, hu]))
    have hne : (x : ℂ) * u ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hx.ne') (ne_zero_of_pow_eq_one hk0 hu)
    have hnP : e ((x : ℂ) * u) ∉ P := fun hh => hne (heP _ hh)
    rcases hstar with hh | hh
    · exact absurd hh hnP
    obtain ⟨l, s, hs⟩ := mem_iUnion.1 hh
    refine ⟨l.cast, s, lt_of_le_of_ne s.2.1 fun h0 => hnP ?_, lt_of_le_of_ne s.2.2 fun h1 => hnP ?_,
      by rw [ZMod.intCast_zmod_cast]; exact hs⟩
    · rw [← hs, ← h0]; exact (hP.ends l).1
    · rw [← hs, h1]; exact (hP.ends l).2
  -- exactly one sector beside each ray is in the side
  have hbeside : ∀ u : ℂ, u ^ k = 1 →
      (In u ∧ ¬In (u / rayStep k)) ∨ (¬In u ∧ In (u / rayStep k)) := fun u hu => by
    have hu' : (u / rayStep k) ^ k = 1 := by rw [div_pow, hu, rayStep_pow hk0, div_one]
    obtain ⟨l, s, h0, h1, hls⟩ := hrayG u hu 1 one_pos
    have hn : e '' {z | (0 < (z / u).im → z ∈ sector k u) ∧
        ((z / u).im < 0 → z ∈ sector k (u / rayStep k)) ∧ ((z / u).im = 0 → z ∈ Surface.star k)} ∈
        𝓝 (c l s) := by
      rw [hls]
      exact hfan.isOpenEmbedding.isOpenMap.image_mem_nhds (eventually_mem_sector hk hu one_pos)
    obtain ⟨z₁, ⟨z, hz, rfl⟩, hzU⟩ := mem_closure_iff_nhds.1 (h.side l s h0 h1).1 _ hn
    obtain ⟨z₂, ⟨z', hz', rfl⟩, hzU'⟩ := mem_closure_iff_nhds.1 (h.side l s h0 h1).2 _ hn
    simp only [mem_compl_iff, mem_union, not_or, mem_preimage] at hzU'
    have hin : ∀ v : ℂ, v ^ k = 1 → z ∈ sector k v → In v := fun v hv hzv => by
      by_contra hn'
      exact hout v hv hn' z hzv hzU
    have hnot : ∀ v : ℂ, z' ∈ sector k v → ¬In v := fun v hzv hi =>
      hzU'.1 (hi ⟨_, mem_image_of_mem e hzv, rfl⟩)
    rcases lt_trichotomy (z / u).im 0 with hs | hs | hs
    · refine Or.inr ⟨fun hi => ?_, hin _ hu' (hz.2.1 hs)⟩
      rcases lt_trichotomy (z' / u).im 0 with hs' | hs' | hs'
      · exact hnot _ (hz'.2.1 hs') (hin _ hu' (hz.2.1 hs))
      · exact hzU'.2 ((hfan.mem_iff _).2 (hz'.2.2 hs'))
      · exact hnot _ (hz'.1 hs') hi
    · exact absurd hzU (h.notMem_of_mem_graph ((hfan.mem_iff _).2 (hz.2.2 hs)) hends)
    · refine Or.inl ⟨hin _ hu (hz.1 hs), fun hi => ?_⟩
      rcases lt_trichotomy (z' / u).im 0 with hs' | hs' | hs'
      · exact hnot _ (hz'.2.1 hs') hi
      · exact hzU'.2 ((hfan.mem_iff _).2 (hz'.2.2 hs'))
      · exact hnot _ (hz'.1 hs') (hin _ hu (hz.1 hs))
  -- the preimage of a sector in the side lies in one ball
  let L : ℂ → Set SolidTorus := fun u => openSolidTorus ∩ Φ ⁻¹' (j '' (e '' sector k u))
  have hLc : ∀ u, In u → IsPreconnected (L u) := fun u hu => by
    have himg : (fun x : openSolidTorus => Φ x) '' (Subtype.val ⁻¹' (L u)) =
        j '' (e '' sector k u) := by
      refine Subset.antisymm (image_subset_iff.2 fun x hx => hx.2) fun m hm => ?_
      obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (hu hm)
      exact ⟨⟨x, hx⟩, ⟨hx, hm⟩, rfl⟩
    have hc : IsPreconnected (Subtype.val ⁻¹' (L u) : Set openSolidTorus) :=
      h.isOpenEmbedding.isInducing.isPreconnected_image.1 (himg ▸
        (((convex_sector k u).isPreconnected.image e
          hfan.isOpenEmbedding.continuous.continuousOn).image j j.continuous.continuousOn))
    have := hc.image Subtype.val continuous_subtype_val.continuousOn
    rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact fun x hx => hx.1)] at this
  have hLne : ∀ u, u ^ k = 1 → In u → (L u).Nonempty := fun u hu hi => by
    obtain ⟨z, hz⟩ : (sector k u).Nonempty :=
      closure_nonempty_iff.1 ⟨u, mem_closure_sector hk hu⟩
    obtain ⟨x, hx, hxz⟩ := h.image_eq.ge (hi ⟨_, mem_image_of_mem e hz, rfl⟩)
    exact ⟨x, hx, _, mem_image_of_mem e hz, hxz.symm⟩
  have hLball : ∀ u, L u ⊆ ⋃ a ∈ C, ball a δ := fun u x hx => by
    obtain ⟨_, ⟨z, hz, rfl⟩, hxz⟩ := hx.2
    exact hVball x (hxz ▸ (heU (mem_range_self z)).1)
  choose! ctr hctrC hctr using fun u (hu : u ^ k = 1 ∧ In u) =>
    exists_subset_ball hsep1 (hLc u hu.2) (hLne u hu.1 hu.2) (hLball u)
  have hfibball : ∀ (u : ℂ), u ^ k = 1 ∧ In u → ∀ x : ℝ, 0 < x → ∀ (v : ℂ),
      (v = u ∨ v = u * rayStep k) → ∀ (l : ℤ) (s : I), 0 < s → s < 1 → c l s = e ((x : ℂ) * v) →
        coverMap (b l s) ∈ closedBall (ctr u) δ := by
    intro u hu x hx v hv l s hs0 hs1 hls
    have hvk : v ^ k = 1 := by
      rcases hv with rfl | rfl
      · exact hu.1
      · rw [mul_pow, hu.1, rayStep_pow hk0, mul_one]
    -- the ray point is in the closure of the sector
    have hclo : (x : ℂ) * v ∈ closure (sector k u) := by
      rw [mem_closure_iff_nhds]
      intro O hO
      have hev := (eventually_mem_sector hk hvk hx).and hO
      have hv0 := ne_zero_of_pow_eq_one hk0 hvk
      let d : ℝ := if v = u then 1 else -1
      have hlim : Tendsto (fun y : ℝ => (⟨x, d * y⟩ : ℂ) * v) (𝓝[>] 0) (𝓝 ((x : ℂ) * v)) := by
        refine ((Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk
          (continuous_const.mul continuous_id))).mul continuous_const |>.tendsto' 0 _ ?_).mono_left
          nhdsWithin_le_nhds
        show (⟨x, d * 0⟩ : ℂ) * v = _
        congr 1
        exact Complex.ext rfl (mul_zero d)
      obtain ⟨y, ⟨hy, hyO⟩, hy0 : 0 < y⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
      refine ⟨_, hyO, ?_⟩
      have him : (((⟨x, d * y⟩ : ℂ) * v) / v).im = d * y := by rw [mul_div_cancel_right₀ _ hv0]
      rcases eq_or_ne v u with rfl | hne
      · exact hy.1 (by rw [him]; simp only [d, if_pos, one_mul]; exact hy0)
      · have hv' := hv.resolve_left hne
        have := hy.2.1 (by rw [him]; simp only [d, if_neg hne]; linarith)
        have hu' : v / rayStep k = u := by rw [hv', mul_div_cancel_right₀ _ (rayStep_ne_zero k)]
        rwa [hu'] at this
    -- so its only preimage is in the closed ball
    have hmem : j (c l s) ∈ closure (Φ '' L u) := by
      have hsub : j '' (e '' sector k u) ⊆ Φ '' L u := fun m hm => by
        obtain ⟨w, hw, rfl⟩ := h.image_eq.ge (hu.2 hm)
        exact ⟨w, ⟨hw, hm⟩, rfl⟩
      refine closure_mono hsub ?_
      rw [hls, ← image_comp]
      exact image_closure_subset_closure_image (j.continuous.comp
        hfan.isOpenEmbedding.continuous) (mem_image_of_mem _ hclo)
    obtain ⟨w, hw, hwx⟩ : j (c l s) ∈ Φ '' closure (L u) := by
      have hc : IsClosed (Φ '' closure (L u)) :=
        (isClosed_closure.isCompact.image Φ.continuous).isClosed
      exact closure_minimal (image_mono subset_closure) hc hmem
    rw [← h.fibre_arc l s hs0 hs1 w hwx]
    exact closure_ball_subset_closedBall (closure_mono (hctr u hu) hw)
  -- the sectors in the side with the centre `w₀`
  obtain ⟨u₀, hu₀, hu₀w, huniq⟩ : ∃ u₀, (u₀ ^ k = 1 ∧ In u₀) ∧ ctr u₀ = w₀ ∧
      ∀ u, u ^ k = 1 ∧ In u → ctr u = w₀ → u = u₀ := by
    have hprev : ∀ u : ℂ, u ^ k = 1 → (u / rayStep k) ^ k = 1 ∧ (u * rayStep k) ^ k = 1 :=
      fun u hu => ⟨by rw [div_pow, hu, rayStep_pow hk0, div_one],
        by rw [mul_pow, hu, rayStep_pow hk0, mul_one]⟩
    by_cases hyP : y ∈ P
    swap
    · -- two sectors
      have hk' : k = 2 := hk2 hyP
      subst hk'
      have hstep : rayStep 2 = -1 := by
        rw [rayStep, show 2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) = Real.pi * Complex.I by
          push_cast; ring, Complex.exp_pi_mul_I]
      have hC1 : ∀ u, u ^ 2 = 1 ∧ In u → ctr u = w₀ := fun u hu => by
        simpa [hC, if_neg hyP] using hctrC u hu
      have hroot : ∀ u : ℂ, u ^ 2 = 1 → u = 1 ∨ u = -1 := fun u hu => sq_eq_one_iff.1 hu
      rcases hbeside 1 (one_pow 2) with ⟨hi, ho⟩ | ⟨ho, hi⟩ <;>
        simp only [hstep, div_neg, div_one] at ho hi
      · exact ⟨1, ⟨one_pow 2, hi⟩, hC1 _ ⟨one_pow 2, hi⟩, fun u hu _ =>
          (hroot u hu.1).resolve_right fun he => ho (he ▸ hu.2)⟩
      · exact ⟨-1, ⟨by norm_num, hi⟩, hC1 _ ⟨by norm_num, hi⟩, fun u hu _ =>
          (hroot u hu.1).resolve_left fun he => ho (he ▸ hu.2)⟩
    -- the sector beside a ray, and its centre
    have hinsec : ∀ v : ℂ, v ^ k = 1 →
        ∃ u, (u ^ k = 1 ∧ In u) ∧ (v = u ∨ v = u * rayStep k) := fun v hv => by
      rcases hbeside v hv with ⟨hi, -⟩ | ⟨-, hi⟩
      · exact ⟨v, ⟨hv, hi⟩, Or.inl rfl⟩
      · exact ⟨v / rayStep k, ⟨(hprev v hv).1, hi⟩,
          Or.inr (div_mul_cancel₀ v (rayStep_ne_zero k)).symm⟩
    -- the end of an arc near `0` on a ray
    have hgerm : ∀ (l : ℤ) (ε₀ : I), ε₀ = 0 ∨ ε₀ = 1 → c l ε₀ = y →
        ∃ v : ℂ, v ^ k = 1 ∧ ∀ᶠ s in 𝓝 ε₀, 0 < s → s < 1 → ∃ x : ℝ, 0 < x ∧ c l s = e ((x : ℂ) * v) := by
      intro l ε₀ hε₀ hly
      have hnhds : c (l : ZMod n) ⁻¹' range e ∈ 𝓝 ε₀ :=
        (c (l : ZMod n)).continuous.continuousAt.preimage_mem_nhds
          (hfan.isOpenEmbedding.isOpen_range.mem_nhds (hly ▸ hey ▸ mem_range_self 0))
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hnhds
      set T : Set I := ball ε₀ η ∩ Ioo 0 1
      have hT : IsPreconnected T := by
        have himg : Subtype.val '' T = ball (ε₀ : ℝ) η ∩ Ioo 0 1 := by
          ext x
          constructor
          · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨x, h2.1.le, h2.2.le⟩, ⟨h1, h2⟩, rfl⟩
        refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [himg]
        exact ((convex_ball _ _).inter (convex_Ioo _ _)).isPreconnected
      have hTne : T.Nonempty := by
        rcases hε₀ with rfl | rfl
        · refine ⟨⟨min (η / 2) (1 / 2), by positivity, by linarith [min_le_right (η / 2) (1 / 2)]⟩,
            ?_, ?_, ?_⟩
          · show dist (min (η / 2) (1 / 2)) (0 : ℝ) < η
            rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
            linarith [min_le_left (η / 2) (1 / 2)]
          · show (0 : ℝ) < _
            positivity
          · show min (η / 2) (1 / 2) < (1 : ℝ)
            linarith [min_le_right (η / 2) (1 / 2)]
        · refine ⟨⟨1 - min (η / 2) (1 / 2), by linarith [min_le_right (η / 2) (1 / 2)],
            by linarith [show 0 < min (η / 2) (1 / 2) by positivity]⟩, ?_, ?_, ?_⟩
          · show dist (1 - min (η / 2) (1 / 2)) (1 : ℝ) < η
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
            linarith [min_le_left (η / 2) (1 / 2)]
          · show (0 : ℝ) < _
            linarith [min_le_right (η / 2) (1 / 2)]
          · show 1 - min (η / 2) (1 / 2) < (1 : ℝ)
            linarith [show 0 < min (η / 2) (1 / 2) by positivity]
      set J : Set ℂ := e ⁻¹' (c (l : ZMod n) '' T)
      have hJim : e '' J = c (l : ZMod n) '' T := image_preimage_eq_of_subset (by
        rintro _ ⟨s, hs, rfl⟩; exact hball hs.1)
      have hJc : IsPreconnected J := hfan.isOpenEmbedding.isInducing.isPreconnected_image.1
        (hJim ▸ hT.image _ (c _).continuous.continuousOn)
      have hJne : J.Nonempty := image_nonempty.1 (hJim ▸ hTne.image _)
      obtain ⟨v, hv, -, hray⟩ := exists_ray_of_isPreconnected hJc hJne (by omega)
        (fun z ⟨s, _, hz⟩ => (hfan.mem_iff z).1 (hz ▸ Or.inr (mem_iUnion.2 ⟨_, mem_range_self s⟩)))
        (fun ⟨s, hs, hs'⟩ => hP.interior_notMem _ s hs.2.1 hs.2.2 (by rw [hs', hey]; exact hyP))
      refine ⟨v, hv, ?_⟩
      filter_upwards [Metric.ball_mem_nhds ε₀ hη] with s hs h0 h1
      obtain ⟨z, hz⟩ := hball hs
      obtain ⟨x, hx, rfl⟩ := hray z (show e z ∈ c _ '' T from hz ▸ mem_image_of_mem _ ⟨hs, h0, h1⟩)
      exact ⟨x, hx, hz.symm⟩
    -- an end over the centre
    have hend : ∀ u, u ^ k = 1 ∧ In u → ∀ v : ℂ, (v = u ∨ v = u * rayStep k) →
        ∃ (l : ℤ) (ε₀ : I), (ε₀ = 0 ∨ ε₀ = 1) ∧ c l ε₀ = y ∧ coverMap (b l ε₀) = ctr u ∧
          ∃ᶠ s in 𝓝 ε₀, 0 < s ∧ s < 1 ∧ ∃ x : ℝ, 0 < x ∧ c l s = e ((x : ℂ) * v) := by
      intro u hu v hv
      have hvk : v ^ k = 1 := by rcases hv with rfl | rfl <;> [exact hu.1; exact (hprev u hu.1).2]
      choose! L' S' h0 h1 hLS using fun (i : ℕ) => hrayG v hvk (1 / ((i : ℝ) + 1)) (by positivity)
      obtain ⟨⟨l', s'⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq
        (fun i => (((L' i : ℤ) : ZMod n), S' i))
      have hl : ∀ᶠ i in atTop, ((L' (φ i) : ℤ) : ZMod n) = l' := by
        have := (continuous_fst.tendsto _).comp hlim
        exact nhds_discrete (ZMod n) ▸ this |> tendsto_pure.1
      have hs : Tendsto (fun i => S' (φ i)) atTop (𝓝 s') := (continuous_snd.tendsto _).comp hlim
      have hto : Tendsto (fun i => c (((L' (φ i) : ℤ)) : ZMod n) (S' (φ i))) atTop (𝓝 y) := by
        have h2 : Tendsto (fun i : ℕ => e (((1 / ((i : ℝ) + 1) : ℝ) : ℂ) * v)) atTop (𝓝 y) := by
          rw [← hey]
          refine (hfan.isOpenEmbedding.continuous.tendsto 0).comp ?_
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp
            tendsto_one_div_add_atTop_nhds_zero_nat).mul_const v
        exact (h2.comp hφ.tendsto_atTop).congr fun i => (hLS (φ i)).symm
      have hly : c l' s' = y := tendsto_nhds_unique (((c l').continuous.tendsto s').comp hs)
        (hto.congr' (hl.mono fun i hi => by simp [hi]))
      have hs' : s' = 0 ∨ s' = 1 := by
        by_contra hne
        push Not at hne
        exact hP.interior_notMem l' s' (lt_of_le_of_ne s'.2.1 (Ne.symm hne.1))
          (lt_of_le_of_ne s'.2.2 hne.2) (hly ▸ hyP)
      refine ⟨l'.cast, s', hs', by rw [ZMod.intCast_zmod_cast]; exact hly, ?_, ?_⟩
      · have hball : coverMap (b l'.cast s') ∈ closedBall (ctr u) δ := by
          refine isClosed_closedBall.mem_of_tendsto
            (((coverMap.continuous.comp (b l'.cast).continuous).tendsto s').comp hs) ?_
          filter_upwards [hl] with i hi
          simp only [Function.comp_apply]
          rw [h.coverMap_congr (l := l'.cast) (l' := L' (φ i))
            (by rw [ZMod.intCast_zmod_cast, hi])]
          exact hfibball u hu _ (by positivity) v hv _ _ (h0 _) (h1 _) (hLS _)
        by_contra hne
        refine Set.disjoint_left.1 (hsep _ (hfib _ ((h.lift _ _).trans
          (by rw [ZMod.intCast_zmod_cast, hly]))) _ (hctrC u hu) hne) (mem_ball_self (by linarith)) ?_
        exact (mem_closedBall.1 hball).trans_lt (by linarith)
      · refine hs.frequently (Eventually.frequently ?_)
        filter_upwards [hl] with i hi
        refine ⟨h0 _, h1 _, 1 / ((φ i : ℝ) + 1), by positivity, ?_⟩
        rw [ZMod.intCast_zmod_cast, ← hi]
        exact hLS _
    -- a ray is determined by its end
    have hinj : ∀ u, u ^ k = 1 ∧ In u → ctr u = w₀ → ∀ v, (v = u ∨ v = u * rayStep k) →
        ∀ (l : ℤ) (ε₀ : I), (ε₀ = 0 ∨ ε₀ = 1) → c l ε₀ = y →
        (∃ᶠ s in 𝓝 ε₀, 0 < s ∧ s < 1 ∧ ∃ x : ℝ, 0 < x ∧ c l s = e ((x : ℂ) * v)) →
        ∀ v' : ℂ, v' ^ k = 1 →
          (∀ᶠ s in 𝓝 ε₀, 0 < s → s < 1 → ∃ x : ℝ, 0 < x ∧ c l s = e ((x : ℂ) * v')) → v = v' := by
      intro u hu _ v hv l ε₀ _ _ hfr v' hv' hev
      obtain ⟨s, ⟨hs0, hs1, x, hx, hsx⟩, hs'⟩ := (hfr.and_eventually hev).exists
      obtain ⟨x', hx', hsx'⟩ := hs' hs0 hs1
      have he := hfan.isOpenEmbedding.injective (hsx.symm.trans hsx')
      have hvk : v ^ k = 1 := by rcases hv with rfl | rfl <;> [exact hu.1; exact (hprev u hu.1).2]
      have hn : ∀ w : ℂ, w ^ k = 1 → ‖w‖ = 1 := fun w hw =>
        Complex.norm_eq_one_of_pow_eq_one hw hk0
      have hxx : x = x' := by
        have := congrArg norm he
        simpa [hn v hvk, hn v' hv', abs_of_pos hx, abs_of_pos hx'] using this
      rw [hxx] at he
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx'.ne') he
    -- the two ends over `w₀`
    have hs₀ : s₀ = 0 ∨ s₀ = 1 := by
      by_contra hne
      push Not at hne
      exact hP.interior_notMem _ s₀ (lt_of_le_of_ne s₀.2.1 (Ne.symm hne.1))
        (lt_of_le_of_ne s₀.2.2 hne.2) hyP
    obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℤ, coverMap (b l₁ 0) = w₀ ∧
        ∀ (l : ℤ) (ε₀ : I), (ε₀ = 0 ∨ ε₀ = 1) → coverMap (b l ε₀) = w₀ →
          ((l : ZMod n) = l₁ ∧ ε₀ = 0) ∨ ((l : ZMod n) = (l₁ - sh : ℤ) ∧ ε₀ = 1) := by
      obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℤ, coverMap (b l₁ 0) = w₀ := by
        rcases hs₀ with rfl | rfl
        · exact ⟨l₀, rfl⟩
        · exact ⟨l₀ + sh, by simp only [w₀]; rw [h.glue, coverMap_shift]⟩
      refine ⟨l₁, hl₁, fun l ε₀ hε₀ hl => ?_⟩
      rcases hε₀ with rfl | rfl
      · exact Or.inl ⟨h.ends_injective _ _ (hl.trans hl₁.symm), rfl⟩
      · rw [h.glue, coverMap_shift] at hl
        refine Or.inr ⟨?_, rfl⟩
        have := h.ends_injective _ _ (hl.trans hl₁.symm)
        push_cast at this ⊢
        linear_combination this
    have hg0 := hgerm l₁ 0 (Or.inl rfl) (hj.injective (by rw [← h.lift, hl₁.1, h.lift]))
    obtain ⟨v₁, hv₁, hv₁ev⟩ := hg0
    obtain ⟨v₂, hv₂, hv₂ev⟩ := hgerm (l₁ - sh) 1 (Or.inr rfl) (hj.injective (by
      rw [← h.lift, h.glue, sub_add_cancel, coverMap_shift, hl₁.1, h.lift]))
    have htwo : ∀ u, u ^ k = 1 ∧ In u → ctr u = w₀ → ∀ v, (v = u ∨ v = u * rayStep k) →
        v = v₁ ∨ v = v₂ := by
      intro u hu huw v hv
      obtain ⟨l, ε₀, hε₀, hly, hcov, hfr⟩ := hend u hu v hv
      rcases hl₁.2 l ε₀ hε₀ (hcov.trans huw) with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
      · exact Or.inl (hinj u hu huw v hv l 0 hε₀ hly hfr v₁ hv₁ (hl ▸ hv₁ev))
      · exact Or.inr (hinj u hu huw v hv l 1 hε₀ hly hfr v₂ hv₂ (hl ▸ hv₂ev))
    obtain ⟨u₀, hu₀, hv₁u⟩ := hinsec v₁ hv₁
    have hu₀w : ctr u₀ = w₀ := by
      have hball : coverMap (b l₁ 0) ∈ closedBall (ctr u₀) δ := by
        refine isClosed_closedBall.closure_subset (mem_closure_iff_frequently.2 ?_)
        have hfr : ∃ᶠ s in 𝓝 (0 : I), 0 < s ∧ s < 1 := by
          rw [frequently_iff]
          intro O hO
          obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 hO
          refine ⟨⟨min (η / 2) (1 / 2), by positivity, by linarith [min_le_right (η / 2) (1 / 2)]⟩,
            hb ?_, ?_, ?_⟩
          · show dist (min (η / 2) (1 / 2)) (0 : ℝ) < η
            rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
            linarith [min_le_left (η / 2) (1 / 2)]
          · show (0 : ℝ) < _
            positivity
          · show min (η / 2) (1 / 2) < (1 : ℝ)
            linarith [min_le_right (η / 2) (1 / 2)]
        exact ((coverMap.continuous.comp (b l₁).continuous).tendsto 0).frequently
          ((hfr.and_eventually hv₁ev).mono fun s ⟨⟨h0, h1⟩, hs⟩ => by
            obtain ⟨x, hx, hsx⟩ := hs h0 h1
            exact hfibball u₀ hu₀ x hx v₁ hv₁u l₁ s h0 h1 hsx)
      by_contra hne
      refine Set.disjoint_left.1 (hsep _ hw₀C _ (hctrC u₀ hu₀) (Ne.symm hne))
        (mem_ball_self (by linarith)) ?_
      rw [hl₁.1] at hball
      exact (mem_closedBall.1 hball).trans_lt (by linarith)
    refine ⟨u₀, hu₀, hu₀w, fun u hu huw => ?_⟩
    by_contra hne
    have e1 := htwo u hu huw u (Or.inl rfl)
    have e2 := htwo u hu huw _ (Or.inr rfl)
    have e3 := htwo u₀ hu₀ hu₀w u₀ (Or.inl rfl)
    have e4 := htwo u₀ hu₀ hu₀w _ (Or.inr rfl)
    have hstep : ∀ w : ℂ, w ^ k = 1 → w * rayStep k ≠ w := fun w hw he =>
      rayStep_ne_one hk (mul_left_cancel₀ (ne_zero_of_pow_eq_one hk0 hw) (he.trans (mul_one w).symm))
    -- two sectors in the side do not share a ray
    have hshare : ∀ w w' : ℂ, w ^ k = 1 ∧ In w → w' ^ k = 1 ∧ In w' → w' ≠ w * rayStep k := by
      intro w w' hw hw' he
      rcases hbeside w' hw'.1 with ⟨-, ho⟩ | ⟨ho, -⟩
      · rw [he, mul_div_cancel_right₀ _ (rayStep_ne_zero k)] at ho
        exact ho hw.2
      · exact ho hw'.2
    have hne' : u * rayStep k ≠ u₀ * rayStep k := fun he =>
      hne (mul_right_cancel₀ (rayStep_ne_zero k) he)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
      rcases e4 with e4 | e4 <;>
      first
        | exact hstep u hu.1 (e2.trans e1.symm)
        | exact hstep u₀ hu₀.1 (e4.trans e3.symm)
        | exact hne (e1.trans e3.symm)
        | exact hne' (e2.trans e4.symm)
        | exact hshare u u₀ hu hu₀ (e3.trans e2.symm)
  -- the neighbourhood
  obtain ⟨O, hO, hOe⟩ := hj.isInducing.isOpen_iff.1 hfan.isOpenEmbedding.isOpen_range
  refine ⟨ball w₀ δ ∩ Φ ⁻¹' O, fun x hx => hεN (ball_subset_ball hδε hx.1),
    isOpen_ball.inter (hO.preimage Φ.continuous), ⟨mem_ball_self hδ, ?_⟩, ?_⟩
  · show Φ w₀ ∈ O
    rw [h.lift]
    exact hOe.ge (hey ▸ mem_range_self 0 : y ∈ range e)
  have heq : ball w₀ δ ∩ Φ ⁻¹' O ∩ openSolidTorus ∩ Φ ⁻¹' range j = L u₀ := by
    ext x
    constructor
    · rintro ⟨⟨⟨hxb, hxO⟩, hxo⟩, z₀, hz₀⟩
      obtain ⟨z, rfl⟩ : z₀ ∈ range e := hOe.le (show j z₀ ∈ O from hz₀ ▸ hxO)
      have hxU : j (e z) ∈ U := hz₀ ▸ h.image_eq.le (mem_image_of_mem Φ hxo)
      obtain ⟨u, hu, hzu⟩ := exists_mem_sector hk fun hz =>
        h.notMem_of_mem_graph ((hfan.mem_iff z).2 hz) hends hxU
      have hin : In u := by_contra fun hn => hout u hu hn z hzu hxU
      have hxL : x ∈ L u := ⟨hxo, _, mem_image_of_mem e hzu, hz₀⟩
      have hcu : ctr u = w₀ := by
        by_contra hne
        exact Set.disjoint_left.1 (hsep1 _ (hctrC u ⟨hu, hin⟩) _ hw₀C hne)
          (hctr u ⟨hu, hin⟩ hxL) hxb
      exact huniq u ⟨hu, hin⟩ hcu ▸ hxL
    · intro hx
      obtain ⟨_, ⟨z, -, rfl⟩, hz⟩ := hx.2
      exact ⟨⟨⟨hu₀w ▸ hctr u₀ hu₀ hx, show Φ x ∈ O from hz ▸ hOe.ge (mem_range_self z)⟩, hx.1⟩,
        e z, hz⟩
  rw [heq]
  exact ⟨hLc u₀ hu₀.2, hLne u₀ hu₀.1 hu₀.2⟩

end Manifold3.SeifertIsotopy

end
