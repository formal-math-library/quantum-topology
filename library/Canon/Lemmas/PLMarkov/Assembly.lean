import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.PLMarkov.Generic
import Canon.Lemmas.PLMarkov.SlideClass
import Canon.Lemmas.PLMarkov.StabSlices

/-!
# Markov's theorem: from closures of braids to polygonal links

The hard direction of Markov's theorem is proved through polygonal links, for links with
numbered components: the holonomies of two isotopic links that are braided about the vertical
axis, with their slots labelled by the numbers of the components through them, are labelled
Markov equivalent.  Fine polygons inscribed in isotopic links are joined by slides of single
vertices, an inscribed polygon of a braided link is a positive polygonal link that carries the
labelled holonomy, and positive polygonal links joined by slides have labelled Markov equivalent
labelled braids.  This file puts these steps together and deduces the forms of Markov's theorem
for closed braids of words and for braids without labels.

## Main results

* `Braid.range_polyCurve_ofConfig`: a closed polygon of a cyclically indexed configuration
  sweeps out the component with its number of the polygonal link of the configuration.
* `Braid.IsBraided.exists_forall_lConjEquiv_inscribed`: fine polygons inscribed in a link that
  is braided about the vertical axis are embedded and positive, and their labelled braid is
  labelled Markov equivalent to the labelled holonomy of the link.
* `Braid.IsBraided.lMarkovEquiv_of_isotopic`: isotopic braided links have labelled Markov
  equivalent labelled holonomies.
* `Braid.lMarkovEquiv_of_isotopic_closedBraids`: closed braids that are isotopic as links with
  numbered components have labelled Markov equivalent braids.
* `Braid.IsBraided.markovEquiv_of_isotopic`: isotopic braided links have Markov equivalent
  holonomies.
* `Braid.markovEquiv_of_equivalent_closures`: braids with equivalent closures are Markov
  equivalent.
-/

open scoped Manifold

open PolyLink Real Set

namespace Braid

variable {n m : ℕ}

/-- The edges of a component of the polygonal link of a cyclically indexed configuration run
from each vertex of the component to the next one. -/
theorem mem_edgeList_ofConfig {N : ℕ} [NeZero N] {v : Fin m × ZMod N → R3} {c : Fin m}
    {e : R3 × R3} :
    e ∈ edgeList (ofConfig v c) ↔
      ∃ k : ZMod N, e = (v (c, k), v (Reidemeister.cyclicNext (Fin m) N (c, k))) := by
  rw [ofConfig, ofVertices, edgeList_ofFn, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(j.val : ZMod N), ?_⟩
    have h := configEquiv_shapeNext m N ⟨c, j⟩
    exact Prod.ext rfl (congrArg v h)
  · rintro ⟨k, rfl⟩
    have h1 : configEquiv m N ((configEquiv m N).symm (c, k)) = (c, k) :=
      Equiv.apply_symm_apply _ _
    have h2 := configEquiv_shapeNext m N ((configEquiv m N).symm (c, k))
    rw [h1] at h2
    refine ⟨⟨k.val, ZMod.val_lt k⟩, ?_⟩
    rw [← h2]
    exact Prod.ext (congrArg v h1) rfl

/-- A closed polygon of a cyclically indexed configuration, run through once in a period `2π`,
sweeps out the component with its number of the polygonal link of the configuration. -/
theorem range_polyCurve_ofConfig {N : ℕ} [NeZero N] (v : Fin m × ZMod N → R3) (c : Fin m) :
    (range fun t : ℝ => Reidemeister.polyCurve v c (N / (2 * π) * t)) =
      (ofConfig v).componentCarrier c := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  ext x
  simp only [mem_range, componentCarrier, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [Reidemeister.polyCurve_eq_edgePoint]
    refine ⟨_, mem_edgeList_ofConfig.2 ⟨((⌊(N : ℝ) / (2 * π) * t⌋ : ℤ) : ZMod N), rfl⟩, ?_⟩
    exact ⟨1 - Int.fract ((N : ℝ) / (2 * π) * t), Int.fract ((N : ℝ) / (2 * π) * t),
      by linarith [(Int.fract_lt_one ((N : ℝ) / (2 * π) * t)).le], Int.fract_nonneg _, by ring, rfl⟩
  · rintro ⟨e, he, hx⟩
    obtain ⟨k, rfl⟩ := mem_edgeList_ofConfig.1 he
    obtain ⟨s₁, s, hs₁, hs, hsum, rfl⟩ := hx
    have hs1 : s ≤ 1 := by linarith
    refine ⟨((k.val : ℝ) + s) * (2 * π / N), ?_⟩
    have e1 : (N : ℝ) / (2 * π) * (((k.val : ℝ) + s) * (2 * π / N)) = (k.val : ℝ) + s := by
      field_simp
    simp only
    rw [e1, Reidemeister.polyCurve_val_add v (c, k) ⟨hs, hs1⟩, Reidemeister.edgePoint]
    have : s₁ = 1 - s := by linarith
    rw [this]

/-- **Fine polygons inscribed in a braided link carry its labelled holonomy.**  For a smooth
link that is braided about the vertical axis, with holonomy `g` whose slots are labelled by the
numbers of the components through them, there is a number `M` such that for every `N ≥ M` and
every offset `a` the polygonal link with `N` vertices on each component inscribed in the link is
embedded and positive, and its labelled braid is conjugate to `g` with its labels. -/
theorem IsBraided.exists_forall_lConjEquiv_inscribed
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hB : IsBraided L) {g : BraidGroup (n + 1)} {lab : Fin (n + 1) → Fin m}
    (hg : IsLHolonomyOf (fun c => L c) g lab) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℝ,
      (ofConfig (Reidemeister.inscribed N a L)).Embedded ∧
      (ofConfig (Reidemeister.inscribed N a L)).Positive ∧
      ∀ x, LBraids (ofConfig (Reidemeister.inscribed N a L)) x →
        LConjEquiv (⟨n + 1, g, lab⟩ : (N : ℕ) × BraidGroup N × (Fin N → Fin m)) x := by
  obtain ⟨M₁, hM₁⟩ := hB.exists_forall_isConj_inscribed hg.isHolonomyOf
  obtain ⟨M₂, hM₂⟩ := hB.exists_isWinding_interp
  refine ⟨max (max M₁ M₂) 3, fun N hN a => ?_⟩
  have hN1 : M₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : M₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have : NeZero N := ⟨by omega⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨hemb, hpos, hwind, -⟩ := hM₁ N hN1 a
  have hE : (ofConfig (Reidemeister.inscribed N a L)).Embedded :=
    (embedded_ofConfig_iff hN3 _).2 hemb
  refine ⟨hE, fun e he => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc⟩ := he
    obtain ⟨k, rfl⟩ := mem_edgeList_ofConfig.1 hc
    exact hpos (c, k)
  · have : Nonempty (Fin m) := ⟨⟨0, hx.braids.pos⟩⟩
    obtain ⟨m₁, g₁, hg₁⟩ := hwind.exists_isHolonomyOf
    obtain ⟨lab₁, hl₁⟩ := hg₁.exists_isLHolonomyOf
    rw [hx.unique hE (hl₁.lBraids hwind (range_polyCurve_ofConfig _))]
    -- the straight deformation of the closed braid into the inscribed polygon
    have hw := hM₂ N hN2 a
    have hpath : (fun (c : Fin m) (t : ℝ) =>
        Reidemeister.polyCurve (Reidemeister.inscribed N a L) c (N / (2 * π) * t)) =
        fun c t => Reidemeister.interp (2 * π / N) a (L c) (t + a) := by
      funext c t
      rw [Reidemeister.polyCurve_inscribed (fun i => L.periodic i)]
      congr 1
      field_simp
      ring
    rw [hpath] at hl₁
    have h2 := hl₁.comp_add_const fun _ => -a
    have h3 : (fun (c : Fin m) (t : ℝ) =>
        Reidemeister.interp (2 * π / N) a (L c) (t + -a + a)) =
        fun c => Reidemeister.interp (2 * π / N) a (L c) := by
      funext c t
      rw [neg_add_cancel_right]
    rw [h3] at h2
    have h0 : (fun c t => (1 - (0 : ℝ)) • L c t +
        (0 : ℝ) • Reidemeister.interp (2 * π / N) a (L c) t) = fun c => L c := by
      funext c t
      simp
    have h1 : (fun c t => (1 - (1 : ℝ)) • L c t +
        (1 : ℝ) • Reidemeister.interp (2 * π / N) a (L c) t) =
        fun c => Reidemeister.interp (2 * π / N) a (L c) := by
      funext c t
      simp
    have hcont : ∀ c, Continuous fun p : ℝ × ℝ =>
        (1 - p.1) • L c p.2 + p.1 • Reidemeister.interp (2 * π / N) a (L c) p.2 := by
      intro c
      have hL : Continuous fun p : ℝ × ℝ => L c p.2 :=
        (L.contDiff c).continuous.comp continuous_snd
      have hP0 : Continuous (Reidemeister.interp (2 * π / N) a (L c)) :=
        (Reidemeister.continuous_polyPath _).comp
          ((continuous_id.sub continuous_const).div_const _)
      have hP : Continuous fun p : ℝ × ℝ => Reidemeister.interp (2 * π / N) a (L c) p.2 :=
        hP0.comp continuous_snd
      exact ((continuous_const.sub continuous_fst).smul hL).add (continuous_fst.smul hP)
    exact IsLHolonomyOf.lConjEquiv_of_family
      (Γ := fun u c t => (1 - u) • L c t + u • Reidemeister.interp (2 * π / N) a (L c) t)
      hcont hw (by rw [h0]; exact hg) (by rw [h1]; exact h2)

/-- **Markov's theorem with numbered components, for links that wind around the axis.**  The
holonomies of two links that are braided about the vertical axis and isotopic as links with
numbered components, the slots of each holonomy being labelled by the numbers of the components
through them, are labelled Markov equivalent.  Fine polygons inscribed in the two links are
positive embedded polygonal links that carry the two labelled holonomies and are joined by
slides of single vertices, and the relation `having labelled Markov equivalent labelled braids`
between positive embedded polygonal links is a Markov relation, hence is kept along such a
chain of slides. -/
theorem IsBraided.lMarkovEquiv_of_isotopic {n' k : ℕ}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hK : IsBraided K) (hK' : IsBraided K') {g : BraidGroup (n + 1)} {g' : BraidGroup (n' + 1)}
    {lab : Fin (n + 1) → Fin k} {lab' : Fin (n' + 1) → Fin k}
    (hg : IsLHolonomyOf (fun c => K c) g lab) (hg' : IsLHolonomyOf (fun c => K' c) g' lab')
    (hiso : K.IsotopicB K') :
    LMarkovEquiv (⟨n + 1, g, lab⟩ : (N : ℕ) × BraidGroup N × (Fin N → Fin k))
      ⟨n' + 1, g', lab'⟩ := by
  have hk : 0 < k := (lab 0).pos
  obtain ⟨N₀, hN₀⟩ := Reidemeister.exists_slideChain_of_isotopic hiso
  obtain ⟨M, hM⟩ := hK.exists_forall_lConjEquiv_inscribed hg
  obtain ⟨M', hM'⟩ := hK'.exists_forall_lConjEquiv_inscribed hg'
  set N := max (max N₀ M) (max M' 3) with hNdef
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN1 : M ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN2 : M' ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN3 : 3 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hemb, hpos, hbr⟩ := hM N hN1 0
  obtain ⟨hemb', hpos', hbr'⟩ := hM' N hN2 0
  have hE := LBraidsMarkovEquiv.markovRel (n := k) LBraidsMarkovEquiv.of_stab
  have hrel := hE.of_slideChain_ofConfig hE.class_of_genericSlideStep hN3 (hN₀ N hN0 0 0) hemb
    hpos hemb' hpos'
  obtain ⟨x, hx⟩ := exists_lBraids hk hemb hpos
  obtain ⟨y, hy⟩ := exists_lBraids hk hemb' hpos'
  exact (hbr x hx).lMarkovEquiv.trans
    ((hrel.2.2.2.2 x y hx hy).trans (hbr' y hy).lMarkovEquiv.symm)

/-- **Markov's theorem with numbered components, hard direction.**  Two closed braids that are
isotopic as links with numbered components have labelled Markov equivalent braids, the slots of
each braid being labelled by the numbers of the components through them: the labelling is
constant along the permutation of the strands and gives the base slot of every component its
number.  A closed braid of a word is braided about the vertical axis, and its labelled holonomy
is the braid of the word with these labels. -/
theorem lMarkovEquiv_of_isotopic_closedBraids {n n' l : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {f : Fin l → Fin n} {f' : Fin l → Fin n'}
    {C C' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hC : IsClosedBraidFrom w f C) (hC' : IsClosedBraidFrom w' f' C') (h : C.IsotopicB C')
    {lab : Fin n → Fin l} {lab' : Fin n' → Fin l}
    (hlab : ∀ k, lab (strandPerm w k) = lab k) (hf : ∀ c, lab (f c) = c)
    (hlab' : ∀ k, lab' (strandPerm w' k) = lab' k) (hf' : ∀ c, lab' (f' c) = c) :
    LMarkovEquiv (⟨n, BraidGroup.mk n (FreeGroup.mk w), lab⟩ :
        (n : ℕ) × BraidGroup n × (Fin n → Fin l))
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w'), lab'⟩ := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · -- without components there are no strands
    have hn : n = 0 := by
      by_contra hn
      obtain ⟨c, -, -⟩ := hC.1 ⟨0, Nat.pos_of_ne_zero hn⟩
      exact c.elim0
    have hn' : n' = 0 := by
      by_contra hn'
      obtain ⟨c, -, -⟩ := hC'.1 ⟨0, Nat.pos_of_ne_zero hn'⟩
      exact c.elim0
    subst hn hn'
    have hw : w = w' := by
      cases w with
      | nil =>
        cases w' with
        | nil => rfl
        | cons a _ => exact a.1.elim0
      | cons a _ => exact a.1.elim0
    have hl : lab = lab' := funext fun k => k.elim0
    rw [hw, hl]
    exact LMarkovEquiv.refl _
  obtain ⟨n, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by have := (f ⟨0, hl⟩).pos; omega⟩
  obtain ⟨n', rfl⟩ : ∃ n₀, n' = n₀ + 1 := ⟨n' - 1, by have := (f' ⟨0, hl⟩).pos; omega⟩
  have hcb : IsClosedBraid w C := ⟨f, hC⟩
  have hcb' : IsClosedBraid w' C' := ⟨f', hC'⟩
  exact hcb.isBraided.lMarkovEquiv_of_isotopic hcb'.isBraided (hC.isLHolonomyOf hlab hf)
    (hC'.isLHolonomyOf hlab' hf') h

/-- **Markov's theorem for links that wind around the axis.** The holonomies of two isotopic
links that are braided about the vertical axis are Markov equivalent: label the slots of the two
holonomies by the numbers of the components through them and forget the labels of the labelled
Markov equivalence. -/
theorem IsBraided.markovEquiv_of_isotopic {n' k : ℕ}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hK : IsBraided K) (hK' : IsBraided K') {g : BraidGroup (n + 1)} {g' : BraidGroup (n' + 1)}
    (hg : IsHolonomyOf (fun c => K c) g) (hg' : IsHolonomyOf (fun c => K' c) g')
    (hiso : K.IsotopicB K') : MarkovEquiv ⟨n + 1, g⟩ ⟨n' + 1, g'⟩ := by
  obtain ⟨lab, hl⟩ := hg.exists_isLHolonomyOf
  obtain ⟨lab', hl'⟩ := hg'.exists_isLHolonomyOf
  exact (hK.lMarkovEquiv_of_isotopic hK' hl hl' hiso).markovEquiv

/-- **Markov's theorem, hard direction.** Two braids with equivalent closures are Markov
equivalent. The closures are closed braids, which are braided about the vertical axis and whose
holonomies are the two braids. -/
theorem markovEquiv_of_equivalent_closures
    {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : BraidGroup n} {β' : BraidGroup m}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : IsClosure β L) (hL' : IsClosure β' L') (h : L.Equivalent L') :
    MarkovEquiv ⟨n, β⟩ ⟨m, β'⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
  obtain ⟨w, K, rfl, hK, hKL⟩ := hL
  obtain ⟨w', K', rfl, hK', hKL'⟩ := hL'
  obtain ⟨σ, hσ⟩ := h
  -- two closed braids that are isotopic as links with numbered components
  have hK₁ : IsClosedBraid w (K.reindex σ) := hK.reindex σ
  have hiso : (K.reindex σ).IsotopicB K' := ((hKL.reindex σ).trans hσ).trans hKL'.symm
  exact hK₁.isBraided.markovEquiv_of_isotopic hK'.isBraided hK₁.isHolonomyOf hK'.isHolonomyOf
    hiso

end Braid
