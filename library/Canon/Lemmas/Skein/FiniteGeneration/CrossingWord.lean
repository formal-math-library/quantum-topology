/-
The crossing word of a simple closed curve with a cut system of a surface, and the finiteness of
the classes of the curves with few crossings.
-/
import Canon.Lemmas.Skein.Fibred.Vertical
import Canon.Lemmas.Skein.FiniteGeneration.CellCurve
import Canon.Lemmas.Skein.FiniteGeneration.CurveTypes
import Canon.Lemmas.Skein.FiniteGeneration.EdgeNormalForm
import Canon.Lemmas.Skein.FiniteGeneration.EdgeTransverse

/-!
# The crossing word of a simple closed curve with a cut system

Let `cs` be a cut system of an oriented surface `F` (`Skein.CutSystem`).  A simple closed curve
of `F` which crosses the edges of `cs` transversally, at inner points, has a *crossing word*:
the edges it crosses in one period, in the order of the parameter, the direction of each
crossing, and the order along every edge of the points where it is crossed.

Two curves with the same word of positive length span the same submodule of the skein module of
`F × ℝ`: near the crossings both are brought to one normal form
(`Skein.Fibred.exists_normal_form_near_crossings`), and between the crossings they run in the
cells, which are contracted (`Skein.Fibred.coreSpan_eq_of_eqOn_marks`).  A curve with the empty
word lies in one cell, and the framed links over it are multiples of the empty link.  As there
are finitely many words of bounded length, the single curves in general position
(`Skein.CutSystem.IsGood`) without crossings which have a bounded number of points over the
edges span, all together, a finitely generated submodule of the skein algebra.  This is the
finiteness of the short curves in Bullock's proof that the skein algebra is finitely generated.

## Main definitions

* `Skein.CutSystem.HasWord cs k a up ord`: the simple closed curve `k` crosses the cut system
  with the word `(a, up, ord)`.

## Main results

* `Skein.CutSystem.coreSpan_eq_of_hasWord`: curves with the same word have the same span.
* `Skein.CutSystem.IsGood.shadow`: the shadow of a single curve in general position without
  crossings.
* `Skein.CutSystem.IsGood.exists_hasWord`: its crossing word.
* `Skein.CutSystem.exists_finite_forall_coreSpan_le`: the finiteness of the short curves.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A closed curve of the surface whose flat lift to the thickened surface is a core system is
itself a core system. -/
theorem isCoreSystem_of_prodMk_zero {k : ℝ → F}
    (h : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun (_ : Fin 1) s => (k s, (0 : ℝ)))) :
    IsCoreSystem I (fun _ : Fin 1 => k) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := h
  have hk : ContMDiff 𝓘(ℝ, ℝ) I ∞ k := contMDiff_fst.comp (hsm 0)
  refine ⟨fun _ => hk, fun _ s => congrArg Prod.fst (hper 0 s), fun _ s => ?_,
    fun i j s s' hss => ?_, fun _ s => Height.mem_interior_prod_real_iff.1 (hint 0 s)⟩
  · have hkd : MDifferentiableAt 𝓘(ℝ, ℝ) I k s := hk.mdifferentiableAt (by simp)
    have h0 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) s :=
      mdifferentiableAt_const
    have hd := mfderiv_prodMk hkd h0
    rw [mfderiv_const] at hd
    intro v v' hvv
    apply himm 0 s
    change mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => (k s, (0 : ℝ))) s v =
      mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => (k s, (0 : ℝ))) s v'
    rw [hd]
    exact Prod.ext hvv rfl
  · exact ⟨Subsingleton.elim i j, (hinj 0 0 s s' (Prod.ext hss rfl)).2⟩

end Skein.Fibred

namespace Skein.CutSystem

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The simple closed curve `k` of the surface **crosses the cut system with the word**
`(a, up, ord)` of length `l`: it meets the graph exactly at parameters
`s 0 < … < s (l - 1)` of `[0, 1)` and at their translates by integers; at the parameter `s t` it
crosses the edge `a t` at an inner point, with parameter `ξ t` on the edge, transversally, the
coordinate across the edge increasing exactly when `up t`; and `ord t t'` says that
`ξ t < ξ t'`. -/
def HasWord (cs : CutSystem I F) (k : ℝ → F) {l : ℕ} (a : Fin l → cs.Edge) (up : Fin l → Prop)
    (ord : Fin l → Fin l → Prop) : Prop :=
  ∃ s ξ : Fin l → ℝ, StrictMono s ∧ (∀ t, s t ∈ Ico (0 : ℝ) 1) ∧
    (∀ r, k r ∈ cs.graph ↔ ∃ t, ∃ m : ℤ, r = s t + m) ∧
    (∀ t, ξ t ∈ cs.dom (a t) \ edgeEnds (cs.ray (a t))) ∧
    (∀ t, k (s t) = cs.edge (a t) (ξ t, 0)) ∧
    (∀ t, deriv (fun r => (planeCoord (cs.edge (a t)) (k r)).2) (s t) ≠ 0) ∧
    (∀ t, up t ↔ 0 < deriv (fun r => (planeCoord (cs.edge (a t)) (k r)).2) (s t)) ∧
    ∀ t t', ord t t' ↔ ξ t < ξ t'

variable [IsManifold I ∞ F]

/-- **Curves with the same crossing word.**  Two simple closed curves of the surface which cross
the cut system with the same word of positive length span the same submodule of the skein
module: the framed links of `F × ℝ` with the flat lift of one curve as core are combinations of
those over the other curve. -/
theorem coreSpan_eq_of_hasWord [T2Space F] (cs : CutSystem I F)
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    {k₁ k₂ : ℝ → F} (hk₁ : IsCoreSystem I (fun _ : Fin 1 => k₁))
    (hk₂ : IsCoreSystem I (fun _ : Fin 1 => k₂)) {l : ℕ} (hl : 0 < l) {a : Fin l → cs.Edge}
    {up : Fin l → Prop} {ord : Fin l → Fin l → Prop} (h₁ : cs.HasWord k₁ a up ord)
    (h₂ : cs.HasWord k₂ a up ord) :
    coreSpan o R A (fun (_ : Fin 1) r => (k₁ r, (0 : ℝ))) =
      coreSpan o R A (fun (_ : Fin 1) r => (k₂ r, (0 : ℝ))) := by
  classical
  obtain ⟨s₁, ξ₁, hs₁, hs₁I, hcross₁, hξ₁, hk₁s, hD₁, hup₁, hord₁⟩ := h₁
  obtain ⟨s₂, ξ₂, hs₂, hs₂I, hcross₂, hξ₂, hk₂s, hD₂, hup₂, hord₂⟩ := h₂
  set sg : Fin l → ℝ := fun t => if up t then 1 else -1 with hsg
  have hsg' : ∀ t, sg t = 1 ∨ sg t = -1 := fun t => by
    by_cases ht : up t
    · exact Or.inl (if_pos ht)
    · exact Or.inr (if_neg ht)
  -- the hypotheses of the normal form, for a curve with the word and any target positions
  have key : ∀ {k : ℝ → F} (hk : IsCoreSystem I (fun _ : Fin 1 => k)) {s ξ : Fin l → ℝ}
      (hs : StrictMono s) (hsI : ∀ t, s t ∈ Ico (0 : ℝ) 1)
      (hcross : ∀ r, k r ∈ cs.graph ↔ ∃ t, ∃ m : ℤ, r = s t + m)
      (hξ : ∀ t, ξ t ∈ cs.dom (a t) \ edgeEnds (cs.ray (a t)))
      (hks : ∀ t, k (s t) = cs.edge (a t) (ξ t, 0))
      (hD : ∀ t, deriv (fun r => (planeCoord (cs.edge (a t)) (k r)).2) (s t) ≠ 0)
      (hup : ∀ t, up t ↔ 0 < deriv (fun r => (planeCoord (cs.edge (a t)) (k r)).2) (s t))
      (hord : ∀ t t', a t = a t' → (ξ t < ξ t' ↔ ξ₂ t < ξ₂ t')),
      ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∃ d > 0, ∃ k' : ℝ → F,
        IsCoreSystem I (fun _ : Fin 1 => k') ∧
        coreSpan o R A (fun (_ : Fin 1) r => (k' r, (0 : ℝ))) =
          coreSpan o R A (fun (_ : Fin 1) r => (k r, (0 : ℝ))) ∧
        (∀ r, k' r ∈ cs.graph ↔ ∃ t, ∃ m : ℤ, r = s t + m) ∧
        ∀ t r, |r - s t| ≤ d →
          k' r = cs.edge (a t) (ξ₂ t, sg t * c * Real.sin (2 * Real.pi * (r - s t))) := by
    intro k hk s ξ hs hsI hcross hξ hks hD hup hord
    refine exists_normal_form_near_crossings o R A cs.edge cs.isPlaneChart_edge cs.graph hk s a
      ξ ξ₂ sg hsg' hcross (fun t t' m hm => ?_) (fun t => ?_)
      (fun t => cs.exists_pos_forall_mem_graph_iff (a t) (hξ t) (hξ₂ t)) hord
      fun t t' hne x hx x' hx' heq => ?_
    · -- the crossing parameters are different modulo the integers
      have h1 : (m : ℝ) < 1 := by linarith [(hsI t').2, (hsI t).1]
      have h2 : (-1 : ℝ) < m := by linarith [(hsI t').1, (hsI t).2]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      have hm0 : m = 0 := by omega
      rw [hm0, Int.cast_zero, add_zero] at hm
      exact (hs.injective hm).symm
    · -- the lift of the curve to the chart around the edge
      have hε := cs.isPlaneChart_edge (a t)
      have hmem : k (s t) ∈ range (cs.edge (a t)) := ⟨_, (hks t).symm⟩
      refine ⟨fun r => planeCoord (cs.edge (a t)) (k r), ?_, ?_, ?_, ?_⟩
      · exact contMDiffAt_iff_contDiffAt.1
          ((hε.contMDiffAt_planeCoord hmem).comp (s t) (hk.1 0).contMDiffAt)
      · filter_upwards [(hk.1 0).continuous.continuousAt.preimage_mem_nhds
          (hε.isOpen_range.mem_nhds hmem)] with r hr
        exact (hε.apply_planeCoord hr).symm
      · change planeCoord (cs.edge (a t)) (k (s t)) = (ξ t, 0)
        rw [hks t, hε.planeCoord_apply]
      · change 0 < sg t * deriv (fun r => (planeCoord (cs.edge (a t)) (k r)).2) (s t)
        by_cases ht : up t
        · have hsgt : sg t = 1 := if_pos ht
          rw [hsgt, one_mul]
          exact (hup t).1 ht
        · have hneg : deriv (fun r => (planeCoord (cs.edge (a t)) (k r)).2) (s t) < 0 :=
            lt_of_le_of_ne (not_lt.1 fun h0 => ht ((hup t).2 h0)) (hD t)
          have hsgt : sg t = -1 := if_neg ht
          rw [hsgt]
          linarith
    · -- segments of inner points of different edges are disjoint
      have hx1 := uIcc_subset_edgeDom_diff_edgeEnds (hξ t) (hξ₂ t) hx
      have hx1' := uIcc_subset_edgeDom_diff_edgeEnds (hξ t') (hξ₂ t') hx'
      exact hx1.2 (cs.mem_edgeEnds_of_edge_eq (a t) (a t') hne x hx1.1 x' hx1'.1 heq).1
  obtain ⟨c₁, hc₁, H₁⟩ := key hk₁ hs₁ hs₁I hcross₁ hξ₁ hk₁s hD₁ hup₁ fun t t' _ => by
    rw [← hord₁, ← hord₂]
  obtain ⟨c₂, hc₂, H₂⟩ := key hk₂ hs₂ hs₂I hcross₂ hξ₂ hk₂s hD₂ hup₂ fun t t' _ => Iff.rfl
  have hc0 : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨d₁, hd₁, k₁', hk₁', e₁, hcr₁, hnf₁⟩ := H₁ _ hc0 (min_le_left _ _)
  obtain ⟨d₂, hd₂, k₂', hk₂', e₂, hcr₂, hnf₂⟩ := H₂ _ hc0 (min_le_right _ _)
  rw [← e₁, ← e₂]
  refine coreSpan_eq_of_eqOn_marks cs o R A hk₁' hk₂' hl hs₁ hs₂
    (fun t t' => by linarith [(hs₁I t').2, (hs₁I t).1])
    (fun t t' => by linarith [(hs₂I t').2, (hs₂I t).1]) hcr₁ hcr₂ (lt_min hd₁ hd₂)
    fun t x hx => ?_
  rw [hnf₁ t (s₁ t + x) (by rw [add_sub_cancel_left]; exact hx.trans (min_le_left _ _)),
    hnf₂ t (s₂ t + x) (by rw [add_sub_cancel_left]; exact hx.trans (min_le_right _ _)),
    add_sub_cancel_left, add_sub_cancel_left]

variable [FiniteDimensional ℝ E] {cs : CutSystem I F} {o : Manifold.Orientation I F}

/-- **The shadow of a single curve in general position without crossings** is a simple closed
curve of the surface, and the framed links on the curve span the same submodule of the skein
algebra as the framed links on the flat lift of the shadow. -/
theorem IsGood.shadow [T2Space F] (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R]
    (A : Rˣ) {K : Fin 1 → ℝ → F × ℝ} (h : cs.IsGood o K) (hcr : crossingSet Prod.fst K = ∅) :
    IsCoreSystem I (fun _ : Fin 1 => fun s => (K 0 s).1) ∧
      coreSpan (thickenedOrientation o) R A K =
        coreSpan (thickenedOrientation o) R A (fun (_ : Fin 1) s => ((K 0 s).1, (0 : ℝ))) := by
  have hsm : ∀ _ : Fin 1, ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun s => ((K 0 s).1, (0 : ℝ))) :=
    fun _ => (contMDiff_fst.comp (h.isCoreSystem.1 0)).prodMk contMDiff_const
  have hper : ∀ (_ : Fin 1) (s : ℝ), ((K 0 (s + 1)).1, (0 : ℝ)) = ((K 0 s).1, (0 : ℝ)) :=
    fun _ s => by rw [h.isCoreSystem.2.1 0 s]
  have hint : ∀ (_ : Fin 1) (s : ℝ), (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint ((K 0 s).1, (0 : ℝ)) :=
    fun _ s => Height.mem_interior_prod_real_iff.2 (h.isCoreSystem.fst_mem_interior 0 s)
  have hproj : ∀ (i : Fin 1) (s : ℝ), (((K 0 s).1, (0 : ℝ)) : F × ℝ).1 = (K i s).1 :=
    fun i s => by rw [Subsingleton.elim i 0]
  have hp := isFibred_fst hE o
  exact ⟨isCoreSystem_of_prodMk_zero
      (isCoreSystem_of_proj_eq hp h.isRegularOver hcr hsm hper hint hproj),
    coreSpan_eq_of_proj_eq hp R A h.isCoreSystem h.isRegularOver hcr hsm hper hint hproj⟩

/-- **The crossing word of a curve in general position.**  The shadow of a single curve in
general position with respect to a cut system crosses the cut system with a word whose length is
the complexity of the curve. -/
theorem IsGood.exists_hasWord [T2Space F] (hE : Module.finrank ℝ E = 2)
    {K : Fin 1 → ℝ → F × ℝ} (h : cs.IsGood o K) :
    ∃ (l : ℕ) (a : Fin l → cs.Edge) (up : Fin l → Prop) (ord : Fin l → Fin l → Prop),
      l = cs.complexity K ∧ cs.HasWord (fun s => (K 0 s).1) a up ord := by
  have hc := h.isCoreSystem
  have hfract : ∀ r : ℝ, K 0 (Int.fract r) = K 0 r := fun r => by
    have := hc.apply_add_intCast 0 (Int.fract r) ⌊r⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  -- the crossing parameters in one period
  set X : Set ℝ := {s | s ∈ Ico (0 : ℝ) 1 ∧ (K 0 s).1 ∈ cs.graph} with hX
  have hinj : InjOn (K 0) X := by
    rintro s ⟨hs, -⟩ s' ⟨hs', -⟩ hss
    obtain ⟨-, m, hm⟩ := hc.2.2.2.1 0 0 s s' hss
    have h1 : (m : ℝ) < 1 := by linarith [hs'.2, hs.1]
    have h2 : (-1 : ℝ) < m := by linarith [hs'.1, hs.2]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    have hm0 : m = 0 := by omega
    rw [hm, hm0, Int.cast_zero, add_zero]
  have himage : K 0 '' X = cs.hits K := by
    ext x
    constructor
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩
      exact ⟨⟨0, s, rfl⟩, hs⟩
    · rintro ⟨⟨i, s, rfl⟩, hx⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by rw [hfract]; exact hx⟩,
        hfract s⟩
  have hXfin : X.Finite := Finite.of_finite_image (by rw [himage]; exact h.finite_hits hE) hinj
  have hcard : hXfin.toFinset.card = cs.complexity K := by
    rw [← ncard_eq_toFinset_card X hXfin, complexity, ← himage, hinj.ncard_image]
  set s : Fin (cs.complexity K) ↪o ℝ := hXfin.toFinset.orderEmbOfFin hcard with hs
  have hsX : ∀ t, s t ∈ X := fun t =>
    hXfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard t)
  have hrange : range s = X := by
    rw [hs, Finset.range_orderEmbOfFin, Finite.coe_toFinset]
  have hcross : ∀ r, (K 0 r).1 ∈ cs.graph ↔ ∃ t, ∃ m : ℤ, r = s t + m := by
    intro r
    constructor
    · intro hr
      have hmem : Int.fract r ∈ X :=
        ⟨⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, by rw [hfract]; exact hr⟩
      rw [← hrange] at hmem
      obtain ⟨t, ht⟩ := hmem
      exact ⟨t, ⌊r⌋, by rw [ht, Int.fract_add_floor]⟩
    · rintro ⟨t, m, rfl⟩
      rw [hc.apply_add_intCast]
      exact (hsX t).2
  -- the edges and the positions of the crossings
  have hex : ∀ t, ∃ (a : cs.Edge) (x : ℝ), x ∈ cs.dom a ∧ cs.edge a (x, 0) = (K 0 (s t)).1 :=
    fun t => by
    obtain ⟨a, ha⟩ := cs.mem_graph_iff.1 (hsX t).2
    obtain ⟨x, hx, hxe⟩ := cs.mem_edgeSet_iff.1 ha
    exact ⟨a, x, hx, hxe⟩
  choose a ξ hξ hξe using hex
  refine ⟨cs.complexity K, a,
    fun t => 0 < deriv (fun r => (planeCoord (cs.edge (a t)) (K 0 r).1).2) (s t),
    fun t t' => ξ t < ξ t', rfl, s, ξ, s.strictMono, fun t => (hsX t).1, hcross,
    fun t => ⟨hξ t, fun hend => h.ne_end (a t) (ξ t) hend 0 (s t) (hξe t).symm⟩,
    fun t => (hξe t).symm, fun t => ?_, fun t => Iff.rfl, fun t t' => Iff.rfl⟩
  exact h.deriv_ne_zero (a t) 0 (s t) (cs.mem_edgeSet_iff.2 ⟨ξ t, hξ t, hξe t⟩)

/-- The framed links over a simple closed curve of the surface which does not meet the graph of
a cut system are multiples of the empty link: the curve lies in one cell. -/
theorem coreSpan_le_span_one_of_forall_notMem_graph [T2Space F] (hE : Module.finrank ℝ E = 2)
    (cs : CutSystem I F) (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    {k : ℝ → F} (hk : IsCoreSystem I (fun _ : Fin 1 => k)) (hoff : ∀ r, k r ∉ cs.graph) :
    coreSpan (thickenedOrientation o) R A (fun (_ : Fin 1) r => (k r, (0 : ℝ))) ≤
      Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  have hsub : range k ⊆ cs.cells := by
    rintro _ ⟨r, rfl⟩
    exact cs.mem_cells_of_notMem_graph (hk.2.2.2.2 0 r) (hoff r)
  obtain ⟨j, hj⟩ := cs.exists_subset_range_cell (isPreconnected_range (hk.1 0).continuous)
    (range_nonempty k) hsub
  exact coreSpan_le_span_one_of_fst_mem_range hE o R A (cs.isPlaneChart_cell j)
    (hk.prodMk (h := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    fun _ s => hj (mem_range_self s)

/-- **Finiteness of the short curves.**  For every cut system of the oriented surface `F` and
every `N` there is a finite subset of the skein algebra of `F` whose span contains the classes
of the framed links on every single curve in general position without crossings which has at
most `N` points over the edges: up to the span, such a curve is determined by its crossing
word, and there are finitely many words of length at most `N`. -/
theorem exists_finite_forall_coreSpan_le [T2Space F] (hE : Module.finrank ℝ E = 2)
    (cs : CutSystem I F) (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (N : ℕ) :
    ∃ S₀ : Set (SkeinAlgebra o R A), S₀.Finite ∧ ∀ K : Fin 1 → ℝ → F × ℝ, cs.IsGood o K →
      crossingSet Prod.fst K = ∅ → cs.complexity K ≤ N →
      coreSpan (thickenedOrientation o) R A K ≤ Submodule.span R S₀ := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  -- the words of length at most `N`, and those of a simple closed curve
  let W : Type :=
    Σ l : Fin (N + 1), (Fin l → cs.Edge) × (Fin l → Prop) × (Fin l → Fin l → Prop)
  let Q : W → Prop := fun y =>
    ∃ k : ℝ → F, IsCoreSystem I (fun _ : Fin 1 => k) ∧ cs.HasWord k y.2.1 y.2.2.1 y.2.2.2
  -- one curve for every word, and one framed link on it
  choose k hk hkw using fun y : {y : W // Q y} => y.2
  have hflat : ∀ y, IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun (_ : Fin 1) r => (k y r, (0 : ℝ))) :=
    fun y => (hk y).prodMk (h := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl
  choose b hb hbc using fun y => (hflat y).exists_isBandFamily hE3
  let L : {y : W // Q y} → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := fun y =>
    ⟨bandSet (b y), 1, b y, hb y, rfl⟩
  have hspan : ∀ y, coreSpan (thickenedOrientation o) R A
      (fun (_ : Fin 1) r => (k y r, (0 : ℝ))) =
      Submodule.span R {SkeinModule.mk (thickenedOrientation o) R A (L y)} := fun y =>
    coreSpan_eq_span_singleton (thickenedOrientation o) hE3 R A (hb y) (hbc y) (L := L y) rfl
  refine ⟨insert 1 (range fun y => SkeinModule.mk (thickenedOrientation o) R A (L y)),
    (finite_range _).insert _, fun K hK hcr hN => ?_⟩
  obtain ⟨hsh, hspanK⟩ := hK.shadow hE R A hcr
  obtain ⟨l, a, up, ord, hl, hw⟩ := hK.exists_hasWord hE
  rw [hspanK]
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · -- no crossing: the curve lies in a cell
    subst h0
    obtain ⟨s, ξ, -, -, hcross, -⟩ := hw
    refine (coreSpan_le_span_one_of_forall_notMem_graph hE cs o R A hsh fun r hr => ?_).trans
      (Submodule.span_mono (singleton_subset_iff.2 (mem_insert _ _)))
    obtain ⟨t, -⟩ := (hcross r).1 hr
    exact t.elim0
  · -- the curve chosen for the word
    have hlN : l < N + 1 := by omega
    let y : W := ⟨⟨l, hlN⟩, a, up, ord⟩
    have hQ : Q y := ⟨_, hsh, hw⟩
    rw [coreSpan_eq_of_hasWord cs (thickenedOrientation o) R A hsh (hk ⟨y, hQ⟩) hpos hw
      (hkw ⟨y, hQ⟩), hspan]
    exact Submodule.span_mono (singleton_subset_iff.2 (mem_insert_of_mem _ ⟨⟨y, hQ⟩, rfl⟩))

end Skein.CutSystem
