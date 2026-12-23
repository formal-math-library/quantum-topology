import Canon.Other.Proofs.FiniteType.Clasper.Surgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Map
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Every graph clasper has its framed link

The charts at the two ends of a half of an edge glue, along their joint, to a map on a
neighbourhood of the oval of that half. It is injective, also jointly for all halves, and carries
a tube about the oval to a tube about the component of the associated link.

## Main results

* `Canon.GraphClasper.exists_isSurgeryLink`: tubes of the associated framed link exist.
-/

noncomputable section

open Set Topology Module Filter
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace GraphClasper

variable (G : GraphClasper o) (i : Fin G.numEdges × Bool)

/-- The constituent and end at which a half of an edge is attached. -/
def attach : Σ v, Fin (G.kind v).numEnds := G.endEquiv.symm i

/-- The way the band is reversed between the two charts of a half of an edge. -/
def reversal : Bool := (G.joined (G.attach i)).choose

/-- The chart at the constituent of a half of an edge. -/
def nearChart (p : V) : M :=
  G.constituentChart (G.attach i).1 ((G.kind (G.attach i).1).turn (G.attach i).2 p)

/-- The chart at the middle of an edge, in the coordinates of the constituent of one half. -/
def farChart (p : V) : M := G.edgeChart i.1 (edgeTurn i.2 (joinMap (G.reversal i) p))

/-- The two charts of a half of an edge, glued in the middle of their joint. -/
def halfChart (p : V) : M := if p 0 < 5 then G.nearChart i p else G.farChart i p

theorem nearChart_eq_farChart {p : V} (hp : p ∈ joint) : G.nearChart i p = G.farChart i p := by
  have h : G.nearChart i p = G.edgeChart (G.endEquiv (G.attach i)).1
      (edgeTurn (G.endEquiv (G.attach i)).2 (joinMap (G.reversal i) p)) :=
    (G.joined (G.attach i)).choose_spec p hp
  rw [show G.endEquiv (G.attach i) = i from G.endEquiv.apply_symm_apply i] at h
  exact h

variable {W : Set V}

/-- Where both charts are defined, seen from the constituent. -/
def halfDomain (W : Set V) : Set V :=
  {p | (6 < p 0 ∨ p ∈ W) ∧ (p 0 < 4 ∨ ∀ s, joinMap s p ∈ W)}

theorem continuous_joinMap (s : Bool) : Continuous (joinMap s) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
    cases s <;> fin_cases j <;> simp <;> fun_prop)

theorem isOpen_halfDomain (hW : IsOpen W) : IsOpen (halfDomain W) := by
  have h0 : Continuous fun p : V => p 0 := (UnknotTube.contDiff_coord 0).continuous
  refine ((isOpen_lt continuous_const h0).union hW).inter
    ((isOpen_lt h0 continuous_const).union ?_)
  show IsOpen {p : V | ∀ s, joinMap s p ∈ W}
  rw [show {p : V | ∀ s, joinMap s p ∈ W} = ⋂ s, joinMap s ⁻¹' W by ext p; simp]
  exact isOpen_iInter_of_finite fun s => hW.preimage (continuous_joinMap s)

/-- The oval lies in the domain. -/
theorem widen_roundOval_subset (hW : hairpin ⊆ W) : widen '' roundOval ⊆ halfDomain W := by
  rintro _ ⟨q, hq, rfl⟩
  have hs : widen.symm (widen q) ∈ roundOval := by simpa using hq
  refine ⟨(le_or_gt (widen q 0) 6).symm.imp id fun h => hW ((mem_hairpin_iff_widen h).2 hs),
    (lt_or_ge (widen q 0) 4).imp id fun h s => hW ((joinMap_mem_hairpin_iff_widen s h).2 hs)⟩

variable (hbox : ∀ p ∈ W, -3 < p 0 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2)

include hbox

theorem mem_slab {p : V} (hp : p ∈ W) (h : p 0 ≤ 6) : p ∈ slab := by
  obtain ⟨h0, h1, h2, -⟩ := hbox p hp
  rw [abs_lt] at h1 h2
  exact ⟨⟨h0.le, h⟩, ⟨h1.1.le, h1.2.le⟩, h2.1.le, h2.2.le⟩

theorem halfChart_eq_near {p : V} (hp : p ∈ halfDomain W) (h : p 0 ≤ 6) :
    G.halfChart i p = G.nearChart i p := by
  unfold halfChart
  split_ifs with h5
  · rfl
  · have hW : p ∈ W := hp.1.resolve_left (not_lt.2 h)
    exact (G.nearChart_eq_farChart i
      ⟨⟨by linarith [not_lt.1 h5], h⟩, (mem_slab hbox hW h).2⟩).symm

theorem halfChart_eq_far {p : V} (hp : p ∈ halfDomain W) (h : 4 ≤ p 0) :
    G.halfChart i p = G.farChart i p := by
  unfold halfChart
  split_ifs with h5
  · have hW : p ∈ W := hp.1.resolve_left (by linarith)
    exact G.nearChart_eq_farChart i ⟨⟨h, by linarith⟩, (mem_slab hbox hW (by linarith)).2⟩
  · rfl

theorem mirror_mem {p : V} (hp : p ∈ halfDomain W) (h : 4 ≤ p 0) :
    joinMap (G.reversal i) p ∈ W ∧ joinMap (G.reversal i) p ∈ slab := by
  have hm := hp.2.resolve_left (not_lt.2 h) (G.reversal i)
  exact ⟨hm, mem_slab hbox hm (by simp [joinMap]; linarith)⟩

theorem turn_mem_of_mem {p : V} (hp : p ∈ halfDomain W) (h : p 0 ≤ 6) :
    (G.kind (G.attach i).1).turn (G.attach i).2 p ∈ (G.kind (G.attach i).1).region ∧
      (G.kind (G.attach i).1).turn (G.attach i).2 p ∈ (G.kind (G.attach i).1).domain := by
  have hW : p ∈ W := hp.1.resolve_left (not_lt.2 h)
  exact Constituent.turn_mem _ _ (mem_slab hbox hW h) (hbox p hW).2.2.2.le

theorem halfChart_mem_region {p : V} (hp : p ∈ halfDomain W) : G.halfChart i p ∈ G.region := by
  rcases lt_or_ge (p 0) 5 with h | h
  · rw [G.halfChart_eq_near i hbox hp (by linarith)]
    exact .inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (G.turn_mem_of_mem i hbox hp (by linarith)).1⟩)
  · rw [G.halfChart_eq_far i hbox hp (by linarith)]
    exact .inr (mem_iUnion.2 ⟨_, mem_image_of_mem _
      (mem_iUnion.2 ⟨i.2, mem_image_of_mem _ (G.mirror_mem i hbox hp (by linarith)).2⟩)⟩)

/-- The glued charts of all halves of edges are jointly injective. -/
theorem halfChart_injective
    (hnode : ∀ j k : Fin 3, j ≠ k → ∀ p ∈ W, ∀ q ∈ W, nodeTurn j p ≠ nodeTurn k q)
    (hedge : ∀ p ∈ W, ∀ q ∈ W, edgeTurn false p ≠ edgeTurn true q)
    {i k : Fin G.numEdges × Bool} {p q : V} (hp : p ∈ halfDomain W) (hq : q ∈ halfDomain W)
    (h : G.halfChart i p = G.halfChart k q) : i = k ∧ p = q := by
  have near_near : ∀ {i k : Fin G.numEdges × Bool} {p q : V}, p ∈ halfDomain W →
      q ∈ halfDomain W → p 0 ≤ 6 → q 0 ≤ 6 → G.halfChart i p = G.halfChart k q →
      i = k ∧ p = q := by
    intro i k p q hp hq hp6 hq6 h
    rw [G.halfChart_eq_near i hbox hp hp6, G.halfChart_eq_near k hbox hq hq6] at h
    obtain ⟨hp', hpd⟩ := G.turn_mem_of_mem i hbox hp hp6
    obtain ⟨hq', hqd⟩ := G.turn_mem_of_mem k hbox hq hq6
    unfold nearChart at h
    suffices ∀ (x y : Σ v, Fin (G.kind v).numEnds),
        (G.kind x.1).turn x.2 p ∈ (G.kind x.1).region →
        (G.kind y.1).turn y.2 q ∈ (G.kind y.1).region →
        G.constituentChart x.1 ((G.kind x.1).turn x.2 p) =
          G.constituentChart y.1 ((G.kind y.1).turn y.2 q) → x = y ∧ p = q by
      obtain ⟨hx, rfl⟩ := this _ _ hp' hq' h
      exact ⟨G.endEquiv.symm.injective hx, rfl⟩
    rintro ⟨v, a⟩ ⟨w, b⟩ ha hb e
    obtain rfl : v = w := by
      by_contra hvw
      exact disjoint_left.1 (G.constituents_disjoint hvw) (mem_image_of_mem _ ha)
        ⟨_, hb, e.symm⟩
    have e' := (G.constituentChart_isPositiveEmbeddingOn v).injOn
      (Constituent.region_subset_domain _ ha) (Constituent.region_subset_domain _ hb) e
    obtain rfl : a = b := by
      by_contra hab
      exact hnode _ _ (fun hc => hab (Fin.castLE_injective _ hc)) p
        (hp.1.resolve_left (not_lt.2 hp6)) q (hq.1.resolve_left (not_lt.2 hq6)) e'
    exact ⟨rfl, nodeTurn_injective _ e'⟩
  have far_far : ∀ {i k : Fin G.numEdges × Bool} {p q : V}, p ∈ halfDomain W →
      q ∈ halfDomain W → 4 ≤ p 0 → 4 ≤ q 0 → G.halfChart i p = G.halfChart k q →
      i = k ∧ p = q := by
    intro i k p q hp hq hp4 hq4 h
    rw [G.halfChart_eq_far i hbox hp hp4, G.halfChart_eq_far k hbox hq hq4] at h
    obtain ⟨hp', hps⟩ := G.mirror_mem i hbox hp hp4
    obtain ⟨hq', hqs⟩ := G.mirror_mem k hbox hq hq4
    obtain ⟨e, a⟩ := i
    obtain ⟨f, b⟩ := k
    unfold farChart at h
    obtain rfl : e = f := by
      by_contra hef
      exact disjoint_left.1 (G.edges_disjoint hef)
        (mem_image_of_mem _ (mem_iUnion.2 ⟨a, mem_image_of_mem _ hps⟩))
        ⟨_, mem_iUnion.2 ⟨b, mem_image_of_mem _ hqs⟩, h.symm⟩
    have e' := (G.edgeChart_isPositiveEmbeddingOn e).injOn (mem_univ _) (mem_univ _) h
    obtain rfl : a = b := by
      cases a <;> cases b <;> first
        | rfl
        | exact absurd e' (hedge _ hp' _ hq')
        | exact absurd e'.symm (hedge _ hq' _ hp')
    refine ⟨rfl, ?_⟩
    have := congrArg (joinMap (G.reversal (e, a))) (edgeTurn_injective a e')
    rwa [joinMap_joinMap, joinMap_joinMap] at this
  have mixed : ∀ {i k : Fin G.numEdges × Bool} {p q : V}, p ∈ halfDomain W →
      q ∈ halfDomain W → p 0 < 5 → 5 ≤ q 0 → G.halfChart i p = G.halfChart k q →
      i = k ∧ p = q := by
    intro i k p q hp hq hp5 hq5 h
    have hp6 : p 0 ≤ 6 := by linarith
    obtain ⟨hp', hpd⟩ := G.turn_mem_of_mem i hbox hp hp6
    have hqs := (G.mirror_mem k hbox hq (by linarith)).2
    have hmem : G.nearChart i p ∈ G.constituentChart (G.attach i).1 ''
        (G.kind (G.attach i).1).region ∩ G.edgeChart k.1 '' edgeRegion := by
      refine ⟨mem_image_of_mem _ hp', ?_⟩
      rw [← G.halfChart_eq_near i hbox hp hp6, h, G.halfChart_eq_far k hbox hq (by linarith)]
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨k.2, mem_image_of_mem _ hqs⟩)
    obtain ⟨j, -, _, ⟨r, hr, rfl⟩, e⟩ := by simpa only [mem_iUnion] using G.inter_subset _ _ hmem
    have hW : p ∈ W := hp.1.resolve_left (by linarith)
    have e' := (G.constituentChart_isPositiveEmbeddingOn _).injOn
      (Constituent.turn_mem _ _ ⟨⟨by linarith [hr.1.1], hr.1.2⟩, hr.2⟩
        (by nlinarith [hr.1.1, sq_nonneg (r 1)])).2 hpd e
    obtain ⟨-, rfl⟩ := turn_joint_eq_turn hr ⟨(hbox p hW).2.1, (hbox p hW).2.2.1⟩ e'
    exact far_far hp hq hr.1.1 (by linarith) h
  rcases lt_or_ge (p 0) 5 with hp5 | hp5 <;> rcases lt_or_ge (q 0) 5 with hq5 | hq5
  · exact near_near hp hq (by linarith) (by linarith) h
  · exact mixed hp hq hp5 hq5 h
  · exact (mixed hq hp hq5 hp5 h.symm).imp Eq.symm Eq.symm
  · exact far_far hp hq (by linarith) (by linarith) h

/-- The glued charts are smooth and preserve orientation. -/
theorem halfChart_smooth (hW : IsOpen W) {p : V} (hp : p ∈ halfDomain W) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (G.halfChart i) p ∧
      PreservesOrientationAt (standardOrientation 3) o (G.halfChart i) p := by
  have hopen := (isOpen_halfDomain hW).mem_nhds hp
  have h0 : Continuous fun q : V => q 0 := (UnknotTube.contDiff_coord 0).continuous
  rcases lt_or_ge (p 0) 5 with h | h
  · have e : G.halfChart i =ᶠ[𝓝 p] G.nearChart i := by
      filter_upwards [hopen, (isOpen_lt h0 continuous_const).mem_nhds
        (show p 0 < 6 by linarith)] with q hq hq6
      exact G.halfChart_eq_near i hbox hq (le_of_lt hq6)
    obtain ⟨L, hL, hdet⟩ := exists_nodeTurn_linear
      (Fin.castLE (G.kind (G.attach i).1).numEnds_le (G.attach i).2)
    obtain ⟨h1, h2⟩ := (G.constituentChart_isPositiveEmbeddingOn (G.attach i).1).smooth_comp
      (g := (G.kind (G.attach i).1).turn (G.attach i).2) (Constituent.isOpen_chartDomain _)
      (G.turn_mem_of_mem i hbox hp (by linarith)).2
      (by rw [Constituent.turn_eq, ← hL]; exact L.contDiff)
      (by rw [Constituent.turn_eq, ← hL]; exact L.hasFDerivAt) hdet
    exact ⟨h1.congr_of_eventuallyEq e, h2.congr e⟩
  · have e : G.halfChart i =ᶠ[𝓝 p] G.farChart i := by
      filter_upwards [hopen, (isOpen_lt continuous_const h0).mem_nhds
        (show 4 < p 0 by linarith)] with q hq hq4
      exact G.halfChart_eq_far i hbox hq (le_of_lt hq4)
    obtain ⟨L, hL, hdet⟩ := exists_edgeTurn_linear i.2
    let s := G.reversal i
    let J : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[-v 0, cond s (v 1) (-v 1), cond s (-v 2) (v 2)]
        map_add' := fun v w => by cases s <;> ext j <;> fin_cases j <;> simp [add_comm]
        map_smul' := fun c v => by cases s <;> ext j <;> fin_cases j <;> simp }
    have hJ : joinMap s = fun v => !₂[(10 : ℝ), 0, 0] + J v := by
      funext v
      cases hs : s <;> ext j <;> fin_cases j <;> simp [joinMap, J, hs, sub_eq_add_neg]
    have hg : HasFDerivAt (edgeTurn i.2 ∘ joinMap s) (L.comp J) p := by
      rw [hJ, ← hL]
      exact L.hasFDerivAt.comp p (J.hasFDerivAt.const_add _)
    obtain ⟨h1, h2⟩ := (G.edgeChart_isPositiveEmbeddingOn i.1).smooth_comp
      (g := edgeTurn i.2 ∘ joinMap s) isOpen_univ (mem_univ _)
      (by rw [hJ, ← hL]; exact L.contDiff.comp (contDiff_const.add J.contDiff)) hg (by
        rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
        refine mul_pos hdet ?_
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
          Matrix.det_fin_three]
        cases hs : s <;> simp [J, hs, LinearMap.toMatrix_apply])
    exact ⟨h1.congr_of_eventuallyEq e, h2.congr e⟩

end GraphClasper

open GraphClasper in
/-- One tube about the oval in the glued charts gives tubes of the associated framed link. -/
theorem GraphClasper.exists_ovalLink (G : GraphClasper o) :
    ∃ (W : Set V) (K : Circle × ℂ → V), IsOpen W ∧ hairpin ⊆ W ∧
      (∀ p ∈ W, -3 < p 0 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2) ∧
      IsOrientedTube (standardOrientation 3) (widen '' roundOval) K ∧
      range K ⊆ halfDomain W ∧ (∀ q, K q 2 = 0 ↔ q.2.im = 0) ∧
      G.IsSurgeryLink fun i => G.halfChart i ∘ K := by
  obtain ⟨W, hW, hsub, hbox, hnode, hedge⟩ := exists_goodSet
  obtain ⟨K, hK, hKU, hiff⟩ :=
    exists_ovalTube (isOpen_halfDomain hW) (widen_roundOval_subset hsub)
  have hplane : ∀ z (t : ℝ), K (z, (t : ℂ)) 2 = 0 := fun z t => (hiff _).2 (by simp)
  set U := halfDomain W
  have hinj : ∀ i, InjOn (G.halfChart i) U := fun i p hp q hq h =>
    (G.halfChart_injective hbox hnode hedge hp hq h).2
  have hloc : ∀ i, ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G.halfChart i) p := fun i p hp =>
    isLocalDiffeomorphAt_of_injOn (isOpen_halfDomain hW)
      (fun q hq => (G.halfChart_smooth i hbox hW hq).1.contMDiffWithinAt) (hinj i)
      (fun q hq => (G.halfChart_smooth i hbox hW hq).2.bijective) hp
  have htube := fun i => hK.comp_of_subset hKU (hinj i) (hloc i)
    fun p hp => (G.halfChart_smooth i hbox hW hp).2
  refine ⟨W, K, hW, hsub, hbox, hK, hKU, hiff, ⟨htube, fun i k hik => ?_, inferInstance⟩,
    fun i => ⟨?_, ?_, fun z t ht => ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hik (G.halfChart_injective hbox hnode hedge (hKU (mem_range_self a))
      (hKU (mem_range_self b)) hb.symm).1
  · refine interior_maximal ?_ (htube i).isOpenEmbedding.isOpen_range
    rintro _ ⟨a, rfl⟩
    exact G.halfChart_mem_region i hbox (hKU (mem_range_self a))
  · have hcore : coreCircle (G.halfChart i ∘ K) = G.halfChart i '' (widen '' roundOval) := by
      rw [← hK.range_core, ← range_comp]; rfl
    have hdom := widen_roundOval_subset hsub
    rw [hcore]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hr : widen.symm p ∈ roundOval := by
        obtain ⟨q, hq, rfl⟩ := hp; simpa using hq
      rcases lt_or_ge (p 0) 5 with h | h
      · rw [G.halfChart_eq_near i hbox (hdom hp) (by linarith)]
        exact .inl (mem_image_of_mem _ (mem_image_of_mem _
          ((mem_hairpin_iff_widen (by linarith)).2 hr)))
      · rw [G.halfChart_eq_far i hbox (hdom hp) (by linarith)]
        exact .inr (mem_image_of_mem _ (mem_image_of_mem _
          ((joinMap_mem_hairpin_iff_widen _ (by linarith)).2 hr)))
    · rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨h, hh, rfl⟩, rfl⟩)
      · have hp' : p ∈ widen '' roundOval :=
          ⟨_, (mem_hairpin_iff_widen hp.1).1 hp, widen.apply_symm_apply p⟩
        exact ⟨p, hp', G.halfChart_eq_near i hbox (hdom hp') hp.1⟩
      · set p := joinMap (G.reversal i) h
        have h4 : 4 ≤ p 0 := by
          have := hh.1
          simp [p, joinMap]; linarith
        have hp' : p ∈ widen '' roundOval :=
          ⟨_, (joinMap_mem_hairpin_iff_widen (G.reversal i) h4).1
            (by rw [joinMap_joinMap]; exact hh), widen.apply_symm_apply p⟩
        refine ⟨p, hp', ?_⟩
        rw [G.halfChart_eq_far i hbox (hdom hp') h4]
        simp only [farChart, p, joinMap_joinMap]
  · have hp := hKU (mem_range_self (z, (t : ℂ)))
    show G.halfChart i (K (z, (t : ℂ))) ∈ _
    rcases lt_or_ge (K (z, (t : ℂ)) 0) 5 with h | h
    · rw [G.halfChart_eq_near i hbox hp (by linarith)]
      have hWp := hp.1.resolve_left (show ¬(6 < K (z, (t : ℂ)) 0) by linarith)
      exact .inl (mem_image_of_mem _ (mem_image_of_mem _
        ⟨mem_slab hbox hWp (by linarith), hplane z t, (hbox _ hWp).2.2.2.le⟩))
    · rw [G.halfChart_eq_far i hbox hp (by linarith)]
      obtain ⟨hm, hms⟩ := G.mirror_mem i hbox hp (by linarith)
      refine .inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨hms, ?_, (hbox _ hm).2.2.2.le⟩))
      cases hs : G.reversal i <;> simp [joinMap, hplane]

/-- Tubes of the associated framed link of a graph clasper exist. -/
theorem GraphClasper.exists_isSurgeryLink (G : GraphClasper o) : ∃ τ, G.IsSurgeryLink τ :=
  let ⟨_, _, _, _, _, _, _, _, h⟩ := G.exists_ovalLink
  ⟨_, h⟩

end Canon
