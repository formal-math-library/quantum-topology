/-
The cut manifold beside a band.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.PathConnected

/-!
# The cut manifold beside a band

An open product neighbourhood `c : S × ℝ → M` of a set `S` with a closed band `c (S × [-1, 1])`
leaves the complement `Z` of the open band.  It is a retract of the complement of the middle, so
it is locally connected with `M`.  When the band over a part `B` of `S` is put back, the
components of `Z` away from that band stay, and those beside it join it to one component when `B`
is connected.

## Main results

* `NormalSurfaces.TorusFamily.connectedComponentIn_union_band_of_disjoint`,
  `NormalSurfaces.TorusFamily.connectedComponentIn_union_band`: the components with a band put
  back.
-/

open Set Topology

namespace NormalSurfaces.TorusFamily

variable {M : Type*} [TopologicalSpace M] {S : Set M} {c : S × ℝ → M} (hc : IsOpenEmbedding c)
  (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))

include hc hcl in
/-- Closed parts of the closed band have closed images. -/
theorem isClosed_image_of_subset_band {K : Set (S × ℝ)} (hK : IsClosed K)
    (hsub : K ⊆ {p | p.2 ∈ Icc (-1 : ℝ) 1}) : IsClosed (c '' K) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨p, -, rfl⟩ := closure_minimal (image_mono hsub) hcl hy
  refine ⟨p, ?_, rfl⟩
  rw [← hK.closure_eq, hc.isInducing.closure_eq_preimage_closure_image]
  exact hy

include hc in
/-- The cut manifold is closed. -/
theorem isClosed_compl_band : IsClosed (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
  (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl

include hc hcl in
/-- The cut manifold is locally connected, as a retract of an open set. -/
theorem locallyConnectedSpace_compl_band [LocallyConnectedSpace M] :
    LocallyConnectedSpace ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  classical
  let Z : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  let mid : Set M := c '' {p | p.2 = 0}
  have hmid : IsClosed mid := isClosed_image_of_subset_band hc hcl
    (isClosed_eq continuous_snd continuous_const) fun p (hp : p.2 = 0) => by simp [hp]
  let U : Set M := midᶜ
  have : LocallyConnectedSpace U := hmid.isOpen_compl.locallyConnectedSpace
  let up : Set M := c '' {p | p.2 ∈ Icc (0 : ℝ) 1}
  let down : Set M := c '' {p | p.2 ∈ Icc (-1 : ℝ) 0}
  let g : M → M := fun x =>
    if x ∈ up then Function.extend c (fun p => c (p.1, 1)) id x
    else if x ∈ down then Function.extend c (fun p => c (p.1, -1)) id x else x
  have hext : ∀ (t : ℝ) p, Function.extend c (fun p => c (p.1, t)) id (c p) = c (p.1, t) :=
    fun t p => hc.injective.extend_apply _ _ p
  have hup : ∀ p : S × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → g (c p) = c (p.1, 1) := fun p hp => by
    simp only [g, up, if_pos (mem_image_of_mem c (show p ∈ {q : S × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
      from hp)), hext]
  have hdown : ∀ p : S × ℝ, p.2 ∈ Icc (-1 : ℝ) 0 → p.2 ≠ 0 → g (c p) = c (p.1, -1) :=
    fun p hp hne => by
      have hnup : c p ∉ up := fun h => hne (le_antisymm hp.2
        ((hc.injective.mem_set_image).1 h).1)
      simp only [g, if_neg hnup, down, if_pos (mem_image_of_mem c
        (show p ∈ {q : S × ℝ | q.2 ∈ Icc (-1 : ℝ) 0} from hp)), hext]
  have hout : ∀ x ∈ Z, g x = x := by
    intro x hx
    by_cases h : x ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
    · obtain ⟨p, hp, rfl⟩ := h
      have he : p.2 = 1 ∨ p.2 = -1 := by
        by_contra hne
        exact hx ⟨p, ⟨hp.1.lt_of_ne fun e => hne (.inr e.symm),
          hp.2.lt_of_ne fun e => hne (.inl e)⟩, rfl⟩
      rcases he with e | e
      · rw [hup p (by simp [e]), ← e]
      · rw [hdown p (by simp [e]) (by simp [e]), ← e]
    · have h1 : x ∉ up := fun ⟨p, hp, e⟩ => h ⟨p, ⟨by linarith [hp.1], hp.2⟩, e⟩
      have h2 : x ∉ down := fun ⟨p, hp, e⟩ => h ⟨p, ⟨hp.1, by linarith [hp.2]⟩, e⟩
      simp only [g, if_neg h1, if_neg h2]
  have hmaps : ∀ x ∈ U, g x ∈ Z := by
    intro x hx
    by_cases h : x ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
    · obtain ⟨p, hp, rfl⟩ := h
      have hne : p.2 ≠ 0 := fun e => hx ⟨p, e, rfl⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hdown p ⟨hp.1.le, hlt.le⟩ hne]
        exact fun ⟨q, hq, e⟩ => hq.1.ne' (by rw [hc.injective e])
      · rw [hup p ⟨hgt.le, hp.2.le⟩]
        exact fun ⟨q, hq, e⟩ => hq.2.ne (by rw [hc.injective e])
    · rw [hout x h]
      exact h
  have hupc : IsClosed up := isClosed_image_of_subset_band hc hcl
    (isClosed_Icc.preimage continuous_snd) fun p hp => ⟨by linarith [hp.1], hp.2⟩
  have hdownc : IsClosed down := isClosed_image_of_subset_band hc hcl
    (isClosed_Icc.preimage continuous_snd) fun p hp => ⟨hp.1, by linarith [hp.2]⟩
  have hcont : ∀ t : ℝ, ContinuousOn (Function.extend c (fun p => c (p.1, t)) id) (range c) :=
    fun t => by
      rintro _ ⟨p, rfl⟩
      refine (hc.continuousAt_iff.1 ?_).continuousWithinAt
      rw [show Function.extend c (fun p => c (p.1, t)) id ∘ c = fun p => c (p.1, t) from
        funext (hext t)]
      exact (hc.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
  have hg : ContinuousOn g U := by
    have hcover : U ⊆ (U ∩ up) ∪ (U ∩ down) ∪ (U ∩ Z) := fun x hx => by
      by_cases h : x ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
      · obtain ⟨p, hp, rfl⟩ := h
        rcases le_total 0 p.2 with h0 | h0
        · exact .inl (.inl ⟨hx, p, ⟨h0, hp.2.le⟩, rfl⟩)
        · exact .inl (.inr ⟨hx, p, ⟨hp.1.le, h0⟩, rfl⟩)
      · exact .inr ⟨hx, h⟩
    have h1 : ContinuousOn g (U ∩ up) := ((hcont 1).mono fun x hx => image_subset_range _ _ hx.2)
      |>.congr fun x ⟨_, p, hp, e⟩ => by rw [← e, hup p hp, hext]
    have h2 : ContinuousOn g (U ∩ down) :=
      ((hcont (-1)).mono fun x hx => image_subset_range _ _ hx.2).congr
        fun x ⟨hxU, p, hp, e⟩ => by
        rw [← e, hdown p hp fun e0 => hxU ⟨p, e0, e⟩, hext]
    have h3 : ContinuousOn g (U ∩ Z) := continuousOn_id.congr fun x hx => hout x hx.2
    intro x hx
    refine ContinuousWithinAt.mono ?_ hcover
    refine ((?_ : ContinuousWithinAt g (U ∩ up) x).union ?_).union ?_
    · exact if h : x ∈ up then h1 x ⟨hx, h⟩ else continuousWithinAt_of_notMem_closure fun h' =>
        h (hupc.closure_subset_iff.2 inter_subset_right h')
    · exact if h : x ∈ down then h2 x ⟨hx, h⟩ else
        continuousWithinAt_of_notMem_closure fun h' =>
        h (hdownc.closure_subset_iff.2 inter_subset_right h')
    · exact if h : x ∈ Z then h3 x ⟨hx, h⟩ else continuousWithinAt_of_notMem_closure fun h' =>
        h ((isClosed_compl_band hc).closure_subset_iff.2 inter_subset_right h')
  have hZU : Z ⊆ U := fun x hx ⟨p, hp, e⟩ => hx ⟨p, by simp [show p.2 = 0 from hp], e⟩
  let r : U → Z := fun x => ⟨g x, hmaps x x.2⟩
  exact (IsQuotientMap.of_inverse (f := fun z : Z => (⟨z, hZU z.2⟩ : U)) (g := r) (by fun_prop)
    (hg.domRestrict.subtype_mk _)
    fun z => Subtype.ext (hout z z.2)).isCoinducing.locallyConnectedSpace

variable [LocallyConnectedSpace M] {B : Set M}

include hc hcl in
/-- A component of the cut manifold away from a band is a component with that band put back. -/
theorem connectedComponentIn_union_band_of_disjoint
    (hB : IsClosed ((↑) ⁻¹' B : Set S)) {x : M}
    (hx : x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (hd : Disjoint (connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)
      (c '' {p | (p.1 : M) ∈ B ∧ p.2 ∈ Icc (-1 : ℝ) 1})) :
    connectedComponentIn ((c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∪
        c '' {p | (p.1 : M) ∈ B ∧ p.2 ∈ Ioo (-1 : ℝ) 1}) x =
      connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x := by
  let Z : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  let K : Set M := c '' {p | (p.1 : M) ∈ B ∧ p.2 ∈ Icc (-1 : ℝ) 1}
  have hK : IsClosed K := isClosed_image_of_subset_band hc hcl
    ((hB.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)) fun p hp => hp.2
  refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_mono x subset_union_left)
  obtain ⟨C, hC, hCeq⟩ : ∃ C, IsOpen C ∧ C ∩ Z = connectedComponentIn Z x := by
    have := locallyConnectedSpace_compl_band hc hcl
    obtain ⟨C, hC, hC'⟩ := IsInducing.subtypeVal.isOpen_iff.1
      (isOpen_connectedComponent (x := (⟨x, hx⟩ : Z)))
    refine ⟨C, hC, ?_⟩
    rw [connectedComponentIn_eq_image hx, ← hC', Subtype.image_preimage_coe, inter_comm]
  have hcomp : IsClosed (connectedComponentIn Z x) := by
    rw [connectedComponentIn_eq_image hx]
    exact (isClosed_compl_band hc).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  by_contra hyC
  obtain ⟨z, hzc, hz1, hz2⟩ := isPreconnected_connectedComponentIn (C ∩ Kᶜ)
    (connectedComponentIn Z x)ᶜ (hC.inter hK.isOpen_compl) hcomp.isOpen_compl
    (fun z _ => (em (z ∈ connectedComponentIn Z x)).imp
      (fun h => ⟨(hCeq.symm ▸ h :).1, disjoint_left.1 hd h⟩) id)
    ⟨x, mem_connectedComponentIn (.inl hx), (hCeq ▸ mem_connectedComponentIn hx :).1,
      disjoint_left.1 hd (mem_connectedComponentIn hx)⟩
    ⟨y, hy, hyC⟩
  rcases connectedComponentIn_subset _ _ hzc with hzZ | ⟨p, hp, rfl⟩
  · exact hz2 (hCeq ▸ ⟨hz1.1, hzZ⟩)
  · exact hz1.2 ⟨p, ⟨hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩

include hc hcl in
/-- **The component beside a band that is put back**: for a connected part `B` it is the band
with the components of the cut manifold at its two ends. -/
theorem connectedComponentIn_union_band (hB : IsClosed ((↑) ⁻¹' B : Set S))
    (hconn : IsPreconnected ((↑) ⁻¹' B : Set S)) {b : S} (hb : (b : M) ∈ B) :
    connectedComponentIn ((c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∪
        c '' {p | (p.1 : M) ∈ B ∧ p.2 ∈ Ioo (-1 : ℝ) 1}) (c (b, 0)) =
      connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (b, 1)) ∪
        connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (b, -1)) ∪
          c '' {p | (p.1 : M) ∈ B ∧ p.2 ∈ Ioo (-1 : ℝ) 1} := by
  let Z : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  let K : Set M := c '' {p | (p.1 : M) ∈ B ∧ p.2 ∈ Icc (-1 : ℝ) 1}
  let W : Set M := Z ∪ c '' {p | (p.1 : M) ∈ B ∧ p.2 ∈ Ioo (-1 : ℝ) 1}
  have hend : ∀ {s : S} {t : ℝ}, t = 1 ∨ t = -1 → c (s, t) ∈ Z := fun ht ⟨q, hq, e⟩ => by
    rw [hc.injective e] at hq
    rcases ht with rfl | rfl
    exacts [lt_irrefl _ hq.2, lt_irrefl _ hq.1]
  have hside : ∀ {t : ℝ}, t = 1 ∨ t = -1 → ∀ {s : S}, (s : M) ∈ B →
      c (s, t) ∈ connectedComponentIn Z (c (b, t)) := fun {t} ht {s} hs =>
    (hconn.image _ (hc.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
      |>.subset_connectedComponentIn ⟨b, hb, rfl⟩ (by rintro _ ⟨u, -, rfl⟩; exact hend ht)
        ⟨s, hs, rfl⟩
  have hKW : K ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases h : c p ∈ Z
    · exact .inl h
    · obtain ⟨q, hq, e⟩ := not_not.1 h
      exact .inr ⟨p, ⟨hp.1, hc.injective e ▸ hq⟩, rfl⟩
  have hKc : IsPreconnected K := by
    rw [show K = (c '' (((↑) ⁻¹' B : Set S) ×ˢ Icc (-1 : ℝ) 1)) from rfl]
    exact (hconn.prod (convex_Icc _ _).isPreconnected).image _ hc.continuous.continuousOn
  have hmid : c (b, 0) ∈ K := ⟨(b, 0), ⟨hb, by norm_num⟩, rfl⟩
  refine Subset.antisymm (fun y hy => ?_) ?_
  · rcases connectedComponentIn_subset _ _ hy with hyZ | hyB
    swap
    · exact .inr hyB
    by_cases hd : Disjoint (connectedComponentIn Z y) K
    · have h := connectedComponentIn_union_band_of_disjoint hc hcl hB hyZ hd
      rw [← connectedComponentIn_eq hy] at h
      exact absurd (h ▸ mem_connectedComponentIn (hKW hmid) :)
        (fun h' => disjoint_left.1 hd h' hmid)
    obtain ⟨_, hzy, p, ⟨hpB, hp⟩, rfl⟩ := not_disjoint_iff.1 hd
    have hpe : p.2 = 1 ∨ p.2 = -1 := by
      by_contra hne
      exact connectedComponentIn_subset _ _ hzy ⟨p, ⟨hp.1.lt_of_ne fun e => hne (.inr e.symm),
        hp.2.lt_of_ne fun e => hne (.inl e)⟩, rfl⟩
    have hy' : y ∈ connectedComponentIn Z (c (b, p.2)) := by
      rw [connectedComponentIn_eq (hside hpe hpB), ← connectedComponentIn_eq hzy]
      exact mem_connectedComponentIn hyZ
    rcases hpe with e | e <;> rw [e] at hy'
    exacts [.inl (.inl hy'), .inl (.inr hy')]
  · have hKsub : K ⊆ connectedComponentIn W (c (b, 0)) :=
      hKc.subset_connectedComponentIn hmid hKW
    have hends : ∀ t : ℝ, t = 1 ∨ t = -1 →
        connectedComponentIn Z (c (b, t)) ⊆ connectedComponentIn W (c (b, 0)) := fun t ht => by
      have hmem : c (b, t) ∈ K := ⟨(b, t), ⟨hb, by rcases ht with rfl | rfl <;> norm_num⟩, rfl⟩
      rw [connectedComponentIn_eq (hKsub hmem)]
      exact connectedComponentIn_mono _ subset_union_left
    exact union_subset (union_subset (hends 1 (.inl rfl)) (hends (-1) (.inr rfl)))
      fun z ⟨p, hp, e⟩ => hKsub ⟨p, ⟨hp.1, Ioo_subset_Icc_self hp.2⟩, e⟩

end NormalSurfaces.TorusFamily
