/-
Gluing along a pattern as a continuous map of moduli spaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# The gluing map

Deformations of the curves glued glue to a deformation of the glued curve: the joined marked
points stay nodes, and the dilatation is the same.  So gluing along a pattern is a continuous map
from a product of moduli spaces.

## Main definitions

* `glueMap`: the gluing map along a pattern.

## Main results

* `isDeformationWithin_of_isGluing`, `glueMap_eq`.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

variable {g n : ℕ} {ι : Type} {gs ns : ι → ℕ} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
  {C : StableNodalCurve g n} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {i : ∀ v, (Cs v).carrier → C.carrier}

section Fibres

variable (hn : C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
  Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins)
include hn

/-- Two branches of a node of a summand make a node of the glued curve. -/
theorem mem_nodePairs_apply {v : ι} {x y : (Cs v).carrier} (h : s(x, y) ∈ (Cs v).nodePairs) :
    s(i v x, i v y) ∈ C.nodePairs := by
  rw [hn]
  exact Or.inl (mem_iUnion.2 ⟨v, _, h, Sym2.map_mk _ _ _⟩)

/-- Two joined marked points make a node of the glued curve. -/
theorem mem_nodePairs_joined {p q : Σ v, Fin (ns v)} (h : s(p, q) ∈ joins) :
    s(i p.1 ((Cs p.1).mark p.2), i q.1 ((Cs q.1).mark q.2)) ∈ C.nodePairs := by
  rw [hn]
  exact Or.inr ⟨_, h, Sym2.map_mk _ _ _⟩

variable (hb : Injective fun p : Σ v, (Cs v).carrier => i p.1 p.2)
include hb

/-- A point of a summand is a branch of the glued curve when it is one there or a joined mark. -/
theorem apply_mem_branchSet_iff {v : ι} {x : (Cs v).carrier} :
    i v x ∈ C.branchSet ↔
      x ∈ (Cs v).branchSet ∨ ∃ a, (Cs v).mark a = x ∧ ∃ z ∈ joins, ⟨v, a⟩ ∈ z := by
  have hS : C.branchSet = {y | ∃ z ∈ C.nodePairs, y ∈ z} := ext fun y => mem_branchSet_iff
  rw [hS, hn, branches_eq_of_partition i]
  simp only [mem_union, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨w, y, hy, hyx⟩ | ⟨p, ⟨z, hz, hp⟩, hpx⟩)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (hb (a₁ := ⟨w, y⟩) (a₂ := ⟨v, x⟩) hyx)
      exact Or.inl (eq_of_heq h ▸ hy)
    · obtain ⟨a, rfl, ha⟩ := eq_markOf_of_apply_eq hb hpx
      exact Or.inr ⟨a, ha, z, hz, hp⟩
  · rintro (h | ⟨a, rfl, z, hz, hz'⟩)
    exacts [Or.inl ⟨v, x, h, rfl⟩, Or.inr ⟨⟨v, a⟩, ⟨z, hz, hz'⟩, rfl⟩]

/-- What has the image of a branch of a summand is that node of the summand. -/
theorem eq_of_toGlued_apply_eq_branch {v w : ι} {x : (Cs v).carrier} {y : (Cs w).carrier}
    (hx : x ∈ (Cs v).branchSet) (h : C.toGlued (i w y) = C.toGlued (i v x)) :
    ∃ hwv : w = v, (Cs v).toGlued (hwv ▸ y) = (Cs v).toGlued x := by
  rcases toGlued_eq_iff.1 h with h' | h'
  · obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 (hb (a₁ := ⟨w, y⟩) (a₂ := ⟨v, x⟩) h')
    exact ⟨rfl, congrArg _ (eq_of_heq h'')⟩
  obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hx
  have hz' : Sym2.map (i v) z ∈ C.nodePairs := hn ▸ Or.inl (mem_iUnion.2 ⟨v, z, hz, rfl⟩)
  have hy := eq_of_mem_nodePairs h' hz' (Sym2.mem_mk_right _ _) (Sym2.mem_map.2 ⟨x, hxz, rfl⟩)
  obtain ⟨y', hy', hyy⟩ := Sym2.mem_map.1 (hy ▸ Sym2.mem_mk_left (i w y) (i v x))
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 (hb (a₁ := ⟨v, y'⟩) (a₂ := ⟨w, y⟩) hyy)
  obtain rfl := eq_of_heq h''
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne y' x with rfl | hne
  · rfl
  · exact toGlued_eq_of_mem_nodePairs ((Sym2.mem_and_mem_iff hne).1 ⟨hy', hxz⟩ ▸ hz)

/-- What has the image of a joined marked point is that or the one joined to it. -/
theorem exists_mark_of_toGlued_apply_eq {v w : ι} {a : Fin (ns v)} {y : (Cs w).carrier}
    (h : C.toGlued (i w y) = C.toGlued (i v ((Cs v).mark a))) :
    ∃ b, y = (Cs w).mark b ∧
      C.toGlued (i w ((Cs w).mark b)) = C.toGlued (i v ((Cs v).mark a)) := by
  rcases toGlued_eq_iff.1 h with h' | h'
  · obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 (hb (a₁ := ⟨w, y⟩) (a₂ := ⟨v, _⟩) h')
    exact ⟨a, eq_of_heq h'', rfl⟩
  rw [hn] at h'
  rcases h' with h' | ⟨z, -, hz⟩
  · obtain ⟨u, z, hz, hze⟩ := mem_iUnion.1 h'
    obtain ⟨x, hx, hxe⟩ := Sym2.mem_map.1 (hze ▸ Sym2.mem_mk_right (i w y) (i v ((Cs v).mark a)))
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 (hb (a₁ := ⟨u, x⟩) (a₂ := ⟨v, _⟩) hxe)
    obtain rfl := eq_of_heq h''
    exact absurd (mem_branchSet_iff.2 ⟨z, hz, hx⟩) (mark_notMem_branchSet _ _)
  · obtain ⟨q, -, hqe⟩ := Sym2.mem_map.1 (hz ▸ Sym2.mem_mk_left (i w y) (i v ((Cs v).mark a)))
    obtain ⟨b, rfl, rfl⟩ := eq_markOf_of_apply_eq hb hqe
    exact ⟨b, rfl, h⟩

end Fibres

variable {Ds : ∀ v, StableNodalCurve (gs v) (ns v)} {D : StableNodalCurve g n}
  {leg : Fin n → Σ v, Fin (ns v)}

/-- **Deformations glue**, with the same dilatation. -/
theorem isDeformationWithin_of_isGluing (hD : D.IsGluing Ds joins leg) {K : Set C.carrier} {ε : ℝ}
    (hi : ∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v) ∧ IsOpenEmbedding (i v))
    (hb : Bijective fun p : Σ v, (Cs v).carrier => i p.1 p.2)
    (hn : C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
      Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins)
    (hm : ∀ j, C.mark j = i (leg j).1 ((Cs (leg j).1).mark (leg j).2))
    (h : ∀ v, (Cs v).IsDeformationWithin (i v ⁻¹' K) ε (Ds v)) :
    C.IsDeformationWithin K ε D := by
  obtain ⟨-, k, hk, hbk, hnk, hmk⟩ := hD
  choose f hf₁ hf₂ hf₃ hf₄ hf₅ U h hU hKU hh hfh hdil using h
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_of_comp_sigmaMk fun v => (hk v).1)
    (isOpenEmbedding_of_partition (fun v => (hk v).2) hbk.1) hbk
  obtain ⟨E', hE'⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_of_comp_sigmaMk fun v => (hi v).1)
    (isOpenEmbedding_of_partition (fun v => (hi v).2) hb.1) hb
  have hEk : ∀ v y, E.toEquiv.symm (k v y) = ⟨v, y⟩ := fun v y =>
    E.toEquiv.symm_apply_eq.2 (congrFun hE ⟨v, y⟩).symm
  have hEi : ∀ v y, E'.toEquiv.symm (i v y) = ⟨v, y⟩ := fun v y =>
    E'.toEquiv.symm_apply_eq.2 (congrFun hE' ⟨v, y⟩).symm
  let incl : ∀ v, C((Cs v).Glued, C.Glued) := fun v => liftGlued (Cs v)
    ⟨fun x => C.toGlued (i v x), (continuous_toGlued C).comp (hi v).2.continuous⟩
    fun l => toGlued_eq_of_mem_nodePairs (mem_nodePairs_apply hn ⟨l, rfl⟩)
  have hincl : ∀ v x, incl v ((Cs v).toGlued x) = C.toGlued (i v x) := fun _ _ => rfl
  let G : C((Σ v, (Ds v).carrier), C.Glued) :=
    ⟨fun p => incl p.1 (f p.1 ((Ds p.1).toGlued p.2)), continuous_sigma fun v =>
      ((incl v).continuous.comp ((f v).continuous.comp (continuous_toGlued (Ds v))))⟩
  let F : C(D.carrier, C.Glued) :=
    G.comp ⟨E.toEquiv.symm, E.mdifferentiable_invFun.continuous⟩
  have hF : ∀ v y, F (k v y) = incl v (f v ((Ds v).toGlued y)) := fun v y => by
    change G (E.toEquiv.symm (k v y)) = _
    rw [hEk]
    rfl
  have hFpair : ∀ a b, s(a, b) ∈ D.nodePairs → F a = F b := by
    intro a b hab
    rw [hnk] at hab
    rcases hab with hab | ⟨z, hz, hze⟩
    · obtain ⟨v, z, hz, hze⟩ := mem_iUnion.1 hab
      induction z using Sym2.ind with
      | h x y =>
        have hxy : F (k v x) = F (k v y) := by
          rw [hF, hF, toGlued_eq_of_mem_nodePairs hz]
        rcases Sym2.eq_iff.1 hze with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hxy, hxy.symm]
    · induction z using Sym2.ind with
      | h p q =>
        have hpq : F (k p.1 ((Ds p.1).mark p.2)) = F (k q.1 ((Ds q.1).mark q.2)) := by
          rw [hF, hF, hf₂, hf₂, hincl, hincl]
          exact toGlued_eq_of_mem_nodePairs (mem_nodePairs_joined hn hz)
        rcases Sym2.eq_iff.1 hze with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hpq, hpq.symm]
  let f₀ : C(D.Glued, C.Glued) := liftGlued D F fun l => hFpair _ _ ⟨l, rfl⟩
  have hf₀ : ∀ v y, f₀ (D.toGlued (k v y)) = incl v (f v ((Ds v).toGlued y)) := hF
  -- over smooth points of `C` a point of a summand is determined by its image
  have hsmooth : ∀ {v : ι} {q : (Cs v).Glued}, incl v q ∉ C.nodeSet →
      q ∉ (Cs v).nodeSet := by
    intro v q hq hqn
    obtain ⟨x, rfl⟩ := surjective_toGlued (Cs v) q
    exact hq (toGlued_mem_nodeSet_iff.2 ((apply_mem_branchSet_iff hn hb.1).2
      (Or.inl (toGlued_mem_nodeSet_iff.1 hqn))))
  let H : (Σ v, (Cs v).carrier) → D.carrier := fun p => k p.1 (h p.1 p.2)
  refine ⟨f₀, fun p => ?_, fun j => ?_, ?_, ?_, fun p hp => ?_,
    ⋃ v, i v '' U v, fun x => H (E'.toEquiv.symm x),
    isOpen_iUnion fun v => (hi v).2.isOpenMap _ (hU v), fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_toGlued C p
    obtain ⟨⟨v, x⟩, rfl⟩ := hb.2 x
    obtain ⟨q, hq⟩ := hf₁ v ((Cs v).toGlued x)
    obtain ⟨y, rfl⟩ := surjective_toGlued (Ds v) q
    exact ⟨D.toGlued (k v y), by rw [hf₀, hq]; rfl⟩
  · rw [hmk, hm, hf₀, hf₂, hincl]
  · intro q hq
    obtain ⟨y, rfl⟩ := surjective_toGlued D q
    obtain ⟨⟨v, y⟩, rfl⟩ := hbk.2 y
    obtain ⟨x, hx⟩ := surjective_toGlued (Cs v) (f v ((Ds v).toGlued y))
    rw [hf₀, ← hx, hincl, toGlued_mem_nodeSet_iff, apply_mem_branchSet_iff hn hb.1]
    rcases (apply_mem_branchSet_iff hnk hbk.1 (v := v) (x := y)).1
      (toGlued_mem_nodeSet_iff.1 hq) with
      hy | ⟨a, rfl, hz⟩
    · exact Or.inl (toGlued_mem_nodeSet_iff.1 (hx ▸ hf₃ v (toGlued_mem_nodeSet_iff.2 hy)))
    · rw [hf₂] at hx
      exact Or.inr ⟨a, (eq_of_toGlued_eq (mark_notMem_branchSet _ a) hx.symm), hz⟩
  · intro r hr r' hr' heq
    obtain ⟨y, rfl⟩ := surjective_toGlued D r
    obtain ⟨⟨v, y⟩, rfl⟩ := hbk.2 y
    obtain ⟨y', rfl⟩ := surjective_toGlued D r'
    obtain ⟨⟨w, y'⟩, rfl⟩ := hbk.2 y'
    rw [mem_preimage, hf₀] at hr hr'
    rw [hf₀, hf₀] at heq
    have hq := hsmooth hr
    have hq' := hsmooth hr'
    obtain ⟨x, hx⟩ := surjective_toGlued (Cs v) (f v ((Ds v).toGlued y))
    obtain ⟨x', hx'⟩ := surjective_toGlued (Cs w) (f w ((Ds w).toGlued y'))
    rw [← hx, hincl, mem_compl_iff, toGlued_mem_nodeSet_iff] at hr
    rw [← hx, ← hx', hincl, hincl] at heq
    obtain ⟨rfl, hxx⟩ := Sigma.mk.inj_iff.1
      (hb.1 (a₁ := ⟨v, x⟩) (a₂ := ⟨w, x'⟩) (eq_of_toGlued_eq hr heq))
    obtain rfl := eq_of_heq hxx
    rcases toGlued_eq_iff.1 (hf₄ v hq hq' (hx.symm.trans hx')) with rfl | hyy
    exacts [rfl, toGlued_eq_of_mem_nodePairs (mem_nodePairs_apply hnk hyy)]
  · obtain ⟨x₀, rfl⟩ := surjective_toGlued C p
    obtain ⟨⟨v, x₀⟩, rfl⟩ := hb.2 x₀
    rcases (apply_mem_branchSet_iff hn hb.1 (v := v) (x := x₀)).1
      (toGlued_mem_nodeSet_iff.1 hp) with
      hx₀ | ⟨a, rfl, hz⟩
    · -- an old node
      let down : (Ds v).Glued → D.Glued := liftGlued (Ds v)
        ⟨fun y => D.toGlued (k v y), (continuous_toGlued D).comp (hk v).2.continuous⟩
        fun l => toGlued_eq_of_mem_nodePairs (mem_nodePairs_apply hnk ⟨l, rfl⟩)
      have hpre : f₀ ⁻¹' {C.toGlued (i v x₀)} = down '' (f v ⁻¹' {(Cs v).toGlued x₀}) := by
        ext r
        constructor
        · intro hr
          obtain ⟨y, rfl⟩ := surjective_toGlued D r
          obtain ⟨⟨w, y⟩, rfl⟩ := hbk.2 y
          obtain ⟨x, hx⟩ := surjective_toGlued (Cs w) (f w ((Ds w).toGlued y))
          rw [mem_preimage, mem_singleton_iff, hf₀, ← hx, hincl] at hr
          obtain ⟨rfl, hxx⟩ := eq_of_toGlued_apply_eq_branch hn hb.1 hx₀ hr
          exact ⟨(Ds w).toGlued y, hx.symm.trans hxx, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨y, rfl⟩ := surjective_toGlued (Ds v) q
          rw [mem_preimage, mem_singleton_iff] at hq ⊢
          change f₀ (D.toGlued (k v y)) = _
          rw [hf₀, hq, hincl]
      rcases hf₅ v _ (toGlued_mem_nodeSet_iff.2 hx₀) with ⟨q, hq, hfq⟩ | ⟨c, hc, hcd, hfc⟩
      · obtain ⟨y, rfl⟩ := surjective_toGlued (Ds v) q
        refine Or.inl ⟨D.toGlued (k v y), toGlued_mem_nodeSet_iff.2
          ((apply_mem_branchSet_iff hnk hbk.1).2 (Or.inl (toGlued_mem_nodeSet_iff.1 hq))), ?_⟩
        rw [hpre, hfq, image_singleton]
        rfl
      · have hcs : ∀ t, ∀ y, (Ds v).toGlued y = c t → k v y ∉ D.branchSet := by
          intro t y hy hyb
          rcases (apply_mem_branchSet_iff hnk hbk.1).1 hyb with hyb | ⟨a, rfl, -⟩
          · exact disjoint_left.1 hcd ⟨t, hy.symm⟩ (toGlued_mem_nodeSet_iff.2 hyb)
          · have : f v (c t) = (Cs v).toGlued x₀ := (hfc.ge ⟨t, rfl⟩ :)
            rw [← hy, hf₂] at this
            exact mark_notMem_branchSet (Cs v) a
              (toGlued_mem_nodeSet_iff.1 (this ▸ toGlued_mem_nodeSet_iff.2 hx₀))
        refine Or.inr ⟨⟨fun t => down (c t), (ContinuousMap.continuous _).comp c.continuous⟩,
          fun s t hst => ?_, ?_, ?_⟩
        · obtain ⟨y, hy⟩ := surjective_toGlued (Ds v) (c s)
          obtain ⟨y', hy'⟩ := surjective_toGlued (Ds v) (c t)
          simp only [ContinuousMap.coe_mk, ← hy, ← hy'] at hst
          have := sigma_mk_injective (i := v) (hbk.1 (a₁ := ⟨v, y⟩) (a₂ := ⟨v, y'⟩)
            (eq_of_toGlued_eq (hcs s y hy) hst))
          exact hc (by rw [← hy, ← hy', this])
        · rw [disjoint_left]
          rintro _ ⟨t, rfl⟩ ht
          obtain ⟨y, hy⟩ := surjective_toGlued (Ds v) (c t)
          simp only [ContinuousMap.coe_mk, ← hy] at ht
          exact hcs t y hy (toGlued_mem_nodeSet_iff.1 ht)
        · rw [hpre, hfc, ← range_comp]
          rfl
    · -- a joined pair
      refine Or.inl ⟨D.toGlued (k v ((Ds v).mark a)), toGlued_mem_nodeSet_iff.2
        ((apply_mem_branchSet_iff hnk hbk.1).2 (Or.inr ⟨a, rfl, hz⟩)), ?_⟩
      refine Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ?_)
      · obtain ⟨y, rfl⟩ := surjective_toGlued D r
        obtain ⟨⟨w, y⟩, rfl⟩ := hbk.2 y
        obtain ⟨x, hx⟩ := surjective_toGlued (Cs w) (f w ((Ds w).toGlued y))
        rw [mem_preimage, mem_singleton_iff, hf₀, ← hx, hincl] at hr
        obtain ⟨b, rfl, hab⟩ := exists_mark_of_toGlued_apply_eq hn hb.1 (w := w) (y := x) hr
        have hns : (Cs w).toGlued ((Cs w).mark b) ∉ (Cs w).nodeSet := fun h' =>
          mark_notMem_branchSet (Cs w) b (toGlued_mem_nodeSet_iff.1 h')
        have hyb := eq_of_toGlued_eq (mark_notMem_branchSet _ b)
          (hf₄ w (show f w _ ∉ _ from (hf₂ w b).symm ▸ hns) (show f w _ ∉ _ from hx ▸ hns)
            ((hf₂ w b).trans hx))
        subst hyb
        rw [mem_singleton_iff]
        rcases toGlued_eq_iff.1 hab with hab | hab
        · obtain ⟨rfl, hba⟩ := Sigma.mk.inj_iff.1
            (hb.1 (a₁ := ⟨w, _⟩) (a₂ := ⟨v, (Cs v).mark a⟩) hab)
          rw [(Cs w).injective_mark (eq_of_heq hba)]
        · rw [hn] at hab
          rcases hab with hab | ⟨z, hz', hze⟩
          · obtain ⟨u, z, hz', hze⟩ := mem_iUnion.1 hab
            obtain ⟨x', hx', hxe⟩ := Sym2.mem_map.1 (hze ▸ Sym2.mem_mk_right _ _)
            obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1
              (hb.1 (a₁ := ⟨u, x'⟩) (a₂ := ⟨v, (Cs v).mark a⟩) hxe)
            obtain rfl := eq_of_heq h''
            exact absurd (mem_branchSet_iff.2 ⟨z, hz', hx'⟩) (mark_notMem_branchSet _ _)
          · induction z using Sym2.ind with
            | h p q =>
              rw [Sym2.map_mk, Sym2.eq_iff] at hze
              have key := toGlued_eq_of_mem_nodePairs (mem_nodePairs_joined hnk hz')
              rcases hze with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
              all_goals
                obtain ⟨a₁, rfl, ha₁⟩ := eq_markOf_of_apply_eq hb.1 e₁
                obtain ⟨a₂, rfl, ha₂⟩ := eq_markOf_of_apply_eq hb.1 e₂
                have e₁' := (Cs _).injective_mark ha₁
                have e₂' := (Cs _).injective_mark ha₂
                simp only [e₁', e₂'] at key
              exacts [key, key.symm]
      · rw [mem_preimage, mem_singleton_iff, hf₀, hf₂, hincl]
  · obtain ⟨⟨v, y⟩, rfl⟩ := hb.2 x
    exact mem_iUnion.2 ⟨v, y, hKU v hx, rfl⟩
  · intro x hx
    obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.1 hx
    have : Nonempty (Cs v).carrier := ⟨y⟩
    have hr : range (i v) ∈ 𝓝 (i v y) := (hi v).2.isOpen_range.mem_nhds (mem_range_self y)
    refine (((contMDiff_real_of_mdifferentiable (hk v).1).contMDiffAt.comp _
      ((hh v).contMDiffAt ((hU v).mem_nhds ?_))).comp _
      (((contMDiffOn_real_of_mdifferentiableOn (hi v).2.isOpen_range
        (mdifferentiableOn_invFun (hi v).1 (hi v).2)).of_le (by exact_mod_cast le_top)).contMDiffAt
          hr)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
    · rwa [leftInverse_invFun (hi v).2.injective]
    · filter_upwards [hr] with z hz
      obtain ⟨y', rfl⟩ := hz
      rw [hEi]
      simp [H, leftInverse_invFun (hi v).2.injective y']
  · rintro _ hx
    obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.1 hx
    change f₀ (D.toGlued (H (E'.toEquiv.symm (i v y)))) = _
    rw [hEi, hf₀, hfh v y hy, hincl]
  · intro x hx
    obtain ⟨⟨v, y⟩, rfl⟩ := hb.2 x
    have : Nonempty (Cs v).carrier := ⟨y⟩
    have hr : range (i v) ∈ 𝓝 (i v y) := (hi v).2.isOpen_range.mem_nhds (mem_range_self y)
    have hy : y ∈ U v := hKU v hx
    have hj := (hi v).2.injective
    have heq : (fun x => H (E'.toEquiv.symm x)) =ᶠ[𝓝 (i v y)]
        (k v ∘ h v) ∘ invFun (i v) := by
      filter_upwards [hr] with z hz
      obtain ⟨y', rfl⟩ := hz
      rw [hEi]
      simp [H, leftInverse_invFun hj y']
    intro L hL
    rw [heq.mfderiv_eq] at hL
    have hd₁ := HasDilatationLE.comp (X := (Cs v).carrier) (k := k v) (h := h v) (K := {y})
      (hasDilatationLE_of_isOpenEmbedding (hk v).1 (hk v).2 _ le_rfl)
      (HasDilatationLE.mono (hdil v) (singleton_subset_iff.2 hx) le_rfl)
      (fun z hz => ((hh v).contMDiffAt ((hU v).mem_nhds (mem_singleton_iff.1 hz ▸ hy))
        ).mdifferentiableAt one_ne_zero)
      (fun z _ => (contMDiff_real_of_mdifferentiable (hk v).1).contMDiffAt.mdifferentiableAt
        one_ne_zero) (by simp)
    have hinv : invFun (i v) (i v y) = y := leftInverse_invFun hj y
    have hi' := hasDilatationLE_of_leftInverse (f := invFun (i v)) (g := i v) (K := {i v y})
      (le_refl (0 : ℝ))
      (fun z hz => mem_singleton_iff.1 hz ▸
        (mdifferentiableOn_invFun (hi v).1 (hi v).2).mdifferentiableAt hr)
      (fun z _ => (hi v).1 _)
      (fun z hz => mem_singleton_iff.1 hz ▸ mem_of_superset hr fun w ⟨y', hy'⟩ => by
        subst hy'
        exact congrArg (i v) (leftInverse_invFun hj y'))
    have hd₂ := HasDilatationLE.comp (X := C.carrier) (k := k v ∘ h v) (h := invFun (i v))
      (K := {i v y}) (by rw [image_singleton, hinv]; exact hd₁) hi'
      (fun z hz => mem_singleton_iff.1 hz ▸
        (((contMDiffOn_real_of_mdifferentiableOn (hi v).2.isOpen_range
          (mdifferentiableOn_invFun (hi v).1 (hi v).2)).contMDiffAt hr).mdifferentiableAt
            (by simp)))
      (fun z hz => by
        rw [mem_singleton_iff.1 hz, hinv]
        exact ((contMDiff_real_of_mdifferentiable (hk v).1).contMDiffAt.comp _
          ((hh v).contMDiffAt ((hU v).mem_nhds hy))).mdifferentiableAt one_ne_zero)
      (by simp)
    simpa using hd₂ (i v y) rfl L hL

variable [Fintype ι]

/-- **The gluing map along a pattern.** -/
def glueMap (h : IsGluingPattern gs ns g n joins leg) :
    C(∀ v, StableNodalCurve.Moduli (gs v) (ns v), StableNodalCurve.Moduli g n) where
  toFun x := .mk (exists_isGluing h fun v => (exists_mk_eq (x v)).choose).choose
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    set Cs := fun v => (exists_mk_eq (x v)).choose with hCs
    obtain ⟨hcov, i, hi, hb, hn, hm⟩ := (exists_isGluing h Cs).choose_spec
    rw [ContinuousAt, (nhds_hasBasis _).tendsto_right_iff]
    rintro ⟨K, ε⟩ ⟨hK, hd, hε⟩
    have hKv : ∀ v, IsCompact (i v ⁻¹' K) := fun v =>
      haveI := (Cs v).compactSpace
      (hK.isClosed.preimage (hi v).2.continuous).isCompact
    have hdv : ∀ v, Disjoint (i v ⁻¹' K) (Cs v).branchSet := fun v =>
      disjoint_left.2 fun a ha hab =>
      disjoint_left.1 hd ha ((apply_mem_branchSet_iff hn hb.1).2 (Or.inl hab))
    have hev : ∀ᶠ y in 𝓝 x, ∀ v, y v ∈ StableNodalCurve.Moduli.mk ''
        {D | (Cs v).IsDeformationWithin (i v ⁻¹' K) ε D} :=
      eventually_all.2 fun v => (continuous_apply v).continuousAt.preimage_mem_nhds
        ((exists_mk_eq (x v)).choose_spec ▸
          (nhds_hasBasis (Cs v)).mem_of_mem (i := (i v ⁻¹' K, ε)) ⟨hKv v, hdv v, hε⟩)
    filter_upwards [hev] with y hy
    refine mem_image_of_mem _ (isDeformationWithin_of_isGluing
      (exists_isGluing h fun v => (exists_mk_eq (y v)).choose).choose_spec hi hb hn hm fun v => ?_)
    obtain ⟨D, hD, hDy⟩ := hy v
    exact isDeformationWithin_of_mk_eq hD (hKv v) (hdv v)
      (hDy.trans (exists_mk_eq (y v)).choose_spec.symm)

/-- **The gluing map sends the classes of curves to the class of their gluing.** -/
theorem glueMap_eq (h : IsGluingPattern gs ns g n joins leg) (hC : C.IsGluing Cs joins leg) :
    glueMap h (fun v => .mk (Cs v)) = .mk C :=
  mk_eq_of_isGluing (exists_isGluing h _).choose_spec hC fun v =>
    (exists_mk_eq (StableNodalCurve.Moduli.mk (Cs v))).choose_spec

end StableMappingClass.Moduli
