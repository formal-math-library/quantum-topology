import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Instances.AddCircle.Defs


open Bundle CategoryTheory MulOpposite PrincipalBundle

noncomputable section

namespace CircleIntCover

def ofQuotientCovering {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (f : E → B)
    (hf : IsQuotientCoveringMap f G) : PrincipalBundle.{0} G B :=
  letI : MulAction Gᵐᵒᵖ E := MulAction.compHom E (MulEquiv.inv' G).symm.toMonoidHom
  haveI := hf.toContinuousConstSMul
  { E := E
    continuousSMul := ⟨continuous_prod_of_discrete_left.2 fun g =>
      continuous_const_smul (g.unop⁻¹ : G)⟩
    proj := f
    proj_smul := fun g p => hf.map_smul (g.unop⁻¹ : G)
    exists_trivialization := fun b => by
      obtain ⟨e, rfl⟩ := hf.surjective b
      obtain ⟨U, hU, hd⟩ := hf.disjoint e
      have hd' : ∀ g : G, ((g • ·) '' interior U ∩ interior U).Nonempty → g = 1 := fun g h =>
        hd g (h.mono (Set.inter_subset_inter (Set.image_mono interior_subset) interior_subset))
      let t := hf.toIsQuotientMap.trivializationOfSMulDisjoint hf.apply_eq_iff_mem_orbit
        (interior U) isOpen_interior hd'
      have mem : ∀ p ∈ t.source, (t p).2 • p ∈ interior U := fun p hp => by
        unfold t Topology.IsQuotientMap.trivializationOfSMulDisjoint
          IsOpen.trivializationDiscrete
        have hp' : f p ∈ f '' interior U := hp
        dsimp only
        classical
        change (if he : f p ∈ f '' interior U then _ else _) • p ∈ interior U
        rw [dif_pos hp']
        generalize_proofs h1
        exact Classical.choose_spec h1
      refine ⟨t, ⟨e, mem_interior_iff_mem_nhds.2 hU, rfl⟩, fun p hp g => ?_⟩
      have hp2 : (op g • p) ∈ t.source := by
        show f (g⁻¹ • p) ∈ f '' interior U
        rw [hf.map_smul]
        exact hp
      have h1 := mem p hp
      have h2 : ((t (op g • p)).2 * g⁻¹) • p ∈ interior U := by
        rw [mul_smul]
        exact mem _ hp2
      have h3 := hd' ((t (op g • p)).2 * g⁻¹ * ((t p).2)⁻¹)
        ⟨_, ⟨(t p).2 • p, h1, by
          show (_ * _ * _) • (t p).2 • p = _
          rw [smul_smul, inv_mul_cancel_right]⟩, h2⟩
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h3
      exact h3 }

def Line : Type := ℝ

def Line.mk (t : ℝ) : Line := t

def Line.val (t : Line) : ℝ := t

scoped instance : TopologicalSpace Line := inferInstanceAs (TopologicalSpace ℝ)

theorem Line.continuous_val : Continuous Line.val := continuous_id

scoped instance : MulAction (Multiplicative ℤ) Line where
  smul k t := Line.mk (t.val - ((k.toAdd : ℤ) : ℝ))
  one_smul t := show t.val - (((1 : Multiplicative ℤ).toAdd : ℤ) : ℝ) = t.val by
    simp only [toAdd_one, Int.cast_zero, sub_zero]
  mul_smul k k' t := show t.val - (((k * k').toAdd : ℤ) : ℝ) =
      (t.val - ((k'.toAdd : ℤ) : ℝ)) - ((k.toAdd : ℤ) : ℝ) by
    simp only [toAdd_mul]; push_cast; ring

def lineProj : Line → AddCircle (1 : ℝ) := fun t => (t.val : AddCircle (1 : ℝ))

theorem isQuotientCoveringMap_lineProj : IsQuotientCoveringMap lineProj (Multiplicative ℤ) where
  toIsQuotientMap := by
    have h : Topology.IsQuotientMap (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
    exact h
  continuous_const_smul k := by
    show Continuous fun t : Line => Line.mk (t.val - ((k.toAdd : ℤ) : ℝ))
    exact Line.continuous_val.sub continuous_const
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [MulAction.mem_orbit_iff]
    change ((e₁.val : AddCircle (1 : ℝ)) = (e₂.val : AddCircle (1 : ℝ))) ↔ _
    constructor
    · intro h
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
      rw [zsmul_eq_mul, mul_one] at hn
      refine ⟨Multiplicative.ofAdd n, ?_⟩
      show Line.mk (e₂.val - ((n : ℤ) : ℝ)) = e₁
      show e₂.val - ((n : ℤ) : ℝ) = e₁.val
      linarith
    · rintro ⟨k, hk⟩
      have hk' : e₂.val - ((k.toAdd : ℤ) : ℝ) = e₁.val := congrArg Line.val hk
      refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k.toAdd, ?_⟩)
      rw [zsmul_eq_mul, mul_one, ← hk']
      ring
  disjoint e := by
    let U : Set Line := Line.val ⁻¹' Set.Ioo (e.val - 1 / 2) (e.val + 1 / 2)
    have hU : IsOpen U := isOpen_Ioo.preimage Line.continuous_val
    refine ⟨U, hU.mem_nhds (show e.val ∈ Set.Ioo _ _ from ⟨by linarith, by linarith⟩), ?_⟩
    rintro k ⟨_, ⟨q, hq, rfl⟩, hk⟩
    change q.val - ((k.toAdd : ℤ) : ℝ) ∈ Set.Ioo _ _ at hk
    change q.val ∈ Set.Ioo _ _ at hq
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hk1, hk2⟩ := hk
    have l1 : ((k.toAdd : ℤ) : ℝ) < 1 := by linarith
    have l2 : (-1 : ℝ) < ((k.toAdd : ℤ) : ℝ) := by linarith
    have l1' : k.toAdd < 1 := by exact_mod_cast l1
    have l2' : -1 < k.toAdd := by exact_mod_cast l2
    have h0 : k.toAdd = 0 := by omega
    exact h0

def universal : PrincipalBundle.{0} (Multiplicative ℤ) (AddCircle (1 : ℝ)) :=
  ofQuotientCovering lineProj isQuotientCoveringMap_lineProj

section Pullback

variable {G : Type} [Group G] [TopologicalSpace G] {B X : Type} [TopologicalSpace B]
  [TopologicalSpace X]

abbrev PullbackSpace (U : PrincipalBundle.{0} G B) (f : C(X, B)) : Type :=
  {p : X × U.E // f p.1 = U.proj p.2}

variable (U : PrincipalBundle.{0} G B) (f : C(X, B))

scoped instance : MulAction Gᵐᵒᵖ (PullbackSpace U f) where
  smul g p := ⟨(p.1.1, g • p.1.2), p.2.trans (U.proj_smul g _).symm⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (mul_smul _ _ _))

scoped instance : ContinuousSMul Gᵐᵒᵖ (PullbackSpace U f) :=
  ⟨Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_smul.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _⟩

open scoped Classical in
def pullbackTriv (p₀ : PullbackSpace U f) (e : Trivialization G U.proj) :
    Trivialization G (fun p : PullbackSpace U f => p.1.1) where
  toFun p := (p.1.1, (e p.1.2).2)
  invFun q := if h : f q.1 ∈ e.baseSet then
    ⟨(q.1, e.toOpenPartialHomeomorph.symm (f q.1, q.2)), (e.proj_symm_apply' h).symm⟩ else p₀
  source := {p | f p.1.1 ∈ e.baseSet}
  target := (f ⁻¹' e.baseSet) ×ˢ Set.univ
  map_source' _ hp := ⟨hp, trivial⟩
  map_target' q hq := by
    have hq' : f q.1 ∈ e.baseSet := hq.1
    rw [dif_pos hq']
    exact hq.1
  left_inv' p hp := by
    have hp' : f p.1.1 ∈ e.baseSet := hp
    dsimp only
    rw [dif_pos hp']
    refine Subtype.ext (Prod.ext rfl ?_)
    show e.toOpenPartialHomeomorph.symm (f p.1.1, (e p.1.2).2) = p.1.2
    rw [p.2]
    exact e.symm_apply_mk_proj (e.mem_source.2 (p.2 ▸ hp'))
  right_inv' q hq := by
    have hq' : f q.1 ∈ e.baseSet := hq.1
    rw [dif_pos hq']
    refine Prod.ext rfl ?_
    show (e (e.toOpenPartialHomeomorph.symm (f q.1, q.2))).2 = q.2
    rw [e.apply_symm_apply' hq']
  open_source := e.open_baseSet.preimage (f.continuous.comp (continuous_fst.comp
    continuous_subtype_val))
  open_target := (e.open_baseSet.preimage f.continuous).prod isOpen_univ
  continuousOn_toFun := by
    refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk ?_
    refine continuous_snd.comp_continuousOn ?_
    exact e.toOpenPartialHomeomorph.continuousOn.comp
      (continuous_snd.comp continuous_subtype_val).continuousOn
      fun p (hp : f p.1.1 ∈ e.baseSet) => e.mem_source.2 (by rw [← p.2]; exact hp)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hs : Continuous fun q : ((f ⁻¹' e.baseSet) ×ˢ (Set.univ : Set G) : Set (X × G)) =>
        e.toOpenPartialHomeomorph.symm (f q.1.1, q.1.2) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val))
        fun q : ((f ⁻¹' e.baseSet) ×ˢ (Set.univ : Set G) : Set (X × G)) =>
          by rw [e.target_eq]; exact ⟨q.2.1, trivial⟩
    have h : ((f ⁻¹' e.baseSet) ×ˢ (Set.univ : Set G)).domRestrict (fun q : X × G =>
        if h : f q.1 ∈ e.baseSet then (⟨(q.1, e.toOpenPartialHomeomorph.symm (f q.1, q.2)),
          (e.proj_symm_apply' h).symm⟩ : PullbackSpace U f) else p₀) =
        fun q => ⟨(q.1.1, e.toOpenPartialHomeomorph.symm (f q.1.1, q.1.2)),
          (e.proj_symm_apply' q.2.1).symm⟩ :=
      funext fun q => dif_pos q.2.1
    rw [h]
    exact ((continuous_fst.comp continuous_subtype_val).prodMk hs).subtype_mk _
  baseSet := f ⁻¹' e.baseSet
  open_baseSet := e.open_baseSet.preimage f.continuous
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

def pullback (p₀ : PullbackSpace U f) : PrincipalBundle.{0} G X where
  E := PullbackSpace U f
  proj p := p.1.1
  proj_smul _ _ := rfl
  exists_trivialization x := by
    obtain ⟨e, hb, he⟩ := U.exists_trivialization (f x)
    refine ⟨pullbackTriv U f p₀ e, (hb : f x ∈ e.baseSet), fun p hp g => ?_⟩
    have hp' : f p.1.1 ∈ e.baseSet := hp
    exact he p.1.2 (e.mem_source.2 (by rw [← p.2]; exact hp')) g

end Pullback


def degreeMap (n : Multiplicative ℤ) : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
  ⟨fun z => n.toAdd • z, continuous_zsmul _⟩

def basePt (n : Multiplicative ℤ) : PullbackSpace universal (degreeMap n) :=
  ⟨((0 : AddCircle (1 : ℝ)), Line.mk 0), by
    show n.toAdd • (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [smul_zero, AddCircle.coe_zero]⟩

def stdPrincipal (n : Multiplicative ℤ) :
    PrincipalBundle.{0} (Multiplicative ℤ) (AddCircle (1 : ℝ)) :=
  pullback universal (degreeMap n) (basePt n)

theorem proj_basePt (n : Multiplicative ℤ) :
    (stdPrincipal n).proj (basePt n) = (0 : AddCircle (1 : ℝ)) := rfl

theorem stdPrincipal_lift (n : Multiplicative ℤ) :
    ∃ γ : C(unitInterval, (stdPrincipal n).E), γ 0 = basePt n ∧
      (∀ t : unitInterval, (stdPrincipal n).proj (γ t) = ((t : ℝ) : AddCircle (1 : ℝ))) ∧
      γ 1 = op n • (basePt n : (stdPrincipal n).E) := by
  refine ⟨⟨fun t => (⟨(((t : ℝ) : AddCircle (1 : ℝ)), Line.mk ((n.toAdd : ℝ) * t)), ?_⟩ :
      PullbackSpace universal (degreeMap n)), ?_⟩, ?_, fun _ => rfl, ?_⟩
  · show n.toAdd • ((t : ℝ) : AddCircle (1 : ℝ)) = (((n.toAdd : ℝ) * t : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_zsmul (p := (1 : ℝ)), zsmul_eq_mul]
  · exact Continuous.subtype_mk (((AddCircle.continuous_mk' (1 : ℝ)).comp
      continuous_subtype_val).prodMk (continuous_const.mul continuous_subtype_val)) _
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show (((0 : unitInterval) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [Set.Icc.coe_zero]
      exact QuotientAddGroup.mk_zero _
    · show (n.toAdd : ℝ) * ((0 : unitInterval) : ℝ) = (0 : ℝ)
      rw [Set.Icc.coe_zero, mul_zero]
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show (((1 : unitInterval) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [Set.Icc.coe_one]
      exact AddCircle.coe_period (1 : ℝ)
    · show (n.toAdd : ℝ) * ((1 : unitInterval) : ℝ) =
        (0 : ℝ) - (((n⁻¹ : Multiplicative ℤ).toAdd : ℤ) : ℝ)
      simp only [Set.Icc.coe_one, mul_one, toAdd_inv, Int.cast_neg, sub_neg_eq_add, zero_add]

def stdClassifyingMap (n : Multiplicative ℤ) : BundleMap (stdPrincipal n) universal where
  toFun := ⟨fun p => (p : PullbackSpace universal (degreeMap n)).1.2,
    continuous_snd.comp continuous_subtype_val⟩
  baseMap := degreeMap n
  proj_comp p := (p : PullbackSpace universal (degreeMap n)).2.symm
  map_smul _ _ := rfl

theorem stdPrincipal_lift_unique (n x : Multiplicative ℤ) (γ : C(unitInterval, (stdPrincipal n).E))
    (h0 : γ 0 = basePt n)
    (hp : ∀ t : unitInterval, (stdPrincipal n).proj (γ t) = ((t : ℝ) : AddCircle (1 : ℝ)))
    (h1 : γ 1 = op x • (basePt n : (stdPrincipal n).E)) : x = n := by
  let s : unitInterval → ℝ := fun t =>
    Line.val (γ t : PullbackSpace universal (degreeMap n)).1.2 - (n.toAdd : ℝ) * t
  have hφ : Continuous fun p : (stdPrincipal n).E =>
      Line.val (p : PullbackSpace universal (degreeMap n)).1.2 :=
    Line.continuous_val.comp (stdClassifyingMap n).toFun.continuous
  have hc : Continuous s :=
    (hφ.comp γ.continuous).sub (continuous_const.mul continuous_subtype_val)
  have hint : ∀ t, ∃ k : ℤ, s t = k := by
    intro t
    have e1 := (γ t : PullbackSpace universal (degreeMap n)).2
    have e2 : (γ t : PullbackSpace universal (degreeMap n)).1.1 =
        ((t : ℝ) : AddCircle (1 : ℝ)) := hp t
    change n.toAdd • (γ t : PullbackSpace universal (degreeMap n)).1.1 =
      ((Line.val (γ t : PullbackSpace universal (degreeMap n)).1.2 : ℝ) : AddCircle (1 : ℝ))
      at e1
    rw [e2, ← AddCircle.coe_zsmul (p := (1 : ℝ)), zsmul_eq_mul] at e1
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e1)
    rw [zsmul_eq_mul, mul_one] at hk
    exact ⟨k, by simp only [s]; linarith⟩
  have hs0 : s 0 = 0 := by
    simp only [s]
    rw [h0]
    show (0 : ℝ) - (n.toAdd : ℝ) * ((0 : unitInterval) : ℝ) = 0
    rw [Set.Icc.coe_zero, mul_zero, sub_zero]
  have hs1 : s 1 = (x.toAdd : ℝ) - n.toAdd := by
    simp only [s]
    rw [h1]
    show ((0 : ℝ) - (((x⁻¹ : Multiplicative ℤ).toAdd : ℤ) : ℝ)) -
      (n.toAdd : ℝ) * ((1 : unitInterval) : ℝ) = _
    simp only [toAdd_inv, Int.cast_neg, sub_neg_eq_add, zero_add, Set.Icc.coe_one, mul_one]
  obtain ⟨d, hd⟩ := hint 1
  have hd0 : d = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc
        (show (-1 / 2 : ℝ) ∈ Set.Icc (s 1) (s 0) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hint t
      have h1' : (k : ℝ) * 2 = -1 := by linarith
      have h2' : k * 2 = -1 := by exact_mod_cast h1'
      omega
    · have hle : (1 : ℝ) ≤ d := by exact_mod_cast hgt
      obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc
        (show (1 / 2 : ℝ) ∈ Set.Icc (s 0) (s 1) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hint t
      have h1' : (k : ℝ) * 2 = 1 := by linarith
      have h2' : k * 2 = 1 := by exact_mod_cast h1'
      omega
  have hxn : (x.toAdd : ℝ) = n.toAdd := by rw [hd0] at hd; push_cast at hd; linarith
  exact Multiplicative.toAdd.injective (by exact_mod_cast hxn)

def deckHom (n k : Multiplicative ℤ) :
    PrincipalBundle.Hom (stdPrincipal n) (stdPrincipal n) where
  toFun := ⟨fun p => op k • p, continuous_const_smul _⟩
  proj_comp p := (stdPrincipal n).proj_smul _ p
  map_smul g p := by
    change op k • g • p = g • op k • p
    rw [smul_smul, smul_smul, mul_comm]

theorem deckHom_basePt (n k : Multiplicative ℤ) :
    PrincipalBundle.Hom.toFun (deckHom n k) (basePt n) =
      op k • (basePt n : (stdPrincipal n).E) := rfl

end CircleIntCover
