/-
The universal cover of a surface minus a part of its boundary, inside that of the surface.
-/
import Canon.Lemmas.Manifold.InwardPush
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Universal covers with boundary

Let `P` be a closed part of the boundary of a compact manifold `W`. The universal cover of the
complement of `P` is the part over this complement of the universal cover of `W`: a push of `W` into
its interior pulls the first cover back to `W`.

## Main definitions and results

* `StatementNotions.OpenModuli.IsBorderedCover`: a cover of `W` that extends one of the complement.
* `StatementNotions.OpenModuli.exists_isBorderedCover`: the universal cover extends.
-/

open Set Filter Topology Function Manifold
open scoped ContDiff ContinuousMap Manifold

noncomputable section

namespace StatementNotions.OpenModuli

universe u v

/-- The cover `q` of `W` extends the cover `p` of the complement of `P`, with the same group. -/
structure IsBorderedCover {W E X G : Type*} [TopologicalSpace W] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [MulAction G X] {P : Set W}
    (p : E → {x : W // x ∉ P}) (q : X → W) (j : E → X) : Prop where
  isQuotientCoveringMap : IsQuotientCoveringMap q G
  isOpenEmbedding : IsOpenEmbedding j
  proj_eq : ∀ e, q (j e) = p e
  range_eq : range j = q ⁻¹' Pᶜ
  map_smul : ∀ (g : G) e, j (g • e) = g • j e

variable {W : Type u} {E : Type v} [TopologicalSpace W] [TopologicalSpace E] {G : Type*} [Group G]
  [MulAction G E] {P : Set W} {p : E → {x : W // x ∉ P}}

/-- The pull-back of a quotient covering map. -/
theorem exists_pullback_isQuotientCoveringMap {Y : Type*} [TopologicalSpace Y] {k : E → Y}
    (hk : IsQuotientCoveringMap k G) {f : W → Y} (hf : Continuous f) :
    ∃ _ : MulAction G {z : W × E // f z.1 = k z.2},
      (∀ (g : G) (z : {z : W × E // f z.1 = k z.2}), (g • z).1 = (z.1.1, g • z.1.2)) ∧
      IsQuotientCoveringMap (fun z : {z : W × E // f z.1 = k z.2} => z.1.1) G := by
  let _ : MulAction G {z : W × E // f z.1 = k z.2} :=
    { smul := fun g z => ⟨(z.1.1, g • z.1.2), z.2.trans (hk.map_smul g).symm⟩
      one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul G z.1.2))
      mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (mul_smul g h z.1.2)) }
  have hfst : Continuous fun z : {z : W × E // f z.1 = k z.2} => z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun z : {z : W × E // f z.1 = k z.2} => z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨inferInstance, fun _ _ => rfl,
    { toIsQuotientMap := IsOpenMap.isQuotientMap (fun O hO => ?_) hfst fun x => ?_
      toContinuousConstSMul := ⟨fun g => (hfst.prodMk
        ((hk.toContinuousConstSMul.continuous_const_smul g).comp hsnd)).subtype_mk _⟩
      apply_eq_iff_mem_orbit := fun {z z'} => ⟨fun h => ?_, ?_⟩
      disjoint := fun z => ?_ }⟩
  · obtain ⟨O₀, hO₀, rfl⟩ := isOpen_induced_iff.1 hO
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨⟨⟨x, e⟩, h⟩, hz, rfl⟩
    obtain ⟨U, V, hU, hV, hxU, heV, hUV⟩ := isOpen_prod_iff.1 hO₀ x e hz
    refine ⟨U ∩ f ⁻¹' (k '' V), ?_,
      hU.inter ((hk.isCoveringMap.isLocalHomeomorph.isOpenMap V hV).preimage hf),
      ⟨hxU, e, heV, h.symm⟩⟩
    rintro x' ⟨hx'U, e', he'V, he'⟩
    exact ⟨⟨(x', e'), he'.symm⟩, hUV ⟨hx'U, he'V⟩, rfl⟩
  · obtain ⟨e, he⟩ := hk.surjective (f x)
    exact ⟨⟨(x, e), he.symm⟩, rfl⟩
  · obtain ⟨g, hg⟩ := hk.apply_eq_iff_mem_orbit.1
      (z.2.symm.trans ((congrArg f h).trans z'.2))
    exact ⟨g, Subtype.ext (Prod.ext h.symm hg)⟩
  · rintro ⟨g, rfl⟩
    rfl
  · obtain ⟨U, hU, hdisj⟩ := hk.disjoint z.1.2
    refine ⟨(fun z' : {z : W × E // f z.1 = k z.2} => z'.1.2) ⁻¹' U, hsnd.continuousAt hU,
      fun g => ?_⟩
    rintro ⟨_, ⟨z₁, hz₁, rfl⟩, hz₂⟩
    exact hdisj g ⟨g • z₁.1.2, ⟨z₁.1.2, hz₁, rfl⟩, hz₂⟩

/-- A cover of the complement of a set from which the space can be pushed off extends. -/
theorem exists_isBorderedCover_of_push [SimplyConnectedSpace E] (hP : IsClosed P)
    (hp : IsQuotientCoveringMap p G) (r : C(unitInterval × W, W)) (hr0 : ∀ x, r (0, x) = x)
    (hr : ∀ t x, t ≠ 0 ∨ x ∉ P → r (t, x) ∉ P) :
    ∃ (X : Type (max u v)) (_ : TopologicalSpace X) (_ : MulAction G X)
      (_ : SimplyConnectedSpace X) (q : X → W) (j : E → X), IsBorderedCover (G := G) p q j := by
  -- the map to the complement and the cover pulled back along it
  let r₁ : W → {x : W // x ∉ P} := fun x => ⟨r (1, x), hr 1 x (Or.inl one_ne_zero)⟩
  have hr₁ : Continuous r₁ := (r.continuous.comp (Continuous.prodMk_right 1)).subtype_mk _
  obtain ⟨_, hsmul, hq⟩ := exists_pullback_isQuotientCoveringMap hp hr₁
  set q : {z : W × E // r₁ z.1 = p z.2} → W := fun z => z.1.1 with hqdef
  have hpc := hp.isCoveringMap
  have := hp.toContinuousConstSMul
  -- the pushes of the points of the cover
  let F : C(unitInterval × E, {x : W // x ∉ P}) :=
    ⟨fun z => ⟨r (z.1, p z.2), hr _ _ (Or.inr (p z.2).2)⟩, by
    have := hpc.continuous
    fun_prop⟩
  let L : C(unitInterval × E, E) := hpc.liftHomotopy F (.id E) fun e => Subtype.ext (hr0 _)
  have hL0 : ∀ e, L (0, e) = e := fun e => hpc.liftHomotopy_zero _ _ _ _
  have hL : ∀ z, p (L z) = F z := fun z => congrFun (hpc.liftHomotopy_lifts _ _ _) z
  have hLs : ∀ t (g : G) e, L (t, g • e) = g • L (t, e) := fun t g e => by
    refine congrFun (hpc.eq_of_comp_eq (g₁ := fun t => L (t, g • e)) (g₂ := fun t => g • L (t, e))
      (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 (by simp only [hL0])) t
    simp only [comp_apply, hL, hp.map_smul]
    exact Subtype.ext (by simp only [F, ContinuousMap.coe_mk, hp.map_smul])
  let j : E → {z : W × E // r₁ z.1 = p z.2} := fun e => ⟨(p e, L (1, e)), (hL (1, e)).symm⟩
  have hj : Continuous j := by
    have := hpc.continuous
    fun_prop
  have hji : Injective j := by
    intro e e' h
    have h1 : p e = p e' := Subtype.ext (congrArg (fun z => z.1.1) h)
    have h2 : L (1, e) = L (1, e') := congrArg (fun z => z.1.2) h
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h1
    have := hp.isCancelSMul
    have hg : g = 1 := IsCancelSMul.right_cancel g 1 (L (1, e')) (by
      rw [← hLs, one_smul]
      exact h2)
    simp [hg]
  have hjo : IsOpenEmbedding j := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective (IsLocalHomeomorph.of_comp (g := q) ?_
      hq.isCoveringMap.isLocalHomeomorph hj) hji
    exact hP.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hpc.isLocalHomeomorph
  have hjr : range j = q ⁻¹' Pᶜ := by
    refine Subset.antisymm (range_subset_iff.2 fun e => (p e).2) ?_
    rintro ⟨⟨x, f⟩, h⟩ hx
    obtain ⟨e, he⟩ := hp.surjective ⟨x, hx⟩
    have h1 : p f = p (L (1, e)) := by
      rw [hL, ← h]
      exact Subtype.ext (by simp only [r₁, F, ContinuousMap.coe_mk, he])
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h1
    exact ⟨g • e, Subtype.ext (Prod.ext (by simp only [j, hp.map_smul, he]) (hLs 1 g e))⟩
  -- the pushes of the points of the large cover
  have hqc := hq.isCoveringMap
  let F' : C(unitInterval × {z : W × E // r₁ z.1 = p z.2}, W) := ⟨fun z => r (z.1, q z.2), by
    have := hqc.continuous
    fun_prop⟩
  let R := hqc.liftHomotopy F' (.id _) fun e => hr0 _
  have hR0 : ∀ e, R (0, e) = e := fun e => hqc.liftHomotopy_zero _ _ _ _
  have hR : ∀ z, q (R z) = F' z := fun z => congrFun (hqc.liftHomotopy_lifts _ _ _) z
  have hRj : ∀ t z, t ≠ 0 ∨ q z ∉ P → R (t, z) ∈ range j := fun t z h => by
    rw [hjr, mem_preimage, hR]
    exact hr t _ h
  let k : range j → E := hjo.isEmbedding.toHomeomorph.symm
  have hk : Continuous k := Homeomorph.continuous _
  have hjk : ∀ y, j (k y) = y := fun y =>
    congrArg Subtype.val (hjo.isEmbedding.toHomeomorph.apply_symm_apply y)
  have hRc : Continuous R := R.continuous
  let ρ : C({z : W × E // r₁ z.1 = p z.2}, E) :=
    ⟨fun z => k ⟨R (1, z), hRj 1 z (Or.inl one_ne_zero)⟩, by fun_prop⟩
  let H : {z : W × E // r₁ z.1 = p z.2} ≃ₕ E :=
    { toFun := ρ
      invFun := ⟨j, hj⟩
      left_inv := ⟨ContinuousMap.Homotopy.symm
        { toContinuousMap := R
          map_zero_left := hR0
          map_one_left := fun z => (hjk ⟨R (1, z), _⟩).symm }⟩
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun z => k ⟨R (z.1, j z.2), hRj _ _ (Or.inr (p z.2).2)⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun e => hji (by rw [hjk]; exact hR0 _)
          map_one_left := fun e => rfl }⟩ }
  exact ⟨_, inferInstance, inferInstance, H.simplyConnectedSpace, q, j, hq, hjo, fun _ => rfl, hjr,
    fun g e => Subtype.ext (by
      rw [hsmul]
      exact Prod.ext (by simp only [j, hp.map_smul]) (hLs 1 g e))⟩

/-- **The universal cover of a compact manifold minus a closed part of its boundary is a part of the
universal cover of the manifold.** -/
theorem exists_isBorderedCover {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [T2Space W]
    [CompactSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [SimplyConnectedSpace E]
    (hP : IsClosed P) (hPb : P ⊆ I.boundary W) (hp : IsQuotientCoveringMap p G) :
    ∃ (X : Type (max u v)) (_ : TopologicalSpace X) (_ : MulAction G X)
      (_ : SimplyConnectedSpace X) (q : X → W) (j : E → X), IsBorderedCover (G := G) p q j := by
  obtain ⟨φ, hφ, hφ0, -, hφi⟩ := exists_inward_push (I := I) (isCompact_univ (X := W))
  refine exists_isBorderedCover_of_push hP hp
    ⟨fun z => φ z.1 z.2, hφ.continuous.comp (continuous_subtype_val.prodMap continuous_id)⟩ hφ0
    fun t x h hx => ?_
  by_cases ht : t = 0
  · subst ht
    exact (h.resolve_left fun h => h rfl) (hφ0 x ▸ hx)
  · exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hPb hx)
      (hφi t (unitInterval.pos_iff_ne_zero.2 ht) x (mem_univ x))

end StatementNotions.OpenModuli
