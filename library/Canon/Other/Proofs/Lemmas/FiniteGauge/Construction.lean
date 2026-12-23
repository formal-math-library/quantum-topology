import Canon.Other.Proofs.Lemmas.FiniteGauge.Classification
import Canon.Other.Proofs.Lemmas.FiniteGauge.PathClasses

/-!
# The bundle of a homomorphism

On a path connected, locally path connected and locally simply connected base, every homomorphism
`π₁(X, x) → G` is the monodromy of a principal bundle. The bundle has total space `X × G`,
topologised by parallel transport inside simply connected open sets.
-/

universe u v

open MulOpposite Topology Set

namespace Canon.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {x : X}

/-- The element of `G` by which a homomorphism of `π₁` transports along a path class, after
connecting both ends to the base point by fixed paths. -/
noncomputable def pathElement (β : FundamentalGroup X x →* G) {y z : X}
    (p : Path.Homotopic.Quotient y z) : G :=
  β (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)).trans p).trans
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x z)).symm)

theorem pathElement_trans (β : FundamentalGroup X x →* G) {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    pathElement β (p.trans q) = pathElement β q * pathElement β p := by
  unfold pathElement
  erw [← map_mul]
  congr 1
  rw [FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem pathElement_refl (β : FundamentalGroup X x →* G) (y : X) :
    pathElement β (Path.Homotopic.Quotient.refl y) = 1 := by
  have h := pathElement_trans β (Path.Homotopic.Quotient.refl y) (Path.Homotopic.Quotient.refl y)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact left_eq_mul.mp h

theorem pathElement_loop (β : FundamentalGroup X x →* G) (γ : FundamentalGroup X x) :
    pathElement β γ =
      (β (FundamentalGroup.fromPath (.mk (PathConnectedSpace.somePath x x))))⁻¹ * β γ *
        β (FundamentalGroup.fromPath (.mk (PathConnectedSpace.somePath x x))) := by
  unfold pathElement
  rw [← map_inv]
  erw [← map_mul, ← map_mul]
  congr 1
  exact Path.Homotopic.Quotient.trans_assoc _ _ _

/-- A choice of an open simply connected neighbourhood of every point. -/
structure GoodNhds (X : Type v) [TopologicalSpace X] where
  /-- The neighbourhood of a point. -/
  nhd : X → Set X
  isOpen_nhd : ∀ y, IsOpen (nhd y)
  mem_nhd : ∀ y, y ∈ nhd y
  isSimplyConnected_nhd : ∀ y, IsSimplyConnected (nhd y)

variable (c : GoodNhds X)

open scoped Classical in
/-- The path class from `i` to a point of its neighbourhood that stays in the neighbourhood (any
path class outside it). -/
noncomputable def GoodNhds.pathTo (i y : X) : Path.Homotopic.Quotient i y :=
  if h : JoinedIn (c.nhd i) i y then .mk h.somePath else .mk (PathConnectedSpace.somePath i y)

theorem GoodNhds.pathTo_eq {i y : X} (p : Path i y) (hp : range p ⊆ c.nhd i) :
    c.pathTo i y = .mk p := by
  have h : JoinedIn (c.nhd i) i y := ⟨p, fun t ↦ hp (mem_range_self t)⟩
  rw [pathTo, dif_pos h]
  exact PathClass.eq_of_range_subset (c.isSimplyConnected_nhd i)
    (range_subset_iff.mpr h.somePath_mem) hp

theorem GoodNhds.pathTo_trans {i y z : X} (hy : y ∈ c.nhd i) (p : Path y z)
    (hp : range p ⊆ c.nhd i) : (c.pathTo i y).trans (.mk p) = c.pathTo i z := by
  obtain ⟨q, hq⟩ := (c.isSimplyConnected_nhd i).isPathConnected.joinedIn i (c.mem_nhd i) y hy
  rw [c.pathTo_eq q (range_subset_iff.mpr hq), ← Path.Homotopic.Quotient.mk_trans,
    c.pathTo_eq (q.trans p) (by
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.mpr hq) hp)]

variable [TopologicalSpace G] [DiscreteTopology G] [LocallyPathConnectedSpace X]
  (β : FundamentalGroup X x →* G)

/-- The fibre bundle core with fibre `G` whose coordinate changes are the transports of `β`. -/
noncomputable def monodromyCore : FiberBundleCore X X G where
  baseSet := c.nhd
  isOpen_baseSet := c.isOpen_nhd
  indexAt y := y
  mem_baseSet_at := c.mem_nhd
  coordChange i j y v :=
    (pathElement β (c.pathTo j y))⁻¹ * pathElement β (c.pathTo i y) * v
  coordChange_self i y _ v := by simp
  continuousOn_coordChange i j := by
    rintro ⟨y, v⟩ ⟨⟨hi, hj⟩, -⟩
    let W := pathComponentIn (c.nhd i ∩ c.nhd j) y
    have hW : W ∈ 𝓝 y := (((c.isOpen_nhd i).inter (c.isOpen_nhd j)).pathComponentIn y).mem_nhds
      (mem_pathComponentIn_self ⟨hi, hj⟩)
    refine ContinuousAt.continuousWithinAt <| continuousAt_const (y :=
      (pathElement β (c.pathTo j y))⁻¹ * pathElement β (c.pathTo i y) * v) |>.congr ?_
    have hV : W ×ˢ ({v} : Set G) ∈ 𝓝 (y, v) :=
      prod_mem_nhds hW ((isOpen_discrete _).mem_nhds rfl)
    filter_upwards [hV]
    rintro ⟨z, w⟩ ⟨hz, rfl⟩
    obtain ⟨δ, hδ⟩ := (hz : JoinedIn (c.nhd i ∩ c.nhd j) y z)
    dsimp only
    rw [← c.pathTo_trans hi δ (range_subset_iff.mpr fun t ↦ (hδ t).1),
      ← c.pathTo_trans hj δ (range_subset_iff.mpr fun t ↦ (hδ t).2),
      pathElement_trans, pathElement_trans, mul_inv_rev]
    simp [mul_assoc]
  coordChange_comp i j k y _ v := by simp [mul_assoc]

theorem monodromyCore_indexAt (y : X) (v : G) (i : X) :
    (monodromyCore c β).coordChange ((monodromyCore c β).indexAt y) i y v =
      (pathElement β (c.pathTo i y))⁻¹ * v := by
  change (pathElement β (c.pathTo i y))⁻¹ * pathElement β (c.pathTo y y) * v = _
  rw [c.pathTo_eq (Path.refl y) (by simpa using c.mem_nhd y), Path.Homotopic.Quotient.mk_refl,
    pathElement_refl, mul_one]

/-- The group coordinate of a point of the total space. -/
def coord (p : (monodromyCore c β).TotalSpace) : G :=
  p.snd

/-- The point of the total space with given projection and group coordinate. -/
def mkPoint (y : X) (v : G) : (monodromyCore c β).TotalSpace :=
  ⟨y, v⟩

theorem mkPoint_proj_coord (p : (monodromyCore c β).TotalSpace) :
    mkPoint c β p.proj (coord c β p) = p :=
  rfl

theorem eq_of_coord_eq {p q : (monodromyCore c β).TotalSpace} (h : p.proj = q.proj)
    (h' : coord c β p = coord c β q) : p = q := by
  rw [← mkPoint_proj_coord c β p, ← mkPoint_proj_coord c β q, h, h']

/-- Right multiplication on the second coordinate. -/
@[reducible]
noncomputable def mulActionMonodromyCore :
    MulAction Gᵐᵒᵖ (monodromyCore c β).TotalSpace where
  smul g p := mkPoint c β p.proj (coord c β p * g.unop)
  one_smul p := eq_of_coord_eq c β rfl (mul_one (coord c β p))
  mul_smul g h p := eq_of_coord_eq c β rfl (mul_assoc (coord c β p) h.unop g.unop).symm

attribute [local instance] mulActionMonodromyCore

theorem localTriv_snd (i : X) (p : (monodromyCore c β).TotalSpace) :
    ((monodromyCore c β).localTriv i p).2 =
      (pathElement β (c.pathTo i p.proj))⁻¹ * coord c β p :=
  monodromyCore_indexAt c β p.proj (coord c β p) i

theorem monodromyCore_smul_continuous :
    ContinuousConstSMul Gᵐᵒᵖ (monodromyCore c β).TotalSpace := by
  refine ⟨fun g ↦ continuous_iff_continuousAt.mpr fun p ↦ ?_⟩
  let t := (monodromyCore c β).localTriv p.proj
  have hp : g • p ∈ t.source := c.mem_nhd p.proj
  refine (t.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (x := p) (f := fun p ↦ g • p) ?_).mpr ?_
  · exact (FiberBundleCore.continuous_proj (monodromyCore c β)).continuousAt.preimage_mem_nhds
      ((c.isOpen_nhd p.proj).mem_nhds (c.mem_nhd p.proj))
  · have hc : ContinuousAt
        (fun q : (monodromyCore c β).TotalSpace ↦ ((t q).1, (t q).2 * g.unop)) p :=
      ContinuousAt.comp (g := fun q : X × G ↦ (q.1, q.2 * g.unop))
        (by fun_prop) (t.continuousAt (show p ∈ t.source from c.mem_nhd p.proj))
    refine hc.congr (Filter.Eventually.of_forall fun q ↦ Prod.ext rfl ?_)
    change (t q).2 * g.unop = (t (g • q)).2
    rw [localTriv_snd, localTriv_snd]
    exact mul_assoc _ _ _

/-- The principal bundle with monodromy `β`. -/
noncomputable def monodromyBundle : PrincipalBundle G X where
  TotalSpace := (monodromyCore c β).TotalSpace
  proj := (monodromyCore c β).proj
  isQuotientCoveringMap := by
    rw [isQuotientCoveringMap_iff_isCoveringMap_and]
    refine ⟨IsFiberBundle.isCoveringMap fun y ↦ ⟨(monodromyCore c β).localTriv y, c.mem_nhd y⟩,
      fun y ↦ ⟨mkPoint c β y 1, rfl⟩, monodromyCore_smul_continuous c β, ?_, ?_⟩
    · refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g p h ↦ ?_
      have h' : coord c β p * g.unop = coord c β p := congrArg (coord c β) h
      exact unop_injective (mul_eq_left.mp h')
    · intro p q
      constructor
      · intro h
        exact ⟨op ((coord c β q)⁻¹ * coord c β p),
          eq_of_coord_eq c β h.symm (mul_inv_cancel_left _ _)⟩
      · rintro ⟨g, hg⟩
        exact (congrArg Bundle.TotalSpace.proj hg).symm

/-- Transport in the bundle of `β` multiplies the coordinate by the element of the path. -/
theorem transport_monodromyBundle {y z : X} (p : Path.Homotopic.Quotient y z)
    (e : (monodromyBundle c β).proj ⁻¹' {y}) :
    ((monodromyBundle c β).transport p e).1 =
      mkPoint c β z (pathElement β p * coord c β e.1) := by
  revert e
  refine PathClass.induction_of_local c.isOpen_nhd (fun y ↦ ⟨y, c.mem_nhd y⟩)
    (R := fun y z p ↦ ∀ e : (monodromyBundle c β).proj ⁻¹' {y},
      ((monodromyBundle c β).transport p e).1 =
        mkPoint c β z (pathElement β p * coord c β e.1)) ?_ ?_ p
  · intro a b d p q hp hq e
    refine (congrArg Subtype.val (PrincipalBundle.transport_trans p q e)).trans ((hq _).trans ?_)
    rw [show coord c β _ = pathElement β p * coord c β e.1 from congrArg (coord c β) (hp e),
      pathElement_trans, mul_assoc]
  · intro i a b p hp e
    obtain ⟨e, he⟩ := e
    obtain rfl : e.proj = a := he
    have hai : e.proj ∈ c.nhd i := p.source ▸ hp (mem_range_self 0)
    let w : G := (pathElement β (c.pathTo i e.proj))⁻¹ * coord c β e
    let t := (monodromyCore c β).localTriv i
    rw [PrincipalBundle.transport_eq_of_lift (P := monodromyBundle c β) p _
      (Γ := fun s ↦ t.toOpenPartialHomeomorph.symm (p s, w)) ?_ ?_ ?_]
    · rw [p.target]
      refine eq_of_coord_eq c β rfl ?_
      change (pathElement β (c.pathTo b b))⁻¹ * pathElement β (c.pathTo i b) * w =
        pathElement β (.mk p) * coord c β e
      rw [c.pathTo_eq (Path.refl b) (by simpa using c.mem_nhd b),
        ← c.pathTo_trans hai p hp, Path.Homotopic.Quotient.mk_refl, pathElement_refl,
        pathElement_trans]
      simp [w, mul_assoc]
    · exact t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (p.continuous.prodMk continuous_const)
        fun s ↦ t.mem_target.mpr (hp (mem_range_self s))
    · exact funext fun s ↦ rfl
    · refine eq_of_coord_eq c β p.source ?_
      change (pathElement β (c.pathTo (p 0) (p 0)))⁻¹ * pathElement β (c.pathTo i (p 0)) * w =
        coord c β e
      rw [p.source, c.pathTo_eq (Path.refl e.proj) (by simpa using c.mem_nhd e.proj),
        Path.Homotopic.Quotient.mk_refl, pathElement_refl]
      simp [w]

/-- Every homomorphism is the monodromy of some bundle at some point over the base point. -/
theorem exists_monodromyHom_eq (c : GoodNhds X) :
    ∃ (P : PrincipalBundle G X) (e : P.proj ⁻¹' {x}), P.monodromyHom e = β := by
  let d := β (FundamentalGroup.fromPath (.mk (PathConnectedSpace.somePath x x)))
  let e : (monodromyBundle c β).proj ⁻¹' {x} := ⟨mkPoint c β x d⁻¹, rfl⟩
  refine ⟨monodromyBundle c β, e, MonoidHom.ext fun γ ↦ ?_⟩
  rw [PrincipalBundle.monodromyHom_eq_iff]
  refine Subtype.ext ((transport_monodromyBundle c β γ e).trans
    (congrArg (mkPoint c β x) ?_))
  rw [pathElement_loop]
  change d⁻¹ * β γ * d * d⁻¹ = d⁻¹ * β γ
  simp [mul_assoc]

end Canon.FiniteGauge
