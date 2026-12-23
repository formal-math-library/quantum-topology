import Canon.Other.Proofs.Lemmas.Topology.CWComplex.LocallyPathConnected
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Subpath

/-!
# Existence of a maximal abelian covering

A space with an open cover by path connected sets in which paths with the same end points are
homotopic in the space has a maximal abelian covering: it is glued from copies of these sets, one
for each class in `H₁`, by the classes of the loops comparing the chosen paths from the base
point. A connected finite CW complex has such a cover.
-/

noncomputable section

open Bundle Set Topology unitInterval
open Path.Homotopic.Quotient (trans_assoc symm_trans trans_symm trans_refl refl_trans)

namespace Canon

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The class in the abelianised fundamental group of the loop running out along `p` and back
along `q`. -/
def loopClass {y : X} (p q : Path.Homotopic.Quotient x y) :
    Abelianization (FundamentalGroup X x) :=
  Abelianization.of (FundamentalGroup.fromPath (p.trans q.symm))

theorem abelianization_of_trans (γ δ : Path.Homotopic.Quotient x x) :
    Abelianization.of (FundamentalGroup.fromPath (γ.trans δ)) =
      Abelianization.of (FundamentalGroup.fromPath γ) *
        Abelianization.of (FundamentalGroup.fromPath δ) := by
  rw [mul_comm, ← map_mul]
  rfl

theorem loopClass_self {y : X} (p : Path.Homotopic.Quotient x y) : loopClass p p = 1 := by
  rw [loopClass, trans_symm]
  exact map_one _

theorem loopClass_mul {y : X} (p q r : Path.Homotopic.Quotient x y) :
    loopClass p q * loopClass q r = loopClass p r := by
  rw [loopClass, loopClass, loopClass, ← abelianization_of_trans, trans_assoc,
    ← trans_assoc q.symm q, symm_trans, refl_trans]

theorem loopClass_trans_trans {y z : X} (p q : Path.Homotopic.Quotient x y)
    (γ : Path.Homotopic.Quotient y z) : loopClass (p.trans γ) (q.trans γ) = loopClass p q := by
  have h : (q.trans γ).symm = γ.symm.trans q.symm := by
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
  rw [loopClass, loopClass, h, trans_assoc, ← trans_assoc γ, trans_symm, refl_trans]

theorem loopClass_trans (c : Path.Homotopic.Quotient x x) (γ : Path.Homotopic.Quotient x x) :
    loopClass (c.trans γ) c = Abelianization.of (FundamentalGroup.fromPath γ) := by
  rw [← mul_one (loopClass _ _), ← loopClass_self c, loopClass_mul, loopClass,
    abelianization_of_trans, abelianization_of_trans, mul_right_comm, ← abelianization_of_trans,
    trans_symm]
  exact (congrArg (· * _) (map_one _)).trans (one_mul _)

variable (X) in
/-- An open cover of a space by path connected sets in which paths with the same end points are
homotopic in the space. -/
structure SimpleCover where
  /-- The set around a point. -/
  set : X → Set X
  /-- The sets are open. -/
  isOpen : ∀ y, IsOpen (set y)
  /-- The set around a point contains it. -/
  mem : ∀ y, y ∈ set y
  /-- The sets are path connected. -/
  isPathConnected : ∀ y, IsPathConnected (set y)
  /-- Paths in one set with the same end points are homotopic in the space. -/
  homotopic : ∀ y {a b : X} (p q : Path a b),
    range p ⊆ set y → range q ⊆ set y → p.Homotopic q

namespace SimpleCover

variable [PathConnectedSpace X] (U : SimpleCover X)

/-- The class of a chosen path from the base point to `i` followed, for `z` in the set around
`i`, by a path in that set to `z`. -/
def sheet (x : X) (i z : X) : Path.Homotopic.Quotient x z :=
  open scoped Classical in
  if h : z ∈ U.set i then
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x i)).trans
      (Path.Homotopic.Quotient.mk ((U.isPathConnected i).joinedIn i (U.mem i) z h).somePath)
  else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x z)

theorem sheet_eq_trans {i z z' : X} (γ : Path z z') (hγ : range γ ⊆ U.set i) :
    U.sheet x i z' = (U.sheet x i z).trans (Path.Homotopic.Quotient.mk γ) := by
  have hz : z ∈ U.set i := hγ ⟨0, γ.source⟩
  have hz' : z' ∈ U.set i := hγ ⟨1, γ.target⟩
  rw [sheet, dif_pos hz', sheet, dif_pos hz, trans_assoc]
  congr 1
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  refine U.homotopic i _ _ (range_subset_iff.2 fun t ↦ JoinedIn.somePath_mem _ t) ?_
  rw [Path.trans_range]
  exact union_subset (range_subset_iff.2 fun t ↦ JoinedIn.somePath_mem _ t) hγ

variable [TopologicalSpace (Abelianization (FundamentalGroup X x))]
  [DiscreteTopology (Abelianization (FundamentalGroup X x))] [LocallyPathConnectedSpace X]

/-- The gluing data of the maximal abelian covering. -/
def core (x : X) [TopologicalSpace (Abelianization (FundamentalGroup X x))]
    [DiscreteTopology (Abelianization (FundamentalGroup X x))] :
    FiberBundleCore X X (Abelianization (FundamentalGroup X x)) where
  baseSet := U.set
  isOpen_baseSet := U.isOpen
  indexAt z := z
  mem_baseSet_at := U.mem
  coordChange i j z v := v * loopClass (U.sheet x i z) (U.sheet x j z)
  coordChange_self i z _ v := by rw [loopClass_self, mul_one]
  coordChange_comp i j k z _ v := by rw [mul_assoc, loopClass_mul]
  continuousOn_coordChange i j := by
    rintro ⟨z₀, v⟩ ⟨hz₀, -⟩
    refine ((continuousAt_const (y := v * loopClass (U.sheet x i z₀) (U.sheet x j z₀))).congr
      ?_).continuousWithinAt
    have ho := (U.isOpen i).inter (U.isOpen j)
    filter_upwards [((ho.pathComponentIn z₀).prod (isOpen_discrete {v})).mem_nhds
      ⟨mem_pathComponentIn_self hz₀, rfl⟩] with q hq
    obtain ⟨hz, hv⟩ : JoinedIn (U.set i ∩ U.set j) z₀ q.1 ∧ q.2 = v := hq
    rw [hv, U.sheet_eq_trans hz.somePath (range_subset_iff.2 fun t ↦ (hz.somePath_mem t).1),
      U.sheet_eq_trans hz.somePath (range_subset_iff.2 fun t ↦ (hz.somePath_mem t).2),
      loopClass_trans_trans]

/-- The point over `z` with a given class in the sheet of `z`. -/
def point (z : X) (v : Abelianization (FundamentalGroup X x)) : (U.core x).TotalSpace :=
  ⟨z, v⟩

/-- The class of a point in the sheet of its image. -/
def classOf (e : (U.core x).TotalSpace) : Abelianization (FundamentalGroup X x) :=
  e.snd

/-- The translation of the fibres by classes in the first homology. -/
instance : MulAction (Abelianization (FundamentalGroup X x)) (U.core x).TotalSpace where
  smul h e := U.point e.proj (h * U.classOf e)
  one_smul e := congrArg (U.point e.proj) (one_mul _)
  mul_smul g h e := congrArg (U.point e.proj) (mul_assoc g h _)

theorem isQuotientCoveringMap_proj :
    IsQuotientCoveringMap (U.core x).proj (Abelianization (FundamentalGroup X x)) := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2 ⟨?_,
    fun z ↦ ⟨U.point z 1, rfl⟩, ⟨fun h ↦ ?_⟩, ⟨?_⟩,
    fun {e₁ e₂} ↦ ⟨fun he ↦ ?_, ?_⟩⟩
  · exact fun z ↦ (IsEvenlyCovered.of_trivialization
      ((U.core x).mem_localTrivAt_baseSet z)).to_isEvenlyCovered_preimage
  · refine continuous_iff_continuousAt.2 fun e ↦ ?_
    let T := (U.core x).localTriv e.proj
    have hs : (fun e' ↦ h • e') ⁻¹' T.source = T.source := rfl
    have hmem : T.source ∈ 𝓝 e := T.open_source.mem_nhds (U.mem e.proj)
    refine (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
      (hs.symm ▸ hmem)).2 ?_
    have hcomp : (T ∘ fun e' ↦ h • e') = (Prod.map id (h * ·)) ∘ T := by
      funext e'
      exact Prod.ext rfl (mul_assoc h (U.classOf e') _)
    show ContinuousAt (T ∘ fun e' ↦ h • e') e
    rw [hcomp]
    exact ((continuous_id.prodMap continuous_of_discreteTopology).continuousAt).comp
      (T.continuousAt (U.mem e.proj))
  · intro g g' e he
    exact mul_right_cancel (b := U.classOf e) (congrArg U.classOf he :)
  · obtain ⟨z, v⟩ := e₁
    obtain ⟨z', v'⟩ := e₂
    obtain rfl : z = z' := he
    exact ⟨U.classOf ⟨z, v⟩ * (U.classOf ⟨z, v'⟩)⁻¹,
      congrArg (U.point z) (inv_mul_cancel_right _ _)⟩
  · rintro ⟨g, rfl⟩
    rfl

/-- The end of the lift of `q` that starts at `v` over the base point. -/
def endPoint (v : Abelianization (FundamentalGroup X x)) {z : X}
    (q : Path.Homotopic.Quotient x z) : (U.core x).TotalSpace :=
  U.point z (v * loopClass q (U.sheet x z z))

theorem endPoint_trans_congr (v : Abelianization (FundamentalGroup X x)) {a c c' : X}
    (q : Path.Homotopic.Quotient x a) (h : c = c') {p : Path a c} {p' : Path a c'}
    (hp : ∀ t, p t = p' t) :
    U.endPoint v (q.trans (Path.Homotopic.Quotient.mk p)) =
      U.endPoint v (q.trans (Path.Homotopic.Quotient.mk p')) := by
  subst h
  rw [Path.ext (funext hp)]

theorem continuous_endPoint (v : Abelianization (FundamentalGroup X x)) {a b : X}
    (q : Path.Homotopic.Quotient x a) (γ : Path a b) :
    Continuous fun t ↦ U.endPoint v
      (q.trans (Path.Homotopic.Quotient.mk ((γ.subpath 0 t).cast γ.source.symm rfl))) := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  let i := γ t₀
  let T := (U.core x).localTriv i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((U.isOpen i).preimage γ.continuous) t₀ (U.mem i)
  have hsub : ∀ t ∈ Metric.ball t₀ ε, range (γ.subpath t₀ t) ⊆ U.set i := by
    intro t ht
    rw [Path.range_subpath]
    rintro _ ⟨s, hs, rfl⟩
    refine hball (Metric.mem_ball'.2 (lt_of_le_of_lt ?_ (Metric.mem_ball'.1 ht)))
    exact Real.dist_left_le_of_mem_uIcc (x := (t₀ : ℝ)) (mem_uIcc.2 (mem_uIcc.1 hs))
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Metric.ball t₀ ε := Metric.ball_mem_nhds t₀ hε
  refine (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).2 ?_
  · filter_upwards [hev] with t ht
    exact hsub t ht ⟨1, (γ.subpath t₀ t).target⟩
  have hc : ContinuousAt (fun t ↦ (γ t, v * loopClass
      (q.trans (Path.Homotopic.Quotient.mk ((γ.subpath 0 t₀).cast γ.source.symm rfl)))
        (U.sheet x i (γ t₀)))) t₀ :=
    γ.continuous.continuousAt.prodMk continuousAt_const
  refine hc.congr ?_
  filter_upwards [hev] with t ht
  refine Prod.ext rfl ?_
  show _ = v * loopClass _ (U.sheet x (γ t) (γ t)) * loopClass (U.sheet x (γ t) (γ t)) _
  refine Eq.trans ?_ (mul_assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (v * ·) (loopClass_mul _ _ _).symm)
  show _ = v * loopClass _ (U.sheet x i (γ t))
  rw [U.sheet_eq_trans (γ.subpath t₀ t) (hsub t ht)]
  refine congrArg (v * ·) ((loopClass_trans_trans _ _
    (Path.Homotopic.Quotient.mk (γ.subpath t₀ t))).symm.trans (congrArg (loopClass · _) ?_))
  rw [trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg q.trans ((congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans
    (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.pathCast
      ⟨Path.Homotopy.subpathTransSubpath γ 0 t₀ t⟩ γ.source.symm rfl)))

theorem monodromy_endPoint (v : Abelianization (FundamentalGroup X x)) {a b : X}
    (q : Path.Homotopic.Quotient x a) (γ : Path.Homotopic.Quotient a b) :
    (U.isQuotientCoveringMap_proj.isCoveringMap.monodromy γ ⟨U.endPoint v q, rfl⟩ :
      (U.core x).TotalSpace) = U.endPoint v (q.trans γ) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  let Γ : C(I, (U.core x).TotalSpace) := ⟨_, U.continuous_endPoint v q γ⟩
  refine (congr($((U.isQuotientCoveringMap_proj.isCoveringMap.eq_liftPath_iff' _).2
    ⟨(rfl : (U.core x).proj ∘ Γ = γ), ?_⟩) 1)).symm.trans ?_
  · show U.endPoint v _ = _
    rw [U.endPoint_trans_congr v q γ.source (p' := Path.refl a)
      (fun t ↦ by simp [Path.subpath_self]), Path.Homotopic.Quotient.mk_refl, trans_refl]
  · exact U.endPoint_trans_congr v q γ.target fun t ↦ by simp

/-- The maximal abelian covering glued from the sets of the cover. -/
def maximalAbelianCover : MaximalAbelianCover X x where
  Total := (U.core x).TotalSpace
  proj := (U.core x).proj
  isQuotientCoveringMap := U.isQuotientCoveringMap_proj
  monodromy_eq γ e := by
    obtain ⟨e, he⟩ := e
    obtain ⟨z, v⟩ := e
    change z = x at he
    subst he
    have h₁ : (U.point z (U.classOf ⟨z, v⟩) : (U.core z).TotalSpace) =
        U.endPoint (U.classOf ⟨z, v⟩) (U.sheet z z z) :=
      congrArg (U.point z) (by rw [loopClass_self, mul_one])
    refine (congrArg (fun e ↦ (U.isQuotientCoveringMap_proj.isCoveringMap.monodromy γ e :
      (U.core z).TotalSpace)) (Subtype.ext h₁ : (⟨⟨z, v⟩, _⟩ : (U.core z).proj ⁻¹' {z}) =
        ⟨U.endPoint (U.classOf ⟨z, v⟩) (U.sheet z z z), rfl⟩)).trans ?_
    refine (U.monodromy_endPoint _ (U.sheet z z z) γ).trans (congrArg (U.point z) ?_)
    rw [loopClass_trans, mul_comm]
  pathConnected := by
    have hcov := (U.isQuotientCoveringMap_proj (x := x)).isCoveringMap
    have hjoin : ∀ (v : Abelianization (FundamentalGroup X x)) {a b : X}
        (q : Path.Homotopic.Quotient x a) (γ : Path a b),
        Joined (U.endPoint v q) (U.endPoint v (q.trans (Path.Homotopic.Quotient.mk γ))) := by
      intro v a b q γ
      rw [← U.monodromy_endPoint v q (Path.Homotopic.Quotient.mk γ)]
      exact ⟨⟨hcov.liftPath γ _ γ.source, hcov.liftPath_zero _ _ _, rfl⟩⟩
    let e₀ := U.endPoint (1 : Abelianization (FundamentalGroup X x))
      (Path.Homotopic.Quotient.refl x)
    suffices ∀ e, Joined e₀ e from ⟨⟨e₀⟩, fun e e' ↦ (this e).symm.trans (this e')⟩
    rintro ⟨z, v⟩
    obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup X x, Abelianization.of g = U.classOf ⟨z, v⟩ :=
      QuotientGroup.mk_surjective _
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective
      ((FundamentalGroup.toPath g).trans (U.sheet x z z))
    convert hjoin 1 (Path.Homotopic.Quotient.refl x) δ using 1
    refine congrArg (U.point z) ?_
    rw [one_mul, refl_trans, hδ, loopClass, trans_assoc, trans_symm, trans_refl]
    exact hg.symm

end SimpleCover

/-- A connected finite CW complex has a maximal abelian covering. -/
theorem MaximalAbelianCover.nonempty [T2Space X] [CWComplex (Set.univ : Set X)]
    [ConnectedSpace X] [RelCWComplex.Finite (Set.univ : Set X)] (x : X) :
    Nonempty (MaximalAbelianCover X x) := by
  have := locallyPathConnectedSpace_of_finite X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  choose U hU hyU hom using exists_isOpen_forall_path_homotopic (X := X)
  let : TopologicalSpace (Abelianization (FundamentalGroup X x)) := ⊥
  have : DiscreteTopology (Abelianization (FundamentalGroup X x)) := ⟨rfl⟩
  exact ⟨SimpleCover.maximalAbelianCover (U :=
    { set := fun y ↦ pathComponentIn (U y) y
      isOpen := fun y ↦ (hU y).pathComponentIn y
      mem := fun y ↦ mem_pathComponentIn_self (hyU y)
      isPathConnected := fun y ↦ isPathConnected_pathComponentIn (hyU y)
      homotopic := fun y _ _ p q hp hq ↦ hom y p q (hp.trans pathComponentIn_subset)
        (hq.trans pathComponentIn_subset) })⟩

end Canon

end
