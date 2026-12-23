/-
Locally constant factorization algebras with values in an ordered commutative monoid.
-/
import Canon.AlgebraicTopology.FactorizationHomology.StratifiedConstant
import Canon.FactorizationHomology.LocallyConstant.Sanity
import Canon.Lemmas.SharedLemmasB.ConstantAlgebras.RoundBalls

/-!
# Two forms of locally constant factorization algebras

The library has locally constant factorization algebras twice.  In
`FactorizationHomology.IsLocallyConstantFactorizationAlgebra` the values lie in a symmetric
monoidal ∞-category and inclusions of disks are inverted; in
`SubmanifoldStratification.LocallyConstantFactorizationAlgebra` they lie in a symmetric monoidal
category, the space carries a chain of submanifolds, and isotopy equivalences are inverted.  On a
manifold without smaller members of the chain, and for values in an ordered commutative monoid,
where both are conditions on a function on open sets, the two conditions agree.

A round ball in a disk is isotopic to the disk, so algebras of the second kind have equal values
on comparable disks.  Conversely the value at an open set is the supremum of the values at finite
disjoint unions of disks in it, so all open sets in one component have one value.

## Main definitions and results

* `SharedLemmasB.ConstantAlgebras.Values L`: an ordered commutative monoid as a symmetric monoidal
  category.
* `SharedLemmasB.ConstantAlgebras.exists_plainChain`: a manifold has a chain without smaller members.
* `SharedLemmasB.ConstantAlgebras.exists_iff_isLocallyConstantFactorizationAlgebra`: the two forms
  agree.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Topology Set FactorizationHomology

universe u

noncomputable section

namespace SharedLemmasB.ConstantAlgebras

/-- The elements of an ordered commutative monoid `L`, as the objects of a category. -/
@[ext]
structure Values (L : Type u) where
  /-- The element. -/
  val : L

namespace Values

section Order

variable {L : Type u} [PartialOrder L]

/-- There is one morphism from `a` to `b` if `a ≤ b`, and else none. -/
instance category : Category.{0} (Values L) where
  Hom a b := PLift (a.val ≤ b.val)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance subsingleton_hom (a b : Values L) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- A morphism is invertible exactly when the elements are equal. -/
theorem isIso_iff {a b : Values L} (f : a ⟶ b) : IsIso f ↔ b.val ≤ a.val :=
  ⟨fun _ => (inv f).down, fun h => ⟨⟨h⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end Order

variable {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]

/-- The tensor product is the sum. -/
instance monoidalCategory : MonoidalCategory (Values L) where
  tensorObj a b := ⟨a.val + b.val⟩
  whiskerLeft a _ _ f := ⟨add_le_add_right f.down a.val⟩
  whiskerRight f b := ⟨add_le_add_left f.down b.val⟩
  tensorUnit := ⟨0⟩
  associator a b c := ⟨⟨(add_assoc _ _ _).le⟩, ⟨(add_assoc _ _ _).ge⟩, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  leftUnitor a := ⟨⟨(zero_add _).le⟩, ⟨(zero_add _).ge⟩, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  rightUnitor a := ⟨⟨(add_zero _).le⟩, ⟨(add_zero _).ge⟩, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- The sum is commutative. -/
instance symmetricCategory : SymmetricCategory (Values L) where
  braiding a b := ⟨⟨(add_comm _ _).le⟩, ⟨(add_comm _ _).ge⟩, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

end Values

section Chain

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ} {P : SubmanifoldStratification X n}

/-- Without smaller members nothing lies below the last one. -/
theorem below_last (hP : ∀ i, i ≠ Fin.last n → P.stratum i = ∅) : P.below (Fin.last n) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
  rwa [hP i (ne_of_lt hi)] at hx

/-- Without smaller members the good neighbourhoods are the non-empty open sets in one component. -/
theorem isGoodNeighborhood_iff (hP : ∀ i, i ≠ Fin.last n → P.stratum i = ∅) {i : Fin (n + 1)}
    {U : Opens X} : P.IsGoodNeighborhood i U ↔
      i = Fin.last n ∧ (U : Set X).Nonempty ∧ ∃ x, (U : Set X) ⊆ connectedComponent x := by
  by_cases hi : i = Fin.last n
  · subst hi
    rw [SubmanifoldStratification.IsGoodNeighborhood, below_last hP, P.stratum_last, inter_univ,
      compl_empty]
    simp only [connectedComponentIn_univ, true_and]
  · rw [SubmanifoldStratification.IsGoodNeighborhood, hP i hi]
    simp [hi]

/-- Without smaller members every open embedding respects the chain. -/
theorem isStratifiedEmbedding_iff (hP : ∀ i, i ≠ Fin.last n → P.stratum i = ∅) {U V : Opens X}
    {f : C(U, V)} : P.IsStratifiedEmbedding f ↔ IsOpenEmbedding f := by
  refine and_iff_left fun i x => ?_
  by_cases hi : i = Fin.last n
  · subst hi
    rw [P.stratum_last]
    exact iff_of_true trivial trivial
  · rw [hP i hi]
    exact iff_of_false id id

/-- Without smaller members the inclusion of a round ball is an isotopy equivalence. -/
theorem isIsotopyEquivalence_roundBall (hP : ∀ i, i ≠ Fin.last n → P.stratum i = ∅) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Opens X} (φ : W ≃ₜ Metric.ball (0 : E) 1)
    {r : unitInterval} (hr : r ≠ 0) : P.IsIsotopyEquivalence (RoundBall.roundBall_le φ r) := by
  have h : ∀ U V : Opens X, P.IsStratifiedEmbedding (U := U) (V := V) =
      fun f : C(U, V) => IsOpenEmbedding f :=
    fun U V => funext fun f => propext (isStratifiedEmbedding_iff hP)
  unfold SubmanifoldStratification.IsIsotopyEquivalence
  simp only [h]
  exact RoundBall.exists_isotopy_roundBall φ hr

end Chain

section Existence

variable (X : Type u) [TopologicalSpace X] [T2Space X] (n : ℕ)
  [hX : Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]

/-- A manifold has a chain without smaller members. -/
theorem exists_plainChain :
    ∃ P : SubmanifoldStratification X n, ∀ i, i ≠ Fin.last n → P.stratum i = ∅ := by
  obtain ⟨-, -, ⟨c⟩⟩ := fact_isManifold_iff.1 hX.out
  refine ⟨{
    stratum := fun i => {_x | i = Fin.last n}
    mono := fun i j hij x hi => le_antisymm (Fin.le_last j) (hi ▸ hij)
    stratum_last := eq_univ_of_forall fun _ => rfl
    isClosed := fun i => isClosed_const
    hasFlatChartAt := fun i x hi =>
      ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source _ x, ?_⟩ },
    fun i hi => eq_empty_of_forall_notMem fun _ h => hi h⟩
  obtain rfl : i = Fin.last n := hi
  have h : TopManifold.coordPlane n (Fin.last n) = univ :=
    eq_univ_of_forall fun y j hj => absurd j.2 (not_lt.2 hj)
  rw [h, inter_univ, eq_univ_of_forall (s := {_x : X | Fin.last n = Fin.last n}) fun _ => rfl,
    inter_univ]
  exact (chartAt (EuclideanSpace ℝ (Fin n)) x).image_source_eq_target

end Existence

section Disks

variable {X : Type u} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An open set homeomorphic to a normed space has coordinates in the unit ball in which some
round ball lies in a given neighbourhood of a given point. -/
theorem exists_roundBall_le {U W : Opens X} (hUW : U ≤ W) {x : X} (hx : x ∈ U) (e : W ≃ₜ E) :
    ∃ (φ : W ≃ₜ Metric.ball (0 : E) 1) (r : unitInterval), r ≠ 0 ∧
      x ∈ RoundBall.roundBall φ r ∧ RoundBall.roundBall φ r ≤ U := by
  let φ : W ≃ₜ Metric.ball (0 : E) 1 :=
    (e.trans (Homeomorph.subRight (e ⟨x, hUW hx⟩))).trans Homeomorph.unitBall
  have h0 : ((φ ⟨x, hUW hx⟩ : Metric.ball (0 : E) 1) : E) = 0 := by
    simp [φ, Homeomorph.coe_unitBall_apply_zero]
  have ho : IsOpen (φ '' {w : W | (w : X) ∈ U}) :=
    φ.isOpenMap _ (U.2.preimage continuous_subtype_val)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho (φ ⟨x, hUW hx⟩) ⟨_, hx, rfl⟩
  refine ⟨φ, ⟨min ε 1, (lt_min hε one_pos).le, min_le_right _ _⟩,
    fun h => (lt_min hε one_pos).ne' (congrArg Subtype.val h), ⟨⟨x, hUW hx⟩, ?_, rfl⟩, ?_⟩
  · change ‖((φ ⟨x, hUW hx⟩ : Metric.ball (0 : E) 1) : E)‖ < min ε 1
    rw [h0, norm_zero]
    exact lt_min hε one_pos
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', h⟩ := hb (show φ w ∈ Metric.ball (φ ⟨x, hUW hx⟩) ε by
      rw [Metric.mem_ball, Subtype.dist_eq, h0, dist_zero_right]
      exact lt_of_lt_of_le hw (min_le_left _ _))
    rwa [← φ.injective h]

end Disks

section Comparison

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ} {P : SubmanifoldStratification X n}
  {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L] {v : Opens X → L}
  (F : P.LocallyConstantFactorizationAlgebra (Values L)) (hF : ∀ U, F.toFunctor.obj U = ⟨v U⟩)

include F hF

/-- The values add up over two disjoint open sets. -/
theorem map_sup {U V : Opens X} (h : Disjoint U V) : v (U ⊔ V) = v U + v V := by
  have h1 := (F.mul U V h).down
  have h2 := (Values.isIso_iff _).1 (F.isIso_mul U V h)
  rw [hF, hF, hF] at h1 h2
  exact le_antisymm h2 h1

/-- The value at the empty set is zero. -/
theorem map_bot : v ⊥ = 0 := by
  have h1 := F.unit.down
  have h2 := (Values.isIso_iff _).1 F.isIso_unit
  rw [hF] at h1 h2
  exact le_antisymm h2 h1

/-- The values add up over finitely many disjoint open sets. -/
theorem map_iSup {k : ℕ} (U : Fin k → Opens X)
    (hU : Pairwise fun a a' => Disjoint (U a : Set X) (U a')) : v (⨆ a, U a) = ∑ a, v (U a) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simpa using map_bot F hF
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    refine map_sup F hF ?_
    rw [Finset.disjoint_sup_right]
    exact fun b hb => Opens.coe_disjoint.1 (hU fun h => ha (h ▸ hb))

/-- The value at an open set is a least upper bound over every Weiss cover. -/
theorem le_of_weissCover (U : Opens X) (S : Set (Opens X)) (hS : ∀ W ∈ S, W ≤ U)
    (hS' : ∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W) (y : L)
    (hy : ∀ W, (∃ W' ∈ S, W ≤ W') → v W ≤ y) : v U ≤ y := by
  obtain ⟨hc⟩ := F.glue U (fun W : S => (W : Opens X)) ⟨fun W => hS W W.2, fun s hs => by
    obtain ⟨W, hW, h⟩ := hS' s hs
    exact ⟨⟨W, hW⟩, h⟩⟩
  have h := (hc.desc
    { pt := (⟨y⟩ : Values L)
      ι := { app := fun W => ⟨by
              change (F.toFunctor.obj W.1).val ≤ y
              rw [hF]
              exact hy _ (W.2.elim fun W' h => ⟨W', W'.2, h⟩)⟩
             naturality := fun _ _ _ => Subsingleton.elim _ _ } }).down
  change (F.toFunctor.obj U).val ≤ y at h
  rwa [hF] at h

/-- The values grow with the open set. -/
theorem map_mono {U V : Opens X} (h : U ≤ V) : v U ≤ v V := by
  have := (F.toFunctor.map (homOfLE h)).down
  rwa [hF, hF] at this

/-- A disk has the value of each non-empty open set in it. -/
theorem eq_of_le_of_homeomorph (hP : ∀ i, i ≠ Fin.last n → P.stratum i = ∅) {U W : Opens X}
    (hUW : U ≤ W) (hU : (U : Set X).Nonempty) (e : W ≃ₜ (Fin n → ℝ)) : v W = v U := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨φ, r, hr, hxr, hrU⟩ := exists_roundBall_le hUW hx e
  have hW : (W : Set X) ⊆ connectedComponent x := by
    have : ConnectedSpace W := e.symm.surjective.connectedSpace e.symm.continuous
    exact (isConnected_iff_connectedSpace.2 this).isPreconnected.subset_connectedComponent (hUW hx)
  have h := F.locallyConstant (RoundBall.roundBall_le φ r) (Fin.last n)
    ((isGoodNeighborhood_iff hP).2 ⟨rfl, ⟨x, hxr⟩, x,
      fun y hy => hW (RoundBall.roundBall_le φ r hy)⟩)
    ((isGoodNeighborhood_iff hP).2 ⟨rfl, ⟨x, hUW hx⟩, x, hW⟩)
    (isIsotopyEquivalence_roundBall hP φ hr)
  have h' := (Values.isIso_iff _).1 h
  rw [hF, hF] at h'
  exact le_antisymm (h'.trans (map_mono F hF hrU)) (map_mono F hF hUW)

end Comparison

section Converse

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ}
  [hX : Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
  {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L] {v : Opens X → L}

/-- Around finitely many points of an open set there are disjoint disks in it. -/
theorem exists_disjoint_disks {k : ℕ} {U : Opens X} (p : Fin k → X) (hp : Function.Injective p)
    (hU : ∀ i, p i ∈ U) : ∃ D : Fin k → Opens X,
      (∀ i, p i ∈ D i ∧ D i ≤ U ∧ Nonempty (D i ≃ₜ (Fin n → ℝ))) ∧
        Pairwise fun i j => Disjoint (D i : Set X) (D j) := by
  obtain ⟨V, hV, hd⟩ := (finite_range p).t2_separation
  choose D hD using fun i => exists_disk_le_of_mem (n := n)
    (V := ⟨V (p i), (hV (p i)).2⟩ ⊓ U) (x := p i) ⟨(hV (p i)).1, hU i⟩
  refine ⟨D, fun i => ⟨(hD i).1, (hD i).2.1.trans inf_le_right, (hD i).2.2⟩, fun i j hij => ?_⟩
  exact (hd ⟨i, rfl⟩ ⟨j, rfl⟩ fun h => hij (hp h)).mono
    (fun x hx => ((hD i).2.1 hx).1) fun x hx => ((hD j).2.1 hx).1

variable (hv : IsSuperadditive v)
  (hdisk : ∀ U W : Opens X, U ≤ W → Nonempty (U ≃ₜ (Fin n → ℝ)) → Nonempty (W ≃ₜ (Fin n → ℝ)) →
    v W = v U)

omit [T2Space X] [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L] in
include hdisk in
/-- Disks in one component have one value. -/
theorem eq_of_disks {D D' : Opens X} (hD : Nonempty (D ≃ₜ (Fin n → ℝ)))
    (hD' : Nonempty (D' ≃ₜ (Fin n → ℝ))) {x x' : X} (hx : x ∈ D) (hx' : x' ∈ D')
    (h : x' ∈ connectedComponent x) : v D' = v D := by
  choose B hB using fun y : X => exists_disk_le_of_mem (n := n) (V := ⊤) (x := y) trivial
  have key : ∀ {D : Opens X} {y : X}, y ∈ D → Nonempty (D ≃ₜ (Fin n → ℝ)) → v D = v (B y) := by
    intro D y hy hD
    obtain ⟨C, -, hC, hC'⟩ := exists_disk_le_of_mem (n := n) (V := D ⊓ B y) (x := y) ⟨hy, (hB y).1⟩
    rw [hdisk C D (hC.trans inf_le_left) hC' hD,
      hdisk C (B y) (hC.trans inf_le_right) hC' (hB y).2.2]
  have hconst : IsLocallyConstant fun y => v (B y) :=
    (IsLocallyConstant.iff_exists_open _).2 fun y => ⟨B y, (B y).2, (hB y).1, fun z hz =>
      (key hz (hB y).2.2).symm⟩
  rw [key hx hD, key hx' hD']
  exact hconst.apply_eq_of_isPreconnected isPreconnected_connectedComponent h
    mem_connectedComponent

omit [IsOrderedAddMonoid L] in
include hv hdisk in
/-- Open sets in one component have one value. -/
theorem le_of_subset_connectedComponent
    (hadd : ∀ (k : ℕ) (U : Fin k → Opens X),
      (Pairwise fun a a' => Disjoint (U a : Set X) (U a')) → v (⨆ a, U a) ≤ ∑ a, v (U a))
    (hweiss : ∀ (U : Opens X) (S : Set (Opens X)), (∀ W ∈ S, W ≤ U) →
      (∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W) →
      ∀ y, (∀ W, (∃ W' ∈ S, W ≤ W') → v W ≤ y) → v U ≤ y)
    {U V : Opens X} (hUV : U ≤ V) (hU : (U : Set X).Nonempty) {x : X}
    (hV : (V : Set X) ⊆ connectedComponent x) : v V ≤ v U := by
  obtain ⟨z, hz⟩ := hU
  rcases n.eq_zero_or_pos with rfl | hn
  · have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 fun y => by
      obtain ⟨D, hy, -, ⟨e⟩⟩ := exists_disk_le_of_mem (n := 0) (V := ⊤) (x := y) trivial
      convert D.2
      exact (eq_singleton_iff_unique_mem.2 ⟨hy, fun w hw => congrArg Subtype.val
        (e.injective (Subsingleton.elim (e ⟨w, hw⟩) (e ⟨y, hy⟩)))⟩).symm
    rw [connectedComponent_eq_singleton] at hV
    refine hv.mono fun y hy => ?_
    rwa [hV hy, ← hV (hUV hz)]
  · have hinf : (U : Set X).Infinite := by
      obtain ⟨D, -, hD, ⟨e⟩⟩ := exists_disk_le_of_mem (n := n) hz
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have : Infinite D := e.toEquiv.infinite_iff.2 inferInstance
      exact (infinite_coe_iff.1 this).mono hD
    refine hweiss V {W | ∃ (k : ℕ) (D : Fin k → Opens X),
        (Pairwise fun i j => Disjoint (D i : Set X) (D j)) ∧
        (∀ i, D i ≤ V ∧ Nonempty (D i ≃ₜ (Fin n → ℝ))) ∧ W = ⨆ i, D i} ?_ ?_ _ ?_
    · rintro _ ⟨k, D, -, hD, rfl⟩
      exact iSup_le fun i => (hD i).1
    · intro t ht
      let e := t.equivFin.symm
      obtain ⟨D, hD, hdis⟩ := exists_disjoint_disks (n := n) (U := V) (fun i => (e i : X))
        (Subtype.val_injective.comp e.injective) fun i => ht (e i).2
      refine ⟨_, ⟨_, D, hdis, fun i => (hD i).2, rfl⟩, fun y hy => ?_⟩
      have := (hD (e.symm ⟨y, hy⟩)).1
      rw [Equiv.apply_symm_apply] at this
      exact Opens.mem_iSup.2 ⟨_, this⟩
    · rintro W ⟨_, ⟨k, D, hdis, hD, rfl⟩, hW⟩
      refine ((hv.mono hW).trans (hadd k D hdis)).trans ?_
      let q : Fin k → X := fun i => (hinf.natEmbedding _ i : U)
      obtain ⟨D', hD', hdis'⟩ := exists_disjoint_disks (n := n) (U := U) q
        (Subtype.val_injective.comp ((hinf.natEmbedding _).injective.comp Fin.val_injective))
        fun i => (hinf.natEmbedding _ i : U).2
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        (hv k D' U hdis' fun i => (hD' i).2.1)
      obtain ⟨hi, ⟨e⟩⟩ := hD i
      refine eq_of_disks hdisk (hD' i).2.2 ⟨e⟩ (hD' i).1 (e.symm 0).2 ?_
      rw [← connectedComponent_eq (hV (hUV ((hD' i).2.1 (hD' i).1)))]
      exact hV (hi (e.symm 0).2)

end Converse

section Link

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ}
  [hX : Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
  {P : SubmanifoldStratification X n} (hP : ∀ i, i ≠ Fin.last n → P.stratum i = ∅)
  {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L] {v : Opens X → L}
  (hv : IsSuperadditive v)

include hP

/-- **The two forms of locally constant factorization algebras agree** for values in an ordered
commutative monoid, on a manifold without smaller members of the chain. -/
theorem exists_iff_isLocallyConstantFactorizationAlgebra :
    (∃ F : P.LocallyConstantFactorizationAlgebra (Values L), ∀ U, F.toFunctor.obj U = ⟨v U⟩) ↔
      IsLocallyConstantFactorizationAlgebra n (sumCategory L) (sumAlgebra hv) := by
  rw [isLocallyConstantFactorizationAlgebra_sum_iff, isFactorizationAlgebra_sum_iff]
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨⟨fun k U hU => (map_iSup F hF U hU).le, le_of_weissCover F hF⟩,
      fun U W hUW ⟨e⟩ ⟨e'⟩ => eq_of_le_of_homeomorph F hF hP hUW ⟨_, (e.symm 0).2⟩ e'⟩
  · rintro ⟨⟨hadd, hweiss⟩, hdisk⟩
    have hsup : ∀ U V : Opens X, Disjoint U V → v (U ⊔ V) = v U + v V := fun U V h => by
      have hd : Pairwise fun i j : Fin 2 =>
          Disjoint ((![U, V] i : Opens X) : Set X) (![U, V] j : Opens X) := fun i j hij => by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact Opens.coe_disjoint.2 h
          | exact Opens.coe_disjoint.2 h.symm
      refine le_antisymm ((hv.mono (sup_le (le_iSup ![U, V] 0) (le_iSup ![U, V] 1))).trans
        ((hadd 2 ![U, V] hd).trans_eq (Fin.sum_univ_two _)))
        ((Fin.sum_univ_two fun i => v (![U, V] i)).symm.trans_le (hv 2 ![U, V] _ hd fun i => ?_))
      fin_cases i
      exacts [le_sup_left, le_sup_right]
    refine ⟨{
      toFunctor := { obj := fun U => ⟨v U⟩, map := fun f => ⟨hv.mono f.le⟩ }
      locallyConstant := fun U V h i hU hV _ => (Values.isIso_iff _).2 ?_
      mul := fun U V h => ⟨(hsup U V h).ge⟩
      isIso_mul := fun U V h => (Values.isIso_iff _).2 (hsup U V h).le
      unit := ⟨hv.nonneg ⊥⟩
      isIso_unit := (Values.isIso_iff _).2 ?_
      mul_naturality := fun _ _ _ => Subsingleton.elim _ _
      mul_assoc := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
      mul_comm := fun _ _ _ => Subsingleton.elim _ _
      unit_mul := fun _ => Subsingleton.elim _ _
      glue := fun U ι V hV => ⟨{
        desc := fun s => ⟨?_⟩
        fac := fun _ _ => Subsingleton.elim _ _
        uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩ }, fun _ => rfl⟩
    · obtain ⟨-, -, x, hVx⟩ := (isGoodNeighborhood_iff hP).1 hV
      exact le_of_subset_connectedComponent hv hdisk hadd hweiss h
        ((isGoodNeighborhood_iff hP).1 hU).2.1 hVx
    · have h := hadd 0 (fun a => a.elim0) fun a => a.elim0
      rwa [iSup_of_empty, Finset.univ_eq_empty, Finset.sum_empty] at h
    · refine hweiss U (range V) (forall_mem_range.2 hV.1) (fun t ht => ?_) s.pt.val fun W hW => ?_
      · obtain ⟨i, hi⟩ := hV.2 t ht
        exact ⟨V i, mem_range_self i, hi⟩
      · exact (s.ι.app ⟨W, exists_range_iff.1 hW⟩).down

end Link

end SharedLemmasB.ConstantAlgebras
