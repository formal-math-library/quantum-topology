/-
The residual coordinates of one kind that the Feynman series can carry.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Bound
import Canon.Lemmas.QuantisationTheory.BVBFV.SublistSplits

/-!
# Residual coordinates of one kind

A residual coordinate `z` sits at a field `A` of an interaction vertex or at a boundary field `𝔹`,
and a coordinate `z⁺` at a field `B` of an interaction vertex or at a boundary field `𝔸`.  So at
each order in the vertices the Feynman series carries boundedly many coordinates of one kind for
boundedly many boundary fields of one representation, however many there are of the other.  A
contraction of coordinates `z` with coordinates `z⁺` takes one of each away.  Hence at each order
its exponential is one finite sum for boundedly many boundary fields of one representation, and it
still vanishes on many boundary fields of one representation.

## Main definitions

* `QuantisationTheory.BVBFV.isCoordinate`: the residual coordinates of one kind.
* `QuantisationTheory.BVBFV.HasKindBound`: the bound on coordinates and letters after contractions.
* `QuantisationTheory.BVBFV.HasLetterBound`: the bound on the letters of one representation.

## Main results

* `QuantisationTheory.BVBFV.hasKindBound_feynmanState`: the bound for the Feynman series.
* `QuantisationTheory.BVBFV.eventuallyAgree_contractionExp`: the exponential of a contraction.
* `QuantisationTheory.BVBFV.hasLetterBound_contractionExp`: its letters.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Graphs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The variable is a residual coordinate of the kind `t`: a `z` for `true`, a `z⁺` for `false`. -/
def isCoordinate (t : Bool) (x : (G.variables ι).Point) : Bool :=
  x.1.elim (fun z => decide (z.1 = t)) fun _ => false

theorem isCoordinate_of_eq_inl {x : (G.variables ι).Point} {z : Bool × ι × G.Res}
    (h : x.1 = Sum.inl z) (t : Bool) : isCoordinate t x = decide (z.1 = t) := by
  rw [isCoordinate, h, Sum.elim_inl]

/-- A sum over the boundary vertices of a list is one over its variables. -/
theorem sum_blockAt (u : Bool × List ι → ℕ) (hu : u (true, []) = 0)
    (l : List (G.variables ι).Point) :
    ∑ b, u (blockAt G l b) =
      (l.map fun x => u ((CompositeIndex.block? x.1).getD (true, []))).sum := by
  let g : Fin l.length → ℕ := fun a => u ((CompositeIndex.block? (l.get a).1).getD (true, []))
  have h1 : ∑ b, u (blockAt G l b) = ((boundaryPositions G l).map g).sum := by
    conv_rhs => rw [← List.ofFn_get (boundaryPositions G l), List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h1]
  conv_rhs => rw [← List.ofFn_get l, List.ofFn_eq_map, List.map_map]
  rw [boundaryPositions]
  induction List.finRange l.length with
  | nil => rfl
  | cons a as ih =>
    cases h : CompositeIndex.block? (l.get a).1 <;>
      simp only [List.get_eq_getElem] at h <;> simpa [List.filter_cons, g, h, hu] using ih

variable {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

variable (τ l) in
/-- The number of insertions of `A` for `true`, of `B` for `false`. -/
def insertionCount (t : Bool) : ℕ :=
  (Finset.univ.filter fun h : HalfEdge V G τ l => h.field.isLeft = t).card

/-- The insertions at the boundary are the letters of the other representation. -/
theorem insertionCount_eq (t : Bool) :
    insertionCount τ l t = (∑ h : Σ v : Fin k, Fin (V.arity (τ v)),
      if (V.field (τ h.1) h.2).isLeft = t then 1 else 0) + (l.map (sideWeight !t)).sum := by
  rw [insertionCount, Finset.card_filter, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) rfl ?_
  have h := sum_blockAt (G := G) (fun c => if c.1 = !t then c.2.length else 0) (by simp) l
  refine (Eq.trans ?_ h).trans (congrArg List.sum (List.map_congr_left fun x _ => ?_))
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases hb : (blockAt G l b).1 <;> cases t <;> simp [HalfEdge.field, hb]
  · unfold sideWeight
    cases CompositeIndex.block? x.1 <;> simp

/-- A coordinate sits at an insertion of its kind. -/
theorem countP_isCoordinate_le (hP : IsGraph V G τ l P) (t : Bool) :
    l.countP (isCoordinate t) ≤ insertionCount τ l t := by
  classical
  rw [← card_filter_get, ← Finset.card_image_of_injective _ (Sum.inr_injective (α :=
    HalfEdge V G τ l))]
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_image_le (f := P))
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  have ha' := (Finset.mem_filter.1 ha).2
  have hb : CompositeIndex.block? (l.get a).1 = none := by
    unfold isCoordinate at ha'
    revert ha'
    cases (l.get a).1 with
    | inl z => exact fun _ => rfl
    | inr c => exact fun h => absurd h Bool.false_ne_true
  obtain ⟨h, hh⟩ := (hP.2.2 a hb).exists
  refine Finset.mem_image.2 ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hh⟩
  obtain ⟨i, r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hP.2.1 h a hh <;>
    rw [isCoordinate_of_eq_inl h2] at ha' <;> simpa [h1] using ha'

/-- An insertion is joined to one of the other kind or carries a coordinate. -/
theorem insertionCount_le (hP : IsGraph V G τ l P) (t : Bool) :
    insertionCount τ l t ≤ insertionCount τ l (!t) + l.countP (isCoordinate t) := by
  classical
  rw [← card_filter_get, insertionCount, insertionCount, ← Finset.card_disjSum]
  refine Finset.card_le_card_of_injOn P (fun h hh => ?_) fun h _ h' _ e => ?_
  · have ht := (Finset.mem_filter.1 hh).2
    cases hx : P h with
    | inl h' =>
      refine Finset.mem_coe.2 (Finset.inl_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
      obtain ⟨⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := (hP.1 h h' hx).2 <;>
        simpa [h1, h2] using ht
    | inr a =>
      refine Finset.mem_coe.2 (Finset.inr_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
      obtain ⟨i, r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hP.2.1 h a hx <;>
        rw [isCoordinate_of_eq_inl h2] <;> simpa [h1] using ht
  · cases hx : P h with
    | inl g => exact Sum.inl_injective ((hP.1 h g hx).1.symm.trans (hP.1 h' g (e.symm.trans hx)).1)
    | inr a =>
      refine (hP.2.2 a ?_).unique hx (e.symm.trans hx)
      obtain ⟨i, r, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := hP.2.1 h a hx <;> rw [h2] <;> rfl

/-- **The coordinates of one kind and the letters of one representation in a graph.** -/
theorem bounds_of_isGraph (hP : IsGraph V G τ l P) (t : Bool) :
    l.countP (isCoordinate t) ≤ k * maxArity V + (l.map (sideWeight !t)).sum ∧
      (l.map (sideWeight !t)).sum ≤
        k * maxArity V + (l.map (sideWeight t)).sum + l.countP (isCoordinate t) := by
  have hle : ∀ t, (∑ h : Σ v : Fin k, Fin (V.arity (τ v)),
      if (V.field (τ h.1) h.2).isLeft = t then 1 else 0) ≤ k * maxArity V := fun t => by
    refine le_trans (Finset.sum_le_sum fun h _ => ite_le_one le_rfl zero_le_one) ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_sigma]
    simpa using sum_arity_le τ
  have h1 := countP_isCoordinate_le hP t
  have h2 := insertionCount_le hP t
  have h3 := hle t
  have h4 := hle (!t)
  rw [insertionCount_eq] at h1 h2
  rw [insertionCount_eq, Bool.not_not] at h2
  omega

end Graphs

section Functionals

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W W' : ResidualSpace P}
  {X : List (W.gaugeData.variables ι).Point → StateRing} {A j : ℕ}

/-- What `j` contractions of coordinates `z` with coordinates `z⁺` leave of a series whose vertices
have at most `A` fields: at the order `K` the coordinates of one kind, with `j` more, are at most
`K A` and the letters of the other representation, and the letters are at most `K A`, the other
letters and these coordinates. -/
def HasKindBound (A j : ℕ) (X : List (W.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∀ K l, PowerSeries.coeff K (X l) ≠ 0 → ∀ t,
    l.countP (isCoordinate t) + j ≤ K * A + (l.map (sideWeight !t)).sum ∧
      (l.map (sideWeight !t)).sum ≤
        K * A + (l.map (sideWeight t)).sum + l.countP (isCoordinate t) + j

/-- **The Feynman series has the bound.** -/
theorem hasKindBound_feynmanState (V : Interaction n P.M ι) (W : ResidualSpace P) :
    HasKindBound (maxArity V) 0
      (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) := by
  classical
  intro K l hne t
  rw [feynmanState, PowerSeries.coeff_mk] at hne
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hne)
  obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  exact bounds_of_isGraph (Finset.mem_filter.1 hp).2 t

variable [Fintype ι] {c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}

/-- A contraction of the two kinds takes one coordinate of each away. -/
theorem HasKindBound.scaledContraction (hX : HasKindBound A j X)
    (hc : ∀ y z, y.1 = z.1 → c y z = 0) : HasKindBound A (j + 1) (scaledContraction c X) := by
  intro K l hne t
  rw [BVBFV.scaledContraction, Pi.smul_apply, smul_eq_mul, constantCoefficient,
    PowerSeries.coeff_C_mul] at hne
  have hne' := right_ne_zero_of_mul hne
  rw [secondOrder, map_sum] at hne'
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  rw [map_sum] at hy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul] at hz
  have hyz : y.1 ≠ z.1 := fun h => left_ne_zero_of_mul hz (by rw [hc y z h, map_zero])
  have h := hX K _ (right_ne_zero_of_mul hz) t
  have hk : l.countP (isCoordinate t) + 1 =
      (coordinatePoint W y :: coordinatePoint W z :: l).countP (isCoordinate t) := by
    rw [List.countP_cons, List.countP_cons,
      isCoordinate_of_eq_inl (x := coordinatePoint W y) (z := y) rfl,
      isCoordinate_of_eq_inl (x := coordinatePoint W z) (z := z) rfl]
    revert hyz
    cases y.1 <;> cases z.1 <;> cases t <;> simp
  have hs : ∀ b, ((coordinatePoint W y :: coordinatePoint W z :: l).map (sideWeight b)).sum =
      (l.map (sideWeight b)).sum := fun b => (zero_add _).trans (zero_add _)
  rw [hs, hs, ← hk] at h
  omega

/-- An iterated contraction. -/
theorem HasKindBound.iterate (hX : HasKindBound A 0 X) (hc : ∀ y z, y.1 = z.1 → c y z = 0) :
    ∀ j, HasKindBound A j ((BVBFV.scaledContraction c)^[j] X)
  | 0 => hX
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hX.iterate hc j).scaledContraction hc

/-- **The exponential of a contraction of the two kinds stabilises at each order**, uniformly on
lists with boundedly many letters of one representation. -/
theorem eventuallyAgree_contractionExp (hX : HasKindBound A 0 X)
    (hc : ∀ y z, y.1 = z.1 → c y z = 0) (b : Bool) :
    EventuallyAgree (sideWeight b) (fun N => contractionExp c (N + 1) X)
      fun N => contractionExp c N X := by
  refine fun K C => Filter.eventually_atTop.2 ⟨K * A + C + 1, fun N hN l hl i hi => ?_⟩
  show PowerSeries.coeff i (contractionExp c (N + 1) X l) = _
  rw [contractionExp, Finset.sum_range_succ, ← contractionExp, Pi.add_apply, map_add,
    add_eq_left, Pi.smul_apply, smul_eq_mul, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
  refine mul_eq_zero_of_right _ (by_contra fun hne => ?_)
  have h := (hX.iterate hc N i l hne !b).1
  rw [Bool.not_not] at h
  have := Nat.mul_le_mul_right A hi
  omega

omit [Fintype ι] in
/-- The coordinates of one kind are residual variables. -/
theorem countP_isCoordinate_le_residual (t : Bool) (l : List (W.gaugeData.variables ι).Point) :
    l.countP (isCoordinate t) ≤ l.countP isResidualVariable :=
  List.countP_mono_left fun x _ hx => by
    obtain ⟨_ | _, _⟩ := x
    · rfl
    · exact absurd hx Bool.false_ne_true

/-- At the order `K` a list with a nonzero value has at most `K A` letters of one representation
more than twice the other letters and the residual coordinates. -/
def HasLetterBound (A : ℕ) (X : List (W.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∀ K l, PowerSeries.coeff K (X l) ≠ 0 → ∀ t, (l.map (sideWeight t)).sum ≤
    K * A + 2 * (l.map (sideWeight !t)).sum + l.countP isResidualVariable

omit [Fintype ι] in
/-- The Feynman series vanishes on many letters of one representation. -/
theorem HasKindBound.hasLetterBound (hX : HasKindBound A 0 X) : HasLetterBound A X := by
  intro K l hne t
  have h1 := (hX K l hne !t).2
  have h2 := countP_isCoordinate_le_residual (!t) l
  rw [Bool.not_not] at h1
  omega

/-- **The exponential of a contraction of the two kinds vanishes on many letters** of one
representation. -/
theorem hasLetterBound_contractionExp (hX : HasKindBound A 0 X)
    (hc : ∀ y z, y.1 = z.1 → c y z = 0) (N : ℕ) :
    HasLetterBound (2 * A) (contractionExp c N X) := by
  intro K l hne t
  rw [contractionExp, Finset.sum_apply, map_sum] at hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Pi.smul_apply, smul_eq_mul, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul] at hj
  have h := hX.iterate hc j K l (right_ne_zero_of_mul hj)
  have h1 := (h t).1
  have h2 := (h !t).2
  have h3 := countP_isCoordinate_le_residual (!t) l
  rw [Bool.not_not] at h2
  have h4 : K * (2 * A) = K * A + K * A := by ring
  omega

/-- A nonzero coefficient of a product comes from one of no higher order of the second factor. -/
theorem exists_coeff_ne_zero_of_mul {K : ℕ} {a b : StateRing}
    (h : PowerSeries.coeff K (a * b) ≠ 0) : ∃ K' ≤ K, PowerSeries.coeff K' b ≠ 0 := by
  by_contra hb
  push Not at hb
  refine h ((PowerSeries.coeff_mul _ _ _).trans (Finset.sum_eq_zero fun x hx => ?_))
  rw [hb x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega), mul_zero]

omit [Fintype ι] in
/-- A factor that sees no boundary field keeps the bound. -/
theorem HasLetterBound.mul {E : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : HasLetterBound A X) (hE : IsResidualOnly W.gaugeData E) :
    HasLetterBound A (BVBFV.mul E X) := by
  intro K l hne t
  obtain ⟨s, hs, hne⟩ : ∃ s ∈ splits StateRing l,
      PowerSeries.coeff K (s.2.2 * (E s.1 * X s.2.1)) ≠ 0 := by
    by_contra h
    push Not at h
    refine hne ((map_list_sum _ _).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact h s hs
  have hE' : ∀ b, (s.1.map (sideWeight b)).sum = 0 := fun b => List.sum_eq_zero fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    have hb : CompositeIndex.block? x.1 = none := by
      by_contra hb
      exact hne (by rw [hE _ ⟨x, hx, hb⟩, zero_mul, mul_zero, map_zero])
    rw [sideWeight, hb]
  obtain ⟨K₁, hK₁, hne⟩ := exists_coeff_ne_zero_of_mul hne
  obtain ⟨K₂, hK₂, hne⟩ := exists_coeff_ne_zero_of_mul hne
  have h := hX K₂ _ hne t
  have h1 := sum_map_of_mem_splits (sideWeight t) hs
  have h2 := sum_map_of_mem_splits (sideWeight !t) hs
  have h3 := (sublist_of_mem_splits hs).2.countP_le (p := isResidualVariable)
  have h4 := Nat.mul_le_mul_right A (hK₂.trans hK₁)
  rw [hE'] at h1 h2
  omega

omit [Fintype ι] in
/-- A constant factor keeps the bound. -/
theorem HasLetterBound.smul (hX : HasLetterBound A X) (a : StateRing) :
    HasLetterBound A (a • X) := fun K l hne t => by
  obtain ⟨K', hK', hne⟩ := exists_coeff_ne_zero_of_mul hne
  exact (hX K' l hne t).trans (by gcongr)

/-- What a substitution keeps of each entry it keeps of a list. -/
theorem map_eq_of_mem_choices {G G' : GradedSpace.{0}} {α : Type*} {f : G.Point → α}
    {f' : G'.Point → α} (L : GradedMap G' G 0) (hL : ∀ x, ∀ y ∈ L.apply x, f y = f' x)
    {a : List G'.Point} {k : List G.Point} (hk : k ∈ L.choices a) : k.map f = a.map f' := by
  induction a generalizing k with
  | nil =>
    obtain rfl : k = [] := by simpa [GradedMap.choices] using hk
    rfl
  | cons x a ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    rw [List.map_cons, List.map_cons, hL x y hy, ih hk']

/-- The restriction to smaller residual fields keeps letters and residual variables. -/
theorem kind_of_mem_apply_substitutionMap (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) :
    ∀ x, ∀ y ∈ (substitutionMap M).apply x,
      (∀ t, sideWeight t y = sideWeight t x) ∧ isResidualVariable y = isResidualVariable x := by
  rintro ⟨x | a, v⟩ y hy
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨fun t => rfl, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨fun t => rfl, rfl⟩

/-- The restriction to smaller residual fields keeps the bound. -/
theorem HasLetterBound.comap (hX : HasLetterBound A X)
    (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) :
    HasLetterBound A (BVBFV.comap (substitutionMap M) X) := by
  intro K l hne t
  obtain ⟨k, hk, hne⟩ : ∃ k ∈ (substitutionMap M).choices l, PowerSeries.coeff K (X k) ≠ 0 := by
    by_contra h
    push Not at h
    refine hne ((map_list_sum _ _).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact h s hs
  have hs : ∀ b, k.map (sideWeight b) = l.map (sideWeight b) := fun b =>
    map_eq_of_mem_choices _ (fun x y hy => (kind_of_mem_apply_substitutionMap M x y hy).1 b) hk
  have hr : k.countP isResidualVariable = l.countP isResidualVariable := by
    have h := congrArg (List.countP id) (map_eq_of_mem_choices _
      (fun x y hy => (kind_of_mem_apply_substitutionMap M x y hy).2) hk)
    rwa [List.countP_map, List.countP_map] at h
  rw [← hs, ← hs, ← hr]
  exact hX K k hne t

end Functionals

end QuantisationTheory.BVBFV
