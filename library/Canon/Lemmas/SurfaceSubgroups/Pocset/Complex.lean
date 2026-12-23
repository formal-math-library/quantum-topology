import Canon.Lemmas.SurfaceSubgroups.Pocset.Basic
import Canon.Topology.CubeComplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card

/-!
# The cube complex dual to a pocset

The points of the complex dual to a pocset with a base orientation are the functions on the
halfspaces that are `1` on a cube, complementary halfspaces getting complementary values. The
complex carries the topology that its cubes determine.

## Main results

* `SurfaceSubgroups.Pocset.complex`: the dual cube complex, when the dimension is bounded.
* `SurfaceSubgroups.Pocset.Point.continuous_of_bounded`: a map into the complex is continuous
  when its coordinates are and when it only moves finitely many walls.
-/

universe u

open Set

namespace SurfaceSubgroups.Pocset

variable {P : Type u} [PartialOrder P] [Compl P] (o : Base P)

/-- The dimensions of the cubes are bounded. -/
def Bounded : Prop :=
  ∃ N, ∀ σ, IsCube o σ → (free o σ).ncard ≤ N

/-- A point of the complex: a value for each halfspace, its halfspaces of value `1` being a
cube. -/
@[ext]
structure Point where
  toFun : P → ℝ
  mem_Icc : ∀ a, toFun a ∈ Icc (0 : ℝ) 1
  compl_eq : ∀ a, toFun aᶜ = 1 - toFun a
  isCube : IsCube o {a | toFun a = 1}

/-- A cube of dimension `n`. -/
@[ext]
structure Cell (n : ℕ) where
  carrier : Set P
  isCube : IsCube o carrier
  card : (free o carrier).ncard = n

variable {o}

/-- The free walls of a cube, numbered. -/
noncomputable def Cell.label {n : ℕ} (e : Cell o n) : Fin n ≃ free o e.carrier :=
  haveI := e.isCube.finite_free.to_subtype
  (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, e.card])).symm

open Classical in
/-- The coordinates of the point of a cube with parameters `x`. -/
noncomputable def Cell.coord {n : ℕ} (e : Cell o n) (x : CubeComplex.Cube n) (a : P) : ℝ :=
  if h : a ∈ free o e.carrier then x (e.label.symm ⟨a, h⟩)
  else if h' : aᶜ ∈ free o e.carrier then 1 - x (e.label.symm ⟨aᶜ, h'⟩)
  else if a ∈ e.carrier then 1 else 0

variable [IsPocset P] {n : ℕ} (e : Cell o n)

omit [IsPocset P] in
/-- A free wall has its parameter as its value. -/
theorem Cell.coord_label (x : CubeComplex.Cube n) (i : Fin n) :
    e.coord x (e.label i) = x i := by
  simp [Cell.coord]

/-- A halfspace of the cube has the value `1`. -/
theorem Cell.coord_of_mem (x : CubeComplex.Cube n) {a : P} (ha : a ∈ e.carrier) :
    e.coord x a = 1 := by
  have h₁ : a ∉ free o e.carrier := fun h => h.2.1 ha
  have h₂ : aᶜ ∉ free o e.carrier := fun h => h.2.2 (by rwa [compl_compl'])
  simp [Cell.coord, h₁, h₂, ha]

/-- Complementary halfspaces have complementary values. -/
theorem Cell.coord_compl (x : CubeComplex.Cube n) (a : P) :
    e.coord x aᶜ = 1 - e.coord x a := by
  by_cases h₁ : a ∈ free o e.carrier
  · have h₂ : aᶜ ∉ free o e.carrier := fun h => (o.isOrientation.mem_iff a).1 h₁.1 h.1
    simp [Cell.coord, h₁, h₂, compl_compl']
  · by_cases h₂ : aᶜ ∈ free o e.carrier
    · simp [Cell.coord, h₁, h₂]
    · by_cases ha : a ∈ e.carrier
      · have := e.isCube.compl_notMem ha
        simp [Cell.coord, h₁, h₂, compl_compl', ha, this]
      · have ha' : aᶜ ∈ e.carrier := by
          by_contra ha'
          exact (mem_free_or_compl_mem_free ha ha').elim h₁ h₂
        simp [Cell.coord, h₁, h₂, compl_compl', ha, ha']

/-- Every halfspace of a cube, or its complement, is in the cube or free. -/
theorem Cell.cases (a : P) : a ∈ e.carrier ∨ aᶜ ∈ e.carrier ∨
    (∃ i, (e.label i : P) = a) ∨ ∃ i, (e.label i : P) = aᶜ := by
  by_cases ha : a ∈ e.carrier
  · exact Or.inl ha
  by_cases ha' : aᶜ ∈ e.carrier
  · exact Or.inr (Or.inl ha')
  rcases mem_free_or_compl_mem_free (o := o) ha ha' with h | h
  · exact Or.inr (Or.inr (Or.inl ⟨e.label.symm ⟨a, h⟩, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e.label.symm ⟨_, h⟩, by simp⟩))

/-- The values on a cube lie in the unit interval. -/
theorem Cell.coord_mem_Icc (x : CubeComplex.Cube n) (a : P) : e.coord x a ∈ Icc (0 : ℝ) 1 := by
  have key : ∀ b : P, b ∈ e.carrier ∨ (∃ i, (e.label i : P) = b) →
      e.coord x b ∈ Icc (0 : ℝ) 1 := by
    rintro b (hb | ⟨i, rfl⟩)
    · simp [e.coord_of_mem x hb]
    · rw [e.coord_label]; exact (x i).2
  rcases e.cases a with h | h | h | h
  · exact key a (Or.inl h)
  · have := key _ (Or.inl h)
    rw [e.coord_compl] at this
    constructor <;> linarith [this.1, this.2]
  · exact key a (Or.inr h)
  · have := key _ (Or.inr h)
    rw [e.coord_compl] at this
    constructor <;> linarith [this.1, this.2]

/-- The halfspaces of value `1` at a point of a cube. -/
theorem Cell.setOf_coord_eq_one (x : CubeComplex.Cube n) :
    {a | e.coord x a = 1} = e.carrier ∪
      ((fun i => (e.label i : P)) '' {i | (x i : ℝ) = 1} ∪
        (fun i => (e.label i : P)ᶜ) '' {i | (x i : ℝ) = 0}) := by
  ext a
  constructor
  · intro (ha : e.coord x a = 1)
    rcases e.cases a with h | h | ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact Or.inl h
    · have := e.coord_of_mem x h
      rw [e.coord_compl, ha] at this
      linarith
    · rw [e.coord_label] at ha
      exact Or.inr (Or.inl ⟨i, ha, rfl⟩)
    · have := e.coord_label x i
      rw [hi, e.coord_compl, ha] at this
      exact Or.inr (Or.inr ⟨i, by simpa using this.symm, by simp [hi, compl_compl']⟩)
  · rintro (h | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact e.coord_of_mem x h
    · exact (e.coord_label x i).trans hi
    · show e.coord x (e.label i : P)ᶜ = 1
      rw [e.coord_compl, e.coord_label]
      simpa using hi

/-- The point of a cube with given parameters. -/
noncomputable def Cell.point (x : CubeComplex.Cube n) : Point o where
  toFun := e.coord x
  mem_Icc := e.coord_mem_Icc x
  compl_eq := e.coord_compl x
  isCube := by
    rw [e.setOf_coord_eq_one x]
    refine e.isCube.isCube_resolve ((Set.toFinite _).union (Set.toFinite _)) ?_ ?_
    · rintro _ (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
      · exact (e.label i).2.2
      · exact ⟨(e.label i).2.2.2, by rw [compl_compl']; exact (e.label i).2.2.1⟩
    · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact (o.isOrientation.mem_iff _).1 (e.label i).2.1 (h ▸ (e.label j).2.1)
      · rw [e.label.injective (Subtype.ext (compl_injective' h))] at hj
        exact zero_ne_one ((hj : (x i : ℝ) = 0).symm.trans hi)
      · simp only [compl_compl'] at h
        rw [e.label.injective (Subtype.ext h)] at hj
        exact one_ne_zero ((hj : (x i : ℝ) = 1).symm.trans hi)
      · simp only [compl_compl'] at h
        exact (o.isOrientation.mem_iff _).1 (e.label j).2.1 (h ▸ (e.label i).2.1)

/-- A point is the given point of a cube when it agrees with it on the cube's halfspaces and on
the free walls. -/
theorem Cell.eq_point (x : CubeComplex.Cube n) (p : Point o)
    (h₁ : ∀ a ∈ e.carrier, p.toFun a = 1) (h₂ : ∀ i, p.toFun (e.label i) = x i) :
    p = e.point x := by
  refine Point.ext (funext fun a => ?_)
  show p.toFun a = e.coord x a
  rcases e.cases a with h | h | ⟨i, rfl⟩ | ⟨i, hi⟩
  · rw [h₁ a h, e.coord_of_mem x h]
  · have := h₁ _ h
    have := e.coord_of_mem x h
    rw [p.compl_eq] at *
    rw [e.coord_compl] at *
    linarith
  · rw [h₂ i, e.coord_label]
  · have := h₂ i
    have := e.coord_label x i
    rw [hi, p.compl_eq] at *
    rw [e.coord_compl] at *
    linarith

/-- At an interior point of a cube the halfspaces of value `1` are those of the cube. -/
theorem Cell.setOf_point_eq_one {x : CubeComplex.Cube n} (hx : CubeComplex.IsInterior x) :
    {a | (e.point x).toFun a = 1} = e.carrier := by
  show {a | e.coord x a = 1} = _
  rw [e.setOf_coord_eq_one x]
  refine Set.union_eq_left.2 ?_
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact absurd hi (hx i).2.ne
  · exact absurd hi (hx i).1.ne'

/-- Two interior points of cubes that give the same point are equal. -/
theorem Cell.point_injective {m : ℕ} {e : Cell o n} {e' : Cell o m} {x : CubeComplex.Cube n}
    {y : CubeComplex.Cube m} (hx : CubeComplex.IsInterior x) (hy : CubeComplex.IsInterior y)
    (h : e.point x = e'.point y) :
    (⟨n, e, x⟩ : Σ k, Cell o k × CubeComplex.Cube k) = ⟨m, e', y⟩ := by
  have hc : e.carrier = e'.carrier := by
    rw [← e.setOf_point_eq_one hx, ← e'.setOf_point_eq_one hy, h]
  obtain rfl : n = m := by rw [← e.card, hc, e'.card]
  obtain rfl : e = e' := Cell.ext hc
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun i => Subtype.ext ?_)))
  have := congrArg (fun p : Point o => p.toFun (e.label i : P)) h
  simpa [Cell.point, Cell.coord_label] using this

variable (p : Point o)

/-- The cube in whose interior a point lies. -/
noncomputable def Point.cell : Cell o (free o {a | p.toFun a = 1}).ncard :=
  ⟨_, p.isCube, rfl⟩

/-- The parameters of a point in its own cube. -/
noncomputable def Point.param : CubeComplex.Cube (free o {a | p.toFun a = 1}).ncard :=
  fun i => ⟨p.toFun (p.cell.label i), p.mem_Icc _⟩

/-- A point is the point of its cube with its parameters. -/
theorem Point.point_cell : p.cell.point p.param = p :=
  (p.cell.eq_point _ p (fun _ h => h) fun _ => rfl).symm

omit [IsPocset P] in
/-- A point lies in the interior of its cube. -/
theorem Point.isInterior_param : CubeComplex.IsInterior p.param := by
  intro i
  have h := (p.cell.label i).2
  refine ⟨lt_of_le_of_ne (p.mem_Icc _).1 fun e => h.2.2 ?_,
    lt_of_le_of_ne (p.mem_Icc _).2 fun e => h.2.1 e⟩
  show p.toFun _ = 1
  rw [p.compl_eq]
  simpa [Point.param] using e.symm

variable (o) in
/-- The dual complex carries the topology determined by its cubes. -/
noncomputable instance : TopologicalSpace (Point o) :=
  ⨆ q : Σ n, Cell o n, TopologicalSpace.coinduced q.2.point inferInstance

/-- Characteristic maps are continuous. -/
theorem Cell.continuous_point : Continuous e.point :=
  continuous_iff_coinduced_le.2
    (le_iSup_of_le (ι := Σ k, Cell o k) ⟨n, e⟩ le_rfl)

/-- A map out of the complex is continuous when it is on each cube. -/
theorem Point.continuous_iff_cells {Z : Type*} [TopologicalSpace Z] {f : Point o → Z} :
    Continuous f ↔ ∀ (k : ℕ) (c : Cell o k), Continuous fun x => f (c.point x) := by
  refine ⟨fun hf k c => hf.comp c.continuous_point, fun h => ?_⟩
  exact continuous_iSup_dom.2 fun q => continuous_coinduced_dom.2 (h q.1 q.2)

/-- The coordinates are continuous. -/
theorem Point.continuous_apply (a : P) : Continuous fun q : Point o => q.toFun a := by
  refine Point.continuous_iff_cells.2 fun k c => ?_
  show Continuous fun x => c.coord x a
  unfold Cell.coord
  split_ifs with h h' <;> fun_prop

/-- A map into the complex is continuous when its coordinates are and all its values agree with
the base orientation outside one finite set. -/
theorem Point.continuous_of_bounded {Z : Type*} [TopologicalSpace Z] {f : Z → Point o}
    (hf : ∀ a, Continuous fun z => (f z).toFun a) {D : Set P} (hD : D.Finite)
    (hfD : ∀ z a, a ∈ o.carrier → (f z).toFun a ≠ 1 → a ∈ D) : Continuous f := by
  let S : Set (Σ k, Cell o k) := {q | ∀ a ∈ o.carrier, a ∉ q.2.carrier → a ∈ D}
  have hinj : Set.InjOn (fun q : Σ k, Cell o k => q.2.carrier ∩ (D ∪ compl '' D)) S := by
    rintro ⟨k, c⟩ hc ⟨l, d⟩ hd (h : c.carrier ∩ _ = d.carrier ∩ _)
    have half : ∀ {c d : Σ k, Cell o k}, c ∈ S → d ∈ S →
        c.2.carrier ∩ (D ∪ compl '' D) ⊆ d.2.carrier → c.2.carrier ⊆ d.2.carrier := by
      intro c d hc hd hsub a ha
      by_cases hD' : a ∈ D ∪ compl '' D
      · exact hsub ⟨ha, hD'⟩
      rcases o.mem_or_compl_mem a with ho | ho
      · by_contra ha'
        exact hD' (Or.inl (hd a ho ha'))
      · exact absurd (Or.inr ⟨aᶜ, hc _ ho (c.2.isCube.compl_notMem ha), compl_compl' a⟩) hD'
    have heq : c.carrier = d.carrier := Set.Subset.antisymm
      (half hc hd (h ▸ Set.inter_subset_left)) (half hd hc (h.symm ▸ Set.inter_subset_left))
    obtain rfl : k = l := by rw [← c.card, heq, d.card]
    obtain rfl : c = d := Cell.ext heq
    rfl
  have hS : S.Finite := Set.Finite.of_finite_image
    ((hD.union (hD.image _)).finite_subsets.subset (by
      rintro _ ⟨q, -, rfl⟩
      exact Set.inter_subset_right)) hinj
  let K : Set (Point o) := ⋃ q ∈ S, Set.range q.2.point
  have hK : IsCompact K :=
    hS.isCompact_biUnion fun q _ => isCompact_range q.2.continuous_point
  have hfK : ∀ z, f z ∈ K := fun z =>
    Set.mem_biUnion (x := (⟨_, (f z).cell⟩ : Σ k, Cell o k)) (fun a ha h => hfD z a ha h)
      ⟨_, (f z).point_cell⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : Topology.IsClosedEmbedding fun q : K => (q : Point o).toFun :=
    Continuous.isClosedEmbedding
      (continuous_pi fun a => (Point.continuous_apply a).comp continuous_subtype_val)
      fun q r h => Subtype.ext (Point.ext h)
  exact continuous_subtype_val.comp
    (hemb.isInducing.continuous_iff.2 (continuous_pi hf) : Continuous fun z => (⟨f z, hfK z⟩ : K))

variable (o) in
/-- The complex dual to a pocset with a base orientation, when the dimension is bounded. -/
noncomputable def complex (hb : Bounded o) : CubeComplex (Point o) where
  cell := Cell o
  map c := ⟨c.point, c.continuous_point⟩
  exists_face := fun {k} c i b => by
    classical
    let a : P := if b then (c.label i : P) else (c.label i : P)ᶜ
    have ha : a ∉ c.carrier ∧ aᶜ ∉ c.carrier := by
      cases b
      · simp only [a, Bool.false_eq_true, if_false, compl_compl']
        exact ⟨(c.label i).2.2.2, (c.label i).2.2.1⟩
      · exact (c.label i).2.2
    have haσ : a = (c.label i : P) ∨ a = (c.label i : P)ᶜ := by
      cases b <;> simp [a]
    have hσ : IsCube o (c.carrier ∪ {a}) :=
      c.isCube.isCube_resolve (Set.finite_singleton a) (by rintro _ rfl; exact ha)
        (by rintro _ rfl (h : _ = _); exact compl_ne _ h)
    have hfree : free o (c.carrier ∪ {a}) = free o c.carrier \ {(c.label i : P)} := by
      ext x
      constructor
      · intro hx
        refine ⟨⟨hx.1, fun h => hx.2.1 (Or.inl h), fun h => hx.2.2 (Or.inl h)⟩, ?_⟩
        rintro (rfl : x = _)
        rcases haσ with h | h
        · exact hx.2.1 (Or.inr h.symm)
        · exact hx.2.2 (Or.inr h.symm)
      · rintro ⟨hx, hne⟩
        refine ⟨hx.1, ?_, ?_⟩ <;> rintro (h | (h : _ = _))
        · exact hx.2.1 h
        · rcases haσ with e | e
          · exact hne (h.trans e)
          · exact (o.isOrientation.mem_iff _).1 (c.label i).2.1 (e ▸ h ▸ hx.1)
        · exact hx.2.2 h
        · rcases haσ with e | e
          · exact (o.isOrientation.mem_iff _).1 hx.1 (by rw [h, e]; exact (c.label i).2.1)
          · exact hne (compl_injective' (h.trans e))
    have hcard : (free o (c.carrier ∪ {a})).ncard = k := by
      rw [hfree, Set.ncard_sdiff_singleton_of_mem (c.label i).2, c.card, Nat.add_sub_cancel]
    let d : Cell o k := ⟨_, hσ, hcard⟩
    have hmem : ∀ j, (d.label j : P) ∈ free o c.carrier \ {(c.label i : P)} := fun j =>
      hfree ▸ (d.label j).2
    have hex : ∀ j, ∃ l, c.label (i.succAbove l) = ⟨_, (hmem j).1⟩ := fun j => by
      have hne : c.label.symm ⟨_, (hmem j).1⟩ ≠ i := fun h => (hmem j).2 (by
        rw [← h]; simp)
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨l, by rw [hl, Equiv.apply_symm_apply]⟩
    choose f hf using hex
    have hinj : Function.Injective f := fun j j' h => d.label.injective (Subtype.ext (by
      have h₁ := congrArg (fun q : free o c.carrier => (q : P)) (hf j)
      rw [h, congrArg (fun q : free o c.carrier => (q : P)) (hf j')] at h₁
      exact h₁.symm))
    let π := Equiv.ofBijective f hinj.bijective_of_finite
    refine ⟨d, ⟨π, fun _ => false⟩, fun x => (c.eq_point _ _ ?_ ?_).symm⟩
    · exact fun q hq => d.coord_of_mem _ (Or.inl hq)
    · intro m
      show d.coord _ _ = _
      rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨l, rfl⟩
      · rw [CubeComplex.faceInclusion, Fin.insertNth_apply_same]
        cases b
        · have := d.coord_of_mem (CubeComplex.CubeIsometry.apply ⟨π, fun _ => false⟩ x)
            (Or.inr rfl : a ∈ d.carrier)
          simp only [a, Bool.false_eq_true, if_false, d.coord_compl] at this
          simp [CubeComplex.endPoint]
          linarith
        · simpa [CubeComplex.endPoint, a] using
            d.coord_of_mem (CubeComplex.CubeIsometry.apply ⟨π, fun _ => false⟩ x)
              (Or.inr rfl : a ∈ d.carrier)
      · obtain ⟨j, rfl⟩ := π.surjective l
        rw [CubeComplex.faceInclusion, Fin.insertNth_apply_succAbove,
          show (c.label (i.succAbove (π j)) : P) = (d.label j : P) from congrArg Subtype.val (hf j),
          d.coord_label]
        simp [CubeComplex.CubeIsometry.apply]
  existsUnique_interior q := by
    refine ⟨⟨_, q.cell, q.param⟩, ⟨q.isInterior_param, q.point_cell⟩, ?_⟩
    rintro ⟨k, c, x⟩ ⟨hx, hq⟩
    exact Cell.point_injective hx q.isInterior_param
      ((hq : c.point x = q).trans q.point_cell.symm)
  isClosed_of_preimage s hs :=
    isClosed_iSup_iff.2 fun q => isClosed_coinduced.2 (hs q.1 q.2)
  finiteDimensional := by
    obtain ⟨N, hN⟩ := hb
    exact ⟨N, fun k hk => ⟨fun c => absurd (hN _ c.isCube) (by rw [c.card]; omega)⟩⟩

end SurfaceSubgroups.Pocset
