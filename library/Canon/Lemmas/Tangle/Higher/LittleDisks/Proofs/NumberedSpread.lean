import Canon.Lemmas.Tangle.Higher.Proofs.DistinctColours
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Restriction

/-!
# Numbered points in the cells of a multi-index

Points with distinct colours in `Fin p` are numbered points: some of the numbers have a curve and a
cell.  Over the extended simplices such families form a simplicial set, whose restriction to the
standard simplices is a trivial fibration onto the configurations with distinct colours.

## Main definitions

* `HigherTangle.NumberedSpread p K l`, `HigherTangle.numberedSpread p K`: the numbered points.
* `HigherTangle.numberedRestrict p K`: their restriction to the standard simplices.

## Main results

* `HigherTangle.isWeakEquivalence_numberedRestrict`.
-/

open CategoryTheory Limits Opposite Simplicial InfinityCat HigherBord
open TangleGeneral.DimensionZero

noncomputable section

namespace HigherTangle

variable {m l l' p : ℕ} {K : Fin m → SimplexCategory}

/-- Some of `p` points with cells of `K`, moving smoothly over the extended `l`-simplex: they never
meet, and their cells order the coordinates. -/
@[ext]
structure NumberedSpread (p : ℕ) (K : Fin m → SimplexCategory) (l : ℕ) where
  /-- The curve and the cell of a point; `none` for a point which is not present. -/
  part : Fin p → Option (ExtCurve m l × DeltaN.Cell K)
  /-- Different points never meet. -/
  ne : ∀ i i' x x', part i = some x → part i' = some x' → i ≠ i' →
    ∀ s, x.1.toFun s ≠ x'.1.toFun s
  /-- Cells order the coordinates. -/
  lt : ∀ i i' x x', part i = some x → part i' = some x' → ∀ j, x.2 j < x'.2 j →
    ∀ s, x.1.toFun s j < x'.1.toFun s j

namespace NumberedSpread

/-- The numbered points pulled back along a map of vertex sets. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : NumberedSpread p K l) :
    NumberedSpread p K l' where
  part i := (σ.part i).map fun x => (x.1.spatial f, x.2)
  ne i i' y y' h h' hne s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    exact σ.ne i i' x x' hx hx' hne _
  lt i i' y y' h h' j hj s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    exact σ.lt i i' x x' hx hx' j hj _

/-- Two points in one place are one. -/
theorem eq_of_toFun_eq (σ : NumberedSpread p K l) {i i' : Fin p}
    {x x' : ExtCurve m l × DeltaN.Cell K} (h : σ.part i = some x) (h' : σ.part i' = some x')
    {s : ExtSimplex l} (e : x.1.toFun s = x'.1.toFun s) : i = i' ∧ x = x' := by
  obtain rfl : i = i' := by_contra fun hne => σ.ne i i' x x' h h' hne s e
  exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

open Classical in
/-- The curves coloured by their numbers. -/
def toColoured (σ : NumberedSpread p K l) : ColouredSpread (Fin p) K l where
  points := Finset.univ.biUnion fun i =>
    ((σ.part i).map fun x => (ContinuousMap.const (ExtSimplex l) i, x)).toFinset
  eq_of_toFun_eq a ha b hb s h := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def,
      Option.map_eq_some_iff] at ha hb
    obtain ⟨i, x, hx, rfl⟩ := ha
    obtain ⟨i', x', hx', rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := σ.eq_of_toFun_eq hx hx' h
    rfl
  lt_of_cell_lt a ha b hb j h s := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def,
      Option.map_eq_some_iff] at ha hb
    obtain ⟨i, x, hx, rfl⟩ := ha
    obtain ⟨i', x', hx', rfl⟩ := hb
    exact σ.lt i i' x x' hx hx' j h s

/-- The curves coloured by their numbers are the curves of the points. -/
theorem mem_toColoured {σ : NumberedSpread p K l}
    {a : C(ExtSimplex l, Fin p) × (ExtCurve m l × DeltaN.Cell K)} :
    a ∈ σ.toColoured.points ↔ ∃ i, σ.part i = some a.2 ∧ a.1 = .const _ i := by
  classical
  simp only [toColoured, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨i, hx, rfl⟩
  · rintro ⟨i, hx, e⟩
    exact ⟨i, a.2, hx, Prod.ext e.symm rfl⟩

/-- A constant colour on a curve of the configuration is its number. -/
theorem mk_mem_toColoured {σ : NumberedSpread p K l} {i : Fin p}
    {x : ExtCurve m l × DeltaN.Cell K} :
    (.const _ i, x) ∈ σ.toColoured.points ↔ σ.part i = some x := by
  rw [mem_toColoured]
  constructor
  · rintro ⟨i', h, e⟩
    rw [show i = i' from congrArg (fun u : C(ExtSimplex l, Fin p) => u (ExtSimplex.vertex 0)) e]
    exact h
  · exact fun h => ⟨i, h, rfl⟩

/-- Points are determined by their curves with colours. -/
theorem toColoured_injective :
    Function.Injective (toColoured : NumberedSpread p K l → ColouredSpread (Fin p) K l) :=
  fun σ τ h => NumberedSpread.ext (funext fun i => Option.ext fun x => by
    rw [← mk_mem_toColoured, h, mk_mem_toColoured])

/-- Colouring the curves commutes with pullbacks. -/
theorem toColoured_spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : NumberedSpread p K l) :
    (σ.spatial f).toColoured = σ.toColoured.spatial f := by
  refine ColouredSpread.ext (Finset.ext fun a => ?_)
  rw [mem_toColoured, ColouredSpread.mem_spatial]
  constructor
  · rintro ⟨i, h, e⟩
    obtain ⟨x, hx, hxa⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(.const _ i, x), mk_mem_toColoured.2 hx, Prod.ext e.symm hxa⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, h, e⟩ := mem_toColoured.1 hb
    refine ⟨i, Option.map_eq_some_iff.2 ⟨b.2, h, rfl⟩, ?_⟩
    rw [e]
    rfl

/-- The numbers of the curves are distinct colours. -/
theorem isRainbow_toColoured (σ : NumberedSpread p K l) : σ.toColoured.restrict.IsRainbow := by
  intro a₁ h₁ b₁ h₂ t e
  obtain ⟨a, ha, rfl⟩ := ColouredSpread.mem_restrict.1 h₁
  obtain ⟨b, hb, rfl⟩ := ColouredSpread.mem_restrict.1 h₂
  obtain ⟨i, h, hi⟩ := mem_toColoured.1 ha
  obtain ⟨i', h', hi'⟩ := mem_toColoured.1 hb
  have e' : a.1 (ExtCurve.extPoint t) = b.1 (ExtCurve.extPoint t) := e
  rw [hi, hi'] at e'
  obtain rfl : i = i' := e'
  rw [Prod.ext (hi.trans hi'.symm) (Option.some.inj (h.symm.trans h'))]

/-- Curves with distinct colours in `Fin p` are numbered points. -/
theorem exists_toColoured_eq {ρ : ColouredSpread (Fin p) K l} (hρ : ρ.restrict.IsRainbow) :
    ∃ σ : NumberedSpread p K l, σ.toColoured = ρ := by
  classical
  have := ExtSimplex.pathConnectedSpace l
  have hc : ∀ u : C(ExtSimplex l, Fin p), u = .const _ (u (ExtSimplex.vertex 0)) := fun u =>
    ContinuousMap.ext fun s => PreconnectedSpace.constant inferInstance u.continuous
  have hu : ∀ (i : Fin p) x x', (.const _ i, x) ∈ ρ.points → (.const _ i, x') ∈ ρ.points →
      x = x' := fun i x x' h h' => by
    have e := hρ _ (ColouredSpread.mem_restrict.2 ⟨_, h, rfl⟩) _
      (ColouredSpread.mem_restrict.2 ⟨_, h', rfl⟩) (stdSimplex.vertex 0) rfl
    refine congrArg Prod.snd (ρ.eq_of_toFun_eq _ h _ h'
      (ExtCurve.extPoint (stdSimplex.vertex 0)) ?_)
    exact congrArg (fun z : C(_, Fin p) × (Curve m l × DeltaN.Cell K) =>
      z.2.1.toFun (stdSimplex.vertex 0)) e
  let part : Fin p → Option (ExtCurve m l × DeltaN.Cell K) := fun i =>
    if h : ∃ x, (.const _ i, x) ∈ ρ.points then some h.choose else none
  have hp : ∀ i x, part i = some x ↔ (.const _ i, x) ∈ ρ.points := fun i x => by
    by_cases h : ∃ x, (.const _ i, x) ∈ ρ.points
    · simp only [part, dif_pos h, Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun hx => hu i _ _ h.choose_spec hx⟩
    · simp only [part, dif_neg h, reduceCtorEq, false_iff]
      exact fun hx => h ⟨x, hx⟩
  refine ⟨⟨part, fun i i' x x' h h' hne s e => hne ?_, fun i i' x x' h h' j hj s => ?_⟩,
    ColouredSpread.ext (Finset.ext fun a => ?_)⟩
  · exact congrArg (fun z : C(ExtSimplex l, Fin p) × (ExtCurve m l × DeltaN.Cell K) =>
      z.1 (ExtSimplex.vertex 0)) (ρ.eq_of_toFun_eq _ ((hp i x).1 h) _ ((hp i' x').1 h') s e)
  · exact ρ.lt_of_cell_lt _ ((hp i x).1 h) _ ((hp i' x').1 h') j hj s
  · rw [mem_toColoured]
    constructor
    · rintro ⟨i, h, e⟩
      rw [← Prod.mk.eta (p := a), e]
      exact (hp i a.2).1 h
    · intro h
      refine ⟨a.1 (ExtSimplex.vertex 0), (hp _ _).2 ?_, hc a.1⟩
      rw [← hc a.1]
      exact h

end NumberedSpread

variable (p K)

/-- The simplicial set of numbered points of a multi-index. -/
def numberedSpread : SSet.{0} where
  obj L := NumberedSpread p K L.unop.len
  map f := TypeCat.ofHom (NumberedSpread.spatial f.unop.toOrderHom)
  map_id L := by
    ext σ : 3
    exact NumberedSpread.toColoured_injective
      ((NumberedSpread.toColoured_spatial _ σ).trans (ColouredSpread.spatial_id _))
  map_comp f g := by
    ext σ : 3
    refine NumberedSpread.toColoured_injective ?_
    refine (NumberedSpread.toColoured_spatial _ σ).trans ((ColouredSpread.spatial_comp
      g.unop.toOrderHom f.unop.toOrderHom _).trans ?_)
    rw [← NumberedSpread.toColoured_spatial]
    exact (NumberedSpread.toColoured_spatial _ _).symm

/-- The numbered points as coloured curves. -/
def numberedColoured : numberedSpread p K ⟶ colouredSpread (Fin p) K where
  app L := TypeCat.ofHom fun σ => σ.toColoured
  naturality L L' f := by
    ext σ : 3
    exact NumberedSpread.toColoured_spatial f.unop.toOrderHom σ

/-- Restriction of numbered points to the standard simplices: configurations with distinct
colours. -/
def numberedRestrict : numberedSpread p K ⟶ (rainbow (Fin p) m).toDiagram.obj (op K) where
  app L := TypeCat.ofHom fun σ => ⟨σ.toColoured.restrict, σ.isRainbow_toColoured⟩
  naturality L L' f := by
    ext σ : 3
    refine Subtype.ext ?_
    exact (congrArg ColouredSpread.restrict
      (NumberedSpread.toColoured_spatial f.unop.toOrderHom σ)).trans
        (ColouredSpread.restrict_spatial f.unop.toOrderHom σ.toColoured)

/-- Numbered points are the coloured curves whose restriction has distinct colours. -/
theorem isPullback_numberedRestrict : IsPullback (numberedColoured p K) (numberedRestrict p K)
    (colouredRestrict (Fin p) K) ((rainbow (Fin p) m).ι.app (op K)) := by
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun σ τ h => NumberedSpread.toColoured_injective h.1, fun ρ τ h => ?_⟩
  obtain ⟨σ, rfl⟩ := NumberedSpread.exists_toColoured_eq (ρ := ρ)
    (show (ColouredSpread.restrict ρ).IsRainbow from
      (show ColouredSpread.restrict ρ = τ.1 from h) ▸ τ.2)
  exact ⟨σ, rfl, Subtype.ext h⟩

/-- **Restriction of numbered points to the standard simplices** is a weak equivalence. -/
theorem isWeakEquivalence_numberedRestrict :
    HigherCat.IsWeakEquivalence (numberedRestrict p K) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (colouredRestrict (Fin p) K) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_colouredRestrict K n
  exact CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
    (MorphismProperty.of_isPullback (isPullback_numberedRestrict p K) h) i
      (MorphismProperty.monomorphisms.infer_property i)

end HigherTangle
