import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.Data.Fintype.Powerset

/-!
# The span and the cospan of a square as horns

The subsets of `Fin 2` with at most one element form the span `{0} ⟵ ∅ ⟶ {1}`, and the nonempty
subsets form the cospan `{0} ⟶ {0, 1} ⟵ {1}`.  The nerve of the span is isomorphic to the horn
`Λ[2, 0]`, and so is the opposite of the nerve of the cospan.  These are the shapes of the
colimit clause of a strongly cocartesian square and of the limit clause of a cartesian square
(`SSet.IsStronglyCocartesianCube`, `SSet.IsCartesianCube`).

## Main results

* `SSet.SquareShape.hornIsoSpan`: `Λ[2, 0] ≅ N({0} ⟵ ∅ ⟶ {1})`, with its values on vertices.
* `SSet.SquareShape.hornIsoCospanOp`: `Λ[2, 0] ≅ N({0} ⟶ {0, 1} ⟵ {1})ᵒᵖ`, with its values on
  vertices.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace SquareShape

/-- The subsets of `Fin 2` with at most one element: the span `{0} ⟵ ∅ ⟶ {1}`. -/
abbrev spanSet : Set (ULift.{u} (Finset (Fin 2))) :=
  {U | U ≤ ⟨Finset.univ⟩ ∧ U.down.card ≤ 1}

/-- The nonempty subsets of `Fin 2`: the cospan `{0} ⟶ {0, 1} ⟵ {1}`. -/
abbrev cospanSet : Set (ULift.{u} (Finset (Fin 2))) :=
  {U | U.down.Nonempty}

/-- The numbering `∅ ↦ 0`, `{0} ↦ 1`, `{1} ↦ 2` of the span. -/
def spanRank (U : Finset (Fin 2)) : Fin 3 :=
  if 0 ∈ U then 1 else if 1 ∈ U then 2 else 0

/-- The inverse of the numbering of the span. -/
def spanInv (k : Fin 3) : Finset (Fin 2) :=
  if k = 1 then {0} else if k = 2 then {1} else ∅

/-- The numbering `{0, 1} ↦ 0`, `{0} ↦ 1`, `{1} ↦ 2` of the cospan. -/
def cospanRank (U : Finset (Fin 2)) : Fin 3 :=
  if 1 ∉ U then 1 else if 0 ∉ U then 2 else 0

/-- The inverse of the numbering of the cospan. -/
def cospanInv (k : Fin 3) : Finset (Fin 2) :=
  if k = 1 then {0} else if k = 2 then {1} else Finset.univ

theorem spanRank_mono : ∀ U V : Finset (Fin 2), U.card ≤ 1 → V.card ≤ 1 → U ⊆ V →
    spanRank U ≤ spanRank V := by decide

theorem spanRank_injOn : ∀ U V : Finset (Fin 2), U.card ≤ 1 → V.card ≤ 1 →
    spanRank U = spanRank V → U = V := by decide

theorem spanRank_not_subset : ∀ U V : Finset (Fin 2), U.card ≤ 1 → V.card ≤ 1 →
    spanRank U = 1 → spanRank V = 2 → ¬ U ⊆ V ∧ ¬ V ⊆ U := by decide

theorem card_spanInv : ∀ k : Fin 3, (spanInv k).card ≤ 1 := by decide

theorem spanRank_spanInv : ∀ k : Fin 3, spanRank (spanInv k) = k := by decide

theorem spanInv_subset : ∀ k l : Fin 3, k ≤ l → ¬ (k = 1 ∧ l = 2) →
    spanInv k ⊆ spanInv l := by decide

theorem cospanRank_anti : ∀ U V : Finset (Fin 2), U.Nonempty → V.Nonempty → U ⊆ V →
    cospanRank V ≤ cospanRank U := by decide

theorem cospanRank_injOn : ∀ U V : Finset (Fin 2), U.Nonempty → V.Nonempty →
    cospanRank U = cospanRank V → U = V := by decide

theorem cospanRank_not_subset : ∀ U V : Finset (Fin 2), U.Nonempty → V.Nonempty →
    cospanRank U = 1 → cospanRank V = 2 → ¬ U ⊆ V ∧ ¬ V ⊆ U := by decide

theorem nonempty_cospanInv : ∀ k : Fin 3, (cospanInv k).Nonempty := by decide

theorem cospanRank_cospanInv : ∀ k : Fin 3, cospanRank (cospanInv k) = k := by decide

theorem cospanInv_subset : ∀ k l : Fin 3, k ≤ l → ¬ (k = 1 ∧ l = 2) →
    cospanInv l ⊆ cospanInv k := by decide

/-- A monotone map to `Fin 3` whose values, with `0`, do not exhaust `Fin 3` does not take the
value `1` before the value `2`. -/
theorem not_one_and_two {m : ℕ} (g : Fin (m + 1) →o Fin 3)
    (hg : Set.range g ∪ {0} ≠ Set.univ) (i j : Fin (m + 1)) : ¬ (g i = 1 ∧ g j = 2) := by
  rintro ⟨hi, hj⟩
  refine hg (Set.eq_univ_iff_forall.2 fun k => ?_)
  fin_cases k
  · exact Or.inr rfl
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inl ⟨j, hj⟩

/-- A morphism between two subsets, in a set of subsets ordered by inclusion, is an
inclusion. -/
theorem subset_of_hom {A : Set (ULift.{u} (Finset (Fin 2)))} {a b : A} (h : a ⟶ b) :
    a.1.down ⊆ b.1.down :=
  (leOfHom h : a ≤ b)

/-- The map from the nerve of the span to the standard `2`-simplex given by the numbering. -/
def spanMap : nerve spanSet.{u} ⟶ (Δ[2] : SSet.{u}) where
  app n := ↾fun s : ComposableArrows spanSet.{u} n.unop.len => stdSimplex.objMk
    ⟨fun i => spanRank (s.obj i).1.down, fun i j hij =>
      spanRank_mono _ _ (s.obj i).2.2 (s.obj j).2.2 (subset_of_hom (s.map (homOfLE hij)))⟩
  naturality _ _ _ := rfl

instance : Mono spanMap.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro s s' h
  refine nerve.ext_of_isThin (funext fun i => Subtype.ext (ULift.ext _ _
    (spanRank_injOn _ _ (s.obj i).2.2 (s'.obj i).2.2 ?_)))
  exact congrArg (fun x : (Δ[2] : SSet.{u}).obj n => stdSimplex.asOrderHom x i) h

/-- The nerve of the span fills exactly the horn `Λ[2, 0]` of the standard `2`-simplex. -/
theorem range_spanMap : Subcomplex.range spanMap.{u} = horn 2 0 := by
  ext n x
  constructor
  · rintro ⟨s, rfl⟩
    rw [mem_horn_iff]
    intro h
    obtain ⟨i, hi⟩ := ((Set.eq_univ_iff_forall.1 h) 1).resolve_right (by decide)
    obtain ⟨j, hj⟩ := ((Set.eq_univ_iff_forall.1 h) 2).resolve_right (by decide)
    have hs := spanRank_not_subset _ _ (s.obj i).2.2 (s.obj j).2.2 hi hj
    rcases le_total i j with hij | hij
    · exact hs.1 (subset_of_hom (s.map (homOfLE hij)))
    · exact hs.2 (subset_of_hom (s.map (homOfLE hij)))
  · intro hx
    rw [mem_horn_iff] at hx
    refine ⟨Monotone.functor (f := fun i => (⟨⟨spanInv (stdSimplex.asOrderHom x i)⟩,
      Finset.subset_univ _, card_spanInv _⟩ : spanSet.{u})) fun i j hij =>
        spanInv_subset _ _ ((stdSimplex.asOrderHom x).monotone hij)
          (not_one_and_two _ hx i j), ?_⟩
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => spanRank_spanInv _)))

/-- The horn `Λ[2, 0]` is the nerve of the span `{0} ⟵ ∅ ⟶ {1}`. -/
noncomputable def hornIsoSpan : (Λ[2, 0] : SSet.{u}) ≅ nerve spanSet.{u} :=
  (asIso (Subcomplex.toRange spanMap.{u}) ≪≫ Subcomplex.eqToIso range_spanMap).symm

/-- The isomorphism `Λ[2, 0] ≅ N({0} ⟵ ∅ ⟶ {1})` sends the vertices `0`, `1`, `2` of the horn to
`∅`, `{0}`, `{1}`. -/
theorem hornIsoSpan_hom_app_const (k : Fin 3) :
    hornIsoSpan.{u}.hom.app (op ⦋0⦌) (horn.const 0 0 k _) =
      nerveEquiv.symm (⟨⟨spanInv k⟩, Finset.subset_univ _, card_spanInv k⟩ : spanSet.{u}) := by
  have h : hornIsoSpan.{u}.inv.app (op ⦋0⦌) (nerveEquiv.symm
      (⟨⟨spanInv k⟩, Finset.subset_univ _, card_spanInv k⟩ : spanSet.{u})) =
      horn.const 0 0 k _ :=
    Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => spanRank_spanInv k))))
  rw [← h]
  exact congrArg (fun φ : nerve spanSet.{u} ⟶ nerve spanSet.{u} =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm ⟨⟨spanInv k⟩, Finset.subset_univ _, card_spanInv k⟩))
    hornIsoSpan.inv_hom_id

/-- The map from the opposite of the nerve of the cospan to the standard `2`-simplex given by
the numbering. -/
def cospanOpMap : (nerve cospanSet.{u}).op ⟶ (Δ[2] : SSet.{u}) where
  app n := ↾fun s : (nerve cospanSet.{u}).op.obj n => stdSimplex.objMk
    ⟨fun i => cospanRank ((opObjEquiv s).obj i.rev).1.down, fun i j hij =>
      cospanRank_anti _ _ ((opObjEquiv s).obj j.rev).2 ((opObjEquiv s).obj i.rev).2
        (subset_of_hom ((opObjEquiv s).map (homOfLE (Fin.rev_le_rev.2 hij))))⟩
  naturality n m f := by
    ext s
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_)))
    exact congrArg (fun t => cospanRank ((opObjEquiv s).obj (f.unop.toOrderHom t).rev).1.down)
      (Fin.rev_rev i)

instance : Mono cospanOpMap.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro s s' h
  refine opObjEquiv.injective (nerve.ext_of_isThin (funext fun i => Subtype.ext (ULift.ext _ _
    (cospanRank_injOn _ _ ((opObjEquiv s).obj i).2 ((opObjEquiv s').obj i).2 ?_))))
  obtain ⟨j, rfl⟩ : ∃ j : Fin (n.unop.len + 1), j.rev = i := ⟨i.rev, Fin.rev_rev i⟩
  exact congrArg (fun x : (Δ[2] : SSet.{u}).obj n => stdSimplex.asOrderHom x j) h

/-- The opposite of the nerve of the cospan fills exactly the horn `Λ[2, 0]` of the standard
`2`-simplex. -/
theorem range_cospanOpMap : Subcomplex.range cospanOpMap.{u} = horn 2 0 := by
  ext n x
  constructor
  · rintro ⟨s, rfl⟩
    rw [mem_horn_iff]
    intro h
    obtain ⟨i, hi⟩ := ((Set.eq_univ_iff_forall.1 h) 1).resolve_right (by decide)
    obtain ⟨j, hj⟩ := ((Set.eq_univ_iff_forall.1 h) 2).resolve_right (by decide)
    have hs := cospanRank_not_subset _ _ ((opObjEquiv s).obj i.rev).2
      ((opObjEquiv s).obj j.rev).2 hi hj
    rcases le_total i j with hij | hij
    · exact hs.2 (subset_of_hom ((opObjEquiv s).map (homOfLE (Fin.rev_le_rev.2 hij))))
    · exact hs.1 (subset_of_hom ((opObjEquiv s).map (homOfLE (Fin.rev_le_rev.2 hij))))
  · intro hx
    rw [mem_horn_iff] at hx
    refine ⟨opObjEquiv.symm (Monotone.functor (f := fun i =>
      (⟨⟨cospanInv (stdSimplex.asOrderHom x i.rev)⟩, nonempty_cospanInv _⟩ : cospanSet.{u}))
        fun i j hij => cospanInv_subset _ _
          ((stdSimplex.asOrderHom x).monotone (Fin.rev_le_rev.2 hij))
          (not_one_and_two _ hx j.rev i.rev)), ?_⟩
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => (cospanRank_cospanInv _).trans
        (congrArg (stdSimplex.asOrderHom x) (Fin.rev_rev i)))))

/-- The horn `Λ[2, 0]` is the opposite of the nerve of the cospan `{0} ⟶ {0, 1} ⟵ {1}`. -/
noncomputable def hornIsoCospanOp : (Λ[2, 0] : SSet.{u}) ≅ (nerve cospanSet.{u}).op :=
  (asIso (Subcomplex.toRange cospanOpMap.{u}) ≪≫ Subcomplex.eqToIso range_cospanOpMap).symm

/-- The isomorphism `Λ[2, 0] ≅ N({0} ⟶ {0, 1} ⟵ {1})ᵒᵖ` sends the vertices `0`, `1`, `2` of the
horn to `{0, 1}`, `{0}`, `{1}`. -/
theorem hornIsoCospanOp_hom_app_const (k : Fin 3) :
    hornIsoCospanOp.{u}.hom.app (op ⦋0⦌) (horn.const 0 0 k _) =
      opObjEquiv.symm (nerveEquiv.symm
        (⟨⟨cospanInv k⟩, nonempty_cospanInv k⟩ : cospanSet.{u})) := by
  have h : hornIsoCospanOp.{u}.inv.app (op ⦋0⦌) (opObjEquiv.symm (nerveEquiv.symm
      (⟨⟨cospanInv k⟩, nonempty_cospanInv k⟩ : cospanSet.{u}))) = horn.const 0 0 k _ :=
    Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => cospanRank_cospanInv k))))
  rw [← h]
  exact congrArg (fun φ : (nerve cospanSet.{u}).op ⟶ (nerve cospanSet.{u}).op =>
    φ.app (op ⦋0⦌) (opObjEquiv.symm (nerveEquiv.symm ⟨⟨cospanInv k⟩, nonempty_cospanInv k⟩)))
    hornIsoCospanOp.inv_hom_id

end SquareShape

end SSet
