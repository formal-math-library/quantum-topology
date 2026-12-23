import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilySegal
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFibres

/-!
# The structure maps of a triangle of algebras

A composite algebra of the shape `([1], …, [1], [2])` has two cells, and its restrictions to the
short sides belong to one cell each.  The structure map that belongs to the long side multiplies
both.

## Main results

* `Supplements.exists_perm_structureEdge`: the short sides.
* `Supplements.proj_structureEdge_long`: the long side.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

/-- A map that keeps one of two points is a projection. -/
theorem mk₁_eq_rho {a b : FinPtd.{u}} (ha : a.card = 2) (hb : b.card = 1) (f : a ⟶ b) (i : Fin 2)
    (hf : ∀ j : Fin a.card, f j ≠ none ↔ (j : ℕ) = i) :
    (ComposableArrows.mk₁ f : NFin.{u} _⦋1⦌) = (NFin.rho 2 i).edge := by
  obtain rfl : a = FinPtd.of 2 := congrArg ULift.up ha
  obtain rfl : b = FinPtd.of 1 := congrArg ULift.up hb
  refine congrArg ComposableArrows.mk₁ (funext fun j => ?_)
  change f j = if j = i then some (0 : Fin 1) else none
  split_ifs with h
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((hf j).2 (congrArg Fin.val h))
    exact hy.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · exact not_not.1 fun h' => h (Fin.ext ((hf j).1 h'))

/-- A map that keeps both of two points is the multiplication. -/
theorem mk₁_eq_fold_two {a b : FinPtd.{u}} (ha : a.card = 2) (hb : b.card = 1) (f : a ⟶ b)
    (hf : ∀ j : Fin a.card, f j ≠ none) :
    (ComposableArrows.mk₁ f : NFin.{u} _⦋1⦌) = (NFin.fold 2).edge := by
  obtain rfl : a = FinPtd.of 2 := congrArg ULift.up ha
  obtain rfl : b = FinPtd.of 1 := congrArg ULift.up hb
  refine congrArg ComposableArrows.mk₁ (funext fun j => ?_)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hf j)
  exact hy.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The two maps of an inert partition of two points are the projections, in some order. -/
theorem IsInertPartition.exists_perm {a : FinPtd.{u}} {b : Fin 2 → FinPtd.{u}} {α : ∀ i, a ⟶ b i}
    (h : IsInertPartition α) (ha : a.card = 2) (hb : ∀ i, (b i).card = 1) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ j,
      (ComposableArrows.mk₁ (α (σ j)) : NFin.{u} _⦋1⦌) = (NFin.rho 2 j).edge := by
  choose s hs hu using fun j : Fin 2 => h.existsUnique (j.cast ha.symm)
  have key : ∀ (i : Fin 2) (x y : Fin a.card), α i x ≠ none → α i y ≠ none → x = y := by
    intro i x y hx hy
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 hy
    have : Subsingleton (Fin (b i).card) := by
      rw [hb i]
      infer_instance
    obtain rfl : x' = y' := Subsingleton.elim _ _
    exact (h.isInert i x').unique hx' hy'
  have hinj : Function.Injective s := fun j j' e => by
    have := key (s j) _ _ (hs j) (e ▸ hs j')
    exact Fin.cast_injective _ this
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), fun j =>
    mk₁_eq_rho ha (hb _) _ j fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg Fin.val (key (s j) _ _ hx (hs j))
  · obtain rfl : x = j.cast ha.symm := Fin.ext hx
    exact hs j

/-- The shapes `([1], …, [1], [k])` change in one direction only. -/
theorem lastShape_eq_sliceFunctor {n : ℕ} (hn : 1 ≤ n) :
    lastShape n = HigherCat.sliceFunctor ⟨n - 1, by omega⟩ fun _ => ⦋1⦌ := by
  refine congrArg Functor.pi' (funext fun i => ?_)
  by_cases h : (i : ℕ) + 1 < n
  · exact (if_pos h).trans (if_neg fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega).symm
  · exact (if_neg h).trans (if_pos (Fin.ext (by
      have := i.2
      simp only
      omega))).symm

variable {n : ℕ} (hn : 1 ≤ n)

include hn

/-- A shape `([1], …, [1], [k])` has `k` cells. -/
theorem numCells_lastShape (k : ℕ) : DeltaN.numCells ((lastShape n).obj ⦋k⦌) = k := by
  have h : ∀ i : Fin n, ((lastShape n).obj ⦋k⦌ i).len = if i = ⟨n - 1, by omega⟩ then k else 1 := by
    intro i
    rw [lastShape_eq_sliceFunctor hn]
    exact sliceFunctor_len _ _ _ i
  exact (Finset.prod_congr rfl fun i _ => h i).trans (Finset.prod_ite_eq' _ _ _ |>.trans (if_pos
    (Finset.mem_univ _)))

/-- The two short sides of a triangle divide its cells. -/
theorem isInertPartition_sides :
    (∀ j, DeltaN.IsInert ((DeltaN.lift.{u} n).map ((lastShape n).map (intervalPart 1 1 j)))) ∧
      IsInertPartition fun j : Fin 2 =>
        cellsMap.{u} (k := (1 : ℕ)) (𝟙 _) ((lastShape n).map (intervalPart 1 1 j)) := by
  have key (G : SimplexCategory ⥤ (Fin n → SimplexCategory)) (d : Fin n)
      (K : Fin n → SimplexCategory) (hG : G = HigherCat.sliceFunctor d K) :
      (∀ j, DeltaN.IsInert ((DeltaN.lift.{u} n).map (G.map (intervalPart 1 1 j)))) ∧
        IsInertPartition fun j : Fin 2 =>
          cellsMap.{u} (k := (1 : ℕ)) (𝟙 _) (G.map (intervalPart 1 1 j)) := by
    subst hG
    exact ⟨fun j => isInert_intervalPart d K 1 1 j, isInertPartition_intervalPart _ d K 1 1⟩
  exact key _ _ _ (lastShape_eq_sliceFunctor hn)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  (t : (composite q (1 : ℕ) ((lastShape n).obj ⦋2⦌)) _⦋0⦌)

omit hn in
/-- The structure map of a map of shapes lies over its map of cells. -/
theorem proj_structureEdge {k : SegalGamma} {I I' : Fin n → SimplexCategory} (g : I' ⟶ I)
    (t : (composite q k I) _⦋0⦌) : q.app _ (structureEdge g t).edge =
      ComposableArrows.mk₁ (cellsMap.{u} (𝟙 k) g) :=
  (congrArg (fun φ => φ.app (op ⦋1⦌) ((placeEdge k g).edge, (composite q k I).σ 0 t))
    (algFamily_comp_base (𝟙 (composite q k I)))).trans
      (partStar_comp_ray (fun _ : Fin 1 => 𝟙 k) (fun _ => g) 0)

omit hn in
/-- The structure maps of parts of a shape are coCartesian. -/
theorem isCoCartesianEdge_structureEdge (hq : IsCoCartesianFibration q) {k : SegalGamma}
    {I I' : Fin n → SimplexCategory} (g : I' ⟶ I)
    (hg : DeltaN.IsInert ((DeltaN.lift.{u} n).map g)) (t : (composite q k I) _⦋0⦌) :
    IsCoCartesianEdge q (structureEdge g t).edge :=
  isCoCartesianEdge_algFamily_partStar (f := fun _ : Fin 1 => 𝟙 k) (g := fun _ => g) hq
    (fun _ => hg) (Star.rayEdge 0).edge t

/-- The number of cells of one algebra of the shape `([1], …, [1], [k])`. -/
theorem card_smash_lastShape (k : ℕ) : (FinPtd.smash.obj (FinPtd.ofGamma.{u}.obj (1 : ℕ),
    (DeltaN.cut.{u} n).obj (op (DeltaN.of ((lastShape n).obj ⦋k⦌))))).card = k :=
  (one_mul _).trans (numCells_lastShape hn k)

/-- **The short sides of a triangle**: their structure maps are coCartesian over the projections, in
some order. -/
theorem exists_perm_structureEdge (hq : IsCoCartesianFibration q) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ j,
      q.app _ (structureEdge ((lastShape n).map (intervalPart 1 1 (σ j))) t).edge =
          (NFin.rho 2 j).edge ∧ IsCoCartesianEdge q
            (structureEdge ((lastShape n).map (intervalPart 1 1 (σ j))) t).edge := by
  obtain ⟨hi, hp⟩ := isInertPartition_sides.{u} hn
  obtain ⟨σ, hσ⟩ := hp.exists_perm (card_smash_lastShape.{u} hn 2) fun i => by
    fin_cases i <;> exact card_smash_lastShape.{u} hn 1
  exact ⟨σ, fun j => ⟨(proj_structureEdge _ t).trans (hσ j),
    isCoCartesianEdge_structureEdge hq _ (hi _) t⟩⟩

omit hn in
/-- The long side of a triangle has its first and last vertices. -/
theorem isActiveMap_long (i : Fin n) :
    IsActiveMap ((lastShape n).map (SimplexCategory.δ (1 : Fin 3)) i) := by
  have key (G : SimplexCategory ⥤ SimplexCategory)
      (hG : G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌) :
      IsActiveMap (G.map (SimplexCategory.δ (1 : Fin 3))) := by
    obtain rfl | rfl := hG
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  exact key _ (lastShape_comp_eval i)

/-- **The long side of a triangle**: its structure map lies over the multiplication. -/
theorem proj_structureEdge_long :
    q.app _ (structureEdge ((lastShape n).map (SimplexCategory.δ (1 : Fin 3))) t).edge =
      (NFin.fold 2).edge := by
  refine (proj_structureEdge _ t).trans
    (mk₁_eq_fold_two (card_smash_lastShape.{u} hn 2) (card_smash_lastShape.{u} hn 1) _ fun j => ?_)
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv ((lastShape n).obj ⦋2⦌)).surjective y
  refine (smash_map_ne_none_iff _ x _).2 ⟨(congrFun (FinPtd.ofGamma.{u}.map_id _) x).trans_ne
    (Option.some_ne_none x), (cut_map_ne_none_iff _ c).2 fun i => ?_⟩
  obtain ⟨h₀, h₁⟩ := isActiveMap_long i
  exact ⟨(congrArg Fin.val h₀).trans_le (Nat.zero_le _),
    (c i).2.trans_eq (congrArg Fin.val h₁).symm⟩

end Supplements

end
