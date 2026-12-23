import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.HoPullbackEnds

/-!
# Properties of the cells under closed cells

A closed cell of a multi-simplicial space `X`, relative to a map `u : U ⟶ X`, has its faces joined
by paths to cells in the image of `u`. So a property of the points of `X` that holds there, passes
along paths and the structure maps, and is decided by the faces, holds for the cell under every
closed cell.

## Main results

* `Supplements.IsFaceProperty k u P`: the property `P` is of this kind for the first `k`
  directions.
* `Supplements.IsFaceProperty.toCell`: the cells under closed cells have it.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace Supplements

/-- A property of the points in the levels of a multi-simplicial space `X` that passes along the
structure maps and along paths, holds on the image of `u : U ⟶ X`, and holds for a cell of
multi-index `(1, …, 1, K)`, with `k` entries `1`, as soon as it holds for its faces in the first
`k` directions. -/
structure IsFaceProperty (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (P : ∀ M : Fin (n + k) → SimplexCategory, (X.obj (op M)) _⦋0⦌ → Prop) : Prop where
  map {M M' : Fin (n + k) → SimplexCategory} (φ : M' ⟶ M) {x : (X.obj (op M)) _⦋0⦌} :
    P M x → P M' ((X.map φ.op).app (op ⦋0⦌) x)
  path {M : Fin (n + k) → SimplexCategory} {x y : (X.obj (op M)) _⦋0⦌} :
    SSet.π₀.mk x = SSet.π₀.mk y → P M x → P M y
  image (M : Fin (n + k) → SimplexCategory) (e : (U.obj (op M)) _⦋0⦌) :
    P M ((u.app (op M)).app (op ⦋0⦌) e)
  full (K : Fin n → SimplexCategory) (x : (X.obj (op (loopIndex k K))) _⦋0⦌) :
    (∀ (M : Fin (n + k) → SimplexCategory) (φ : M ⟶ loopIndex k K) (i : Fin (n + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        P M ((X.map φ.op).app (op ⦋0⦌) x)) → P (loopIndex k K) x

/-- The arrows with ends in `U` whose arrow has such a property. -/
theorem IsFaceProperty.arrows {k n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k + 1)} {u : U ⟶ X}
    {P : ∀ M : Fin (n + k + 1) → SimplexCategory, (X.obj (op M)) _⦋0⦌ → Prop}
    (h : IsFaceProperty (k + 1) u P) :
    IsFaceProperty k (relUnit u) fun M y =>
      P ((consFunctor (n + k)).obj (⦋1⦌, M)) ((hoPullback.fst _ _).app (op ⦋0⦌) y) := by
  have hnat : ∀ {M M' : Fin (n + k) → SimplexCategory} (φ : M' ⟶ M),
      (relHom u).map φ.op ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ (X.curry _⦋1⦌).map φ.op := fun φ =>
    hoPullback.map_fst _ _ _ (NatTrans.naturality _ _).symm (NatTrans.naturality _ _).symm
  have hfst : ∀ {M M' : Fin (n + k) → SimplexCategory} (φ : M' ⟶ M)
      (y : ((relHom u).obj (op M)) _⦋0⦌),
      (hoPullback.fst _ _).app (op ⦋0⦌) (((relHom u).map φ.op).app (op ⦋0⦌) y) =
        (((X.curry _⦋1⦌).map φ.op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) y)) :=
    fun φ y => congrArg (fun t => t.app (op ⦋0⦌) y) (hnat φ)
  constructor
  · intro M M' φ y hy
    exact (congrArg (P _) (hfst φ y)).mpr
      (h.map ((consFunctor (n + k)).map ((𝟙 ⦋1⦌, φ) : (⦋1⦌, M') ⟶ (⦋1⦌, M))) hy)
  · intro M x y hxy hx
    exact h.path (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hxy) hx
  · intro M e
    have hl : (relUnit u).app (op M) ≫ hoPullback.fst _ _ =
        ((curryMap u).app (op ⦋1⦌)).app (op M) :=
      hoPullback.lift_fst (congrArg (fun t => t.app (op M)) (ends_comp_tensorHom u)).symm
    exact (congrArg (P _) (congrArg (fun t => t.app (op ⦋0⦌) e) hl)).mpr
      (h.image ((consFunctor (n + k)).obj (⦋1⦌, M)) e)
  · intro K y hy
    have hπ := π₀_mk_app_fst_eq _ _ y
    have hend : ∀ j : Fin 2, P ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K))
        (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K))).app (op ⦋0⦌)
          ((hoPullback.fst _ _).app (op ⦋0⦌) y)) :=
      Fin.forall_fin_two.2
        ⟨h.path (congrArg (SSet.mapπ₀ (fst _ _)) hπ).symm (h.image _ _),
          h.path (congrArg (SSet.mapπ₀ (snd _ _)) hπ).symm (h.image _ _)⟩
    refine h.full K _ fun M φ i hi hφ => ?_
    have key : ∀ (M' : Fin (n + k + 1) → SimplexCategory) (d : M' ⟶ loopIndex (k + 1) K)
        (ψ : M ⟶ M'), φ = ψ ≫ d →
        P M' ((X.map d.op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) y)) →
          P M ((X.map φ.op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) y)) := by
      rintro M' d ψ rfl hd
      rw [op_comp, X.map_comp]
      exact h.map ψ hd
    induction i using Fin.cases with
    | zero =>
      refine key _ _ (fun a => Fin.cases
        (motive := fun a => M a ⟶ (consFunctor (n + k)).obj (⦋0⦌, loopIndex k K) a)
        ((M 0).const ⦋0⦌ 0) (fun j => φ j.succ) a) ?_ (hend ((φ 0).toOrderHom 0))
      funext a
      induction a using Fin.cases with
      | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => hφ x 0))
      | succ j => exact (Category.comp_id _).symm
    | succ j =>
      refine key _ ((consFunctor (n + k)).map
        ((𝟙 ⦋1⦌, fun a => φ a.succ) :
          ((⦋1⦌, fun a => M a.succ) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
            (⦋1⦌, loopIndex k K)))
        (fun a => Fin.cases
          (motive := fun a => M a ⟶ (consFunctor (n + k)).obj (⦋1⦌, fun a => M a.succ) a)
          (φ 0) (fun j => 𝟙 (M j.succ)) a) ?_ ?_
      · funext a
        induction a using Fin.cases with
        | zero => exact (Category.comp_id _).symm
        | succ j => exact (Category.id_comp _).symm
      · exact (congrArg (P _) (hfst (fun a => φ a.succ) y)).mp
          (hy _ (fun a => φ a.succ) j (Nat.lt_of_succ_lt_succ hi) hφ)

/-- The cell under a closed cell has every such property. -/
theorem IsFaceProperty.toCell : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    {u : U ⟶ X} {P : ∀ M : Fin (n + k) → SimplexCategory, (X.obj (op M)) _⦋0⦌ → Prop},
    IsFaceProperty k u P → ∀ (K : Fin n → SimplexCategory)
      (c : ((relLooping k u).obj (op K)) _⦋0⦌),
      P (loopIndex k K) ((relLooping.toCell k u K).app (op ⦋0⦌) c)
  | 0, _, _, _, _, _, h, K, _ => h.full K _ fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, _, _, _, _, _, h, K, c => h.arrows.toCell k K c

end Supplements
