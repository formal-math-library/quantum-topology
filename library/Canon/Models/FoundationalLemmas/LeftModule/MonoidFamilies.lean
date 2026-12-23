import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaCut
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Intervals

/-!
# A monoid as an algebra in the types with the cartesian product

Over the nerve of the opposite of the simplex category, the pullback of the finite families of
types with the cartesian product along the cut functor is a monoidal infinity-category whose
tensor product is the product of types.  A monoid `M`, which need not be commutative, gives an
algebra in it: the family at `[n]` is `(M, …, M)`, and a morphism multiplies the factors over each
cell in the order of the interval.

## Main definitions and results

* `FoundationalLemmas.MonoidAction.intervalProd g a b`: the ordered product `g a * ⋯ * g (b - 1)`.
* `FoundationalLemmas.MonoidAction.cut_map_eq_some_iff'`: the cut functor of `Δ`, in terms of the
  natural numbers that number the vertices.
* `FoundationalLemmas.MonoidAction.monoidFam M`: the families `(M, …, M)`.
* `FoundationalLemmas.MonoidAction.monoidAlg M`: the algebra of `M`, with
  `FoundationalLemmas.MonoidAction.isDeltaAlg_monoidAlg`.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FoundationalLemmas.MonoidAction

/-! ### Ordered products over intervals -/

section IntervalProd

variable {M : Type} [Monoid M]

/-- The ordered product `g a * g (a + 1) * ⋯ * g (b - 1)`. -/
def intervalProd (g : ℕ → M) (a b : ℕ) : M :=
  ((List.Ico a b).map g).prod

/-- The product over an empty interval is one. -/
theorem intervalProd_self (g : ℕ → M) (a : ℕ) : intervalProd g a a = 1 := by
  simp [intervalProd]

/-- The product over an interval with one element is that factor. -/
theorem intervalProd_succ_self (g : ℕ → M) (a : ℕ) : intervalProd g a (a + 1) = g a := by
  simp [intervalProd, List.Ico.succ_singleton]

/-- The products over consecutive intervals multiply to the product over their union. -/
theorem intervalProd_mul (g : ℕ → M) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalProd g a b * intervalProd g b c = intervalProd g a c := by
  rw [intervalProd, intervalProd, intervalProd, ← List.prod_append, ← List.map_append,
    List.Ico.append_consecutive hab hbc]

/-- The product over an interval depends only on the factors inside it. -/
theorem intervalProd_congr {g g' : ℕ → M} {a b : ℕ} (h : ∀ i, a ≤ i → i < b → g i = g' i) :
    intervalProd g a b = intervalProd g' a b := by
  rw [intervalProd, intervalProd]
  exact congrArg List.prod (List.map_congr_left fun i hi =>
    h i (List.Ico.mem.1 hi).1 (List.Ico.mem.1 hi).2)

/-- The products over the intervals between consecutive values of a monotone `v` multiply to
the product over the whole. -/
theorem intervalProd_telescope (g : ℕ → M) (v : ℕ → ℕ) (hv : Monotone v) {a b : ℕ} (hab : a ≤ b) :
    intervalProd (fun j => intervalProd g (v j) (v (j + 1))) a b =
      intervalProd g (v a) (v b) := by
  induction b, hab using Nat.le_induction with
  | base => rw [intervalProd_self, intervalProd_self]
  | succ c hc ih =>
    rw [← intervalProd_mul _ hc (Nat.le_succ c), intervalProd_succ_self, ih,
      intervalProd_mul _ (hv hc) (hv (Nat.le_succ c))]

end IntervalProd

/-! ### The cut functor of `Δ` in natural numbers -/

section Vertices

/-- The number of cells of an object of `Δ`, as an object of `(Δ¹)ᵒᵖ`. -/
abbrev len (x : (DeltaN.{1} 1)ᵒᵖ) : ℕ := (x.unop.shape 0).len

/-- The object `[n]` has `n` cells. -/
theorem numCells_eq (x : (DeltaN.{1} 1)ᵒᵖ) : DeltaN.numCells x.unop.shape = len x :=
  Fin.prod_univ_one _

/-- The number of a cell is smaller than the length. -/
theorem cell_lt {x : (DeltaN.{1} 1)ᵒᵖ} (i : Fin ((DeltaN.cut 1).obj x).card) :
    (i : ℕ) < len x :=
  i.2.trans_eq (numCells_eq x)

/-- The cell of a number smaller than the length. -/
def cell (x : (DeltaN.{1} 1)ᵒᵖ) (i : ℕ) (hi : i < len x) : Fin ((DeltaN.cut 1).obj x).card :=
  ⟨i, hi.trans_eq (numCells_eq x).symm⟩

variable {x y z : (DeltaN.{1} 1)ᵒᵖ}

/-- The monotone map of the vertices of a morphism, with values continued by the last one. -/
def vert (f : x ⟶ y) (j : ℕ) : ℕ :=
  (f.unop 0).toOrderHom ⟨min j (len y), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- On a vertex the map of vertices is the morphism. -/
theorem vert_eq (f : x ⟶ y) (i : Fin (len y + 1)) :
    vert f i = (f.unop 0).toOrderHom i :=
  congrArg (fun k => ((f.unop 0).toOrderHom k : ℕ))
    (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2)))

/-- The map of vertices is monotone. -/
theorem monotone_vert (f : x ⟶ y) : Monotone (vert f) := fun _ _ h =>
  (f.unop 0).toOrderHom.monotone (Fin.mk_le_mk.2 (min_le_min_right _ h))

/-- The values of the map of vertices are vertices. -/
theorem vert_le (f : x ⟶ y) (j : ℕ) : vert f j ≤ len x :=
  Nat.le_of_lt_succ ((f.unop 0).toOrderHom _).2

/-- The map of vertices of an identity. -/
theorem vert_id (x : (DeltaN.{1} 1)ᵒᵖ) {j : ℕ} (hj : j ≤ len x) : vert (𝟙 x) j = j :=
  (vert_eq (𝟙 x) ⟨j, Nat.lt_succ_of_le hj⟩).trans rfl

/-- The map of vertices of a composite. -/
theorem vert_comp (f : x ⟶ y) (g : y ⟶ z) (j : ℕ) :
    vert (f ≫ g) j = vert f (vert g j) :=
  (vert_eq f ((g.unop 0).toOrderHom ⟨min j (len z), _⟩)).symm

/-- A cell goes to the cell `j` exactly when it lies between the images of the ends of `j`. -/
theorem cut_map_eq_some_iff' (f : x ⟶ y) (i : Fin ((DeltaN.cut 1).obj x).card)
    (j : Fin ((DeltaN.cut 1).obj y).card) :
    (DeltaN.cut 1).map f i = some j ↔ vert f j ≤ i ∧ (i : ℕ) < vert f (j + 1) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv y.unop.shape).surjective j
  refine (DeltaN.cut_map_eq_some_iff f.unop c d).trans ?_
  rw [Fin.forall_fin_one, DeltaN.cellEquiv_one, DeltaN.cellEquiv_one]
  have h1 : vert f (d 0 : ℕ) = ((f.unop 0).toOrderHom (d 0).castSucc : ℕ) :=
    vert_eq f (d 0).castSucc
  have h2 : vert f ((d 0 : ℕ) + 1) = ((f.unop 0).toOrderHom (d 0).succ : ℕ) :=
    vert_eq f (d 0).succ
  rw [h1, h2, Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
  exact Iff.rfl

/-- On the cells of an inert morphism the map of vertices is a translation. -/
theorem vert_succ_of_isInert (f : x ⟶ y) (hf : IsInertMap (f.unop 0)) {j : ℕ} (hj : j < len y) :
    vert f (j + 1) = vert f j + 1 := by
  rw [show vert f (j + 1) = _ from vert_eq f ⟨j + 1, Nat.succ_lt_succ hj⟩,
    show vert f j = _ from vert_eq f ⟨j, Nat.lt_succ_of_lt hj⟩, hf ⟨j + 1, _⟩, hf ⟨j, _⟩]
  simp [Nat.add_assoc]

/-- The cell of the source that an inert morphism sends to the cell `j`. -/
theorem cut_map_inert (f : x ⟶ y) (hf : IsInertMap (f.unop 0))
    (j : Fin ((DeltaN.cut 1).obj y).card) :
    ∃ i : Fin ((DeltaN.cut 1).obj x).card, (i : ℕ) = vert f j ∧ (DeltaN.cut 1).map f i = some j ∧
      ∀ i', (DeltaN.cut 1).map f i' = some j → i' = i := by
  have h := vert_succ_of_isInert f hf (cell_lt j)
  have hlt : vert f j < len x := by
    have := vert_le f (j + 1)
    omega
  refine ⟨cell x (vert f j) hlt, rfl, (cut_map_eq_some_iff' f _ j).2 ⟨le_rfl, ?_⟩, fun i' hi' => ?_⟩
  · rw [h]
    exact Nat.lt_succ_self _
  · have h' := (cut_map_eq_some_iff' f i' j).1 hi'
    rw [h] at h'
    exact Fin.ext (le_antisymm (Nat.le_of_lt_succ h'.2) h'.1)

/-- The cells that a composite sends to `k` go to cells that the second morphism sends to `k`. -/
theorem cut_map_comp_eq_some (f : x ⟶ y) (g : y ⟶ z) {i : Fin ((DeltaN.cut 1).obj x).card}
    {j : Fin ((DeltaN.cut 1).obj y).card} {k : Fin ((DeltaN.cut 1).obj z).card}
    (hi : (DeltaN.cut 1).map f i = some j) (hj : (DeltaN.cut 1).map g j = some k) :
    (DeltaN.cut 1).map (f ≫ g) i = some k := by
  rw [(DeltaN.cut 1).map_comp]
  change ((DeltaN.cut 1).map f i).bind _ = _
  rw [hi]
  exact hj

end Vertices

/-! ### Coordinates over a fibre with one cell -/

/-- A map out of a product over a fibre with one point is bijective if it is a bijection of that
one factor. -/
theorem bijective_of_unique {ι W : Type} {S : ι → Type} {P : ι → Prop} (i : ι) (hi : P i)
    (huniq : ∀ i', P i' → i' = i) (e : S i → W) (he : Function.Bijective e)
    (φ : (∀ i, P i → S i) → W) (hφ : ∀ x, φ x = e (x i hi)) : Function.Bijective φ := by
  refine ⟨fun x x' h => ?_, fun w => ?_⟩
  · rw [hφ, hφ] at h
    funext i' hi'
    obtain rfl := huniq i' hi'
    exact he.1 h
  · obtain ⟨a, rfl⟩ := he.2 w
    exact ⟨fun i' hi' => huniq i' hi' ▸ a, hφ _⟩

/-! ### The algebra of a monoid -/

section Algebra

variable (M : Type) [Monoid M]
variable {x y z : (DeltaN.{1} 1)ᵒᵖ}

/-- The factor of number `i` in a product over the cells that go to `j`, and one outside. -/
noncomputable def factor (f : x ⟶ y) (j : Fin ((DeltaN.cut 1).obj y).card)
    (a : ∀ i, (DeltaN.cut 1).map f i = some j → M) (i : ℕ) : M :=
  if h : ∃ hi : i < len x, (DeltaN.cut 1).map f (cell x i hi) = some j then
    a (cell x i h.fst) h.snd else 1

variable {M}

/-- Inside the fibre the factor is the coordinate. -/
theorem factor_eq (f : x ⟶ y) (j : Fin ((DeltaN.cut 1).obj y).card)
    (a : ∀ i, (DeltaN.cut 1).map f i = some j → M) (i : Fin ((DeltaN.cut 1).obj x).card)
    (hi : (DeltaN.cut 1).map f i = some j) : factor M f j a i = a i hi :=
  dif_pos (c := ∃ h : (i : ℕ) < len x, (DeltaN.cut 1).map f (cell x i h) = some j) ⟨cell_lt i, hi⟩

variable (M)

/-- The families with one copy of `M` for each cell, the morphisms multiplying in order the
factors over each cell. -/
noncomputable def monoidFam : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd where
  obj x := ⟨((DeltaN.cut 1).obj x).card, fun _ => M⟩
  map f := ⟨(DeltaN.cut 1).map f, fun j a =>
    intervalProd (factor M f j a) (vert f j) (vert f (j + 1))⟩
  map_id x := TypeProd.hom_ext ((DeltaN.cut 1).map_id x) fun j a => by
    change intervalProd (factor M (𝟙 x) j a) (vert (𝟙 x) j) (vert (𝟙 x) (j + 1)) = _
    rw [vert_id x (cell_lt j).le, vert_id x (cell_lt j), intervalProd_succ_self]
    exact factor_eq (𝟙 x) j a j _
  map_comp {x y z} f g := TypeProd.hom_ext ((DeltaN.cut 1).map_comp f g) fun k a => by
    change intervalProd (factor M (f ≫ g) k a) (vert (f ≫ g) k) (vert (f ≫ g) (k + 1)) =
      intervalProd (factor M g k fun j _ =>
        intervalProd (factor M f j fun i _ => a i _) (vert f j) (vert f (j + 1)))
        (vert g k) (vert g (k + 1))
    rw [vert_comp, vert_comp, ← intervalProd_telescope _ (vert f) (monotone_vert f)
      (monotone_vert g (Nat.le_succ k))]
    refine intervalProd_congr fun j h1 h2 => ?_
    have hj : j < len y := h2.trans_le (vert_le g _)
    have hjk : (DeltaN.cut 1).map g (cell y j hj) = some k :=
      (cut_map_eq_some_iff' g _ k).2 ⟨h1, h2⟩
    refine Eq.trans ?_ (factor_eq g k _ (cell y j hj) hjk).symm
    refine intervalProd_congr fun i h1' h2' => ?_
    have hi : i < len x := h2'.trans_le (vert_le f _)
    have hij : (DeltaN.cut 1).map f (cell x i hi) = some (cell y j hj) :=
      (cut_map_eq_some_iff' f _ _).2 ⟨h1', h2'⟩
    exact (factor_eq (f ≫ g) k a (cell x i hi) (cut_map_comp_eq_some f g hij hjk)).trans
      (factor_eq f (cell y j hj) (fun i' hi' => a i' (cut_map_comp_eq_some f g hi' hjk))
        (cell x i hi) hij).symm

/-- An inert morphism carries the one factor over each cell across unchanged. -/
theorem bijective_monoidFam_map {f : x ⟶ y} (hf : IsInertMap (f.unop 0))
    (j : Fin ((DeltaN.cut 1).obj y).card) :
    Function.Bijective (((monoidFam M).map f).map j) := by
  obtain ⟨i, hv, hi, huniq⟩ := cut_map_inert f hf j
  refine bijective_of_unique i hi huniq id Function.bijective_id _ fun a => ?_
  change intervalProd (factor M f j a) (vert f j) (vert f (j + 1)) = a i hi
  rw [vert_succ_of_isInert f hf (cell_lt j), intervalProd_succ_self, ← hv]
  exact factor_eq f j a i hi

/-- The types with the cartesian product as a monoidal infinity-category. -/
noncomputable abbrev prodTypes : pullback TypeProd.proj (NDelta.cut.{1} 1) ⟶ NDelta.{1} 1 :=
  pullback.snd _ _

/-- The projection to the finite families of types. -/
noncomputable abbrev prodFst : pullback TypeProd.proj (NDelta.cut.{1} 1) ⟶ nerve TypeProd :=
  pullback.fst _ _

/-- The square of the types with the cartesian product is a pullback. -/
theorem isPullback_prodTypes : IsPullback prodFst prodTypes TypeProd.proj (NDelta.cut.{1} 1) :=
  IsPullback.of_hasPullback _ _

/-- The types with the cartesian product form a monoidal infinity-category. -/
theorem isDeltaMonoidal_prodTypes : IsDeltaMonoidal 1 prodTypes :=
  isDeltaMonoidal_of_isPullback_cut isPullback_prodTypes TypeProd.isSymmetricMonoidal_proj

/-- The algebra of the monoid `M`. -/
noncomputable def monoidAlg : NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  isPullback_prodTypes.lift (nerveMap (monoidFam M)) (𝟙 _) rfl

/-- The algebra of a monoid over the finite families of types. -/
theorem monoidAlg_fst : monoidAlg M ≫ prodFst = nerveMap (monoidFam M) :=
  isPullback_prodTypes.lift_fst _ _ _

/-- The algebra of a monoid is a section. -/
theorem monoidAlg_snd : monoidAlg M ≫ prodTypes = 𝟙 _ :=
  isPullback_prodTypes.lift_snd _ _ _

/-- **A monoid is an algebra** in the types with the cartesian product. -/
theorem isDeltaAlg_monoidAlg : IsDeltaAlg (𝟙 (NDelta.{1} 1)) prodTypes (monoidAlg M) := by
  refine ⟨monoidAlg_snd M, fun e _ he => IsCoCartesianEdge.of_isPullback isPullback_prodTypes ?_⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [show prodFst.app (op ⦋1⦌) ((monoidAlg M).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = _ from
    (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (monoidAlg_fst M)).trans
      (nerveMap_app_mk₁ (monoidFam M) f)]
  exact TypeProd.isCoCartesianEdge_of_bijective _ (bijective_monoidFam_map M (he 0))

end Algebra

end FoundationalLemmas.MonoidAction
