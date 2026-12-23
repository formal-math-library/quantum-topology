import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsBindingPaths
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Partitions

/-!
# Rows of pairs of simplices

The cells of the Morita category of algebras with two multiplications are families indexed by the
pairs of simplices over a given pair.  If the second member of the given pair is a point, a chain in
the first member gives a row: the pairs that have this chain as their first member.  Rows are
restricted along maps of chains, and the steps of a chain decompose its row.

## Main definitions

* `Supplements.pairRow`: the row over a chain.
* `Supplements.rowRestrict`: the restriction to a part of the chain.
* `Supplements.levelIndexMap`: the maps of indices given by maps of pointed sets.

## Main results

* `Supplements.isPartition_rowRestrict`
* `Supplements.isPartition_levelIndexMap`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (SegalGamma MultiSimplex bindingShape bindingPair bindingMap)
open Canon.Planar (levelIndex levelIndex_map_eq_some_iff)

noncomputable section

namespace Supplements

section Pairs

variable {K K' : MultiSimplex 2}

/-- Maps of pairs of simplices are equal if their members are. -/
theorem pair_hom_ext {f g : K ⟶ K'} (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) : f = g :=
  funext fun i => match i with
    | 0 => h₀
    | 1 => h₁

/-- A map of pairs of simplices. -/
def pairHom (f₀ : K 0 ⟶ K' 0) (f₁ : K 1 ⟶ K' 1) : K ⟶ K' := fun i =>
  match i with
    | 0 => f₀
    | 1 => f₁

/-- An isomorphism of pairs of simplices. -/
def pairIso (e₀ : K 0 ≅ K' 0) (e₁ : K 1 ≅ K' 1) : K ≅ K' where
  hom := pairHom e₀.hom e₁.hom
  inv := pairHom e₀.inv e₁.inv
  hom_inv_id := pair_hom_ext e₀.hom_inv_id e₁.hom_inv_id
  inv_hom_id := pair_hom_ext e₀.inv_hom_id e₁.inv_hom_id

end Pairs

/-- The pairs of simplices whose first member is `⦋l⦌`. -/
def rowIndex (l : ℕ) : SimplexCategory ⥤ MultiSimplex 2 where
  obj k := bindingPair l k.len
  map g := (MultiSimplex.firstIndices 2).map (bindingMap (𝟙 ⦋l⦌) g)
  map_id _ := pair_hom_ext rfl rfl
  map_comp _ _ := pair_hom_ext rfl rfl

/-- The map to the point. -/
abbrev toZeroSimplex (k : SimplexCategory) : k ⟶ ⦋0⦌ := SimplexCategory.const k ⦋0⦌ 0

variable {a l l' : ℕ}

/-- The pairs of simplices over a chain in the first direction. -/
def rowOver (φ : ⦋l⦌ ⟶ ⦋a⦌) : SimplexCategory ⥤ Over (bindingPair a 0) where
  obj k := Over.mk (Y := (rowIndex l).obj k)
    ((MultiSimplex.firstIndices 2).map (bindingMap φ (toZeroSimplex k)))
  map g := Over.homMk ((rowIndex l).map g)
    (pair_hom_ext (Category.id_comp φ) (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The row over a chain. -/
abbrev pairRow (φ : ⦋l⦌ ⟶ ⦋a⦌) : SimplexCategoryᵒᵖ ⥤ (Over (bindingPair a 0))ᵒᵖ :=
  (rowOver φ).op

/-- Rows restrict to parts of chains. -/
def rowRestrict (θ : ⦋l'⦌ ⟶ ⦋l⦌) (φ : ⦋l⦌ ⟶ ⦋a⦌) : pairRow φ ⟶ pairRow (θ ≫ φ) where
  app k := (Over.homMk ((MultiSimplex.firstIndices 2).map (bindingMap θ (𝟙 _)))
    (pair_hom_ext rfl (SimplexCategory.isTerminalZero.hom_ext _ _)) :
      (rowOver (θ ≫ φ)).obj k.unop ⟶ (rowOver φ).obj k.unop).op
  naturality _ _ g := Quiver.Hom.unop_inj <| Over.OverMorphism.ext <|
    pair_hom_ext ((Category.comp_id θ).trans (Category.id_comp θ).symm)
      ((Category.id_comp g.unop).trans (Category.comp_id g.unop).symm)

/-- Rows over restricted chains. -/
def rowMapIso {a' : ℕ} (g : bindingShape a' 0 ⟶ bindingShape a 0) (φ : ⦋l⦌ ⟶ ⦋a'⦌) :
    pairRow (φ ≫ g 0) ≅ pairRow φ ⋙ (Over.map ((MultiSimplex.firstIndices 2).map g)).op :=
  NatIso.op (NatIso.ofComponents (F := rowOver φ ⋙ Over.map ((MultiSimplex.firstIndices 2).map g))
    (G := rowOver (φ ≫ g 0)) (fun _ => Over.isoMk (Iso.refl _)
      (pair_hom_ext (Category.id_comp (φ ≫ g 0)) (SimplexCategory.isTerminalZero.hom_ext _ _)))
    fun _ => Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm))

section Steps

/-- Maps of multi-simplices that decompose the cells decompose their smash products with a pointed
set. -/
theorem isPartition_levelIndex {m : ℕ} {q : SegalGamma} {ι : Type} {b : MultiSimplex m}
    {b' : ι → MultiSimplex m} (f : ∀ i, b' i ⟶ b)
    (h₁ : ∀ i (j' : MultiSimplex.Cell (b' i)), ∃! j : MultiSimplex.Cell b,
      ∀ x, SegalGamma.Covers (f i x) (j' x) (j x))
    (h₂ : ∀ j : MultiSimplex.Cell b, ∃! z : Σ i, MultiSimplex.Cell (b' i),
      ∀ x, SegalGamma.Covers (f z.1 x) (z.2 x) (j x)) :
    IsPartition fun i => FinPtd.ofSegal.{u}.map ((levelIndex q m).map (f i).op) where
  existsUnique_source := by
    rintro ⟨i, y⟩
    obtain ⟨⟨c, j'⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨j', rfl⟩ := finPiFinEquiv.surjective j'
    obtain ⟨j, hj, hj'⟩ := h₁ i j'
    refine ⟨finProdFinEquiv (c, finPiFinEquiv j),
      (levelIndex_map_eq_some_iff (f i) c c j j').2 ⟨rfl, hj⟩, fun x hx => ?_⟩
    obtain ⟨⟨c₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨j₁, rfl⟩ := finPiFinEquiv.surjective j₁
    obtain ⟨rfl, h⟩ := (levelIndex_map_eq_some_iff (f i) c₁ c j₁ j').1 hx
    rw [hj' j₁ h]
  existsUnique_target x := by
    obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective j
    obtain ⟨⟨i, j'⟩, hj, hj'⟩ := h₂ j
    refine ⟨⟨i, finProdFinEquiv (c, finPiFinEquiv j')⟩,
      (levelIndex_map_eq_some_iff (f i) c c j j').2 ⟨rfl, hj⟩, ?_⟩
    rintro ⟨i₁, y⟩ hy
    obtain ⟨⟨c₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨j₁, rfl⟩ := finPiFinEquiv.surjective j₁
    obtain ⟨rfl, h⟩ := (levelIndex_map_eq_some_iff (f i₁) c c₁ j j₁).1 hy
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj (hj' ⟨i₁, j₁⟩ h)
    rw [eq_of_heq h']

/-- A cell of a pair of simplices. -/
def pairCell {l k : ℕ} (i : Fin l) (j : Fin k) : MultiSimplex.Cell (bindingPair l k) := fun x =>
  match x with
    | 0 => i
    | 1 => j

/-- Cells of pairs of simplices are equal if their members are. -/
theorem pair_cell_ext {l k : ℕ} {c c' : MultiSimplex.Cell (bindingPair l k)} (h₀ : c 0 = c' 0)
    (h₁ : c 1 = c' 1) : c = c' :=
  funext fun i => match i with
    | 0 => h₀
    | 1 => h₁

/-- A step covers itself alone. -/
theorem covers_mkOfSucc_iff {l : ℕ} (j : Fin l) (i : Fin 1) (c : Fin l) :
    SegalGamma.Covers (a := ⦋1⦌) (b := ⦋l⦌) (SimplexCategory.mkOfSucc j) i c ↔ c = j := by
  obtain rfl := Subsingleton.elim i 0
  show ((j : ℕ) ≤ c ∧ (c : ℕ) < j + 1) ↔ _
  rw [Fin.ext_iff]
  omega

/-- The identity covers each edge by itself. -/
theorem covers_id_iff {k : SimplexCategory} (i c : Fin k.len) :
    SegalGamma.Covers (𝟙 k) i c ↔ c = i := by
  show ((i : ℕ) ≤ c ∧ (c : ℕ) < i + 1) ↔ _
  rw [Fin.ext_iff]
  omega

/-- The steps of a chain decompose its row. -/
theorem isPartition_rowRestrict {q : SegalGamma} (φ : ⦋l⦌ ⟶ ⦋a⦌) (k : SimplexCategoryᵒᵖ) :
    IsPartition fun j : Fin l => FinPtd.ofSegal.{u}.map
      (((Over.forget (bindingPair a 0)).op ⋙ levelIndex q 2).map
        ((rowRestrict (SimplexCategory.mkOfSucc j) φ).app k)) := by
  refine isPartition_levelIndex (b := bindingPair l k.unop.len)
    (b' := fun _ => bindingPair 1 k.unop.len)
    (fun j => (MultiSimplex.firstIndices 2).map (bindingMap (SimplexCategory.mkOfSucc j) (𝟙 _)))
    (fun i j' => ⟨pairCell i (j' 1), fun x => match x with
      | 0 => (covers_mkOfSucc_iff i _ _).2 rfl
      | 1 => (covers_id_iff _ _).2 rfl, fun j h => pair_cell_ext
        ((covers_mkOfSucc_iff i _ _).1 (h 0)) ((covers_id_iff _ _).1 (h 1))⟩)
    (fun j => ⟨⟨j 0, pairCell 0 (j 1)⟩, fun x => match x with
      | 0 => (covers_mkOfSucc_iff _ _ _).2 rfl
      | 1 => (covers_id_iff _ _).2 rfl, ?_⟩)
  rintro ⟨i, j'⟩ h
  obtain rfl := (covers_mkOfSucc_iff i _ _).1 (h 0)
  exact Sigma.ext rfl (heq_of_eq (pair_cell_ext (Subsingleton.elim (α := Fin 1) _ _)
    ((covers_id_iff _ _).1 (h 1)).symm))

end Steps

section Members

/-- The map of the cells of multi-simplices given by one of pointed sets. -/
def levelIndexMap {q q' : SegalGamma} (f : q ⟶ q') (m : ℕ) : levelIndex q m ⟶ levelIndex q' m :=
  (Functor.curry.obj ((𝟭 SegalGamma).prod (SegalGamma.ofSimplices m) ⋙ SegalGamma.smash)).map f

/-- The map of the cells given by one of pointed sets, at a cell. -/
theorem levelIndexMap_app_toFun {q q' : SegalGamma} (f : q ⟶ q') {m : ℕ} (d : (MultiSimplex m)ᵒᵖ)
    (c : Fin q.card) (e : Fin ((SegalGamma.ofSimplices m).obj d).card) :
    ((levelIndexMap f m).app d).toFun (finProdFinEquiv (c, e)) =
      (f.toFun c).map fun c' => finProdFinEquiv (c', e) := by
  have key : ∀ z : Fin q.card × Fin ((SegalGamma.ofSimplices m).obj d).card, z = (c, e) →
      ((f.toFun z.1).bind fun a => (((SegalGamma.ofSimplices m).map (𝟙 d)).toFun z.2).map
        fun b => finProdFinEquiv (a, b)) = (f.toFun c).map fun c' => finProdFinEquiv (c', e) := by
    rintro _ rfl
    rw [CategoryTheory.Functor.map_id]
    exact (Option.map_eq_bind ..).symm
  exact key _ (finProdFinEquiv.symm_apply_apply _)

/-- The projection to a member, at a cell. -/
theorem levelIndexMap_proj_eq_some_iff {p m : ℕ} (β c : Fin p) (d : (MultiSimplex m)ᵒᵖ)
    (e e' : Fin ((SegalGamma.ofSimplices m).obj d).card) :
    ((levelIndexMap (SegalGamma.proj p β) m).app d).toFun (finProdFinEquiv (c, e)) =
      some (finProdFinEquiv ((0 : Fin 1), e')) ↔ c = β ∧ e = e' := by
  rw [levelIndexMap_app_toFun]
  show (if c = β then some (0 : Fin 1) else none).map _ = _ ↔ _
  split_ifs with h
  · rw [Option.map_some, Option.some_inj, finProdFinEquiv.apply_eq_iff_eq, Prod.mk_right_inj]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · exact ⟨fun h' => (Option.some_ne_none _ h'.symm).elim, fun h' => (h h'.1).elim⟩

/-- The projections of a pointed set to its members decompose its smash products. -/
theorem isPartition_levelIndexMap (p : ℕ) {m : ℕ} (d : (MultiSimplex m)ᵒᵖ) :
    IsPartition fun β : Fin p => FinPtd.ofSegal.{u}.map
      ((levelIndexMap (SegalGamma.proj p β) m).app d) where
  existsUnique_source := by
    rintro ⟨β, y⟩
    obtain ⟨⟨c', e⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain rfl : c' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨finProdFinEquiv (β, e), (levelIndexMap_proj_eq_some_iff β β d e e).2 ⟨rfl, rfl⟩,
      fun x hx => ?_⟩
    obtain ⟨⟨c, e'⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨rfl, rfl⟩ := (levelIndexMap_proj_eq_some_iff β c d e' e).1 hx
    rfl
  existsUnique_target x := by
    obtain ⟨⟨c, e⟩, rfl⟩ := finProdFinEquiv.surjective x
    refine ⟨⟨c, finProdFinEquiv ((0 : Fin 1), e)⟩,
      (levelIndexMap_proj_eq_some_iff c c d e e).2 ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨β, y⟩ hy
    obtain ⟨⟨c', e'⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain rfl : c' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨rfl, rfl⟩ := (levelIndexMap_proj_eq_some_iff β c d e e').1 hy
    rfl

/-- The identity is a partition with one part. -/
theorem isPartition_id {m : ℕ} {g : FinPtd.of.{u} m ⟶ FinPtd.of m} (hg : g = 𝟙 _) :
    IsPartition fun _ : Unit => g where
  existsUnique_source := by
    rintro ⟨⟨⟩, y⟩
    exact ⟨y, by rw [hg]; rfl, fun x hx => Option.some_injective _ (by rw [hg] at hx; exact hx)⟩
  existsUnique_target x := ⟨⟨⟨⟩, x⟩, by rw [hg]; rfl, by
    rintro ⟨⟨⟩, y⟩ hy
    rw [hg] at hy
    rw [Option.some_injective _ hy]⟩

end Members

end Supplements

end
