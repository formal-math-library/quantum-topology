import Canon.Models.FinalPoint.Vertex

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory EnrichedCategory EnrichedOrdinaryCategory

noncomputable section

namespace SSet

open SSet

/-- `LastExtend` (data): every `k`-simplex `F` of `S` is the head of a `(k + 1)`-simplex whose
last vertex is `Δ⁰`. -/
def LastExtend : Type (u + 1) :=
  ∀ (k : ℕ) (F : Spc.{u} _⦋k⦌), {G : Spc.{u} _⦋k + 1⦌ //
    G.obj ⟨⟨Fin.last (k + 1)⟩⟩ = ptK.{u} ∧ Spc.{u}.map (initSeg (Nat.le_succ k)).op G = F}

/-- The degenerate simplex `s_k F`, repeating the last vertex of `F`. -/
abbrev degLast {k : ℕ} (F : Spc.{u} _⦋k⦌) : Spc.{u} _⦋k + 1⦌ :=
  Spc.{u}.map (SimplexCategory.σ (Fin.last k)).op F

/-- The objects of `lastExt F`: those of `s_k F` up to `k`, then `Δ⁰`. -/
def lastObj {k : ℕ} (F : Spc.{u} _⦋k⦌) (i : SimplicialThickening (ULift (Fin (k + 2)))) :
    Kan.{u} :=
  if i.as.down.val ≤ k then (degLast F).obj i else ptK.{u}

/-- `lastObj` before the last vertex. -/
theorem lastObj_of_le {k : ℕ} (F : Spc.{u} _⦋k⦌) {i : SimplicialThickening (ULift (Fin (k + 2)))}
    (hi : i.as.down.val ≤ k) : lastObj F i = (degLast F).obj i :=
  if_pos hi

/-- `lastObj` at the last vertex. -/
theorem lastObj_of_not_le {k : ℕ} (F : Spc.{u} _⦋k⦌)
    {i : SimplicialThickening (ULift (Fin (k + 2)))} (hi : ¬ i.as.down.val ≤ k) :
    lastObj F i = ptK.{u} :=
  if_neg hi

/-- The map out of the empty hom object `ℭ(i, j)`, `j < i`. -/
def emptyMap {J : Type u} [LinearOrder J] (i j : SimplicialThickening J) (h : j.as < i.as)
    (B : SSet.{u}) : (i ⟶[SSet.{u}] j) ⟶ B where
  app _ := ↾fun x => absurd (SimplicialThickening.Path.le
    ((show ComposableArrows (i ⟶ j) _ from x).obj 0)) (not_le.mpr h)
  naturality _ _ _ := by
    ext x
    exact absurd (SimplicialThickening.Path.le
      ((show ComposableArrows (i ⟶ j) _ from x).obj 0)) (not_le.mpr h)

/-- The vertex of `Map(X, Y)` for `Y = Δ⁰`: the unique map. -/
def toPtVertex (X Y : Kan.{u}) (h : Y = ptK.{u}) : 𝟙_ SSet.{u} ⟶ (X ⟶[SSet.{u}] Y) :=
  eHomEquiv SSet (toPtK X) ≫ eqToHom (by rw [h])

/-- The hom components of `lastExt F`. -/
def lastMap {k : ℕ} (F : Spc.{u} _⦋k⦌) (i j : SimplicialThickening (ULift (Fin (k + 2)))) :
    (i ⟶[SSet.{u}] j) ⟶ (lastObj F i ⟶[SSet.{u}] lastObj F j) :=
  if hj : j.as.down.val ≤ k then
    if hi : i.as.down.val ≤ k then
      (degLast F).map i j ≫ eqToHom (by rw [lastObj_of_le F hi, lastObj_of_le F hj])
    else emptyMap i j (show j.as.down < i.as.down by
      change j.as.down.val < i.as.down.val
      omega) _
  else toUnit _ ≫ toPtVertex _ _ (lastObj_of_not_le F hj)

/-- `lastMap` before the last vertex: the hom component of `s_k F`. -/
theorem lastMap_of_le {k : ℕ} (F : Spc.{u} _⦋k⦌)
    {i j : SimplicialThickening (ULift (Fin (k + 2)))} (hi : i.as.down.val ≤ k)
    (hj : j.as.down.val ≤ k) : lastMap F i j =
      (degLast F).map i j ≫ eqToHom (by rw [lastObj_of_le F hi, lastObj_of_le F hj]) := by
  rw [lastMap, dif_pos hj, dif_pos hi]

/-- `eComp` transported along equalities of objects. -/
theorem eComp_eqToHom {X Y Z X' Y' Z' : Kan.{u}} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    (eqToHom (by rw [hX, hY]) ⊗ₘ eqToHom (by rw [hY, hZ])) ≫ eComp SSet.{u} X' Y' Z' =
      eComp SSet.{u} X Y Z ≫ eqToHom (by rw [hX, hZ]) := by
  subst hX hY hZ
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]

/-- Two mutually inverse `eqToHom`s after a composite cancel. -/
theorem comp_eqToHom_eqToHom {A B C D : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C) (h1 : C = D)
    (h2 : D = C) : (a ≫ b ≫ eqToHom h1) ≫ eqToHom h2 = a ≫ b := by
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- `lastExt F`: the `(k + 1)`-simplex of `S` with head `F` and last vertex `Δ⁰`. -/
def lastExt {k : ℕ} (F : Spc.{u} _⦋k⦌) : Spc.{u} _⦋k + 1⦌ where
  obj := lastObj F
  map := lastMap F
  map_id i := by
    by_cases hi : i.as.down.val ≤ k
    · rw [lastMap_of_le F hi hi, ← Category.assoc, (degLast F).map_id]
      exact eId_eqToHom (lastObj_of_le F hi).symm
    · exact hom_ext_of_eq_ptK (lastObj_of_not_le F hi) _ _
  map_comp i j l := by
    by_cases hl : l.as.down.val ≤ k
    · by_cases hj : j.as.down.val ≤ k
      · by_cases hi : i.as.down.val ≤ k
        · rw [lastMap_of_le F hi hl, lastMap_of_le F hi hj, lastMap_of_le F hj hl,
            ← tensorHom_comp_tensorHom, Category.assoc,
            eComp_eqToHom (lastObj_of_le F hi).symm (lastObj_of_le F hj).symm
              (lastObj_of_le F hl).symm, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ eqToHom _) ((degLast F).map_comp i j l)
        · ext n ⟨x, y⟩
          have h : i.as ≤ j.as := SimplicialThickening.Path.le
            ((show ComposableArrows (i ⟶ j) _ from x).obj 0)
          change i.as.down.val ≤ j.as.down.val at h
          exact absurd h (by omega)
      · ext n ⟨x, y⟩
        have h : j.as ≤ l.as := SimplicialThickening.Path.le
          ((show ComposableArrows (j ⟶ l) _ from y).obj 0)
        change j.as.down.val ≤ l.as.down.val at h
        exact absurd h (by omega)
    · exact hom_ext_of_eq_ptK (lastObj_of_not_le F hl) _ _

/-- The last vertex of `lastExt F` is `Δ⁰`. -/
theorem lastExt_obj_last {k : ℕ} (F : Spc.{u} _⦋k⦌) :
    (lastExt F).obj ⟨⟨Fin.last (k + 1)⟩⟩ = ptK.{u} :=
  lastObj_of_not_le F (by
    change ¬ k + 1 ≤ k
    omega)

/-- The initial segment followed by the collapse of the last two vertices is the identity. -/
theorem initSeg_σ_last (k : ℕ) :
    initSeg (Nat.le_succ k) ≫ SimplexCategory.σ (Fin.last k) = 𝟙 _ := by
  ext j : 3
  change (Fin.last k).predAbove (Fin.castLE (n := k + 1) (m := k + 1 + 1) (by omega) j) = j
  rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by
    exact Nat.lt_succ_iff.mp j.isLt))]
  rfl

/-- The head of `s_k F` is `F`. -/
theorem degLast_initSeg {k : ℕ} (F : Spc.{u} _⦋k⦌) :
    Spc.{u}.map (initSeg (Nat.le_succ k)).op (degLast F) = F := by
  rw [degLast, ← Functor.map_comp_apply, ← op_comp, initSeg_σ_last, op_id,
    Functor.map_id_apply]

/-- The head of `lastExt F` is `F`. -/
theorem lastExt_initSeg {k : ℕ} (F : Spc.{u} _⦋k⦌) :
    Spc.{u}.map (initSeg (Nat.le_succ k)).op (lastExt F) = F := by
  have hle : ∀ j : SimplicialThickening (ULift (Fin (k + 1))),
      ((SimplicialThickening.functor
        (initSeg (Nat.le_succ k)).toOrderHom.uliftMap).obj j).as.down.val ≤ k :=
    fun j => Nat.lt_succ_iff.mp j.as.down.isLt
  refine Eq.trans ?_ (degLast_initSeg F)
  refine EnrichedFunctor.ext _ (fun X => lastObj_of_le F (hle X)) fun X Y => ?_
  rw [map_initSeg, map_initSeg]
  change (_ ≫ lastMap F _ _) ≫ _ = _
  rw [lastMap_of_le F (hle X) (hle Y)]
  exact comp_eqToHom_eqToHom _ _ _ _

/-- `LastExtend` BUILT (data, no choice). -/
def lastExtend : LastExtend.{u} := fun _ F => ⟨lastExt F, lastExt_obj_last F, lastExt_initSeg F⟩

/-- ⸤Freely⸥: a `(k + 1)`-simplex with last vertex `Δ⁰` is `lastExt` of its head (`tailExt`). -/
theorem eq_lastExt {k : ℕ} (G : Spc.{u} _⦋k + 1⦌) (hG : G.obj ⟨⟨Fin.last (k + 1)⟩⟩ = ptK.{u}) :
    G = lastExt (Spc.{u}.map (initSeg (Nat.le_succ k)).op G) := by
  refine tailExt (k + 1) (k + 1) (Nat.le_succ _) G _ (fun j hj => ?_) fun k' h hk' => ?_
  · obtain rfl : j = Fin.last (k + 1) := Fin.ext (by
      have := j.isLt
      change j.val = k + 1
      omega)
    exact ⟨hG, lastExt_obj_last _⟩
  · obtain rfl : k' = k := by omega
    exact (lastExt_initSeg _).symm

end SSet
