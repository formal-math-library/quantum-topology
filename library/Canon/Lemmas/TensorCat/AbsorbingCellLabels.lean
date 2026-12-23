import Canon.Lemmas.FurtherTheory.AbsorbingCells
import Canon.Lemmas.TensorCat.AdditiveTensorFamily

/-!
# The morphisms of the 3-category of absorbing cells

Let `M` be a commutative monoid in which `x + x = x`. The symmetric monoidal 3-category of absorbing
cells (`FurtherTheory.AbsorbingCells.gamma 3 M`) has one object, and a morphism of every positive
dimension is an element of `M` that absorbs those of its source and its target. This file gives
these morphisms: for elements of the cells at both ends and a further element, the morphism with the
sum of all of them.

The levels of the 3-category are discrete and its levels over the objects are points. So a vertex
of the space of all morphisms of some dimension is a morphism between its ends.

## Main definitions and results

* `TensorCat.AbsorbingLabels.exists_twoHom`, `TensorCat.AbsorbingLabels.exists_threeHom`: the
  vertices of the spaces of all 2-morphisms and 3-morphisms are morphisms.
* `TensorCat.AbsorbingLabels.one`, `TensorCat.AbsorbingLabels.two`,
  `TensorCat.AbsorbingLabels.three`: the morphisms with given elements, with the vertices under them
  in `TensorCat.AbsorbingLabels.objMap_one` and its analogues.
-/

universe w

namespace TensorCat.AbsorbingLabels

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FurtherTheory.AbsorbingCells AdditiveFamily
open TCPresentation (homSpaceArrow doubleArrowMap)

section Lift

/-- The index of the arrows of a simplicial space. -/
abbrev arrowIndex : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)

/-- The source (for `i = 0`) or target (for `i = 1`) of a vertex `c` of the level `K` of the space
of all arrows is the degenerate image of the object `x`. -/
def HasEnd {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (K : Fin n → SimplexCategory) (i : Fin 2)
    (c : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌) (x : X.Obj) : Prop :=
  ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op K)).app (op ⦋0⦌) c =
    (X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op).app (op ⦋0⦌) x

/-- In every level, a vertex of the space of all arrows with ends `x` and `y` is a vertex of the
space of arrows from `x` to `y`. -/
theorem exists_homSpace_vertex {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x y : X.Obj)
    (K : Fin n → SimplexCategory) (c : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌) (hx : HasEnd X K 0 c x)
    (hy : HasEnd X K 1 c y) : ∃ b : ((X.homSpace x y).obj (op K)) _⦋0⦌,
      ((homSpaceArrow X x y).app (op K)).app (op ⦋0⦌) b = c :=
  hoPullback.exists_fst_app_eq _ _ c (Prod.ext
    (Eq.trans hx (const_app_vertex _ pointVertex).symm)
    (Eq.trans hy (const_app_vertex _ pointVertex).symm))

variable (X : NUpleSimplicialSpace.{w} 3) (hX : ∀ K, HasConstantPaths (X.obj K)) (p : X.Obj)

/-- The 2-morphism under an arrow between 1-morphisms. -/
theorem objMap_doubleArrowMap {f g : (oneHom X p p).Obj} (u : (twoHom X f g).Obj) :
    objMap (homSpaceArrow (X.curry _⦋1⦌) (objMap (homSpaceArrow X p p) f)
        (objMap (homSpaceArrow X p p) g)) (objMap (homSpaceMap (homSpaceArrow X p p) f g) u) =
      objMap (doubleArrowMap X f g) u :=
  homSpaceArrow_homSpaceMap (homSpaceArrow X p p) u

include hX

/-- A 2-morphism is determined by the vertex under it. -/
theorem doubleArrowMap_injective (f g : (oneHom X p p).Obj) :
    Function.Injective (objMap (doubleArrowMap X f g)) := fun _ _ h =>
  homSpaceArrow_injective _ (hasConstantPaths_homSpace X hX p p) f g (op (zeroIndex 1))
    (homSpaceArrow_injective X hX p p (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) h)

variable (h₀ : ∀ K : Fin 2 → SimplexCategory,
  Subsingleton ((X.obj (op ((consFunctor 2).obj (⦋0⦌, K)))) _⦋0⦌))
include h₀

/-- Over one object, a vertex of the space of all 2-morphisms with ends `f` and `g` is a 2-morphism
from `f` to `g`. -/
theorem exists_twoHom (f g : (oneHom X p p).Obj) (c : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hf : endObj (X.curry _⦋1⦌) 0 c = objMap (homSpaceArrow X p p) f)
    (hg : endObj (X.curry _⦋1⦌) 1 c = objMap (homSpaceArrow X p p) g) :
    ∃ u : (twoHom X f g).Obj, objMap (doubleArrowMap X f g) u = c := by
  obtain ⟨d, hd⟩ := exists_homSpace_vertex X p p ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)) c
    ((h₀ _).elim _ _) ((h₀ _).elim _ _)
  have key : ∀ (i : Fin 2) (e : (oneHom X p p).Obj),
      endObj (X.curry _⦋1⦌) i c = objMap (homSpaceArrow X p p) e →
        endObj (X.homSpace p p) i d = e := fun i e he =>
    homSpaceArrow_injective X hX _ _ _
      ((endObj_objMap (homSpaceArrow X p p) i d).symm.trans ((congrArg _ hd).trans he))
  obtain ⟨u, hu⟩ := exists_homSpaceArrow (X.homSpace p p) d (key 0 f hf) (key 1 g hg)
  exact ⟨u, (congrArg _ hu).trans hd⟩

/-- Over one object, a vertex of the space of all 3-morphisms with ends `f` and `g`, and `u` and `v`
between them, is a 3-morphism from `u` to `v`. -/
theorem exists_threeHom {f g : (oneHom X p p).Obj} (u v : (twoHom X f g).Obj)
    (c : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hf : HasEnd (X.curry _⦋1⦌) arrowIndex 0 c (objMap (homSpaceArrow X p p) f))
    (hg : HasEnd (X.curry _⦋1⦌) arrowIndex 1 c (objMap (homSpaceArrow X p p) g))
    (hu : endObj ((X.curry _⦋1⦌).curry _⦋1⦌) 0 c = objMap (doubleArrowMap X f g) u)
    (hv : endObj ((X.curry _⦋1⦌).curry _⦋1⦌) 1 c = objMap (doubleArrowMap X f g) v) :
    ∃ s : ((twoHom X f g).homSpace u v).Obj,
      objMap ((curryMap (doubleArrowMap X f g)).app (op ⦋1⦌))
        (objMap (homSpaceArrow (twoHom X f g) u v) s) = c := by
  let φ := homSpaceArrow X p p
  obtain ⟨d, hd⟩ := exists_homSpace_vertex X p p ((consFunctor 1).obj (⦋1⦌, arrowIndex)) c
    ((h₀ _).elim _ _) ((h₀ _).elim _ _)
  have key : ∀ (i : Fin 2) (e : (oneHom X p p).Obj),
      HasEnd (X.curry _⦋1⦌) arrowIndex i c (objMap (homSpaceArrow X p p) e) →
        HasEnd (X.homSpace p p) arrowIndex i d e := by
    intro i e he
    let θ : (consFunctor 1).obj (⦋0⦌, arrowIndex) ⟶ (consFunctor 1).obj (⦋1⦌, arrowIndex) :=
      (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
        ((⦋0⦌, arrowIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, arrowIndex))
    refine homSpaceArrow_injective X hX p p (op ((consFunctor 1).obj (⦋0⦌, arrowIndex))) ?_
    exact (congrArg (fun t => t.app (op ⦋0⦌) d) (φ.naturality θ.op)).trans
      ((congrArg (((X.curry _⦋1⦌).map θ.op).app (op ⦋0⦌)) hd).trans (Eq.trans he
        (congrArg (fun t => t.app (op ⦋0⦌) e) (φ.naturality
          (toZero ((consFunctor 1).obj (⦋0⦌, arrowIndex))).op)).symm))
  obtain ⟨e, he⟩ := exists_homSpace_vertex (X.homSpace p p) f g arrowIndex d (key 0 f hf)
    (key 1 g hg)
  have hc : objMap ((curryMap (doubleArrowMap X f g)).app (op ⦋1⦌)) e = c :=
    (congrArg ((φ.app (op ((consFunctor 1).obj (⦋1⦌, arrowIndex)))).app (op ⦋0⦌)) he).trans hd
  have key' : ∀ (i : Fin 2) (r : (twoHom X f g).Obj),
      endObj ((X.curry _⦋1⦌).curry _⦋1⦌) i c = objMap (doubleArrowMap X f g) r →
        endObj (twoHom X f g) i e = r := fun i r hr =>
    doubleArrowMap_injective X hX p f g ((endObj_objMap (doubleArrowMap X f g) i e).symm.trans
      ((congrArg _ hc).trans hr))
  obtain ⟨s, hs⟩ := exists_homSpaceArrow (twoHom X f g) e (key' 0 u hu) (key' 1 v hv)
  exact ⟨s, (congrArg _ hs).trans hc⟩

end Lift

section Cells

variable {M : Type w} [AddCommMonoid M] {m : Fin 3 → SimplexCategory}

/-- The value of a cell on a box: `0` on the object, `a` on the 1-morphisms at its ends, `x` on the
2-morphisms at its ends and `z` on the cell. -/
def cellValue (a x : ℕ → M) (z : M) (B : GridBox m) : M :=
  if B.lo 0 = B.hi 0 then 0 else if B.lo 1 = B.hi 1 then a (B.lo 1) else
    if B.lo 2 = B.hi 2 then x (B.lo 2) else z

/-- The values obey the laws of absorbing cells when every element absorbs the earlier ones. -/
theorem isAbsorbing_cellValue (hM : ∀ x : M, x + x = x) {a x : ℕ → M} {z : M}
    (hx : ∀ s v, x s + a v = x s) (hz : ∀ s, z + x s = z) (hm : ∀ i, (m i).len ≤ 1) :
    IsAbsorbing M (cellValue a x z : GridBox m → M) := by
  have hza : ∀ v, z + a v = z := fun v => by
    conv_lhs => rw [← hz 0, add_assoc, hx, hz]
  -- a cell absorbs its faces
  have key : ∀ (i : Fin 3) (B F : GridBox m), F.lo i = F.hi i →
      (F.lo i = B.lo i ∨ F.lo i = B.hi i) → (∀ j ≠ i, F.lo j = B.lo j ∧ F.hi j = B.hi j) →
      cellValue a x z B + cellValue a x z F = cellValue a x z B := by
    intro i B F hF hFB h
    by_cases h0 : F.lo 0 = F.hi 0
    · have e : cellValue a x z F = 0 := if_pos h0
      rw [e, add_zero]
    have e0 : i ≠ 0 → ¬ B.lo 0 = B.hi 0 := fun hi => by
      rwa [← (h 0 hi.symm).1, ← (h 0 hi.symm).2]
    fin_cases i
    · exact absurd hF h0
    · have hF' : F.lo 1 = F.hi 1 := hF
      have hFB' : F.lo 1 = B.lo 1 ∨ F.lo 1 = B.hi 1 := hFB
      have e : cellValue a x z F = a (F.lo 1) := (if_neg h0).trans (if_pos hF')
      rw [e, cellValue, if_neg (e0 (by decide))]
      split_ifs with h1
      · rw [← h1, or_self] at hFB'
        rw [hFB', hM]
      · exact hx _ _
      · exact hza _
    · have hF' : F.lo 2 = F.hi 2 := hF
      have hFB' : F.lo 2 = B.lo 2 ∨ F.lo 2 = B.hi 2 := hFB
      have h1 := h 1 (by decide)
      rw [cellValue, cellValue, if_neg h0, if_neg (e0 (by decide)), h1.1, h1.2, if_pos hF']
      split_ifs with h1 h2
      · exact hM _
      · rw [← h2, or_self] at hFB'
        rw [hFB', hM]
      · exact hz _
  refine ⟨fun B i h0 hB => ?_, fun i B L R h₁ h₂ h₃ h₄ h₅ => ?_, fun i B B' hB hj => ?_⟩
  · obtain rfl : i = 0 := Fin.ext h0
    exact if_pos hB
  · have hL := congrFun h₂
    have hR := congrFun h₃
    have hi := hm i
    by_cases hLi : L.lo i = L.hi i
    · have hRB : R = B := GridBox.ext (funext fun j => by
        by_cases hj : j = i
        · subst hj
          rw [← h₁, ← hLi, hL]
        · exact h₅ j hj) h₃
      rw [hRB, add_comm]
      exact (key i B L hLi (Or.inl (hL i)) fun j hj => ⟨hL j, h₄ j hj⟩).symm
    · have hRi : R.lo i = R.hi i := by
        have l₁ : (L.lo i : ℕ) ≤ L.hi i := L.le i
        have l₂ : (R.lo i : ℕ) ≤ R.hi i := R.le i
        have l₃ : (R.hi i : ℕ) < (m i).len + 1 := (R.hi i).2
        have l₄ : (L.lo i : ℕ) ≠ L.hi i := fun h => hLi (Fin.ext h)
        have l₅ : (L.hi i : ℕ) = R.lo i := congrArg Fin.val h₁
        exact Fin.ext (by omega)
      have hLB : L = B := GridBox.ext h₂ (funext fun j => by
        by_cases hj : j = i
        · subst hj
          rw [h₁, hRi, hR]
        · exact h₄ j hj)
      rw [hLB]
      exact (key i B R hRi (Or.inr (hRi.trans (hR i))) fun j hj => ⟨h₅ j hj, hR j⟩).symm
  · have h0 := hj 0 (Fin.zero_le _)
    fin_cases i
    · have e : B.lo 0 = B.hi 0 := hB
      exact (if_pos e).trans (if_pos (h0.1.symm.trans (e.trans h0.2))).symm
    · have e : B.lo 1 = B.hi 1 := hB
      have h1 := hj 1 le_rfl
      rw [cellValue, cellValue, h0.1, h0.2, if_pos e, ← h1.1, ← h1.2, if_pos e]
    · have h1 := hj 1 (by decide)
      have h2 := hj 2 le_rfl
      rw [cellValue, cellValue, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- Boxes that are degenerate in the first direction have the value zero. -/
theorem subsingleton_absorbing (hm : (m 0).len = 0) : Subsingleton (absorbing M m) :=
  ⟨fun G H => Subtype.ext (funext fun B => by
    have h : B.lo 0 = B.hi 0 := Fin.ext (by
      have l₁ : (B.lo 0 : ℕ) < (m 0).len + 1 := (B.lo 0).2
      have l₂ : (B.hi 0 : ℕ) < (m 0).len + 1 := (B.hi 0).2
      omega)
    rw [G.2.eq_zero B 0 rfl h, H.2.eq_zero B 0 rfl h])⟩

/-- The first of two elements at the vertex `0`, the second at the others. -/
def ends (a b : M) (v : ℕ) : M := if v = 0 then a else b

/-- The index of 1-morphisms. -/
abbrev indexOne : Fin 3 → SimplexCategory := (consFunctor 2).obj (⦋1⦌, zeroIndex 2)

/-- The index of 2-morphisms. -/
abbrev indexTwo : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))

/-- The index of 3-morphisms. -/
abbrev indexThree : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- The index of 1-morphisms has lengths at most one. -/
theorem len_indexOne (i : Fin 3) : (indexOne i).len ≤ 1 := by
  fin_cases i <;> decide

/-- The index of 2-morphisms has lengths at most one. -/
theorem len_indexTwo (i : Fin 3) : (indexTwo i).len ≤ 1 := by
  fin_cases i <;> decide

/-- The index of 3-morphisms has lengths at most one. -/
theorem len_indexThree (i : Fin 3) : (indexThree i).len ≤ 1 := by
  fin_cases i <;> decide

variable (M) in
/-- The only object. -/
def pt : ((gamma 3 M).obj (1 : ℕ)).Obj := fun _ => (0 : absorbing M _)

/-- The levels over the objects are points. -/
theorem subsingleton_gamma_obj (K : Fin 3 → SimplexCategory) (hK : (K 0).len = 0) :
    Subsingleton ((((gamma 3 M).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :=
  have := subsingleton_absorbing (M := M) hK
  inferInstanceAs (Subsingleton (Fin 1 → absorbing M K))

variable (hM : ∀ x : M, x + x = x)

include hM in
/-- A sum absorbs its summands. -/
theorem add_eq_of_eq_add {u v w : M} (h : u = v + w) : u + v = u := by
  rw [h, add_right_comm, hM]

/-- A cell with given elements, to which those of its source and target are added. -/
def cell (hm : ∀ i, (m i).len ≤ 1) (a b x y z : M) : absorbing M m :=
  ⟨cellValue (ends a b) (fun s => a + b + ends x y s) (a + b + x + y + z),
    isAbsorbing_cellValue hM
      (fun s v => add_eq_of_eq_add hM (w := ends b a v + ends x y s) (by
        unfold ends
        split_ifs <;> abel))
      (fun s => add_eq_of_eq_add hM (w := ends y x s + z) (by
        unfold ends
        split_ifs <;> abel)) hm⟩

section Values

variable (hm : ∀ i, (m i).len ≤ 1) {a b x y z : M} {B : GridBox m}

/-- The value of a cell on a box that is degenerate in the second direction. -/
theorem cell_apply_of_lo_one_eq (h : B.lo 1 = B.hi 1) :
    (cell hM hm a b x y z).1 B = if B.lo 0 = B.hi 0 then 0 else ends a b (B.lo 1) := by
  simp only [cell, cellValue, if_pos h]

/-- The value of a cell on a box that is degenerate in the third direction. -/
theorem cell_apply_of_lo_two_eq (h : B.lo 2 = B.hi 2) :
    (cell hM hm a b x y z).1 B = if B.lo 0 = B.hi 0 then 0 else
      if B.lo 1 = B.hi 1 then ends a b (B.lo 1) else a + b + ends x y (B.lo 2) := by
  simp only [cell, cellValue, if_pos h]

end Values

/-- The vertex of a 1-morphism. -/
def vertexOne (a : M) : (((gamma 3 M).obj (1 : ℕ)).curry _⦋1⦌).Obj :=
  fun _ => cell hM len_indexOne a a 0 0 0

/-- The vertex of a 2-morphism. -/
def vertexTwo (a b x : M) : ((((gamma 3 M).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj :=
  fun _ => cell hM len_indexTwo a b x x 0

/-- The vertex of a 3-morphism. -/
def vertexThree (a b x y z : M) :
    (((((gamma 3 M).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj :=
  fun _ => cell hM len_indexThree a b x y z

/-- The ends of the vertex of a 2-morphism. -/
theorem endObj_vertexTwo (a b x : M) (i : Fin 2) :
    endObj (((gamma 3 M).obj (1 : ℕ)).curry _⦋1⦌) i (vertexTwo hM a b x) =
      vertexOne hM (ends a b i) := by
  let θ : indexOne ⟶ indexTwo := (consFunctor 2).map ((𝟙 _, endIndex 1 i) :
    ((⦋1⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
      (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
  have h : (mon 3 M).map θ.op (cell hM len_indexTwo a b x x 0) =
      cell hM len_indexOne (ends a b i) (ends a b i) 0 0 0 := by
    refine Subtype.ext (funext fun B => ?_)
    have hB : B.lo 1 = B.hi 1 := Subsingleton.elim (α := Fin 1) _ _
    refine (cell_apply_of_lo_one_eq hM len_indexTwo (B := B.map θ) rfl).trans
      (Eq.trans ?_ (cell_apply_of_lo_one_eq hM len_indexOne hB).symm)
    exact if_congr Iff.rfl rfl (ite_self _).symm
  exact funext fun _ => h

/-- The ends of the vertex of a 3-morphism. -/
theorem endObj_vertexThree (a b x y z : M) (i : Fin 2) :
    endObj ((((gamma 3 M).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌) i (vertexThree hM a b x y z) =
      vertexTwo hM a b (ends x y i) := by
  let θ : indexTwo ⟶ indexThree := (consFunctor 2).map ((𝟙 _, (consFunctor 1).map
      ((𝟙 _, endIndex 0 i) : ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋1⦌, arrowIndex))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) :
      SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋1⦌, arrowIndex)))
  have h : (mon 3 M).map θ.op (cell hM len_indexThree a b x y z) =
      cell hM len_indexTwo a b (ends x y i) (ends x y i) 0 := by
    refine Subtype.ext (funext fun B => ?_)
    have hB : B.lo 2 = B.hi 2 := Subsingleton.elim (α := Fin 1) _ _
    refine (cell_apply_of_lo_two_eq hM len_indexThree (B := B.map θ) rfl).trans
      (Eq.trans ?_ (cell_apply_of_lo_two_eq hM len_indexTwo hB).symm)
    exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (congrArg (a + b + ·) (ite_self _).symm))
  exact funext fun _ => h

/-- The ends of the vertex of a 3-morphism in the direction of 2-morphisms are degenerate. -/
theorem hasEnd_vertexThree (a b x y z : M) (i : Fin 2) :
    HasEnd (((gamma 3 M).obj (1 : ℕ)).curry _⦋1⦌) arrowIndex i (vertexThree hM a b x y z)
      (vertexOne hM (ends a b i)) := by
  let θ : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, arrowIndex)) ⟶ indexThree :=
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      ((⦋0⦌, arrowIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, arrowIndex))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋0⦌, arrowIndex)) :
      SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋1⦌, arrowIndex)))
  let η : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, arrowIndex)) ⟶ indexOne :=
    (consFunctor 2).map ((𝟙 _, toZero _) : ((⦋1⦌, (consFunctor 1).obj (⦋0⦌, arrowIndex)) :
      SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 2))
  have h : (mon 3 M).map θ.op (cell hM len_indexThree a b x y z) =
      (mon 3 M).map η.op (cell hM len_indexOne (ends a b i) (ends a b i) 0 0 0) := by
    refine Subtype.ext (funext fun B => ?_)
    refine (cell_apply_of_lo_one_eq hM len_indexThree (B := B.map θ) rfl).trans
      (Eq.trans ?_ (cell_apply_of_lo_one_eq hM len_indexOne (B := B.map η) rfl).symm)
    exact if_congr Iff.rfl rfl (ite_self _).symm
  exact funext fun _ => h

/-- The vertex of a 1-morphism is one. -/
theorem exists_one (a : M) : ∃ f : (oneHom ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)).Obj,
    objMap (homSpaceArrow ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) f = vertexOne hM a :=
  exists_homSpaceArrow _ _ ((subsingleton_gamma_obj _ rfl).elim _ _)
    ((subsingleton_gamma_obj _ rfl).elim _ _)

/-- The 1-morphism with the element `a`. -/
noncomputable def one (a : M) : (oneHom ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)).Obj :=
  (exists_one hM a).choose

/-- The vertex under the 1-morphism with the element `a`. -/
theorem objMap_one (a : M) :
    objMap (homSpaceArrow ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) (one hM a) = vertexOne hM a :=
  (exists_one hM a).choose_spec

/-- The vertex of a 2-morphism is one, between the 1-morphisms at its ends. -/
theorem exists_two (a b x : M) :
    ∃ u : (twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)).Obj,
      objMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)) u =
        vertexTwo hM a b x :=
  exists_twoHom _ (fun _ => hasConstantPaths_discrete _) (pt M)
    (fun _ => subsingleton_gamma_obj _ rfl) _ _ _
    ((endObj_vertexTwo hM a b x 0).trans (objMap_one hM a).symm)
    ((endObj_vertexTwo hM a b x 1).trans (objMap_one hM b).symm)

/-- The 2-morphism with the element `x`, to which those of its source and target are added. -/
noncomputable def two (a b x : M) :
    (twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)).Obj :=
  (exists_two hM a b x).choose

/-- The vertex under the 2-morphism with the element `x`. -/
theorem objMap_two (a b x : M) :
    objMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)) (two hM a b x) =
      vertexTwo hM a b x :=
  (exists_two hM a b x).choose_spec

/-- The vertex of a 3-morphism is one, between the 2-morphisms at its ends. -/
theorem exists_three (a b x y z : M) :
    ∃ s : ((twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)).homSpace (two hM a b x)
        (two hM a b y)).Obj,
      objMap ((curryMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b))).app
        (op ⦋1⦌)) (objMap (homSpaceArrow (twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a)
          (one hM b)) (two hM a b x) (two hM a b y)) s) = vertexThree hM a b x y z :=
  exists_threeHom _ (fun _ => hasConstantPaths_discrete _) (pt M)
    (fun _ => subsingleton_gamma_obj _ rfl) _ _ _
    ((hasEnd_vertexThree hM a b x y z 0).trans (congrArg _ (objMap_one hM a).symm))
    ((hasEnd_vertexThree hM a b x y z 1).trans (congrArg _ (objMap_one hM b).symm))
    ((endObj_vertexThree hM a b x y z 0).trans (objMap_two hM a b x).symm)
    ((endObj_vertexThree hM a b x y z 1).trans (objMap_two hM a b y).symm)

/-- The 3-morphism with the element `z`, to which those of its source and target are added. -/
noncomputable def three (a b x y z : M) :
    ((twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)).homSpace (two hM a b x)
        (two hM a b y)).Obj :=
  (exists_three hM a b x y z).choose

/-- The vertex under the 3-morphism with the element `z`. -/
theorem objMap_three (a b x y z : M) :
    objMap ((curryMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b))).app
      (op ⦋1⦌)) (objMap (homSpaceArrow (twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b))
        (two hM a b x) (two hM a b y)) (three hM a b x y z)) = vertexThree hM a b x y z :=
  (exists_three hM a b x y z).choose_spec

end Cells

end TensorCat.AbsorbingLabels
