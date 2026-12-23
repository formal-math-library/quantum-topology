import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Models.FurtherTheory.SetCentres.Total
import Canon.Models.FoundationalLemmas.RegularBimoduleOpposite
import Mathlib.GroupTheory.EckmannHilton

/-!
# Eckmann–Hilton for algebras with several multiplications in sets

An algebra with `n` compatible multiplications in sets, with the cartesian product as each of the
`n` tensor products, is a functor from the opposite of `Δⁿ` to families of sets.  Its restriction to
the plane of two axes is a double simplicial set that satisfies the Segal condition in both
directions, so the two multiplications agree and are commutative.

## Main definitions and results

* `FurtherNotions.EckmannHilton.comm_of_segal`: the two multiplications of a double simplicial set.
* `FurtherNotions.EckmannHilton.HasMultiplication A k M`: the monoid `M` is `A` with its `k`-th
  multiplication.
* `FurtherNotions.EckmannHilton.mul_comm_of_isDeltaAlg`: one of several compatible multiplications is
  commutative.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat FoundationalLemmas
open scoped CategoryTheory.Prod

namespace FurtherNotions.EckmannHilton

universe u

/-! ### Double simplicial sets with two multiplications -/

section Double

variable (H : (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type)

/-- The maps of a composite. -/
theorem map_map {x y z : SimplexCategory × SimplexCategory} (f : x ⟶ y) (g : y ⟶ z)
    (h : x ⟶ z) (e : f ≫ g = h) (w : H.obj (op z)) :
    H.map f.op (H.map g.op w) = H.map h.op w := by
  subst e
  exact (Functor.map_comp_apply H g.op f.op w).symm

variable {H}

/-- Two composites that agree have the same maps. -/
theorem map_eq_map {x y z y' : SimplexCategory × SimplexCategory} {f : x ⟶ y} {g : y ⟶ z}
    {f' : x ⟶ y'} {g' : y' ⟶ z} (e : f ≫ g = f' ≫ g') (w : H.obj (op z)) :
    H.map f.op (H.map g.op w) = H.map f'.op (H.map g'.op w) :=
  (map_map H f g _ e w).trans (map_map H f' g' _ rfl w).symm

/-- The map of a retraction undoes that of its section. -/
theorem map_eq_self {x y : SimplexCategory × SimplexCategory} {f : x ⟶ y} {g : y ⟶ x}
    (e : f ≫ g = 𝟙 x) (w : H.obj (op x)) : H.map f.op (H.map g.op w) = w :=
  (map_map H f g _ e w).trans (Functor.map_id_apply H _ w)

/-- The maps in the two directions commute. -/
theorem map_swap {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (w : H.obj (op (a', b'))) :
    H.map (f ×ₘ 𝟙 b).op (H.map (𝟙 a' ×ₘ g).op w) =
      H.map (𝟙 a ×ₘ g).op (H.map (f ×ₘ 𝟙 b').op w) := by
  refine map_eq_map ?_ w
  exact Prod.hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.id_comp g).trans (Category.comp_id g).symm)

/-- **Eckmann–Hilton** for a double simplicial set whose values at `([2], b)` and `(a, [2])` are
pairs of edges and whose values at `([0], [1])` and `([1], [0])` are points: pairs of edges that
differ by their order have the same composite. -/
theorem comm_of_segal
    (h₁ : ∀ b, Function.Bijective fun w : H.obj (op (⦋2⦌, b)) =>
      (H.map (SimplexCategory.δ 2 ×ₘ 𝟙 b).op w, H.map (SimplexCategory.δ 0 ×ₘ 𝟙 b).op w))
    (h₂ : ∀ a, Function.Bijective fun w : H.obj (op (a, ⦋2⦌)) =>
      (H.map (𝟙 a ×ₘ SimplexCategory.δ 2).op w, H.map (𝟙 a ×ₘ SimplexCategory.δ 0).op w))
    (h₁' : Subsingleton (H.obj (op (⦋0⦌, ⦋1⦌)))) (h₂' : Subsingleton (H.obj (op (⦋1⦌, ⦋0⦌))))
    (e₁ : H.obj (op (⦋0⦌, ⦋1⦌))) (e₂ : H.obj (op (⦋1⦌, ⦋0⦌)))
    {z z' : H.obj (op (⦋2⦌, ⦋1⦌))}
    (h : H.map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋1⦌).op z = H.map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋1⦌).op z')
    (h' : H.map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋1⦌).op z = H.map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋1⦌).op z') :
    H.map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋1⦌).op z = H.map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋1⦌).op z' := by
  let eA := Equiv.ofBijective _ (h₁ ⦋1⦌)
  let eB := Equiv.ofBijective _ (h₂ ⦋1⦌)
  let m := fun x y => H.map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋1⦌).op (eA.symm (x, y))
  let n := fun x y => H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 1).op (eB.symm (x, y))
  have hm : ∀ z {x y}, H.map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋1⦌).op z = x →
      H.map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋1⦌).op z = y →
        m x y = H.map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋1⦌).op z := by
    rintro z _ _ rfl rfl
    exact congrArg _ (eA.symm_apply_apply z)
  have hn : ∀ z {x y}, H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 2).op z = x →
      H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 0).op z = y →
        n x y = H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 1).op z := by
    rintro z _ _ rfl rfl
    exact congrArg _ (eB.symm_apply_apply z)
  have ids : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ ∧
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ ∧
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ ∧
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ ∧
      SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 0 =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ 1 ∧
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 1 =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ := ids
  have j₁ : ∀ x, H.map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋1⦌).op
      (H.map (SimplexCategory.σ 0 ×ₘ 𝟙 ⦋1⦌).op x) =
        H.map (SimplexCategory.σ 0 ×ₘ 𝟙 ⦋1⦌).op e₁ := fun x => by
    refine Eq.trans (map_eq_map (f' := SimplexCategory.σ 0 ×ₘ 𝟙 ⦋1⦌)
      (g' := SimplexCategory.δ 1 ×ₘ 𝟙 ⦋1⦌) ?_ x) (congrArg _ (h₁'.elim _ e₁))
    exact Prod.hom_ext i₅ rfl
  have j₂ : ∀ x, H.map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋1⦌).op
      (H.map (SimplexCategory.σ 1 ×ₘ 𝟙 ⦋1⦌).op x) =
        H.map (SimplexCategory.σ 0 ×ₘ 𝟙 ⦋1⦌).op e₁ := fun x => by
    refine Eq.trans (map_eq_map (f' := SimplexCategory.σ 0 ×ₘ 𝟙 ⦋1⦌)
      (g' := SimplexCategory.δ 0 ×ₘ 𝟙 ⦋1⦌) ?_ x) (congrArg _ (h₁'.elim _ e₁))
    exact Prod.hom_ext i₆ rfl
  have j₃ : ∀ x, H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 2).op
      (H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.σ 0).op x) =
        H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.σ 0).op e₂ := fun x => by
    refine Eq.trans (map_eq_map (f' := 𝟙 ⦋1⦌ ×ₘ SimplexCategory.σ 0)
      (g' := 𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 1) ?_ x) (congrArg _ (h₂'.elim _ e₂))
    exact Prod.hom_ext rfl i₅
  have j₄ : ∀ x, H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 0).op
      (H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.σ 1).op x) =
        H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.σ 0).op e₂ := fun x => by
    refine Eq.trans (map_eq_map (f' := 𝟙 ⦋1⦌ ×ₘ SimplexCategory.σ 0)
      (g' := 𝟙 ⦋1⦌ ×ₘ SimplexCategory.δ 0) ?_ x) (congrArg _ (h₂'.elim _ e₂))
    exact Prod.hom_ext rfl i₆
  have um : EckmannHilton.IsUnital m (H.map (SimplexCategory.σ 0 ×ₘ 𝟙 ⦋1⦌).op e₁) :=
    { left_id := fun x => (hm _ (j₁ x) (map_eq_self (Prod.hom_ext i₄ rfl) x)).trans
        (map_eq_self (Prod.hom_ext i₃ rfl) x)
      right_id := fun x => (hm _ (map_eq_self (Prod.hom_ext i₁ rfl) x) (j₂ x)).trans
        (map_eq_self (Prod.hom_ext i₂ rfl) x) }
  have un : EckmannHilton.IsUnital n (H.map (𝟙 ⦋1⦌ ×ₘ SimplexCategory.σ 0).op e₂) :=
    { left_id := fun x => (hn _ (j₃ x) (map_eq_self (Prod.hom_ext rfl i₄) x)).trans
        (map_eq_self (Prod.hom_ext rfl i₃) x)
      right_id := fun x => (hn _ (map_eq_self (Prod.hom_ext rfl i₁) x) (j₄ x)).trans
        (map_eq_self (Prod.hom_ext rfl i₂) x) }
  have key : Std.Commutative m := EckmannHilton.mul_comm un um fun a b c d => by
    obtain ⟨w, hw⟩ := (h₁ ⦋2⦌).2 (eB.symm (a, c), eB.symm (b, d))
    obtain ⟨hw₁, hw₂⟩ := Prod.ext_iff.1 hw
    obtain ⟨ha, hc⟩ := Prod.ext_iff.1 (eB.apply_symm_apply (a, c))
    obtain ⟨hb, hd⟩ := Prod.ext_iff.1 (eB.apply_symm_apply (b, d))
    have l := hn (H.map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋2⦌).op w)
      ((map_swap _ _ w).symm.trans (hm _
        ((map_swap _ _ w).trans ((congrArg _ hw₁).trans ha))
        ((map_swap _ _ w).trans ((congrArg _ hw₂).trans hb))).symm)
      ((map_swap _ _ w).symm.trans (hm _
        ((map_swap _ _ w).trans ((congrArg _ hw₁).trans hc))
        ((map_swap _ _ w).trans ((congrArg _ hw₂).trans hd))).symm)
    have r := hm (H.map (𝟙 ⦋2⦌ ×ₘ SimplexCategory.δ 1).op w)
      ((map_swap _ _ w).trans (congrArg _ hw₁)) ((map_swap _ _ w).trans (congrArg _ hw₂))
    exact l.trans ((map_swap _ _ w).symm.trans r.symm)
  refine (hm z rfl rfl).symm.trans (Eq.trans ?_ (hm z' rfl rfl))
  rw [h, h']
  exact key.comm _ _

end Double

/-! ### Two axes of `Δⁿ` -/

section Plane

variable {n : ℕ}

/-- The functor used in the coordinate `j` by the inclusion of the plane of the axes `k` and
`l`. -/
def planeFactor (k l j : Fin n) : SimplexCategory × SimplexCategory ⥤ SimplexCategory :=
  if j = k then CategoryTheory.Prod.fst _ _ else if j = l then CategoryTheory.Prod.snd _ _ else
    (Functor.const _).obj ⦋1⦌

/-- A functor to `Δⁿ` given by its coordinates. -/
def ofCoordinates {J : Type*} [Category* J] (Φ : Fin n → (J ⥤ SimplexCategory)) :
    J ⥤ DeltaN.{u} n where
  obj x := DeltaN.of fun j => (Φ j).obj x
  map f := fun j => (Φ j).map f
  map_id x := funext fun j => (Φ j).map_id x
  map_comp f g := funext fun j => (Φ j).map_comp f g

/-- The inclusion of the plane of the axes `k` and `l` of `Δⁿ`. -/
abbrev plane (k l : Fin n) : SimplexCategory × SimplexCategory ⥤ DeltaN.{u} n :=
  ofCoordinates (planeFactor k l)

/-- The first axis of the plane. -/
def firstAxis : DeltaN.{u} 1 ⥤ SimplexCategory × SimplexCategory where
  obj x := (x.shape 0, ⦋1⦌)
  map f := f 0 ×ₘ 𝟙 ⦋1⦌
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The first axis of the plane of the axes `k` and `l` is the axis `k`. -/
theorem firstAxis_comp_plane (k l : Fin n) :
    firstAxis.{u} ⋙ plane.{u} k l = DeltaN.incl k := by
  have key : ∀ j, firstAxis.{u} ⋙ planeFactor k l j =
      (firstAxis.{u} ⋙ CategoryTheory.Prod.fst _ _) ⋙ DeltaN.inclFactor k j := fun j => by
    unfold planeFactor DeltaN.inclFactor
    split_ifs <;> rfl
  exact congrArg ofCoordinates (funext key)

/-- The coordinate on the first axis. -/
theorem planeFactor_fst (k l : Fin n) : planeFactor k l k = CategoryTheory.Prod.fst _ _ :=
  if_pos rfl

/-- The coordinate on the second axis. -/
theorem planeFactor_snd {k l : Fin n} (h : k ≠ l) :
    planeFactor k l l = CategoryTheory.Prod.snd _ _ :=
  (if_neg h.symm).trans (if_pos rfl)

/-- The coordinates off the two axes. -/
theorem planeFactor_of_ne {k l j : Fin n} (hk : j ≠ k) (hl : j ≠ l) :
    planeFactor k l j = (Functor.const _).obj ⦋1⦌ :=
  (if_neg hk).trans (if_neg hl)

/-- A pair of inclusions of sub-intervals is an inert morphism of the plane. -/
theorem isInert_plane {k l : Fin n} (h : k ≠ l) {x y : SimplexCategory × SimplexCategory}
    {f : x ⟶ y} (h₁ : IsInertMap f.1) (h₂ : IsInertMap f.2) :
    DeltaN.IsInert ((plane.{u} k l).map f) := by
  intro j
  have key : ∀ P Q : SimplexCategory × SimplexCategory ⥤ SimplexCategory, P = Q →
      IsInertMap (Q.map f) → IsInertMap (P.map f) := by
    rintro P _ rfl hP
    exact hP
  rcases eq_or_ne j k with rfl | hk
  · exact key _ _ (planeFactor_fst j l) h₁
  rcases eq_or_ne j l with rfl | hl
  · exact key _ _ (planeFactor_snd h) h₂
  · exact key _ _ (planeFactor_of_ne hk hl) fun i => (Nat.zero_add _).symm

/-- An inert morphism keeps the cells in its range. -/
theorem cut_map_ne_none_iff {X Y : DeltaN.{u} n} {f : X ⟶ Y} (hf : DeltaN.IsInert f)
    (c : DeltaN.Cell Y.shape) :
    (DeltaN.cut n).map f.op (DeltaN.cellEquiv Y.shape c) ≠ none ↔
      ∀ j, ((f j).toOrderHom 0 : ℕ) ≤ c j ∧ (c j : ℕ) < (f j).toOrderHom (Fin.last _) := by
  rw [Ne, DeltaN.cut_map_eq_none_iff, not_forall_not]
  constructor
  · rintro ⟨d, hd⟩ j
    have h₁ := (Fin.le_def.1 ((f j).toOrderHom.monotone (Fin.zero_le (d j).castSucc))).trans
      (Fin.le_def.1 (hd j).1)
    have h₂ := (Fin.le_def.1 (hd j).2).trans
      (Fin.le_def.1 ((f j).toOrderHom.monotone (Fin.le_last (d j).succ)))
    rw [Fin.val_succ] at h₂
    exact ⟨h₁, h₂⟩
  · intro h
    have hl : ∀ j, ((f j).toOrderHom (Fin.last _) : ℕ) =
        (f j).toOrderHom 0 + (X.down j).len := fun j => hf j _
    have hd : ∀ j, (c j : ℕ) - (f j).toOrderHom 0 < (X.down j).len := fun j => by
      have := h j
      have := hl j
      omega
    refine ⟨fun j => ⟨_, hd j⟩, fun j => ?_⟩
    have h₁ := hf j (Fin.castSucc ⟨_, hd j⟩)
    have h₂ := hf j (Fin.succ ⟨_, hd j⟩)
    have := h j
    rw [Fin.le_def, Fin.le_def, h₁, h₂]
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

/-- In the plane of two axes the cells in the range of an inert morphism are kept. -/
theorem cut_map_plane_ne_none_iff {k l : Fin n} (h : k ≠ l)
    {x y : SimplexCategory × SimplexCategory} {f : x ⟶ y} (h₁ : IsInertMap f.1)
    (h₂ : IsInertMap f.2) (c : DeltaN.Cell ((plane.{u} k l).obj y).shape) :
    (DeltaN.cut n).map ((plane.{u} k l).map f).op (DeltaN.cellEquiv _ c) ≠ none ↔
      ((f.1.toOrderHom 0 : ℕ) ≤ c k ∧ (c k : ℕ) < f.1.toOrderHom (Fin.last _)) ∧
        (f.2.toOrderHom 0 : ℕ) ≤ c l ∧ (c l : ℕ) < f.2.toOrderHom (Fin.last _) := by
  have key : ∀ P Q : SimplexCategory × SimplexCategory ⥤ SimplexCategory, P = Q → ∀ i : ℕ,
      ((P.map f).toOrderHom 0 : ℕ) ≤ i ∧ i < (P.map f).toOrderHom (Fin.last _) ↔
        ((Q.map f).toOrderHom 0 : ℕ) ≤ i ∧ i < (Q.map f).toOrderHom (Fin.last _) := by
    rintro P _ rfl i
    rfl
  refine (cut_map_ne_none_iff (isInert_plane h h₁ h₂) c).trans
    ⟨fun H => ⟨(key _ _ (planeFactor_fst k l) _).1 (H k), (key _ _ (planeFactor_snd h) _).1 (H l)⟩,
      fun H j => ?_⟩
  rcases eq_or_ne j k with rfl | hk
  · exact (key _ _ (planeFactor_fst j l) _).2 H.1
  rcases eq_or_ne j l with rfl | hl
  · exact (key _ _ (planeFactor_snd h) _).2 H.2
  · refine (key _ _ (planeFactor_of_ne hk hl) _).2 ⟨Nat.zero_le _, ?_⟩
    have hc : (c j : ℕ) < ((planeFactor k l j).obj y).len := (c j).isLt
    rwa [planeFactor_of_ne hk hl] at hc

/-- The coordinate of a cell on the first axis. -/
theorem cell_fst_lt (k l : Fin n) {y : SimplexCategory × SimplexCategory}
    (c : DeltaN.Cell ((plane.{u} k l).obj y).shape) : (c k : ℕ) < y.1.len := by
  have hc : (c k : ℕ) < ((planeFactor k l k).obj y).len := (c k).isLt
  rwa [planeFactor_fst] at hc

/-- The coordinate of a cell on the second axis. -/
theorem cell_snd_lt {k l : Fin n} (h : k ≠ l) {y : SimplexCategory × SimplexCategory}
    (c : DeltaN.Cell ((plane.{u} k l).obj y).shape) : (c l : ℕ) < y.2.len := by
  have hc : (c l : ℕ) < ((planeFactor k l l).obj y).len := (c l).isLt
  rwa [planeFactor_snd h] at hc

end Plane

/-! ### Algebras with several multiplications in sets -/

section Values

open FurtherTheory.SetCentres

variable {n : ℕ} {F : (DeltaN.{1} n)ᵒᵖ ⥤ TypeProd}

/-- Two inert morphisms to `Y` that divide its cells among them make the value at `Y` a product. -/
theorem bijective_pair (hF : F ⋙ TypeProd.index = DeltaN.cut n)
    (hb : ∀ {X Y : DeltaN.{1} n} (f : X ⟶ Y), DeltaN.IsInert f → ∀ j,
      Function.Bijective ((F.map f.op).map j)) {X Y : DeltaN.{1} n} (f : Fin 2 → (X ⟶ Y))
    (hf : ∀ i, DeltaN.IsInert (f i)) (hc : ∀ c : DeltaN.Cell Y.shape,
      ∃! i, (DeltaN.cut n).map (f i).op (DeltaN.cellEquiv _ c) ≠ none) :
    Function.Bijective fun w : (F ⋙ total).obj (op Y) =>
      ((F ⋙ total).map (f 0).op w, (F ⋙ total).map (f 1).op w) := by
  have key : ∀ T, F ⋙ TypeProd.index = T →
      (∀ i : Fin (T.obj (op Y)).card, ∃! k, T.map (f k).op i ≠ none) →
        ∀ i, ∃! k, (F.map (f k).op).index i ≠ none := by
    rintro _ rfl h
    exact h
  have h := bijective_total (fun i => F.map (f i).op) (fun i => hb (f i) (hf i))
    (key _ hF fun i => by
      obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv Y.shape).surjective i
      exact hc c)
  exact (finTwoArrowEquiv _).bijective.comp h

/-- The value at an object without cells is a point. -/
theorem nonempty_unique (hF : F ⋙ TypeProd.index = DeltaN.cut n) {Y : DeltaN.{1} n}
    (hY : IsEmpty (DeltaN.Cell Y.shape)) : Nonempty (Unique ((F ⋙ total).obj (op Y))) := by
  have key : ∀ T, F ⋙ TypeProd.index = T → IsEmpty (Fin (T.obj (op Y)).card) →
      IsEmpty (Fin (F.obj (op Y)).card) := by
    rintro _ rfl h
    exact h
  have := key _ hF (DeltaN.cellEquiv Y.shape).symm.isEmpty
  exact ⟨inferInstanceAs (Unique (∀ i, (F.obj (op Y)).mem i))⟩

/-- Of two complementary conditions exactly one holds. -/
theorem existsUnique_fin_two {P : Fin 2 → Prop} (h : P 1 ↔ ¬ P 0) : ∃! i, P i := by
  by_cases h₀ : P 0
  · refine ⟨0, h₀, fun i hi => ?_⟩
    fin_cases i
    · rfl
    · exact absurd h₀ (h.1 hi)
  · refine ⟨1, h.2 h₀, fun i hi => ?_⟩
    fin_cases i
    · exact absurd hi h₀
    · rfl

/-- The multiplication in the direction of the axis `k` is commutative, if there is another axis
`l`. -/
theorem comm_of_isInert_bijective (hF : F ⋙ TypeProd.index = DeltaN.cut n)
    (hb : ∀ {X Y : DeltaN.{1} n} (f : X ⟶ Y), DeltaN.IsInert f → ∀ j,
      Function.Bijective ((F.map f.op).map j)) {k l : Fin n} (hkl : k ≠ l)
    {z z' : (F ⋙ total).obj (op ((plane k l).obj (⦋2⦌, ⦋1⦌)))}
    (h : (F ⋙ total).map ((plane k l).map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋1⦌)).op z =
      (F ⋙ total).map ((plane k l).map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋1⦌)).op z')
    (h' : (F ⋙ total).map ((plane k l).map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋1⦌)).op z =
      (F ⋙ total).map ((plane k l).map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋1⦌)).op z') :
    (F ⋙ total).map ((plane k l).map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋1⦌)).op z =
      (F ⋙ total).map ((plane k l).map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋1⦌)).op z' := by
  have hi₂ : IsInertMap (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌) := fun i => by fin_cases i <;> rfl
  have hi₀ : IsInertMap (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌) := fun i => by fin_cases i <;> rfl
  have hid : ∀ a, IsInertMap (𝟙 a) := fun a i => (Nat.zero_add _).symm
  obtain ⟨u₁⟩ := nonempty_unique hF (Y := (plane k l).obj (⦋0⦌, ⦋1⦌))
    ⟨fun c => Nat.not_lt_zero _ (cell_fst_lt k l c)⟩
  obtain ⟨u₂⟩ := nonempty_unique hF (Y := (plane k l).obj (⦋1⦌, ⦋0⦌))
    ⟨fun c => Nat.not_lt_zero _ (cell_snd_lt hkl c)⟩
  refine comm_of_segal (H := (plane k l).op ⋙ F ⋙ total) (fun b => ?_) (fun a => ?_)
    u₁.instSubsingleton u₂.instSubsingleton u₁.default u₂.default h h'
  · refine bijective_pair hF hb (fun i => (plane k l).map
      (![SimplexCategory.δ 2, SimplexCategory.δ 0] i ×ₘ 𝟙 b))
      (fun i => isInert_plane hkl ?_ (hid b)) fun c => existsUnique_fin_two
        ((cut_map_plane_ne_none_iff hkl hi₀ (hid b) c).trans
        (Iff.trans ?_ (not_congr (cut_map_plane_ne_none_iff hkl hi₂ (hid b) c)).symm))
    · fin_cases i
      exacts [hi₂, hi₀]
    · have h₁ := cell_fst_lt k l c
      have h₂ := cell_snd_lt hkl c
      change (1 ≤ (c k : ℕ) ∧ (c k : ℕ) < 2) ∧ 0 ≤ (c l : ℕ) ∧ (c l : ℕ) < b.len ↔
        ¬ ((0 ≤ (c k : ℕ) ∧ (c k : ℕ) < 1) ∧ 0 ≤ (c l : ℕ) ∧ (c l : ℕ) < b.len)
      change (c k : ℕ) < 2 at h₁
      change (c l : ℕ) < b.len at h₂
      omega
  · refine bijective_pair hF hb (fun i => (plane k l).map
      (𝟙 a ×ₘ ![SimplexCategory.δ 2, SimplexCategory.δ 0] i))
      (fun i => isInert_plane hkl (hid a) ?_) fun c => existsUnique_fin_two
        ((cut_map_plane_ne_none_iff hkl (hid a) hi₀ c).trans
        (Iff.trans ?_ (not_congr (cut_map_plane_ne_none_iff hkl (hid a) hi₂ c)).symm))
    · fin_cases i
      exacts [hi₂, hi₀]
    · have h₁ := cell_fst_lt k l c
      have h₂ := cell_snd_lt hkl c
      change (0 ≤ (c k : ℕ) ∧ (c k : ℕ) < a.len) ∧ 1 ≤ (c l : ℕ) ∧ (c l : ℕ) < 2 ↔
        ¬ ((0 ≤ (c k : ℕ) ∧ (c k : ℕ) < a.len) ∧ 0 ≤ (c l : ℕ) ∧ (c l : ℕ) < 1)
      change (c k : ℕ) < a.len at h₁
      change (c l : ℕ) < 2 at h₂
      omega

/-- The restriction to the axis `k` has a commutative multiplication, if there is another axis. -/
theorem comm_incl (hF : F ⋙ TypeProd.index = DeltaN.cut n)
    (hb : ∀ {X Y : DeltaN.{1} n} (f : X ⟶ Y), DeltaN.IsInert f → ∀ j,
      Function.Bijective ((F.map f.op).map j)) {k l : Fin n} (hkl : k ≠ l)
    {z z' : ((DeltaN.incl k).op ⋙ F ⋙ total).obj (op (DeltaN.of fun _ => ⦋2⦌))}
    (h : ((DeltaN.incl k).op ⋙ F ⋙ total).map (cellArrow 0) z =
      ((DeltaN.incl k).op ⋙ F ⋙ total).map (cellArrow 1) z')
    (h' : ((DeltaN.incl k).op ⋙ F ⋙ total).map (cellArrow 1) z =
      ((DeltaN.incl k).op ⋙ F ⋙ total).map (cellArrow 0) z') :
    ((DeltaN.incl k).op ⋙ F ⋙ total).map mulArrow z =
      ((DeltaN.incl k).op ⋙ F ⋙ total).map mulArrow z' := by
  have key : ∀ J : DeltaN.{1} 1 ⥤ DeltaN.{1} n, firstAxis ⋙ plane k l = J →
      ∀ z z' : (J.op ⋙ F ⋙ total).obj (op (DeltaN.of fun _ => ⦋2⦌)),
        (J.op ⋙ F ⋙ total).map (cellArrow 0) z = (J.op ⋙ F ⋙ total).map (cellArrow 1) z' →
        (J.op ⋙ F ⋙ total).map (cellArrow 1) z = (J.op ⋙ F ⋙ total).map (cellArrow 0) z' →
          (J.op ⋙ F ⋙ total).map mulArrow z = (J.op ⋙ F ⋙ total).map mulArrow z' := by
    rintro _ rfl z z' h h'
    exact comm_of_isInert_bijective hF hb hkl h h'
  exact key _ (firstAxis_comp_plane k l) z z' h h'

/-- A monoid whose functor on intervals is the restriction to an axis is commutative, if there is
another axis. -/
theorem mul_comm_of_iso (hF : F ⋙ TypeProd.index = DeltaN.cut n)
    (hb : ∀ {X Y : DeltaN.{1} n} (f : X ⟶ Y), DeltaN.IsInert f → ∀ j,
      Function.Bijective ((F.map f.op).map j)) {k l : Fin n} (hkl : k ≠ l)
    {M : Type} [Monoid M] (e : (DeltaN.incl k).op ⋙ F ≅ monoidFamily M) (a b : M) :
    a * b = b * a := by
  let e' : (DeltaN.incl k).op ⋙ F ⋙ total ≅ monoidFamily M ⋙ total :=
    Functor.isoWhiskerRight e total
  have hcell : ∀ (i : Fin 2) (v : Fin 2 → M),
      (monoidFamily M ⋙ total).map (cellArrow i) v = fun _ => v i := fun i v =>
    funext fun j : Fin 1 => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact fibreMul_eq_of_unique (M := M) (fun c _ => v c) ((cut_cellArrow i i).2 rfl)
        fun c h => (cut_cellArrow i c).1 h
  have hmul : ∀ v : Fin 2 → M, (monoidFamily M ⋙ total).map mulArrow v = fun _ => v 0 * v 1 :=
    fun v => funext fun j : Fin 1 => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact fibreMul_pair (R := M) _ cut_mulArrow fun c _ => v c
  have nat : ∀ {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) (v : (monoidFamily M ⋙ total).obj x),
      ((DeltaN.incl k).op ⋙ F ⋙ total).map f (e'.inv.app x v) =
        e'.inv.app y ((monoidFamily M ⋙ total).map f v) := fun f v =>
    (NatTrans.naturality_apply e'.inv f v).symm
  let v : (monoidFamily M ⋙ total).obj (op (DeltaN.of fun _ => ⦋2⦌)) := (![a, b] : Fin 2 → M)
  let w : (monoidFamily M ⋙ total).obj (op (DeltaN.of fun _ => ⦋2⦌)) := (![b, a] : Fin 2 → M)
  have h := comm_incl hF hb hkl
    ((nat (cellArrow 0) v).trans ((congrArg _ ((hcell 0 _).trans (hcell 1 ![b, a]).symm)).trans
      (nat (cellArrow 1) w).symm))
    ((nat (cellArrow 1) v).trans ((congrArg _ ((hcell 1 _).trans (hcell 0 ![b, a]).symm)).trans
      (nat (cellArrow 0) w).symm))
  have h' := (e'.app (op (DeltaN.of fun _ => ⦋1⦌))).toEquiv.symm.injective
    ((nat mulArrow v).symm.trans (h.trans (nat mulArrow w)))
  exact congrFun ((hmul ![a, b]).symm.trans (h'.trans (hmul ![b, a]))) (0 : Fin 1)

/-- The monoid `M` is the set underlying an algebra `A` with its `k`-th multiplication: the
restriction of `A` to the axis `k` is the algebra of `M` over intervals, up to isomorphism. -/
def HasMultiplication (A : NDelta.{1} n ⟶ pullback TypeProd.proj (NDelta.cut.{1} n)) (k : Fin n)
    (M : Type) [Monoid M] : Prop :=
  Nonempty ((DeltaN.incl k).op ⋙ functorOfNerveMap (A ≫ pullback.fst _ _) ≅ monoidFamily M)

/-- The axis of `Δ` is all of it. -/
def inclIso : DeltaN.incl.{u} (0 : Fin 1) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => {
    hom := Fin.cases (𝟙 (X.shape 0)) fun i => i.elim0
    inv := Fin.cases (𝟙 (X.shape 0)) fun i => i.elim0
    hom_inv_id := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Category.id_comp (𝟙 (X.shape 0))
    inv_hom_id := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Category.id_comp (𝟙 (X.shape 0)) }) fun f => funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm

/-- The one multiplication of the algebra of a monoid over intervals is that of the monoid. -/
theorem hasMultiplication_monoidDeltaMap (M : Type) [Monoid M] :
    HasMultiplication (monoidDeltaMap M) 0 M :=
  ⟨Functor.isoWhiskerLeft _ (eqToIso (NerveCone.nerveMap_injective
    ((nerveMap_functorOfNerveMap _).trans (monoidDeltaMap_fst M)))) ≪≫
      Functor.isoWhiskerRight (NatIso.op inclIso.symm) (monoidFamily M)⟩

/-- **Eckmann–Hilton.** Let `A` be an algebra with `n` compatible multiplications in sets, with the
cartesian product as each of the tensor products.  Each of its multiplications is commutative, if
there is another one. -/
theorem mul_comm_of_isDeltaAlg
    {A : NDelta.{1} n ⟶ pullback TypeProd.proj (NDelta.cut.{1} n)}
    (hA : IsDeltaAlg (𝟙 _) (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) A) {k l : Fin n}
    (hkl : k ≠ l) {M : Type} [Monoid M] (hM : HasMultiplication A k M) (a b : M) :
    a * b = b * a := by
  obtain ⟨e⟩ := hM
  have hφ : nerveMap (functorOfNerveMap (A ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} n))) =
      A ≫ pullback.fst _ _ := nerveMap_functorOfNerveMap _
  refine mul_comm_of_iso (NerveCone.nerveMap_injective ?_) (fun {X Y} f hf j => ?_) hkl e a b
  · exact (congrArg (· ≫ TypeProd.proj) hφ).trans ((Category.assoc _ _ _).trans
      ((congrArg (A ≫ ·) pullback.condition).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ NDelta.cut n) hA.1).trans (Category.id_comp _)))))
  · refine (TypeProd.isCoCartesianEdge_mk₁_iff _).1 ?_ j
    have h := isCoCartesianEdge_app_of_isPullback TypeProd.index (IsPullback.of_hasPullback _ _)
      TypeProd.isCoCartesianFibration_proj
      (hA.2 (ComposableArrows.mk₁ f.op) (isCoCartesianEdge_id _) hf)
    rw [← nerveMap_app_mk₁, hφ]
    exact h

end Values

end FurtherNotions.EckmannHilton
