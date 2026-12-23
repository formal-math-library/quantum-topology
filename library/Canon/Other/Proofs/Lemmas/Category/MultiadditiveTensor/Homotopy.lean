import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Map
import Mathlib.Algebra.Homology.Homotopy

/-!
# Tensor products along multiadditive functors respect homotopy

Homotopic chain maps in each variable give homotopic tensor products, so tensor products of
homotopy equivalent complexes of finite length are homotopy equivalent.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace HomologicalComplex

universe v u

variable {C₀ : Type u} [Category.{v} C₀] [Preadditive C₀] {K L : CochainComplex (Mat_ C₀) ℤ}
  {f g : K ⟶ L}

/-- The two products of a homotopy with the differentials add up to the difference of the maps,
entry by entry between any two degrees. -/
theorem sum_d_comp_add_sum_comp_d [Fintype (Σ s, (K.X s).ι)] [Fintype (Σ s, (L.X s).ι)]
    (h : Homotopy f g) (a : Σ s, (K.X s).ι) (c : Σ s, (L.X s).ι) :
    (∑ b : Σ s, (K.X s).ι, K.d a.1 b.1 a.2 b.2 ≫ h.hom b.1 c.1 b.2 c.2) +
      (∑ b : Σ s, (L.X s).ι, h.hom a.1 b.1 a.2 b.2 ≫ L.d b.1 c.1 b.2 c.2) + homEntry g a c =
      homEntry f a c := by
  obtain ⟨r, i⟩ := a
  obtain ⟨t, k⟩ := c
  rw [sum_entry_comp (K := K) (L := K) (P := L) (fun s => K.d r s) (fun s => h.hom s t) (r + 1)
      (fun s hs => K.shape _ _ (show ¬r + 1 = s from Ne.symm hs)) i k,
    sum_entry_comp (K := K) (L := L) (P := L) (fun s => h.hom r s) (fun s => L.d s t) (r - 1)
      (fun s hs => h.zero _ _ (show ¬s + 1 = r from fun e => hs (by omega))) i k]
  dsimp only [homEntry]
  by_cases e : r = t
  · subst e
    rw [degreeMatrix_self, degreeMatrix_self]
    refine Eq.trans ?_ (congrFun (congrFun (h.comm r).symm i) k)
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (r - 1) r from sub_add_cancel r 1)]
    rfl
  · rw [degreeMatrix_of_ne _ e, degreeMatrix_of_ne _ e,
      h.zero (r + 1) t (show ¬t + 1 = r + 1 from fun e' => e (by omega)),
      L.shape (r - 1) t (show ¬r - 1 + 1 = t from fun e' => e (by omega)), comp_zero, comp_zero]
    show (0 : (K.X r).X i ⟶ (L.X t).X k) + 0 + 0 = 0
    simp

end HomologicalComplex

namespace CategoryTheory.Functor

universe v v' u u'

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E] (F : (∀ i, C i) ⥤ E) [F.IsMultiadditive]
  {K L : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, K i ⟶ L i) (i : Fin d) {g : K i ⟶ L i}
  (h : Homotopy (f i) g)

omit h in
/-- Three images of families that agree off one variable add up to the image of their sum there. -/
theorem map_add_add_of_eq_off {X Y : ∀ j, C j} (φ₁ φ₂ φ₃ φ₀ : X ⟶ Y)
    (hoff : ∀ j ≠ i, φ₁ j = φ₀ j ∧ φ₂ j = φ₀ j ∧ φ₃ j = φ₀ j)
    (hi : φ₁ i + φ₂ i + φ₃ i = φ₀ i) : F.map φ₁ + F.map φ₂ + F.map φ₃ = F.map φ₀ := by
  have hupd : ∀ φ : X ⟶ Y, (∀ j ≠ i, φ j = φ₀ j) → φ = Function.update φ₀ i (φ i) := fun φ hφ => by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
    · rw [Function.update_of_ne hj, hφ j hj]
  rw [hupd φ₁ fun j hj => (hoff j hj).1, hupd φ₂ fun j hj => (hoff j hj).2.1,
    hupd φ₃ fun j hj => (hoff j hj).2.2, ← IsMultiadditive.map_update_add,
    ← IsMultiadditive.map_update_add, hi, Function.update_eq_self]

/-- The matrices of a homotopy in one variable and chain maps in the others. -/
def homotopyMatrix : ∀ j (a : Σ s, ((K j).X s).ι) (b : Σ s, ((L j).X s).ι),
    ((K j).X a.1).X a.2 ⟶ ((L j).X b.1).X b.2 :=
  Function.update (fun j => homEntry (f j)) i fun a b => h.hom a.1 b.1 a.2 b.2

/-- The family of entries of a homotopy in one variable and chain maps in the others. -/
def homotopyFamily (x : ∀ j, Σ s, ((K j).X s).ι) (y : ∀ j, Σ s, ((L j).X s).ι) :
    tensorSummand K x ⟶ tensorSummand L y :=
  fun j => homotopyMatrix f i h j (x j) (y j)

/-- An entry of the homotopy of a tensor product: the image of the homotopy in one variable and
chain maps in the others, signed by the total degree before that variable. -/
def homotopyEntry (x : ∀ j, Σ s, ((K j).X s).ι) (y : ∀ j, Σ s, ((L j).X s).ι) :
    F.obj (tensorSummand K x) ⟶ F.obj (tensorSummand L y) :=
  (∑ j ∈ Finset.Iio i, (x j).1).negOnePow •
    F.map (homotopyFamily f i h x y)

/-- A non-zero entry of the homotopy lowers the degree in its variable by one and keeps the
others. -/
theorem eq_or_homotopyMatrix_eq_zero (x : ∀ j, Σ s, ((K j).X s).ι)
    (y : ∀ j, Σ s, ((L j).X s).ι) :
    (∀ j, (y j).1 = (x j).1 + (if j = i then -1 else 0)) ∨
      F.map (homotopyFamily f i h x y) = 0 := by
  refine F.eq_or_map_eq_zero _ _ fun j hj => ?_
  rcases eq_or_ne j i with rfl | hji
  · rw [if_pos rfl] at hj
    simp only [homotopyFamily, homotopyMatrix, Function.update_self]
    rw [h.zero _ _ (show ¬(y j).1 + 1 = (x j).1 from fun e => hj (by omega))]
    rfl
  · rw [if_neg hji, add_zero] at hj
    simp only [homotopyFamily, homotopyMatrix, Function.update_of_ne hji]
    exact homEntry_of_ne _ (Ne.symm hj)

theorem homotopyEntry_eq_zero {r : ℤ} {x : ∀ j, Σ s, ((K j).X s).ι}
    {y : ∀ j, Σ s, ((L j).X s).ι} (hx : ∑ j, (x j).1 = r) (hy : ∑ j, (y j).1 + 1 ≠ r) :
    F.homotopyEntry f i h x y = 0 := by
  rcases F.eq_or_homotopyMatrix_eq_zero f i h x y with hd | h0
  · refine absurd ?_ hy
    simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← hx]
    omega
  · rw [homotopyEntry, h0]
    exact smul_zero _

theorem negOnePow_smul_homotopy (k : Fin d) (x : ∀ j, Σ s, ((K j).X s).ι)
    (y : ∀ j, Σ s, ((L j).X s).ι) :
    (∑ j ∈ Finset.Iio k, (y j).1).negOnePow •
        F.map (homotopyFamily f i h x y) =
      (∑ j ∈ Finset.Iio k, (x j).1 + if i < k then 1 else 0).negOnePow •
        F.map (homotopyFamily f i h x y) := by
  rcases F.eq_or_homotopyMatrix_eq_zero f i h x y with hd | h0
  · congr 1
    simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Iio]
    rw [Int.negOnePow_eq_iff]
    split_ifs <;> simp
  · simp [h0]

/-- For two different variables the differential in one commutes with the homotopy in the other. -/
theorem sum_d_homotopy_comm [∀ j, Fintype (Σ s, ((K j).X s).ι)]
    [∀ j, Fintype (Σ s, ((L j).X s).ι)] {k : Fin d} (hk : k ≠ i)
    (x : ∀ j, Σ s, ((K j).X s).ι) (z : ∀ j, Σ s, ((L j).X s).ι) :
    ∑ y, F.map (tensorFamily K k x y : _ ⟶ _) ≫
        F.map (homotopyFamily f i h y z) =
      ∑ y, F.map (homotopyFamily f i h x y) ≫ F.map (tensorFamily L k y z : _ ⟶ _) := by
  refine (F.sum_map_comp_map
    (fun j a c => if j = k then differentialEntry K j a c else identityEntry K j a c)
    (homotopyMatrix f i h) x z).trans (Eq.trans ?_ (F.sum_map_comp_map (homotopyMatrix f i h)
      (fun j a c => if j = k then differentialEntry L j a c else identityEntry L j a c) x z).symm)
  refine congrArg F.map (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte, homotopyMatrix, Function.update_of_ne hk, differentialEntry]
    refine (sum_d_comp_homEntry (f j) (x j) (z j)).trans (Eq.trans ?_
      (sum_homEntry_comp (f j) (x j) (z j) fun s => (L j).d s (z j).1).symm)
    rw [(f j).comm]
  · simp only [if_neg hj]
    exact (sum_identityEntry_comp_map j (x j) fun b => homotopyMatrix f i h j b (z j)).trans
      (sum_map_comp_identityEntry j (z j) fun b => homotopyMatrix f i h j (x j) b).symm

/-- The homotopy and the differential in its variable give the difference of the maps. -/
theorem sum_d_homotopy_add [∀ j, Fintype (Σ s, ((K j).X s).ι)]
    [∀ j, Fintype (Σ s, ((L j).X s).ι)]
    (x : ∀ j, Σ s, ((K j).X s).ι) (z : ∀ j, Σ s, ((L j).X s).ι) :
    (∑ y, F.map (tensorFamily K i x y : _ ⟶ _) ≫
        F.map (homotopyFamily f i h y z)) +
      (∑ y, F.map (homotopyFamily f i h x y) ≫ F.map (tensorFamily L i y z : _ ⟶ _)) +
      F.mapEntry K L (Function.update f i g) x z = F.mapEntry K L f x z := by
  refine (congrArg₂ (fun u v => u + v + F.mapEntry K L (Function.update f i g) x z)
    (F.sum_map_comp_map
      (fun j a c => if j = i then differentialEntry K j a c else identityEntry K j a c)
      (homotopyMatrix f i h) x z)
    (F.sum_map_comp_map (homotopyMatrix f i h)
      (fun j a c => if j = i then differentialEntry L j a c else identityEntry L j a c) x z)).trans
    (F.map_add_add_of_eq_off (X := tensorSummand K x) (Y := tensorSummand L z) i _ _ _ _
      (fun j hj => ⟨?_, ?_, ?_⟩) ?_)
  · simp only [if_neg hj, homotopyMatrix, Function.update_of_ne hj]
    exact sum_identityEntry_comp_map j (x j) fun b => homEntry (f j) b (z j)
  · simp only [if_neg hj, homotopyMatrix, Function.update_of_ne hj]
    exact sum_map_comp_identityEntry j (z j) fun b => homEntry (f j) (x j) b
  · simp only [Function.update_of_ne hj]
    rfl
  · simp only [↓reduceIte, homotopyMatrix, Function.update_self, differentialEntry]
    exact sum_d_comp_add_sum_comp_d h (x i) (z i)

variable [∀ j, Finite (Σ s, ((K j).X s).ι)] [∀ j, Finite (Σ s, ((L j).X s).ι)]

/-- The homotopy of tensor products that a homotopy in one variable gives. -/
def homotopyHom (r s : ℤ) : (F.tensorComplex K).X r ⟶ (F.tensorComplex L).X s :=
  fun x y => F.homotopyEntry f i h x.1 y.1

/-- A homotopy in one variable gives one between the tensor products. -/
def tensorHomotopy : Homotopy (F.tensorMap f) (F.tensorMap (Function.update f i g)) where
  hom := F.homotopyHom f i h
  zero r s hrs := Mat_.hom_ext _ _ fun x y =>
    F.homotopyEntry_eq_zero f i h x.2 fun e => hrs (y.2 ▸ e)
  comm r := by
    let : ∀ j, Fintype (Σ s, ((K j).X s).ι) := fun j => Fintype.ofFinite _
    let : ∀ j, Fintype (Σ s, ((L j).X s).ι) := fun j => Fintype.ofFinite _
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (r - 1) r from sub_add_cancel r 1)]
    refine Mat_.hom_ext _ _ fun x z => ?_
    have key : ∀ (s : ℤ) (hs : s + 1 = r) (y : ((F.tensorComplex L).X s).ι),
        (F.tensorComplex L).d s r y z = F.tensorEntry L y.1 z.1 := by
      rintro s rfl y
      exact F.tensorComplex_d_apply L s y z
    show F.mapEntry K L f x.1 z.1 =
      (∑ y, (F.tensorComplex K).d r (r + 1) x y ≫ F.homotopyEntry f i h y.1 z.1 :
          F.obj (tensorSummand K x.1) ⟶ F.obj (tensorSummand L z.1)) +
        (∑ y : ((F.tensorComplex L).X (r - 1)).ι,
          F.homotopyEntry f i h x.1 y.1 ≫ (F.tensorComplex L).d (r - 1) r y z :
          F.obj (tensorSummand K x.1) ⟶ F.obj (tensorSummand L z.1)) +
        F.mapEntry K L (Function.update f i g) x.1 z.1
    simp only [tensorComplex_d_apply, key (r - 1) (sub_add_cancel r 1)]
    refine Eq.trans ?_
        (congrArg₂ (fun a b => a + b + F.mapEntry K L (Function.update f i g) x.1 z.1)
      (F.sum_degree_eq (L := K) (r + 1)
        (fun y => F.tensorEntry K x.1 y ≫ F.homotopyEntry f i h y z.1)
        fun y hy => by rw [F.tensorEntry_eq_zero x.2 hy, zero_comp]).symm
      (F.sum_degree_eq (L := L) (r - 1)
        (fun y => F.homotopyEntry f i h x.1 y ≫ F.tensorEntry L y z.1)
        fun y hy => by
          rw [F.homotopyEntry_eq_zero f i h x.2 fun e => hy (by omega), zero_comp]).symm)
    let ε : Fin d → ℤ := fun k => ∑ j ∈ Finset.Iio k, (x.1 j).1
    have hleft : ∑ y, F.tensorEntry K x.1 y ≫ F.homotopyEntry f i h y z.1 =
        ∑ k, (ε k + ε i + if k < i then 1 else 0).negOnePow •
          ∑ y, F.map (tensorFamily K k x.1 y : _ ⟶ _) ≫
            F.map (homotopyFamily f i h y z.1) := by
      simp only [tensorEntry, homotopyEntry, Preadditive.sum_comp, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
      calc _ = (ε k).negOnePow • ((∑ j ∈ Finset.Iio i, (y j).1).negOnePow •
            F.map (tensorFamily K k x.1 y : _ ⟶ _)) ≫ F.map (homotopyFamily f i h y z.1) := by
              simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, ε]
              exact congrArg _ rfl |>.trans (smul_comm _ _ _)
        _ = _ := by
              rw [negOnePow_smul_map]
              simp only [Units.smul_def, Preadditive.zsmul_comp, smul_smul, add_assoc,
                Int.negOnePow_add, Units.val_mul, ε]
    have hright : ∑ y, F.homotopyEntry f i h x.1 y ≫ F.tensorEntry L y z.1 =
        ∑ k, (ε k + ε i + if i < k then 1 else 0).negOnePow •
          ∑ y, F.map (homotopyFamily f i h x.1 y) ≫
            F.map (tensorFamily L k y z.1 : _ ⟶ _) := by
      simp only [tensorEntry, homotopyEntry, Preadditive.comp_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
      calc _ = (ε i).negOnePow • ((∑ j ∈ Finset.Iio k, (y j).1).negOnePow •
            F.map (homotopyFamily f i h x.1 y)) ≫
            F.map (tensorFamily L k y z.1 : _ ⟶ _) := by
              simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, ε]
              exact smul_comm _ _ _
        _ = _ := by
              rw [negOnePow_smul_homotopy]
              simp only [Units.smul_def, Preadditive.zsmul_comp, smul_smul,
                Int.negOnePow_add, Units.val_mul, ε]
              congr 1
              ring
    rw [hleft, hright, ← Finset.sum_add_distrib, Finset.sum_eq_single i (fun k _ hk => ?_)
      fun h' => absurd (Finset.mem_univ i) h']
    · simp only [lt_irrefl, ↓reduceIte, add_zero, Int.negOnePow_even _ (Even.add_self (ε i)),
        one_smul]
      exact (F.sum_d_homotopy_add f i h x.1 z.1).symm
    · rw [F.sum_d_homotopy_comm f i h hk]
      rcases lt_or_gt_of_ne hk with hlt | hlt
      · simp [hlt, hlt.not_gt, Int.negOnePow_succ]
      · simp [hlt, hlt.not_gt, Int.negOnePow_succ]

end CategoryTheory.Functor

namespace CategoryTheory.Functor

universe v v' u u'

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E] (F : (∀ i, C i) ⥤ E) [F.IsMultiadditive]
  {K L : ∀ i, CochainComplex (Mat_ (C i)) ℤ} [∀ j, Finite (Σ s, ((K j).X s).ι)]
  [∀ j, Finite (Σ s, ((L j).X s).ι)]

/-- Homotopies in all variables give one between the tensor products. -/
theorem nonempty_homotopy_tensorMap (f g : ∀ i, K i ⟶ L i)
    (h : ∀ i, Homotopy (f i) (g i)) : Nonempty (Homotopy (F.tensorMap f) (F.tensorMap g)) := by
  suffices ∀ s : Finset (Fin d),
      Nonempty (Homotopy (F.tensorMap f) (F.tensorMap fun j => if j ∈ s then g j else f j)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Homotopy.ofEq (congrArg F.tensorMap (funext fun j => by simp))⟩
  | insert a t ha ih =>
    let u : ∀ j, K j ⟶ L j := fun j => if j ∈ t then g j else f j
    refine ⟨ih.some.trans ((F.tensorHomotopy u a ((Homotopy.ofEq (if_neg ha)).trans (h a))).trans
      (Homotopy.ofEq (congrArg F.tensorMap (funext fun j => ?_))))⟩
    rcases eq_or_ne j a with rfl | hj
    · simp
    · simp [u, hj]

/-- Homotopy equivalent complexes have homotopy equivalent tensor products. -/
def tensorHomotopyEquiv (e : ∀ i, HomotopyEquiv (K i) (L i)) :
    HomotopyEquiv (F.tensorComplex K) (F.tensorComplex L) where
  hom := F.tensorMap fun i => (e i).hom
  inv := F.tensorMap fun i => (e i).inv
  homotopyHomInvId := (Homotopy.ofEq (F.tensorMap_comp _ _).symm).trans
    ((F.nonempty_homotopy_tensorMap _ _ fun i => (e i).homotopyHomInvId).some.trans
      (Homotopy.ofEq F.tensorMap_id))
  homotopyInvHomId := (Homotopy.ofEq (F.tensorMap_comp _ _).symm).trans
    ((F.nonempty_homotopy_tensorMap _ _ fun i => (e i).homotopyInvHomId).some.trans
      (Homotopy.ofEq F.tensorMap_id))

end CategoryTheory.Functor

end
