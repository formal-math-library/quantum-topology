import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Multiadditive functors and tensor products of complexes along them

A functor of several variables between preadditive categories which is additive in each variable
turns complexes of formal direct sums, of finite length, into one complex of formal direct sums,
by the rule for the multiple tensor product of complexes.
-/

open CategoryTheory

noncomputable section

namespace CategoryTheory.Functor

universe v v' u u'

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E]

/-- A functor of several variables between preadditive categories is multiadditive when, on
morphisms, it is additive in each variable, the other variables being held at any morphisms.


-/
class IsMultiadditive (F : (∀ i, C i) ⥤ E) : Prop where
  map_update_add : ∀ {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) (i : Fin d) (g g' : X i ⟶ Y i),
    F.map (Function.update f i (g + g') : X ⟶ Y) =
      F.map (Function.update f i g : X ⟶ Y) + F.map (Function.update f i g' : X ⟶ Y)

variable (F : (∀ i, C i) ⥤ E) [F.IsMultiadditive]

/-- The action of a multiadditive functor on the morphisms between two families of objects, as a
map linear over the integers in each variable. -/
def multiMap (X Y : ∀ i, C i) :
    MultilinearMap ℤ (fun i => X i ⟶ Y i) (F.obj X ⟶ F.obj Y) :=
  MultilinearMap.mk' (fun f => F.map (f : X ⟶ Y))
    (fun f i g g' => IsMultiadditive.map_update_add f i g g')
    fun f i c g =>
      (AddMonoidHom.mk' (fun g => F.map (Function.update f i g : X ⟶ Y))
        fun g g' => IsMultiadditive.map_update_add f i g g').map_zsmul c g

theorem map_eq_zero_of_coord {X Y : ∀ i, C i} {f : X ⟶ Y} (i : Fin d) (h : f i = 0) :
    F.map f = 0 :=
  (F.multiMap X Y).map_coord_zero i h

variable (K : ∀ i, CochainComplex (Mat_ (C i)) ℤ)

/-- The family of summands named by a choice of a degree and a summand in each complex. -/
def tensorSummand (x : ∀ i, Σ s, ((K i).X s).ι) : ∀ i, C i :=
  fun i => ((K i).X (x i).1).X (x i).2

/-- An entry of the differential of one of the complexes. -/
def differentialEntry (j : Fin d) (a b : Σ s, ((K j).X s).ι) :
    ((K j).X a.1).X a.2 ⟶ ((K j).X b.1).X b.2 :=
  (K j).d a.1 b.1 a.2 b.2

open scoped Classical in
/-- An entry of the identity matrix of all the summands of one of the complexes. -/
def identityEntry (j : Fin d) (a b : Σ s, ((K j).X s).ι) :
    ((K j).X a.1).X a.2 ⟶ ((K j).X b.1).X b.2 :=
  if h : a = b then eqToHom (by rw [h]) else 0

/-- The family of morphisms between two families of summands which is the differential entry at
the place `i` and the entries of identity matrices elsewhere. -/
def tensorFamily (i : Fin d) (x y : ∀ i, Σ s, ((K i).X s).ι) :
    ∀ j, tensorSummand K x j ⟶ tensorSummand K y j :=
  fun j => if j = i then differentialEntry K j (x j) (y j) else identityEntry K j (x j) (y j)

/-- One entry of the differential of the tensor product: the signed sum over the places of the
images of the differential there and identities elsewhere. -/
def tensorEntry (x y : ∀ i, Σ s, ((K i).X s).ι) :
    F.obj (tensorSummand K x) ⟶ F.obj (tensorSummand K y) :=
  ∑ i, (∑ j ∈ Finset.Iio i, (x j).1).negOnePow • F.map (tensorFamily K i x y : _ ⟶ _)

section Square

variable {K} {x y z : ∀ i, Σ s, ((K i).X s).ι} {i j : Fin d}

theorem tensorFamily_self (i : Fin d) :
    tensorFamily K i x y i = differentialEntry K i (x i) (y i) :=
  if_pos rfl

theorem tensorFamily_of_ne (h : j ≠ i) (hxy : x j ≠ y j) : tensorFamily K i x y j = 0 :=
  (if_neg h).trans (dif_neg hxy)

/-- A non-zero term raises the degree at its place by one and keeps the other places. -/
theorem eq_or_map_tensorFamily_eq_zero (i : Fin d) :
    (((x i).1 + 1 = (y i).1) ∧ ∀ j ≠ i, x j = y j) ∨
      F.map (tensorFamily K i x y : _ ⟶ _) = 0 := by
  by_cases hs : (x i).1 + 1 = (y i).1
  · by_cases h : ∀ j ≠ i, x j = y j
    · exact .inl ⟨hs, h⟩
    · simp only [not_forall] at h
      obtain ⟨j, hj, hxy⟩ := h
      exact .inr (F.map_eq_zero_of_coord j (tensorFamily_of_ne hj hxy))
  · refine .inr (F.map_eq_zero_of_coord i ?_)
    rw [tensorFamily_self]
    exact congrFun (congrFun ((K i).shape _ _ hs) _) _

variable [∀ i, Fintype (Σ s, ((K i).X s).ι)]

theorem sum_map_comp (i j : Fin d) :
    ∑ y, F.map (tensorFamily K i x y : _ ⟶ _) ≫ F.map (tensorFamily K j y z : _ ⟶ _) =
      F.multiMap (tensorSummand K x) (tensorSummand K z) fun k =>
        ∑ a : Σ s, ((K k).X s).ι,
          (if k = i then differentialEntry K k (x k) a else identityEntry K k (x k) a) ≫
          (if k = j then differentialEntry K k a (z k) else identityEntry K k a (z k)) := by
  classical
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun y _ => (F.map_comp _ _).symm

theorem sum_differentialEntry_comp (j : Fin d) (a c : Σ s, ((K j).X s).ι) :
    ∑ b, differentialEntry K j a b ≫ differentialEntry K j b c = 0 := by
  classical
  by_cases h : a.1 + 1 + 1 = c.1
  · have := congrFun (congrFun ((K j).d_comp_d a.1 (a.1 + 1) c.1) a.2) c.2
    rw [Mat_.comp_apply] at this
    refine Eq.trans ?_ this
    refine (Finset.sum_of_injOn
      (fun t : ((K j).X (a.1 + 1)).ι => (⟨a.1 + 1, t⟩ : Σ s, ((K j).X s).ι))
      (fun t _ t' _ e => eq_of_heq (Sigma.mk.inj e).2)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun b _ hb => ?_) fun _ _ => rfl).symm
    obtain ⟨s, t⟩ := b
    have hs : ¬(ComplexShape.up ℤ).Rel a.1 s := fun e => by
      obtain rfl : a.1 + 1 = s := e
      exact hb ⟨t, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
    rw [show differentialEntry K j a ⟨s, t⟩ = 0 from
      congrFun (congrFun ((K j).shape _ _ hs) _) _, Limits.zero_comp]
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : a.1 + 1 = b.1
    · rw [show differentialEntry K j b c = 0 from congrFun (congrFun ((K j).shape _ _
        (show ¬(b.1 + 1 = c.1) from hb ▸ h)) _) _, Limits.comp_zero]
    · rw [show differentialEntry K j a b = 0 from congrFun (congrFun ((K j).shape _ _ hb) _) _,
        Limits.zero_comp]

theorem sum_identityEntry_comp (j : Fin d) (a c : Σ s, ((K j).X s).ι) :
    ∑ b, identityEntry K j a b ≫ differentialEntry K j b c = differentialEntry K j a c := by
  rw [Fintype.sum_eq_single a fun b hb => by simp [identityEntry, Ne.symm hb]]
  simp [identityEntry]

theorem sum_comp_identityEntry (j : Fin d) (a c : Σ s, ((K j).X s).ι) :
    ∑ b, differentialEntry K j a b ≫ identityEntry K j b c = differentialEntry K j a c := by
  rw [Fintype.sum_eq_single c fun b hb => by simp [identityEntry, hb]]
  simp [identityEntry]

theorem sum_map_comp_self (i : Fin d) :
    ∑ y, F.map (tensorFamily K i x y : _ ⟶ _) ≫ F.map (tensorFamily K i y z : _ ⟶ _) = 0 := by
  rw [sum_map_comp]
  refine (F.multiMap _ _).map_coord_zero i ?_
  simp only [↓reduceIte]
  exact sum_differentialEntry_comp i _ _

theorem sum_map_comp_comm (h : i ≠ j) :
    ∑ y, F.map (tensorFamily K i x y : _ ⟶ _) ≫ F.map (tensorFamily K j y z : _ ⟶ _) =
      ∑ y, F.map (tensorFamily K j x y : _ ⟶ _) ≫ F.map (tensorFamily K i y z : _ ⟶ _) := by
  rw [sum_map_comp, sum_map_comp]
  congr 1
  funext k
  by_cases hi : k = i
  · subst hi
    simp only [↓reduceIte, h]
    exact (sum_comp_identityEntry (K := K) k _ _).trans (sum_identityEntry_comp k _ _).symm
  · by_cases hj : k = j
    · subst hj
      simp only [↓reduceIte, hi]
      exact (sum_identityEntry_comp (K := K) k _ _).trans (sum_comp_identityEntry k _ _).symm
    · simp [hi, hj]

omit [∀ i, Fintype (Σ s, ((K i).X s).ι)] in
/-- Before the place `j`, a non-zero term at the place `i` adds one to the sum of the degrees
exactly when `i < j`. -/
theorem negOnePow_smul_map (i j : Fin d) :
    (∑ k ∈ Finset.Iio j, (y k).1).negOnePow • F.map (tensorFamily K i x y : _ ⟶ _) =
      (∑ k ∈ Finset.Iio j, (x k).1 + if i < j then 1 else 0).negOnePow •
        F.map (tensorFamily K i x y : _ ⟶ _) := by
  obtain ⟨hs, hrest⟩ | h0 := F.eq_or_map_tensorFamily_eq_zero (x := x) (y := y) i
  · congr 2
    rw [show (if i < j then (1 : ℤ) else 0) = ∑ k ∈ Finset.Iio j, if k = i then 1 else 0 by
      simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hs]
    · simp [hk, hrest k hk]
  · simp [h0]

theorem sum_tensorEntry_comp (x z : ∀ i, Σ s, ((K i).X s).ι) :
    ∑ y, F.tensorEntry K x y ≫ F.tensorEntry K y z = 0 := by
  let ε : Fin d → ℤ := fun i => ∑ k ∈ Finset.Iio i, (x k).1
  let S : Fin d → Fin d → (F.obj (tensorSummand K x) ⟶ F.obj (tensorSummand K z)) := fun i j =>
    (ε i + ε j + if i < j then 1 else 0).negOnePow •
      ∑ y, F.map (tensorFamily K i x y : _ ⟶ _) ≫ F.map (tensorFamily K j y z : _ ⟶ _)
  have key : ∑ y, F.tensorEntry K x y ≫ F.tensorEntry K y z = ∑ i, ∑ j, S i j := by
    simp only [tensorEntry, Preadditive.sum_comp, S, Finset.smul_sum]
    simp only [Preadditive.comp_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    calc _ = (ε i).negOnePow • ((∑ k ∈ Finset.Iio j, (y k).1).negOnePow •
          F.map (tensorFamily K i x y : _ ⟶ _)) ≫ F.map (tensorFamily K j y z : _ ⟶ _) := by
            simp only [Units.smul_def, Preadditive.zsmul_comp,
              Preadditive.comp_zsmul]
            exact smul_comm _ _ _
      _ = _ := by
            rw [negOnePow_smul_map]
            simp only [Units.smul_def, Preadditive.zsmul_comp, smul_smul, add_assoc,
              Int.negOnePow_add, Units.val_mul, ε]
  rw [key, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    fun _ _ => rfl
  · rintro ⟨i, j⟩ -
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [S, if_pos h, if_neg h.asymm, add_zero, F.sum_map_comp_comm h.ne,
        Int.negOnePow_succ, Units.neg_smul, add_comm (ε j)]
      exact neg_add_cancel _
    · simp [S, F.sum_map_comp_self]
    · simp only [S, if_pos h, if_neg h.asymm, add_zero, F.sum_map_comp_comm h.ne',
        Int.negOnePow_succ, Units.neg_smul, add_comm (ε j)]
      exact add_neg_cancel _
  · rintro ⟨i, j⟩ - hne heq
    obtain rfl : j = i := (Prod.ext_iff.1 heq).1
    exact hne (by simp [S, F.sum_map_comp_self])

omit [∀ i, Fintype (Σ s, ((K i).X s).ι)] in
theorem tensorEntry_eq_zero {r : ℤ} (hx : ∑ i, (x i).1 = r) (hy : ∑ i, (y i).1 ≠ r + 1) :
    F.tensorEntry K x y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨hs, hrest⟩ | h0 := F.eq_or_map_tensorFamily_eq_zero (x := x) (y := y) i
  · refine absurd ?_ hy
    rw [← hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun k => (x k).1) (Finset.mem_univ i),
      Finset.sum_congr rfl fun k hk => by rw [← hrest k (Finset.ne_of_mem_erase hk)]]
    omega
  · simp [h0]

end Square

/-- The tensor product of complexes of finite length along a multiadditive functor: in degree `r`
the formal sum of the images of all families of summands whose degrees add up to `r`; the
differential is the sum over the places `i` of the image of the differential there and identities
elsewhere, signed by the parity of the total degree before `i`.


-/
def tensorComplex [∀ i, Finite (Σ s, ((K i).X s).ι)] : CochainComplex (Mat_ E) ℤ :=
  CochainComplex.of
    (fun r =>
      { ι := { x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r }
        fintype := Fintype.ofFinite _
        X := fun x => F.obj (tensorSummand K x.1) })
    (fun _ x y => F.tensorEntry K x.1 y.1)
    fun r => by
      refine Mat_.hom_ext _ _ fun x z => ?_
      let : ∀ i, Fintype (Σ s, ((K i).X s).ι) := fun i => Fintype.ofFinite _
      refine (Mat_.comp_apply _ _ x z).trans ?_
      refine Eq.trans ?_ (F.sum_tensorEntry_comp x.1 z.1)
      refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun y _ hy => ?_) fun _ _ => rfl
      rw [F.tensorEntry_eq_zero x.2 fun h => hy
        ⟨⟨y, h⟩, Finset.mem_coe.2 (@Finset.mem_univ _ (Fintype.ofFinite _) _), rfl⟩,
        Limits.zero_comp]

theorem tensorComplex_d_apply [∀ i, Finite (Σ s, ((K i).X s).ι)] (r : ℤ)
    (x : ((F.tensorComplex K).X r).ι) (y : ((F.tensorComplex K).X (r + 1)).ι) :
    (F.tensorComplex K).d r (r + 1) x y = F.tensorEntry K x.1 y.1 := by
  have h : ∀ (X : ℤ → Mat_ E) (D : ∀ n, X n ⟶ X (n + 1)),
      CochainComplex.of.d X D r (r + 1) = D r := fun X D => CochainComplex.of_d X D r
  exact congrFun (congrFun (h (F.tensorComplex K).X fun _ x y => F.tensorEntry K x.1 y.1) x) y

/-- A tensor product of complexes of finite length has finite length. -/
instance finite_tensorComplex [∀ i, Finite (Σ s, ((K i).X s).ι)] :
    Finite (Σ r, ((F.tensorComplex K).X r).ι) :=
  Finite.of_injective
    (fun p : Σ r, { x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r } => p.2.1)
    (by rintro ⟨r, x, hx⟩ ⟨r', x', hx'⟩ (rfl : x = x'); obtain rfl := hx.symm.trans hx'; rfl)

end CategoryTheory.Functor

end
