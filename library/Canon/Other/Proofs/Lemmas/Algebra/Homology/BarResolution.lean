import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The bar resolution of the integers over an abelian group

For an abelian group `F` the chains are combinations of pairs `(g, l)` of a translate `g` and a
list `l` of elements of `F`, the list giving the degree. The boundary is defined by recursion on
the list so that prefixing the translate to the list is a contraction by definition. Inserting an
element into the lists in all places, with alternating signs, is a homotopy between a translation
and the identity, and insertions anticommute.

## Main statements

* `Canon.BarResolution.bd_comp_bd`
* `Canon.BarResolution.bd_insertion`: insertion is a homotopy from translation to the identity.
* `Canon.BarResolution.insertBar_anticomm`: insertions anticommute.
* `Canon.BarResolution.exists_equivariant_homotopy`: the comparison with a contractible complex.
-/

noncomputable section

namespace Canon.BarResolution

open Finsupp

variable {F : Type*} [AddCommGroup F]

/-- Linear maps on combinations agree when they agree on generators. -/
theorem lhom_ext_single {α M : Type*} [AddCommGroup M] {u v : (α →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ a, u (single a 1) = v (single a 1)) : u = v :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)

/-- Translation of the chains of the bar resolution. -/
def shift (g : F) : ((F × List F) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ :=
  lmapDomain ℤ ℤ fun p => (g + p.1, p.2)

@[simp] theorem shift_single (g h : F) (l : List F) (n : ℤ) :
    shift g (single (h, l) n) = single (g + h, l) n :=
  mapDomain_single

/-- Prefixing the translate to the list: the contraction. -/
def cone : ((F × List F) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ :=
  lmapDomain ℤ ℤ fun p => (0, p.1 :: p.2)

@[simp] theorem cone_single (h : F) (l : List F) (n : ℤ) :
    cone (single (h, l) n) = single (0, h :: l) n :=
  mapDomain_single

/-- The unit of the resolution in degree zero. -/
def origin : (F × List F) →₀ ℤ := single (0, []) 1

/-- The sum of the coefficients in degree zero. -/
def aug : ((F × List F) →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun p => if p.2.isEmpty then 1 else 0

omit [AddCommGroup F] in
@[simp] theorem aug_single (h : F) (l : List F) (n : ℤ) :
    aug (single (h, l) n) = if l.isEmpty then n else 0 := by
  simp [aug]

/-- The translates of a family indexed by lists, as a linear map on chains. -/
def extend {M : Type*} [AddCommGroup M] (tr : F → M →ₗ[ℤ] M) (t : List F → M) :
    ((F × List F) →₀ ℤ) →ₗ[ℤ] M :=
  linearCombination ℤ fun p => tr p.1 (t p.2)

omit [AddCommGroup F] in
theorem extend_single {M : Type*} [AddCommGroup M] (tr : F → M →ₗ[ℤ] M) (t : List F → M) (h : F)
    (l : List F) : extend tr t (single (h, l) 1) = tr h (t l) := by
  simp [extend]

/-- The boundary of a list, by recursion. -/
def bdList : List F → (F × List F) →₀ ℤ
  | [] => 0
  | a :: l => single (a, l) 1 - (if l.isEmpty then origin else 0) - cone (shift a (bdList l))

/-- The boundary of the bar resolution. -/
def bd : ((F × List F) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ :=
  extend shift bdList

theorem bd_single (g : F) (l : List F) : bd (single (g, l) 1) = shift g (bdList l) :=
  extend_single _ _ _ _

theorem shift_zero : shift (0 : F) = LinearMap.id :=
  lhom_ext_single fun ⟨h, l⟩ => by simp

theorem shift_shift (g h : F) (x : (F × List F) →₀ ℤ) :
    shift g (shift h x) = shift (g + h) x := by
  refine DFunLike.congr_fun (f := (shift g).comp (shift h))
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp [add_assoc]

@[simp] theorem bd_origin : bd (origin : (F × List F) →₀ ℤ) = 0 := by
  simp [origin, bd_single, bdList]

@[simp] theorem aug_shift (g : F) (x : (F × List F) →₀ ℤ) : aug (shift g x) = aug x := by
  refine DFunLike.congr_fun (f := aug.comp (shift g)) (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp

@[simp] theorem aug_cone (x : (F × List F) →₀ ℤ) : aug (cone x) = 0 := by
  refine DFunLike.congr_fun (f := aug.comp cone) (g := (0 : _ →ₗ[ℤ] ℤ))
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp

theorem bd_shift (g : F) (x : (F × List F) →₀ ℤ) : bd (shift g x) = shift g (bd x) := by
  refine DFunLike.congr_fun (f := bd.comp (shift g)) (g := (shift g).comp bd)
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp [bd_single, shift_shift]

/-- Prefixing the translate is a contraction. -/
theorem bd_cone (x : (F × List F) →₀ ℤ) :
    bd (cone x) = x - cone (bd x) - aug x • origin := by
  refine DFunLike.congr_fun (f := bd.comp cone)
    (g := LinearMap.id - cone.comp bd - aug.smulRight origin) (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  rcases l with _ | ⟨b, l⟩ <;> simp [bd_single, bdList, shift_zero, origin]

theorem aug_bdList : ∀ l : List F, aug (bdList l) = 0
  | [] => map_zero _
  | a :: l => by rcases l with _ | ⟨b, l⟩ <;> simp [bdList, origin]

theorem bd_bdList : ∀ l : List F, bd (bdList l) = 0
  | [] => map_zero _
  | a :: l => by
    rw [bdList, map_sub, map_sub, bd_cone, bd_shift, bd_bdList l, aug_shift, aug_bdList]
    split_ifs <;> simp [bd_single]

/-- The boundary squares to zero. -/
theorem bd_comp_bd (x : (F × List F) →₀ ℤ) : bd (bd x) = 0 := by
  refine DFunLike.congr_fun (f := bd.comp bd)
    (g := (0 : ((F × List F) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ))
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp [bd_single, bd_shift, bd_bdList]

/-- Maps that agree on the lists one shorter agree on the boundary of a list. -/
theorem map_bdList_congr {M : Type*} [AddCommGroup M] :
    ∀ (l : List F) (u v : ((F × List F) →₀ ℤ) →ₗ[ℤ] M),
      (∀ g m, m.length + 1 = l.length → u (single (g, m) 1) = v (single (g, m) 1)) →
        u (bdList l) = v (bdList l)
  | [], u, v, _ => by simp [bdList]
  | a :: l, u, v, h => by
    have hc := map_bdList_congr l (u.comp (cone.comp (shift a))) (v.comp (cone.comp (shift a)))
      fun g m hm => by simpa using h 0 ((a + g) :: m) (by simpa using hm)
    simp only [LinearMap.comp_apply] at hc
    rw [bdList, map_sub, map_sub, map_sub, map_sub, hc, h a l rfl]
    rcases l with _ | ⟨b, l⟩
    · simp [origin, h 0 [] rfl]
    · simp

/-! ### Insertions -/

/-- Inserting `a` into a list in all places, with alternating signs. -/
def insertList (a : F) : List F → List F →₀ ℤ
  | [] => single [a] 1
  | c :: l => single (a :: c :: l) 1 - mapDomain (c :: ·) (insertList a l)

/-- Insertion on chains of coinvariants. -/
def insertBar (a : F) : (List F →₀ ℤ) →ₗ[ℤ] List F →₀ ℤ :=
  linearCombination ℤ (insertList a)

/-- Insertion on the resolution. -/
def insertion (a : F) : ((F × List F) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ :=
  linearCombination ℤ fun p => mapDomain (Prod.mk p.1) (insertList a p.2)

omit [AddCommGroup F] in
@[simp] theorem insertBar_single (a : F) (l : List F) :
    insertBar a (single l 1) = insertList a l := by
  simp [insertBar]

omit [AddCommGroup F] in
theorem insertion_single (a g : F) (l : List F) :
    insertion a (single (g, l) 1) = mapDomain (Prod.mk g) (insertList a l) := by
  simp [insertion]

theorem shift_insertion (a g : F) (x : (F × List F) →₀ ℤ) :
    shift g (insertion a x) = insertion a (shift g x) := by
  refine DFunLike.congr_fun (f := (shift g).comp (insertion a)) (g := (insertion a).comp (shift g))
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp [insertion_single, shift, ← mapDomain_comp, Function.comp_def]

theorem insertion_origin (a : F) : insertion a origin = cone (shift a origin) := by
  simp [origin, insertion_single, insertList]

theorem insertion_cone (a : F) (x : (F × List F) →₀ ℤ) :
    insertion a (cone x) = cone (shift a (cone x)) - cone (insertion a x) := by
  refine DFunLike.congr_fun (f := (insertion a).comp cone)
    (g := cone.comp ((shift a).comp cone) - cone.comp (insertion a))
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp [insertion_single, insertList, cone, ← mapDomain_comp, Function.comp_def,
    mapDomain_sub, shift]

@[simp] theorem aug_insertion (a : F) (x : (F × List F) →₀ ℤ) : aug (insertion a x) = 0 := by
  refine DFunLike.congr_fun (f := aug.comp (insertion a)) (g := (0 : _ →ₗ[ℤ] ℤ))
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  rcases l with _ | ⟨b, l⟩
  · rw [show (single (k, []) 1 : (F × List F) →₀ ℤ) = shift k origin by simp [origin]]
    simp [← shift_insertion, insertion_origin]
  · rw [show (single (k, b :: l) 1 : (F × List F) →₀ ℤ) = shift k (cone (single (b, l) 1)) by simp]
    simp only [LinearMap.comp_apply, ← shift_insertion, insertion_cone, map_sub, aug_shift,
      aug_cone, sub_zero, LinearMap.zero_apply]

theorem bd_insertion_single (a : F) : ∀ (l : List F) (g : F),
    bd (insertion a (single (g, l) 1)) + insertion a (bd (single (g, l) 1)) =
      shift a (single (g, l) 1) - single (g, l) 1 := by
  suffices h : ∀ l : List F, bd (insertion a (single (0, l) 1)) +
      insertion a (bd (single (0, l) 1)) = shift a (single (0, l) 1) - single (0, l) 1 by
    intro l g
    rw [show (single (g, l) 1 : (F × List F) →₀ ℤ) = shift g (single (0, l) 1) by simp,
      bd_shift, ← shift_insertion, ← shift_insertion, bd_shift, ← map_add, h, map_sub,
      shift_shift, shift_shift, add_comm g a]
  intro l
  induction l with
  | nil => simp [bd_single, bdList, insertion_single, insertList, shift_zero, origin]
  | cons b l ih =>
    set y : (F × List F) →₀ ℤ := single (b, l) 1 with hy
    have hb : single (0, b :: l) 1 = cone y := (cone_single _ _ _).symm
    have ihy : bd (insertion a y) + insertion a (bd y) = shift a y - y := by
      rw [show y = shift b (single (0, l) 1) by simp [hy], bd_shift, ← shift_insertion,
        ← shift_insertion, bd_shift, ← map_add, ih, map_sub, shift_shift, shift_shift,
        add_comm a b]
    rw [hb, insertion_cone, map_sub, bd_cone, bd_cone, bd_shift, bd_cone, eq_sub_of_add_eq ihy,
      aug_insertion, aug_shift, aug_cone]
    simp only [map_sub, map_smul, insertion_cone, insertion_origin, zero_smul, sub_zero]
    abel

/-- Insertion is a homotopy from translation to the identity. -/
theorem bd_insertion (a : F) (x : (F × List F) →₀ ℤ) :
    bd (insertion a x) + insertion a (bd x) = shift a x - x := by
  refine DFunLike.congr_fun (f := bd.comp (insertion a) + (insertion a).comp bd)
    (g := shift a - LinearMap.id) (lhom_ext_single fun ⟨k, l⟩ => bd_insertion_single a l k) x

omit [AddCommGroup F] in
theorem insertBar_mapDomain_cons (a c : F) (x : List F →₀ ℤ) :
    insertBar a (mapDomain (c :: ·) x) =
      mapDomain (a :: ·) (mapDomain (c :: ·) x) - mapDomain (c :: ·) (insertBar a x) := by
  refine DFunLike.congr_fun (f := (insertBar a).comp (lmapDomain ℤ ℤ (c :: ·)))
    (g := (lmapDomain ℤ ℤ (a :: ·)).comp (lmapDomain ℤ ℤ (c :: ·)) -
      (lmapDomain ℤ ℤ (c :: ·)).comp (insertBar a)) (lhom_ext_single fun l => ?_) x
  simp [insertList]

omit [AddCommGroup F] in
theorem insertBar_insertList_add (a b : F) : ∀ l : List F,
    insertBar a (insertList b l) + insertBar b (insertList a l) = 0
  | [] => by simp [insertList]
  | c :: l => by
    have ih := congrArg (mapDomain (c :: ·)) (insertBar_insertList_add a b l)
    rw [mapDomain_add, mapDomain_zero] at ih
    simp only [insertList, map_sub, insertBar_single, insertBar_mapDomain_cons, mapDomain_sub,
      mapDomain_single]
    rw [eq_neg_of_add_eq_zero_left ih]
    abel

omit [AddCommGroup F] in
/-- Insertions anticommute. -/
theorem insertBar_anticomm (a b : F) (x : List F →₀ ℤ) :
    insertBar a (insertBar b x) = -insertBar b (insertBar a x) := by
  refine DFunLike.congr_fun (f := (insertBar a).comp (insertBar b))
    (g := -(insertBar b).comp (insertBar a)) (lhom_ext_single fun l => ?_) x
  simpa using eq_neg_of_add_eq_zero_left (insertBar_insertList_add a b l)

/-! ### Comparison with a contractible complex -/

/-- Given a contracted complex with an action of `F`, an equivariant map `f` out of the bar
resolution that commutes with the boundaries up to the sign `ε` is a homotopy boundary, the value
in degree zero being given. -/
theorem exists_equivariant_homotopy {M : Type*} [AddCommGroup M] (tr : F → M →ₗ[ℤ] M)
    (tr_add : ∀ a b x, tr (a + b) x = tr a (tr b x)) (d h : M →ₗ[ℤ] M) (o : M) (e : M →ₗ[ℤ] ℤ)
    (d_tr : ∀ a x, d (tr a x) = tr a (d x)) (e_tr : ∀ a x, e (tr a x) = e x)
    (e_h : ∀ x, e (h x) = 0) (contraction : ∀ x, d (h x) + h (d x) = x - e x • o)
    (tr_zero : ∀ x, tr 0 x = x) (f : ((F × List F) →₀ ℤ) →ₗ[ℤ] M) (ε : ℤ)
    (f_shift : ∀ a x, f (shift a x) = tr a (f x)) (d_f : ∀ x, d (f x) = ε • f (bd x))
    (e_f : ∀ a l, e (f (single (0, a :: l) 1)) = 0) (t₀ : M)
    (d_t₀ : d t₀ = f (single (0, []) 1)) :
    ∃ T : ((F × List F) →₀ ℤ) →ₗ[ℤ] M, T (single (0, []) 1) = t₀ ∧
      (∀ a x, T (shift a x) = tr a (T x)) ∧ (∀ x, e (T x) = e t₀ * aug x) ∧
      ∀ x, d (T x) + ε • T (bd x) = f x := by
  let step : ℕ → List F → M := fun n => Nat.rec (fun _ => t₀)
    (fun _ t l => h (f (single (0, l) 1) - ε • extend tr t (bdList l))) n
  let t : List F → M := fun l => step l.length l
  let T := extend tr t
  have hT : ∀ a x, T (shift a x) = tr a (T x) := fun a x => by
    refine DFunLike.congr_fun (f := T.comp (shift a)) (g := (tr a).comp T)
      (lhom_ext_single fun ⟨k, l⟩ => ?_) x
    simp [T, extend_single, tr_add]
  have hrec : ∀ a l, t (a :: l) = h (f (single (0, a :: l) 1) - ε • T (bdList (a :: l))) := by
    intro a l
    have e₁ := map_bdList_congr (a :: l) T (extend tr (step l.length)) fun g m hm => by
      have hl : m.length = l.length := by simpa using hm
      simp only [T, extend_single, t]
      rw [hl]
    exact (congrArg (fun z => h (f (single (0, a :: l) 1) - ε • z)) e₁).symm
  have he : ∀ x, e (T x) = e t₀ * aug x := by
    refine fun x => DFunLike.congr_fun (f := e.comp T) (g := e t₀ • aug)
      (lhom_ext_single fun ⟨k, l⟩ => ?_) x
    rcases l with _ | ⟨b, l⟩
    · simp [T, extend_single, e_tr, t, step]
    · simp [T, extend_single, e_tr, hrec, e_h]
  suffices main : ∀ n, ∀ l : List F, l.length = n →
      d (T (single (0, l) 1)) + ε • T (bdList l) = f (single (0, l) 1) by
    refine ⟨T, by simp [T, extend_single, tr_zero, t, step], hT, he, fun x => ?_⟩
    refine DFunLike.congr_fun (f := d.comp T + ε • T.comp bd) (g := f)
      (lhom_ext_single fun ⟨k, l⟩ => ?_) x
    rw [show (single (k, l) 1 : (F × List F) →₀ ℤ) = shift k (single (0, l) 1) by simp]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, bd_shift, hT,
      d_tr, f_shift]
    rw [← main _ l rfl, map_add, map_smul, bd_single, shift_zero]
    rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [List.eq_nil_of_length_eq_zero hl]
    simp [bdList, T, extend_single, tr_zero, t, step, d_t₀]
  | succ n ih =>
    intro l hl
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    set w := f (single (0, a :: l) 1) - ε • T (bdList (a :: l)) with hw
    have hlow : d (T (bdList (a :: l))) + ε • T (bd (bdList (a :: l))) = f (bdList (a :: l)) := by
      refine map_bdList_congr (a :: l) (d.comp T + ε • T.comp bd) f fun g m hm => ?_
      rw [show (single (g, m) 1 : (F × List F) →₀ ℤ) = shift g (single (0, m) 1) by simp]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, bd_shift, hT,
        d_tr, f_shift]
      rw [← ih m (by simpa using hm.trans hl), map_add, map_smul, bd_single, shift_zero]
      rfl
    have hdw : d w = 0 := by
      rw [bd_bdList, map_zero, smul_zero, add_zero] at hlow
      rw [hw, map_sub, map_smul, hlow, d_f, bd_single, shift_zero]
      simp
    have hew : e w = 0 := by
      rw [hw, map_sub, map_smul, e_f, he, aug_bdList]
      simp
    have hd : d (h w) = w := by
      have := contraction w
      rw [hdw, hew, map_zero, add_zero, zero_smul, sub_zero] at this
      exact this
    rw [show T (single (0, a :: l) 1) = h w by simp [T, extend_single, tr_zero, hrec, hw], hd, hw,
      sub_add_cancel]

end Canon.BarResolution

end
