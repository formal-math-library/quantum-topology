/-
The bar resolution of a group on lists, with its contraction.
-/
import Canon.Lemmas.GroupCohomology.TrivialCup
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The bar resolution on lists

The chains of the bar resolution of a group in all degrees at once are the finitely supported
functions on pairs of a group element and a list.  The boundary of a generator is given by
recursion from the contraction, which puts the group element in front of the list.

## Main definitions

* `StableMappingClass.ListBar.cone`: the contraction.
* `StableMappingClass.ListBar.faces`: the boundary of a generator.
* `StableMappingClass.ListBar.boundary`: the boundary.
* `StableMappingClass.ListBar.extendEquivariant`: the equivariant map with given values on the
  generators.

## Main results

* `StableMappingClass.ListBar.sum_faces`: the boundary of a generator as an alternating sum.
* `StableMappingClass.ListBar.boundary_cone`: the identity of the contraction.
* `StableMappingClass.ListBar.boundary_faces`: two boundaries of a generator compose to zero.
* `StableMappingClass.ListBar.evalList_faces_listCochain`: the differential of cochains.
-/

open Finsupp groupCohomology

universe u

noncomputable section

namespace StableMappingClass.ListBar

variable (k G : Type u) [CommRing k] [Group G]

/-- Chains of the bar resolution, of all degrees at once. -/
abbrev Chain : Type u := (G × List G) →₀ k

variable {k G}

/-- The action of a group element. -/
def translate (g : G) : Chain k G →ₗ[k] Chain k G :=
  lmapDomain k k fun b => (g * b.1, b.2)

/-- The contraction: the group element is put in front of the list. -/
def cone : Chain k G →ₗ[k] Chain k G :=
  lmapDomain k k fun b => (1, b.1 :: b.2)

variable (k G) in
/-- The generator in degree zero. -/
def base : Chain k G := single (1, []) 1

/-- The augmentation. -/
def aug : Chain k G →ₗ[k] k :=
  linearCombination k fun b => if b.2 = [] then 1 else 0

/-- The action on a basis element. -/
@[simp]
theorem translate_single (g γ : G) (w : List G) (r : k) :
    translate g (single (γ, w) r) = single (g * γ, w) r := by
  simp [translate]

/-- The contraction of a basis element. -/
@[simp]
theorem cone_single (γ : G) (w : List G) (r : k) :
    cone (single (γ, w) r) = single (1, γ :: w) r := by
  simp [cone]

omit [Group G] in
/-- The augmentation of a basis element. -/
@[simp]
theorem aug_single (γ : G) (w : List G) (r : k) :
    aug (single (γ, w) r) = if w = [] then r else 0 := by
  simp [aug]

/-- The action is an action. -/
theorem translate_translate (g h : G) (v : Chain k G) :
    translate g (translate h v) = translate (g * h) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single b r => obtain ⟨γ, w⟩ := b; simp [mul_assoc]

/-- The identity acts trivially. -/
@[simp]
theorem translate_one (v : Chain k G) : translate 1 v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single b r => obtain ⟨γ, w⟩ := b; simp

/-- A chain in the image of the contraction has augmentation zero. -/
@[simp]
theorem aug_cone (v : Chain k G) : aug (cone v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single b r => obtain ⟨γ, w⟩ := b; simp

/-- The augmentation is invariant. -/
@[simp]
theorem aug_translate (g : G) (v : Chain k G) : aug (translate g v) = aug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single b r => obtain ⟨γ, w⟩ := b; simp

/-- The equivariant map with given values on the generators. -/
def extendEquivariant (v : List G → Chain k G) : Chain k G →ₗ[k] Chain k G :=
  linearCombination k fun b => translate b.1 (v b.2)

/-- The value of an equivariant map on a basis element. -/
@[simp]
theorem extendEquivariant_single (v : List G → Chain k G) (γ : G) (w : List G) (r : k) :
    extendEquivariant v (single (γ, w) r) = r • translate γ (v w) := by
  simp [extendEquivariant]

/-- The boundary of a generator. -/
def faces : List G → Chain k G
  | [] => 0
  | g :: w => single (g, w) 1 - cone (translate g (faces w)) -
      (if w = [] then base k G else 0)

/-- The boundary. -/
def boundary : Chain k G →ₗ[k] Chain k G := extendEquivariant faces

/-- The boundary of a basis element. -/
@[simp]
theorem boundary_single (γ : G) (w : List G) (r : k) :
    boundary (single (γ, w) r) = r • translate γ (faces w) :=
  extendEquivariant_single faces γ w r

/-- An equivariant map commutes with the action. -/
theorem extendEquivariant_translate (v : List G → Chain k G) (g : G) (c : Chain k G) :
    extendEquivariant v (translate g c) = translate g (extendEquivariant v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single b r => obtain ⟨γ, w⟩ := b; simp [translate_translate]

/-- The boundary commutes with the action. -/
theorem boundary_translate (g : G) (c : Chain k G) :
    boundary (translate g c) = translate g (boundary c) :=
  extendEquivariant_translate faces g c

/-- The identity of the contraction. -/
theorem boundary_cone (v : Chain k G) :
    boundary (cone v) = v - cone (boundary v) - aug v • base k G := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, add_smul]; abel
  | single b r =>
    obtain ⟨γ, w⟩ := b
    simp only [cone_single, boundary_single, translate_one, faces, map_smul, aug_single, smul_sub,
      smul_single_one]
    split_ifs <;> simp

/-- Boundaries have augmentation zero. -/
@[simp]
theorem aug_faces (w : List G) : aug (faces (k := k) w) = 0 := by
  cases w with
  | nil => simp [faces]
  | cons g w => simp only [faces, map_sub, aug_cone, aug_single]; split_ifs <;> simp [base]

/-- Two boundaries of a generator compose to zero. -/
theorem boundary_faces (w : List G) : boundary (faces (k := k) w) = 0 := by
  induction w with
  | nil => simp [faces]
  | cons g w ih =>
    have hb : boundary (if w = [] then base k G else 0) = 0 := by
      split_ifs <;> simp [base, faces]
    simp only [faces, map_sub, hb, boundary_cone, boundary_translate, ih, aug_translate,
      aug_faces, boundary_single, one_smul]
    simp

/-- A combination over a translated and contracted chain. -/
theorem linearCombination_cone_translate {M : Type*} [AddCommGroup M] [Module k M]
    (F : G × List G → M) (g : G) (v : Chain k G) :
    linearCombination k F (cone (translate g v)) =
      linearCombination k (fun b => F (1, g * b.1 :: b.2)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single b r => obtain ⟨γ, w⟩ := b; simp

/-- The boundary of a generator as the alternating sum over the contractions of neighbours. -/
theorem sum_faces {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} (F : G × List G → M)
    (x : Fin (n + 1) → G) :
    linearCombination k F (faces (List.ofFn x)) = F (x 0, List.ofFn fun i : Fin n => x i.succ) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
        F (1, List.ofFn (Fin.contractNth j (· * ·) x)) := by
  induction n generalizing F with
  | zero => simp [faces, base, sub_eq_add_neg]
  | succ n ih =>
    have hrec : linearCombination k F (faces (List.ofFn x)) =
        F (x 0, List.ofFn fun i : Fin (n + 1) => x i.succ) -
          linearCombination k (fun b => F (1, x 0 * b.1 :: b.2))
            (faces (List.ofFn fun i : Fin (n + 1) => x i.succ)) := by
      rw [List.ofFn_succ (f := x), faces, map_sub, map_sub, if_neg (by simp), map_zero, sub_zero,
        linearCombination_single, one_smul, linearCombination_cone_translate]
    rw [hrec, ih]
    have h0 : Fin.contractNth 0 (· * ·) x = Fin.cons (x 0 * x (Fin.succ 0))
        fun i : Fin n => x i.succ.succ := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;>
        simp [Fin.contractNth]
    have hs : ∀ j : Fin (n + 1), Fin.contractNth j.succ (· * ·) x = Fin.cons (x 0)
        (Fin.contractNth j (· * ·) fun i : Fin (n + 1) => x i.succ) := by
      intro j
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;>
        simp [Fin.contractNth]
    rw [Fin.sum_univ_succ (n := n + 1)]
    simp only [h0, hs, List.ofFn_cons, mul_one, Fin.val_zero, Fin.val_succ, sub_eq_add_neg,
      neg_add, ← Finset.sum_neg_distrib, pow_succ (-1 : k) ((_ : ℕ) + 1)]
    simp

/-- Evaluation of a function of lists on chains. -/
def evalList (F : List G → k) : Chain k G →ₗ[k] k := linearCombination k fun b => F b.2

omit [Group G] in
/-- Evaluation on a basis element. -/
@[simp]
theorem evalList_single (F : List G → k) (γ : G) (w : List G) (r : k) :
    evalList F (single (γ, w) r) = r * F w := by
  simp [evalList]

/-- Evaluation is invariant. -/
@[simp]
theorem evalList_translate (F : List G → k) (g : G) (v : Chain k G) :
    evalList F (translate g v) = evalList F v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single b r => obtain ⟨γ, w⟩ := b; simp

/-- Evaluation on an equivariant map. -/
theorem evalList_extendEquivariant (F : List G → k) (v : List G → Chain k G) (c : Chain k G) :
    evalList F (extendEquivariant v c) = evalList (fun w => evalList F (v w)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single b r => obtain ⟨γ, w⟩ := b; simp

/-- The boundary of a generator of degree one more evaluates as the differential. -/
theorem evalList_faces_ofFn (F : List G → k) {n : ℕ} (x : Fin (n + 1) → G) :
    evalList F (faces (List.ofFn x)) = inhomogeneousCochains.d (Rep.trivial k G k) n
      (fun y : Fin n → G => F (List.ofFn y)) x := by
  rw [evalList, sum_faces, inhomogeneousCochains.d_hom_apply]
  rfl

/-- A map of the chains that occur in the boundary of a list depends on the lists one shorter
only. -/
theorem linearCombination_faces_congr {M : Type*} [AddCommGroup M] [Module k M]
    {F F' : G × List G → M} {w : List G}
    (h : ∀ γ v, v.length + 1 = w.length → F (γ, v) = F' (γ, v)) :
    linearCombination k F (faces w) = linearCombination k F' (faces w) := by
  cases w with
  | nil => simp [faces]
  | cons g w =>
    rw [← List.ofFn_get (g :: w)]
    refine (sum_faces (n := w.length) F _).trans (Eq.trans ?_ (sum_faces (n := w.length) F' _).symm)
    rw [h _ _ (by simp)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [h _ _ (by simp)]

/-- The function of lists of a cochain, zero on the lists of other lengths. -/
def listCochain {n : ℕ} (f : (Fin n → G) → k) (w : List G) : k :=
  if h : w.length = n then f fun i => w.get (i.cast h.symm) else 0

omit [Group G] in
/-- The function of lists of a cochain on the list of a tuple. -/
@[simp]
theorem listCochain_ofFn {n : ℕ} (f : (Fin n → G) → k) (x : Fin n → G) :
    listCochain f (List.ofFn x) = f x := by
  rw [listCochain, dif_pos (by simp)]
  congr 1
  funext i
  simp

omit [Group G] in
/-- The function of lists of a cochain is zero on other lengths. -/
theorem listCochain_of_ne {n : ℕ} (f : (Fin n → G) → k) {w : List G} (h : w.length ≠ n) :
    listCochain f w = 0 :=
  dif_neg h

/-- The differential of a cochain on lists. -/
theorem evalList_faces_listCochain {n : ℕ} (f : (Fin n → G) → k) (w : List G) :
    evalList (listCochain f) (faces w) =
      listCochain (inhomogeneousCochains.d (Rep.trivial k G k) n f) w := by
  by_cases h : w.length = n + 1
  · obtain ⟨x, rfl⟩ : ∃ x : Fin (n + 1) → G, List.ofFn x = w :=
      ⟨fun i => w.get (i.cast h.symm), (List.ofFn_congr h w.get).symm.trans (List.ofFn_get w)⟩
    rw [listCochain_ofFn, evalList_faces_ofFn]
    simp only [listCochain_ofFn]
  · rw [listCochain_of_ne _ h, evalList,
      linearCombination_faces_congr (F' := fun _ => (0 : k))
        fun γ v hv => listCochain_of_ne f fun hn => h (by
          dsimp only at hn; omega)]
    change linearCombination k (0 : G × List G → k) _ = 0
    simp

end StableMappingClass.ListBar
