/-
The bar construction of a commutative monoid.
-/
import Canon.Lemmas.StatementNotions.Trifunctor.OneLabel
import Canon.Lemmas.StatementNotions.Trifunctor.Segal

/-!
# The bar construction of a commutative monoid

The tuples of elements of a commutative monoid `A` are the simplices of a simplicial set. The arrows
of a tuple are sums of successive entries. This simplicial set is the nerve of `A`.

## Main definitions and results

* `StatementNotions.OneLabel.bar A`: the simplicial set.
* `StatementNotions.OneLabel.sumOn a ij`: the sum of the entries between two vertices.
* `StatementNotions.OneLabel.toNerve`, `StatementNotions.OneLabel.ofNerve`: the maps to the nerve and
  back.
-/

universe u

noncomputable section

open CategoryTheory Opposite HigherCat Simplicial

namespace StatementNotions.OneLabel

open Cocycle

/-- The arrow between successive vertices. -/
theorem arrowMap_succ {m : ℕ} (t : Fin m) :
    arrowMap (Fin.castSucc_le_succ t) = SegalGamma.segalMorphism m t := by
  refine SegalGamma.hom_ext fun j => ?_
  change Fin.ofNat 2 (Finset.univ.filter fun r => two (Fin.castSucc_le_succ t) r < j).card =
    if j.val = t.succ.val then 1 else 0
  rw [Finset.card_filter, Fin.sum_univ_two]
  have h₀ : (two (Fin.castSucc_le_succ t) 0 < j) ↔ t.val < j.val := Iff.rfl
  have h₁ : (two (Fin.castSucc_le_succ t) 1 < j) ↔ t.val + 1 < j.val := Iff.rfl
  simp only [h₀, h₁, Fin.val_succ]
  split_ifs <;> first | rfl | omega

/-- The bar construction of a commutative monoid: the simplices are the tuples of elements. -/
abbrev bar (A : Type u) [AddCommMonoid A] : SSet.{u} :=
  SegalGamma.ofSimplex ⋙ gammaSet.obj (AddCommMonCat.of A)

section Sums

variable {A : Type u} [AddCommMonoid A] {m k : ℕ}

/-- The entries of a simplex. -/
def entries (a : (bar A) _⦋m⦌) : Fin m → A := a

variable (a : (bar A) _⦋m⦌) {i j l : Fin (m + 1)} (ij : i ≤ j) (jl : j ≤ l)

/-- The sum of the entries between two vertices. -/
def sumOn : A := entries (face a (two ij)) 0

theorem sumOn_face (θ : Fin (k + 1) →o Fin (m + 1)) {i j : Fin (k + 1)} (ij : i ≤ j) :
    sumOn (face a θ) ij = sumOn a (θ.monotone ij) :=
  congrArg (entries · 0) (face_two ij a θ)

theorem sumOn_succ (t : Fin m) : sumOn a (Fin.castSucc_le_succ t) = entries a t := by
  change gammaPush (arrowMap (Fin.castSucc_le_succ t)).hom.toFun (entries a) 0 = _
  rw [arrowMap_succ]
  simp [gammaPush, SegalGamma.segalMorphism, Fin.val_inj]

theorem sumOn_add : sumOn a ij + sumOn a jl = sumOn a (ij.trans jl) := by
  have h {i' j' : Fin 3} (ij' : i' ≤ j') := sumOn_face a (three ij jl) ij'
  obtain ⟨h₁, h₂, h₃⟩ := gammaPush_arrowMap (entries (face a (three ij jl)))
  exact (congrArg₂ (· + ·) ((h _).symm.trans h₁) ((h _).symm.trans h₂)).trans
    (h₃.symm.trans (h _))

theorem sumOn_self (i : Fin (m + 1)) : sumOn a (le_refl i) = 0 :=
  (sumOn_face a (one i) (le_refl (0 : Fin 1))).symm

theorem map_mkOfSucc (t : Fin m) :
    (bar A).map (SimplexCategory.mkOfSucc t).op a = fun _ : Fin 1 => entries a t := by
  have h : SimplexCategory.mkOfSucc t = SimplexCategory.mkHom (two (Fin.castSucc_le_succ t)) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j <;> rfl))
  rw [h]
  refine funext fun j : Fin 1 => ?_
  obtain rfl := Subsingleton.elim j 0
  exact sumOn_succ a t

variable (A) in
/-- The bar construction satisfies the Segal condition. -/
theorem isSegal_bar : Trifunctor.IsSegal (diagram (bar A)) :=
  Trifunctor.isSegal_diagram fun n => by
    rw [show (fun (x : (bar A) _⦋n⦌) (i : Fin n) => (bar A).map (SimplexCategory.mkOfSucc i).op x) =
      fun x i (_ : Fin 1) => entries x i from funext fun x => funext (map_mkOfSucc x)]
    exact ⟨fun x y h => funext fun i : Fin n => congrFun (congrFun h i) (0 : Fin 1), fun f =>
      ⟨fun i : Fin n => entries (f i) 0, funext fun i => funext fun j : Fin 1 => by
        obtain rfl := Subsingleton.elim j 0
        rfl⟩⟩

end Sums

section Nerve

variable {S : Type u} [CommMonoid S]

/-- A tuple as a string of arrows. -/
def toNerve : bar (Additive S) ⟶ monoidNerve S where
  app n := ↾fun a : (bar (Additive S)) _⦋n.unop.len⦌ =>
    { obj _ := SingleObj.star _
      map f := MulOpposite.op (sumOn a (leOfHom f)).toMul
      map_id i := congrArg MulOpposite.op (congrArg Additive.toMul (sumOn_self a i))
      map_comp f g := congrArg MulOpposite.op
        (congrArg Additive.toMul (sumOn_add a (leOfHom f) (leOfHom g)).symm) }
  naturality n m f := by
    ext a
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j g => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg MulOpposite.op (congrArg Additive.toMul
      (sumOn_face a f.unop.toOrderHom (leOfHom g)))

/-- The successive arrows of a string, as a tuple. -/
def arrowsOf {n : ℕ} (x : (monoidNerve S) _⦋n⦌) : (bar (Additive S)) _⦋n⦌ :=
  fun t : Fin n => Additive.ofMul (edge (S := S) x (Fin.castSucc_le_succ t))

theorem sumOn_arrowsOf {n : ℕ} (x : (monoidNerve S) _⦋n⦌) {i j : Fin (n + 1)} (ij : i ≤ j) :
    sumOn (arrowsOf x) ij = Additive.ofMul (edge x ij) := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 ij
    exact (sumOn_self _ _).trans (congrArg Additive.ofMul (edge_self x 0)).symm
  | succ t h =>
    rcases ij.eq_or_lt with rfl | h'
    · exact (sumOn_self _ _).trans (congrArg Additive.ofMul (edge_self x _)).symm
    · have h' : i ≤ t.castSucc := Fin.le_castSucc_iff.2 h'
      rw [← sumOn_add _ h' (Fin.castSucc_le_succ t), h h', sumOn_succ,
        ← edge_mul_edge x h' (Fin.castSucc_le_succ t)]
      rfl

/-- The successive arrows of strings. -/
def ofNerve : monoidNerve S ⟶ bar (Additive S) where
  app n := ↾fun x => arrowsOf x
  naturality n m f := by
    ext x
    refine funext fun t => ?_
    refine Eq.trans ?_ (sumOn_succ (face (arrowsOf x) f.unop.toOrderHom) t)
    rw [sumOn_face, sumOn_arrowsOf]
    rfl

end Nerve

end StatementNotions.OneLabel
