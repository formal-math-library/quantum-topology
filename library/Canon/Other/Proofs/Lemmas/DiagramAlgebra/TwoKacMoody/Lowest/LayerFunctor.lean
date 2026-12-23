import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Representation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.TensorSupport
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.TensorWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Vacuum
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The layer of a linear presheaf

The layer of colour content `ν` of a presheaf at an argument is the part of content `ν` of the
value on `size ν` strands. It vanishes with the presheaf at a pair of contents. Arguments of content
`ν'` are given by the blocks of the cyclotomic quotient, in which the idempotent of each sequence
occurs as an element of a word of restrictions.

## Main definitions

* `Canon.KLR.Cyclotomic.weightPart`: the part of one weight of a family on some strands.
* `Canon.KLR.Cyclotomic.layerFunctor`: the layer.
* `Canon.KLR.Cyclotomic.blockObj`: the family of one block.

## Main statements

* `Canon.KLR.Cyclotomic.exists_readDown_blockObj`: the idempotents occur in words of restrictions.
-/

noncomputable section

open CategoryTheory Limits Opposite
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a a₁ a₂ : I → Polynomial k}

namespace Cyclotomic

open scoped Classical

variable {n : ℕ}

/-- The part of weight `w` of a module on `n` strands, over the ground field. -/
def weightSubmodule (w : SizeWeight I n) (M : Modules P a) : Submodule k (M n) where
  carrier := {m | weightQuot (P := P) (a := a) w • m = m}
  add_mem' {x y} hx hy := by simp_all [smul_add]
  zero_mem' := smul_zero _
  smul_mem' c x hx := by
    show weightQuot (P := P) (a := a) w • (c • x) = c • x
    rw [smul_comm, hx]

/-- A map on the parts of one weight. -/
def weightPartMap (w : SizeWeight I n) {M M' : Modules P a} (f : M ⟶ M') :
    weightSubmodule w M →ₗ[k] weightSubmodule w M' :=
  ((f n).hom.restrictScalars k).restrict fun x hx =>
    ((f n).hom.map_smul _ x).symm.trans (congrArg (f n).hom hx)

/-- The part of one weight, as a functor to vector spaces. -/
def weightPart (w : SizeWeight I n) : Modules P a ⥤ ModuleCat.{max u v} k where
  obj M := ModuleCat.of k (weightSubmodule w M)
  map f := ModuleCat.ofHom (weightPartMap w f)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

instance (w : SizeWeight I n) : (weightPart (P := P) (a := a) w).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

instance (w : SizeWeight I n) : (weightPart (P := P) (a := a) w).Linear k where
  map_smul f c := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    ((algebraMap_smul (CyclotomicAlgebra P n a) c ((f n).hom x.1))))

/-! ### The layer -/

variable {Pr₁ : ObjectProperty (Modules P a₁)} {Pr₂ : ObjectProperty (Modules P a₂)}

/-- The layer of content `ν` at an argument. -/
def layerFunctor (ν : I →₀ ℕ) (Y : Pr₂.FullSubcategory) :
    Presheaves Pr₁ Pr₂ ⥤ ModuleCat.{max u v} k :=
  valueAt Y ⋙ weightPart ⟨ν, rfl⟩

instance (ν : I →₀ ℕ) (Y : Pr₂.FullSubcategory) :
    (layerFunctor (Pr₁ := Pr₁) ν Y).Additive := by
  unfold layerFunctor; infer_instance

instance (ν : I →₀ ℕ) (Y : Pr₂.FullSubcategory) :
    (layerFunctor (Pr₁ := Pr₁) ν Y).Linear k := by
  unfold layerFunctor; infer_instance

/-- The layer of a presheaf that vanishes at the pair of contents is zero. -/
lemma isZero_layerFunctor {ν ν' : I →₀ ℕ} {Y : Pr₂.FullSubcategory}
    {F : Presheaves Pr₁ Pr₂} (hF : PairVanishesAt ν ν' F)
    (hY : ∀ ξ, ξ ≠ ν' → VanishesAt ξ Y.obj) : IsZero ((layerFunctor ν Y).obj F) := by
  have : Subsingleton ((layerFunctor ν Y).obj F) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    rw [← x.2, ← y.2]
    exact (hF Y hY (size ν) ⟨ν, rfl⟩ rfl x.1).trans (hF Y hY (size ν) ⟨ν, rfl⟩ rfl y.1).symm
  exact ModuleCat.isZero_of_subsingleton _

/-- A map that is zero on the layer kills the elements of the layer. -/
lemma apply_eq_zero_of_layerFunctor_map {ν : I →₀ ℕ} {Y : Pr₂.FullSubcategory}
    {F F' : Presheaves Pr₁ Pr₂} {f : F ⟶ F'} (h : (layerFunctor ν Y).map f = 0)
    {m : (valueAt Y).obj F (size ν)}
    (hm : weightQuot (P := P) (a := a₁) ⟨ν, rfl⟩ • m = m) :
    (((valueAt Y).map f) (size ν)).hom m = 0 :=
  congrArg Subtype.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) ⟨m, hm⟩)

/-! ### The family of a block -/

variable (P a) in
/-- The idempotent of the content `μ` on `n` strands, zero off its number of strands. -/
def contentIdem (μ : I →₀ ℕ) (n : ℕ) : CyclotomicAlgebra P n a :=
  if h : size μ = n then weightQuot ⟨μ, h⟩ else 0

lemma contentIdem_of_eq {μ : I →₀ ℕ} {n : ℕ} (h : size μ = n) :
    contentIdem P a μ n = weightQuot ⟨μ, h⟩ :=
  dif_pos h

lemma contentIdem_of_ne {μ : I →₀ ℕ} {n : ℕ} (h : size μ ≠ n) : contentIdem P a μ n = 0 :=
  dif_neg h

lemma weightQuot_mul_weightQuot (w w' : SizeWeight I n) :
    weightQuot (P := P) (a := a) w * weightQuot w' = if w = w' then weightQuot w else 0 := by
  rw [← map_mul]
  split_ifs with h
  · rw [h, weightIdem_mul_self]
  · rw [show weightIdem P n w * weightIdem P n w' = 0 from funext fun μ => by
      rw [Pi.mul_apply, weightIdem_apply, weightIdem_apply, Pi.zero_apply]
      split_ifs with h₁ h₂ <;> simp_all, map_zero]

variable (P a) in
/-- The family of the block of content `μ`: the quotient times its idempotent on `size μ` strands
and zero on the others. -/
def blockObj (μ : I →₀ ℕ) : Modules P a := fun n =>
  ModuleCat.of (CyclotomicAlgebra P n a)
    (LinearMap.ker (LinearMap.toSpanSingleton (CyclotomicAlgebra P n a) _
      (1 - contentIdem P a μ n)))

variable {μ : I →₀ ℕ}

lemma mem_blockObj (x : blockObj P a μ n) :
    x.1 * contentIdem P a μ n = x.1 := by
  have h : x.1 * (1 - contentIdem P a μ n) = 0 := x.2
  rw [mul_sub, mul_one, sub_eq_zero] at h
  exact h.symm

lemma subsingleton_blockObj (h : size μ ≠ n) : Subsingleton (blockObj P a μ n) :=
  ⟨fun x y => Subtype.ext (((mem_blockObj x).symm.trans
    ((congrArg (x.1 * ·) (contentIdem_of_ne h)).trans (mul_zero _))).trans
      ((mem_blockObj y).symm.trans
        ((congrArg (y.1 * ·) (contentIdem_of_ne h)).trans (mul_zero _))).symm)⟩

/-- The block of content `μ` vanishes at every other content. -/
lemma vanishesAt_blockObj {ξ : I →₀ ℕ} (h : ξ ≠ μ) : VanishesAt ξ (blockObj P a μ) := by
  intro n w hw x
  refine Subtype.ext ?_
  show weightQuot w * x.1 = 0
  have h0 : weightQuot w * contentIdem P a μ n = 0 := by
    by_cases hn : size μ = n
    · rw [contentIdem_of_eq hn, weightQuot_mul_weightQuot, if_neg fun e => h ?_]
      rw [← hw, e]
    · rw [contentIdem_of_ne hn, mul_zero]
  rw [← mem_blockObj x, ← mul_assoc, (commute_cyclotomicMk_weightIdem w x.1).eq, mul_assoc, h0,
    mul_zero]

/-- The block of content `μ` has the weight of `μ` above `lam`. -/
theorem hasWeight_blockObj {X : Type*} [AddCommGroup X]
    (R : GeneralizedRootDatum D.toGeneralizedCartanMatrix X) (lam : X)
    [∀ n, Module.Finite k (CyclotomicAlgebra P n a)] :
    HasWeight R lam (blockObj P a μ) (shiftedWeight R lam μ) where
  weight n := by
    by_cases hn : size μ = n
    · refine .inr ⟨⟨μ, hn⟩, rfl, fun x => Subtype.ext ?_⟩
      show weightQuot _ * x.1 = x.1
      exact (commute_cyclotomicMk_weightIdem _ x.1).eq.trans
        ((congrArg (x.1 * ·) (contentIdem_of_eq hn).symm).trans (mem_blockObj x))
    · exact .inl (subsingleton_blockObj hn)
  finite n := by
    let incl : blockObj P a μ n →ₗ[k] CyclotomicAlgebra P n a :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => (Algebra.smul_def c x.1).symm }
    exact Module.Finite.of_injective incl fun _ _ h => Subtype.ext h
  bounded := ⟨size μ + 1, fun n hn => subsingleton_blockObj (by omega)⟩

lemma cyclotomicMk_E_mul_weightQuot {l : List I} (w : SizeWeight I n)
    (h : (l : Multiset I) = Finsupp.toMultiset w.1) :
    cyclotomicMk P n a (E P l) * weightQuot w = cyclotomicMk P n a (E P l) := by
  rw [← map_mul]
  refine congrArg _ (funext fun ξ => ?_)
  rw [Pi.mul_apply, weightIdem_apply]
  split_ifs with e
  · exact mul_one _
  · rw [mul_zero, E_apply_of_ne]
    exact fun h' => e (Subtype.ext (Finsupp.orderIsoMultiset.injective (h'.symm.trans h)))

/-- The idempotent of a sequence of content `μ` occurs in the word of restrictions of the block
along the sequence read from the right. -/
theorem exists_readDown_blockObj (t : Seq μ) :
    ∃ y, (readDown t.1.reverse (blockObj P a μ) (size μ) y).1 =
      cyclotomicMk P (size μ) a (E P t.1) := by
  have key : ∀ (q : List I) (Y : Modules P a) (n : ℕ) (_ : q.length = n) (w : Y n),
      cyclotomicMk P n a (E P q.reverse) • w = w → ∃ y, readDown q Y n y = w := by
    rintro q Y _ rfl w hw
    exact exists_readDown_eq q Y w hw
  have hmem : cyclotomicMk P (size μ) a (E P t.1) * (1 - contentIdem P a μ (size μ)) = 0 := by
    rw [contentIdem_of_eq rfl, mul_sub, mul_one, cyclotomicMk_E_mul_weightQuot _ t.2, sub_self]
  obtain ⟨y, hy⟩ := key t.1.reverse (blockObj P a μ) (size μ) (by simp)
    ⟨cyclotomicMk P (size μ) a (E P t.1), hmem⟩ (Subtype.ext (by
      show cyclotomicMk P (size μ) a (E P t.1.reverse.reverse) * _ = _
      rw [List.reverse_reverse]
      exact cyclotomicMk_E_mul_self t.1))
  exact ⟨y, congrArg Subtype.val hy⟩

end Cyclotomic

end Canon.KLR

end
