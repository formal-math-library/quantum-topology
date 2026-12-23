import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PowerWeights
import Mathlib.CategoryTheory.Retract

/-!
# Retracts of products with pullbacks

A sheaf on `B` splits products with `B` if every sheaf on a product `D × B` is a retract of its
product with a sheaf on `D`, as the regular representation does on the classifying stack of a
reductive group.  The exterior powers of such a sheaf split products with the powers of `B`.

## Main definitions and results

* `SatakeTheory.IsRetractOfClass`: retracts of the objects of an isomorphism class.
* `SatakeTheory.SplitsAlong p c`, `SatakeTheory.SplitsProducts B c`: classes of sheaves that split.
* `SatakeTheory.SplitsProducts.pi`: finite powers.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.Tori
open Limits (Fan HasBinaryProducts HasFiniteProducts HasLimit HasTerminal IsLimit IsTerminal)

noncomputable section

namespace SatakeTheory

section

variable {C E : Type*} [Category* C] [Category* E] {A A' A₁ : C} {c c' : Skeleton C}

/-- An object is a retract of the objects of an isomorphism class. -/
def IsRetractOfClass (A : C) (c : Skeleton C) : Prop :=
  ∃ A' : C, toSkeleton A' = c ∧ Nonempty (Retract A A')

theorem isRetractOfClass_toSkeleton : IsRetractOfClass A (toSkeleton A') ↔
    Nonempty (Retract A A') := by
  refine ⟨fun ⟨A₁, h, ⟨r⟩⟩ => ?_, fun h => ⟨A', rfl, h⟩⟩
  obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h
  exact ⟨r.trans (.ofIso e)⟩

theorem IsRetractOfClass.of_retract (h : IsRetractOfClass A c) (r : Retract A₁ A) :
    IsRetractOfClass A₁ c := by
  obtain ⟨A', h, ⟨r'⟩⟩ := h
  exact ⟨A', h, ⟨r.trans r'⟩⟩

theorem IsRetractOfClass.tensor [MonoidalCategory C] (h : IsRetractOfClass A c)
    (h' : IsRetractOfClass A' c') : IsRetractOfClass (A ⊗ A') (c * c') := by
  obtain ⟨B, rfl, ⟨r⟩⟩ := h
  obtain ⟨B', rfl, ⟨r'⟩⟩ := h'
  exact ⟨B ⊗ B', Skeleton.toSkeleton_tensorObj _ _, ⟨⟨r.i ⊗ₘ r'.i, r.r ⊗ₘ r'.r, by simp⟩⟩⟩

end

variable {k : Type u} [Field k] [CharZero k] {B B' D W Y : Prestack k}

/-- Pullback keeps retracts. -/
theorem IsRetractOfClass.pullback {M : sheafColours Y} {c : SheafClasses Y}
    (h : IsRetractOfClass M c) (f : W ⟶ Y) :
    IsRetractOfClass ((colourPullback f).obj M) (pullbackClass f c) := by
  obtain ⟨M', rfl, ⟨r⟩⟩ := h
  exact ⟨_, toSkeleton_colourPullback f M', ⟨r.map _⟩⟩

/-- Every sheaf on `Y` is a retract of the product of the class `c` with a pullback along `p`. -/
def SplitsAlong (p : Y ⟶ D) (c : SheafClasses Y) : Prop :=
  ∀ M : sheafColours Y, ∃ d, IsRetractOfClass M (pullbackClass p d * c)

/-- Every sheaf on a product with `B` is a retract of the product of the class `c` with a pullback
from the other factor. -/
def SplitsProducts (B : Prestack k) (c : SheafClasses B) : Prop :=
  ∀ ⦃Y D : Prestack k⦄ (q : Y ⟶ B) (p : Y ⟶ D), IsPointwiseEquivalence (prod.lift q p) →
    SplitsAlong p (pullbackClass q c)

/-- **Composites** of maps along which sheaves split. -/
theorem SplitsAlong.comp {f : W ⟶ Y} {p : Y ⟶ D} {b : SheafClasses W} {c : SheafClasses Y}
    (hf : SplitsAlong f b) (hp : SplitsAlong p c) :
    SplitsAlong (f ≫ p) (pullbackClass f c * b) := fun M => by
  obtain ⟨e, hM⟩ := hf M
  obtain ⟨N, rfl⟩ : ∃ N : sheafColours Y, toSkeleton N = e := Quotient.exists_rep e
  obtain ⟨L, rfl⟩ : ∃ L : sheafColours W, toSkeleton L = b := Quotient.exists_rep b
  obtain ⟨d, hd⟩ := hp N
  rw [← toSkeleton_colourPullback, ← Skeleton.toSkeleton_tensorObj,
    isRetractOfClass_toSkeleton] at hM
  refine ⟨d, ?_⟩
  rw [← pullbackClass_pullbackClass, ← mul_assoc, ← map_mul]
  exact ((hd.pullback f).tensor (isRetractOfClass_toSkeleton.2 ⟨.refl L⟩)).of_retract hM.some

/-- Along an equivalence all sheaves are pullbacks. -/
theorem splitsAlong_of_isPointwiseEquivalence {f : W ⟶ Y} (hf : IsPointwiseEquivalence f) :
    SplitsAlong f 1 := fun M => by
  have := isEquivalence_colourPullback hf
  refine ⟨toSkeleton ((colourPullback f).objPreimage M), ?_⟩
  rw [mul_one, ← toSkeleton_colourPullback, isRetractOfClass_toSkeleton]
  exact ⟨.ofIso ((colourPullback f).objObjPreimageIso M).symm⟩

namespace SplitsProducts

variable {c : SheafClasses B} {c' : SheafClasses B'}

/-- It is enough to know the products themselves. -/
theorem of_prod
    (h : ∀ D, SplitsAlong (prod.snd B D) (pullbackClass (prod.fst B D) c)) : SplitsProducts B c :=
  fun Y D q p hqp => by
    have := (splitsAlong_of_isPointwiseEquivalence hqp).comp (h D)
    rwa [mul_one, pullbackClass_pullbackClass, prod.lift_fst, prod.lift_snd] at this

/-- **Products** of stacks with splitting sheaves. -/
theorem prod (hB : SplitsProducts B c) (hB' : SplitsProducts B' c') :
    SplitsProducts (Prestack.prod B B')
      (pullbackClass (prod.fst B B') c * pullbackClass (prod.snd B B') c') := fun Y D q p h => by
  let f : Y ⟶ Prestack.prod B' D := prod.lift (q ≫ prod.snd B B') p
  have h₁ := (hB _ f h.lift_assoc).comp (hB' (prod.fst B' D) (prod.snd B' D) (by
    rw [show prod.lift (prod.fst B' D) (prod.snd B' D) = 𝟙 _ from
      prod.hom_ext (by rw [prod.lift_fst, Category.id_comp])
        (by rw [prod.lift_snd, Category.id_comp])]
    exact isPointwiseEquivalence_id _))
  rw [prod.lift_snd, pullbackClass_pullbackClass, prod.lift_fst] at h₁
  rwa [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, mul_comm]

/-- **Equivalent stacks** have corresponding splitting sheaves. -/
theorem of_isPointwiseEquivalence (hB : SplitsProducts B c) {e : B' ⟶ B}
    (he : IsPointwiseEquivalence e) : SplitsProducts B' (pullbackClass e c) := fun Y D q p h => by
  have h' : prod.lift (q ≫ e) p = prod.lift q p ≫ prod.map e (𝟙 D) := prod.hom_ext
    (by rw [Category.assoc, prod.map_fst, prod.lift_fst, ← Category.assoc, prod.lift_fst])
    (by rw [Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id, prod.lift_snd])
  rw [pullbackClass_pullbackClass]
  exact hB (q ≫ e) p (h' ▸ h.comp (he.prodMap D))

/-- **Finite powers** of stacks with splitting sheaves. -/
theorem pi (hB : SplitsProducts B c) (J : Type*) [Fintype J] :
    ∀ {P : Prestack k} {p : J → (P ⟶ B)} (_ : IsLimit (Fan.mk P p)),
      SplitsProducts P (∏ j, pullbackClass (p j) c) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ {P : Prestack k} {p : J → (P ⟶ B)}
    (_ : IsLimit (Fan.mk P p)), SplitsProducts P (∏ j, pullbackClass (p j) c))
    (fun J J' _ e ih P p h => ?_) (fun {P p} h Y D q r hr => ?_) (fun J _ ih P p h => ?_) J
  · let _ := Fintype.ofEquiv J' e.symm
    rw [← e.prod_comp]
    exact ih (Fan.isLimitEquivOfEquiv e _ h)
  · have : IsIso (prod.snd P D) := ⟨prod.lift (Fan.IsLimit.lift h fun j => j.elim) (𝟙 D),
      prod.hom_ext (Fan.IsLimit.hom_ext h _ _ fun j => j.elim)
        (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
      prod.lift_snd _ _⟩
    rw [Fintype.prod_empty, map_one]
    refine splitsAlong_of_isPointwiseEquivalence ?_
    rw [← prod.lift_snd q r]
    exact hr.comp (isPointwiseEquivalence_of_isIso _)
  · have := hasFiniteProducts_prestack k
    let Q := ∏ᶜ fun _ : J => B
    let e : P ⟶ Prestack.prod B Q := prod.lift (p none) (Limits.Pi.lift fun j => p (some j))
    let t : Prestack.prod B Q ⟶ P := Fan.IsLimit.lift h fun j =>
      j.elim (prod.fst B Q) fun j => prod.snd B Q ≫ Limits.Pi.π _ j
    have ht : ∀ j, t ≫ p j = j.elim (prod.fst B Q) fun j => prod.snd B Q ≫ Limits.Pi.π _ j :=
      Fan.IsLimit.fac h _
    have he : ∀ j, e ≫ prod.snd B Q ≫ Limits.Pi.π _ j = p (some j) := fun j => by
      rw [← Category.assoc, prod.lift_snd, Limits.Pi.lift_π]
    have : IsIso e := by
      refine ⟨t, Fan.IsLimit.hom_ext h _ _ fun j => ?_,
        prod.hom_ext ?_ (Limits.Pi.hom_ext _ _ fun j => ?_)⟩
      · change (e ≫ t) ≫ p j = 𝟙 P ≫ p j
        rw [Category.assoc, ht, Category.id_comp]
        exact match j with
          | none => prod.lift_fst _ _
          | some j => he j
      · rw [Category.assoc, prod.lift_fst, ht, Category.id_comp]
        rfl
      · rw [Category.assoc, Category.assoc, he, ht, Category.id_comp]
        rfl
    have h' := (hB.prod (ih (Limits.productIsProduct fun _ : J => B))).of_isPointwiseEquivalence
      (isPointwiseEquivalence_of_isIso e)
    rw [map_mul, pullbackClass_pullbackClass, prod.lift_fst, map_prod, map_prod] at h'
    rw [Fintype.prod_option]
    refine (congrArg (SplitsProducts P) (congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_))).mp
      h'
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass]
    exact congrArg (fun f => pullbackClass f c) (he j)

end SplitsProducts

end SatakeTheory

end
