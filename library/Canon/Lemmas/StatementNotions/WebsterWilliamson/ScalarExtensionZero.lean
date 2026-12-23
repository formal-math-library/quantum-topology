import Canon.Lemmas.StatementNotions.WebsterWilliamson.FactoringMaps
import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionShift
import Mathlib.Algebra.Algebra.Operations
import Mathlib.CategoryTheory.Retract
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Maps that vanish after an extension of scalars

Let `C` be a category that is linear over a ring `R`, and `A` an algebra over `R` that is a field of
characteristic zero. If the powers of a number kill all maps between two objects of `C`, then there
are no maps between the objects after an extension of scalars to `A`.

## Main results

* `WebsterWilliamson.ScalarExtension.of_map_eq_zero_iff`: the maps that vanish.
* `WebsterWilliamson.ScalarExtension.eq_zero`
* `WebsterWilliamson.ScalarExtension.eq_zero_of_retract`: the same for direct summands.
* `WebsterWilliamson.ScalarExtension.eq_zero_of_isTorsionBetween`: the same for objects that are
  direct summands of several objects.
-/

open CategoryTheory Limits Idempotents TensorProduct
open scoped Pointwise

/-- After an extension of scalars to a field an element vanishes if and only if it is torsion. -/
theorem WebsterWilliamson.one_tmul_eq_zero_iff_of_faithfulSMul {R A M : Type*} [CommRing R]
    [IsDomain R] [Field A] [Algebra R A] [FaithfulSMul R A] [AddCommGroup M] [Module R M] {x : M} :
    (1 : A) ⊗ₜ[R] x = 0 ↔ ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
  constructor
  · intro h
    let := FractionRing.liftAlgebra R A
    have h₁ : TensorProduct.mk R (FractionRing R) M 1 x = 0 := by
      refine Module.Flat.tensorProduct_mk_injective (FractionRing R) _ A
        ((AlgebraTensorModule.cancelBaseChange R (FractionRing R) A A M).injective ?_)
      simpa using h
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) _).1 h₁
    exact ⟨c, nonZeroDivisors.ne_zero c.2, hc⟩
  · rintro ⟨r, hr, hx⟩
    have h : algebraMap R A r • ((1 : A) ⊗ₜ[R] x) = 0 := by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul, hx, TensorProduct.tmul_zero]
    exact (smul_eq_zero.1 h).resolve_left
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).2 hr)

namespace WebsterWilliamson.ScalarExtension

/-- After an extension of scalars to a field a map vanishes if and only if it is torsion. -/
theorem of_map_eq_zero_iff {R A C : Type*} [CommRing R] [IsDomain R] [Field A] [Algebra R A]
    [FaithfulSMul R A] [Category* C] [Preadditive C] [Linear R C] {X Y : C} {f : X ⟶ Y} :
    (of R A C).map f = 0 ↔ ∃ r : R, r ≠ 0 ∧ r • f = 0 :=
  one_tmul_eq_zero_iff_of_faithfulSMul

section

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C] {X X' X'' Y : C}

/-- The powers of a map that factors through two objects after an extension of scalars. -/
theorem pow_comp_mem_span (u : (of R A C).obj X ⟶ (of R A C).obj X')
    (v : (of R A C).obj X' ⟶ (of R A C).obj X'') (w : (of R A C).obj X'' ⟶ (of R A C).obj X)
    (m : ℕ) :
    End.of (u ≫ v ≫ w) ^ m ∈ Submodule.span A ((of R A C).mapEnd X '' factoring X X' X'' ^ m) := by
  rw [Set.image_pow, ← Submodule.span_pow]
  refine Submodule.pow_mem_pow _ ?_ m
  induction u using hom_induction with
  | add u u' h h' =>
    exact (Preadditive.add_comp _ _ _ u u' (v ≫ w)).symm ▸ Submodule.add_mem _ h h'
  | homMk a f =>
    induction v using hom_induction with
    | add v v' h h' =>
      have := Submodule.add_mem _ h h'
      rwa [← Preadditive.comp_add, ← Preadditive.add_comp] at this
    | homMk b g =>
      induction w using hom_induction with
      | add w w' h h' =>
        have := Submodule.add_mem _ h h'
        rwa [← Preadditive.comp_add, ← Preadditive.comp_add] at this
      | homMk c i =>
        have h := Submodule.smul_mem _ (a * (b * c)) (Submodule.subset_span (R := A)
          ⟨f ≫ g ≫ i, ⟨f, g, i, rfl⟩, rfl⟩ : (of R A C).mapEnd X (f ≫ g ≫ i) ∈
            Submodule.span A ((of R A C).mapEnd X '' factoring X X' X''))
        have h' : (a * (b * c)) • (of R A C).mapEnd X (f ≫ g ≫ i) =
            End.of (homMk a f ≫ homMk b g ≫ homMk c i) :=
          congrArg (homMk · (f ≫ g ≫ i)) (mul_one (a * (b * c)))
        exact h' ▸ h

/-- The maps between combinations of endomorphisms vanish, if they vanish between the endomorphisms.
-/
theorem comp_comp_eq_zero {S : Set (End X)} {T : Set (End Y)}
    (h : ∀ p ∈ S, ∀ q ∈ T, ∀ f : X ⟶ Y, (of R A C).map (p ≫ f ≫ q) = 0)
    {e : End ((of R A C).obj X)} (he : e ∈ Submodule.span A ((of R A C).mapEnd X '' S))
    {e' : End ((of R A C).obj Y)} (he' : e' ∈ Submodule.span A ((of R A C).mapEnd Y '' T))
    (g : (of R A C).obj X ⟶ (of R A C).obj Y) : e ≫ g ≫ e' = 0 := by
  induction he using Submodule.span_induction with
  | zero => exact zero_comp
  | add x y _ _ hx hy => exact (Preadditive.add_comp _ _ _ _ _ _).trans (by rw [hx, hy, add_zero])
  | smul a x _ hx => exact (Linear.smul_comp _ _ _ _ _ _).trans (by rw [hx, smul_zero])
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    induction he' using Submodule.span_induction with
    | zero => exact (congrArg _ comp_zero).trans comp_zero
    | add x y _ _ hx hy =>
      exact (congrArg _ (Preadditive.comp_add _ _ _ _ _ _)).trans
        ((Preadditive.comp_add _ _ _ _ _ _).trans (by rw [hx, hy, add_zero]))
    | smul a x _ hx =>
      exact (congrArg _ (Linear.comp_smul _ _ _ _ _ _)).trans
        ((Linear.comp_smul _ _ _ _ _ _).trans (by rw [hx, smul_zero]))
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      induction g using hom_induction with
      | add f g hf hg =>
        exact (congrArg _ (Preadditive.add_comp _ _ _ _ _ _)).trans
          ((Preadditive.comp_add _ _ _ _ _ _).trans (by rw [hf, hg, add_zero]))
      | homMk a f =>
        have h' : (of R A C).map p ≫ homMk a f ≫ (of R A C).map q =
            a • (of R A C).map (p ≫ f ≫ q) :=
          congrArg (homMk · (p ≫ f ≫ q)) (one_mul (a * 1))
        exact h'.trans ((congrArg (a • ·) (h p hp q hq f)).trans (smul_zero a))

end

variable {R A C : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A] [Category* C]
  [Preadditive C] [Linear R C] {X Y : C} {ℓ : ℕ} (hℓ : ℓ ≠ 0)

include hℓ

/-- If the powers of a number kill all maps between two objects, then there are no maps after an
extension of scalars. -/
theorem eq_zero (h : ∀ f : X ⟶ Y, ∃ n : ℕ, ℓ ^ n • f = 0)
    (f : (of R A C ⋙ toKaroubi _).obj X ⟶ (of R A C ⋙ toKaroubi _).obj Y) : f = 0 := by
  refine Karoubi.hom_ext _ _ ?_
  obtain ⟨f, hf⟩ := f
  change f = 0
  clear hf
  induction f using hom_induction with
  | add f g hf hg => rw [hf, hg, add_zero]
  | homMk a f =>
    obtain ⟨n, hn⟩ := h f
    have h' : (ℓ ^ n : A) • homMk a f = (0 : (of R A C).obj X ⟶ (of R A C).obj Y) := by
      have h₁ := map_nsmul (TensorProduct.mk R A (X ⟶ Y) a) (ℓ ^ n) f
      rw [hn, map_zero] at h₁
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      exact h₁.symm
    exact (smul_eq_zero.1 h').resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hℓ))

/-- If the powers of a number kill all maps between two objects, then there are no maps between
direct summands after an extension of scalars. -/
theorem eq_zero_of_retract [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear R] {K L : Karoubi (ScalarExtension R A C)}
    (r : Retract K ((of R A C ⋙ toKaroubi _).obj X))
    (s : Retract L ((of R A C ⋙ toKaroubi _).obj Y)) {a : ℤ}
    (h : ∀ f : X ⟶ Y⟦a⟧, ∃ n : ℕ, ℓ ^ n • f = 0) (f : K ⟶ L⟦a⟧) : f = 0 := by
  have h₁ : r.r ≫ f ≫ (shiftFunctor _ a).map s.i = 0 := by
    rw [← cancel_mono (((of R A C ⋙ toKaroubi _).commShiftIso a).inv.app Y), zero_comp]
    exact eq_zero hℓ h _
  rw [← Category.id_comp f, ← r.retract, ← Category.comp_id f, ← (shiftFunctor _ a).map_id,
    ← s.retract, Functor.map_comp, Category.assoc, reassoc_of% h₁, zero_comp, comp_zero]

/-- There are no maps after an extension of scalars between objects that are direct summands of
several objects, if powers of `ℓ` kill the maps between endomorphisms that factor through these. -/
theorem eq_zero_of_isTorsionBetween {X' X'' Y' : C} {m : ℕ}
    (h : IsTorsionBetween ℓ m X X' X'' Y Y') {K L : Karoubi (ScalarExtension R A C)}
    (r : Retract K ((of R A C ⋙ toKaroubi _).obj X))
    (r' : Retract K ((of R A C ⋙ toKaroubi _).obj X'))
    (r'' : Retract K ((of R A C ⋙ toKaroubi _).obj X''))
    (s : Retract L ((of R A C ⋙ toKaroubi _).obj Y))
    (s' : Retract L ((of R A C ⋙ toKaroubi _).obj Y')) (f : K ⟶ L) : f = 0 := by
  let F := of R A C
  have key {X X' X'' : C} {K : Karoubi (ScalarExtension R A C)}
      (r : Retract K ((F ⋙ toKaroubi _).obj X)) (r' : Retract K ((F ⋙ toKaroubi _).obj X'))
      (r'' : Retract K ((F ⋙ toKaroubi _).obj X'')) :
      ∃ e ∈ Submodule.span A (F.mapEnd X '' factoring X X' X'' ^ m),
        r.i.f ≫ e = r.i.f ∧ e ≫ r.r.f = r.r.f := by
    refine ⟨_, pow_comp_mem_span (R := R) (A := A) (X := X) (X' := X') (X'' := X'')
      (r.r ≫ r'.i).f (r'.r ≫ r''.i).f (r''.r ≫ r.i).f m, ?_⟩
    have h₁ : r.i ≫ (r.r ≫ r'.i) ≫ (r'.r ≫ r''.i) ≫ r''.r ≫ r.i = r.i := by simp
    have h₂ : ((r.r ≫ r'.i) ≫ (r'.r ≫ r''.i) ≫ r''.r ≫ r.i) ≫ r.r = r.r := by simp
    replace h₁ := congr(Karoubi.Hom.f $h₁)
    replace h₂ := congr(Karoubi.Hom.f $h₂)
    rw [Karoubi.comp_f, Karoubi.comp_f, Karoubi.comp_f] at h₁ h₂
    generalize (r.r ≫ r'.i).f ≫ (r'.r ≫ r''.i).f ≫ (r''.r ≫ r.i).f = e at h₁ h₂
    clear h
    induction m with
    | zero => exact ⟨Category.comp_id _, Category.id_comp _⟩
    | succ m ih =>
      constructor
      · rw [pow_succ]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ih.1)
      · rw [pow_succ']
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ih.2)
  obtain ⟨e, he, he', -⟩ := key r r' r''
  obtain ⟨e', he₁, -, he₁'⟩ := key s s' s'
  have h₀ : e ≫ (r.r ≫ f ≫ s.i).f ≫ e' = 0 :=
    comp_comp_eq_zero (fun p hp q hq f ↦ by
      obtain ⟨n, hn⟩ := h p hp q hq f
      have h' := congr(F.map $hn)
      rw [Functor.map_nsmul, Functor.map_zero, ← Nat.cast_smul_eq_nsmul A] at h'
      exact (smul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero n hℓ))) he he₁ _
  have h₁ : f = r.i ≫ (r.r ≫ f ≫ s.i) ≫ s.r := by simp
  have h₂ := congr(r.i.f ≫ $h₀ ≫ s.r.f)
  rw [h₁]
  refine Karoubi.hom_ext _ _ ?_
  rw [Karoubi.comp_f, Karoubi.comp_f, ← he', ← he₁']
  simpa using h₂

end WebsterWilliamson.ScalarExtension
