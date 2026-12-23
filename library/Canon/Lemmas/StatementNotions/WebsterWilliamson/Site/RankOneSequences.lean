import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RegularSystem
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear

/-!
# Exact sequences for constant Weil sheaves of rank one

Let the Frobenius automorphism act by a unit `u` on constant sheaves of rank one. The sheaf with
values in a ring is the cokernel of the difference of the translation and `u` on the regular Weil
sheaf. The `ℓ`-adic sheaf with values in the quotients by the powers of `ℓ` is a quotient of it, and
the kernel is the projective system where the transition maps are the products with `ℓ`.

## Main definitions

* `WebsterWilliamson.translation S F R`: the translation on the regular Weil sheaf.
* `WebsterWilliamson.powerSystem r`: the projective system of copies of a ring where the transition
  maps are the products with `r`.

## Main results

* `WebsterWilliamson.exists_shortExact_regularSystem`: the sequence for the regular Weil sheaf.
* `WebsterWilliamson.exists_shortExact_quotients`: the sequence for the multiples of the powers.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {R : Type} [CommRing R]

section Translation

variable (u : Rˣ)

/-- The difference of the translation of functions on the integers and a unit. -/
def translationSub : (ℤ →₀ R) →ₗ[R] ℤ →₀ R :=
  (Finsupp.domLCongr (Equiv.addRight (1 : ℤ))).toLinearMap - (u : R) • LinearMap.id

theorem translationSub_single (n : ℤ) (r : R) :
    translationSub u (.single n r) = .single (n + 1) r - (u : R) • .single n r := by
  simp [translationSub]

theorem injective_translationSub : Function.Injective (translationSub u) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h (n : ℤ) : x (n + -1) = u * x n :=
    sub_eq_zero.1 (by simpa [translationSub] using DFunLike.congr_fun hx n)
  by_contra h₀
  let n := x.support.min' (Finsupp.support_nonempty_iff.2 h₀)
  have h₁ : x n ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem ..)
  have := x.support.min'_le (n + -1)
    (Finsupp.mem_support_iff.2 (by rwa [h, Ne, Units.mul_right_eq_zero]))
  lia

/-- The evaluation of functions on the integers, as Laurent polynomials, at a unit. -/
def evalUnit : (ℤ →₀ R) →ₗ[R] R := Finsupp.linearCombination R fun n ↦ ((u ^ n : Rˣ) : R)

theorem evalUnit_single (n : ℤ) (r : R) : evalUnit u (.single n r) = r * (u ^ n : Rˣ) :=
  Finsupp.linearCombination_single ..

theorem exact_translationSub : Function.Exact (translationSub u) (evalUnit u) := by
  refine LinearMap.exact_iff.2 (le_antisymm (fun x hx ↦ ?_) ?_)
  · let N := LinearMap.range (translationSub u)
    have h (n : ℤ) : N.mkQ (.single n 1) = (u ^ n : Rˣ) • N.mkQ (.single 0 1) :=
      eq_of_apply_zero_eq (x := fun n ↦ N.mkQ (.single n 1)) (y := fun n ↦ (u ^ n : Rˣ) • N.mkQ _)
        (MulAction.injective u) (fun n ↦ (sub_eq_zero.1 (by
          rw [Units.smul_def, ← map_smul, ← map_sub, ← translationSub_single]
          exact (Submodule.Quotient.mk_eq_zero N).2 ⟨_, rfl⟩)).symm)
            (fun n ↦ by rw [smul_smul, zpow_add_one, mul_comm]) (by simp) n
    have h' : N.mkQ = LinearMap.toSpanSingleton R _ (N.mkQ (.single 0 1)) ∘ₗ evalUnit u :=
      Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring (by
        simpa [evalUnit_single, Units.smul_def] using h n)
    exact (Submodule.Quotient.mk_eq_zero N).1 (congr($h' x).trans
      (by simp [LinearMap.mem_ker.1 hx]))
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simpa using add_mem hx hy
    | single n r =>
      rw [translationSub_single, LinearMap.mem_ker, map_sub, map_smul, evalUnit_single,
        evalUnit_single, zpow_add_one, Units.val_mul, smul_eq_mul]
      ring

end Translation

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The translation on the regular Weil sheaf. -/
def translation (R : Type) [CommRing R] : Weil.regularSystem S F R ⟶ Weil.regularSystem S F R :=
  constantMap S F (f := (Weil.translationAut R).hom) rfl

/-- The constant projective system with values in a ring. -/
abbrev constantValues (R : Type) [CommRing R] : ℕᵒᵖ ⥤ ModuleCat.{0} R :=
  (Functor.const ℕᵒᵖ).obj (.of R R)

/-- The constant Weil sheaf with values in a ring, as a quotient of the regular Weil sheaf. -/
theorem exists_shortExact_regularSystem (u : Rˣ) :
    ∃ (g : _ ⟶ Weil.constantSystem S F (scalarAut (constantValues R) u)) (w : _),
      (ShortComplex.mk (translation S F R - (u : R) • 𝟙 _) g w).ShortExact := by
  let T : (ℤ →₀ R) ≃ₗ[R] ℤ →₀ R := Finsupp.domLCongr (Equiv.addRight (1 : ℤ))
  let M := (Functor.const ℕᵒᵖ).obj (ModuleCat.of R (ℤ →₀ R))
  let f : M ⟶ M := (Functor.const _).map (ModuleCat.ofHom (translationSub u))
  let g : M ⟶ constantValues R := (Functor.const _).map (ModuleCat.ofHom (evalUnit u))
  have hf : (Weil.translationAut R).hom ≫ f = f ≫ (Weil.translationAut R).hom :=
    NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ((map_sub T (T x) _).trans (congrArg (T (T x) - ·) (map_smul T _ _))).symm))
  have hg : (Weil.translationAut R).hom ≫ g = g ≫ (scalarAut (constantValues R) u).hom := by
    refine NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (Finsupp.lhom_ext' fun n ↦
      LinearMap.ext_ring ?_))
    have h : T (.single n 1) = .single (n + 1) 1 := Finsupp.domLCongr_single ..
    refine (congrArg (evalUnit u) h).trans ((evalUnit_single u _ _).trans
      (Eq.trans ?_ (congrArg ((u : R) • ·) (evalUnit_single u n 1)).symm))
    rw [zpow_add_one, mul_comm (u ^ n), Units.val_mul, one_mul, one_mul, smul_eq_mul]
  obtain ⟨w, h⟩ := shortExact_constantMap (S := S) (F := F) hf hg
    (fun _ ↦ injective_translationSub u) (fun _ ↦ exact_translationSub u)
      fun _ r ↦ ⟨.single 0 r, (evalUnit_single u 0 r).trans (by simp)⟩
  exact ⟨_, w, h⟩

theorem scalarAut_hom_comp {M N : ℕᵒᵖ ⥤ ModuleCat.{0} R} (u : Rˣ) (f : M ⟶ N) :
    (scalarAut M u).hom ≫ f = f ≫ (scalarAut N u).hom := by
  have h (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) : (scalarAut M u).hom = (u : R) • 𝟙 M := rfl
  rw [h, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The projective system of copies of a ring where the transition maps are the products with an
element `r`. -/
def powerSystem (r : R) : ℕᵒᵖ ⥤ ModuleCat.{0} R :=
  .ofOpSequence (X := fun _ ↦ .of R R) fun _ ↦ r • 𝟙 _

theorem powerSystem_map (r : R) (m : ℕ) :
    (powerSystem r).map (homOfLE m.le_succ).op = r • 𝟙 (.of R R) :=
  Functor.ofOpSequence_map_homOfLE_succ _ m

/-- The multiples of the powers of an element of a ring. -/
def powerInclusion (r : R) : powerSystem r ⟶ constantValues R :=
  NatTrans.ofOpSequence (fun m ↦ r ^ m • 𝟙 (.of R R)) fun m ↦ by
    have h : (r • 𝟙 (ModuleCat.of R R)) ≫ (r ^ m • 𝟙 _) = r ^ (m + 1) • 𝟙 _ := by
      rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']
    exact (congrArg (· ≫ _) (powerSystem_map r m)).trans (h.trans (Category.comp_id _).symm)

/-- The projections to the quotients by the powers of `ℓ`. -/
def toQuotients (ℓ : ℕ) (R : Type) [CommRing R] : constantValues R ⟶ adicQuotients ℓ R where
  app m := ModuleCat.ofHom (Submodule.mkQ (Ideal.span {(ℓ : R)} ^ m.unop))

/-- The constant `ℓ`-adic Weil sheaf of rank one, as a quotient. -/
theorem exists_shortExact_quotients [IsDomain R] [CharZero R] {ℓ : ℕ} (hℓ : ℓ ≠ 0) (u : Rˣ) :
    ∃ w, (ShortComplex.mk (constantMap S F (scalarAut_hom_comp u (powerInclusion (ℓ : R))))
      (constantMap S F (scalarAut_hom_comp u (toQuotients ℓ R))) w).ShortExact := by
  refine shortExact_constantMap _ _ (fun m ↦ mul_right_injective₀ (M₀ := R)
    (pow_ne_zero m.unop (Nat.cast_ne_zero.2 hℓ))) (fun m x ↦ ?_) fun _ ↦ Submodule.mkQ_surjective _
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

end WebsterWilliamson
