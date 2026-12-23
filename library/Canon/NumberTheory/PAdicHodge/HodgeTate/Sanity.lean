import Canon.NumberTheory.PAdicHodge.HodgeTate

open CategoryTheory TensorProduct DirectSum LaurentPolynomial

noncomputable section

universe u

variable (p : ℕ) [Fact p.Prime] {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  (C : Type u) [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
  [SMulCommClass Gal(Kbar/K) ℚ_[p] C]

local notation "χ" => cyclotomicCharacter.galHom p K Kbar
local notation "𝕂" => FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)

omit [MulSemiringAction Gal(Kbar/K) C] [SMulCommClass Gal(Kbar/K) ℚ_[p] C] in
private theorem chi_mul_chi (g : Gal(Kbar/K)) (m n : ℤ) (h : m + n = 0) :
    algebraMap ℚ_[p] C (((χ ^ m) g : ℤ_[p]) : ℚ_[p]) *
      algebraMap ℚ_[p] C (((χ ^ n) g : ℤ_[p]) : ℚ_[p]) = 1 := by
  rw [← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← MonoidHom.mul_apply, ← zpow_add, h,
    zpow_zero, MonoidHom.one_apply, Units.val_one, PadicInt.coe_one, map_one]

namespace HodgeTateSanity

/-- The graded object `K⟨r⟩` over the ring `K = C^{G_K}`. -/
def lineK (r : ℤ) : GradedObject ℤ (ModuleCat.{u} 𝕂) := fun q =>
  ModuleCat.of 𝕂 ↥(if q = r then ⊤ else ⊥ : Submodule 𝕂 𝕂)

/-- The generator `1` of `K⟨r⟩_r`. -/
def lineGen (r : ℤ) : lineK (K := K) (Kbar := Kbar) p C r r :=
  (⟨1, by rw [if_pos rfl]; exact Submodule.mem_top⟩ : ↥(if r = r then ⊤ else ⊥ : Submodule 𝕂 𝕂))

/-- A morphism of `(C_K, G_K)`-modules whose underlying map is bijective is an
isomorphism. -/
theorem nonempty_iso_of_bijective {M N : SemilinearModuleCat C Gal(Kbar/K)} (f : M ⟶ N)
    (hf : Function.Bijective f.hom) : Nonempty (M ≅ N) :=
  ⟨{ hom := f
     inv := ⟨(LinearEquiv.ofBijective f.hom hf).symm.toLinearMap, fun g n =>
       (LinearEquiv.ofBijective f.hom hf).injective (by
         rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply,
           f.comm]
         exact congrArg (N.act g) ((LinearEquiv.ofBijective f.hom hf).apply_symm_apply n).symm)⟩
     hom_inv_id := SemilinearModuleCat.Hom.ext (LinearMap.ext fun m =>
       (LinearEquiv.ofBijective f.hom hf).symm_apply_apply m)
     inv_hom_id := SemilinearModuleCat.Hom.ext (LinearMap.ext fun n =>
       (LinearEquiv.ofBijective f.hom hf).apply_symm_apply n) }⟩

/-- The `(C_K, G_K)`-module `W_ψ = C_K × C_K` of Brinon–Conrad Example 2.4.5, for an
additive character `ψ : G_K → ℚ_p`: `g(a, b) = (g a + ψ(g) g b, g b)`, an extension of `C_K` (the
quotient `(a, b) ↦ b`) by `C_K` (the subobject `C_K × 0`). -/
def extension (ψ : Gal(Kbar/K) → ℚ_[p]) (hψ : ∀ g h, ψ (g * h) = ψ g + ψ h) :
    SemilinearModuleCat C Gal(Kbar/K) where
  carrier := C × C
  act :=
    { toFun := fun g => AddMonoidHom.mk' (fun x : C × C => (g • x.1 + ψ g • g • x.2, g • x.2))
        fun x y => Prod.ext (by
          show g • (x.1 + y.1) + ψ g • g • (x.2 + y.2) =
            (g • x.1 + ψ g • g • x.2) + (g • y.1 + ψ g • g • y.2)
          rw [smul_add, smul_add, smul_add, add_add_add_comm]) (smul_add g x.2 y.2)
      map_one' := AddMonoidHom.ext fun x => Prod.ext (by
          show (1 : Gal(Kbar/K)) • x.1 + ψ 1 • (1 : Gal(Kbar/K)) • x.2 = x.1
          have h1 : ψ 1 = 0 := by
            have h := hψ 1 1
            rw [mul_one] at h
            exact left_eq_add.mp h
          rw [h1, zero_smul, add_zero, one_smul])
        (one_smul _ x.2)
      map_mul' := fun g h => AddMonoidHom.ext fun x => Prod.ext (by
          show (g * h) • x.1 + ψ (g * h) • (g * h) • x.2 =
            g • (h • x.1 + ψ h • h • x.2) + ψ g • g • h • x.2
          rw [hψ, mul_smul, mul_smul, smul_add, smul_comm g (ψ h), add_smul, add_assoc,
            add_comm (ψ h • _)])
        (mul_smul g h x.2) }
  act_smul g c x := Prod.ext (by
      show g • (c * x.1) + ψ g • g • (c * x.2) = (g • c) * (g • x.1 + ψ g • g • x.2)
      rw [smul_mul' g c x.1, smul_mul' g c x.2, mul_add, Algebra.smul_def, Algebra.smul_def,
        mul_left_comm])
    (smul_mul' g c x.2)

/-- The inclusion `ι_i : M_i → ⊕_i M_i` as a morphism of `(C_K, G_K)`-modules. -/
def ofHom {ι : Type} [DecidableEq ι] (M : ι → SemilinearModuleCat C Gal(Kbar/K)) (i : ι) :
    M i ⟶ SemilinearModuleCat.directSum M :=
  ⟨DirectSum.lof C ι (fun i => (M i).carrier) i,
    fun g y => (SemilinearModuleCat.directSum_act_of C M g i y).symm⟩

end HodgeTateSanity

open HodgeTateSanity

local notation "B₀" => HodgeTateRing 2 ℚ_[2]

local notation "W₀" => SemilinearModuleCat.unit ℚ_[2] Gal(ℚ_[2]/ℚ_[2])
local notation "𝕂₀" => FixedPoints.subalgebra ℚ_[2] ℚ_[2] Gal(ℚ_[2]/ℚ_[2])

/-- `g(t^n) = χ(g)^n t^n` in `B_HT`. Catches a `B_HT` carrying Mathlib's coefficientwise
action (no `χ`), the opposite sign `χ(g)^{-n}`, or a twist not multiplicative in the degree.
Catalogue: nt-def-hodge-tate-ring. -/
theorem HodgeTateRing.smul_T (g : Gal(Kbar/K)) (n : ℤ) :
    g • HodgeTateRing.t p C n = HodgeTateRing.ofLaurentPolynomial p C
      (LaurentPolynomial.C (algebraMap ℚ_[p] C ((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p]))) *
        HodgeTateRing.t p C n := by
  show HodgeTateRing.galAct p C g (.single n 1) =
    LaurentPolynomial.C (algebraMap ℚ_[p] C ((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p])) * LaurentPolynomial.T n
  rw [HodgeTateRing.galAct_single, smul_one, AddMonoidAlgebra.single_mul_single, zero_add, one_mul,
    LaurentPolynomial.single_eq_C_mul_T]
  rfl

/-- Characterisation (`gr^0(B_HT) = C_K` as a `G_K`-module): on constants the action is the given
action on `C_K`. Catches an action twisting only `t` and leaving the coefficients fixed.
Catalogue: nt-def-hodge-tate-ring. -/
theorem HodgeTateRing.smul_C (g : Gal(Kbar/K)) (c : C) :
    g • HodgeTateRing.ofLaurentPolynomial p C (LaurentPolynomial.C c) =
      HodgeTateRing.ofLaurentPolynomial p C (LaurentPolynomial.C (g • c)) := by
  show HodgeTateRing.galAct p C g (.single 0 c) = AddMonoidAlgebra.single 0 (g • c)
  rw [HodgeTateRing.galAct_single, zpow_zero, Units.val_one, PadicInt.coe_one, map_one,
    AddMonoidAlgebra.single_mul_single, mul_one, add_zero]

/-- Test (`B_HT^{G_K} = K`, conditional on Tate–Sen): if `C_K(q)^{G_K} = 0` for every `q ≠ 0`
(the Tate–Sen theorem for `C = C_K`), then `b ∈ B_HT` is `G_K`-invariant iff `b` is a constant
`c ∈ K = C_K^{G_K}`. Catches a `B_HT` with Mathlib's coefficientwise action (`t` invariant), or
with the coefficients left fixed (every constant invariant).
Catalogue: nt-def-hodge-tate-ring. -/
theorem HodgeTateRing.smul_eq_self_iff_of_tateSen
    (hTS : ∀ q : ℤ, q ≠ 0 → ∀ c : C, (∀ g : Gal(Kbar/K),
      algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) * g • c = c) → c = 0)
    (b : HodgeTateRing p C) :
    (∀ g : Gal(Kbar/K), g • b = b) ↔
      ∃ c : 𝕂, b = HodgeTateRing.ofLaurentPolynomial p C (LaurentPolynomial.C (c : C)) := by
  have hcoef : ∀ (g : Gal(Kbar/K)) (f : C[T;T⁻¹]) (n : ℤ),
      (HodgeTateRing.galAct p C g f).coeff n =
        algebraMap ℚ_[p] C ((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p]) * g • f.coeff n := by
    intro g f n
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_zero, mul_zero]
    | add x y hx hy =>
      rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, hx, hy, smul_add, mul_add]
    | single m c =>
      rw [HodgeTateRing.galAct_single, AddMonoidAlgebra.single_mul_single, zero_add,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs with h
      · rw [h, mul_comm]
      · rw [smul_zero, mul_zero]
  constructor
  · intro h
    have hinv : ∀ n (g : Gal(Kbar/K)),
        algebraMap ℚ_[p] C ((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p]) * g • b.coeff n = b.coeff n :=
      fun n g => (hcoef g b n).symm.trans (congrArg (fun f : C[T;T⁻¹] => f.coeff n) (h g))
    refine ⟨⟨b.coeff 0, fun g => by
      simpa only [zpow_zero, Units.val_one, PadicInt.coe_one, map_one, one_mul] using hinv 0 g⟩, ?_⟩
    show b = AddMonoidAlgebra.single 0 (b.coeff 0)
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hn
    · rw [hn]
    · exact hTS n (Ne.symm hn) _ (hinv n)
  · rintro ⟨c, rfl⟩ g
    rw [HodgeTateRing.smul_C, c.2 g]

/-- Degenerate: for `K = K̄ = C_K = ℚ_2` (`G_K` and `χ` trivial) every element of `B_HT` is
invariant, `t` included, though `t` is not a constant: the Tate–Sen hypothesis of
`smul_eq_self_iff_of_tateSen` cannot be dropped. Catches a `B_HT` whose ring is not
`C_K[t, t⁻¹]` (`t` a constant) or an action moving elements when `G_K` is trivial.
Catalogue: nt-def-hodge-tate-ring. -/
theorem HodgeTateRing.smul_eq_self_trivialGalois :
    (∀ (g : Gal(ℚ_[2]/ℚ_[2])) (b : B₀), g • b = b) ∧
      ∀ c : ℚ_[2], HodgeTateRing.t 2 ℚ_[2] 1 ≠
        HodgeTateRing.ofLaurentPolynomial 2 ℚ_[2] (LaurentPolynomial.C c) := by
  refine ⟨fun g b => ?_, fun c h => ?_⟩
  · have hg : g = 1 := AlgEquiv.ext fun x => by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.one_apply] using g.commutes x
    rw [hg, one_smul]
  · have h1 := congrArg (fun f : ℚ_[2][T;T⁻¹] => f.coeff 1) h
    change (AddMonoidAlgebra.single 1 (1 : ℚ_[2])).coeff 1 =
      (AddMonoidAlgebra.single 0 c).coeff 1 at h1
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, if_pos rfl, if_neg (by decide : ¬ (0 : ℤ) = 1)] at h1
    exact one_ne_zero h1

/-- Agreement: `D_K(W)_q = W{q}` is the eigenspace `W[q] = {w : g w = χ(g)^{-q} w}` of Brinon–Conrad
Remark 2.3.2. Catches the grading sign flipped (`W{-q}` in degree `q`) or untwisted invariants.
Catalogue: nt-def-the-functor-d-k-rep-c-k-g-k-gr-k. -/
theorem SemilinearModuleCat.hodgeTateFunctor_obj_eq (W : SemilinearModuleCat C Gal(Kbar/K))
    (q : ℤ) : (SemilinearModuleCat.hodgeTateFunctor p C).obj W q =
      ModuleCat.of 𝕂 (W.hodgeTateEigenspace p q) := by
  have key : W.hodgeTatePiece p q = W.hodgeTateEigenspace p q := by
    ext w
    constructor
    · intro h g
      have h' : algebraMap ℚ_[p] C (((χ ^ q) g : ℤ_[p]) : ℚ_[p]) • W.act g w = w := h g
      show W.act g w = algebraMap ℚ_[p] C (((χ ^ (-q)) g : ℤ_[p]) : ℚ_[p]) • w
      conv_rhs => rw [← h']
      rw [smul_smul, chi_mul_chi p C g (-q) q (neg_add_cancel q), one_smul]
    · intro h g
      have h' : W.act g w = algebraMap ℚ_[p] C (((χ ^ (-q)) g : ℤ_[p]) : ℚ_[p]) • w := h g
      show algebraMap ℚ_[p] C (((χ ^ q) g : ℤ_[p]) : ℚ_[p]) • W.act g w = w
      rw [h', smul_smul, chi_mul_chi p C g q (-q) (add_neg_cancel q), one_smul]
  show ModuleCat.of 𝕂 (W.hodgeTatePiece p q) = _
  rw [key]

/-- Test (`D_K(C_K(r)) = K⟨-r⟩`, its half not needing Tate–Sen): `K ⊆ C_K(r){-r}`. Catches the
twist convention of `W{q}` reversed (then `K` lands in degree `r`).
Catalogue: nt-def-the-functor-d-k-rep-c-k-g-k-gr-k. -/
theorem SemilinearModuleCat.fixed_mem_hodgeTatePiece_tateTwist (r : ℤ) (c : 𝕂) :
    (c : C) ∈ ((SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r).hodgeTatePiece p (-r) :=
  fun g => by
    show algebraMap ℚ_[p] C (((χ ^ (-r)) g : ℤ_[p]) : ℚ_[p]) •
      algebraMap ℚ_[p] C (((χ ^ r) g : ℤ_[p]) : ℚ_[p]) • (g • (c : C)) = c
    rw [c.2 g, smul_smul, chi_mul_chi p C g (-r) r (neg_add_cancel r), one_smul]

/-- Test (`D_K(C_K(r)) = K⟨-r⟩`, its non-vanishing half, stated through the functor; no Tate–Sen
needed): `D_K(C_K(r))_{-r} ≠ 0`, since it contains `K`. Catches a `D_K` with the grading sign
flipped (`W{-q}` in degree `q`, so that `K` lands in degree `r`) or one with a zero degree-`q` part.
Catalogue: nt-def-the-functor-d-k-rep-c-k-g-k-gr-k. -/
theorem SemilinearModuleCat.hodgeTateFunctor_obj_tateTwist_nontrivial (r : ℤ) :
    Nontrivial ((SemilinearModuleCat.hodgeTateFunctor p C).obj
      ((SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r) (-r)) := by
  let one : ((SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r).hodgeTatePiece p (-r) :=
    ⟨(1 : C), SemilinearModuleCat.fixed_mem_hodgeTatePiece_tateTwist p C r 1⟩
  exact (⟨⟨one, 0, fun h => (one_ne_zero : (1 : C) ≠ 0) (congrArg Subtype.val h)⟩⟩ :
    Nontrivial (((SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r).hodgeTatePiece p (-r)))

/-- Test (`D_K(C_K(r)) = K⟨-r⟩`, its vanishing half, stated through the functor, conditional on
Tate–Sen): if `C_K(q)^{G_K} = 0` for every `q ≠ 0` (the Tate–Sen theorem for `C = C_K`), then
`D_K(C_K(r))_q = 0` for every `q ≠ -r`. Catches a `D_K` whose degree-`q` part is not cut out by
the twist `χ^q` (e.g. untwisted invariants in every degree, which contain `K` in degree `q`).
Catalogue: nt-def-the-functor-d-k-rep-c-k-g-k-gr-k. -/
theorem SemilinearModuleCat.hodgeTateFunctor_obj_tateTwist_subsingleton_of_tateSen
    (hTS : ∀ q : ℤ, q ≠ 0 → ∀ c : C, (∀ g : Gal(Kbar/K),
      algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) * g • c = c) → c = 0) (r q : ℤ) :
    q ≠ -r → Subsingleton ((SemilinearModuleCat.hodgeTateFunctor p C).obj
      ((SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r) q) := by
  intro hq
  let W := (SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r
  let val : W.hodgeTatePiece p q → C := fun w => w.1
  have hzero : ∀ w : W.hodgeTatePiece p q, w = 0 := fun w => by
    refine Subtype.ext (hTS (q + r) (fun h => hq (eq_neg_of_add_eq_zero_left h)) (val w)
      fun g => ?_)
    have hw : algebraMap ℚ_[p] C (((χ ^ q) g : ℤ_[p]) : ℚ_[p]) •
        algebraMap ℚ_[p] C (((χ ^ r) g : ℤ_[p]) : ℚ_[p]) • (g • val w) = val w := w.2 g
    rw [smul_smul, ← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← MonoidHom.mul_apply,
      ← zpow_add, MonoidHom.zpow_apply, smul_eq_mul] at hw
    exact hw
  exact (⟨fun a b => (hzero a).trans (hzero b).symm⟩ : Subsingleton (W.hodgeTatePiece p q))

/-- Degenerate: `D_K(0) = 0` in every degree. Catches a `D_K` adding a constant summand (e.g. `K`
in degree `0`) independent of `W`. Catalogue: nt-def-the-functor-d-k-rep-c-k-g-k-gr-k. -/
theorem SemilinearModuleCat.hodgeTateFunctor_obj_subsingleton
    (W : SemilinearModuleCat C Gal(Kbar/K)) [Subsingleton W] (q : ℤ) :
    Subsingleton ((SemilinearModuleCat.hodgeTateFunctor p C).obj W q) :=
  inferInstanceAs (Subsingleton (W.hodgeTatePiece p q))

local notation "𝕃" => lineK (K := K) (Kbar := Kbar) p C
local notation "𝕖" => lineGen (K := K) (Kbar := Kbar) p C

/-- `c ↦ c ⊗ 1`, the morphism from `C_K(-r)` to the degree-`r` summand
`C_K(-r) ⊗_K K⟨r⟩_r` of `V(K⟨r⟩)`. -/
def HodgeTateSanity.lineHom (r : ℤ) :
    (SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p (-r) ⟶
      SemilinearModuleCat.hodgeTateRealizationSummand p C (𝕃 r) r :=
  ⟨LinearMap.toSpanSingleton C _ ((1 : C) ⊗ₜ[𝕂] 𝕖 r), fun g (c : C) => by
    have key : ((algebraMap ℚ_[p] C (((χ ^ (-r)) g : ℤ_[p]) : ℚ_[p]) • g • c) •
        ((1 : C) ⊗ₜ[𝕂] 𝕖 r) : C ⊗[𝕂] 𝕃 r r) =
        algebraMap ℚ_[p] C (((χ ^ (-r)) g : ℤ_[p]) : ℚ_[p]) •
          LinearMap.rTensor (𝕃 r r) (DistribSMul.toLinearMap 𝕂 C g)
            (c • ((1 : C) ⊗ₜ[𝕂] 𝕖 r)) := by
      simp only [smul_tmul', smul_eq_mul, mul_one, LinearMap.rTensor_tmul,
        DistribSMul.toLinearMap_apply]
    exact key.trans
      (SemilinearModuleCat.hodgeTateRealizationSummand_act p C _ r g _).symm⟩

/-- `c ↦ c ⊗ 1 ∈ V(K⟨r⟩)` (degree `r`) is injective. -/
theorem HodgeTateSanity.line_injective (r : ℤ) :
    Function.Injective (lineHom p C r ≫
      ofHom C (SemilinearModuleCat.hodgeTateRealizationSummand p C (𝕃 r)) r).hom :=
  fun (c c' : C) h => by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (⨁ q, C ⊗[𝕂] 𝕃 r q) →ₗ[C] C, ∀ c : C,
      ψ (DirectSum.lof C ℤ (fun q => C ⊗[𝕂] 𝕃 r q) r
        (c • ((1 : C) ⊗ₜ[𝕂] 𝕖 r))) = c :=
    ⟨DirectSum.toModule C ℤ C fun q => LinearMap.liftBaseChange C (@id (𝕃 r q →ₗ[𝕂] C)
      (Algebra.linearMap 𝕂 C ∘ₗ (if q = r then ⊤ else ⊥ : Submodule 𝕂 𝕂).subtype)), fun c => by
      rw [DirectSum.toModule_lof]
      show LinearMap.liftBaseChange C (@id (𝕃 r r →ₗ[𝕂] C)
        (Algebra.linearMap 𝕂 C ∘ₗ (if r = r then ⊤ else ⊥ : Submodule 𝕂 𝕂).subtype))
          (c • ((1 : C) ⊗ₜ[𝕂] 𝕖 r)) = c
      rw [map_smul, LinearMap.liftBaseChange_tmul]
      show c • (1 : C) • algebraMap 𝕂 C 1 = c
      simp only [map_one, smul_eq_mul, mul_one]⟩
  rw [← hψ c, ← hψ c']
  exact congrArg ψ h

/-- Test (`V(K⟨r⟩) = C_K(-r)`, Brinon–Conrad Example 2.4.9): `c ↦ c ⊗ 1` (in degree `r`) is an
injective morphism `C_K(-r) → V(K⟨r⟩)` of `(C_K, G_K)`-modules. Catches the degree-`q` summand
twisted by `C_K(q)` instead of `C_K(-q)` (then the map is not `G_K`-equivariant).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
theorem SemilinearModuleCat.hodgeTateRealization_line (r : ℤ) :
    ∃ f : (SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p (-r) ⟶
      (SemilinearModuleCat.hodgeTateRealization p C).obj (𝕃 r), Function.Injective f.hom := by
  exact ⟨lineHom p C r ≫ ofHom C _ r, HodgeTateSanity.line_injective p C r⟩

/-- Test (`V(K⟨r⟩) ≅ C_K(-r)`, Brinon–Conrad Example 2.4.9): `c ↦ c ⊗ 1` (in degree `r`) is an
isomorphism `C_K(-r) ≅ V(K⟨r⟩)` of `(C_K, G_K)`-modules (no Tate–Sen needed). Catches the
degree-`q` summand twisted by `C_K(q)` (not equivariant) and a `V` with extra summands (e.g. every
summand doubled: then `c ↦ c ⊗ 1` is not surjective).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
theorem SemilinearModuleCat.hodgeTateRealization_line_iso (r : ℤ) :
    Nonempty ((SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p (-r) ≅
      (SemilinearModuleCat.hodgeTateRealization p C).obj (𝕃 r)) := by
  have key : ∀ (q : ℤ) (v : 𝕃 r q) (c : C),
      DirectSum.of (fun q => C ⊗[𝕂] 𝕃 r q) q (c ⊗ₜ[𝕂] v) =
        DirectSum.lof C ℤ (fun q => C ⊗[𝕂] 𝕃 r q) r
          ((c * ((show ↥(if q = r then ⊤ else ⊥ : Submodule 𝕂 𝕂) from v).1 : C)) •
            ((1 : C) ⊗ₜ[𝕂] 𝕖 r)) := by
    intro q v c
    by_cases hq : q = r
    · subst hq
      have hv : v = (show ↥(if q = q then ⊤ else ⊥ : Submodule 𝕂 𝕂) from v).1 • 𝕖 q :=
        Subtype.ext (mul_one _).symm
      rw [DirectSum.lof_eq_of, smul_tmul', smul_eq_mul, mul_one]
      conv_lhs => rw [hv, ← smul_tmul, Subalgebra.smul_def, smul_eq_mul, mul_comm]
    · have hv1 : (show ↥(if q = r then ⊤ else ⊥ : Submodule 𝕂 𝕂) from v).1 = 0 := by
        have hmem : ∀ x : 𝕂, x ∈ (if q = r then ⊤ else ⊥ : Submodule 𝕂 𝕂) → x = 0 :=
          fun x hx => by rw [if_neg hq] at hx; exact (Submodule.mem_bot 𝕂).1 hx
        exact hmem _ (show ↥(if q = r then ⊤ else ⊥ : Submodule 𝕂 𝕂) from v).2
      have hv : v = 0 := Subtype.ext hv1
      rw [hv1, hv, tmul_zero, map_zero, ZeroMemClass.coe_zero, mul_zero, zero_smul, map_zero]
  let f : (SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p (-r) ⟶
      (SemilinearModuleCat.hodgeTateRealization p C).obj (𝕃 r) :=
    lineHom p C r ≫ ofHom C _ r
  refine HodgeTateSanity.nonempty_iso_of_bijective C f
    ⟨HodgeTateSanity.line_injective p C r, ?_⟩
  intro (x : ⨁ q, C ⊗[𝕂] 𝕃 r q)
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero f.hom⟩
  | of q y =>
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero f.hom).trans
      (map_zero (DirectSum.of (fun q => C ⊗[𝕂] 𝕃 r q) q)).symm⟩
    | tmul c v => exact ⟨_, (key q v c).symm⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, ((map_add f.hom a b).trans (congrArg₂ (· + ·) ha hb)).trans
        (map_add (DirectSum.of (fun q => C ⊗[𝕂] 𝕃 r q) q) y z).symm⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add f.hom a b).trans (congrArg₂ (· + ·) ha hb)⟩

/-- Degenerate: `V(0) = 0`. Catches a `V` with a summand not built from `D` (e.g. `gr^0(B_HT)`
itself). Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
theorem SemilinearModuleCat.hodgeTateRealization_obj_subsingleton
    (D : GradedObject ℤ (ModuleCat.{u} 𝕂)) (hD : ∀ q, Subsingleton (D q)) :
    Subsingleton ((SemilinearModuleCat.hodgeTateRealization p C).obj D) := by
  have h : ∀ q (z : C ⊗[𝕂] D q), z = 0 := fun q z => by
    have := hD q
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul c v => rw [Subsingleton.elim v 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun (x y : ⨁ q, C ⊗[𝕂] D q) => DirectSum.ext (β := fun q => C ⊗[𝕂] D q) fun q => by
    rw [h q (x q), h q (y q)]⟩

/-- Agreement (`V(D) = ⊕_q C_K(-q) ⊗_K D_q` as a `G_K`-module): on the degree-`r` summand,
`g(c ⊗ d) = χ(g)^{-r} g(c) ⊗ d`. Catches the degree-`q` summand twisted by `C_K(q)` instead of
`C_K(-q)` (`χ(g)^r` in place of `χ(g)^{-r}`), or an action leaving `c` fixed.
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
theorem SemilinearModuleCat.hodgeTateRealization_act_of (D : GradedObject ℤ (ModuleCat.{u} 𝕂))
    (r : ℤ) (c : C) (d : D r) (g : Gal(Kbar/K)) :
    ((SemilinearModuleCat.hodgeTateRealization p C).obj D).act g
        (DirectSum.of (fun q => C ⊗[𝕂] D q) r (c ⊗ₜ d)) =
      DirectSum.of (fun q => C ⊗[𝕂] D q) r
        ((algebraMap ℚ_[p] C (((χ ^ (-r)) g : ℤ_[p]) : ℚ_[p]) * g • c) ⊗ₜ d) := by
  refine (SemilinearModuleCat.directSum_act_of C
    (SemilinearModuleCat.hodgeTateRealizationSummand p C D) g r (c ⊗ₜ d)).trans ?_
  rw [SemilinearModuleCat.hodgeTateRealizationSummand_act, LinearMap.rTensor_tmul,
    DistribSMul.toLinearMap_apply, smul_tmul', smul_eq_mul]
  rfl

/-- Characterisation (grading): `γ_W(t^n ⊗ w) = t^{n+q} ⊗ w` for `w ∈ W{q}`. Catches `w ∈ W{q}`
sent to `t^{-q} ⊗ w`, or to `1 ⊗ w` (degrees not respected).
Catalogue: nt-con-hodge-tate-comparison-morphism. -/
theorem SemilinearModuleCat.hodgeTateRingComparison_tmul (W : SemilinearModuleCat C Gal(Kbar/K))
    (n q : ℤ) (w : W.hodgeTatePiece p q) :
    W.hodgeTateRingComparison p C
        (HodgeTateRing.t p C n ⊗ₜ DirectSum.lof 𝕂 ℤ (fun q => W.hodgeTatePiece p q) q w) =
      HodgeTateRing.t p C (n + q) ⊗ₜ[C] (w : W) := by
  rw [SemilinearModuleCat.hodgeTateRingComparison, LinearMap.liftBaseChange_tmul,
    DirectSum.toModule_lof]
  show HodgeTateRing.t p C n • (HodgeTateRing.t p C q ⊗ₜ[C] (w : W)) =
    HodgeTateRing.t p C (n + q) ⊗ₜ[C] (w : W)
  rw [TensorProduct.smul_tmul', smul_eq_mul]
  congr 1
  exact (LaurentPolynomial.T_add n q).symm

/-- Characterisation (`G_K`-equivariance on invariants): `γ_W(1 ⊗ w)` is `G_K`-invariant in
`B_HT ⊗_{C_K} W` for `w ∈ W{q}`. Catches `t^{-q} ⊗ w` (or `1 ⊗ w`), which is not invariant.
Catalogue: nt-con-hodge-tate-comparison-morphism. -/
theorem SemilinearModuleCat.hodgeTateRingComparison_invariant
    (W : SemilinearModuleCat C Gal(Kbar/K)) (q : ℤ) (w : W.hodgeTatePiece p q) (g : Gal(Kbar/K)) :
    (g • HodgeTateRing.t p C q) ⊗ₜ[C] W.act g w = W.hodgeTateRingComparison p C
      (1 ⊗ₜ DirectSum.lof 𝕂 ℤ (fun q => W.hodgeTatePiece p q) q w) := by
  have h1 : W.hodgeTateRingComparison p C
      (1 ⊗ₜ DirectSum.lof 𝕂 ℤ (fun q => W.hodgeTatePiece p q) q w) =
      HodgeTateRing.t p C q ⊗ₜ[C] (w : W) := by
    rw [SemilinearModuleCat.hodgeTateRingComparison, LinearMap.liftBaseChange_tmul, one_smul,
      DirectSum.toModule_lof]
    all_goals rfl
  have hw : algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) • W.act g (w : W) = w := by
    rw [← MonoidHom.zpow_apply]; exact w.2 g
  have ht : g • HodgeTateRing.t p C q =
      algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) • HodgeTateRing.t p C q := by
    show HodgeTateRing.galAct p C g (.single q 1) =
      algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) • AddMonoidAlgebra.single q (1 : C)
    rw [HodgeTateRing.galAct_single, smul_one, AddMonoidAlgebra.single_mul_single, zero_add,
      one_mul, AddMonoidAlgebra.smul_single', mul_one]
  rw [h1, ht, TensorProduct.smul_tmul, hw]

/-- Degenerate: for `K = K̄ = C_K = ℚ_2` (`G_K` and `χ` trivial, so `C_K{q} = C_K` for every `q`),
`γ_W` for `W = C_K` is not injective: `γ(1 ⊗ 1_{(0)}) = 1 ⊗ 1 = γ(t⁻¹ ⊗ 1_{(1)})`, so the
injectivity of `γ_W` needs Tate–Sen. Catches a `γ_W` injective by construction, one that does not
send the piece `W{q}` of `D_K(W)` to `t^q ⊗ W` inside `B_HT ⊗_{C_K} W`.
Catalogue: nt-con-hodge-tate-comparison-morphism. -/
theorem SemilinearModuleCat.hodgeTateRingComparison_not_injective_trivialGalois :
    ¬ Function.Injective ((W₀).hodgeTateRingComparison 2 ℚ_[2]) := by
  intro h
  have hg : ∀ g : Gal(ℚ_[2]/ℚ_[2]), g = 1 := fun g =>
    AlgEquiv.ext fun x => by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.one_apply] using g.commutes x
  have hmem : ∀ q : ℤ, (1 : ℚ_[2]) ∈ (W₀).hodgeTatePiece 2 q := fun q g => by
    rw [hg g]
    show algebraMap ℚ_[2] ℚ_[2] ((((cyclotomicCharacter.galHom 2 ℚ_[2] ℚ_[2] ^ q) 1 : ℤ_[2]ˣ) :
      ℤ_[2]) : ℚ_[2]) • ((1 : Gal(ℚ_[2]/ℚ_[2])) • (1 : ℚ_[2])) = 1
    rw [map_one, Units.val_one, PadicInt.coe_one, map_one, one_smul, one_smul]
  have hγ : ∀ (n q : ℤ), (W₀).hodgeTateRingComparison 2 ℚ_[2]
      (HodgeTateRing.t 2 ℚ_[2] n ⊗ₜ
        DirectSum.lof 𝕂₀ ℤ (fun q => (W₀).hodgeTatePiece 2 q) q ⟨(1 : ℚ_[2]), hmem q⟩) =
      HodgeTateRing.t 2 ℚ_[2] (n + q) ⊗ₜ[ℚ_[2]]
        ((⟨(1 : ℚ_[2]), hmem 0⟩ : (W₀).hodgeTatePiece 2 0) : W₀) :=
    fun n q => by
      rw [SemilinearModuleCat.hodgeTateRingComparison, LinearMap.liftBaseChange_tmul,
        DirectSum.toModule_lof]
      show HodgeTateRing.t 2 ℚ_[2] n • (HodgeTateRing.t 2 ℚ_[2] q ⊗ₜ[ℚ_[2]]
        ((⟨(1 : ℚ_[2]), hmem 0⟩ : (W₀).hodgeTatePiece 2 0) : W₀)) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      exact congrArg (· ⊗ₜ[ℚ_[2]] ((⟨(1 : ℚ_[2]), hmem 0⟩ : (W₀).hodgeTatePiece 2 0) : W₀))
        (LaurentPolynomial.T_add n q).symm
  have h01 := h ((hγ 0 0).trans ((congrArg (fun n => HodgeTateRing.t 2 ℚ_[2] n ⊗ₜ[ℚ_[2]]
    ((⟨(1 : ℚ_[2]), hmem 0⟩ : (W₀).hodgeTatePiece 2 0) : W₀))
      ((add_zero (0 : ℤ)).trans (neg_add_cancel (1 : ℤ)).symm : (0 : ℤ) + 0 = -1 + 1)).trans
      (hγ (-1) 1).symm))
  have h1 := congrArg (LinearMap.lTensor B₀
    (DirectSum.component 𝕂₀ ℤ (fun q => (W₀).hodgeTatePiece 2 q) 0)) h01
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, DirectSum.component.lof_self,
    DirectSum.component.of, dif_neg (by decide : ¬ (1 : ℤ) = 0), tmul_zero] at h1
  let l : (W₀).hodgeTatePiece 2 0 →ₗ[𝕂₀] B₀ :=
    ((Algebra.linearMap ℚ_[2] B₀).restrictScalars 𝕂₀) ∘ₗ ((W₀).hodgeTatePiece 2 0).subtype
  have h2 := congrArg (LinearMap.liftBaseChange B₀ l) h1
  rw [LinearMap.liftBaseChange_tmul, map_zero] at h2
  change HodgeTateRing.t 2 ℚ_[2] 0 * algebraMap ℚ_[2] B₀ 1 = 0 at h2
  rw [map_one, mul_one] at h2
  have h3 := congrArg (fun f : ℚ_[2][T;T⁻¹] => f.coeff 0) h2
  change (AddMonoidAlgebra.single 0 (1 : ℚ_[2])).coeff 0 = (0 : ℚ_[2][T;T⁻¹]).coeff 0 at h3
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at h3
  exact one_ne_zero h3

/-- Degenerate: the zero `(C_K, G_K)`-module is Hodge–Tate. Catches a condition that demands a
nonzero `D_K(W)` or a fixed dimension. Catalogue: nt-def-hodge-tate-representation. -/
theorem SemilinearModuleCat.isHodgeTate_of_subsingleton (W : SemilinearModuleCat C Gal(Kbar/K))
    [Subsingleton W] : W.IsHodgeTate p := by
  have h : ∀ q (z : C ⊗[𝕂] W.hodgeTatePiece p q), z = 0 := fun q z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul c v => rw [Subsingleton.elim v 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y _ => DirectSum.ext (β := fun q => C ⊗[𝕂] W.hodgeTatePiece p q) fun q => by
    rw [h q (x q), h q (y q)], fun w => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Degenerate: the zero `ℚ_p`-representation is Hodge–Tate. Catches a `Representation.IsHodgeTate`
that demands a nonzero `D_HT(V)` or tests something other than `C_K ⊗_{ℚ_p} V`.
Catalogue: nt-def-hodge-tate-representation. -/
theorem Representation.isHodgeTate_of_subsingleton {V : Type u} [AddCommGroup V]
    [Module ℚ_[p] V] [Subsingleton V] (ρ : Representation ℚ_[p] Gal(Kbar/K) V) :
    ρ.IsHodgeTate p C := by
  have h : ∀ z : C ⊗[ℚ_[p]] V, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul c v => rw [Subsingleton.elim v 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  have : Subsingleton (SemilinearModuleCat.baseChange p (C := C) ρ) :=
    ⟨fun x y => (h x).trans (h y).symm⟩
  exact SemilinearModuleCat.isHodgeTate_of_subsingleton p C _

/-- Agreement: `D_HT(V)_q = (C_K ⊗_{ℚ_p} V)[q]`, the `χ^{-q}`-eigenspace. Catches a `D_HT` built on
a Tate twist of `C_K ⊗ V` (grading shifted) or on `V` itself.
Catalogue: nt-def-hodge-tate-representation. -/
theorem Representation.hodgeTateModule_eq {V : Type u} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : Representation ℚ_[p] Gal(Kbar/K) V) (q : ℤ) :
    ρ.hodgeTateModule p C q =
      ModuleCat.of 𝕂 ((SemilinearModuleCat.baseChange p (C := C) ρ).hodgeTateEigenspace p q) :=
  SemilinearModuleCat.hodgeTateFunctor_obj_eq p C _ q

/-- Test (`C_K(r)` is Hodge–Tate, conditional on Tate–Sen): if `C_K(q)^{G_K} = 0` for every
`q ≠ 0` (the Tate–Sen theorem for `C = C_K`), then `ξ_{C_K(r)}` is bijective for every `r`.
Catches an `IsHodgeTate` with the degree sign of `W{q}` reversed in `ξ_W`, or one demanding more
than bijectivity of `ξ_W` (e.g. `W = 0`, which the zero module alone would not refute).
Catalogue: nt-def-hodge-tate-representation. -/
theorem SemilinearModuleCat.tateTwist_isHodgeTate_of_tateSen
    (hTS : ∀ q : ℤ, q ≠ 0 → ∀ c : C, (∀ g : Gal(Kbar/K),
      algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) * g • c = c) → c = 0) (r : ℤ) :
    ((SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r).IsHodgeTate p := by
  let W := (SemilinearModuleCat.unit C Gal(Kbar/K)).tateTwist p r
  let val : ∀ q, W.hodgeTatePiece p q → C := fun _ w => w.1
  have hpiece : ∀ (q : ℤ) (w : W.hodgeTatePiece p q) (g : Gal(Kbar/K)),
      algebraMap ℚ_[p] C ((χ g ^ (q + r) : ℤ_[p]ˣ) : ℤ_[p]) * g • val q w = val q w :=
    fun q w g => by
    have hw : algebraMap ℚ_[p] C (((χ ^ q) g : ℤ_[p]) : ℚ_[p]) •
        algebraMap ℚ_[p] C (((χ ^ r) g : ℤ_[p]) : ℚ_[p]) • (g • val q w) = val q w := w.2 g
    rw [smul_smul, ← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← MonoidHom.mul_apply,
      ← zpow_add, MonoidHom.zpow_apply, smul_eq_mul] at hw
    exact hw
  have hzero : ∀ (q : ℤ), q ≠ -r → ∀ w : W.hodgeTatePiece p q, w = 0 := fun q hq w =>
    Subtype.ext (hTS (q + r) (fun h => hq (eq_neg_of_add_eq_zero_left h)) _ (hpiece q w))
  have hfix : ∀ (w : W.hodgeTatePiece p (-r)) (g : Gal(Kbar/K)), g • val (-r) w = val (-r) w :=
    fun w g => by
      simpa only [neg_add_cancel, zpow_zero, Units.val_one, PadicInt.coe_one, map_one, one_mul]
        using hpiece (-r) w g
  let one : W.hodgeTatePiece p (-r) :=
    ⟨(1 : C), SemilinearModuleCat.fixed_mem_hodgeTatePiece_tateTwist p C r 1⟩
  let s : C →ₗ[C] ⨁ q : ℤ, C ⊗[𝕂] W.hodgeTatePiece p q :=
    DirectSum.lof C ℤ (fun q => C ⊗[𝕂] W.hodgeTatePiece p q) (-r) ∘ₗ
      LinearMap.toSpanSingleton C _ ((1 : C) ⊗ₜ[𝕂] one)
  have hξs : ∀ c : C, W.hodgeTateComparison p (s c) = c := fun c => by
    show W.hodgeTateComparison p (DirectSum.lof C ℤ _ (-r) (c • ((1 : C) ⊗ₜ[𝕂] one))) = c
    rw [SemilinearModuleCat.hodgeTateComparison, DirectSum.toModule_lof, map_smul,
      LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply]
    exact mul_one c
  have hsξ : ∀ x, s (W.hodgeTateComparison p x) = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact (congrArg s (map_zero (W.hodgeTateComparison p))).trans (map_zero s)
    | of q y =>
      induction y using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        exact (congrArg s (map_zero (W.hodgeTateComparison p))).trans (map_zero s)
      | tmul c w =>
        rw [← DirectSum.lof_eq_of C, SemilinearModuleCat.hodgeTateComparison,
          DirectSum.toModule_lof, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply]
        by_cases hq : q = -r
        · subst hq
          let w' : 𝕂 := ⟨val (-r) w, fun g => hfix w g⟩
          have hw : w = w' • one := Subtype.ext (mul_one (val (-r) w)).symm
          show DirectSum.lof C ℤ (fun q => C ⊗[𝕂] W.hodgeTatePiece p q) (-r)
            ((c • val (-r) w) • ((1 : C) ⊗ₜ[𝕂] one)) = _
          rw [smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
          conv_rhs => rw [hw, ← smul_tmul, Subalgebra.smul_def, smul_eq_mul]
          rw [mul_comm]
        · have h0 : c • ((0 : W.hodgeTatePiece p q) : W) = 0 := by
            rw [ZeroMemClass.coe_zero, smul_zero]
          rw [hzero q hq w, tmul_zero, map_zero]
          exact (congrArg s h0).trans (map_zero s)
      | add y z hy hz =>
        rw [map_add]
        exact (congrArg s (map_add _ _ _)).trans ((map_add s _ _).trans (congrArg₂ (· + ·) hy hz))
    | add x y hx hy =>
      exact (congrArg s (map_add _ x y)).trans ((map_add s _ _).trans (congrArg₂ (· + ·) hx hy))
  exact ⟨Function.LeftInverse.injective hsξ, Function.LeftInverse.surjective hξs⟩

/-- Agreement: the object part of the functor `D_HT` is `Representation.hodgeTateModule`,
`D_HT(V) = D_K(C_K ⊗_{ℚ_p} V)`. Catches a `D_HT` functor whose objects are not those of the
module's `D_HT(V)`. Catalogue: nt-def-hodge-tate-representation. -/
theorem FDRep.hodgeTateFunctor_obj (C₀ : Type) [Field C₀] [Algebra ℚ_[p] C₀]
    [MulSemiringAction Gal(Kbar/K) C₀] [SMulCommClass Gal(Kbar/K) ℚ_[p] C₀]
    (V : FDRep ℚ_[p] Gal(Kbar/K)) :
    (FDRep.hodgeTateFunctor p C₀).obj V = Representation.hodgeTateModule p C₀ V.ρ :=
  rfl

/-- Non-instance: for `K = K̄ = C_K = ℚ_2` (`G_K` and `χ` trivial, so `C_K{q} = C_K` for every
`q`), the trivial representation `C_K` is not Hodge–Tate: `ξ` identifies degrees `0` and `1`.
Catches `IsHodgeTate` asking only that `ξ_W` be surjective (injectivity dropped).
Catalogue: nt-def-hodge-tate-representation. -/
theorem SemilinearModuleCat.not_isHodgeTate_unit_trivialGalois : ¬ (W₀).IsHodgeTate 2 := by
  intro h
  have hg : ∀ g : Gal(ℚ_[2]/ℚ_[2]), g = 1 := fun g =>
    AlgEquiv.ext fun x => by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.one_apply] using g.commutes x
  have hmem : ∀ q : ℤ, (1 : ℚ_[2]) ∈ (W₀).hodgeTatePiece 2 q := fun q g => by
    rw [hg g]
    show algebraMap ℚ_[2] ℚ_[2] ((((cyclotomicCharacter.galHom 2 ℚ_[2] ℚ_[2] ^ q) 1 : ℤ_[2]ˣ) :
      ℤ_[2]) : ℚ_[2]) • ((1 : Gal(ℚ_[2]/ℚ_[2])) • (1 : ℚ_[2])) = 1
    rw [map_one, Units.val_one, PadicInt.coe_one, map_one, one_smul, one_smul]
  have hξ : ∀ (q : ℤ) (w : (W₀).hodgeTatePiece 2 q), (W₀).hodgeTateComparison 2
      (DirectSum.lof ℚ_[2] ℤ (fun q => ℚ_[2] ⊗[𝕂₀] (W₀).hodgeTatePiece 2 q) q (1 ⊗ₜ w)) = w :=
    fun q w => by
      rw [SemilinearModuleCat.hodgeTateComparison, DirectSum.toModule_lof,
        LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply]
  have h0 : DirectSum.lof ℚ_[2] ℤ (fun q => ℚ_[2] ⊗[𝕂₀] (W₀).hodgeTatePiece 2 q) 0
      ((1 : ℚ_[2]) ⊗ₜ ⟨(1 : ℚ_[2]), hmem 0⟩) -
      DirectSum.lof ℚ_[2] ℤ (fun q => ℚ_[2] ⊗[𝕂₀] (W₀).hodgeTatePiece 2 q) 1
      ((1 : ℚ_[2]) ⊗ₜ ⟨(1 : ℚ_[2]), hmem 1⟩) = 0 :=
    h.1 (by rw [map_sub, hξ, hξ, map_zero]; exact sub_self (1 : ℚ_[2]))
  have h1 := congrArg (fun z : ⨁ q, ℚ_[2] ⊗[𝕂₀] (W₀).hodgeTatePiece 2 q => z 0) h0
  simp only [DirectSum.sub_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
    DirectSum.of_eq_of_ne _ _ _ (by decide : (0 : ℤ) ≠ 1), DirectSum.zero_apply, sub_zero] at h1
  have h2 := congrArg (((W₀).hodgeTatePiece 2 0).subtype.liftBaseChange ℚ_[2]) h1
  rw [LinearMap.liftBaseChange_tmul, map_zero, Submodule.subtype_apply, one_smul] at h2
  exact (one_ne_zero : (1 : ℚ_[2]) ≠ 0) h2

/-- Non-instance (Brinon–Conrad Example 2.4.5, conditional on Tate–Sen): let `ψ : G_K → ℚ_p` be an
additive character that is not a coboundary in `C_K` (no `c` with `g(c) - c = ψ(g)` for all `g`;
for `C = C_K` e.g. `ψ = log ∘ χ`, by Tate's `H^1(G_K, C_K) = K · [log χ]`), and assume
`C_K(q)^{G_K} = 0` for `q ≠ 0`. Then the non-split extension `0 → C_K → W_ψ → C_K → 0`,
`g(a, b) = (g a + ψ(g) g b, g b)`, is not Hodge–Tate, while `ξ_{W_ψ}` is injective: `D_K(W_ψ)` is
`K × 0` in degree `0`, so `ξ` misses `(0, 1)`. Catches `IsHodgeTate` asking only that `ξ_W` be
injective (surjectivity dropped).
Catalogue: nt-def-hodge-tate-representation. -/
theorem SemilinearModuleCat.not_isHodgeTate_extension_of_tateSen
    (hTS : ∀ q : ℤ, q ≠ 0 → ∀ c : C, (∀ g : Gal(Kbar/K),
      algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) * g • c = c) → c = 0)
    (ψ : Gal(Kbar/K) → ℚ_[p]) (hψ : ∀ g h, ψ (g * h) = ψ g + ψ h)
    (hcob : ¬ ∃ c : C, ∀ g : Gal(Kbar/K), g • c - c = algebraMap ℚ_[p] C (ψ g)) :
    Function.Injective ((extension p C ψ hψ).hodgeTateComparison p) ∧
      ¬ (extension p C ψ hψ).IsHodgeTate p := by
  let W := extension p C ψ hψ
  have hact : ∀ (q : ℤ) (w : W.hodgeTatePiece p q) (g : Gal(Kbar/K)),
      algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) *
          (g • (w.1 : C × C).1 + ψ g • g • (w.1 : C × C).2) = (w.1 : C × C).1 ∧
        algebraMap ℚ_[p] C ((χ g ^ q : ℤ_[p]ˣ) : ℤ_[p]) * g • (w.1 : C × C).2 =
          (w.1 : C × C).2 := fun q w g => by
    have hw : algebraMap ℚ_[p] C (((χ ^ q) g : ℤ_[p]) : ℚ_[p]) • W.act g w = w := w.2 g
    rw [MonoidHom.zpow_apply] at hw
    exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  have hsnd : ∀ (q : ℤ) (w : W.hodgeTatePiece p q), (w.1 : C × C).2 = 0 := fun q w => by
    by_cases hq : q = 0
    · subst hq
      have hfix : ∀ g : Gal(Kbar/K), g • (w.1 : C × C).2 = (w.1 : C × C).2 := fun g => by
        have h := (hact 0 w g).2
        rwa [zpow_zero, Units.val_one, PadicInt.coe_one, map_one, one_mul] at h
      by_contra hb
      refine hcob ⟨-(w.1 : C × C).1 * ((w.1 : C × C).2)⁻¹, fun g => ?_⟩
      have h1 := (hact 0 w g).1
      rw [zpow_zero, Units.val_one, PadicInt.coe_one, map_one, one_mul, hfix g,
        Algebra.smul_def] at h1
      rw [smul_mul', smul_neg, smul_inv'', hfix g]
      linear_combination (-((w.1 : C × C).2)⁻¹) * h1 +
        algebraMap ℚ_[p] C (ψ g) * mul_inv_cancel₀ hb
    · exact hTS q hq _ fun g => (hact q w g).2
  have hzero : ∀ (q : ℤ), q ≠ 0 → ∀ w : W.hodgeTatePiece p q, w = 0 := fun q hq w => by
    refine Subtype.ext (Prod.ext (hTS q hq _ fun g => ?_) (hsnd q w))
    have h := (hact q w g).1
    rwa [hsnd q w, smul_zero, smul_zero, add_zero] at h
  have hfix0 : ∀ (w : W.hodgeTatePiece p 0) (g : Gal(Kbar/K)),
      g • (w.1 : C × C).1 = (w.1 : C × C).1 := fun w g => by
    have h := (hact 0 w g).1
    rwa [hsnd 0 w, smul_zero, smul_zero, add_zero, zpow_zero, Units.val_one, PadicInt.coe_one,
      map_one, one_mul] at h
  have hsndξ : ∀ x, (W.hodgeTateComparison p x : C × C).2 = 0 := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; rfl
    | of q y =>
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; rfl
      | tmul c w =>
        rw [← DirectSum.lof_eq_of C, SemilinearModuleCat.hodgeTateComparison,
          DirectSum.toModule_lof, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply]
        show c * (w.1 : C × C).2 = 0
        rw [hsnd q w, mul_zero]
      | add y z hy hz =>
        rw [map_add, map_add]
        show (_ : C) + _ = 0
        rw [hy, hz, add_zero]
    | add x y hx hy =>
      rw [map_add]
      show (_ : C) + _ = 0
      rw [hx, hy, add_zero]
  let one : W.hodgeTatePiece p 0 := ⟨((1 : C), (0 : C)), fun g => by
    show algebraMap ℚ_[p] C ((χ g ^ (0 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) •
      ((g • (1 : C) + ψ g • g • (0 : C), g • (0 : C)) : C × C) = ((1 : C), (0 : C))
    rw [zpow_zero, Units.val_one, PadicInt.coe_one, map_one, one_smul,
      smul_one, smul_zero, smul_zero, add_zero]⟩
  let s : W →ₗ[C] ⨁ q : ℤ, C ⊗[𝕂] W.hodgeTatePiece p q :=
    DirectSum.lof C ℤ (fun q => C ⊗[𝕂] W.hodgeTatePiece p q) 0 ∘ₗ
      LinearMap.toSpanSingleton C _ ((1 : C) ⊗ₜ[𝕂] one) ∘ₗ LinearMap.fst C C C
  have hsξ : ∀ x, s (W.hodgeTateComparison p x) = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact (congrArg s (map_zero (W.hodgeTateComparison p))).trans (map_zero s)
    | of q y =>
      induction y using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        exact (congrArg s (map_zero (W.hodgeTateComparison p))).trans (map_zero s)
      | tmul c w =>
        rw [← DirectSum.lof_eq_of C, SemilinearModuleCat.hodgeTateComparison,
          DirectSum.toModule_lof, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply]
        by_cases hq : q = 0
        · subst hq
          let w' : 𝕂 := ⟨(w.1 : C × C).1, fun g => hfix0 w g⟩
          have hw : w = w' • one :=
            Subtype.ext (Prod.ext (mul_one _).symm ((hsnd 0 w).trans (mul_zero _).symm))
          show DirectSum.lof C ℤ (fun q => C ⊗[𝕂] W.hodgeTatePiece p q) 0
            ((c * (w.1 : C × C).1) • ((1 : C) ⊗ₜ[𝕂] one)) = _
          rw [smul_tmul', smul_eq_mul, mul_one]
          conv_rhs => rw [hw, ← smul_tmul, Subalgebra.smul_def, smul_eq_mul]
          rw [mul_comm]
        · have h0 : c • ((0 : W.hodgeTatePiece p q) : W) = 0 := by
            rw [ZeroMemClass.coe_zero, smul_zero]
          rw [hzero q hq w, tmul_zero, map_zero]
          exact (congrArg s h0).trans (map_zero s)
      | add y z hy hz =>
        rw [map_add]
        exact (congrArg s (map_add _ _ _)).trans ((map_add s _ _).trans (congrArg₂ (· + ·) hy hz))
    | add x y hx hy =>
      exact (congrArg s (map_add _ x y)).trans ((map_add s _ _).trans (congrArg₂ (· + ·) hx hy))
  refine ⟨Function.LeftInverse.injective hsξ, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h.2 (((0 : C), (1 : C)) : C × C)
  exact one_ne_zero ((congrArg Prod.snd hx).symm.trans (hsndξ x))

end
