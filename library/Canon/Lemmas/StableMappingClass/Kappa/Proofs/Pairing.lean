/-
The first kappa class is the pairing of the crossed homomorphism of the surface word.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedSignature
import Canon.Casson.Morita.Proofs.Core.GenusThreeCore
import Canon.Lemmas.StableMappingClass.FibreIntegral.CrossedPairing
import Canon.Lemmas.StableMappingClass.Kappa.SplitKappa

/-!
# The first kappa class and the pairing of the crossed homomorphism

On the extension of the stabiliser of the surface word by the closed surface group the class of a
loop and Morita's crossed homomorphism are crossed homomorphisms with values in the first homology.
Their pairing is the Euler class off the section, so the first kappa class is the integral of the
square of the pairing.  This is the pairing of the crossed homomorphism with itself, which Morita
compares with Meyer's signature.

## Main results

* `StableMappingClass.Kappa.eq_omega_of_invariant`: the invariant form.
* `StableMappingClass.Kappa.exists_kappaOne_pairing`: the first kappa class is the pairing.
-/

open CategoryTheory hiding Aut
open Finsupp groupCohomology Matrix
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer form expo)
open FiniteTypeFoundations.MoritaCore

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ}

/-- The two standard forms on the classes of words are opposite. -/
theorem form_expo (a b : FreeGroup (Fin g ⊕ Fin g)) :
    form (expo a) (expo b) = -omega (cl a) (cl b) := by
  induction a using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    induction b using FreeGroup.induction_on with
    | C1 => simp
    | of y =>
      rcases x with x | x <;> rcases y with y | y <;>
        simp [Surface.Johnson.form_single, Matrix.J, Matrix.one_apply, Pi.single_apply, eq_comm]
    | inv_of y ih => rw [Surface.Johnson.expo_inv, cl_inv, map_neg, map_neg, ih]
    | mul b b' hb hb' =>
      rw [Surface.Johnson.expo_mul, cl_mul, map_add, map_add, hb, hb', neg_add]
  | inv_of x ih =>
    rw [Surface.Johnson.expo_inv, cl_inv, map_neg, map_neg, LinearMap.neg_apply,
      LinearMap.neg_apply, ih]
  | mul a a' ha ha' =>
    rw [Surface.Johnson.expo_mul, cl_mul, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, ha, ha', neg_add]

/-- The class of an element of the closed surface group. -/
def closedClass : surfaceGroup g →* Multiplicative (Vec g) :=
  PresentedGroup.toGroup (f := fun a => .ofAdd (Pi.single a 1)) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr]
    exact congrArg Multiplicative.ofAdd cl_surfaceRelator

/-- The class of a word of the closed surface group is that of the word. -/
theorem closedClass_mk (v : FreeGroup (Fin g ⊕ Fin g)) :
    closedClass (PresentedGroup.mk {surfaceRelator g} v) = .ofAdd (cl v) :=
  rfl

/-- A skew form with rational values that is invariant under the stabiliser of the surface word is
the standard one as soon as its values at the pairs of generators sum to the genus. -/
theorem eq_omega_of_invariant (hg : 1 ≤ g) {F : Vec g →ₗ[ℤ] Vec g →ₗ[ℤ] ℚ}
    (hskew : ∀ u v, F v u = -F u v)
    (hinv : ∀ (α : wordStabilizer g) (u v : Vec g),
      F (classMatrix (α : Aut g) *ᵥ u) (classMatrix (α : Aut g) *ᵥ v) = F u v)
    (hsum : ∑ i : Fin g, F (Pi.single (.inl i) 1) (Pi.single (.inr i) 1) = g) (u v : Vec g) :
    F u v = omega u v := by
  classical
  let e : Fin g ⊕ Fin g → Vec g := fun p => Pi.single p 1
  -- clear the denominators
  let N : ℕ := ∏ p, ∏ q, (F (e p) (e q)).den
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun p _ => Finset.prod_ne_zero_iff.2 fun q _ => (F _ _).den_nz)
  have hK : ∀ p q, ∃ z : ℤ, (z : ℚ) = N * F (e p) (e q) := fun p q => by
    obtain ⟨m, hm⟩ : (F (e p) (e q)).den ∣ N :=
      (Finset.dvd_prod_of_mem (fun q => (F (e p) (e q)).den) (Finset.mem_univ q)).trans
        (Finset.dvd_prod_of_mem (fun p => ∏ q, (F (e p) (e q)).den) (Finset.mem_univ p))
    refine ⟨m * (F (e p) (e q)).num, ?_⟩
    rw [hm]
    push_cast
    rw [mul_comm _ (m : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose K hK using hK
  have hF : ∀ u v : Vec g, (N : ℚ) * F u v = (u ⬝ᵥ of K *ᵥ v : ℤ) := by
    let L : Vec g →ₗ[ℤ] Vec g →ₗ[ℤ] ℚ :=
      (Matrix.toLinearMap₂' ℤ (of K)).compr₂ (Int.castAddHom ℚ).toIntLinearMap
    have h : N • F = L := (Pi.basisFun ℤ (Fin g ⊕ Fin g)).ext fun p =>
      (Pi.basisFun ℤ (Fin g ⊕ Fin g)).ext fun q => by
        simpa [L, e, Matrix.toLinearMap₂'_apply'] using (hK p q).symm
    intro u v
    have h' := LinearMap.congr_fun (LinearMap.congr_fun h u) v
    simpa [L, Matrix.toLinearMap₂'_apply'] using h'
  have hval : ∀ (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) p q, e p ⬝ᵥ A *ᵥ e q = A p q :=
    fun A p q => by simp [e]
  obtain ⟨c, hc⟩ := eq_smul_J_of_invariant hg (K := of K)
    (Matrix.ext fun p q => (Int.cast_inj (α := ℚ)).1 (by
      rw [transpose_apply, Matrix.neg_apply, of_apply, of_apply, Int.cast_neg, hK, hK, hskew,
        mul_neg]))
    (fun α => Matrix.ext fun p q => (Int.cast_inj (α := ℚ)).1 (by
      have h := hF (classMatrix (α : Aut g) *ᵥ e p) (classMatrix (α : Aut g) *ᵥ e q)
      rw [hinv, ← hK, mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec,
        ← Matrix.mul_assoc, hval] at h
      exact h.symm))
  have hc' : (c : ℚ) = -N := by
    have h : ∑ i : Fin g, (N : ℚ) * F (e (.inl i)) (e (.inr i)) = ∑ i : Fin g, -(c : ℚ) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hF, hval, hc]
        simp [Matrix.J]
    rw [← Finset.mul_sum, hsum] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hg' : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    apply mul_left_cancel₀ hg'
    linarith
  apply mul_left_cancel₀ hN
  rw [hF, hc, omega_eq_dotProduct, omegaMatrix, smul_mulVec, dotProduct_smul, neg_mulVec,
    dotProduct_neg]
  push_cast
  rw [smul_eq_mul]
  push_cast
  rw [hc']
  ring


section Pairing

variable {G : Type} [Group G] (ρ : G →* wordStabilizer g)

/-- The action on the classes. -/
def classAct : Representation ℤ G (Vec g) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp classHom).comp
    ((wordStabilizer g).subtype.comp ρ)

/-- The action is that of the matrix. -/
theorem classAct_apply (φ : G) (v : Vec g) : classAct ρ φ v = classMatrix (ρ φ : Aut g) *ᵥ v := by
  simp [classAct, classHom]

/-- The form with rational values. -/
def ratOmega : Vec g →ₗ[ℤ] Vec g →ₗ[ℤ] ℚ :=
  omega.compr₂ (Int.castAddHom ℚ).toIntLinearMap

/-- The values of the rational form. -/
theorem ratOmega_apply (u v : Vec g) : ratOmega u v = (omega u v : ℤ) := rfl

/-- The form is invariant. -/
theorem ratOmega_classAct (φ : G) (u v : Vec g) :
    ratOmega (classAct ρ φ u) (classAct ρ φ v) = ratOmega u v := by
  rw [ratOmega_apply, ratOmega_apply, classAct_apply, classAct_apply, omega_mulVec]

/-- The class of the loop of an element of the bundle. -/
def bundleClass (x : SurfaceBundle (closedAction ρ)) : Vec g :=
  (closedClass x.left).toAdd

/-- The class is a crossed homomorphism. -/
theorem bundleClass_mul (x y : SurfaceBundle (closedAction ρ)) :
    bundleClass ρ (x * y) = bundleClass ρ x +
      classAct ρ (SemidirectProduct.rightHom x) (bundleClass ρ y) := by
  obtain ⟨v, hv⟩ := PresentedGroup.mk_surjective {surfaceRelator g} y.left
  have h : closedClass (pointedAct g (ρ x.right) (PresentedGroup.mk {surfaceRelator g} v)) =
      .ofAdd (classMatrix (ρ x.right : Aut g) *ᵥ cl v) := by
    rw [pointedAct_mk, closedClass_mk, cl_apply]
  rw [bundleClass, bundleClass, bundleClass, SemidirectProduct.mul_left, map_mul, toAdd_mul, ← hv,
    classAct_apply, closedClass_mk]
  exact congrArg (_ + Multiplicative.toAdd ·) h

/-- The crossed homomorphism. -/
theorem crossed_comp_mul (φ ψ : G) : crossed ((ρ φ : Aut g) * (ρ ψ : Aut g)) =
    crossed (ρ φ : Aut g) + classAct ρ φ (crossed (ρ ψ : Aut g)) := by
  rw [classAct_apply, ← crossed_mul, Subgroup.coe_mul]

/-- The pairing of the class with the crossed homomorphism. -/
def crossedCochain (x : Fin 2 → SurfaceBundle (closedAction ρ)) : ℚ :=
  ratOmega (bundleClass ρ (x 0)) (classAct ρ (x 0).right (crossed (ρ (x 1).right : Aut g)))

/-- The pairing is a cocycle. -/
theorem d_crossedCochain : inhomogeneousCochains.d
    (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 (crossedCochain ρ) = 0 := by
  funext x
  rw [inhomogeneousCochains.d_hom_apply]
  change _ = (0 : ℚ)
  simp [Fin.sum_univ_succ, Fin.contractNth, crossedCochain, bundleClass_mul, crossed_comp_mul,
    ratOmega_classAct]
  ring

/-- The form is the pairing up to a coboundary. -/
theorem formCochain_eq : formCochain ρ = (fun x => crossedCochain ρ (toClosed ρ ∘ x)) +
    inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 fun y =>
      (formFun (y 0).left - omega (crossed (ρ (y 0).right : Aut g)) (cl (y 0).left) : ℤ) := by
  funext x
  have hl : ∀ y, (toClosed ρ y).left = PresentedGroup.mk {surfaceRelator g} y.left := fun _ => rfl
  have hr : ∀ y, (toClosed ρ y).right = y.right := fun _ => rfl
  have h := omega_crossed (ρ (x 0).right) ((ρ (x 0).right : Aut g) (x 1).left)
  have h' := omega_mulVec (ρ (x 0).right) (crossed (ρ (x 1).right : Aut g)) (cl (x 1).left)
  rw [← cl_apply] at h'
  rw [MulAut.inv_apply_self] at h
  rw [Pi.add_apply, inhomogeneousCochains.d_hom_apply]
  simp [Fin.sum_univ_succ, Fin.contractNth, crossedCochain, bundleClass, hl, hr, closedClass_mk,
    crossed_comp_mul, formFun_mul, formCochain, form_expo, ratOmega_apply, h, classAct_apply, h']
  rw [omega_swap (cl (x 0).left) (classMatrix (ρ (x 0).right : Aut g) *ᵥ _)]
  push_cast
  ring

variable (hT : Closing.TwistKernel g)
  {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
  (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)

/-- The classes of words in the section are zero. -/
theorem crossedCochain_inr (x : Fin 2 → G) :
    crossedCochain ρ (SemidirectProduct.inr ∘ x) = 0 := by
  simp [crossedCochain, bundleClass]

/-- The classes of the boundary loops are zero. -/
theorem crossedCochain_loopHom (x : Fin 2 → Multiplicative ℤ × G) :
    crossedCochain ρ (toClosed ρ ∘ loopHom ρ ∘ x) = 0 := by
  have h : toClosed ρ ∘ loopHom ρ ∘ x = SemidirectProduct.inr ∘ fun k => (x k).2 :=
    funext fun k => DFunLike.congr_fun (toClosed_comp_loopHom ρ) (x k)
  rw [h, crossedCochain_inr]

include hψ in
/-- **The first kappa class is the pairing of the crossed homomorphism.** -/
theorem exists_kappaOne_pairing (hg : 1 ≤ g) (hρ : Function.Surjective ρ) :
    ∃ w : cocycles (Rep.trivial ℚ G ℚ) 2,
      IsKappaIntegral SemidirectProduct.rightHom (bundleEuler hT ψ (closedAction ρ)) g 1
        (π (Rep.trivial ℚ G ℚ) 2 w) ∧
      ∀ φ φ', iCocycles (Rep.trivial ℚ G ℚ) 2 w ![φ, φ'] = pairCocycle (ρ φ) (ρ φ') := by
  obtain ⟨B, hB⟩ := exists_splitChains ρ
  obtain ⟨w, hw, hwx⟩ := (exists_splitKappa ρ hT hψ hB).2 0
  -- the square of the form is the square of the pairing up to a coboundary
  have hd : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 2
      (fun x => crossedCochain ρ (toClosed ρ ∘ x)) = 0 := by
    rw [d_comp_hom, d_crossedCochain]
    rfl
  have hdω : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 2 (formCochain ρ) = 0 := by
    rw [formCochain_eq, map_add, hd, zero_add]
    exact funext fun x => d_d_apply (Rep.trivial ℚ (FreeOver ρ) ℚ) _ x
  obtain ⟨H, hH, hHC, -⟩ := exists_powCochain_eq_add_d (k := ℚ) (φ := loopHom ρ) hdω hd
    (formCochain_eq ρ) (formCochain_loopHom ρ) (crossedCochain_loopHom ρ) 1
  -- the transfer closes up the filling in the section
  let φ : ∀ n, Rep.free ℚ G (Fin n → G) ⟶
      Rep.free ℚ G (Fin (n + 2) → SurfaceBundle (closedAction ρ)) :=
    fun n => (-1 : ℚ) • B.transfer (toClosed ρ) SemidirectProduct.inr n
  have hr := rightHom_comp_toClosed ρ
  have hs : (SemidirectProduct.rightHom : SurfaceBundle (closedAction ρ) →* G).comp
      SemidirectProduct.inr = MonoidHom.id G := SemidirectProduct.rightHom_comp_inr
  have hrj := toClosed_comp_loopHom ρ
  have hT' : IsTransfer SemidirectProduct.rightHom (homChains φ) := isTransfer_homChains φ
    (by simp only [φ, Linear.smul_comp, B.transfer_zero hr hs hrj, smul_zero])
    fun n => by simp only [φ, Linear.smul_comp, Linear.comp_smul, B.transfer_comm hr hs hrj]
  have hval : ∀ {n} (f : (Fin (n + 2) → SurfaceBundle (closedAction ρ)) → ℚ),
      (∀ x : Fin (n + 2) → G, f (SemidirectProduct.inr ∘ x) = 0) → ∀ x,
      chainEval f (homChains φ n x) =
        -((-1 : ℚ) ^ n * pullCochain (B.fill n) (fun y => f (toClosed ρ ∘ y)) x) := fun f hf x => by
    rw [chainEval_homChains, pullCochain_smul, B.pullCochain_transfer f hf]
    simp
  have hQ := ratOmega_classAct ρ
  have hι := bundleClass_mul ρ
  have hκ : ∀ φ φ', crossed (ρ (φ * φ') : Aut g) =
      crossed (ρ φ : Aut g) + classAct ρ φ (crossed (ρ φ' : Aut g)) := fun φ φ' => by
    rw [map_mul, Subgroup.coe_mul, crossed_comp_mul]
  obtain ⟨s, hs'⟩ := hT'.exists_eval_crossed_mul (κ := fun φ => crossed (ρ φ : Aut g)) hQ hι hκ
  -- the form on the fibre is the standard one
  have hF : ∀ u v, fibreForm SemidirectProduct.rightHom (classAct ρ) ratOmega (bundleClass ρ)
      (homChains φ 0 ![]) u v = omega u v := by
    refine eq_omega_of_invariant hg (hT'.fibreForm_swap hι) (fun α u v => ?_) ?_
    · obtain ⟨a, rfl⟩ := hρ α
      rw [← classAct_apply, ← classAct_apply]
      exact hT'.fibreForm_map hQ hι a u v
    · have hv := hval (n := 0) (fun x => ratOmega (bundleClass ρ (x 0))
        (classAct ρ (x 0).right (bundleClass ρ (x 1)))) (fun x => by simp [bundleClass]) ![]
      have hform : (fun y : Fin 2 → FreeOver ρ => ratOmega (bundleClass ρ ((toClosed ρ ∘ y) 0))
          (classAct ρ ((toClosed ρ ∘ y) 0).right (bundleClass ρ ((toClosed ρ ∘ y) 1)))) =
            -formCochain ρ := funext fun y => by
        have h : bundleClass ρ (toClosed ρ (y 0)) = cl (y 0).left := rfl
        have h' : bundleClass ρ (toClosed ρ (y 1)) = cl (y 1).left := rfl
        simp only [Function.comp_apply, h, h', classAct_apply, ratOmega_apply, Pi.neg_apply,
          formCochain, form_expo, Int.cast_neg, neg_neg, cl_apply]
        rfl
      have hneg : pullCochain (B.fill 0) (-formCochain ρ) ![] = -(2 * (g : ℚ)) := by
        have h := congrFun (pullCochain_fun_add (B.fill 0) (-formCochain ρ) (formCochain ρ)) ![]
        rw [neg_add_cancel, pullCochain_zero, Pi.add_apply, pullCochain_fill_form ρ hB hdω] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      rw [hform, hneg, pow_zero, one_mul, neg_neg, chainEval_eq_linearCombination] at hv
      have hlin : ∀ f f' : Fin g → G × (Fin 2 → SurfaceBundle (closedAction ρ)) → ℚ,
          ∑ i, (linearCombination ℚ (f i) (homChains φ 0 ![]) -
            linearCombination ℚ (f' i) (homChains φ 0 ![])) =
          linearCombination ℚ (fun b => ∑ i, (f i b - f' i b)) (homChains φ 0 ![]) := by
        intro f f'
        simp only [linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum, mul_sub,
          Finset.sum_sub_distrib]
        rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => _ * f' i b)]
      have h2 : ∑ i : Fin g, (fibreForm SemidirectProduct.rightHom (classAct ρ) ratOmega
          (bundleClass ρ) (homChains φ 0 ![]) (Pi.single (.inl i) 1) (Pi.single (.inr i) 1) -
          fibreForm SemidirectProduct.rightHom (classAct ρ) ratOmega
          (bundleClass ρ) (homChains φ 0 ![]) (Pi.single (.inr i) 1) (Pi.single (.inl i) 1)) =
            2 * (g : ℚ) := by
        rw [← hv]
        refine (hlin _ _).trans (congrArg (fun f => linearCombination ℚ f _) (funext fun b => ?_))
        rw [← hQ b.1, ratOmega_apply, omega_apply]
        simp [ratOmega_apply]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [hT'.fibreForm_swap hι (Pi.single (.inl _) 1), sub_neg_eq_add, ← two_mul] at h2
      rw [← Finset.mul_sum] at h2
      exact mul_left_cancel₀ two_ne_zero h2
  -- the cocycle of the kappa class is the pairing up to a coboundary
  have hfill := B.pullCochain_fill_succ 1 H
  rw [show (fun x => H (loopHom ρ ∘ x)) = 0 from funext (hHC Nat.one_pos), pullCochain_zero]
    at hfill
  let r : G → ℚ := fun a => pullCochain (B.fill 1) H ![a] + s a
  have hr1 : ∀ y : Fin 1 → G, y = ![y 0] := fun y => funext fun i => by fin_cases i; rfl
  have hwr : iCocycles (Rep.trivial ℚ G ℚ) 2 w = fun x => (pairCocycle (ρ (x 0)) (ρ (x 1)) : ℚ) +
      inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) 1 (fun y => r (y 0)) x := by
    funext x
    have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
    have e₁ := hval (n := 2) (fun x : Fin 4 → SurfaceBundle (closedAction ρ) =>
      ratOmega (bundleClass ρ (x 0)) (classAct ρ (SemidirectProduct.rightHom (x 0))
        (crossed (ρ (SemidirectProduct.rightHom (x 1)) : Aut g))) *
      ratOmega (bundleClass ρ (x 2)) (classAct ρ (SemidirectProduct.rightHom (x 2))
        (crossed (ρ (SemidirectProduct.rightHom (x 3)) : Aut g))))
      (fun x => by simp [bundleClass]) x
    have e₂ := hs' (x 0) (x 1)
    rw [← hx] at e₂
    have e₃ := e₁.symm.trans e₂
    have e₄ : crossed (ρ (x 0) : Aut g)⁻¹ =
        -classAct ρ (x 0)⁻¹ (crossed (ρ (x 0) : Aut g)) := by
      have h := hκ (x 0)⁻¹ (x 0)
      rw [inv_mul_cancel, map_one, Subgroup.coe_one, crossed_one, map_inv] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have e₅ := congrFun hfill x
    have e₆ := (hwx x).trans (congrArg (fun f => -pullCochain (B.fill 2) f x) hH)
    rw [pullCochain_fun_add] at e₆
    have e₇ : inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) 1 (pullCochain (B.fill 1) H) x =
        pullCochain (B.fill 1) H ![x 1] - pullCochain (B.fill 1) H ![x 0 * x 1] +
          pullCochain (B.fill 1) H ![x 0] := by
      refine (congrArg (fun f => inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) 1 f x)
        (funext fun y => congrArg _ (hr1 y))).trans ?_
      exact d_one_apply (fun a => pullCochain (B.fill 1) H ![a]) x
    rw [Pi.add_apply, e₇] at e₅
    rw [hF] at e₃
    rw [d_one_apply, pairCocycle, e₄, e₆, Pi.add_apply, map_neg, LinearMap.neg_apply]
    have e₈ : pullCochain (B.fill 2) (powCochain (fun x => crossedCochain ρ (toClosed ρ ∘ x)) 1) x =
        -(s (x 0) + s (x 1) - s (x 0 * x 1) - (omega
          (classAct ρ (x 0)⁻¹ (crossed (ρ (x 0) : Aut g))) (crossed (ρ (x 1) : Aut g)) : ℤ)) := by
      rw [← e₃, neg_neg]
      norm_num
      rfl
    have e₉ : pullCochain (B.fill 2) (inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ)
        (2 * 1 + 1) H) x = -(pullCochain (B.fill 1) H ![x 1] -
          pullCochain (B.fill 1) H ![x 0 * x 1] + pullCochain (B.fill 1) H ![x 0]) :=
      eq_neg_of_add_eq_zero_left e₅
    simp only [r]
    push_cast
    linarith
  let c : cocycles (Rep.trivial ℚ G ℚ) 2 :=
    toCocycles (Rep.trivial ℚ G ℚ) 1 2 fun y : Fin 1 → G => r (y 0)
  have hc : π (Rep.trivial ℚ G ℚ) 2 c = 0 := by
    rw [TrivialCup.π_eq_zero_iff, show (ComplexShape.up ℕ).prev 2 = 1 from
      CochainComplex.prev_nat_succ 1]
    exact ⟨_, rfl⟩
  refine ⟨w - c, by rwa [map_sub, hc, sub_zero], fun φ φ' => ?_⟩
  rw [map_sub, iCocycles_toCocycles, inhomogeneousCochains.d_def]
  exact (congrArg (· - _) (congrFun hwr ![φ, φ'])).trans (add_sub_cancel_right _ _)

end Pairing

end StableMappingClass.Kappa
