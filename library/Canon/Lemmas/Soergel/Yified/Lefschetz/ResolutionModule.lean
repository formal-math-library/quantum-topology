import Canon.Lemmas.Soergel.Yified.Lefschetz.Resolution
import Canon.Lemmas.Soergel.Yified.CorrectionHomotopy
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The resolution as a twisted module

For a module `V` with the variables, homotopies and higher homotopy of a permutation `σ` and two
points `lo`, `hi`, the module `V × V` carries those of `σ * swap lo hi`: the differential is the
cone of `x lo - x hi`, the homotopy of `i` is that of its image under the transposition, joined by
the scalar `[i = lo] - [i = hi]`. Its extension by the variables `y` is the complex of the
resolution, and the tautological operators correspond.

## Main definitions

* `Soergel.resolutionXi`, `Soergel.resolutionU`.

## Main results

* `Soergel.prodRight_comp_extensionDifferential`, `Soergel.prodRight_comp_classOperator`.
* `Soergel.commute_resolution`, `Soergel.resolutionDifferential_mul_self`.
* `Soergel.classDatum_swap`, `Soergel.sum_crossCoeff_smul_stepForm`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k] {κ ι : Type} [DecidableEq κ] {V : Type} [AddCommGroup V]
  [Module k V]

/-- The homotopy of a point on `V × V`. -/
def resolutionXi (η : κ → Module.End k V) (lo hi i : κ) : Module.End k (V × V) :=
  LinearMap.prod
    (η (Equiv.swap lo hi i) ∘ₗ LinearMap.fst k V V +
      ((Pi.single lo 1 : κ → k) i - (Pi.single hi 1 : κ → k) i) • LinearMap.snd k V V)
    (-(η (Equiv.swap lo hi i) ∘ₗ LinearMap.snd k V V))

/-- The higher homotopy on `V × V`. -/
def resolutionU (η : κ → Module.End k V) (lo hi : κ) (u : Module.End k V) :
    Module.End k (V × V) :=
  LinearMap.prod (u ∘ₗ LinearMap.fst k V V + (η lo - η hi) ∘ₗ LinearMap.snd k V V)
    (u ∘ₗ LinearMap.snd k V V)

variable {σ : Equiv.Perm κ} {x η : κ → Module.End k V} {d u : Module.End k V} {lo hi : κ}

theorem resolutionXi_apply (i : κ) (z : V × V) :
    resolutionXi η lo hi i z = (η (Equiv.swap lo hi i) z.1 +
      ((Pi.single lo 1 : κ → k) i - (Pi.single hi 1 : κ → k) i) • z.2,
      -η (Equiv.swap lo hi i) z.2) :=
  rfl

omit [DecidableEq κ] in
theorem resolutionU_apply (z : V × V) :
    resolutionU η lo hi u z = (u z.1 + (η lo z.2 - η hi z.2), u z.2) :=
  rfl

omit [DecidableEq κ] in
/-- Every variable commutes with the differential of `V × V`. -/
theorem commute_prodMap_coneEnd (hxx : ∀ i j, Commute (x i) (x j)) (hxd : ∀ i, Commute (x i) d)
    (i : κ) : Commute ((x i).prodMap (x i)) (coneEnd d (x lo - x hi) (-d)) := by
  refine LinearMap.ext fun z => ?_
  have h₁ := LinearMap.congr_fun (hxd i).eq z.1
  have h₂ := LinearMap.congr_fun (hxd i).eq z.2
  have h₃ := LinearMap.congr_fun ((hxx i lo).sub_right (hxx i hi)).eq z.1
  simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub] at h₁ h₂ h₃
  simp only [Module.End.mul_apply, coneEnd_apply, LinearMap.prodMap_apply, map_add,
    LinearMap.sub_apply, map_sub, LinearMap.neg_apply, map_neg, h₁, h₂, h₃]

/-- Every variable commutes with the homotopies of `V × V`. -/
theorem commute_prodMap_resolutionXi (hxη : ∀ i j, Commute (x i) (η j)) (i j : κ) :
    Commute ((x i).prodMap (x i)) (resolutionXi η lo hi j) := by
  refine LinearMap.ext fun z => ?_
  have h := fun v => LinearMap.congr_fun (hxη i (Equiv.swap lo hi j)).eq v
  simp only [Module.End.mul_apply] at h
  simp only [Module.End.mul_apply, resolutionXi_apply, LinearMap.prodMap_apply, map_add,
    map_neg, map_smul, h]

/-- The homotopies of `V × V` anticommute. -/
theorem resolutionXi_mul (hηη : ∀ i j, η i * η j = -(η j * η i)) (i j : κ) :
    resolutionXi η lo hi i * resolutionXi η lo hi j =
      -(resolutionXi η lo hi j * resolutionXi η lo hi i) := by
  refine LinearMap.ext fun z => ?_
  have h := fun v => LinearMap.congr_fun (hηη (Equiv.swap lo hi i) (Equiv.swap lo hi j)) v
  simp only [Module.End.mul_apply, LinearMap.neg_apply] at h
  simp only [Module.End.mul_apply, LinearMap.neg_apply, resolutionXi_apply, map_add, map_neg,
    map_smul, h, Prod.neg_mk, smul_neg, neg_neg]
  refine Prod.ext ?_ rfl
  simp only
  abel

/-- The homotopies of `V × V` commute with its higher homotopy. -/
theorem commute_resolutionU_resolutionXi (huη : ∀ i, Commute u (η i))
    (hηη : ∀ i j, η i * η j = -(η j * η i)) (i : κ) :
    Commute (resolutionU η lo hi u) (resolutionXi η lo hi i) := by
  refine LinearMap.ext fun z => ?_
  have hu := fun v => LinearMap.congr_fun (huη (Equiv.swap lo hi i)).eq v
  have h₁ := fun v => LinearMap.congr_fun (hηη lo (Equiv.swap lo hi i)) v
  have h₂ := fun v => LinearMap.congr_fun (hηη hi (Equiv.swap lo hi i)) v
  simp only [Module.End.mul_apply, LinearMap.neg_apply] at hu h₁ h₂
  simp only [Module.End.mul_apply, resolutionXi_apply, resolutionU_apply, map_add, map_sub,
    map_neg, map_smul, hu, h₁, h₂, neg_neg]
  refine Prod.ext ?_ rfl
  simp only
  abel

/-- The form `x lo - x hi` of the transposition. -/
theorem single_swap_sub_single (i : κ) (hne : lo ≠ hi) :
    (Pi.single (Equiv.swap lo hi i) 1 : κ → k) - Pi.single i 1 =
      ((Pi.single hi 1 : κ → k) i - (Pi.single lo 1 : κ → k) i) •
        (Pi.single lo 1 - Pi.single hi 1) := by
  rcases eq_or_ne i lo with rfl | h₁
  · rw [Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_of_ne hne, zero_sub, neg_smul,
      one_smul, neg_sub]
  rcases eq_or_ne i hi with rfl | h₂
  · rw [Equiv.swap_apply_right, Pi.single_eq_same, Pi.single_eq_of_ne h₁, sub_zero, one_smul]
  · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, sub_self, Pi.single_eq_of_ne h₁,
      Pi.single_eq_of_ne h₂, sub_zero, zero_smul]

variable [Fintype κ]

omit [DecidableEq κ] in
/-- The differential `d + ∑ y ξ` squares to zero for a labelling constant on the cycles. -/
theorem extensionDifferential_mul_self_eq_zero {V : Type} [AddCommGroup V] [Module k V]
    {τ : Equiv.Perm κ} {x ξ : κ → Module.End k V} {d : Module.End k V}
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (τ i)) (hdd : d * d = 0)
    (hsq : ∀ i, ξ i * ξ i = 0) (hξξ : ∀ i j, ξ i * ξ j = -(ξ j * ξ i)) {lab : κ → ι}
    (hlab : ∀ i, lab (τ i) = lab i) :
    extensionDifferential lab d ξ * extensionDifferential lab d ξ = 0 := by
  refine (add_sum_mul_self (fun i => coeffMulX V (lab i)) (fun i => scalarEnd ι (ξ i))
    (fun i => scalarEnd ι (x i - x (τ i))) (scalarEnd ι d) (by rw [← map_mul, hdd, map_zero])
    (fun i => by rw [← map_mul, hsq, map_zero])
    (fun i j => by rw [← map_mul, ← map_mul, hξξ i j, map_neg])
    (fun i => by rw [← map_mul, ← map_mul, ← map_add, hdξ])
    (fun i j => commute_coeffMulX _ _) (fun i => commute_coeffEnd_scalarEnd _ _)
    (fun i j => commute_coeffEnd_scalarEnd _ _)).trans ?_
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  refine (Equiv.sum_comp τ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [hlab]

/-- The curvature of the homotopies of `V × V` is that of `σ * swap lo hi`. -/
theorem coneEnd_mul_resolutionXi (hne : lo ≠ hi) (hxη : ∀ i j, Commute (x i) (η j))
    (hdη : ∀ i, d * η i + η i * d = x i - x (σ i)) (i : κ) :
    coneEnd d (x lo - x hi) (-d) * resolutionXi η lo hi i +
        resolutionXi η lo hi i * coneEnd d (x lo - x hi) (-d) =
      (x i).prodMap (x i) -
        (x ((σ * Equiv.swap lo hi) i)).prodMap (x ((σ * Equiv.swap lo hi) i)) := by
  refine LinearMap.ext fun z => ?_
  set e : k := (Pi.single lo 1 : κ → k) i - (Pi.single hi 1 : κ → k) i with he
  have h := fun v => LinearMap.congr_fun (hdη (Equiv.swap lo hi i)) v
  have hX := fun v => LinearMap.congr_fun
    ((hxη lo (Equiv.swap lo hi i)).sub_left (hxη hi (Equiv.swap lo hi i))).eq v
  have hx : ∀ v, x (Equiv.swap lo hi i) v + e • (x lo v - x hi v) = x i v := fun v => by
    have := congrArg (fun f => Fintype.linearCombination k x f v)
      (single_swap_sub_single (k := k) i hne)
    simp only [map_sub, map_smul, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.sub_apply, LinearMap.smul_apply] at this
    rw [show e = -((Pi.single hi 1 : κ → k) i - (Pi.single lo 1 : κ → k) i) by rw [he]; ring,
      neg_smul, ← this]
    abel
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub] at h hX
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, coneEnd_apply,
    resolutionXi_apply, LinearMap.prodMap_apply, map_add, map_sub, map_neg, map_smul,
    LinearMap.neg_apply, smul_add, smul_neg, neg_neg, Equiv.Perm.mul_apply, ← he,
    Prod.mk_add_mk, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_
  · simp only
    rw [← hx z.1, smul_sub]
    linear_combination (norm := module) h z.1
  · simp only
    rw [← hx z.2, smul_sub]
    linear_combination (norm := module) h z.2 + hX z.1

/-- The commutator of the differential of `V × V` with its higher homotopy. -/
theorem coneEnd_mul_resolutionU (hxu : ∀ i, Commute (x i) u) (hxη : ∀ i j, Commute (x i) (η j))
    (hne : lo ≠ hi) (hdη : ∀ i, d * η i + η i * d = x i - x (σ i))
    (hdu : d * u - u * d = ∑ i, (x i + x (σ i)) * η i) :
    coneEnd d (x lo - x hi) (-d) * resolutionU η lo hi u -
        resolutionU η lo hi u * coneEnd d (x lo - x hi) (-d) =
      ∑ i, ((x i).prodMap (x i) + (x ((σ * Equiv.swap lo hi) i)).prodMap
        (x ((σ * Equiv.swap lo hi) i))) * resolutionXi η lo hi i := by
  refine LinearMap.ext fun z => ?_
  set s := Equiv.swap lo hi
  set σ' := σ * s
  -- the curvature, in the variables of the new permutation
  have hu : ∀ v, d (u v) - u (d v) = ∑ i, ((x i) (η (s i) v) + (x (σ' i)) (η (s i) v)) +
      ((x hi - x lo) (η hi v) + (x lo - x hi) (η lo v)) := fun v => by
    have h := LinearMap.congr_fun hdu v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply,
      LinearMap.add_apply] at h
    rw [h, ← Equiv.sum_comp s, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Fintype.sum_eq_add lo hi hne fun i hi' => ?_]
    · simp [s, σ']
    · simp [s, σ', Equiv.swap_apply_of_ne_of_ne hi'.1 hi'.2]
  have he : ∀ i, resolutionXi η lo hi i z = (η (s i) z.1, -η (s i) z.2) +
      (((Pi.single lo 1 : κ → k) i - (Pi.single hi 1 : κ → k) i) • z.2, 0) := fun i => by
    simp [resolutionXi_apply, s]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.sub_apply]
  simp only [he, map_add, LinearMap.add_apply, LinearMap.prodMap_apply, map_neg, map_smul,
    map_zero, Finset.sum_add_distrib, coneEnd_apply, resolutionU_apply]
  have hd := fun j v => LinearMap.congr_fun (hdη j) v
  have hX := fun j v => LinearMap.congr_fun ((hxη lo j).sub_left (hxη hi j)).eq v
  have hxu' := fun v => LinearMap.congr_fun ((hxu lo).sub_left (hxu hi)).eq v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub] at hd hX hxu'
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.fst_add, Prod.fst_sub, map_sub,
      Pi.single_apply, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, LinearMap.neg_apply, LinearMap.sub_apply,
      map_neg]
    have h₁ := hu z.1
    simp only [LinearMap.sub_apply, Finset.sum_add_distrib] at h₁
    rw [show σ' lo = σ hi by simp [σ', s], show σ' hi = σ lo by simp [σ', s]]
    linear_combination (norm := module) h₁ + hd lo z.2 - hd hi z.2 + hX lo z.1 - hX hi z.1
  · simp only [Prod.snd_sum, Prod.snd_add, Prod.snd_sub, map_sub, Finset.sum_const_zero,
      add_zero, LinearMap.neg_apply, LinearMap.sub_apply, map_neg, Finset.sum_neg_distrib]
    have h₁ := hu z.2
    simp only [LinearMap.sub_apply, Finset.sum_add_distrib] at h₁
    linear_combination (norm := module) -h₁ + hxu' z.1

/-- The quadratic part on `V × V`. -/
theorem quadraticPart_resolutionXi_apply (A : κ → κ → k) (z : V × V) :
    quadraticPart (resolutionXi η lo hi) A z =
      (quadraticPart η (fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)) z.1 +
        ∑ i, ((A i lo - A lo i) - (A i hi - A hi i)) • η (Equiv.swap lo hi i) z.2,
      quadraticPart η (fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)) z.2) := by
  have hq : ∀ v, quadraticPart η (fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)) v =
      ∑ a, ∑ b, A a b • η (Equiv.swap lo hi a) (η (Equiv.swap lo hi b) v) := fun v => by
    simp only [quadraticPart, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    exact (Equiv.sum_comp (Equiv.swap lo hi) _).symm.trans (Finset.sum_congr rfl fun a _ => by
      rw [← Equiv.sum_comp (Equiv.swap lo hi)]
      simp)
  rw [hq, hq]
  simp only [quadraticPart, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    resolutionXi_apply, map_add, map_neg, map_smul, Prod.smul_mk, smul_add, smul_neg, neg_neg]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Finset.sum_add_distrib, add_assoc]
    refine congrArg₂ _ rfl ?_
    simp only [Pi.single_apply, sub_smul, ite_smul, one_smul, zero_smul, smul_sub, smul_ite,
      smul_zero, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun a b => if a = lo then A a b • η (Equiv.swap lo hi b) z.2 else 0),
      Finset.sum_comm (f := fun a b => if a = hi then A a b • η (Equiv.swap lo hi b) z.2 else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel
  · simp only [Prod.snd_sum]

/-- The extension of `V × V` is the complex of the resolution. -/
theorem prodRight_comp_extensionDifferential (x η : κ → Module.End k V) (lo hi : κ)
    (lab : κ → ι) (d : Module.End k V) :
    (prodRight k k (MvPolynomial ι k) V V).toLinearMap ∘ₗ
        extensionDifferential lab (coneEnd d (x lo - x hi) (-d)) (resolutionXi η lo hi) =
      resolutionDifferential x η lo hi lab d ∘ₗ
        (prodRight k k (MvPolynomial ι k) V V).toLinearMap := by
  refine TensorProduct.ext' fun p z => ?_
  set s := Equiv.swap lo hi
  have hD : ∀ v, extensionDifferential (lab ∘ s) d η (p ⊗ₜ[k] v) = p ⊗ₜ[k] d v +
      ∑ i, (MvPolynomial.X (lab i) * p) ⊗ₜ[k] η (s i) v := fun v => by
    simp only [extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply,
      Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply]
    rw [← Equiv.sum_comp s]
    simp [s]
  simp only [resolutionDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe, prodRight_tmul,
    LinearMap.prod_apply, Function.prod, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.fst_apply,
    LinearMap.snd_apply, scalarEnd_tmul]
  rw [hD, hD, extensionDifferential]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, scalarEnd_tmul,
    coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, map_add, map_sum, prodRight_tmul,
    coneEnd_apply, resolutionXi_apply, LinearMap.sub_apply, tmul_add, tmul_neg,
    LinearMap.neg_apply, tmul_sub]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_add_distrib, add_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl ?_)
    simp only [Pi.single_apply, sub_smul, ite_smul, one_smul, zero_smul, tmul_sub,
      Finset.sum_sub_distrib, tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_neg_distrib]
    abel

/-- The differential of the resolution squares to zero for a labelling constant on the cycles. -/
theorem resolutionDifferential_mul_self (hne : lo ≠ hi)
    (hxd : ∀ i, Commute (x i) d) (hxη : ∀ i j, Commute (x i) (η j))
    (hηη : ∀ i j, η i * η j = -(η j * η i)) (hsq : ∀ i, η i * η i = 0) (hdd : d * d = 0)
    (hdη : ∀ i, d * η i + η i * d = x i - x (σ i)) {lab : κ → ι}
    (hlab : ∀ i, lab ((σ * Equiv.swap lo hi) i) = lab i) :
    resolutionDifferential x η lo hi lab d * resolutionDifferential x η lo hi lab d = 0 := by
  have hd₀ : coneEnd d (x lo - x hi) (-d) * coneEnd d (x lo - x hi) (-d) = 0 :=
    LinearMap.ext fun z => by
      have h := fun v => LinearMap.congr_fun hdd v
      have h' := LinearMap.congr_fun ((hxd lo).sub_left (hxd hi)).eq z.1
      simp only [Module.End.mul_apply, LinearMap.zero_apply, LinearMap.sub_apply, map_sub]
        at h h'
      simp [coneEnd_apply, h, h']
  have hsq₀ : ∀ i, resolutionXi η lo hi i * resolutionXi η lo hi i = 0 := fun i =>
    LinearMap.ext fun z => by
      have h := fun v => LinearMap.congr_fun (hsq (Equiv.swap lo hi i)) v
      simp only [Module.End.mul_apply, LinearMap.zero_apply] at h
      simp [resolutionXi_apply, h]
  have h := extensionDifferential_mul_self_eq_zero (coneEnd_mul_resolutionXi hne hxη hdη) hd₀
    hsq₀ (resolutionXi_mul hηη) (lab := lab) hlab
  refine LinearMap.ext fun t => ?_
  obtain ⟨w, rfl⟩ := (prodRight k k (MvPolynomial ι k) V V).surjective t
  have e₁ := LinearMap.congr_fun (prodRight_comp_extensionDifferential x η lo hi lab d)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e₁
  rw [Module.End.mul_apply, ← e₁, ← e₁, ← Module.End.mul_apply (extensionDifferential _ _ _), h,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

variable [Fintype ι]

/-- The tautological operators of `V × V` are those of the resolution. -/
theorem prodRight_comp_classOperator (x η : κ → Module.End k V) (lo hi : κ)
    (u : Module.End k V) (G : ι → κ → k) (A : κ → κ → k) :
    (prodRight k k (MvPolynomial ι k) V V).toLinearMap ∘ₗ
        classOperator (fun i => (x i).prodMap (x i)) (resolutionXi η lo hi)
          (resolutionU η lo hi u) G A =
      resolutionClass x η lo hi u G A ∘ₗ
        (prodRight k k (MvPolynomial ι k) V V).toLinearMap := by
  refine TensorProduct.ext' fun p z => ?_
  have hG : ∀ c, Fintype.linearCombination k (fun i => (x i).prodMap (x i)) (G c) z =
      (Fintype.linearCombination k x (G c) z.1, Fintype.linearCombination k x (G c) z.2) :=
    fun c => Prod.ext
      (by simp [Fintype.linearCombination_apply, LinearMap.sum_apply, Prod.fst_sum])
      (by simp [Fintype.linearCombination_apply, LinearMap.sum_apply, Prod.snd_sum])
  have hL : (∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i)) z.2 = (η lo z.2 - η hi z.2) +
      ∑ i, ((A i lo - A lo i) - (A i hi - A hi i)) • η (Equiv.swap lo hi i) z.2 := by
    simp only [crossCoeff, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Equiv.swap_apply_left, Equiv.swap_apply_right, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply]
    abel
  simp only [resolutionClass, classOperator, extensionClass, id, LinearMap.comp_apply,
    LinearEquiv.coe_coe, prodRight_tmul, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    scalarEnd_tmul, coeffDeriv, coeffEnd_tmul, map_add, map_sum, hG,
    quadraticPart_resolutionXi_apply, resolutionU_apply, tmul_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum]
    rw [← tmul_sum, ← LinearMap.sum_apply, hL, tmul_add]
    abel
  · simp only [Prod.snd_add, Prod.snd_sum]

/-- The tautological operator of a class datum commutes with the differential of the
resolution. -/
theorem commute_resolution [DecidableEq ι] (hne : lo ≠ hi) (hxx : ∀ i j, Commute (x i) (x j))
    (hxd : ∀ i, Commute (x i) d) (hxη : ∀ i j, Commute (x i) (η j))
    (hxu : ∀ i, Commute (x i) u) (huη : ∀ i, Commute u (η i))
    (hηη : ∀ i j, η i * η j = -(η j * η i))
    (hdη : ∀ i, d * η i + η i * d = x i - x (σ i))
    (hdu : d * u - u * d = ∑ i, (x i + x (σ i)) * η i) {lab : κ → ι} {G : ι → κ → k}
    {A : κ → κ → k} (hA : IsClassDatum (σ * Equiv.swap lo hi) lab G A) :
    Commute (resolutionDifferential x η lo hi lab d) (resolutionClass x η lo hi u G A) := by
  have h := commute_classOperator (x := fun i => (x i).prodMap (x i))
    (ξ := resolutionXi η lo hi) (d := coneEnd d (x lo - x hi) (-d))
    (u := resolutionU η lo hi u) (commute_prodMap_coneEnd hxx hxd)
    (commute_prodMap_resolutionXi hxη) (resolutionXi_mul hηη)
    (commute_resolutionU_resolutionXi huη hηη) (coneEnd_mul_resolutionXi hne hxη hdη)
    (coneEnd_mul_resolutionU hxu hxη hne hdη hdu) hA
  refine LinearMap.ext fun t => ?_
  obtain ⟨w, rfl⟩ := (prodRight k k (MvPolynomial ι k) V V).surjective t
  have e₁ := LinearMap.congr_fun (prodRight_comp_extensionDifferential x η lo hi lab d)
  have e₂ := LinearMap.congr_fun (prodRight_comp_classOperator x η lo hi u G A)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e₁ e₂
  rw [Module.End.mul_apply, Module.End.mul_apply, ← e₂, ← e₁, ← e₁, ← e₂]
  exact congrArg _ (LinearMap.congr_fun h.eq w).symm

omit [Fintype ι]

/-- A combination of the steps of `σ` in terms of those of `σ * swap lo hi`. -/
theorem sum_smul_stepForm_swap (hne : lo ≠ hi) (c : κ → k) :
    ∑ a, c a • stepForm σ a =
      ∑ a, c (Equiv.swap lo hi a) • stepForm (σ * Equiv.swap lo hi) a +
        (c lo - c hi) • (Pi.single lo 1 - Pi.single hi 1 : κ → k) := by
  rw [← Equiv.sum_comp (Equiv.swap lo hi)]
  have hstep : ∀ a, (stepForm σ (Equiv.swap lo hi a) : κ → k) =
      stepForm (σ * Equiv.swap lo hi) a +
        ((Pi.single hi 1 : κ → k) a - (Pi.single lo 1 : κ → k) a) •
          (Pi.single lo 1 - Pi.single hi 1 : κ → k) := fun a => by
    rw [← single_swap_sub_single (k := k) a hne, stepForm, stepForm, Equiv.Perm.mul_apply]
    abel
  simp only [hstep, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, mul_sub,
    Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The condition of a class datum on `σ * swap lo hi`, read through the transposition. -/
theorem classDatum_swap (hne : lo ≠ hi) {lab : κ → ι} {G : ι → κ → k} {A : κ → κ → k}
    (hA : IsClassDatum (σ * Equiv.swap lo hi) lab G A) (j : κ) :
    Pi.single j 1 + Pi.single (σ j) 1 +
        ∑ a, (A (Equiv.swap lo hi a) (Equiv.swap lo hi j) -
          A (Equiv.swap lo hi j) (Equiv.swap lo hi a)) • stepForm σ a =
      G (lab (Equiv.swap lo hi j)) + crossCoeff lo hi A (Equiv.swap lo hi j) •
        (Pi.single lo 1 - Pi.single hi 1 : κ → k) := by
  obtain ⟨i, rfl⟩ : ∃ i, Equiv.swap lo hi i = j := ⟨_, Equiv.swap_apply_self _ _ j⟩
  rw [sum_smul_stepForm_swap hne]
  simp only [Equiv.swap_apply_self, Equiv.swap_apply_left, Equiv.swap_apply_right, crossCoeff]
  have h := hA i
  rw [Equiv.Perm.mul_apply] at h
  linear_combination (norm := module) h + single_swap_sub_single (k := k) i hne

/-- The coefficients of the off-diagonal part express the difference of the forms of the two
labels. -/
theorem sum_crossCoeff_smul_stepForm (hne : lo ≠ hi) {lab : κ → ι} {G : ι → κ → k}
    {A : κ → κ → k} (hA : IsClassDatum (σ * Equiv.swap lo hi) lab G A) :
    ∑ j, crossCoeff lo hi A (Equiv.swap lo hi j) • stepForm σ j = G (lab lo) - G (lab hi) := by
  have hsum : ∑ a, crossCoeff lo hi A a • (stepForm (σ * Equiv.swap lo hi) a : κ → k) =
      ∑ a, (A a lo - A lo a) • stepForm (σ * Equiv.swap lo hi) a -
          ∑ a, (A a hi - A hi a) • stepForm (σ * Equiv.swap lo hi) a +
        stepForm (σ * Equiv.swap lo hi) hi - stepForm (σ * Equiv.swap lo hi) lo := by
    simp only [crossCoeff, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    abel
  have htwo : crossCoeff lo hi A hi - crossCoeff lo hi A lo = 2 := by
    simp [crossCoeff, hne, hne.symm]
    ring
  rw [sum_smul_stepForm_swap hne, ← hA lo, ← hA hi]
  simp only [Equiv.swap_apply_self]
  rw [hsum, Equiv.swap_apply_left, Equiv.swap_apply_right, htwo]
  simp only [stepForm]
  module

end Soergel
