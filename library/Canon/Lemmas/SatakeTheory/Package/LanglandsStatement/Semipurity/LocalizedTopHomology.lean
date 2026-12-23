import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.Homology.ProjectiveSplice
import Canon.Lemmas.LanglandsStatement.DualityPairing
import Canon.Lemmas.LanglandsStatement.Semipurity.DualLattice
import Canon.Lemmas.LanglandsStatement.Semipurity.LocalizedModules
import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# The dual module of dual resolutions after localisation

Let resolutions of `M` and of a right module `M'` be dual to each other in complementary degrees,
that of `M` of length `l`, and let `M` be localised along a localisation of frames. The forms on
the last term give classes in `Ext^l` of the localisation by the operators. So if the localisation
is zero, `M'` is torsion for the inverted functions, and if it has lattices stable under operators
of order one, so has `M'` up to denominators.

## Main results

* `Semipurity.exists_localizedClass`: the classes.
* `Semipurity.exists_coeff_smul_eq_zero`: the case of localisation zero.
* `Semipurity.exists_localizedLattice`: the lattices.
-/

universe u

open CategoryTheory Abelian Limits MulOpposite Monodromic DifferentialFrame

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

attribute [local instance] rightExtModule

variable {A A' D D' : Type u} [CommRing A] [CommRing A'] [Ring D] [Ring D'] {n : ℕ}
  {S : Submonoid A} [Algebra A A'] {Φ : DifferentialFrame A D n} {Ψ : DifferentialFrame A' D' n}
  {ψ : D →+* D'} (h : IsFrameLocalization S Φ Ψ ψ)

include h in
/-- A semilinear map from a finitely generated projective module to the operators is a linear one
up to a denominator. -/
theorem exists_form_mul_coeff_eq {P : Type u} [AddCommGroup P] [Module D P] [Module.Finite D P]
    [Module.Projective D P] (f : P →+ D') (hf : ∀ (b : D) x, f (b • x) = ψ b * f x) :
    ∃ s ∈ S, ∃ φ : P →ₗ[D] D, ∀ x, ψ (φ x) = f x * Ψ.coeff (algebraMap A A' s) := by
  classical
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' D P
  obtain ⟨t, ht⟩ := Module.projective_lifting_property p LinearMap.id hp
  obtain ⟨s, hs, a, ha⟩ := exists_mul_coeff_eq_pi h fun i => f (p (Pi.single i 1))
  refine ⟨s, hs, (Fintype.linearCombination D a).comp t, fun x => ?_⟩
  conv_rhs => rw [show x = p (t x) from (LinearMap.congr_fun ht x).symm, pi_eq_sum_univ' (t x)]
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_sum, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul p, hf, smul_eq_mul, map_mul, mul_assoc, ha]

include h in
/-- A form killed by the map of operators is killed by a denominator. -/
theorem exists_mul_coeff_form_eq_zero {P : Type u} [AddCommGroup P] [Module D P] [Module.Finite D P]
    (φ : P →ₗ[D] D) (hφ : ∀ x, ψ (φ x) = 0) : ∃ s ∈ S, ∀ x, φ x * Φ.coeff s = 0 := by
  classical
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' D P
  choose t ht ha using fun i => exists_mul_coeff_eq_zero h (hφ (p (Pi.single i 1)))
  refine ⟨∏ i, t i, prod_mem fun i _ => ht i, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hp x
  rw [pi_eq_sum_univ' y, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ i)
  rw [map_smul, map_smul, smul_eq_mul, mul_assoc, hu, map_mul, ← mul_assoc (φ _), ha, zero_mul,
    mul_zero]

variable [HasExt.{u} (ModuleCat.{u} D')] {M : ModuleCat.{u} D} {MB : ModuleCat.{u} D'}
  {ℓ : M →+ MB} (hℓ : IsModuleLocalization S Φ Ψ ψ ℓ) (R : ProjectiveResolution M)
  [∀ p, Module.Finite D (R.complex.X p)] {M' : ModuleCat.{u} Dᵐᵒᵖ} (R' : ProjectiveResolution M')
  {l : ℕ} (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[Dᵐᵒᵖ] (R.complex.X p →ₗ[D] D)))
  (hθ : ∀ (p q : ℕ) (e : p + (q + 1) = l) (e' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
    θ (p + 1) q e' ((R'.complex.d (q + 1) q).hom x) =
      dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) e x))
  (hR : IsZero (R.complex.X (l + 1))) (hl : 0 < l)

include hℓ hθ hR hl in
/-- The forms on the last term give classes in the extensions of the localisation by the
operators, semilinearly, with every class of this kind up to a denominator and with zero class
only on torsion of the dual module. -/
theorem exists_localizedClass :
    ∃ T : R'.complex.X 0 →+ Ext.{u} MB (ModuleCat.of D' D') l,
      (∀ P x, T (op P • x) = op (ψ P) • T x) ∧
      (∀ x, T x = 0 → ∃ s ∈ S, op (Φ.coeff s) • (R'.π.f 0).hom x = 0) ∧
      ∀ ξ, ∃ s ∈ S, ∃ x, op (Ψ.coeff (algebraMap A A' s)) • ξ = T x := by
  have h := hℓ.toIsFrameLocalization
  have hproj : ∀ p, Module.Projective D (R.complex.X p) := fun p =>
    (IsProjective.iff_projective _).2 (R.projective p)
  choose W ι hι hext hWproj using fun p => exists_moduleLocalization h (R.complex.X p)
  have hWp : ∀ p, Module.Projective D' (W p) := fun p => hWproj p (hproj p)
  have : ∀ p, Projective (W p) := fun p => (IsProjective.iff_projective _).1 (hWp p)
  choose dW hdW using fun p => hext (p + 1) (W p) ((ι p).comp
    (R.complex.d (p + 1) p).hom.toAddMonoidHom) fun P m => by
      change ι p ((R.complex.d (p + 1) p).hom (P • m)) = _
      rw [map_smul, (hι p).map_smul]
      rfl
  obtain ⟨π, hπ⟩ := hext 0 MB (ℓ.comp (R.π.f 0).hom.toAddMonoidHom) fun P m => by
    change ℓ ((R.π.f 0).hom (P • m)) = _
    rw [map_smul]
    exact hℓ.map_smul P _
  let K : ChainComplex (ModuleCat.{u} D') ℕ := ChainComplex.of W (fun p => ModuleCat.ofHom (dW p))
    fun p => ModuleCat.hom_ext (hom_ext_of_moduleLocalization (hι (p + 1 + 1)) fun m => by
      change dW p (dW (p + 1) (ι (p + 1 + 1) m)) = 0
      rw [hdW, AddMonoidHom.comp_apply, hdW, AddMonoidHom.comp_apply]
      change ι p ((R.complex.d (p + 1 + 1) (p + 1) ≫ R.complex.d (p + 1) p).hom m) = 0
      rw [R.complex.d_comp_d]
      exact map_zero _)
  have dK : ∀ p, (K.d (p + 1) p).hom = dW p := fun p =>
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d W (fun p => ModuleCat.ofHom (dW p)) p)
  have hK : ∀ p, K.ExactAt (p + 1) := fun p => by
    rw [K.exactAt_iff' (p + 2) (p + 1) p (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (K.d (p + 1 + 1) (p + 1)).hom (K.d (p + 1) p).hom
    rw [dK, dK]
    refine exact_of_moduleLocalization (hι (p + 2)) (hι (p + 1)) (hι p) (hdW (p + 1)) (hdW p) ?_
    have e := R.complex_exactAt_succ p
    rw [R.complex.exactAt_iff' (p + 2) (p + 1) p (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at e
    exact e
  have hex₀ : Function.Exact (dW 0) π := by
    refine exact_of_moduleLocalization (hι 1) (hι 0) hℓ (hdW 0) hπ ?_
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 R.exact₀
  have : Epi (ModuleCat.ofHom π : K.X 0 ⟶ MB) := (ModuleCat.epi_iff_surjective _).2
    (surjective_of_moduleLocalization hℓ hπ
      ((ModuleCat.epi_iff_surjective (R.π.f 0)).1 inferInstance))
  have : ∀ p, Projective (K.X p) := fun p => inferInstanceAs (Projective (W p))
  have w : K.d 1 0 ≫ ModuleCat.ofHom π = 0 := ModuleCat.hom_ext (by
    rw [ModuleCat.hom_comp, dK]
    exact hex₀.linearMap_comp_eq_zero)
  let Q := ProjectiveResolution.ofExact K (ModuleCat.ofHom π) w (by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (K.d 1 0).hom π
    rw [dK]
    exact hex₀) hK
  have hQ : IsZero (Q.complex.X (l + 1)) := by
    have := ModuleCat.subsingleton_of_isZero hR
    refine (IsZero.iff_id_eq_zero (W (l + 1))).2 (ModuleCat.hom_ext
      (hom_ext_of_moduleLocalization (hι (l + 1)) fun m => ?_))
    rw [Subsingleton.elim m 0, map_zero, map_zero, map_zero]
  let form : R'.complex.X 0 → R.complex.X l →+ D' := fun x =>
    ψ.toAddMonoidHom.comp (θ l 0 (add_zero l) x).toAddMonoidHom
  choose E hE using fun x => hext l D' (form x) fun P m => by
    change ψ (θ l 0 (add_zero l) x (P • m)) = _
    rw [map_smul, smul_eq_mul, map_mul]
    rfl
  let cls : (W l →ₗ[D'] D') → Ext.{u} MB (ModuleCat.of D' D') l := fun F =>
    Q.extMk (ModuleCat.ofHom F : Q.complex.X l ⟶ ModuleCat.of D' D') (l + 1) rfl (hQ.eq_of_src _ _)
  let T : R'.complex.X 0 →+ Ext.{u} MB (ModuleCat.of D' D') l :=
    AddMonoidHom.mk' (fun x => cls (E x)) fun x y => by
      refine Eq.trans ?_ (Q.add_extMk _ _ _ _ _ _).symm
      change Q.extMk _ (l + 1) rfl (hQ.eq_of_src _ _) = Q.extMk _ (l + 1) rfl _
      congr 1
      refine ModuleCat.hom_ext (hom_ext_of_moduleLocalization (hι l) fun m => ?_)
      change E (x + y) (ι l m) = E x (ι l m) + E y (ι l m)
      rw [hE, hE, hE]
      change ψ (θ l 0 (add_zero l) (x + y) m) = _
      rw [map_add]
      exact map_add ψ _ _
  refine ⟨T, fun P x => ?_, fun x hx => ?_, fun ξ => ?_⟩
  · refine Eq.trans ?_ (Q.extMk_comp_mk₀ _ _ rfl (hQ.eq_of_src _ _) (rightMulHom (ψ P))).symm
    change Q.extMk _ (l + 1) rfl (hQ.eq_of_src _ _) = _
    congr 1
    refine ModuleCat.hom_ext (hom_ext_of_moduleLocalization (hι l) fun m => ?_)
    change E (op P • x) (ι l m) = E x (ι l m) * ψ P
    rw [hE, hE]
    change ψ (θ l 0 (add_zero l) (op P • x) m) = _
    rw [map_smul]
    exact map_mul ψ _ _
  · obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
    obtain ⟨G, hG⟩ := (Q.extMk_eq_zero_iff _ (p + 2) rfl (hQ.eq_of_src _ _) p rfl).1 hx
    have hG' : G.hom.comp (dW p) = E x := by
      have e := congrArg ModuleCat.Hom.hom hG
      rw [ModuleCat.hom_comp] at e
      exact (dK p) ▸ e
    obtain ⟨s, hs, G₀, hG₀⟩ := exists_form_mul_coeff_eq h (G.hom.toAddMonoidHom.comp (ι p))
      fun b m => by
        change G.hom (ι p (b • m)) = _
        rw [(hι p).map_smul]
        exact map_smul G.hom _ _
    let φ := θ (p + 1) 0 (add_zero _) x
    obtain ⟨t, ht, htz⟩ := exists_mul_coeff_form_eq_zero h
      (op (Φ.coeff s) • φ - dualPrecomp (R.complex.d (p + 1) p).hom G₀) fun m => by
      change ψ (φ m * Φ.coeff s - G₀ ((R.complex.d (p + 1) p).hom m)) = 0
      rw [map_sub, map_mul, hG₀, h.map_coeff, sub_eq_zero]
      refine congrArg (· * _) ?_
      change ψ (φ m) = G.hom (ι p ((R.complex.d (p + 1) p).hom m))
      rw [← show dW p (ι (p + 1) m) = ι p ((R.complex.d (p + 1) p).hom m) from hdW p m]
      exact (hE x m).symm.trans (LinearMap.congr_fun hG'.symm _)
    obtain ⟨z, hz⟩ := (θ p 1 rfl).surjective (op (Φ.coeff t) • G₀)
    refine ⟨s * t, mul_mem hs ht, ?_⟩
    have hd : op (Φ.coeff (s * t)) • x = (R'.complex.d 1 0).hom z := by
      refine (θ (p + 1) 0 (add_zero _)).injective ?_
      rw [hθ p 0 rfl (add_zero _) z, hz, map_smul]
      refine LinearMap.ext fun m => sub_eq_zero.1 ?_
      change φ m * Φ.coeff (s * t) - G₀ ((R.complex.d (p + 1) p).hom m) * Φ.coeff t = 0
      rw [map_mul, ← mul_assoc, ← sub_mul]
      exact htz m
    rw [← map_smul, hd]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom R'.complex_d_comp_π_f_zero) z
  · obtain ⟨F, hF, rfl⟩ := Q.extMk_surjective ξ (l + 1) rfl
    obtain ⟨s, hs, φ, hφ⟩ := exists_form_mul_coeff_eq h (F.hom.toAddMonoidHom.comp (ι l))
      fun b m => by
        change F.hom (ι l (b • m)) = _
        rw [(hι l).map_smul]
        exact map_smul F.hom _ _
    refine ⟨s, hs, (θ l 0 (add_zero l)).symm φ, ?_⟩
    refine (Q.extMk_comp_mk₀ _ _ rfl hF (rightMulHom (Ψ.coeff (algebraMap A A' s)))).trans ?_
    change Q.extMk _ (l + 1) rfl (hQ.eq_of_src _ _) = Q.extMk _ (l + 1) rfl (hQ.eq_of_src _ _)
    congr 1
    refine ModuleCat.hom_ext (hom_ext_of_moduleLocalization (hι l) fun m => ?_)
    change F.hom (ι l m) * Ψ.coeff (algebraMap A A' s) = E _ (ι l m)
    rw [hE]
    change _ = ψ (θ l 0 (add_zero l) ((θ l 0 (add_zero l)).symm φ) m)
    rw [LinearEquiv.apply_symm_apply, hφ]
    rfl

include hℓ hθ hR hl in
/-- If the localisation is zero, the dual module is torsion for the inverted functions. -/
theorem exists_coeff_smul_eq_zero (hMB : IsZero MB) (m' : M') :
    ∃ s ∈ S, op (Φ.coeff s) • m' = 0 := by
  obtain ⟨T, -, hker, -⟩ := exists_localizedClass hℓ R R' θ hθ hR hl
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (R'.π.f 0)).1 inferInstance m'
  refine hker x ?_
  rw [← Ext.mk₀_id_comp (T x), hMB.eq_of_src (𝟙 MB) 0, Ext.mk₀_zero, Ext.zero_comp]

include hℓ hθ hR hl in
/-- Lattices of the localisation stable under operators of order one give the dual module lattices
stable under them up to denominators. -/
theorem exists_localizedLattice [IsNoetherianRing A'] [IsNoetherianRing D'] {e : ℕ}
    {v : Fin e → D'} {δ : Fin e → A' → A'}
    (hv : ∀ j f, v j * Ψ.coeff f = Ψ.coeff f * v j + Ψ.coeff (δ j f))
    (hord : ∀ j, v j ∈ Ψ.orderLT 2) (hlat : IsLatticeModule Ψ.coeff v MB) (s : Finset M') :
    ∃ (r : ℕ) (m : Fin r → M'),
      (∀ y ∈ s, ∃ t ∈ S, ∃ c : Fin r → A,
        op (Φ.coeff t) • y = ∑ a, op (Φ.coeff (c a)) • m a) ∧
      ∀ j a (P : D) (u : A'), ψ P = Ψ.coeff u * v j →
        ∃ t ∈ S, ∃ c : Fin r → A,
          op (Φ.coeff t) • op P • m a = ∑ b, op (Φ.coeff (c b)) • m b := by
  classical
  have h := hℓ.toIsFrameLocalization
  have := h.isLocalization
  obtain ⟨T, hT, hker, hsurj⟩ := exists_localizedClass hℓ R R' θ hθ hR hl
  let π : R'.complex.X 0 →ₗ[Dᵐᵒᵖ] M' := (R'.π.f 0).hom
  have hsurjπ : Function.Surjective π := (ModuleCat.epi_iff_surjective (R'.π.f 0)).1 inferInstance
  choose x hx using hsurjπ
  replace hker : ∀ z, T z = 0 → ∃ t ∈ S, op (Φ.coeff t) • π z = 0 := hker
  obtain ⟨r, ξ, hs, hξ⟩ := hlat.hasStableLattices_ext hv (exists_stable_orderLT Ψ hord)
    (exists_rightStable_orderLT Ψ hord) l (s.image fun y => T (x y))
  choose t ht y hy using fun a => hsurj (ξ a)
  have hmemT : ∀ {z}, z ∈ (combination (rightScalars Ψ.coeff) ξ).range →
      z ∈ (combination (rightScalars Ψ.coeff) fun a => T (y a)).range := by
    rintro _ ⟨c, rfl⟩
    rw [combination_apply]
    refine sum_mem fun a _ => smul_mem_range_combination _ _ ?_
    obtain ⟨u, hu⟩ := IsLocalization.map_units A' (⟨t a, ht a⟩ : S)
    rw [show ξ a = rightScalars Ψ.coeff (↑u⁻¹ : A') • T (y a) by
      rw [← hy a]
      change _ = rightScalars Ψ.coeff (↑u⁻¹ : A') •
        rightScalars Ψ.coeff (algebraMap A A' (t a)) • ξ a
      rw [smul_smul, ← map_mul]
      change _ = rightScalars Ψ.coeff (_ * algebraMap A A' ((⟨t a, ht a⟩ : S) : A)) • ξ a
      rw [← hu, Units.inv_mul, map_one, one_smul]]
    exact smul_mem_range_combination _ _ (self_mem_range_combination _ _ a)
  have key : ∀ z, T z ∈ (combination (rightScalars Ψ.coeff) ξ).range →
      ∃ t ∈ S, ∃ c : Fin r → A, op (Φ.coeff t) • π z =
        ∑ a, op (Φ.coeff (c a)) • π (y a) := fun z hz => by
    obtain ⟨c, hc⟩ := hmemT hz
    obtain ⟨w, hw⟩ := IsLocalization.exist_integer_multiples_of_finite S c
    choose d hd using hw
    obtain ⟨t', ht', e'⟩ := hker (op (Φ.coeff (w : A)) • z - ∑ a, op (Φ.coeff (d a)) • y a) (by
      rw [map_sub, map_sum, sub_eq_zero, hT, ← hc, combination_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hT, h.map_coeff, h.map_coeff, hd, Algebra.smul_def]
      change _ = rightScalars Ψ.coeff (algebraMap A A' (w : A) * c a) • _
      rw [map_mul, mul_smul]
      rfl)
    refine ⟨t' * w, mul_mem ht' w.2, fun a => t' * d a, ?_⟩
    rw [map_sub, map_smul, map_sum, smul_sub, sub_eq_zero, Finset.smul_sum, smul_smul,
      ← op_mul, ← map_mul, mul_comm] at e'
    rw [e']
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul, smul_smul, ← op_mul, ← map_mul, mul_comm (d a)]
  refine ⟨r, fun a => π (y a), fun z hz => ?_, fun j a P u hP => ?_⟩
  · have e := key _ (hs _ (Finset.mem_image_of_mem _ hz))
    rwa [hx] at e
  · simp only [← map_smul π (op P)]
    refine key _ ?_
    rw [hT, ← hy a, hP, smul_smul, ← op_mul, ← mul_assoc, ← map_mul,
      show Ψ.coeff (algebraMap A A' (t a) * u) * v j =
        v j * Ψ.coeff (algebraMap A A' (t a) * u) - Ψ.coeff (δ j (algebraMap A A' (t a) * u)) from
          eq_sub_of_add_eq (hv j _).symm, MulOpposite.op_sub, sub_smul, MulOpposite.op_mul,
      mul_smul]
    exact sub_mem (smul_mem_range_combination _ _ (hξ j a))
      (smul_mem_range_combination _ _ (self_mem_range_combination _ _ a))

end SatakePackage.Semipurity
