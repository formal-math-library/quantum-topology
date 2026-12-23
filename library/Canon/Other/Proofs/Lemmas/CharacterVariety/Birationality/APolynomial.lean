import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.CurveImage
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.IrreducibleCharacters
import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.EigenvalueCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.SL2Spectrum

/-!
# The A-polynomial of a curve of characters

Let the irreducible characters of a group with two components of characters be, off finitely many
traces of the meridian, those of the representations over an irreducible plane curve, and let the
eigenvalue pair of the peripheral elements determine them. Then the A-polynomial is `L - 1` times
the irreducible equation `A` of the curve of eigenvalue pairs, and over almost every trace of the
meridian there are at most as many irreducible characters as the degree of `A` in `L`.

## Main results

* `Canon.CharacterVariety.finite_longitudeEigenvalues`
* `Canon.CharacterVariety.IsAPolynomialOf.irreducible_of_curveModel`
* `Canon.CharacterVariety.IsAPolynomialOf.exists_irreducible_int`
* `Canon.CharacterVariety.exists_finset_encard_le`
* `Canon.CharacterVariety.IsAPolynomialOf.exists_int_and_not_injective`
-/

noncomputable section

open Polynomial Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] {μ lam : G}

/-- On a common eigenvector of a reducible representation an element of trivial class in the
abelianisation has eigenvalue one. -/
theorem eq_one_of_isReducible (hlam : Abelianization.of lam = 1) {σ : G →* SL(2, ℂ)}
    (hσ : IsReducible σ) {v : Fin 2 → ℂ} (hv : v ≠ 0) {l : ℂ}
    (hl : (σ lam).1 *ᵥ v = l • v) : l = 1 := by
  obtain ⟨w, hw, hwg⟩ := hσ
  obtain ⟨ρ, hρ, he⟩ := exists_commute_of_common_eigenvector hw hwg
  exact eq_one_of_trace_eq_two ((congrFun he lam).symm.trans (trace_eq_two_of_commute hlam hρ))
    hv hl

/-- An irreducible polynomial of positive degree is not zero on a whole line of constant inner
variable. -/
theorem map_evalRingHom_ne_zero_of_irreducible {Q : ℂ[X][X]} (hQ : Irreducible Q)
    (hd : 0 < Q.natDegree) (s : ℂ) :
    Q.map (evalRingHom s) ≠ 0 := fun h => by
  have hdvd : C (X - C s) ∣ Q := (C_dvd_iff_dvd_coeff _ _).2 fun i =>
    dvd_iff_isRoot.2 (by simpa using congrArg (coeff · i) h)
  have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    ((prime_C_iff.2 (prime_X_sub_C s)).irreducible.associated_of_dvd hQ hdvd))
  rw [natDegree_C] at this
  omega

/-- An algebra map sends the value of a polynomial in two variables to that at the images. -/
theorem map_aevalAeval {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (a b : A) (p : ℂ[X][X]) :
    φ (aevalAeval a b p) = aevalAeval (φ a) (φ b) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial i c =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y,
      ← aeval_algHom_apply]

/-- A sum of two quotients by functions of the inner variable is one. -/
theorem exists_quotient_add {P : ℂ[X][X]} {S : Finset ℂ} {f g : ℂ × ℂ → ℂ}
    (hf : ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ f x = q.evalEval x.2 x.1 / r.eval x.2)
    (hg : ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ g x = q.evalEval x.2 x.1 / r.eval x.2) :
    ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ f x + g x = q.evalEval x.2 x.1 / r.eval x.2 := by
  obtain ⟨q, r, hf⟩ := hf
  obtain ⟨q', r', hg⟩ := hg
  refine ⟨q * C r' + q' * C r, r * r', fun x hx hxS => ?_⟩
  obtain ⟨h1, e1⟩ := hf x hx hxS
  obtain ⟨h2, e2⟩ := hg x hx hxS
  refine ⟨by simp [h1, h2], ?_⟩
  rw [e1, e2, div_add_div _ _ h1 h2]
  simp [evalEval_C, eval_mul, mul_comm (r.eval x.2) (q'.evalEval x.2 x.1)]

/-- If the A-polynomial without its factor `L - 1` is irreducible over `ℂ`, it comes from an
irreducible polynomial over `ℤ`. -/
theorem IsAPolynomialOf.exists_irreducible_int {A : ℂ[X][X]}
    (hA : IsAPolynomialOf μ lam ((X - 1) * A)) (hirr : Irreducible A) :
    ∃ B : ℤ[X][X], Irreducible B ∧ B.map (mapRingHom (Int.castRingHom ℂ)) = A := by
  set ι := mapRingHom (Int.castRingHom ℂ)
  have hι : Function.Injective ι := map_injective (Int.castRingHom ℂ) Int.cast_injective
  obtain ⟨B₀, hB₀, hprim⟩ := hA.2.2.2.2
  obtain ⟨B, rfl⟩ : (X - 1 : ℤ[X][X]) ∣ B₀ := by
    rw [← map_dvd_map ι hι (by simpa using monic_X_sub_C (1 : ℤ[X])), hB₀, Polynomial.map_sub,
      map_X, Polynomial.map_one]
    exact dvd_mul_right _ _
  have hB : B.map ι = A := by
    have h1 : (X - 1 : ℂ[X][X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ[X])
    exact mul_left_cancel₀ h1 (by simpa [Polynomial.map_mul] using hB₀)
  have hu : ∀ a b : ℤ[X][X], B = a * b → IsUnit (a.map ι) → IsUnit a := fun a b hab ha => by
    obtain ⟨c, hc, hca⟩ := Polynomial.isUnit_iff.1 ha
    obtain ⟨a₀, rfl⟩ := natDegree_eq_zero.1 (show a.natDegree = 0 by
      rw [← natDegree_map_eq_of_injective hι a, ← hca, natDegree_C])
    rw [map_C, C_inj] at hca
    obtain ⟨n, rfl⟩ := natDegree_eq_zero.1 (show a₀.natDegree = 0 by
      rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective a₀,
        show a₀.map (Int.castRingHom ℂ) = c from hca.symm, natDegree_eq_zero_of_isUnit hc])
    exact ((hprim n ((hab ▸ dvd_mul_right _ b : C (C n) ∣ B).mul_left _)).map C).map C
  refine ⟨B, ⟨fun h => hirr.not_isUnit (hB ▸ h.map (mapRingHom ι)), fun a b hab => ?_⟩, hB⟩
  have h := hirr.isUnit_or_isUnit (a := a.map ι) (b := b.map ι)
    (by rw [← Polynomial.map_mul, ← hab, hB])
  exact h.imp (hu a b hab) (hu b a (hab.trans (mul_comm a b)))

section CurveModel

variable {P : ℂ[X][X]} {S : Finset ℂ} {ρ : ℂ × ℂ → G →* SL(2, ℂ)} {ell : ℂ × ℂ → ℂ}
  (hG : HasAbelianAndNonabelianComponent G) (hP : Irreducible P) (hd : 0 < P.natDegree)
  (h0 : (0 : ℂ) ∈ S)
  (hentry : ∀ g i j, ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 →
    x.2 ∉ S → r.eval x.2 ≠ 0 ∧ (ρ x g).1 i j = q.evalEval x.2 x.1 / r.eval x.2)
  (hpt : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
    (ρ x μ).1 = !![x.2, 1; 0, x.2⁻¹] ∧ (ρ x lam).1 *ᵥ ![1, 0] = ell x • ![1, 0] ∧
      IsIrreducible (ρ x))
  (hall : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ (v : Fin 2 → ℂ) (m : ℂ), v ≠ 0 → m ∉ S →
    (σ μ).1 *ᵥ v = m • v → ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 = m ∧ ∃ A : SL(2, ℂ),
      (∃ c : ℂ, A.1 *ᵥ ![1, 0] = c • v) ∧ ∀ g, σ g = A * ρ x g * A⁻¹)

include hpt in
/-- The trace of the meridian over a point of the curve. -/
theorem trace_meridian_eq {x : ℂ × ℂ} (hx : P.evalEval x.2 x.1 = 0) (hxS : x.2 ∉ S) :
    character (ρ x) μ = x.2 + x.2⁻¹ := by
  simp [character, (hpt x hx hxS).1, trace_fin_two]

include hP hd hpt in
/-- The trace of the meridian is infinitely valued on the curve. -/
theorem exists_trace_meridian_notMem (T : Finset ℂ) :
    ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S ∧ character (ρ x) μ ∉ T := by
  classical
  obtain ⟨x, hx, hxU⟩ := PlaneCurve.exists_evalEval_eq_zero_notMem hP hd
    (S ∪ insert 0 (T.biUnion fun t => (X ^ 2 - C t * X + 1 : ℂ[X]).roots.toFinset))
  simp only [Finset.mem_union, Finset.mem_insert, not_or, Finset.mem_biUnion, not_exists,
    not_and] at hxU
  refine ⟨x, hx, hxU.1, fun hT => hxU.2.2 _ hT (Multiset.mem_toFinset.2 ?_)⟩
  rw [trace_meridian_eq hpt hx hxU.1, mem_roots', IsRoot.def]
  refine ⟨fun h => ?_, ?_⟩
  · simpa using congrArg (eval 0) h
  · simp
    field_simp [hxU.2.1]
    ring

include hG hP hd hentry hpt hall in
/-- Over each eigenvalue of the meridian the longitude has finitely many eigenvalues on common
eigenvectors in irreducible representations. -/
theorem finite_longitudeEigenvalues (s : ℂ) :
    {l : ℂ | ∃ (σ : G →* SL(2, ℂ)) (v : Fin 2 → ℂ), IsIrreducible σ ∧ v ≠ 0 ∧
      (σ lam).1 *ᵥ v = l • v ∧ (σ μ).1 *ᵥ v = s • v}.Finite := by
  classical
  obtain ⟨F, hF, hFd, hFker⟩ := PlaneCurve.exists_curveImage hP hd (S := S)
    (f := fun x => character (ρ x) lam) (g := fun x => character (ρ x) μ)
    (by
      simpa [character, trace_fin_two] using
        exists_quotient_add (hentry lam 0 0) (hentry lam 1 1))
    (by
      simpa [character, trace_fin_two] using exists_quotient_add (hentry μ 0 0) (hentry μ 1 1))
    (exists_trace_meridian_notMem hP hd hpt)
  let f : coordinateRing G := aevalAeval
    (⟨traceFunction G μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩ : coordinateRing G)
    ⟨traceFunction G lam, Algebra.subset_adjoin ⟨lam, rfl⟩⟩ F
  have hval : ∀ σ : G →* SL(2, ℂ),
      f.1 ⟨character σ, σ, rfl⟩ = F.evalEval (character σ μ) (character σ lam) := fun σ => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact map_aevalAeval ((Pi.evalAlgHom ℂ (fun _ : characterVariety G => ℂ)
      ⟨character σ, σ, rfl⟩).comp (coordinateRing G).val) _ _ F
  have hvan : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ →
      F.evalEval (character σ μ) (character σ lam) = 0 := fun σ hσ => by
    rw [← hval]
    refine apply_character_eq_zero_of_trace_notMem hG (μ := μ) (S := S.image fun t => t + t⁻¹)
      (fun T => ?_) (fun τ hτ hT => ?_) hσ
    · obtain ⟨x, hx, hxS, hxT⟩ := exists_trace_meridian_notMem hP hd hpt T
      exact ⟨ρ x, (hpt x hx hxS).2.2, hxT⟩
    · obtain ⟨m, hm0, hm⟩ := exists_add_inv_eq (character τ μ)
      have hmS : m ∉ S := fun h => hT (Finset.mem_image.2 ⟨m, h, hm⟩)
      obtain ⟨v, hv, hv'⟩ := exists_eigenvector_of_trace (τ μ) (m := m) (by
        rw [show (τ μ).1.trace = m + m⁻¹ from hm.symm]
        field_simp
        ring)
      obtain ⟨x, hx, rfl, A, -, hA⟩ := hall τ hτ v m hv hmS hv'
      have htr : ∀ g, character τ g = character (ρ x) g := fun g => by
        rw [character, character, hA, SpecialLinearGroup.coe_mul, trace_mul_comm,
          ← SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
      rw [hval, htr, htr]
      exact (hFker F).2 dvd_rfl x hx hmS
  refine (Set.Finite.biUnion (F.map (evalRingHom (s + s⁻¹))).roots.toFinset.finite_toSet fun y _ =>
    (X ^ 2 - C y * X + 1 : ℂ[X]).roots.toFinset.finite_toSet).subset ?_
  rintro l ⟨σ, v, hσ, hv, hl, hμ⟩
  obtain ⟨hl0, hly⟩ := trace_eq_add_inv_of_eigenvector (σ lam) hv hl
  refine Set.mem_biUnion (x := character σ lam) ?_ ?_
  · rw [Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots (map_evalRingHom_ne_zero_of_irreducible hF hFd _), IsRoot.def,
      map_evalRingHom_eval, ← (trace_eq_add_inv_of_eigenvector (σ μ) hv hμ).2]
    exact hvan σ hσ
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots', IsRoot.def]
    refine ⟨fun h => by simpa using congrArg (eval 0) h, ?_⟩
    simp [character, hly]
    field_simp
    ring

include hP hd h0 hentry hpt in
/-- The equation of the curve of eigenvalue pairs of the peripheral elements. -/
theorem exists_eigenvalueEquation :
    ∃ Q : ℂ[X][X], Irreducible Q ∧ 0 < Q.natDegree ∧ ¬ Q ∣ X * C X ∧
      (∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → Q.evalEval x.2 (ell x) = 0) ∧
      ∀ z : ℂ × ℂ, Q.evalEval z.2 z.1 = 0 → z ∈ planeZariskiClosure (eigenvalueSet μ lam) := by
  classical
  have hell : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → ell x ≠ 0 := fun x hx hxS =>
    (trace_eq_add_inv_of_eigenvector (ρ x lam) (by simp) (hpt x hx hxS).2.1).1
  obtain ⟨Q, hQ, hQd, hQker⟩ := PlaneCurve.exists_curveImage hP hd (S := S) (f := ell)
    (g := fun x => x.2)
    (by
      obtain ⟨q, r, hqr⟩ := hentry lam 0 0
      refine ⟨q, r, fun x hx hxS => ⟨(hqr x hx hxS).1, ?_⟩⟩
      rw [← (hqr x hx hxS).2]
      simpa [mulVec, dotProduct] using (congrFun (hpt x hx hxS).2.1 0).symm)
    ⟨C X, 1, fun x _ _ => by simp [evalEval_C]⟩
    (fun T => by
      obtain ⟨x, hx, hxU⟩ := PlaneCurve.exists_evalEval_eq_zero_notMem hP hd (S ∪ T)
      exact ⟨x, hx, (by simp_all), (by simp_all)⟩)
  refine ⟨Q, hQ, hQd, fun h => ?_, (hQker Q).2 dvd_rfl, fun z hz q hq => ?_⟩
  · obtain ⟨x, hx, hxS⟩ := PlaneCurve.exists_evalEval_eq_zero_notMem hP hd S
    obtain ⟨u, hu⟩ := h
    have hne : x.2 ≠ 0 := fun h => hxS (h ▸ h0)
    have := congrArg (evalEval x.2 (ell x)) hu
    rw [evalEval_mul (p := Q), (hQker Q).2 dvd_rfl x hx hxS, zero_mul, evalEval_mul, evalEval_X,
      evalEval_C, eval_X] at this
    exact mul_ne_zero (hell x hx hxS) hne this
  · obtain ⟨u, rfl⟩ := (hQker q).1 fun x hx hxS => hq (ell x, x.2)
      ⟨ρ x, ![1, 0], by simp, (hpt x hx hxS).2.1, by
        rw [(hpt x hx hxS).1]
        ext i
        fin_cases i <;> simp⟩
    rw [evalEval_mul, hz, zero_mul]

include hpt hall in
/-- An irreducible representation has on the eigenvectors of the meridian, off finitely many
eigenvalues, the eigenvalue pairs of the curve. -/
theorem exists_longitude_eigenvalue {Q : ℂ[X][X]}
    (hQ : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → Q.evalEval x.2 (ell x) = 0)
    {σ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ) {v : Fin 2 → ℂ} {m : ℂ} (hv : v ≠ 0)
    (hmS : m ∉ S) (hv' : (σ μ).1 *ᵥ v = m • v) :
    ∃ l, (σ lam).1 *ᵥ v = l • v ∧ Q.evalEval m l = 0 := by
  obtain ⟨x, hx, rfl, B, ⟨c, hc⟩, hB⟩ := hall σ hσ v m hv hmS hv'
  have hBi : ∀ w, B⁻¹.1 *ᵥ (B.1 *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mulVec]
  have hc0 : c ≠ 0 := fun h => by
    have := hBi ![1, 0]
    rw [hc, h, zero_smul, mulVec_zero] at this
    simpa using congrFun this 0
  refine ⟨ell x, ?_, hQ x hx hmS⟩
  have hcv : (σ lam).1 *ᵥ (c • v) = ell x • c • v := by
    rw [← hc, hB, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, hBi, (hpt x hx hmS).2.1, mulVec_smul]
  rw [mulVec_smul, smul_comm] at hcv
  exact (smul_right_injective _ hc0 hcv :)

include hG hP hd hentry hpt hall in
/-- The factors of the A-polynomial other than `L - 1` are factors of the equation of the
curve of eigenvalue pairs. -/
theorem dvd_eigenvalueEquation (hlam : Abelianization.of lam = 1) {Q : ℂ[X][X]}
    (hQi : Irreducible Q) (hQd : 0 < Q.natDegree)
    (hQ : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → Q.evalEval x.2 (ell x) = 0)
    {p : ℂ[X][X]} (hp : Irreducible p) (hpX : ¬ p ∣ X - 1)
    (hpv : ∀ q : ℂ[X][X], (∀ y ∈ eigenvalueSet μ lam, q.evalEval y.2 y.1 = 0) → p ∣ q) :
    p ∣ Q := by
  classical
  have hC : ∀ {T : Finset ℂ} {m : ℂ}, m ∈ T → ∀ l,
      evalEval m l (C (∏ t ∈ T, (X - C t))) = 0 := fun hm l => by
    rw [evalEval_C, eval_prod, Finset.prod_eq_zero hm (by simp)]
  have heig : ∀ {l m : ℂ}, (l, m) ∈ eigenvalueSet μ lam → l = 1 ∨ m ∈ S ∨
      Q.evalEval m l = 0 := by
    rintro l m ⟨σ, v, hv, hl, hm⟩
    by_cases hσ : IsReducible σ
    · exact .inl (eq_one_of_isReducible hlam hσ hv hl)
    by_cases hmS : m ∈ S
    · exact .inr (.inl hmS)
    obtain ⟨l', hl', hQl⟩ := exists_longitude_eigenvalue hpt hall hQ hσ hv hmS hm
    obtain rfl : l = l' := smul_left_injective ℂ hv (hl.symm.trans hl')
    exact .inr (.inr hQl)
  rcases hp.prime.dvd_or_dvd (hpv ((X - 1) * Q * C (∏ s ∈ S, (X - C s))) fun ⟨l, m⟩ hy => by
      rw [evalEval_mul, evalEval_mul]
      rcases heig hy with hl | hm | hQl
      · simp [hl]
      · rw [hC hm l, mul_zero]
      · rw [hQl, mul_zero, zero_mul]) with h | h
  · exact (hp.prime.dvd_or_dvd h).resolve_left hpX
  · rw [map_prod] at h
    obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
    have hs' : Prime (C (X - C s) : ℂ[X][X]) := prime_C_iff.2 (prime_X_sub_C s)
    have hfin := finite_longitudeEigenvalues hG hP hd hentry hpt hall (lam := lam) s
    have hdvd := (hp.associated_of_dvd hs'.irreducible hps).symm.dvd.trans
      (hpv ((X - 1) * (Q * C (∏ t ∈ S.erase s, (X - C t)) *
        (∏ l ∈ hfin.toFinset, (X - C (C l))))) fun ⟨l, m⟩ hy => ?_)
    · have hzero : ∀ {q : ℂ[X][X]}, C (X - C s) ∣ q → ∀ l, q.evalEval s l = 0 := by
        rintro _ ⟨u, rfl⟩ l
        simp [evalEval_C]
      rcases hs'.dvd_or_dvd hdvd with h' | h'
      · have := hzero h' 2
        norm_num at this
      rcases hs'.dvd_or_dvd h' with h' | h'
      · rcases hs'.dvd_or_dvd h' with h' | h'
        · exact absurd (Polynomial.funext fun l => by
            rw [map_evalRingHom_eval, hzero h' l, eval_zero])
            (map_evalRingHom_ne_zero_of_irreducible hQi hQd s)
        · have := hzero h' 0
          rw [evalEval_C, eval_prod, Finset.prod_eq_zero_iff] at this
          obtain ⟨t, ht, ht'⟩ := this
          rw [eval_sub, eval_X, eval_C] at ht'
          exact absurd (sub_eq_zero.1 ht').symm (Finset.ne_of_mem_erase ht)
      · obtain ⟨l, hl, hl'⟩ := (hs'.dvd_finsetProd_iff _).1 h'
        have := hzero hl' (l + 1)
        simp [evalEval_C] at this
    · rw [evalEval_mul, evalEval_mul, evalEval_mul]
      rcases heig hy with hl | hm | hQl
      · simp [hl]
      · by_cases hms : m = s
        · obtain ⟨σ, v, hv, hl, hm'⟩ := hy
          by_cases hσ : IsReducible σ
          · obtain rfl : l = 1 := eq_one_of_isReducible hlam hσ hv hl
            simp
          · have hlf : l ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨σ, v, hσ, hv, hl, hms ▸ hm'⟩
            rw [evalEval_prod hfin.toFinset, Finset.prod_eq_zero hlf (by simp [evalEval_C]),
              mul_zero, mul_zero]
        · rw [hC (Finset.mem_erase.2 ⟨hms, hm⟩) l, mul_zero, zero_mul, mul_zero]
      · rw [hQl, zero_mul, zero_mul, mul_zero]

include hG hP hd h0 hentry hpt hall in
/-- With a longitude of trivial class in the abelianisation, not everywhere of eigenvalue one
on the curve, the A-polynomial is `L - 1` times an irreducible equation of the eigenvalue pairs. -/
theorem IsAPolynomialOf.irreducible_of_curveModel {A : ℂ[X][X]}
    (hA : IsAPolynomialOf μ lam ((X - 1) * A)) (hlam : Abelianization.of lam = 1)
    (hne : ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S ∧ ell x ≠ 1) :
    Irreducible A ∧ 0 < A.natDegree ∧
      ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → A.evalEval x.2 (ell x) = 0 := by
  obtain ⟨x₁, hx₁, hx₁S, hx₁l⟩ := hne
  obtain ⟨Q, hQi, hQd, hQax, hQ, hQcl⟩ := exists_eigenvalueEquation hP hd h0 hentry hpt
  have hQ1 : ¬ Q ∣ X - 1 := fun ⟨u, hu⟩ => hx₁l <| by
    simpa [hQ x₁ hx₁ hx₁S, sub_eq_zero] using congrArg (evalEval x₁.2 (ell x₁)) hu
  have hQA : Q ∣ A := (hQi.prime.dvd_or_dvd
    ((hA.2.2.2.1 Q hQi hQax).2 fun z hz => hQcl z hz.2.2)).resolve_left hQ1
  have hX1 : Prime (X - 1 : ℂ[X][X]) := by simpa using prime_X_sub_C (1 : ℂ[X])
  have hXA : ¬ X - 1 ∣ A := fun h => hX1.not_isUnit (hA.1 _ (mul_dvd_mul_left _ h))
  have hline : ∀ p : ℂ[X][X], Irreducible p → p ∣ A → p ∣ Q := fun p hp hpA => by
    have hpax := hA.not_dvd_axes_of_dvd hp (hpA.mul_left _)
    refine dvd_eigenvalueEquation hG hP hd hentry hpt hall hlam hQi hQd hQ hp
      (fun h => hXA ((hp.associated_of_dvd hX1.irreducible h).symm.dvd.trans hpA)) fun q hq =>
      PlaneCurve.dvd_of_torus_zeros_subset hp hpax fun m l hm hl hml =>
        (hA.2.2.2.1 p hp hpax).1 (hpA.mul_left _)
          (show (l, m) ∈ torusZeroLocus p from ⟨hl, hm, hml⟩) q hq
  have hassoc : Associated A Q := associated_of_dvd_dvd
    (PlaneCurve.dvd_of_irreducible_dvd hA.1.of_mul_right (right_ne_zero_of_mul hA.1.ne_zero) hline)
    hQA
  refine ⟨hassoc.symm.irreducible hQi, ?_, fun x hx hxS => ?_⟩
  · rwa [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)]
  · obtain ⟨u, hu⟩ := hassoc.symm
    rw [← hu, evalEval_mul, hQ x hx hxS, zero_mul]

include hpt hall in
/-- If the eigenvalue pair of the peripheral elements determines the irreducible characters, over
almost every trace of the meridian they are no more than the degree of the equation of the
pairs. -/
theorem exists_finset_encard_le {Q : ℂ[X][X]} (hQi : Irreducible Q) (hQd : 0 < Q.natDegree)
    (hQ : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → Q.evalEval x.2 (ell x) = 0)
    (hbir : ∃ S' : Finset ℂ, ∀ ρ₁ ρ₂ : G →* SL(2, ℂ), IsIrreducible ρ₁ → IsIrreducible ρ₂ →
      ∀ v₁ v₂ : Fin 2 → ℂ, v₁ ≠ 0 → v₂ ≠ 0 → ∀ m ∉ S', ∀ l : ℂ,
        (ρ₁ μ).1 *ᵥ v₁ = m • v₁ → (ρ₁ lam).1 *ᵥ v₁ = l • v₁ →
        (ρ₂ μ).1 *ᵥ v₂ = m • v₂ → (ρ₂ lam).1 *ᵥ v₂ = l • v₂ → character ρ₁ = character ρ₂) :
    ∃ T : Finset ℂ, ∀ x ∉ T,
      {χ : G → ℂ | ∃ σ : G →* SL(2, ℂ), IsIrreducible σ ∧ character σ = χ ∧
        χ μ = x}.encard ≤ Q.natDegree := by
  classical
  obtain ⟨S', hS'⟩ := hbir
  refine ⟨(S ∪ S').image fun t => t + t⁻¹, fun y hy => ?_⟩
  obtain ⟨m, hm0, hm⟩ := exists_add_inv_eq y
  have hmS : m ∉ S ∧ m ∉ S' := by
    constructor <;> exact fun h => hy (Finset.mem_image.2 ⟨m, by simp [h], hm⟩)
  have key : ∀ χ ∈ {χ : G → ℂ | ∃ σ : G →* SL(2, ℂ), IsIrreducible σ ∧ character σ = χ ∧
      χ μ = y}, ∃ l, Q.evalEval m l = 0 ∧ ∃ σ : G →* SL(2, ℂ), IsIrreducible σ ∧
        character σ = χ ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (σ μ).1 *ᵥ v = m • v ∧
          (σ lam).1 *ᵥ v = l • v := by
    rintro χ ⟨σ, hσ, rfl, hχ⟩
    obtain ⟨v, hv, hv'⟩ := exists_eigenvector_of_trace (σ μ) (m := m) (by
      rw [show (σ μ).1.trace = m + m⁻¹ from hχ.trans hm.symm]
      field_simp
      ring)
    obtain ⟨l, hl, hQl⟩ := exists_longitude_eigenvalue hpt hall hQ hσ hv hmS.1 hv'
    exact ⟨l, hQl, σ, hσ, rfl, v, hv, hv', hl⟩
  choose! L hQL σ hσ hχ v hv hmv hlv using key
  calc _ ≤ ((Q.map (evalRingHom m)).roots.toFinset : Set ℂ).encard := by
        refine Set.encard_le_encard_of_injOn (f := L) (fun χ hχ' => ?_) fun χ₁ h₁ χ₂ h₂ he => ?_
        · rw [Finset.mem_coe, Multiset.mem_toFinset,
            mem_roots (map_evalRingHom_ne_zero_of_irreducible hQi hQd m), IsRoot.def,
            map_evalRingHom_eval]
          exact hQL χ hχ'
        · rw [← hχ χ₁ h₁, ← hχ χ₂ h₂]
          exact hS' _ _ (hσ χ₁ h₁) (hσ χ₂ h₂) _ _ (hv χ₁ h₁) (hv χ₂ h₂) m hmS.2 _
            (hmv χ₁ h₁) (he ▸ hlv χ₁ h₁) (hmv χ₂ h₂) (hlv χ₂ h₂)
    _ ≤ Q.natDegree := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans natDegree_map_le)

include hG hP hd h0 hentry hpt hall in
/-- The A-polynomial without its factor `L - 1` is irreducible over `ℤ`, and off finitely many
traces of the meridian no more irreducible representations than its degree have different
characters. -/
theorem IsAPolynomialOf.exists_int_and_not_injective {A : ℂ[X][X]}
    (hA : IsAPolynomialOf μ lam ((X - 1) * A)) (hlam : Abelianization.of lam = 1)
    (hne : ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S ∧ ell x ≠ 1)
    (hbir : ∃ S' : Finset ℂ, ∀ ρ₁ ρ₂ : G →* SL(2, ℂ), IsIrreducible ρ₁ → IsIrreducible ρ₂ →
      ∀ v₁ v₂ : Fin 2 → ℂ, v₁ ≠ 0 → v₂ ≠ 0 → ∀ m ∉ S', ∀ l : ℂ,
        (ρ₁ μ).1 *ᵥ v₁ = m • v₁ → (ρ₁ lam).1 *ᵥ v₁ = l • v₁ →
        (ρ₂ μ).1 *ᵥ v₂ = m • v₂ → (ρ₂ lam).1 *ᵥ v₂ = l • v₂ → character ρ₁ = character ρ₂) :
    ((X - 1) * A).natDegree = A.natDegree + 1 ∧
      (∃ B : ℤ[X][X], Irreducible B ∧ B.map (mapRingHom (Int.castRingHom ℂ)) = A) ∧
      ∃ T : Finset ℂ, ∀ x₀ ∉ T, ∀ σ : Fin (A.natDegree + 1) → G →* SL(2, ℂ),
        (∀ i, IsIrreducible (σ i) ∧ (σ i μ).1.trace = x₀) →
          ¬ Function.Injective fun i => character (σ i) := by
  obtain ⟨hirr, hAd, hAell⟩ := hA.irreducible_of_curveModel hG hP hd h0 hentry hpt hall hlam hne
  obtain ⟨T, hT⟩ := exists_finset_encard_le hpt hall hirr hAd hAell hbir
  refine ⟨?_, hA.exists_irreducible_int hirr, T, fun x₀ hx₀ σ hσ hinj => ?_⟩
  · rw [natDegree_mul (left_ne_zero_of_mul hA.1.ne_zero) (right_ne_zero_of_mul hA.1.ne_zero),
      ← map_one C, natDegree_X_sub_C, add_comm]
  · have h := (Set.encard_le_encard (s := (fun i => character (σ i)) '' Set.univ) ?_).trans
      (hT x₀ hx₀)
    · rw [hinj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, Nat.cast_le] at h
      omega
    · rintro _ ⟨i, -, rfl⟩
      exact ⟨σ i, (hσ i).1, rfl, (hσ i).2⟩

end CurveModel

end Canon.CharacterVariety

end
