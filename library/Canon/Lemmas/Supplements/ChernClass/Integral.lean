/-
The Chern classes with integral and with complex coefficients.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernInvariance
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.GromovWitten.CurveBundle.EulerCoeff
import Canon.Lemmas.Supplements.ChernClass.IntegralTop
import Canon.Lemmas.Supplements.ChernClass.Laws
import Canon.Lemmas.Supplements.ChernClass.SphereBundle

/-!
# The integral Chern classes as complex classes

The Chern classes with complex coefficients of a complex vector bundle over a compact manifold, the
coefficients of its equivariant Euler class, are the complex classes of the integral ones.  For the
top class this is a comparison of Thom classes.  For the lower ones the bundle is pulled back to a
compact manifold where it has a section without zeros, and the quotient by the section has the same
classes on both sides.

## Main results

* `Supplements.ChernClass.coeff_eulerPolynomial_eq`: the coefficients of the Euler class.
* `Supplements.ChernClass.eq_of_isChernClass`: the Chern classes.
* `Supplements.ChernClass.isChernClasses_iff_isChernClass`: the two definitions of the Chern
  classes agree.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle Bundle.canonicalQuotient GromovWitten
open Module Polynomial Set FurtherNotions.WeightFiltration StableMappingClass.Moduli

noncomputable section

namespace Supplements.ChernClass

/-- The fibres of a pulled back bundle are groups. -/
local instance {M B : Type} (f : M → B) (E : B → Type) [∀ b, AddCommGroup (E b)] (x : M) :
    AddCommGroup ((f *ᵖ E) x) := inferInstanceAs (AddCommGroup (E (f x)))

/-- The vectors other than zero have the complex cohomology of the base in low degrees. -/
theorem injective_map_nonzeroProjection {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] (h : HasCountableCover F V) {m : ℕ}
    (hm : m + 1 < 2 * finrank ℂ F) :
    Function.Injective (singularCohomologyB.map ℂ ℂ m (nonzeroProjection F V)) := by
  have e : singularCohomologyB.map ℂ ℂ m (nonzeroProjection F V) =
      (singularCohomologyB.map ℂ ℂ m ((ContinuousMap.id _).restrict (nonzeroVectors F V))).comp
        (singularCohomologyB.map ℂ ℂ m (ComparisonTheorems.FramingNumber.projection F V)) := by
    rw [← singularCohomologyB.map_comp]
    rfl
  rw [e]
  exact (bijective_map_restrict_of_subsingleton _ m (subsingleton_nonzeroVectors ℂ h (by omega))
    (subsingleton_nonzeroVectors ℂ h hm)).1.comp (bijective_map_projection ℂ m).1

section Pullback

variable {B F : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] [Nonempty B] {D : ℕ}
  [ChartedSpace (Fin D → ℂ) B] [NormedAddCommGroup F] [NormedSpace ℂ F] {V : B → Type}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [Nonempty M] {D' : ℕ}
  [ChartedSpace (Fin D' → ℂ) M] {m : ℕ}

/-- The Euler class of a pulled back bundle. -/
theorem map_eulerPolynomial_pullback (p : C(M, B)) (L : F ≃L[ℂ] (Fin (m + 1) → ℂ)) :
    (orbibundle (D := D) (V := V) L).eulerPolynomial.map
        (ComplexCohomology.pullback p).toRingHom =
      (orbibundle (D := D') (V := (p : M → B) *ᵖ V) L).eulerPolynomial := by
  refine (orbibundle (D := D) (V := V) L).map_eulerPolynomial
    (orbibundle (D := D') (V := (p : M → B) *ᵖ V) L) (f := p)
    (φ := ⟨Pullback.lift p, Pullback.continuous_lift F V p⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ rfl
    rfl
  rintro ⟨y, v⟩ ⟨b, hb⟩
  obtain rfl : b = p y := congrArg TotalSpace.proj hb
  have h0 : (0 : V (p y)) = v := TotalSpace.mk_inj.1 hb
  exact ⟨y, congrArg (TotalSpace.mk y) h0⟩

variable [FiniteDimensional ℂ F]

omit [Nonempty B] in
/-- The Euler class of a bundle with a section without zeros is that of the quotient by the section
times the parameter. -/
theorem eulerPolynomial_quotient (j : C(M, nonzeroVectors F V)) (L : F ≃L[ℂ] (Fin (m + 1 + 1) → ℂ))
    (L' : ModelFiber F ≃L[ℂ] (Fin (m + 1) → ℂ)) :
    (orbibundle (D := D') (V := ((nonzeroProjection F V).comp j : M → B) *ᵖ V) L).eulerPolynomial =
      X * (orbibundle (D := D') (V := (j : M → nonzeroVectors F V) *ᵖ (Fiber F V))
        L').eulerPolynomial := by
  obtain ⟨H, _, _, ι, hι, -⟩ := exists_metric F V
  have hs (t : ℂ) {b : B} (v : V b) : ι ⟨b, t • v⟩ = t • ι ⟨b, v⟩ := by
    obtain ⟨ℓ, -, hℓ⟩ := hι b
    rw [hℓ, hℓ, map_smul]
  let p : C(M, B) := (nonzeroProjection F V).comp j
  let E := orbibundle (D := D') (V := (p : M → B) *ᵖ V) L
  let Q := orbibundle (D := D') (V := (j : M → nonzeroVectors F V) *ᵖ (Fiber F V)) L'
  let line := pointBundle (fun _ : Fin 1 => 1) fun _ => one_pos
  have hp := Pullback.continuous_proj F V p
  let φ₁ : C(E.Total, line.Total) :=
    ⟨fun x _ => inner ℂ (ι (j x.proj).1) (ι (Pullback.lift p x)), continuous_pi fun _ =>
      (ι.continuous.comp (continuous_subtype_val.comp (j.continuous.comp hp))).inner
        (ι.continuous.comp (Pullback.continuous_lift F V p))⟩
  let φ₂ : C(E.Total, Q.Total) := ⟨fun x => ⟨x.proj, mkQ (j x.proj) x.2⟩,
    (inducing_pullbackTotalSpaceEmbedding (ModelFiber F) (Fiber F V) j).continuous_iff.2 <|
      hp.prodMk (continuous_mkQ (Y := TotalSpace F ((p : M → B) *ᵖ V)) (F := F) (E := V)
        (g := fun x => p x.proj) (v := fun x => (j x.proj).1.2)
        (continuous_subtype_val.comp (j.continuous.comp hp)) (fun x => (j x.proj).2)
        (w := fun x => x.2) (Pullback.continuous_lift F V p))⟩
  have h := line.map_eulerPolynomial_mul E Q (f₁ := ContinuousMap.const _ ())
    (f₂ := ContinuousMap.id M) (φ₁ := φ₁) (φ₂ := φ₂) (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
  · have hi : (ComplexCohomology.pullback (ContinuousMap.id M)).toRingHom = RingHom.id _ :=
      congrArg AlgHom.toRingHom (singularCohomologyRingMap_id ..)
    rw [← h, hi, Polynomial.map_id, Orbibundle.eulerPolynomial_line, map_X]
  · exact fun t x => funext fun _ => (congrArg (inner ℂ _) (hs t (x.2 : V (p x.proj)))).trans
      ((inner_smul_right _ _ _).trans (congrArg (· * _) (pow_one t).symm))
  · exact fun t x => congrArg (TotalSpace.mk x.proj) (map_smul (mkQ (j x.proj)) t x.2)
  · rintro ⟨y, v⟩ ⟨_, h₁⟩ ⟨b, h₂⟩
    obtain rfl : b = y := congrArg TotalSpace.proj h₂
    have h₃ : (0 : ((j : M → nonzeroVectors F V) *ᵖ (Fiber F V)) b) = mkQ (j b) v :=
      TotalSpace.mk_inj.1 h₂
    have h₄ : (0 : ℂ) = inner ℂ (ι (j b).1) (ι ⟨p b, v⟩) := congrFun h₁ 0
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 ((mkQ_eq_zero_iff (j b) v).1 h₃.symm)
    refine ⟨b, congrArg (TotalSpace.mk b) (?_ : (0 : V (p b)) = v)⟩
    have h₅ : ι ⟨p b, v⟩ = z • ι (j b).1 := by
      rw [← hz]
      exact hs z (j b).1.2
    rw [h₅, inner_smul_right, eq_comm, mul_eq_zero, inner_self_eq_zero] at h₄
    rcases h₄ with rfl | h₄
    · exact (zero_smul ℂ (j b).1.2).symm.trans hz
    · exact absurd (norm_eq_zero.2 h₄) ((mem_nonzeroVectors_iff_norm hι).1 (j b).2).ne'
  · omega
  · simp

end Pullback

/-- **The coefficients of the equivariant Euler class** are the complex classes of the integral
Chern classes. -/
theorem coeff_eulerPolynomial_eq (n k : ℕ) : ∀ {B : Type} [TopologicalSpace B] [CompactSpace B]
    [T2Space B] [Nonempty B] {D : ℕ} [ChartedSpace (Fin D → ℂ) B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    (L : F ≃L[ℂ] (Fin (n + k + 1) → ℂ)) {d : singularCohomologyB ℤ B ℤ (2 * (n + 1))},
    IsChernClassOfCorank k F V (n + 1) d →
      (orbibundle (D := D) (V := V) L).eulerPolynomial.coeff k = ComplexCohomology.of (2 * (n + 1))
        (coefficientMap B (2 * (n + 1)) (Int.castRingHom ℂ).toSemilinearMap d) := by
  induction k with
  | zero =>
    intro B _ _ _ _ D _ F _ _ _ V _ _ _ _ _ _ L d hd
    exact coeff_zero_eulerPolynomial_eq (E := orbibundle (D := D) (V := V) L)
      (h := ContinuousMap.id (TotalSpace F V))
      (fun b u hu => ⟨fibreEquiv L b hu, bundleVector_eq L b hu⟩) hd
  | succ k ih =>
    intro B _ _ _ _ D _ F _ _ _ V _ _ _ _ _ _ L d ⟨c₀, h₀, hd⟩
    have hF : finrank ℂ F = n + k + 2 := by
      rw [L.toLinearEquiv.finrank_eq, finrank_fin_fun]
      omega
    obtain ⟨M, _, _, _, _, D', _, j, r, hr⟩ :=
      exists_section_without_zeros F V (D := D) (by omega)
    let p : C(M, B) := (nonzeroProjection F V).comp j
    let L' : ModelFiber F ≃L[ℂ] (Fin (n + k + 1) → ℂ) := .ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_fin_fun]; omega)
    let κ (X : Type) [TopologicalSpace X] :=
      coefficientMap X (2 * (n + 1)) (Int.castRingHom ℂ).toSemilinearMap
    obtain ⟨e, he⟩ := exists_isChernClassOfCorank k (i := n + 1)
      (F := ModelFiber F) (V := (j : M → nonzeroVectors F V) *ᵖ (Fiber F V)) .of_compactSpace
      (by rw [L'.toLinearEquiv.finrank_eq, finrank_fin_fun]; omega)
    have h₁ := ih (D := D') L' he
    let Φ : BundleMap ℂ (ModelFiber F) ((j : M → nonzeroVectors F V) *ᵖ (Fiber F V)) (ModelFiber F)
        (Fiber F V) :=
      ⟨j, fun _ => LinearEquiv.refl ℂ _, Pullback.continuous_lift _ _ _⟩
    have h₂ : e = singularCohomologyB.map ℤ ℤ _ j c₀ := IsChernClassOfCorank.eq_map k Φ he h₀
    obtain ⟨a, ha⟩ : IsPureDegree (2 * (n + 1))
        ((orbibundle (D := D) (V := V) L).eulerPolynomial.coeff (k + 1)) := by
      convert (orbibundle (D := D) (V := V) L).isPureDegree_coeff_eulerPolynomial (k + 1) using 2
      omega
    have h₃ := congrArg (fun f => f.coeff (k + 1)) ((map_eulerPolynomial_pullback (D := D)
      (D' := D') p L).trans (eulerPolynomial_quotient (m := n + k) j L L'))
    simp only [coeff_map, coeff_X_mul] at h₃
    rw [h₁, ha] at h₃
    have h₄ : singularCohomologyB.map ℂ ℂ _ p a = κ M e :=
      DirectSum.of_injective (β := fun i => singularCohomologyB ℂ M ℂ i) _
        ((singularCohomologyRingMap_of ℂ p _ a).symm.trans h₃)
    have h₅ : κ M e = singularCohomologyB.map ℂ ℂ _ p (κ B d) := by
      rw [h₂, ← (hd d).2 rfl, singularCohomologyB.map_map]
      exact coefficientMap_map _ p d
    rw [ha]
    refine congrArg _ (injective_map_nonzeroProjection (F := F) (V := V) .of_compactSpace
      (by omega) ?_)
    have h₆ (x) : singularCohomologyB.map ℂ ℂ (2 * (n + 1)) (nonzeroProjection F V) x =
        singularCohomologyB.map ℂ ℂ _ r (singularCohomologyB.map ℂ ℂ _ p x) := by
      rw [singularCohomologyB.map_map, show p.comp r = nonzeroProjection F V from
        ContinuousMap.ext hr]
    rw [h₆, h₆, h₄, h₅]

/-- **The Chern classes of positive degree** with complex coefficients are the complex classes of
the integral ones. -/
theorem eq_of_isChernClass {B F : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [Nonempty B] {D : ℕ} [ChartedSpace (Fin D → ℂ) B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)]
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩) {c : ℕ → ComplexCohomology B}
    (hc : IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩ (finrank ℂ F) c) {i : ℕ}
    (hi : i ≠ 0) {d : singularCohomologyB ℤ B ℤ (2 * i)} (hd : IsChernClass F V i d) :
    c i = ComplexCohomology.of (2 * i)
      (coefficientMap B (2 * i) (Int.castRingHom ℂ).toSemilinearMap d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain ⟨k, hk, hd⟩ | ⟨h, rfl⟩ := hd
  · have hF : finrank ℂ F = n + k + 1 := by omega
    let L : F ≃L[ℂ] (Fin (n + k + 1) → ℂ) := .ofFinrankEq (by simpa)
    rw [hF] at hc
    rw [(isChernClasses_proj_iff (D := D) L hV).1 hc, coeff_reflect, revAt_le (by omega),
      show n + k + 1 - (n + 1) = k by omega, coeff_eulerPolynomial_eq n k L hd]
  · rw [hc.2.2.1 _ h, map_zero, map_zero]

/-- **The two definitions of the Chern classes agree.** For a complex vector bundle over a compact
manifold the coefficients of Grothendieck's relation are `1` and, in positive degrees, the complex
classes of the integral Chern classes, which are defined by Euler classes. -/
theorem isChernClasses_iff_isChernClass {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [T2Space B] [Nonempty B] (D : ℕ) [ChartedSpace (Fin D → ℂ) B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)]
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩)
    {c : ℕ → ComplexCohomology B} :
    IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩ (finrank ℂ F) c ↔
      c 0 = 1 ∧ ∀ i ≠ 0, ∀ d, IsChernClass F V i d → c i = ComplexCohomology.of (2 * i)
        (coefficientMap B (2 * i) (Int.castRingHom ℂ).toSemilinearMap d) := by
  refine ⟨fun hc => ⟨hc.2.1, fun i hi d hd => eq_of_isChernClass (D := D) hV hc hi hd⟩,
    fun ⟨h0, h⟩ => ?_⟩
  obtain ⟨c', hc'⟩ : ∃ c', IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩
      (finrank ℂ F) c' := by
    have hp := IsComplexOrbibundle.of_vectorBundle hV (.ofFinrankEq (finrank_fin_fun ℂ).symm)
    rcases hF : finrank ℂ F with _ | m
    · rw [hF] at hp
      exact ⟨fun j => if j = 0 then 1 else 0, (isChernClasses_of_rank_zero hp).2
        ⟨fun j hj => if_neg hj.ne', if_pos rfl⟩⟩
    · exact ⟨_, (isChernClasses_proj_iff (D := D)
        (.ofFinrankEq (hF.trans (finrank_fin_fun ℂ).symm)) hV).2 fun _ => rfl⟩
  convert hc' using 1
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [h0, hc'.2.1]
  · obtain ⟨d, hd, -⟩ := existsUnique_isChernClass (F := F) (V := V) .of_compactSpace i
    rw [h i hi d hd, eq_of_isChernClass (D := D) hV hc' hi hd]

end Supplements.ChernClass
