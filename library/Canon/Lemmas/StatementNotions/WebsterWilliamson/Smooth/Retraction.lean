import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.ClosedCoordinates
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.Finite

/-!
# Smooth closed subschemes are étale-local retracts

Let the spectrum of a quotient `B ⧸ I` of a smooth algebra `B` be smooth. Near each of its points it
is a closed subscheme of an étale neighbourhood in the spectrum of `B`, and a retract of it under a
smooth map.

## Main results

* `RefinedNotions.formallySmooth_of_isUnit_det`: a criterion for smooth coordinates.
* `RefinedNotions.exists_retraction`: the retraction, if the closed subscheme has étale coordinates.
* `RefinedNotions.exists_away_retraction`: the retraction near each point.
-/

open MvPolynomial TensorProduct

namespace RefinedNotions

/-- Let `π : L → A` be a surjective map of algebras over `R`, where `A` is étale over `R`. Some
étale algebra `T` over `L` has the same quotient `A`, and `A` is a retract of `T`. -/
theorem exists_retraction_of_surjective {R L A : Type} [CommRing R] [CommRing L] [CommRing A]
    [Algebra R L] [Algebra R A] [Algebra.FormallySmooth R L] [Algebra.Etale R A] (π : L →ₐ[R] A)
    (hπ : Function.Surjective π) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (u : L →ₐ[R] T) (r : A →ₐ[R] T)
      (s : T →ₐ[R] A), u.toRingHom.Etale ∧ r.toRingHom.FormallySmooth ∧ s.comp r = .id R A ∧
        s.comp u = π ∧ RingHom.ker s = (RingHom.ker π).map u := by
  obtain ⟨t, ht, ht'⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := A)).1
    inferInstance
  let p : L ⊗[R] A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.map π (.id R A)
  have hp : Function.Surjective p := TensorProduct.map_surjective hπ Function.surjective_id
  obtain ⟨t, rfl⟩ := hp t
  let T := Localization.Away t
  let μ : L ⊗[R] A →ₐ[R] A := (Algebra.TensorProduct.lmul' R).comp p
  have hμ : IsUnit (μ t) := ht' ▸ isUnit_one
  let i : L ⊗[R] A →ₐ[R] T := IsScalarTower.toAlgHom R _ T
  let s : T →ₐ[R] A := IsLocalization.Away.liftAlgHom t hμ
  have hs : s.comp i = μ := AlgHom.ext fun x ↦ by
    simp only [AlgHom.comp_apply, s, i, IsLocalization.Away.liftAlgHom_apply,
      IsScalarTower.coe_toAlgHom', IsLocalization.Away.lift_eq]
    rfl
  have hu : s.comp (i.comp Algebra.TensorProduct.includeLeft) = π := by
    rw [← AlgHom.comp_assoc, hs]
    ext x
    simp [μ, p]
  refine ⟨T, inferInstance, inferInstance, i.comp Algebra.TensorProduct.includeLeft,
    i.comp Algebra.TensorProduct.includeRight, s, ?_, ?_, ?_, hu, ?_⟩
  · have h₁ : (algebraMap L (L ⊗[R] A)).Etale := RingHom.etale_algebraMap.2 inferInstance
    have h₂ : (algebraMap (L ⊗[R] A) T).Etale :=
      RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway t)
    exact RingHom.Etale.stableUnderComposition _ _ h₁ h₂
  · have h₁ : (algebraMap A (A ⊗[R] L)).FormallySmooth :=
      RingHom.formallySmooth_algebraMap.2 inferInstance
    let e : A ⊗[R] L →ₐ[R] L ⊗[R] A := Algebra.TensorProduct.comm R A L
    have h₂ : e.toRingHom.FormallySmooth :=
      .of_bijective (Algebra.TensorProduct.comm R A L).bijective
    have h₃ : (algebraMap (L ⊗[R] A) T).FormallySmooth :=
      RingHom.formallySmooth_algebraMap.2 (.of_isLocalization (.powers t))
    exact (h₁.comp h₂).comp h₃
  · rw [← AlgHom.comp_assoc, hs]
    ext x
    simp [μ, p]
  · refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_)
    · obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj t z
      have h₁ : p c ∈ KaehlerDifferential.ideal R A := by
        change μ c = 0
        rw [← hs]
        change s (algebraMap _ T c) = 0
        rw [← hc, map_mul, (RingHom.mem_ker).1 hz, zero_mul]
      have h₂ : KaehlerDifferential.ideal R A ≤
          LinearMap.ker (LinearMap.toSpanSingleton (A ⊗[R] A) (A ⊗[R] A) (p t)) := by
        rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
        rintro _ ⟨x, rfl⟩
        exact ht x
      have h₃ : c * t ∈ RingHom.ker p := (map_mul p c t).trans (h₂ h₁)
      have h₄ := Ideal.mem_map_of_mem i ((Algebra.TensorProduct.rTensor_ker (C := A) π hπ).le h₃)
      rw [Ideal.map_mapₐ] at h₄
      have h₅ : algebraMap _ T (c * t) = z * algebraMap _ T t ^ (n + 1) := by
        rw [map_mul, ← hc, mul_assoc, ← pow_succ]
      rw [← Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit t).pow (n + 1)),
        ← h₅]
      exact h₄
    · exact congr($hu x).trans hx

section Coordinates

variable {k B : Type} [CommRing k] [CommRing B] [Algebra k B] [Algebra.FormallySmooth k B] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) k) B] [IsScalarTower k (MvPolynomial (Fin n) k) B]
  (E : Fin n → Derivation k B B)

/-- Let an algebra `B` be smooth over `k`, and let the values of some derivations at elements of `B`
have an invertible determinant in the quotient of a ring by an ideal of square zero. Then the maps
to this quotient have lifts with given values at these elements. -/
theorem exists_lift_of_isUnit_det {T : Type} [CommRing T] [Algebra (MvPolynomial (Fin n) k) T]
    {N : Ideal T} (hN : N ^ 2 = ⊥) (f : B →ₐ[MvPolynomial (Fin n) k] T ⧸ N)
    (h : IsUnit (f (Matrix.of fun i j ↦ E j (algebraMap (MvPolynomial (Fin n) k) B (X i))).det)) :
    ∃ g : B →ₐ[MvPolynomial (Fin n) k] T, (Ideal.Quotient.mkₐ _ N).comp g = f := by
  let R := MvPolynomial (Fin n) k
  let : Algebra k T := ((algebraMap R T).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R T := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective k B N hN (f.restrictScalars k)
  let : Algebra B T := g.toRingHom.toAlgebra
  have : IsScalarTower k B T := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  let M := g.toRingHom.mapMatrix (Matrix.of fun i j ↦ E j (algebraMap R B (X i)))
  have hM : IsUnit M.det := by
    rw [← RingHom.map_det, ← IsNilpotent.isUnit_quotient_mk_iff ⟨2, hN⟩]
    exact (congrArg IsUnit congr($hg _)).mpr h
  let m (i : Fin n) : N := ⟨algebraMap R T (X i) - g (algebraMap R B (X i)), by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact (f.commutes (X i)).symm.trans congr($hg.symm (algebraMap R B (X i)))⟩
  let d : Derivation k B N :=
    ∑ l, (LinearMap.toSpanSingleton B N (∑ i, M⁻¹ l i • m i)).compDer (E l)
  have hd (j : Fin n) : d (algebraMap R B (X j)) = m j := by
    have h₁ : d (algebraMap R B (X j)) = ∑ l, M j l • ∑ i, M⁻¹ l i • m i := by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl
    simp_rw [h₁, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv M hM]
    simp [Matrix.one_apply]
  let φ := liftOfDerivationToSquareZero N hN d
  have hφ : φ.comp (IsScalarTower.toAlgHom k R B) = IsScalarTower.toAlgHom k R T :=
    MvPolynomial.algHom_ext fun j ↦ by
      change (d (algebraMap R B (X j)) : T) + g _ = _
      rw [hd]
      exact sub_add_cancel _ _
  refine ⟨⟨φ.toRingHom, fun c ↦ congr($hφ c)⟩, AlgHom.ext fun x ↦ ?_⟩
  exact (liftOfDerivationToSquareZero_mk_apply N hN d x).trans congr($hg x)

/-- Let an algebra `B` be smooth over `k`. Elements of `B` for which some derivations have an
invertible matrix of values in an étale algebra over `B` are coordinates there. -/
theorem formallySmooth_of_isUnit_det {L : Type} [CommRing L] [Algebra B L]
    [Algebra (MvPolynomial (Fin n) k) L] [IsScalarTower (MvPolynomial (Fin n) k) B L]
    [Algebra.FormallyEtale B L] (h : IsUnit (algebraMap B L
      (Matrix.of fun i j ↦ E j (algebraMap (MvPolynomial (Fin n) k) B (X i))).det)) :
    Algebra.FormallySmooth (MvPolynomial (Fin n) k) L := by
  refine .of_comp_surjective fun T _ _ N hN f ↦ ?_
  obtain ⟨g, hg⟩ := exists_lift_of_isUnit_det E hN (f.comp (IsScalarTower.toAlgHom _ B L)) (h.map f)
  let : Algebra B T := g.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) k) B T := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  let f' : L →ₐ[B] T ⧸ N := ⟨f.toRingHom, fun b ↦ congr($hg.symm b)⟩
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.comp_surjective B L N hN f'
  exact ⟨φ.restrictScalars _, AlgHom.ext fun x ↦ congr($hφ x)⟩

omit E in
/-- Étale coordinates of a closed subscheme have dual derivations on a smooth scheme. -/
theorem exists_derivation_mk_eq [Algebra.EssFiniteType k B] (I : Ideal B)
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) (B ⧸ I)] :
    ∃ E : Fin n → Derivation k B B, ∀ i j,
      Ideal.Quotient.mk I (E j (algebraMap (MvPolynomial (Fin n) k) B (X i))) =
        (1 : Matrix (Fin n) (Fin n) (B ⧸ I)) i j := by
  let R := MvPolynomial (Fin n) k
  obtain ⟨m, D, hD⟩ := WebsterWilliamson.exists_derivation_eq_sum k B
  let ψ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R (B ⧸ I)).symm
  let δ (j : Fin n) : Derivation k (B ⧸ I) (B ⧸ I) :=
    ((LinearMap.liftBaseChange (B ⧸ I) ((Algebra.linearMap R (B ⧸ I)).comp
      (pderiv j).liftKaehlerDifferential)).comp ψ.toLinearMap).compDer
        (KaehlerDifferential.D k (B ⧸ I))
  have hδ (i j) : δ j (algebraMap R (B ⧸ I) (X i)) = (1 : Matrix (Fin n) (Fin n) (B ⧸ I)) i j := by
    change LinearMap.liftBaseChange _ _ (ψ (KaehlerDifferential.D k _ _)) = _
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    refine (LinearMap.liftBaseChange_tmul ..).trans ((one_smul _ _).trans ((congrArg
      (algebraMap R _) ((pderiv j).liftKaehlerDifferential_comp_D (X i))).trans ?_))
    rw [pderiv_X, Pi.single_apply, Matrix.one_apply, apply_ite (algebraMap R _), map_one, map_zero]
  choose z hz using fun j ↦ hD (B ⧸ I) ((δ j).compAlgebraMap B)
  choose w hw using fun j i ↦ Ideal.Quotient.mk_surjective (z j i)
  refine ⟨fun j ↦ ∑ i, w j i • D i, fun i j ↦ ?_⟩
  rw [← hδ, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply, map_sum]
  refine Eq.trans ?_ (hz j (algebraMap R B (X i))).symm
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← hw]
    exact (map_mul _ _ _).trans (mul_comm _ _)

/-- Let the spectrum of `B ⧸ I` have étale coordinates. Then it is a retract of an étale
neighbourhood in that of `B`. -/
theorem exists_retraction [Algebra.EssFiniteType k B] (I : Ideal B)
    [Algebra.Etale (MvPolynomial (Fin n) k) (B ⧸ I)] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (u : B →ₐ[k] T) (r : (B ⧸ I) →ₐ[k] T)
      (s : T →ₐ[k] B ⧸ I), u.toRingHom.Etale ∧ r.toRingHom.FormallySmooth ∧ s.comp r = .id k _ ∧
        s.comp u = Ideal.Quotient.mkₐ k I ∧ RingHom.ker s = I.map u := by
  let R := MvPolynomial (Fin n) k
  obtain ⟨E, hE⟩ := exists_derivation_mk_eq (k := k) (n := n) I
  let h := (Matrix.of fun i j ↦ E j (algebraMap R B (X i))).det
  have hh : Ideal.Quotient.mk I h = 1 := by
    rw [RingHom.map_det, ← Matrix.det_one (n := Fin n)]
    exact congrArg Matrix.det (Matrix.ext hE)
  let L := Localization.Away h
  have : Algebra.FormallySmooth R L := formallySmooth_of_isUnit_det E
    (IsLocalization.Away.algebraMap_isUnit h)
  have hh' : IsUnit (Algebra.ofId B (B ⧸ I) h) := (congrArg IsUnit hh).mpr isUnit_one
  let π : L →ₐ[B] B ⧸ I := IsLocalization.Away.liftAlgHom h hh'
  have hπ (b : B) : π (algebraMap B L b) = Ideal.Quotient.mk I b := π.commutes b
  obtain ⟨T, _, _, u, r, s, hu, hr, hsr, hsu, hs⟩ := exists_retraction_of_surjective
    (π.restrictScalars R) fun x ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨_, hπ b⟩
  let : Algebra k T := ((algebraMap R T).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R T := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨T, inferInstance, inferInstance,
    (u.restrictScalars k).comp (IsScalarTower.toAlgHom k B L), r.restrictScalars k,
      s.restrictScalars k, ?_, hr, ?_, ?_, ?_⟩
  · exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway h)) hu
  · exact AlgHom.ext fun x ↦ congr($hsr x)
  · exact AlgHom.ext fun b ↦ congr($hsu (algebraMap B L b)).trans (hπ b)
  · have hker : RingHom.ker π = I.map (algebraMap B L) := by
      refine le_antisymm (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun b hb ↦
        (hπ b).trans (Ideal.Quotient.eq_zero_iff_mem.2 hb))
      obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj h x
      have h₁ : b ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hπ, ← hb, map_mul, RingHom.mem_ker.1 hx, zero_mul]
      refine (Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit h).pow m)).1 ?_
      rw [hb]
      exact Ideal.mem_map_of_mem _ h₁
    refine hs.trans ((congrArg (Ideal.map u) hker).trans ?_)
    exact Ideal.map_map _ _

end Coordinates

/-- Let the spectra of `B` and of `B ⧸ I` be smooth. Near each of its points, the latter is a closed
subscheme of an étale neighbourhood in the former, and a retract of it. -/
theorem exists_away_retraction {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] {I P : Ideal B} [Algebra.Smooth k (B ⧸ I)] [P.IsPrime] (hI : I ≤ P) :
    ∃ f ∉ P, ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (u : B →ₐ[k] T)
      (r : Localization.Away (Ideal.Quotient.mk I f) →ₐ[k] T)
      (a : Localization.Away (Ideal.Quotient.mk I f) ≃ₐ[k] T ⧸ I.map u),
        u.toRingHom.Etale ∧ r.toRingHom.FormallySmooth ∧ (∀ x, Ideal.Quotient.mk _ (r x) = a x) ∧
          ∀ b, a (algebraMap (B ⧸ I) _ (Ideal.Quotient.mk I b)) = Ideal.Quotient.mk _ (u b) := by
  have : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  obtain ⟨f, hf, hf'⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth (R := k)
    (P.map (Ideal.Quotient.mk I))
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  refine ⟨f, fun h ↦ hf (Ideal.mem_map_of_mem _ h), ?_⟩
  let L := Localization.Away f
  let J := I.map (algebraMap B L)
  obtain ⟨n, g, hg, hg'⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.2 hf')
  have : IsLocalization.Away (Ideal.Quotient.mk I f) (L ⧸ J) := by
    rw [IsLocalization.Away, ← Ideal.Quotient.algebraMap_eq, ← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  let e : Localization.Away (Ideal.Quotient.mk I f) ≃ₐ[B ⧸ I] L ⧸ J :=
    IsLocalization.algEquiv (.powers (Ideal.Quotient.mk I f)) _ _
  choose l hl using fun i ↦ Ideal.Quotient.mk_surjective (e (g (X i)))
  let φ : MvPolynomial (Fin n) k →ₐ[k] L := aeval l
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) L := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have he (c : k) : e (algebraMap k _ c) = algebraMap k (L ⧸ J) c :=
    e.commutes (algebraMap k (B ⧸ I) c)
  have h₁ : algebraMap (MvPolynomial (Fin n) k) (L ⧸ J) = e.toRingEquiv.toRingHom.comp g :=
    MvPolynomial.ringHom_ext (fun c ↦ (congrArg (Ideal.Quotient.mk J) (φ.commutes c)).trans
      ((congrArg e congr($hg c)).trans (he c)).symm) fun i ↦
        (congrArg (Ideal.Quotient.mk J) (aeval_X l i)).trans (hl i)
  have : Algebra.Etale (MvPolynomial (Fin n) k) (L ⧸ J) := by
    rw [← RingHom.etale_algebraMap, h₁]
    exact RingHom.Etale.stableUnderComposition _ _ hg' (.of_bijective e.bijective)
  have : Algebra.FormallySmooth B L := .of_isLocalization (.powers f)
  have : Algebra.FormallySmooth k L := .comp k B L
  obtain ⟨T, _, _, u, r, s, hu, hr, hsr, hsu, hs⟩ := exists_retraction (k := k) (n := n) J
  let u' : B →ₐ[k] T := u.comp (IsScalarTower.toAlgHom k B L)
  let r' : Localization.Away (Ideal.Quotient.mk I f) →ₐ[k] T :=
    r.comp ⟨e.toRingEquiv.toRingHom, he⟩
  have hs' (t : T) : Ideal.Quotient.mk (I.map u') t = 0 ↔ s t = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, ← RingHom.mem_ker, hs]
    exact iff_of_eq (congrArg (t ∈ ·) (Ideal.map_map _ _).symm)
  have hsr' (x) : s (r' x) = e x := congr($hsr (e x))
  have ha : Function.Bijective ((Ideal.Quotient.mkₐ k (I.map u')).comp r') := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · exact (map_eq_zero_iff e e.injective).1 ((hsr' x).symm.trans ((hs' _).1 hx))
    · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨e.symm (s t), sub_eq_zero.1 ((map_sub (Ideal.Quotient.mk (I.map u')) _ _).symm.trans
        ((hs' _).2 ?_))⟩
      exact (map_sub s _ _).trans (sub_eq_zero.2 ((hsr' _).trans (e.apply_symm_apply _)))
  refine ⟨T, inferInstance, inferInstance, u', r', .ofBijective _ ha, ?_, ?_, fun _ ↦ rfl,
    fun b ↦ sub_eq_zero.1 ((map_sub (Ideal.Quotient.mk (I.map u')) _ _).symm.trans ((hs' _).2 ?_))⟩
  · exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway f)) hu
  · exact RingHom.FormallySmooth.comp (.of_bijective e.bijective) hr
  · exact (map_sub s _ _).trans (sub_eq_zero.2 ((hsr' _).trans ((e.commutes _).trans
      congr($hsu (algebraMap B L b)).symm)))

end RefinedNotions
