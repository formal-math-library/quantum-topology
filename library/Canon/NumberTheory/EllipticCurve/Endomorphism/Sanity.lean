import Canon.AlgebraicGeometry.Curve.Correspondence.Sanity
import Canon.NumberTheory.EllipticCurve.Endomorphism
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.Polynomial

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open MvPolynomial (X C eval pderiv)

noncomputable section

namespace LinearComplexStructure

/-- Multiplication by `i` on `ℂ`, a complex structure on the real vector space `ℂ`. -/
def mulI : LinearComplexStructure ℂ :=
  ⟨LinearMap.mulLeft ℝ Complex.I, LinearMap.ext fun z => by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.neg_apply,
      Module.End.one_apply]
    rw [← _root_.mul_assoc, Complex.I_mul_I, neg_one_mul]⟩

/-- On `V = ℂ` with `J = i·`, the complex structure defined by `J` is the usual scalar
multiplication of `ℂ`. -/
theorem mulI_smul (z v : ℂ) :
    @SMul.smul ℂ ℂ (@SemigroupAction.toSMul ℂ ℂ _ (@MulAction.toSemigroupAction ℂ ℂ _
      (@DistribMulAction.toMulAction ℂ ℂ _ _ (@Module.toDistribMulAction ℂ ℂ _ _
        mulI.toModule)))) z v = z * v := by
  change Complex.liftAux (mulI : Module.End ℝ ℂ) mulI.2 z v = z * v
  rw [Complex.liftAux_apply]
  simp only [mulI, LinearMap.add_apply, Module.algebraMap_end_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

/-- For `J = i·` on `ℂ`, `1 ⊗ 1 − i ⊗ i` lies in `V⁺`, the `+i`-eigenspace of `1 ⊗ J`. -/
theorem mem_eigenspacePlus_mulI :
    (1 ⊗ₜ[ℝ] (1 : ℂ) - Complex.I ⊗ₜ[ℝ] Complex.I) ∈ mulI.eigenspacePlus := by
  rw [eigenspacePlus, Module.End.mem_eigenspace_iff]
  simp only [mulI, map_sub, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply, _root_.mul_one,
    Complex.I_mul_I, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_neg,
    TensorProduct.neg_tmul, sub_neg_eq_add]
  abel

/-- For `J = i·` on `ℂ`, `1 ⊗ 1 + i ⊗ i` lies in `V⁻`, the `−i`-eigenspace of `1 ⊗ J`. -/
theorem mem_eigenspaceMinus_mulI :
    (1 ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) ∈ mulI.eigenspaceMinus := by
  rw [eigenspaceMinus, Module.End.mem_eigenspace_iff]
  simp only [mulI, map_add, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply, _root_.mul_one,
    Complex.I_mul_I, smul_add, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_neg,
    TensorProduct.neg_tmul, neg_neg, neg_smul]
  abel

/-- Non-instance: the odd-dimensional real vector space `ℝ` has no complex structure. -/
theorem isEmpty_real : IsEmpty (LinearComplexStructure ℝ) := ⟨fun J => by
  have h := LinearMap.congr_fun J.2 1
  have h2 : (J : Module.End ℝ ℝ) ((J : Module.End ℝ ℝ) 1) =
      (J : Module.End ℝ ℝ) 1 * (J : Module.End ℝ ℝ) 1 := by
    conv_lhs => rw [← _root_.mul_one ((J : Module.End ℝ ℝ) 1), ← smul_eq_mul, LinearMap.map_smul]
    rfl
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply] at h
  nlinarith [mul_self_nonneg ((J : Module.End ℝ ℝ) 1)]⟩

/-- Degenerate case: the zero space carries a complex structure (`J = 0`). -/
theorem nonempty_punit : Nonempty (LinearComplexStructure PUnit.{1}) :=
  ⟨⟨0, Subsingleton.elim _ _⟩⟩

end LinearComplexStructure

/-- Test (Milne p. 127): for `Z = X³ + aXZ² + bZ³` (`X = X₀`, `Z = X₁`), the tangent space at
`(0, 0)` is the line `Z = 0`. -/
theorem MvPolynomial.zariskiTangentSpace_weierstrass {R : Type*} [CommRing R] (a b : R) :
    MvPolynomial.zariskiTangentSpace
        (X 1 - X 0 ^ 3 - C a * X 0 * X 1 ^ 2 - C b * X 1 ^ 3 : MvPolynomial (Fin 2) R) 0 =
      LinearMap.ker (LinearMap.proj 1 : (Fin 2 → R) →ₗ[R] R) := by
  ext v
  simp only [zariskiTangentSpace, eval_zero, Fin.isValue, map_sub, pderiv_X, Pi.single_apply,
    Derivation.leibniz_pow, Nat.add_one_sub_one, smul_eq_mul, mul_ite, _root_.mul_one, mul_zero,
    smul_ite, nsmul_eq_mul, Nat.cast_ofNat, Derivation.leibniz, pow_one, derivation_C,
    add_zero, MonoidWithZeroHom.map_ite_one_zero, map_add, Fin.sum_univ_two, one_ne_zero,
    ↓reduceIte, map_mul, map_pow, constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_self, map_zero, constantCoeff_C, zero_mul, zero_smul, zero_ne_one, sub_zero,
    one_smul, zero_add, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval]

/-- Non-instance of smoothness: at the node of `Y² = X² + X³` every direction is tangent. -/
theorem MvPolynomial.zariskiTangentSpace_node {R : Type*} [CommRing R] :
    MvPolynomial.zariskiTangentSpace
      (X 1 ^ 2 - X 0 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) R) 0 = ⊤ := by
  ext v
  simp only [zariskiTangentSpace, eval_zero, Fin.isValue, map_sub, Derivation.leibniz_pow,
    Nat.add_one_sub_one, pow_one, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, _root_.mul_one,
    mul_zero, smul_ite, nsmul_eq_mul, Nat.cast_ofNat, Fin.sum_univ_two, one_ne_zero,
    ↓reduceIte, map_zero, map_mul, constantCoeff_X, sub_self, map_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_smul, zero_ne_one, add_zero, LinearMap.ker_zero,
    Submodule.mem_top]

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- Characterisation: a constant tangent vector `Spec k[ε] → Spec k → A` at a `k`-point `P` lies
in `Tgt_0(A)` only if `P = 0`. -/
theorem const_mem_tangentSpace_iff (P : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    toUnit (dualNumberPoint k) ≫ P ∈ tangentSpace A ↔ P = 1 := by
  change dualNumberPoint.closed k ≫ toUnit _ ≫ P = 1 ↔ _
  rw [← Category.assoc, toUnit_unique (dualNumberPoint.closed k ≫ toUnit _) (𝟙 _),
    Category.id_comp]

/-- Characterisation: `d(id) = id`. -/
theorem tangentRep_id : tangentRep (𝟙 A) = MonoidHom.id _ :=
  MonoidHom.ext fun t => Subtype.ext (Category.comp_id t.1)

/-- Characterisation: `dα` commutes with the `k`-scalar action, `dα(c • t) = c • dα(t)`. -/
theorem tangentRep_smul (α : A ⟶ A) [IsMonHom α] (c : k) (t : tangentSpace A) :
    tangentRep α (c • t) = c • tangentRep α t :=
  Subtype.ext (Category.assoc _ _ _)

/-- Characterisation: `0 • t = 0` on `Tgt_0(A)`: `[0]` factors through the closed point of
`Spec k[ε]`. -/
theorem zero_smul_tangentSpace (t : tangentSpace A) : (0 : k) • t = 1 := by
  have h : dualNumberPoint.scale k 0 = toUnit _ ≫ dualNumberPoint.closed k := by
    ext1
    rw [Over.comp_left, Over.toUnit_left]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => TrivSqZeroExt.ext (by
      simp only [zero_smul, AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom, RingHom.coe_coe,
        TrivSqZeroExt.fst_map, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        TrivSqZeroExt.fstHom_apply]
      rfl) (by
      simp only [zero_smul, AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom, RingHom.coe_coe,
        TrivSqZeroExt.snd_map, LinearMap.zero_apply, CommRingCat.hom_comp, RingHom.coe_comp,
        Function.comp_apply, TrivSqZeroExt.fstHom_apply]
      rfl))
  refine Subtype.ext ?_
  change dualNumberPoint.scale k 0 ≫ t.1 = 1
  rw [h, Category.assoc, show dualNumberPoint.closed k ≫ t.1 = 1 from t.2, MonObj.comp_one]

/-- Characterisation: `d(−1) = −1` on `Tgt_0(A)`. -/
theorem tangentRep_inv [IsCommMonObj A] (t : tangentSpace A) : tangentRep ι[A] t = t⁻¹ :=
  Subtype.ext (Hom.inv_def t.1).symm

/-- Degenerate case `ℓ = 1`: `T_1 A = 0`. -/
theorem tateModule_one [IsCommMonObj A] : tateModule A 1 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => funext fun n => ?_
  induction n with
  | zero => exact hx.1
  | succ n ih => rw [← pow_one (x (n + 1)), hx.2 n, ih]; rfl

/-- Characterisation: the `n`-th term of an element of `T_ℓ A` is an `ℓⁿ`-torsion point. -/
theorem tateModule_pow_eq_one [IsCommMonObj A] {ℓ : ℕ} {x : ℕ → (geometricPoint k ⟶ A)}
    (hx : x ∈ tateModule A ℓ) (n : ℕ) : x n ^ ℓ ^ n = 1 := by
  induction n with
  | zero => rw [pow_zero, pow_one]; exact hx.1
  | succ n ih => rw [pow_succ', pow_mul, hx.2 n, ih]

/-- Characterisation: `ρ_ℓ(−1) = −1` on `T_ℓ A`. -/
theorem tateRep_inv [IsCommMonObj A] (ℓ : ℕ) (x : tateModule A ℓ) : tateRep ℓ ι[A] x = x⁻¹ :=
  Subtype.ext (funext fun n => (Hom.inv_def (x.1 n)).symm)

/-- Characterisation: `ρ_ℓ(id) = id`. -/
theorem tateRep_id [IsCommMonObj A] (ℓ : ℕ) : tateRep ℓ (𝟙 A) = MonoidHom.id _ :=
  MonoidHom.ext fun x => Subtype.ext (funext fun n => Category.comp_id (x.1 n))

/-- Characterisation: `ρ_ℓ(α)` is `ℤ_ℓ`-linear. -/
theorem tateRep_smul [IsCommMonObj A] (ℓ : ℕ) [Fact ℓ.Prime] (α : A ⟶ A) [IsMonHom α]
    (a : ℤ_[ℓ]) (x : Additive (tateModule A ℓ)) :
    (tateRep ℓ α).toAdditive (a • x) = a • (tateRep ℓ α).toAdditive x :=
  Subtype.ext <| funext fun _ => MonObj.pow_comp _ _ _

/-- `A(k̄) ≠ A(k)`: `Spec 𝔽̄_p` has no `𝔽_p`-rational point (there is no ring map from the
infinite field `𝔽̄_p` to `𝔽_p`). -/
theorem isEmpty_geometricPoint_zmod (p : ℕ) [Fact p.Prime] :
    IsEmpty (𝟙_ (Over (Spec (.of (ZMod p)))) ⟶ geometricPoint (ZMod p)) := by
  refine ⟨fun f => ?_⟩
  have := Finite.of_injective _ (Spec.preimage f.left).hom.injective
  exact not_finite (AlgebraicClosure (ZMod p))

/-- Characterisation: `ρ_B(id) = id`. -/
theorem bettiRep_id (Y : Over (Spec (.of ℂ))) : bettiRep (𝟙 Y) = 𝟙 (bettiHomology Y) := by
  have : TopCat.ofHom (AnalyticPoints.map (𝟙 Y)) = 𝟙 (TopCat.of (AnalyticPoints Y)) := by
    ext P; exact Category.comp_id (P : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y)
  unfold bettiRep; rw [this]; exact CategoryTheory.Functor.map_id _ _

/-- Characterisation: `ρ_B` is covariant, `ρ_B(β ∘ α) = ρ_B(β) ∘ ρ_B(α)`. -/
theorem bettiRep_comp {Y : Over (Spec (.of ℂ))} (α β : Y ⟶ Y) :
    bettiRep (α ≫ β) = bettiRep α ≫ bettiRep β := by
  have : TopCat.ofHom (AnalyticPoints.map (α ≫ β)) =
      TopCat.ofHom (AnalyticPoints.map α) ≫ TopCat.ofHom (AnalyticPoints.map β) := by
    ext P; exact (Category.assoc (P : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) α β).symm
  unfold bettiRep; rw [this]; exact CategoryTheory.Functor.map_comp _ _ _

/-- Characterisation: a constant map (e.g. the zero endomorphism) acts by `0` on `H_1`. -/
theorem bettiRep_const {Y : Over (Spec (.of ℂ))} (P₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
    bettiRep (toUnit Y ≫ P₀) = 0 := by
  have : TopCat.ofHom (AnalyticPoints.map (toUnit Y ≫ P₀)) =
      TopCat.ofHom (⟨fun _ => PUnit.unit, continuous_const⟩ : C(AnalyticPoints Y, PUnit.{1})) ≫
        TopCat.ofHom (⟨fun _ => show AnalyticPoints Y from P₀, continuous_const⟩ :
          C(PUnit.{1}, AnalyticPoints Y)) := by
    ext P
    exact (show ∀ Q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y, Q ≫ toUnit Y ≫ P₀ = P₀ from fun Q => by
      rw [← Category.assoc, toUnit_unique (Q ≫ toUnit Y) (𝟙 _), Category.id_comp]) P
  have hz := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) 1 (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1}) one_ne_zero
  unfold bettiRep
  rw [this, CategoryTheory.Functor.map_comp]
  exact (congrArg (· ≫ _) (hz.eq_of_tgt _ 0)).trans zero_comp

/-- The `ℂ`-point `X = z` of the affine line `Spec ℂ[X]`, from `ev_z : ℂ[X] → ℂ`. -/
def AnalyticPoints.evalAffineLine (z : ℂ) :
    AnalyticPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => Polynomial.eval_C))

/-- `z ↦ (X = z)`, `ℂ → 𝔸¹(ℂ)`, is continuous for the analytic topology (it fails for the
discrete topology). -/
theorem continuous_evalAffineLine : Continuous AnalyticPoints.evalAffineLine := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, f, W, hW, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨h₀, hz₀⟩
  let R := CommRingCat.of (Polynomial ℂ)
  let ev (z : ℂ) : R ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (Polynomial.evalRingHom z)
  have htop (z : ℂ) (V : (Spec R).Opens) (hV : (Spec.map (ev z)).base default ∈ V) :
      ⊤ ≤ Spec.map (ev z) ⁻¹ᵁ V := fun x _ => (Subsingleton.elim x default ▸ hV : _)
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    (isBasis_basicOpen (Spec R)) (h₀ (show (default : Spec (.of ℂ)) ∈ ⊤ from trivial))
  obtain ⟨⟨a, _, n, rfl⟩, ham⟩ := IsLocalization.surj (Submonoid.powers g)
    ((Spec R).presheaf.map (homOfLE hgU).op f)
  let pg := (Scheme.ΓSpecIso R).hom g
  let pa := (Scheme.ΓSpecIso R).hom a
  have hmemD (z : ℂ) : (Spec.map (ev z)).base default ∈ (Spec R).basicOpen g ↔
      Polynomial.eval z pg ≠ 0 := by
    have hg : g = (Scheme.ΓSpecIso R).inv pg := by simp only [pg, Iso.hom_inv_id_apply]
    rw [hg, basicOpen_eq_of_affine]
    change pg ∉ Ideal.comap _ (default : Spec (.of ℂ)).asIdeal ↔ _
    have : (default : Spec (.of ℂ)).asIdeal.IsPrime := PrimeSpectrum.isPrime _
    rw [Ideal.eq_bot_of_prime (default : Spec (.of ℂ)).asIdeal, Ideal.mem_comap, Ideal.mem_bot]
    rfl
  have hval (z : ℂ) (hz : ⊤ ≤ Spec.map (ev z) ⁻¹ᵁ U) (hG : Polynomial.eval z pg ≠ 0) :
      (Scheme.ΓSpecIso (.of ℂ)).hom ((Spec.map (ev z)).appLE U ⊤ hz f) =
        Polynomial.eval z pa / Polynomial.eval z pg ^ n := by
    have hD := htop z _ ((hmemD z).2 hG)
    let ψ := ((Spec.map (ev z)).appLE ((Spec R).basicOpen g) ⊤ hD ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom
    have h1 : (Scheme.ΓSpecIso (.of ℂ)).hom ((Spec.map (ev z)).appLE U ⊤ hz f) =
        ψ ((Spec R).presheaf.map (homOfLE hgU).op f) := by
      rw [← Scheme.Hom.map_appLE _ hD (homOfLE hgU).op]
      rfl
    have h2 (r : Γ(Spec R, ⊤)) :
        ψ (algebraMap _ _ r) = Polynomial.eval z ((Scheme.ΓSpecIso R).hom r) := by
      change ((Spec R).presheaf.map (homOfLE le_top).op ≫ (Spec.map (ev z)).appLE _ ⊤ hD ≫
        (Scheme.ΓSpecIso (.of ℂ)).hom) r = _
      rw [Scheme.Hom.map_appLE_assoc]
      change ((Spec.map (ev z)).appLE ⊤ (Spec.map (ev z) ⁻¹ᵁ ⊤) le_rfl ≫
        (Scheme.ΓSpecIso (.of ℂ)).hom) r = _
      rw [Scheme.Hom.appLE_eq_app]
      exact congrArg (fun φ : Γ(Spec R, ⊤) ⟶ CommRingCat.of ℂ => φ.hom r)
        (Scheme.ΓSpecIso_naturality (ev z))
    have h3 := congrArg ψ ham
    simp only [map_mul, map_pow, h2] at h3
    rw [h1]
    exact eq_div_of_mul_eq (pow_ne_zero n hG) h3
  refine Filter.mem_of_superset ((ContinuousOn.isOpen_inter_preimage
    ((Polynomial.continuous pa).continuousOn.div ((Polynomial.continuous pg).pow n).continuousOn
      fun z hz => pow_ne_zero n hz) (isOpen_ne_fun (Polynomial.continuous pg) continuous_const)
    hW).mem_nhds ⟨(hmemD z₀).1 hxg, ?_⟩) ?_
  · change Polynomial.eval z₀ pa / Polynomial.eval z₀ pg ^ n ∈ W
    rw [← hval z₀ h₀ ((hmemD z₀).1 hxg)]
    exact hz₀
  · rintro z ⟨hz, hzW⟩
    have h : ⊤ ≤ Spec.map (ev z) ⁻¹ᵁ U := htop z U (hgU ((hmemD z).2 hz))
    refine ⟨h, ?_⟩
    change (Scheme.ΓSpecIso (.of ℂ)).hom ((Spec.map (ev z)).appLE U ⊤ h f) ∈ W
    rw [hval z h hz]
    exact hzW

section Dual

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [CompactSpace X] [IsIntegral X]
  [IsLocallyNoetherian X]

/-- Characterisation: the transpose `α′` acts on divisor classes by pullback, `α′[D] = [α^* D]`. -/
theorem Scheme.Hom.IsDualIsogeny.apply_mk {α : X ⟶ X} [α.IsOver (Spec (.of k))] [IsFinite α]
    [Surjective α] {φ : AddMonoid.End (Scheme.PicZero k X)} (hφ : α.IsDualIsogeny φ)
    (D : Scheme.degreeZeroDivisors k X)
    (h : α.pullbackCycle (D : AlgebraicCycle X ℤ) ∈ Scheme.degreeZeroDivisors k X) :
    φ (QuotientAddGroup.mk D) = QuotientAddGroup.mk ⟨α.pullbackCycle D, h⟩ := by
  have h' : (Correspondence.ofHom (k := k) α).transpose.divisorMap D = α.pullbackCycle D :=
    AlgebraicCycle.map_id _ _
  rw [hφ D (h'.symm ▸ h)]
  congr 2

/-- The dual of the identity is the identity, `𝟙′ = 𝟙`. -/
theorem Scheme.Hom.isDualIsogeny_id :
    (𝟙 X : X ⟶ X).IsDualIsogeny (k := k) (AddMonoidHom.id _) := by
  intro D h
  have h' : (Correspondence.ofHom (k := k) (𝟙 X)).transpose.divisorMap D = D := by
    rw [Correspondence.transpose_ofHom_divisorMap, Scheme.Hom.pullbackCycle_id]
  simp only [h']
  rfl

end Dual

/-- Characterisation: `f_α(1) = deg(1 − α)`. -/
theorem isogenyCharpoly_eval_one [CompactSpace A.left] (α : A ⟶ A) :
    (isogenyCharpoly α).eval 1 = isogenyDegree (𝟙 A / α) := by
  simp only [isogenyCharpoly, isogenyTrace, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Characterisation: `f_α(0) = deg α`. -/
theorem isogenyCharpoly_eval_zero [CompactSpace A.left] (α : A ⟶ A) :
    (isogenyCharpoly α).eval 0 = isogenyDegree α := by
  simp only [isogenyCharpoly, eq_intCast, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Polynomial.eval_mul, Polynomial.eval_intCast, Int.cast_eq, mul_zero, sub_self,
    zero_add]

open Classical in
/-- `deg(𝟙) = 1`: the identity point pulls back to itself, with residue degree `1`. -/
theorem isogenyDegree_id [CompactSpace A.left] : isogenyDegree (𝟙 A) = 1 := by
  have hf : IsFinite (𝟙 A : A ⟶ A).left := by rw [Over.id_left]; infer_instance
  have hD (D : AlgebraicCycle A.left ℤ) :
      @Scheme.Hom.pullbackCycle _ _ (𝟙 A : A ⟶ A).left hf D = D :=
    Scheme.Hom.pullbackCycle_id A.left D
  rw [isogenyDegree, dif_pos hf, hD]
  change ∑ᶠ x, _ * _ = (1 : ℤ)
  rw [finsum_eq_single _ (η[A].left (IsLocalRing.closedPoint k)) fun x hx => by
    rw [Function.locallyFinsuppWithin.single_apply, if_neg hx, zero_mul]]
  rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl, _root_.one_mul, Nat.cast_eq_one]
  have hsurj (g : Spec (.of k) ⟶ Spec (.of k)) (hg : g = 𝟙 _) (x) :
      Function.Surjective (g.residueFieldMap x).hom := by
    subst hg; rw [Scheme.residueFieldMap_id]; exact Function.surjective_id
  have h2 := hsurj (η[A].left ≫ (A.left ↘ Spec (.of k))) ((Over.w η[A]).trans rfl)
    (IsLocalRing.closedPoint k)
  erw [Scheme.residueFieldMap_comp] at h2
  have hi : Function.Surjective
      ((A.left ↘ Spec (.of k)).residueFieldMap (η[A].left (IsLocalRing.closedPoint k))).hom :=
    fun y => (h2 ((η[A].left.residueFieldMap _).hom y)).imp fun z hz =>
      (η[A].left.residueFieldMap _).hom.injective hz
  let := ((A.left ↘ Spec (.of k)).residueFieldMap
    (η[A].left (IsLocalRing.closedPoint k))).hom.toAlgebra
  exact ((AlgEquiv.ofBijective (Algebra.ofId _ _)
    ⟨RingHom.injective _, hi⟩).toLinearEquiv.finrank_eq).symm.trans (Module.finrank_self _)

/-- Degenerate case: a non-finite endomorphism (such as `0`) has degree `0`. -/
theorem isogenyDegree_of_not_isFinite [CompactSpace A.left] (α : A ⟶ A)
    (h : ¬ IsFinite α.left) : isogenyDegree α = 0 :=
  dif_neg h

/-- Characterisation: `Π_q` maps the zeros of `F` to the zeros of `F^(q)`:
`F^(q)(a^q) = F(a)^q`. -/
theorem eval_frobeniusMap_frobeniusTwist {σ : Type*} (p : ℕ) [ExpChar k p] (n : ℕ)
    (F : MvPolynomial σ k) (a : σ → k) :
    eval (frobeniusMap p n a) (frobeniusTwist p n F) = eval a F ^ p ^ n := by
  rw [frobeniusTwist, MvPolynomial.eval_map, ← iterateFrobenius_def, MvPolynomial.eval,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

/-- A curve with coefficients in `𝔽_p` equals its twist `C^(q)`. -/
theorem frobeniusTwist_zmod {σ : Type*} (p : ℕ) [Fact p.Prime] (n : ℕ)
    (F : MvPolynomial σ (ZMod p)) : frobeniusTwist (k := ZMod p) p n F = F := by
  have h : iterateFrobenius (ZMod p) p n = RingHom.id _ :=
    RingHom.ext fun x => ZMod.pow_card_pow x
  rw [frobeniusTwist, h, MvPolynomial.map_id]

/-- `Π_q` fixes the points with coordinates in `𝔽_q`. -/
theorem frobeniusMap_eq_self {σ : Type*} (p : ℕ) [ExpChar k p] (n : ℕ) (a : σ → k)
    (h : ∀ i, a i ^ p ^ n = a i) : frobeniusMap p n a = a :=
  funext h

end AlgebraicGeometry
