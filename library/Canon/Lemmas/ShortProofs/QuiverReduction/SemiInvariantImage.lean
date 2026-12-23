/-
Quantum Frobenius maps the classical semi-invariants into the quantum ones.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.DegreeParts
import Canon.Lemmas.ShortProofs.QuiverReduction.Equivariance
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusSections
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariants
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentNormalise

/-!
# The image of the semi-invariants under quantum Frobenius

Quantum Frobenius multiplies the degrees at the vertices by `ℓ` and intertwines the two actions,
so, once it takes the ideal of the fibre into the moment ideal, it takes a semi-invariant of
weight `θ ^ m` to one of weight `θ ^ m`.

* `ShortProofs.QuiverReduction.degreeScale`: the derivation multiplying each degree by a weight.
* `ShortProofs.QuiverReduction.degreeScale_frobenius`: Euler's identity through the embedding.
* `ShortProofs.QuiverReduction.frobeniusEmbedding_mem_semiInvariants`: the inclusion.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReduction

section Scale

variable {A : Type*} [Ring A] [Algebra ℂ A] {G : Type*} [AddCommMonoid G]

/-- The linear map multiplying the component of degree `δ` by `χ δ`. -/
def degreeScale (χ : G →+ ℤ) : AddMonoidAlgebra A G →ₗ[ℂ] AddMonoidAlgebra A G :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    Finsupp.lsum ℂ (fun δ => (χ δ : ℂ) • Finsupp.lsingle δ) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- Its value on one component. -/
theorem degreeScale_single (χ : G →+ ℤ) (δ : G) (a : A) :
    degreeScale χ (AddMonoidAlgebra.single δ a) = (χ δ : ℂ) • AddMonoidAlgebra.single δ a := by
  apply AddMonoidAlgebra.coeff_injective
  simp [degreeScale]

/-- It is a derivation. -/
theorem degreeScale_mul (χ : G →+ ℤ) (a b : AddMonoidAlgebra A G) :
    degreeScale χ (a * b) = degreeScale χ a * b + a * degreeScale χ b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, map_add, hf, hg, map_add, add_mul, add_mul]; abel
  | single δ r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add, mul_add]; abel
    | single δ' r' =>
      simp only [AddMonoidAlgebra.single_mul_single, degreeScale_single, smul_mul_assoc,
        mul_smul_comm, map_add, Int.cast_add, add_smul]

/-- Its components. -/
theorem coeff_degreeScale (χ : G →+ ℤ) (a : AddMonoidAlgebra A G) (δ : G) :
    (degreeScale χ a).coeff δ = (χ δ : ℂ) • a.coeff δ := by
  classical
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single γ r =>
    rw [degreeScale_single, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_single]
    by_cases h : γ = δ
    · subst h; rfl
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), smul_zero, smul_zero]

end Scale

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ}
  {Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
    AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)}

/-- Quantum Frobenius multiplies the degree of a coordinate by `ℓ`. -/
theorem grading_frobenius_gen (hΦ : IsGrading Φ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (x : Q.I₁ ⊕ Q.I₁) (i) (j) :
    Φ (frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d x i j)) =
      AddMonoidAlgebra.single
        (ℓ • (Pi.single (Q.doubledSource x) 1 - Pi.single (Q.doubledTarget x) 1))
        (frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d x i j)) := by
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  have hloop : ∀ {N : ℕ} (f : ReflectionAlgebra q N →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d),
      (∀ a b, f (reflGen q N a b) ∈ degreeZero Φ) → ∀ a, f a ∈ degreeZero Φ := fun f hf a =>
    DFunLike.congr_fun (reflectionAlgHom_ext (φ := Φ.comp f)
      (ψ := AddMonoidAlgebra.singleZeroAlgHom.comp f) hf) a
  rcases x with e | e <;> by_cases he : Q.s e = Q.t e
  · have h0 : (Pi.single (Q.doubledSource (.inl e)) 1 - Pi.single (Q.doubledTarget (.inl e)) 1 :
        Q.I₀ → ℤ) = 0 := by
      simp [doubledSource, doubledTarget, he]
    rw [h0, smul_zero, frobeniusEmbedding_gen, powerMatrices, frobMatrix, dif_pos he]
    refine hloop (L.toAlgHom.comp (loopHomLeft q Q d e he)) (fun a b => ?_) _
    rw [show L.toAlgHom.comp (loopHomLeft q Q d e he) (reflGen q _ a b) = _ from
      (congrArg L (reflectionLift_gen _ _ _ _ _)).trans
        (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _)]
    exact grading_gen_loop hΦ (.inl e) he _ _
  · rw [frobeniusEmbedding_gen, powerMatrices, frobMatrix, dif_neg he, Matrix.of_apply,
      map_smul, map_pow, DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen, map_smul, map_pow,
      grading_gen hΦ, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.smul_single]
  · have h0 : (Pi.single (Q.doubledSource (.inr e)) 1 - Pi.single (Q.doubledTarget (.inr e)) 1 :
        Q.I₀ → ℤ) = 0 := by
      simp [doubledSource, doubledTarget, he]
    rw [h0, smul_zero, frobeniusEmbedding_gen, powerMatrices, frobMatrix, dif_pos he]
    refine hloop (L.toAlgHom.comp (loopHomRight q Q d e he)) (fun a b => ?_) _
    rw [show L.toAlgHom.comp (loopHomRight q Q d e he) (reflGen q _ a b) = _ from
      (congrArg L (reflectionLift_gen _ _ _ _ _)).trans
        (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _)]
    exact grading_gen_loop hΦ (.inr e) he.symm _ _
  · rw [frobeniusEmbedding_gen, powerMatrices, frobMatrix, dif_neg he, Matrix.of_apply,
      map_pow, DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen, map_pow,
      grading_gen hΦ, AddMonoidAlgebra.single_pow]

omit [LinearOrder Q.I₁] in
/-- A derivation through a homomorphism that kills the coordinates is zero. -/
theorem derivation_eq_zero {A : Type} [Ring A] [Algebra ℂ A]
    (χ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] A) (D : FramedCoordinateRing ℂ Q d →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = χ a * D b + D a * χ b)
    (hgen : ∀ x i j, D (FramedCoordinateRing.gen ℂ Q d x i j) = 0) (z) : D z = 0 := by
  have h1 : D 1 = 0 := by
    simpa using hD 1 1
  let ψ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] TrivSqZeroExt A A :=
    AlgHom.ofLinearMap
      ((TrivSqZeroExt.inlAlgHom ℂ A A).toLinearMap ∘ₗ χ.toLinearMap +
        ((TrivSqZeroExt.inrHom A A).restrictScalars ℂ) ∘ₗ D)
      (by ext <;> simp [h1])
      (fun a b => by ext <;> simp [hD])
  have e : ψ = (TrivSqZeroExt.inlAlgHom ℂ A A).comp χ := by
    refine Localization.algHom_ext (A := MvPolynomial (Q.Entry d) ℂ)
      (Submonoid.powers (framedDeterminant ℂ Q d)) (MvPolynomial.algHom_ext fun g => ?_)
    have hv : ψ (FramedCoordinateRing.gen ℂ Q d g.1 g.2.1 g.2.2) =
        TrivSqZeroExt.inl (χ (FramedCoordinateRing.gen ℂ Q d g.1 g.2.1 g.2.2)) := by
      ext <;> simp [ψ, hgen]
    exact hv
  simpa [ψ] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e z)

/-- The sum of the coordinates of a coweight at the vertex `v`. -/
def totalCoweight (d : Q.I₀ → ℕ) (v : Q.I₀) : (Fin (d v) → ℤ) →+ ℤ :=
  ∑ i, Pi.evalAddMonoidHom (fun _ : Fin (d v) => ℤ) i

/-- The Euler derivation of the classical action at the vertex `v`. -/
abbrev euler (v : Q.I₀) : Module.End ℂ (FramedCoordinateRing ℂ Q d) :=
  ((FramedCoordinateRing.action Q d).atVertex v).act
    (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ (totalCoweight d v)))

omit [LinearOrder Q.I₁] in
/-- Its value on a coordinate. -/
theorem euler_gen (v : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) (i) (j) :
    euler v (FramedCoordinateRing.gen ℂ Q d x i j) =
      ((Pi.single (M := fun _ => ℤ) (Q.doubledSource x) 1 v -
        Pi.single (M := fun _ => ℤ) (Q.doubledTarget x) 1 v : ℤ) : ℂ) •
          FramedCoordinateRing.gen ℂ Q d x i j := by
  have hw : ∀ r (a : Fin (d r)), vertexWeight v r (totalCoweight d v) a =
      Pi.single (M := fun _ => ℤ) r 1 v := by
    intro r a
    unfold vertexWeight
    split_ifs with hr
    · subst hr
      simp [totalCoweight, AddMonoidHom.finsetSum_apply]
    · rw [Pi.single_eq_of_ne (Ne.symm hr)]
  refine ((isNaturalAction_framedAction (Q := Q) (d := d)).act_h v x i j _).trans ?_
  rw [hw, hw]

/-- Euler's identity: through the embedding the degree at `v` is `ℓ` times that of the action. -/
theorem degreeScale_frobenius (hΦ : IsGrading Φ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (v : Q.I₀) (z : FramedCoordinateRing ℂ Q d) :
    degreeScale (Pi.evalAddMonoidHom (fun _ => ℤ) v)
        (Φ (frobeniusEmbedding Q d hℓ hℓ1 hq z)) =
      (ℓ : ℂ) • Φ (frobeniusEmbedding Q d hℓ hℓ1 hq (euler v z)) := by
  set χ := Φ.comp (frobeniusEmbedding Q d hℓ hℓ1 hq) with hχ
  refine sub_eq_zero.1 (derivation_eq_zero χ
    (degreeScale (Pi.evalAddMonoidHom (fun _ => ℤ) v) ∘ₗ χ.toLinearMap -
      (ℓ : ℂ) • (χ.toLinearMap ∘ₗ euler v)) (fun a b => ?_) (fun x i j => ?_) z)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, euler, GlModuleAlgebra.atVertex_act_ι_mul, map_add, map_mul,
      degreeScale_mul, smul_add, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, euler_gen, map_smul, hχ, AlgHom.comp_apply,
      grading_frobenius_gen hΦ hℓ hℓ1 hq, degreeScale_single]
    rw [smul_smul, ← sub_smul]
    simp [mul_sub]

-- The module structure of the derived algebra needs this, as in `MomentNormalise`.
set_option backward.isDefEq.respectTransparency false in
/-- **Quantum Frobenius maps the semi-invariants of weight `θ ^ m` to those of weight `θ ^ m`**,
once it takes the ideal of the fibre into the moment ideal and the quantum Frobenius
homomorphisms of the vertices have their two laws. -/
theorem frobeniusEmbedding_mem_semiInvariants [Fintype Q.I₀] (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (hF : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q))
    {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ} {m : ℕ}
    (hfib : ∀ z ∈ reductionFibre ℓ ξ, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ)
    {z : FramedCoordinateRing ℂ Q d}
    (hz : z ∈ (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m) :
    frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m := by
  classical
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  have hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have heq := isFrobeniusEquivariant_frobeniusEmbedding (d := d) hℓ hℓ1 hq hF
  refine ⟨?_, fun v => ⟨fun μ => ?_, fun p n hn => ?_⟩⟩
  · obtain ⟨Φ, hΦ⟩ := exists_isGrading (q := q) (Q := Q) (d := d)
    set δ₀ : Q.I₀ → ℤ := fun v => (ℓ : ℤ) * m * θ v * d v
    have hcoeff : ∀ δ, δ ≠ δ₀ → (Φ (Fr z)).coeff δ ∈ reductionIdeal q ξ := by
      intro δ hδ
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hδ
      have hμ : totalCoweight d v (fun _ => θ v) = d v * θ v := by
        simp [totalCoweight, AddMonoidHom.finsetSum_apply]
      have h₁ := hfib _ ((hz v).1 (totalCoweight d v))
      rw [hμ, map_sub, map_smul] at h₁
      have h₂ := coeff_mem_momentIdeal hΦ (fun v => (ξ v : ℂ)) h₁ δ
      have h₃ := congrArg (fun a => a.coeff δ) (degreeScale_frobenius hΦ hℓ hℓ1 hq v z)
      simp only [coeff_degreeScale, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        Pi.evalAddMonoidHom_apply] at h₃
      rw [map_sub, map_smul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h₂
      have h₄ : ((δ v - δ₀ v : ℤ) : ℂ) • (Φ (Fr z)).coeff δ ∈ reductionIdeal q ξ := by
        convert Submodule.smul_of_tower_mem _ (ℓ : ℂ) h₂ using 1
        simp only [euler] at h₃
        rw [smul_sub, ← h₃]
        rw [smul_smul]
        refine Eq.trans ?_
          (sub_smul (R := ℂ) (M := DetLocalizedQuantumQuiverAlgebra q Q d) _ _ _)
        refine congrArg (· • (Φ (Fr z)).coeff δ) ?_
        simp [δ₀]
        ring
      have hc : ((δ v - δ₀ v : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hv)
      have h₅ := Submodule.smul_of_tower_mem _ ((δ v - δ₀ v : ℤ) : ℂ)⁻¹ h₄
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h₅
    refine ⟨(Φ (Fr z)).coeff δ₀, coeff_mem_degreePart hΦ _ δ₀, ?_⟩
    have hs : Fr z - (Φ (Fr z)).coeff δ₀ =
        ((Φ (Fr z)).coeff.erase δ₀).sum fun _ a => a := by
      conv_lhs => arg 1; rw [← sum_coeff hΦ (Fr z),
        ← Finsupp.add_sum_erase' (Φ (Fr z)).coeff δ₀ (fun _ a => a) (fun _ => rfl)]
      rw [add_sub_cancel_left]
    change Fr z - _ ∈ _
    rw [hs]
    refine sum_mem fun δ hδ => ?_
    rw [Finsupp.support_erase, Finset.mem_erase] at hδ
    rw [Finsupp.erase_ne hδ.1]
    exact hcoeff δ hδ.1
  · rw [heq v, map_K_eq_one, map_one, Module.End.one_apply, sub_self]
    exact zero_mem _
  · have key : ∀ (g : (gl (d v)).lieAlgebra ℂ) (U : VertexUq d q v),
        (gl (d v)).quantumFrobenius q U = envelopingAlgebra.ι _ ℂ g →
        ((FramedCoordinateRing.action Q d).atVertex v).act
          (envelopingAlgebra.ι _ ℂ g) z ∈ reductionFibre ℓ ξ →
        ∀ k, k ≠ 0 → Fr (((FramedCoordinateRing.action Q d).atVertex v).act
          (envelopingAlgebra.ι _ ℂ g ^ k) z) ∈ reductionIdeal q ξ := by
      intro g U hU hg k hk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      clear hk
      induction k with
      | zero => simpa using hfib _ hg
      | succ k ih =>
        rw [pow_succ', map_mul, Module.End.mul_apply]
        have := act_mem_momentIdeal hρ v _ ih U
        rw [heq v, hU] at this
        exact this
    have hdiv : ∀ (g : (gl (d v)).lieAlgebra ℂ) (U : VertexUq d q v),
        (gl (d v)).quantumFrobenius q U = envelopingAlgebra.ι _ ℂ g →
        ((FramedCoordinateRing.action Q d).atVertex v).act
          (envelopingAlgebra.ι _ ℂ g) z ∈ reductionFibre ℓ ξ →
        ∀ c : ℂ, ∀ k, k ≠ 0 → Fr (((FramedCoordinateRing.action Q d).atVertex v).act
          (c • envelopingAlgebra.ι _ ℂ g ^ k) z) ∈ reductionIdeal q ξ := by
      intro g U hU hg c k hk
      rw [map_smul, LinearMap.smul_apply, map_smul]
      exact Submodule.smul_of_tower_mem _ c (key g U hU hg k hk)
    have hl : ℓ ≠ 0 := by omega
    have hdvd : ℓ ∣ n → n / ℓ ≠ 0 := fun h h0 => hn (by
      rw [← Nat.div_mul_cancel h, h0, zero_mul])
    constructor
    · rw [heq v, (hF v).map_E, hord]
      split_ifs with h
      · refine hdiv _ (RestrictedUq.E _ ℂ q p ℓ) ?_ ((hz v).2 p).1 _ _ (hdvd h)
        rw [(hF v).map_E, hord, if_pos dvd_rfl, Nat.div_self (by omega)]
        simp [envelopingAlgebra.E]
      · simp
    · rw [heq v, (hF v).map_F, hord]
      split_ifs with h
      · refine hdiv _ (RestrictedUq.F _ ℂ q p ℓ) ?_ ((hz v).2 p).2 _ _ (hdvd h)
        rw [(hF v).map_F, hord, if_pos dvd_rfl, Nat.div_self (by omega)]
        simp [envelopingAlgebra.F]
      · simp

end ShortProofs.QuiverReduction
