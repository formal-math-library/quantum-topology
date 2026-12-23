/-
The normalisation of the tensor in Hitchin's formula.
-/
import Canon.Lemmas.Supplements.QuantumRep.DeformationEquation
import Canon.Lemmas.Supplements.QuantumRep.FormulaValue
import Canon.Lemmas.Supplements.QuantumRep.VaryingStructure
import Canon.Lemmas.FurtherNotions.HitchinOperator.FormulaOperator
import Canon.Lemmas.QuantumRep.SUnCoprime
import Canon.Lemmas.FurtherProofs.HitchinFlatness.TrivialHandle

/-!
# The normalisation of Hitchin's tensor

Hitchin's formula gives the operators of a connection in the Verlinde bundles out of a tensor that
the derivative of the complex structure determines, up to a factor that depends on conventions.
With any other multiple of this tensor the operators do not solve his equation.

## Main definition and results

* `Supplements.IsFormulaWithMultiple`: Hitchin's formula with a multiple of the tensor.
* `Supplements.IsFormulaWithMultiple.eq_one`: with rank and degree coprime, its operators solve
  Hitchin's equation for the factor `1` only.
-/

open Bundle FurtherTheory.Faithful FlatConnection MeasureTheory QuantumRep.SUn
open FurtherNotions.ExplicitFormula FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open FurtherProofs.HitchinFlatness
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace Supplements

variable {g n N : ℕ} {d : ZMod n}

/-- The operators `u` of level `k` are given by Hitchin's formula with `a` times the tensor of
`HasExplicitFormula`, for the metrics `γ` and the potentials `F`: the squares `X_r ⊗ X_r` add up to
the tensor that belongs to `a` times the derivative of the complex structure. -/
def IsFormulaWithMultiple (Q : QuantumModuli g n d) (a : ℝ) (k : ℕ+)
    (γ : letI := Q.charted
      letI := Q.isManifold
      (SurfaceGroupExtension g →* SL(2, ℝ)) → ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
        (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m))
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ (R : ℕ)
      (X : Fin R → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
      (f : irreducibleModuli g n d → ℂ),
    (∀ r, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, X r m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) ∧
    (∀ m, IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure (c t) (hc.1 t) m)
      (fun Z => a • Q.complexStructureVariation c hc t m Z) fun r => X r m) ∧
    IsPotentialVariation IsSmoothMarkingCurve
      (fun c hc t => Q.complexStructure (c t) (hc.1 t)) Q.complexStructureVariation F c hc t f ∧
    ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
      hitchinOperatorValue (Q.complexStructure (c t) (hc.1 t)) (divergence (γ (c t))) Q.projIrr
        (Q.covAlong k) (k * ampleMultiple n d) n X (Q.dFunction (F (c t))) f s p

/-- Through every point of a path in Teichmüller space there is one with `a` times its velocity. -/
theorem exists_complexStructureVariation_eq_smul (Q : QuantumModuli g n d)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t a : ℝ) :
    ∃ c₁, ∃ hc₁ : IsSmoothMarkingCurve c₁, c₁ t = c t ∧ ∀ m X,
      Q.complexStructureVariation c₁ hc₁ t m X = a • Q.complexStructureVariation c hc t m X := by
  have h1 : t + a * (t - t) = t := by simp
  refine ⟨fun τ => c (t + a * (τ - t)), ⟨fun τ => hc.1 _, fun x i j =>
    (hc.2 x i j).comp (by fun_prop)⟩, congrArg c h1, fun m X => ?_⟩
  have h2 := ((contDiff_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli)
    hc.1 hc.2 m X).differentiable (by simp) (t + a * (t - t))).hasDerivAt
  refine (h2.scomp t (h := fun τ => t + a * (τ - t)) (h' := a) (by
    simpa using (((hasDerivAt_id t).sub_const t).const_mul a).const_add t)).deriv.trans ?_
  rw [h1]
  rfl

variable {Q : QuantumModuli g n d} (C : TeichmullerCoordinates g N)
  {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  (hφ : letI := Q.charted;
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2)
  (hFφ : ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m)

include hφ hFφ

/-- The derivative along a path of a smooth family of functions on the moduli space is smooth. -/
theorem isSmoothFunction_of_hasDerivAt {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {t : ℝ} {A : irreducibleModuli g n d → ℝ}
    (hA : ∀ m, HasDerivAt (fun τ => F (c τ) m) (A m) t) : Q.IsSmoothFunction A := by
  let := Q.charted
  have := Q.isManifold
  have h1 : ∀ m, A m = 2⁻¹ * ∑ a, C.dcoord (c t) (markingVelocity c t) a *
      deriv (fun τ : ℝ => φ (C.coord (c t) + τ • EuclideanSpace.single a 1) m) 0 := fun m =>
    (inv_mul_cancel_left₀ two_ne_zero (A m)).symm.trans (congrArg (2⁻¹ * ·)
      ((((hA m).const_mul 2).congr_of_eventuallyEq (.of_forall fun τ =>
        (hFφ _ (hc.1 τ) m).symm)).unique (hasDerivAt_comp_coord C (contMDiff_iff_contDiff.1
          (hφ.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))) hc t)))
  exact (contMDiff_const.mul (contMDiff_finsetSum fun a _ =>
    contMDiff_const.mul ((contMDiff_lineDeriv_family hφ (EuclideanSpace.single a 1)).comp
      (contMDiff_const.prodMk contMDiff_id)))).congr h1

/-- **The normalisation of Hitchin's tensor**, where the moduli space has a Hamiltonian frame and
smooth Ricci potentials and the operators of Hitchin's formula have the laws of the heat equation:
with `a` times the tensor they solve Hitchin's equation only for `a = 1`. -/
theorem IsFormulaWithMultiple.eq_one_of_frame {q : ℕ} {H : Fin q → irreducibleModuli g n d → ℝ}
    {V Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
    (hfr : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W) {k : ℕ+}
    (hlaws : ∀ u, Q.IsHitchinFormula k u → HasHeatLaws Q k u) (hR : Q.AreRicciPotentials F)
    {γ : letI := Q.charted
      letI := Q.isManifold
      (SurfaceGroupExtension g →* SL(2, ℝ)) → ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
        (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hγ : letI := Q.charted
      letI := Q.isManifold
      ∀ h hh m X Y, Q.hitchinForm m X Y = (γ h).inner m X (Q.J h hh m Y))
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} {a : ℝ}
    (hu : IsFormulaWithMultiple Q a k γ (fun h => -F h) u)
    (hsol : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
      HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt (c t) (hc.1 t) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
          (Q.complexStructureVariation c hc t (Q.projIrr p))
          (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p))
    (hJ : ∃ c, ∃ hc : IsSmoothMarkingCurve c, ∃ t m Y,
      Q.complexStructureVariation c hc t m Y ≠ 0) : a = 1 := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨u₀, hu₀⟩ := exists_isFormulaFamily C k (F := F)
    (D := fun h V m => 2⁻¹ * ∑ a, C.dcoord h V a *
      deriv (fun τ : ℝ => φ (C.coord h + τ • EuclideanSpace.single a 1) m) 0)
    (fun c hc t m => ((hasDerivAt_comp_coord C (contMDiff_iff_contDiff.1
      (hφ.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))) hc t).const_mul
        2⁻¹).congr_of_eventuallyEq (.of_forall fun τ => by
          change _ = 2⁻¹ * φ (C.coord (c τ)) m
          rw [← hFφ _ (hc.1 τ) m, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]))
    fun c hc t => by
      obtain ⟨_, _, _, _, _, ⟨c', hc', hct, h⟩, _⟩ := hu c hc t
      exact ⟨c', hc', hct, fun m => (h m).1⟩
  have hlaw := hlaws u₀ (hu₀.isHitchinFormula hR)
  obtain ⟨c, hc, t, m, Z, hZ⟩ := hJ
  obtain ⟨R, X, f, hX, hXJ, hf, hus⟩ := hu c hc t
  obtain ⟨c₁, hc₁, hct, hvar⟩ := exists_complexStructureVariation_eq_smul Q hc t a
  -- statements about the point of Teichmüller space
  have htr : ∀ P : ∀ h : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h → Prop,
      P (c₁ t) (hc₁.1 t) ↔ P (c t) (hc.1 t) := fun P => by
    have h1 : ∀ h' (hh' : IsTeichmullerPoint h'), h' = c t → (P h' hh' ↔ P (c t) (hc.1 t)) := by
      rintro _ _ rfl
      rfl
    exact h1 _ _ hct
  obtain ⟨D, hD⟩ : ∃ D : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ,
      ∀ s, D s = u₀ (c₁ t) (markingVelocity c₁ t) s := ⟨_, fun _ => rfl⟩
  obtain ⟨G, f₀, c', hc', hG, hct', -, hf₀, hus₀⟩ := hu₀ c₁ hc₁ t
  have hXJ' : ∀ m, IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure (c₁ t) (hc₁.1 t) m)
      (Q.complexStructureVariation c₁ hc₁ t m) fun r => X r m := fun m => by
    rw [funext (hvar m)]
    exact (htr fun h hh => IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure h hh m)
      (fun Z => a • Q.complexStructureVariation c hc t m Z) fun r => X r m).2 (hXJ m)
  have hval : ∀ s ∈ Q.smoothSections k, ∀ p, D s p =
      hitchinOperatorValue (Q.complexStructure (c t) (hc.1 t)) (divergence (γ (c t)))
        Q.projIrr (Q.covAlong k) (k * ampleMultiple n d) n X (Q.dFunction (-F (c t)))
          (fun m => 2 * Complex.I * f₀ m) s p := fun s hs p => by
    have h1 := isHamiltonianDecomposition_squareCoeff hfr hX hXJ' hG p
    have h2 := hitchinOperatorValue_eq_of_metric hfr hc₁ t (hγ _ (hc₁.1 t)) hX hXJ' hG h1 hs
      (fun m => -F (c₁ t) m) f₀
    have h3 : (-fun m => -F (c₁ t) m) = F (c₁ t) := funext fun m => neg_neg _
    rw [h3] at h2
    refine (htr fun h hh => D s p = hitchinOperatorValue (Q.complexStructure h hh)
      (divergence (γ h)) Q.projIrr (Q.covAlong k) (k * ampleMultiple n d) n X
        (Q.dFunction fun m => -F h m) (fun m => 2 * Complex.I * f₀ m) s p).1 ?_
    exact (congrFun (hD s) p).trans ((hus₀ s hs p _ _ _ _ h1).trans h2.symm)
  -- the two operators differ by a smooth function
  have hcomb : ∀ {A B : irreducibleModuli g n d → ℝ}, Q.IsSmoothFunction A → Q.IsSmoothFunction B →
      ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m => (A m : ℂ) - Complex.I * B m :=
    fun {A B} hA hB => (Complex.ofRealCLM.contMDiff.comp hA).sub
      (contMDiff_complex_mul contMDiff_const (Complex.ofRealCLM.contMDiff.comp hB))
  obtain ⟨c₂, hc₂, -, hf⟩ := hf
  choose hrot A B hA hB hfAB using hf
  choose A₀ B₀ hA₀ hB₀ hfAB₀ using hf₀
  have hneg : ∀ {c} (_ : IsSmoothMarkingCurve c) {A : irreducibleModuli g n d → ℝ},
      (∀ m, HasDerivAt (fun τ => -F (c τ) m) (A m) t) → Q.IsSmoothFunction A :=
    fun {c} hc {A} hA => by
      have h1 := (isSmoothFunction_of_hasDerivAt C hφ hFφ hc (A := fun m => -A m) fun m => by
        simpa only [neg_neg] using (hA m).fun_neg).neg
      simp only [neg_neg] at h1
      exact h1
  have hfs : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f :=
    (contMDiff_complex_mul contMDiff_const (hcomb (hneg hc hA) (hneg hc₂ hB))).congr hfAB
  have hf₀s : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f₀ :=
    (contMDiff_complex_mul (hcomb (isSmoothFunction_of_hasDerivAt C hφ hFφ hc₁ hA₀)
      (isSmoothFunction_of_hasDerivAt C hφ hFφ hc' hB₀)) contMDiff_const).congr hfAB₀
  have h1 := eq_of_satisfiesDeformationEquation Q (hc.1 t) (k := k) (D₁ := D)
    (D₂ := fun s => u (c t) (markingVelocity c t) s) (J₁ := Q.complexStructureVariation c₁ hc₁ t)
    (J₂ := Q.complexStructureVariation c hc t)
    (φ := fun m => 1 / (2 * ((k * ampleMultiple n d : ℕ) + n)) *
      (Complex.I * (k * ampleMultiple n d : ℕ) * (f m - 2 * Complex.I * f₀ m)))
    (contMDiff_complex_mul contMDiff_const (contMDiff_complex_mul contMDiff_const
      (hfs.sub (contMDiff_complex_mul contMDiff_const hf₀s))))
    (fun s hs => by rw [hD]; exact hlaw.mem_smoothSections c₁ hc₁ t s hs)
    (fun s hs p => by
      rw [hval s hs, hus s hs]
      simp only [hitchinOperatorValue]
      ring)
    ((htr fun h hh => HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt h hh k)
      fun s p => SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p))
        (Q.complexStructureVariation c₁ hc₁ t (Q.projIrr p)) (Q.cov k s p) (Q.cov k (D s) p)).1 (by
          simp only [hD]
          exact hlaw.solves_locally c₁ hc₁ t)) (hsol c hc t)
  have h2 := (hvar m Z).symm.trans (congrFun (congrFun h1 m) Z)
  refine sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right hZ)
  rw [sub_smul, h2, one_smul, sub_self]

omit hφ hFφ in
/-- **The normalisation of Hitchin's tensor**, for coprime rank and degree: operators given by
Hitchin's formula with `a` times the tensor solve his equation at the local holomorphic sections
only for `a = 1`. -/
theorem IsFormulaWithMultiple.eq_one (hn : 2 ≤ n) (hd : Nat.Coprime d.val n) {a : ℝ} {k : ℕ+}
    {γ : letI := Q.charted
      letI := Q.isManifold
      (SurfaceGroupExtension g →* SL(2, ℝ)) → ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
        (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hF : letI := Q.charted
      letI := Q.isManifold
      letI : MeasurableSpace (irreducibleModuli g n d) := borel _
      haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
      ∀ h hh, IsKahlerPotential (γ h) (Q.J h hh) Q.hitchinForm n (F h))
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hu : IsFormulaWithMultiple Q a k γ F u)
    (hsol : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
      HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt (c t) (hc.1 t) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
          (Q.complexStructureVariation c hc t (Q.projIrr p))
          (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p)) : a = 1 := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨by omega⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  have hirr := irreducibleModuli_eq_univ (g := g) hd
  have hγ := fun h hh m X Y => ((hF h hh).2.2.2 m X Y).1
  have hR : Q.AreRicciPotentials fun h => -F h := fun h hh =>
    (isKahlerPotential_iff_hasRicciPotential Q hh (hγ h hh)).1 (hF h hh)
  obtain ⟨φ, hφ, -, hFφ⟩ := exists_isDensityFamily_two_mul C hirr rfl hR
  obtain ⟨r, H, hH, h0, -⟩ := exists_functions_twistModuli Q
  obtain ⟨V, Y, W, hfr⟩ := exists_isHamiltonianFrame Q hH h0
  obtain ⟨ρ, i, X, hρ, hX, hne⟩ := exists_fixed_velocity_of_univ Q.two_le_genus hn hirr
  exact IsFormulaWithMultiple.eq_one_of_frame C hφ.contMDiff hFφ hfr
    (fun u hu => hasHeatLaws_of_isHitchinFormula C hirr rfl hu) hR hγ
    (by simpa only [neg_neg] using hu) hsol (exists_complexStructureVariation_ne_zero Q hρ hX hne)

end Supplements

end
