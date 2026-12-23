/-
The orbit germ of a rigid representation in coordinates of the product of copies of SL₂.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CleanPoint
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SemisimpleRigidity
import Mathlib.Analysis.Analytic.Constructions

/-!
# The orbit as clean locus

Let `φ` be holomorphic coordinates, with left inverse `π`, on the tuples of matrices of determinant
one near the values of a representation `ρ` every first-order deformation of which is a
conjugation.  The orbit gives an immersed germ `γ` in these coordinates whose dimension is the
rank of the commutator map, running in the representations, and its tangent space contains every
vector which the derivatives of normally generating relations kill.  These are the hypotheses of
the Morse–Bott normal form at a clean intersection.

## Main results

* `FarTopology.SkeinFloer.commute_of_forall_generator`: commuting with the generators suffices.
* `FarTopology.SkeinFloer.exists_orbit_germ`: the germ.
-/

open Matrix CharacterVariety Filter Topology TrivSqZeroExt

open scoped DualNumber

namespace FarTopology.SkeinFloer

variable {ι : Type*} {Γ : Type*} [Group Γ] {s : ι → Γ}

/-- A matrix commuting with the values at generators commutes with all values. -/
theorem commute_of_forall_generator (hs : Subgroup.closure (Set.range s) = ⊤)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i, A * (ρ (s i)).1 = (ρ (s i)).1 * A) (g : Γ) : A * (ρ g).1 = (ρ g).1 * A := by
  have hg : g ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hA i
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, SpecialLinearGroup.coe_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | inv x _ hx =>
    have h1 : (ρ x⁻¹).1 * (ρ x).1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        SpecialLinearGroup.coe_one]
    have h2 : (ρ x).1 * (ρ x⁻¹).1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        SpecialLinearGroup.coe_one]
    calc A * (ρ x⁻¹).1 = (ρ x⁻¹).1 * ((ρ x).1 * A) * (ρ x⁻¹).1 := by
          rw [← mul_assoc, h1, one_mul]
      _ = (ρ x⁻¹).1 * A := by rw [← hx, mul_assoc, mul_assoc, h2, mul_one]

open scoped Matrix.Norms.Operator in
/-- **The orbit germ.** In coordinates on the tuples of determinant one at a rigid representation
the orbit is an immersed germ of dimension the rank of the commutator map, made of values of
representations, whose tangent space contains the kernel of the derivatives of the relations. -/
theorem exists_orbit_germ [Fintype ι] (hs : Subgroup.closure (Set.range s) = ⊤)
    {Rel : Set (List (ι × Bool))}
    (hRel : Subgroup.normalClosure (FreeGroup.mk '' Rel) = (FreeGroup.lift s).ker)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∀ σ : Γ →* SpecialLinearGroup (Fin 2) ℂ[ε], (∀ g, (σ g).1.map fst = (ρ g).1) →
      ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ι → Matrix (Fin 2) (Fin 2) ℂ} {π : (ι → Matrix (Fin 2) (Fin 2) ℂ) → E} {q₀ : E}
    (hφ : AnalyticAt ℂ φ q₀) (hφinj : Function.Injective (fderiv ℂ φ q₀))
    (hφ0 : φ q₀ = fun i => (ρ (s i)).1) (hφdet : ∀ᶠ q in 𝓝 q₀, ∀ i, (φ q i).det = 1)
    (hπ : AnalyticAt ℂ π (fun i => (ρ (s i)).1)) (hπ0 : π (fun i => (ρ (s i)).1) = q₀)
    (hφπ : ∀ᶠ x in 𝓝 (fun i => (ρ (s i)).1), (∀ i, (x i).det = 1) → φ (π x) = x) :
    ∃ γ : (Fin (Module.finrank ℂ (LinearMap.range (commutatorMap ρ))) → ℂ) → E,
      AnalyticAt ℂ γ 0 ∧ γ 0 = q₀ ∧ Function.Injective (fderiv ℂ γ 0) ∧
      (∀ᶠ B in 𝓝 0, ∃ σ : Γ →* SpecialLinearGroup (Fin 2) ℂ,
        φ (γ B) = fun i => (σ (s i)).1) ∧
      ∀ v : E, (∀ w ∈ Rel, fderiv ℂ (fun q => evalWord w (φ q)) q₀ v = 0) →
        ∃ B, fderiv ℂ γ 0 B = v := by
  classical
  set x₀ : ι → Matrix (Fin 2) (Fin 2) ℂ := fun i => (ρ (s i)).1 with hx₀
  let O : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (ι → Matrix (Fin 2) (Fin 2) ℂ) :=
    LinearMap.pi fun i => LinearMap.mulRight ℂ (x₀ i) - LinearMap.mulLeft ℂ (x₀ i)
  have hOap : ∀ A i, O A i = A * x₀ i - x₀ i * A := fun A i => rfl
  have hker : LinearMap.ker O = LinearMap.ker (commutatorMap ρ) := by
    ext A
    rw [mem_ker_commutatorMap, LinearMap.mem_ker]
    refine ⟨fun h g => commute_of_forall_generator hs ρ (fun i => ?_) g,
      fun h => funext fun i => ?_⟩
    · simpa [hOap, sub_eq_zero] using congrFun h i
    · rw [hOap]
      exact sub_eq_zero.2 (h (s i))
  -- a complement of the centraliser
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker O)
  have hdimC : Module.finrank ℂ C = Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (commutatorMap ρ)
    have h2 := Submodule.finrank_add_eq_of_isCompl hC
    rw [hker] at h2
    omega
  let Lin : (Fin (Module.finrank ℂ (LinearMap.range (commutatorMap ρ))) → ℂ) →L[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      (C.subtype ∘ₗ ((Module.finBasisOfFinrankEq ℂ C hdimC).equivFun.symm : _ →ₗ[ℂ] C))
  have hLinC : ∀ B, Lin B ∈ C := fun B =>
    ((Module.finBasisOfFinrankEq ℂ C hdimC).equivFun.symm B).2
  have hLinsurj : ∀ A ∈ C, ∃ B, Lin B = A := fun A hA =>
    ⟨(Module.finBasisOfFinrankEq ℂ C hdimC).equivFun ⟨A, hA⟩, by simp [Lin]⟩
  have hLininj : Function.Injective Lin := fun a b h =>
    (Module.finBasisOfFinrankEq ℂ C hdimC).equivFun.symm.injective (Subtype.ext h)
  -- conjugation
  let conjugate : Matrix (Fin 2) (Fin 2) ℂ → ι → Matrix (Fin 2) (Fin 2) ℂ := fun A i =>
    (1 + A) * x₀ i * Ring.inverse (1 + A)
  have hcd : HasFDerivAt conjugate (LinearMap.toContinuousLinearMap O) 0 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    refine (hasStrictFDerivAt_conj_one_add (x₀ i)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun A => ?_)
    exact (hOap A i).symm
  have hca : AnalyticAt ℂ conjugate 0 := by
    refine analyticAt_pi_iff.2 fun i => ?_
    have h1 : AnalyticAt ℂ (fun A : Matrix (Fin 2) (Fin 2) ℂ => 1 + A) 0 :=
      analyticAt_const.add analyticAt_id
    refine (h1.mul analyticAt_const).mul ?_
    exact AnalyticAt.comp_of_eq (g := (Ring.inverse : Matrix (Fin 2) (Fin 2) ℂ → _))
      (analyticAt_inverse (𝕜 := ℂ) (1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)) h1 (by simp)
  have hc0 : conjugate 0 = x₀ := funext fun i => by simp [conjugate]
  let γ : (Fin (Module.finrank ℂ (LinearMap.range (commutatorMap ρ))) → ℂ) → E := fun B =>
    π (conjugate (Lin B))
  have hcL : AnalyticAt ℂ (fun B => conjugate (Lin B)) 0 :=
    hca.comp_of_eq (Lin.analyticAt 0) (map_zero Lin)
  have htend : Tendsto (fun B => conjugate (Lin B)) (𝓝 0) (𝓝 x₀) := by
    have h := hcL.continuousAt.tendsto
    rw [map_zero, hc0] at h
    exact h
  have hγ : AnalyticAt ℂ γ 0 := hπ.comp_of_eq hcL (by simp [hc0])
  have hγ0 : γ 0 = q₀ := by simp [γ, hc0, hπ0]
  have hev : ∀ᶠ B in 𝓝 0, ∃ σ : Γ →* SpecialLinearGroup (Fin 2) ℂ,
      φ (γ B) = fun i => (σ (s i)).1 := by
    have h1 : ∀ᶠ A in 𝓝 (0 : Matrix (Fin 2) (Fin 2) ℂ), (1 + A).det ≠ 0 :=
      ((continuous_const.add continuous_id).matrix_det.continuousAt).eventually_ne (by simp)
    have h1' := (Lin.continuous.tendsto' 0 0 (map_zero Lin)).eventually h1
    have h2 := htend.eventually hφπ
    filter_upwards [h1', h2] with B hB hB2
    set P := 1 + Lin B with hP
    have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hB)
    have hP1 : Ring.inverse P * P = 1 := Ring.inverse_mul_cancel P hu
    have hP2 : P * Ring.inverse P = 1 := Ring.mul_inverse_cancel P hu
    have hdet : ∀ g, (P * (ρ g).1 * Ring.inverse P).det = 1 := fun g => by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hP2, Matrix.det_one,
        one_mul, (ρ g).2]
    let σ : Γ →* SpecialLinearGroup (Fin 2) ℂ :=
      { toFun := fun g => ⟨_, hdet g⟩
        map_one' := Subtype.ext (by simp [hP2])
        map_mul' := fun g h => Subtype.ext (by
          change P * (ρ (g * h)).1 * Ring.inverse P =
            P * (ρ g).1 * Ring.inverse P * (P * (ρ h).1 * Ring.inverse P)
          rw [map_mul, SpecialLinearGroup.coe_mul]
          simp only [mul_assoc]
          rw [← mul_assoc (Ring.inverse P) P, hP1, one_mul]) }
    exact ⟨σ, hB2 fun i => hdet (s i)⟩
  -- the derivative
  have hD : HasFDerivAt (fun B => φ (γ B)) ((LinearMap.toContinuousLinearMap O).comp Lin) 0 := by
    have heq : (fun B => φ (γ B)) =ᶠ[𝓝 0] fun B => conjugate (Lin B) := by
      have h := htend.eventually hφπ
      have h1 : ∀ᶠ A in 𝓝 (0 : Matrix (Fin 2) (Fin 2) ℂ), (1 + A).det ≠ 0 :=
        ((continuous_const.add continuous_id).matrix_det.continuousAt).eventually_ne (by simp)
      filter_upwards [h, (Lin.continuous.tendsto' 0 0 (map_zero Lin)).eventually h1] with B hB hB'
      refine hB fun i => ?_
      simp only [conjugate]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        Ring.mul_inverse_cancel _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hB')),
        Matrix.det_one, one_mul]
      exact (ρ (s i)).2
    exact (HasFDerivAt.comp (g := conjugate) 0 ((map_zero Lin).symm ▸ hcd)
      Lin.hasFDerivAt).congr_of_eventuallyEq heq
  have hchain : ∀ B, fderiv ℂ φ q₀ (fderiv ℂ γ 0 B) = O (Lin B) := fun B => by
    have hφd : HasFDerivAt φ (fderiv ℂ φ q₀) (γ 0) := by
      rw [hγ0]; exact hφ.differentiableAt.hasFDerivAt
    have h := (HasFDerivAt.comp (g := φ)
      (0 : Fin (Module.finrank ℂ (LinearMap.range (commutatorMap ρ))) → ℂ)
      hφd hγ.differentiableAt.hasFDerivAt).unique hD
    exact DFunLike.congr_fun h B
  have hOC : ∀ A ∈ C, O A = 0 → A = 0 := fun A hA h =>
    Submodule.disjoint_def.1 hC.disjoint A (LinearMap.mem_ker.2 h) hA
  refine ⟨γ, hγ, hγ0, ?_, hev, fun v hv => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun B hB => hLininj ?_
    rw [map_zero]
    refine hOC _ (hLinC B) ?_
    rw [← hchain, hB, map_zero]
  · -- a vector killed by the relations is tangent to the orbit
    set u := fderiv ℂ φ q₀ v with hu
    have htan : ∀ i, ((x₀ i).adjugate * u i).trace = 0 := fun i => by
      obtain ⟨D, hD', hDv⟩ := exists_hasStrictFDerivAt_evalWord [(i, true), (i, false)] x₀
      have hz : D u = 0 := by
        have heq : (fun q => evalWord [(i, true), (i, false)] (φ q)) =ᶠ[𝓝 q₀] fun _ => 1 := by
          filter_upwards [hφdet] with q hq
          rw [evalWord_pair, hq i, one_smul]
        have h := (HasFDerivAt.comp (g := evalWord [(i, true), (i, false)]) q₀
          (hφ0.symm ▸ hD'.hasFDerivAt) hφ.differentiableAt.hasFDerivAt).unique
            ((hasFDerivAt_const (1 : Matrix (Fin 2) (Fin 2) ℂ) q₀).congr_of_eventuallyEq heq)
        exact DFunLike.congr_fun h v
      have h := hDv u
      rw [hz, evalWord_pair, det_deformation] at h
      simpa [evalWord_pair] using congrArg snd (congrFun (congrFun h 0) 0)
    obtain ⟨A, hA⟩ := exists_commutator_eq_of_fderiv_evalWord_eq_zero hs hRel ρ hρ u htan
      fun w hw => by
        obtain ⟨D, hD', -⟩ := exists_hasStrictFDerivAt_evalWord w x₀
        have h := HasFDerivAt.comp (g := evalWord w) q₀
          (hφ0.symm ▸ hD'.hasFDerivAt) hφ.differentiableAt.hasFDerivAt
        rw [hD'.hasFDerivAt.fderiv, hu, ← hv w hw]
        exact (DFunLike.congr_fun h.fderiv v).symm
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top ▸ Submodule.mem_top : A ∈ LinearMap.ker O ⊔ C)
    obtain ⟨B, rfl⟩ := hLinsurj b hb
    refine ⟨B, hφinj ?_⟩
    rw [hchain, ← hu]
    funext i
    rw [hA i, hOap]
    have : a * x₀ i = x₀ i * a := sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 ha) i)
    change Lin B * x₀ i - x₀ i * Lin B = (a + Lin B) * x₀ i - x₀ i * (a + Lin B)
    rw [add_mul, mul_add, this]
    abel

end FarTopology.SkeinFloer
