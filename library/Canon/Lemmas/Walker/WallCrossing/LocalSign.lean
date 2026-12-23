/-
The sign of a meeting of a twisted handlebody and another one near an abelian representation.
-/
import Canon.Lemmas.Walker.Perturbation.TwistNormal
import Canon.Lemmas.Walker.WallCrossing.CommutatorDefect
import Canon.Lemmas.Walker.WallCrossing.GaugedSign

/-!
# The sign of a meeting near an abelian one

The twists of a handlebody, with a time that depends on the distance from the reducible
representations, meet another handlebody near an abelian representation.  The sign of the meeting
is, up to a constant factor, that of the determinant of the equation for the meetings.

## Main definition

* `ComparisonTheorems.Walker.frozenEquation`: the equation, for a time that depends on the representation.

## Main result

* `ComparisonTheorems.Walker.eventually_intersectionSign_eq`
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign Casson.IsCassonOrientation Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G G₁ G₂ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂] {a b : Fin g → Γ}

/-- A smooth family of maps of representations, at a time that depends smoothly on the letters. -/
theorem exists_contDiff_of_time (x : FreeGroupBasis (Fin g) G)
    {Φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hΦ : IsSmoothFamily Φ)
    {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    {S : (Fin g → Fin 2 → Fin 2 → ℂ) → ℝ} (hS : ContDiff ℝ ∞ S) (γ : Γ) :
    ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) =
        fun p q => (Φ (S fun i p q => (σ (x i)).1 p q) (f σ) γ).1 p q := by
  obtain ⟨k, δ, P, hP, hPΦ⟩ := hΦ γ
  choose m ε E hE hEf using fun i => hf (δ i)
  choose W hW hWu using fun i j => exists_contDiff_lift (x.repr (ε i j))
  refine ⟨g, x, fun e => P (S e, fun i => E i fun j => W i j e), ?_, fun σ => ?_⟩
  · exact hP.comp (hS.prodMk (contDiff_pi.2 fun i => (hE i).comp
      (contDiff_pi.2 fun j => hW i j)))
  · have h : ∀ δ, FreeGroup.lift (fun i => σ (x i)) (x.repr δ) = σ δ :=
      DFunLike.congr_fun (x.lift.apply_symm_apply σ)
    simp only [hWu _ _ fun i => σ (x i), h, hEf, hPΦ]

/-- The defect is a smooth function of the letters. -/
theorem exists_contDiff_commutatorDefect (x : Fin g → G) :
    ∃ S : (Fin g → Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ S ∧
      ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
        S (fun i p q => (σ (x i)).1 p q) = commutatorDefect x (RepSpace.mk σ) := by
  have hx : ∀ i, ContDiff ℝ ∞ fun e : Fin g → Fin 2 → Fin 2 → ℂ => e i := fun i =>
    contDiff_apply ℝ _ i
  refine ⟨fun e => ∑ p : Fin g × Fin g, ∑ l, su2CoordLin l (Matrix.of fun j k =>
    (∑ r, e p.1 j r * e p.2 r k) - ∑ r, e p.2 j r * e p.1 r k) ^ 2, ContDiff.sum fun p _ =>
      ContDiff.sum fun l _ => ContDiff.pow ?_ 2, fun σ => ?_⟩
  · have h : ∀ j k, ContDiff ℝ ∞ fun e : Fin g → Fin 2 → Fin 2 → ℂ =>
        (∑ r, e p.1 j r * e p.2 r k) - ∑ r, e p.2 j r * e p.1 r k := fun j k =>
      (contDiff_pi.1 (contDiff_pi.1 (contDiff_entries_mul (hx p.1) (hx p.2)) j) k).sub
        (contDiff_pi.1 (contDiff_pi.1 (contDiff_entries_mul (hx p.2) (hx p.1)) j) k)
    fin_cases l
    exacts [Complex.imCLM.contDiff.comp (h 0 0), Complex.reCLM.contDiff.comp (h 0 1),
      Complex.imCLM.contDiff.comp (h 0 1)]
  · rw [commutatorDefect_mk]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
    congr 2

/-- An element of `SU(2)` without a traceless part, of positive trace, is `1`. -/
theorem eq_one_of_su2CoordLin_eq_zero {k : specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ l, su2CoordLin l k.1 = 0) (hk : 0 < (k.1 0 0).re) : k = 1 := by
  have h0 : (k.1 0 0).im = 0 := h 0
  have h1 : (k.1 0 1).re = 0 := h 1
  have h2 : (k.1 0 1).im = 0 := h 2
  have h3 := sq_add_sq_of_su2 k
  refine eq_one_of_re_trace_eq_two ?_
  rw [re_trace_su2]
  rw [h0, h1, h2] at h3
  nlinarith

/-- The equation with the time frozen near the reducible representations. -/
def frozenEquation (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2) (v : ℂ)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (f₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (f₂ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ)
    (ζ : ℝ → ℝ) (ε : ℝ) (x : Slot g ⊕ Fin 3 → ℝ) : Slot g ⊕ Fin 3 → ℝ :=
  wallEquation hab i q v (fun ξ => f₁ (nearRep x₁ σ₀ ξ)) (fun ξ => f₂ (nearRep x₂ τ₀ ξ))
    (ζ (commutatorDefect x₁ (RepSpace.mk (nearRep x₁ σ₀ (firstSide g x))) / ε ^ 2)) x

/-- **The sign of a meeting near an abelian one.**  Near the abelian representation of `χ` let a
solution of the equation be given that does not move the letters.  If the upper right entry of the
commutator of the handle is positive, and the direction of the move is positive for this commutator,
then the sign of the meeting is that of the determinant of the derivative, times a factor that
depends on `χ` alone. -/
theorem eventually_intersectionSign_eq [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {f₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f₂ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f₁ σ γ).1 p q)
    (hf₂ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (f₂ τ γ).1 p q)
    (hc₁ : ∀ k σ, f₁ (conj k σ) = conj k (f₁ σ)) (hc₂ : ∀ k τ, f₂ (conj k τ) = conj k (f₂ τ))
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation a b oS)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    {χ : Γ →* Circle} (h₁ : f₁ σ₀ = abelianRep χ) (h₂ : f₂ τ₀ = abelianRep χ)
    (hχ : (χ (standardTuple a b (i, q)) : ℂ).im ≠ 0) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζb : ∃ M, ∀ r, |ζ r| ≤ M)
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (handleTwist hab i t (f₁ σ)))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (f₂ τ)) :
    ∀ᶠ x in 𝓝 (0 : Slot g ⊕ Fin 3 → ℝ), ∀ ε : ℝ, ε ≠ 0 → movePart g x = 0 →
      ∀ (hσ : RepSpace.mk (nearRep x₁ σ₀ (firstSide g x)) ∈ irreducibleLocus G₁)
        (hτ : RepSpace.mk (nearRep x₂ τ₀ (secondSide g x)) ∈ irreducibleLocus G₂),
      let v := star (χ (standardTuple a b (i, q)) : ℂ)
      let ρ := f₂ (nearRep x₂ τ₀ (secondSide g x))
      let A := ρ (standardTuple a b (i, q))
      let B := ρ (standardTuple a b (i, 1 - q))
      frozenEquation hab i q v x₁ x₂ f₁ f₂ σ₀ τ₀ ζ ε x = 0 →
      0 < ((f₁ (nearRep x₁ σ₀ (firstSide g x)) (handle (standardTuple a b) i)).1 0 1).re →
      0 < (-1) ^ (q : ℕ) * (A.1 * su2Mat 0 v.re v.im * ((A * B * A⁻¹ * B⁻¹)⁻¹.1 - 1)).trace.re →
      (Manifold.intersectionSign o₁ o₂ oS
        (fun z => F (ζ (commutatorDefect x₁ z.1 / ε ^ 2), z)) H ⟨_, hσ⟩ ⟨_, hτ⟩ : ℤ) =
        -(-1) ^ g * SignType.sign (χ (standardTuple a b (i, q)) : ℂ).im *
          SignType.sign (fderiv ℝ (frozenEquation hab i q v x₁ x₂ f₁ f₂ σ₀ τ₀ ζ ε) x).det := by
  obtain ⟨M, hM⟩ := hζb
  have n₁ : nearRep x₁ σ₀ 0 = σ₀ := x₁.ext_hom _ _ fun i => by simp [nearRep, genFamily_zero]
  have n₂ : nearRep x₂ τ₀ 0 = τ₀ := x₂.ext_hom _ _ fun i => by simp [nearRep, genFamily_zero]
  have c₁ : Filter.Tendsto (firstSide g) (𝓝 0) (𝓝 0) := by
    simpa using (firstSide g).continuous_of_finiteDimensional.tendsto 0
  have c₂ : Filter.Tendsto (secondSide g) (𝓝 0) (𝓝 0) := by
    simpa using (secondSide g).continuous_of_finiteDimensional.tendsto 0
  have e₁ := c₁.eventually (eventually_exists_orbitCocycle x₁ fun j => σ₀ (x₁ j))
  have e₂ := c₂.eventually (eventually_exists_orbitCocycle x₂ fun j => τ₀ (x₂ j))
  have cf₁ : ∀ γ j k, Continuous fun x => (f₁ (nearRep x₁ σ₀ (firstSide g x)) γ).1 j k :=
    fun γ j k => (contDiff_map_lift_genFamily hf₁ x₁ (fun j => σ₀ (x₁ j)) γ j k).continuous.comp
      (firstSide g).continuous_of_finiteDimensional
  have cf₂ : ∀ γ j k, Continuous fun x => (f₂ (nearRep x₂ τ₀ (secondSide g x)) γ).1 j k :=
    fun γ j k => (contDiff_map_lift_genFamily hf₂ x₂ (fun j => τ₀ (x₂ j)) γ j k).continuous.comp
      (secondSide g).continuous_of_finiteDimensional
  set A₀ : ℝ := (χ (standardTuple a b (i, q)) : ℂ).im with hA₀
  have hA₀' : ((abelianRep χ (standardTuple a b (i, q))).1 0 0).im = A₀ := rfl
  have e₃ : ∀ᶠ x in 𝓝 (0 : Slot g ⊕ Fin 3 → ℝ), 0 < A₀ *
      ((f₁ (nearRep x₁ σ₀ (firstSide g x)) (standardTuple a b (i, q))).1 0 0).im :=
    (continuous_const.mul (Complex.continuous_im.comp (cf₁ _ 0 0))).continuousAt.eventually
      (lt_mem_nhds (by
        change 0 < A₀ * ((f₁ (nearRep x₁ σ₀ (firstSide g 0)) (standardTuple a b (i, q))).1 0 0).im
        rw [map_zero, n₁, h₁, hA₀']
        exact mul_self_pos.2 hχ))
  have e₄ : ∀ᶠ x in 𝓝 (0 : Slot g ⊕ Fin 3 → ℝ), 0 < A₀ *
      ((f₂ (nearRep x₂ τ₀ (secondSide g x)) (standardTuple a b (i, q))).1 0 0).im :=
    (continuous_const.mul (Complex.continuous_im.comp (cf₂ _ 0 0))).continuousAt.eventually
      (lt_mem_nhds (by
        change 0 < A₀ * ((f₂ (nearRep x₂ τ₀ (secondSide g 0)) (standardTuple a b (i, q))).1 0 0).im
        rw [map_zero, n₂, h₂, hA₀']
        exact mul_self_pos.2 hχ))
  have e₅ : ∀ p, ∀ᶠ x in 𝓝 (0 : Slot g ⊕ Fin 3 → ℝ), ∀ t ∈ Set.Icc (-M) M,
      0 < ((handleTwist hab i t (f₁ (nearRep x₁ σ₀ (firstSide g x))) (standardTuple a b p) *
        (f₂ (nearRep x₂ τ₀ (secondSide g x)) (standardTuple a b p))⁻¹).1 0 0).re := by
    intro p
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    obtain ⟨k, δ, P, hP, hPt⟩ := isSmoothFamily_handleTwist hab i (standardTuple a b p)
    have c₃ : Continuous fun z : (Slot g ⊕ Fin 3 → ℝ) × ℝ => fun j k => (handleTwist hab i z.2
        (f₁ (nearRep x₁ σ₀ (firstSide g z.1))) (standardTuple a b p)).1 j k := by
      simp only [← hPt]
      exact hP.continuous.comp (continuous_snd.prodMk (continuous_pi fun i => continuous_pi fun j =>
        continuous_pi fun k => (cf₁ (δ i) j k).comp continuous_fst))
    have c₄ : Continuous fun z : (Slot g ⊕ Fin 3 → ℝ) × ℝ =>
        ((handleTwist hab i z.2 (f₁ (nearRep x₁ σ₀ (firstSide g z.1))) (standardTuple a b p) *
          (f₂ (nearRep x₂ τ₀ (secondSide g z.1)) (standardTuple a b p))⁻¹).1 0 0).re := by
      simp only [Submonoid.coe_mul, Matrix.mul_apply, ← map_inv]
      exact Complex.continuous_re.comp (continuous_finsetSum _ fun r _ =>
        ((continuous_apply_apply 0 r).comp c₃).mul ((cf₂ _ r 0).comp continuous_fst))
    refine c₄.continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < ((handleTwist hab i t (f₁ (nearRep x₁ σ₀ (firstSide g 0))) (standardTuple a b p) *
      (f₂ (nearRep x₂ τ₀ (secondSide g 0)) (standardTuple a b p))⁻¹).1 0 0).re
    rw [map_zero, map_zero, n₁, n₂, h₁, h₂,
      handleTwist_of_not_isIrreducible hab i t (not_isIrreducible_abelianRep χ), mul_inv_cancel]
    simp
  filter_upwards [e₁, e₂, e₃, e₄, Filter.eventually_all.2 e₅] with x h1 h2 h3 h4 h5 ε hε hm hσ hτ
  intro v ρ A B hx hC hV
  set s : ℝ := ζ (commutatorDefect x₁ (RepSpace.mk (nearRep x₁ σ₀ (firstSide g x))) / ε ^ 2) with hs
  have h6 : ∀ p l, su2CoordLin l (handleTwist hab i s (f₁ (nearRep x₁ σ₀ (firstSide g x)))
      (standardTuple a b p) * (ρ (standardTuple a b p))⁻¹).1 = 0 := fun p l => by
    have h : su2CoordLin l (handleTwist hab i s (f₁ (nearRep x₁ σ₀ (firstSide g x)))
        (standardTuple a b p) * letterMove i q v (movePart g x) p *
          (ρ (standardTuple a b p))⁻¹).1 = 0 := congrFun hx (Sum.inl (p, l))
    rwa [hm, letterMove_zero, Pi.one_apply, mul_one] at h
  have h7 : handleTwist hab i s (f₁ (nearRep x₁ σ₀ (firstSide g x))) = ρ :=
    hab.hom_ext_tuple (funext fun p => mul_inv_eq_one.1
      (eq_one_of_su2CoordLin_eq_zero (h6 p) (h5 p s (abs_le.1 (hM _)))))
  have h8 : (f₁ (nearRep x₁ σ₀ (firstSide g x)) (standardTuple a b (i, q))).1 0 1 = 0 :=
    Complex.ext (congrFun hx (Sum.inr 1)) (congrFun hx (Sum.inr 2))
  obtain ⟨S, hS, hSx⟩ := exists_contDiff_commutatorDefect x₁
  have hφ := exists_contDiff_of_time x₁ (isSmoothFamily_handleTwist hab i) hf₁
    (S := fun e => ζ (S e / ε ^ 2)) (hζ.comp (hS.div_const _))
  simp only [hSx] at hφ
  refine (intersectionSign_eq_of_gaugedEquation i q v x₁ x₂ hφ hf₁ hf₂ (fun k σ => ?_) hc₁ hc₂
    ho₁ ho₂ hoS (fun σ hσ => hF _ σ hσ) hH σ₀ τ₀ h1 h2 hσ hτ hm h7 h8
    (right_ne_zero_of_mul h3.ne') hC hV (right_ne_zero_of_mul h4.ne')).trans ?_
  · have hk : RepSpace.mk (conj k σ) = RepSpace.mk σ :=
      (Quotient.sound (s := conjSetoid G₁) ⟨k, rfl⟩).symm
    rw [hk, hc₁, handleTwist_conj]
  · have hs : SignType.sign (A.1 0 0).im = SignType.sign A₀ := by
      rcases lt_or_gt_of_ne hχ with h9 | h9
      · rw [sign_neg h9, sign_neg (neg_of_mul_pos_right h4 h9.le)]
      · rw [sign_pos h9, sign_pos (pos_of_mul_pos_right h4 h9.le)]
    rw [hs]
    rfl

end ComparisonTheorems.Walker

end
