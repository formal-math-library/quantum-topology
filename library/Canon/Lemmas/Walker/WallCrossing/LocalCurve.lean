/-
The curve of meetings of two handlebodies that leaves an abelian meeting.
-/
import Canon.Lemmas.Walker.BaseCase.Count
import Canon.Lemmas.Walker.Stability.Pairs
import Canon.Lemmas.Walker.WallCrossing.EquationZero
import Canon.Lemmas.Walker.WallCrossing.NearMeeting
import Canon.Lemmas.Walker.WallCrossing.Normalise
import Canon.Lemmas.Walker.WallCrossing.WallZero

/-!
# The curve of meetings that leaves an abelian meeting

Two maps of representations of free groups to those of a surface group meet at an abelian
representation, and a twist is applied to the first with a time that depends on the size of the
commutators.  If the meeting is not clean at one of the times, exactly one curve of irreducible
meetings leaves the abelian one, and its sign is the product of the sign of the abelian meeting and
of the direction in which the time passes.

## Main results

* `ComparisonTheorems.Walker.exists_wall_curve`
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign Casson.IsCassonOrientation Filter Topology Set
open scoped ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {a b : Fin g → Γ}

/-- The upper right entries of the coordinates of the first representation. -/
theorem offPart_firstSide (x : Slot g ⊕ Fin 3 → ℝ) (j : Fin g) :
    offPart (Fin g) (firstSide g x) j = offCoords x (sides g (Sum.inl j)) := rfl

/-- The derivative of the commutators in a direction of the unknowns. -/
theorem fderiv_commutatorMap_firstSide (x₁ : FreeGroupBasis (Fin g) G₁)
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (x : Slot g ⊕ Fin 3 → ℝ) :
    fderiv ℝ (fun x => commutatorMap x₁ σ₀ (firstSide g x)) 0 x =
      fderiv ℝ (commutatorMap x₁ σ₀) 0 (firstSide g x) := by
  have h1 : HasFDerivAt (commutatorMap x₁ σ₀) (fderiv ℝ (commutatorMap x₁ σ₀) 0)
      ((firstSide g).toContinuousLinearMap 0) := by
    rw [map_zero]
    exact ((contDiff_commutatorMap x₁ σ₀).differentiable (by simp) 0).hasFDerivAt
  exact DFunLike.congr_fun (h1.comp 0 (firstSide g).toContinuousLinearMap.hasFDerivAt).fderiv x

/-- At the solution that the curve of the twist sees, the commutators do not vanish to first
order. -/
theorem fderiv_commutatorMap_offLift_ne_zero (x₁ : FreeGroupBasis (Fin g) G₁)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0)
    {e : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ} {n w : Fin g × Fin 2 → ℂ}
    (hn : ∀ j, n (sides g (Sum.inl j)) = 1 - (σ₀ (x₁ j)).1 0 0 ^ 2) (hen : e n = 0)
    (he : ∀ z, (∀ j, z (sides g (Sum.inl j)) = 0) → e z = 0) (hew : e w ≠ 0) {k : Fin g}
    (hk : (σ₀ (x₁ k)).1 0 0 ^ 2 ≠ 1) :
    fderiv ℝ (fun x => commutatorMap x₁ σ₀ (firstSide g x)) 0 (offLift g w) ≠ 0 := fun h => by
  rw [fderiv_commutatorMap_firstSide] at h
  obtain ⟨c, hc⟩ := exists_eq_mul_of_fderiv_eq_zero x₁ hσ₀ h hk
  refine hew ?_
  have h1 := he (w - c • n) fun j => by
    have h2 := hc j
    rw [offPart_firstSide, offCoords_offLift] at h2
    rw [Pi.sub_apply, h2, Pi.smul_apply, hn, smul_eq_mul, sub_self]
  rwa [map_sub, map_smul, hen, smul_zero, sub_zero] at h1

/-- The list with the upper right entries `z` has no coordinates on the first side if `z` vanishes
there. -/
theorem firstSide_offLift {z : Fin g × Fin 2 → ℂ} (hz : ∀ j, z (sides g (Sum.inl j)) = 0) :
    firstSide g (offLift g z) = 0 := by
  refine ext_parts (funext fun j => ?_) (funext fun j => ?_)
  · exact congrFun (congrArg Prod.fst (wallCoords_offLift z)) (sides g (Sum.inl j))
  · rw [offPart_firstSide, offCoords_offLift, hz, map_zero, Pi.zero_apply]

/-- A diagonal representation that a map commuting with conjugation sends to a representation that
is not central has a letter that is not central. -/
theorem exists_sq_ne_one_of_map {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) →
      Γ →* specialUnitaryGroup (Fin 2) ℂ} (hc : ∀ k σ, f (conj k σ) = conj k (f σ))
    (x : FreeGroupBasis (Fin g) G₁) {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) {χ : Γ →* Circle} (h : f σ₀ = abelianRep χ) {γ : Γ}
    (hγ : (χ γ : ℂ).im ≠ 0) : ∃ k, (σ₀ (x k)).1 0 0 ^ 2 ≠ 1 := by
  by_contra! hk
  have h1 : conj rotJ σ₀ = σ₀ := x.ext_hom _ _ fun k => by
    obtain ⟨h2, h3, -⟩ := su2_normal_form (σ₀ (x k))
    rw [hσ₀, star_zero, neg_zero] at h3
    have h4 : star ((σ₀ (x k)).1 0 0) = (σ₀ (x k)).1 0 0 := by
      rcases mul_self_eq_one_iff.1 ((sq _).symm.trans (hk k)) with h4 | h4 <;> simp [h4]
    refine mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, coe_rotJ, hσ₀, h2, h3, h4]
  have h2 := DFunLike.congr_fun (hc rotJ σ₀) γ
  rw [h1, h] at h2
  have h3 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1)
    (eq_mul_inv_iff_mul_eq.1 h2)
  refine hγ (Complex.conj_eq_iff_im.1 (Eq.symm ?_))
  have h4 : (abelianRep χ γ).1 0 0 = (abelianRep χ γ).1 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, coe_rotJ] using h3
  rw [(su2_normal_form _).1] at h4
  exact h4

attribute [local instance] homTopology

/-- **The curve of meetings that leaves an abelian meeting.** -/
theorem exists_wall_curve [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
    [HasTraceCharts Γ (6 * g - 6)] (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2)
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
    (hi₁ : Function.Injective f₁)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation a b oS)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) (hτ₀ : ∀ γ, (τ₀ γ).1 0 1 = 0)
    {χ : Γ →* Circle} (h₁ : f₁ σ₀ = abelianRep χ) (h₂ : f₂ τ₀ = abelianRep χ)
    (hχ : (χ (standardTuple a b (i, q)) : ℂ).im ≠ 0)
    {L : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Fin g × Fin 2 → ℂ} {e γ l : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ}
    {n w : Fin g × Fin 2 → ℂ} {D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ} (hD : D.det ≠ 0)
    (hp : IsTwistPencil L e γ l (handleVector i q (1 - (χ (standardTuple a b (i, q)) : ℂ) ^ 2)
      (1 - (χ (standardTuple a b (i, 1 - q)) : ℂ) ^ 2)) (handleVector i q 0 1) n)
    (hn : ∀ j, n (sides g (Sum.inl j)) = 1 - (σ₀ (x₁ j)).1 0 0 ^ 2)
    (he : ∀ x, fderiv ℝ (fun x => (f₁ (nearRep x₁ σ₀ (firstSide g x))
      (handle (standardTuple a b) i)).1 0 1) 0 x = e (offCoords x))
    (hΦD : IsWallDerivative i q (χ (standardTuple a b (i, q))) (χ (standardTuple a b (i, 1 - q))) L
      e γ D (wallEquation hab i q (star (χ (standardTuple a b (i, q)) : ℂ))
        (fun ξ => f₁ (nearRep x₁ σ₀ ξ)) fun ξ => f₂ (nearRep x₂ τ₀ ξ)))
    {t : ℝ} (hw : L w + (t * e w) • handleVector i q
      (1 - (χ (standardTuple a b (i, q)) : ℂ) ^ 2)
        (1 - (χ (standardTuple a b (i, 1 - q)) : ℂ) ^ 2) = 0) (hγw : γ w = 0) (hew : e w = 1)
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (handleTwist hab i t (f₁ σ)))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (f₂ τ)) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζb : ∃ M, ∀ r, |ζ r| ≤ M) {r₀ d : ℝ} (hr₀ : r₀ ∈ Ioo (1 : ℝ) 2) (hζr : ζ r₀ = t)
    (hζu : ∀ r ∈ Icc (1 : ℝ) 2, ζ r = t → r = r₀) (hζd : HasDerivAt ζ d r₀) (hd : d ≠ 0) :
    ∃ p : ℝ → irreducibleLocus G₁ × irreducibleLocus G₂,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 < commutatorDefect x₁ (p ε).1.1 ∧
        commutatorDefect x₁ (p ε).1.1 < 2 * ε ^ 2 ∧ Manifold.intersectionSign o₁ o₂ oS
          (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H (p ε).1 (p ε).2 =
            (-1) ^ g * SignType.sign D.det * SignType.sign d) ∧
      Tendsto (fun ε => ((p ε).1.1, (p ε).2.1)) (𝓝[>] 0)
        (𝓝 (RepSpace.mk σ₀, RepSpace.mk τ₀)) ∧
      ∀ (ε : ℕ → ℝ) (ρ : ℕ → G₁ →* specialUnitaryGroup (Fin 2) ℂ)
        (ψ : ℕ → G₂ →* specialUnitaryGroup (Fin 2) ℂ), Tendsto ε atTop (𝓝[>] 0) →
        Tendsto ρ atTop (𝓝 σ₀) → Tendsto ψ atTop (𝓝 τ₀) →
        (∀ n, ε n ^ 2 < commutatorDefect x₁ (RepSpace.mk (ρ n)) ∧
          commutatorDefect x₁ (RepSpace.mk (ρ n)) < 2 * ε n ^ 2 ∧
            handleTwist hab i (ζ (commutatorDefect x₁ (RepSpace.mk (ρ n)) / ε n ^ 2)) (f₁ (ρ n)) =
              f₂ (ψ n)) →
        ∃ n, RepSpace.mk (ρ n) = (p (ε n)).1.1 ∧ RepSpace.mk (ψ n) = (p (ε n)).2.1 := by
  set α : ℂ := (χ (standardTuple a b (i, q)) : ℂ) with hα
  set β : ℂ := (χ (standardTuple a b (i, 1 - q)) : ℂ) with hβ
  have hα1 : Complex.normSq α = 1 := Circle.normSq_coe _
  have hβ1 : Complex.normSq β = 1 := Circle.normSq_coe _
  set Φ := wallEquation hab i q (star α) (fun ξ => f₁ (nearRep x₁ σ₀ ξ))
    fun ξ => f₂ (nearRep x₂ τ₀ ξ) with hΦ
  have hΦs : ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) => Φ z.1 z.2 :=
    contDiff_wallEquation hab i q _ (contDiff_map_lift_genFamily hf₁ x₁ _)
      (contDiff_map_lift_genFamily hf₂ x₂ _)
  have hΦ0 : ∀ t, Φ t 0 = 0 := fun t => by
    refine wallEquation_eq_zero hab i q _ (map_zero _) ?_ ?_ ?_
    · simp only [map_zero, nearRep_zero, h₁, h₂]
      exact handleTwist_of_not_isIrreducible hab i t (not_isIrreducible_abelianRep χ)
    · simp only [map_zero, nearRep_zero, h₁]
      exact Complex.zero_im
    · simp only [map_zero, nearRep_zero, h₁]
      rfl
  let κ := fun x => commutatorMap x₁ σ₀ (firstSide g x)
  have hκs : ContDiff ℝ ∞ κ :=
    (contDiff_commutatorMap x₁ σ₀).comp (firstSide g).toContinuousLinearMap.contDiff
  have hκn : ∀ x, ‖κ x‖ ^ 2 =
      commutatorDefect x₁ (RepSpace.mk (nearRep x₁ σ₀ (firstSide g x))) := fun x =>
    norm_commutatorMap_sq x₁ σ₀ _
  have hσi : ¬SU2Rep.IsIrreducible σ₀ := fun h => not_isIrreducible_abelianRep χ
    (isIrreducible_of_eq (ψ := id) hc₁ (fun _ _ => rfl) hi₁ h₁ h)
  have hκ0 : κ 0 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hκn, map_zero, nearRep_zero]
    exact commutatorDefect_eq_zero x₁ fun h => hσi (mk_mem_irreducibleLocus_iff.1 h)
  have hκd : ∀ x, offCoords x = 0 → fderiv ℝ κ 0 x = 0 := fun x hx => by
    rw [fderiv_commutatorMap_firstSide]
    exact fderiv_commutatorMap_eq_zero x₁ hσ₀ (funext fun j => congrFun hx _)
  have hNs : ContDiff ℝ ∞ fun ξ => (f₁ (nearRep x₁ σ₀ ξ) (handle (standardTuple a b) i)).1 0 1 :=
    contDiff_map_lift_genFamily hf₁ x₁ _ _ 0 1
  have hNd : ∀ x, HasFDerivAt (fun x => (f₁ (nearRep x₁ σ₀ (firstSide g x))
      (handle (standardTuple a b) i)).1 0 1) ((fderiv ℝ (fun ξ => (f₁ (nearRep x₁ σ₀ ξ)
        (handle (standardTuple a b) i)).1 0 1) (firstSide g x)).comp
          (firstSide g).toContinuousLinearMap) x := fun x =>
    (hNs.differentiable (by simp) _).hasFDerivAt.comp x
      (firstSide g).toContinuousLinearMap.hasFDerivAt
  have he' : ∀ z, (∀ j, z (sides g (Sum.inl j)) = 0) → e z = 0 := fun z hz => by
    rw [← offCoords_offLift z, ← he, (hNd 0).fderiv]
    change fderiv ℝ _ (firstSide g 0) (firstSide g (offLift g z)) = 0
    rw [firstSide_offLift hz, map_zero]
  obtain ⟨k, hk⟩ := exists_sq_ne_one_of_map hc₁ x₁ hσ₀ h₁ hχ
  have hκw := fderiv_commutatorMap_offLift_ne_zero x₁ hσ₀ hn hp.twist_eq_zero he'
    (hew ▸ one_ne_zero) hk
  obtain ⟨s, hs, hsr, ψ, hψ, hz, hu⟩ := exists_wall_zero hp hα1 hχ hβ1 hw hγw hew hD hΦs hΦ0 hΦD
    hκs hκ0 hκd hκw hζ (zero_lt_one.trans hr₀.1) hζr hζd hd
  have hfr : ∀ ε, frozenFamily Φ κ ζ ε =
      frozenEquation hab i q (star α) x₁ x₂ f₁ f₂ σ₀ τ₀ ζ ε := fun ε => funext fun x => by
    rw [frozenFamily, hκn]
    rfl
  have hψ0 : Tendsto (fun ε => ε • ψ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h3 := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).smul hψ
    rwa [zero_smul] at h3
  have hratio : Tendsto (fun ε => ‖κ (ε • ψ ε)‖ ^ 2 / ε ^ 2) (𝓝[>] 0) (𝓝 r₀) := by
    have h3 := ((hκs.differentiable (by simp) 0).hasFDerivAt.hasFDerivWithinAt (s := univ)).lim hψ0
      (Eventually.of_forall fun _ => trivial) (c := fun ε => ε⁻¹) (hψ.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [inv_smul_smul₀ (mem_Ioi.1 hε).ne']))
    rw [map_smul] at h3
    have h4 := h3.norm.pow 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsr] at h4
    refine h4.congr fun ε => ?_
    rw [zero_add, hκ0, sub_zero, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
      div_eq_inv_mul]
  have hNM := eventually_eq_of_wallEquation hab i q x₁ x₂ hf₁ hf₂ h₁ h₂ hχ
    ((hζ.continuous.tendsto r₀).comp hratio) hψ hs (by
      rw [he, ← map_smul, offCoords_offLift, ← Complex.coe_smul, map_smul, hew, smul_eq_mul,
        mul_one]) (hz.mono fun ε hε => hε.1)
  -- the curve
  have hcurve : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ p : irreducibleLocus G₁ × irreducibleLocus G₂,
      p.1.1 = RepSpace.mk (nearRep x₁ σ₀ (firstSide g (ε • ψ ε))) ∧
        p.2.1 = RepSpace.mk (nearRep x₂ τ₀ (secondSide g (ε • ψ ε))) ∧
          ε ^ 2 < commutatorDefect x₁ p.1.1 ∧ commutatorDefect x₁ p.1.1 < 2 * ε ^ 2 ∧
            Manifold.intersectionSign o₁ o₂ oS
              (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H p.1 p.2 =
                (-1) ^ g * SignType.sign D.det * SignType.sign d := by
    filter_upwards [hNM, hz, hratio.eventually (Ioo_mem_nhds hr₀.1 hr₀.2), self_mem_nhdsWithin,
      hψ0.eventually (eventually_intersectionSign_eq hab i q x₁ x₂ hf₁ hf₂ hc₁ hc₂ ho₁ ho₂ hoS h₁
        h₂ hχ hζ hζb hF hH)] with ε ⟨h3, h4, h5, h6⟩ h7 h8 hε h9
    have hε2 : 0 < ε ^ 2 := pow_pos (mem_Ioi.1 hε) 2
    rw [hκn] at h8
    have h10 : ε ^ 2 < commutatorDefect x₁
        (RepSpace.mk (nearRep x₁ σ₀ (firstSide g (ε • ψ ε)))) := (one_lt_div hε2).1 h8.1
    have hσ : RepSpace.mk (nearRep x₁ σ₀ (firstSide g (ε • ψ ε))) ∈ irreducibleLocus G₁ := by
      by_contra hσ
      rw [commutatorDefect_eq_zero x₁ hσ] at h10
      exact hε2.not_gt h10
    have hτ : RepSpace.mk (nearRep x₂ τ₀ (secondSide g (ε • ψ ε))) ∈ irreducibleLocus G₂ :=
      mk_mem_irreducibleLocus_iff.2 (isIrreducible_of_eq (φ := fun σ => handleTwist hab i _ (f₁ σ))
        (fun k σ => by rw [hc₁, handleTwist_conj]) hc₂ ((handleTwist hab i _).injective.comp hi₁) h4
          (mk_mem_irreducibleLocus_iff.1 hσ))
    refine ⟨(⟨_, hσ⟩, ⟨_, hτ⟩), rfl, rfl, h10, (div_lt_iff₀ hε2).1 h8.2, ?_⟩
    refine (h9 ε (mem_Ioi.1 hε).ne' h3 hσ hτ (by rw [← hfr]; exact h7.1) h5 h6).trans ?_
    have h11 : (SignType.sign α.im : ℤ) * SignType.sign α.im = 1 := by
      rw [← SignType.coe_mul, ← sign_mul, sign_pos (mul_self_pos.2 hχ), SignType.coe_one]
    rw [← hfr, h7.2]
    linear_combination ((-1) ^ g * SignType.sign D.det * SignType.sign d : ℤ) * h11
  obtain ⟨p, hp'⟩ := hcurve.choice
  refine ⟨p, hp'.mono fun ε h => h.2.2, ?_, fun ε ρ ψ' hε hρ hψ' hm => ?_⟩
  · refine ((tendsto_mk_nearRep x₁ σ₀ (firstSide g) hψ0).prodMk_nhds
      (tendsto_mk_nearRep x₂ τ₀ (secondSide g) hψ0)).congr' (hp'.mono fun ε h => ?_)
    exact Prod.ext h.1.symm h.2.1.symm
  · -- meetings that tend to the abelian one can be put in normal form
    have hQ : Continuous f₁ := (continuous_of_smoothFamily (f := fun _ => f₁) fun γ => by
      obtain ⟨k, δ, E, hE, h⟩ := hf₁ γ
      exact ⟨k, δ, fun z => E z.2, hE.comp contDiff_snd, fun _ σ => h σ⟩).comp
        (Continuous.prodMk_right (0 : ℝ))
    obtain ⟨φ, k, hφ, hρk, hψk, hnorm⟩ := exists_conj_normalised hQ hc₁ hρ hψ' hσ₀ hτ₀
      (α := standardTuple a b (i, q)) (by rw [h₁]; rfl) (by rw [h₁]; exact hχ)
        (handle (standardTuple a b) i)
    obtain ⟨ξ, hξ, hξe⟩ := exists_nearRep_eq x₁ hρk
    obtain ⟨η, hη, hηe⟩ := exists_nearRep_eq x₂ hψk
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hξe.and (hηe.and
      ((hε.comp hφ.tendsto_atTop).eventually self_mem_nhdsWithin)))
    -- the coordinates of these meetings solve the equation
    set x' : ℕ → Slot g ⊕ Fin 3 → ℝ := fun n => ofSides (ξ (n + N)) (η (n + N)) with hx'
    have h1' : ∀ n, nearRep x₁ σ₀ (firstSide g (x' n)) = conj (k (n + N)) (ρ (φ (n + N))) :=
      fun n => by
        rw [hx', firstSide_ofSides]
        exact (hN (n + N) (Nat.le_add_left N n)).1
    have h2' : ∀ n, nearRep x₂ τ₀ (secondSide g (x' n)) = conj (k (n + N)) (ψ' (φ (n + N))) :=
      fun n => by
        rw [hx', secondSide_ofSides]
        exact (hN (n + N) (Nat.le_add_left N n)).2.1
    have hmk₁ : ∀ n, RepSpace.mk (conj (k (n + N)) (ρ (φ (n + N)))) = RepSpace.mk (ρ (φ (n + N))) :=
      fun n => (Quotient.sound (s := conjSetoid _) ⟨_, rfl⟩).symm
    have hmk₂ : ∀ n, RepSpace.mk (conj (k (n + N)) (ψ' (φ (n + N)))) =
        RepSpace.mk (ψ' (φ (n + N))) := fun n => (Quotient.sound (s := conjSetoid _) ⟨_, rfl⟩).symm
    have hε0 : ∀ n, 0 < ε (φ (n + N)) := fun n => (hN (n + N) (Nat.le_add_left N n)).2.2
    have hε1 : Tendsto (fun n => ε (φ (n + N))) atTop (𝓝[>] 0) :=
      hε.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N))
    have hx0 : Tendsto x' atTop (𝓝 0) := tendsto_ofSides (hξ.comp (tendsto_add_atTop_nat N))
      (hη.comp (tendsto_add_atTop_nat N))
    have hxκ : ∀ n, ‖κ (x' n)‖ ^ 2 = commutatorDefect x₁ (RepSpace.mk (ρ (φ (n + N)))) :=
      fun n => by rw [hκn, h1', hmk₁]
    have hxz : ∀ n, frozenFamily Φ κ ζ (ε (φ (n + N))) (x' n) = 0 := fun n => by
      rw [frozenFamily, hxκ]
      obtain ⟨h3, r, -, h4⟩ := hnorm (n + N)
      refine wallEquation_eq_zero hab i q _ (movePart_ofSides _ _) ?_ ?_ ?_
      · simp only [h1', h2']
        rw [hc₁, handleTwist_conj, (hm _).2.2, hc₂]
      · simp only [h1', h4, Complex.ofReal_im]
      · simp only [h1', h3]
    obtain ⟨φ', hφ', h3⟩ := exists_tendsto_wall hp hα1 hχ hβ1 hw hγw hew hD hΦs hΦ0 hΦD hκs hκ0 hκw
      hζ.continuous hζu hs hsr (hNd 0).differentiableAt.hasFDerivAt (by
        simp only [map_zero, nearRep_zero, h₁]
        rfl) he hε0 (hε1.mono_right nhdsWithin_le_nhds) hx0 (fun n => by
          rw [hxκ]
          have h4 := hm (φ (n + N))
          have h5 := pow_pos (hε0 n) 2
          exact ⟨((one_lt_div h5).2 h4.1).le, ((div_lt_iff₀ h5).2 h4.2.1).le⟩) hxz fun n => by
            obtain ⟨-, r, h4, h5⟩ := hnorm (n + N)
            simp only [h1', h5, Complex.ofReal_re, h4]
    have hε2 := hε1.comp hφ'.tendsto_atTop
    obtain ⟨n, h4, h5, h6, -⟩ := ((hu _ _ hε2 h3 fun n => hxz _).and (hε2.eventually hp')).exists
    refine ⟨φ (φ' n + N), ?_, ?_⟩
    · rw [← hmk₁, ← h1', h4]
      exact h5.symm
    · rw [← hmk₂, ← h2', h4]
      exact h6.symm

end ComparisonTheorems.Walker

end
