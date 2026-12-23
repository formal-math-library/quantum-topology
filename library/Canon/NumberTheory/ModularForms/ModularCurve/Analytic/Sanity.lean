import Canon.NumberTheory.ModularForms.ModularCurve.Analytic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Matrix OnePoint ModularGroup Filter Topology TopologicalSpace ExtendedUpperHalfPlane
open ModularCurve CongruenceSubgroup
open scoped MatrixGroups UpperHalfPlane Manifold

noncomputable section

namespace ModularForms.ModularCurveAnalyticSanity

/-- The point `2i` of `ℍ`, an interior point of the standard fundamental domain. -/
def twoI : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)

/-- The indicator function of the cusp `∞` on `X(Γ)`: `1` at `∞`, `0` elsewhere. -/
def cuspIndicator (Γ : Subgroup SL(2, ℤ)) : XOf Γ → ℂ :=
  Set.indicator {Quotient.mk _ (cusp ∞)} fun _ => 1

lemma S_notMem_center : S ∉ Subgroup.center SL(2, ℤ) := by
  intro h
  have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
    (Subgroup.mem_center_iff.mp h T)
  simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two] at this

lemma neg_one_mem_center : (-1 : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) :=
  Subgroup.mem_center_iff.mpr fun g => by simp

lemma neg_S_notMem_center : -S ∉ Subgroup.center SL(2, ℤ) := fun h =>
  S_notMem_center (by simpa using (Subgroup.center _).mul_mem neg_one_mem_center h)

lemma S_mul_S : S * S = -1 := Subtype.ext <| by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one]
  exact ModularGroup.S_mul_S_eq

/-- The points of `ℍ` tend to the cusp `∞` of `ℍ*` as `Im z → ∞`. -/
lemma tendsto_ofUpperHalfPlane_atImInfty :
    Tendsto (fun z : ℍ => ofUpperHalfPlane z) UpperHalfPlane.atImInfty (𝓝 (cusp ∞)) := by
  refine tendsto_nhds_generateFrom_iff.mpr ?_
  rintro s (⟨U, -, rfl⟩ | ⟨α, t, -, rfl⟩) hs
  · obtain ⟨z, -, hz⟩ := hs
    exact absurd hz Sum.inl_ne_inr
  · rcases hs with hs | ⟨z, -, hz⟩
    · obtain rfl := Sum.inr_injective hs
      refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨t + 1, fun z hz => Or.inr ⟨z, ?_, rfl⟩⟩
      change t < z.im
      linarith
    · exact absurd hz Sum.inl_ne_inr

/-- `ℍ → ℍ*` is continuous for the Satake topology. -/
lemma continuous_ofUpperHalfPlane : Continuous (ofUpperHalfPlane : ℍ → ExtendedUpperHalfPlane) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro s (⟨U, hU, rfl⟩ | ⟨α, t, -, rfl⟩)
  · show IsOpen (Sum.inl ⁻¹' (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)))
    rwa [Set.preimage_image_eq _ Sum.inl_injective]
  · have : (Sum.inl ⁻¹' (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) :
        Set (ℍ ⊕ OnePoint ℚ))) = UpperHalfPlane.horoball α t := by
      ext z; simp [Set.mem_insert_iff, Set.mem_image]
    show IsOpen (Sum.inl ⁻¹' (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) :
      Set (ℍ ⊕ OnePoint ℚ)))
    rw [this]
    induction α using OnePoint.rec with
    | infty => exact isOpen_lt continuous_const UpperHalfPlane.continuous_im
    | coe q =>
      exact isOpen_lt (UpperHalfPlane.continuous_coe.dist continuous_const) continuous_const

/-- A complex structure along a continuous `p` makes `p` holomorphic. -/
lemma mdifferentiable_of_quotientComplexStructure {M : Type*} [TopologicalSpace M] {p : ℍ → M}
    (hp : Continuous p) (S : QuotientComplexStructure M p) :
    letI := S.toChartedSpace
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p := by
  let _ := S.toChartedSpace
  have _ := S.isManifold
  intro z
  rw [mdifferentiableAt_iff_target_of_mem_source (mem_chart_source ℂ (p z))]
  refine ⟨hp.continuousAt, ?_⟩
  have hU := (chartAt ℂ (p z)).open_source
  have hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extChartAt 𝓘(ℂ) (p z)) (chartAt ℂ (p z)).source := by
    have := mdifferentiableOn_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (p z))
    rwa [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact ((S.mdifferentiableOn_iff _ hU _).mp hf).2.mdifferentiableAt
    ((hU.preimage hp).mem_nhds (mem_chart_source ℂ (p z)))

/-- In `Y(Γ(1))`, `i` and `i + 1 = T i` are the same point. -/
theorem YOf_top_mk_T_smul_I :
    (Quotient.mk _ (T • UpperHalfPlane.I) : YOf ⊤) = Quotient.mk _ UpperHalfPlane.I :=
  Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨T, Subgroup.mem_top T⟩, rfl⟩))

/-- In `Y` of the trivial group, `i` and `T i` are different points: `Y` depends on `Γ`. -/
theorem YOf_bot_mk_T_smul_I_ne :
    (Quotient.mk _ (T • UpperHalfPlane.I) : YOf ⊥) ≠ Quotient.mk _ UpperHalfPlane.I := by
  intro h
  obtain ⟨⟨g, hg⟩, hgI⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  rw [Subgroup.mem_bot] at hg
  subst hg
  change (1 : SL(2, ℤ)) • UpperHalfPlane.I = T • UpperHalfPlane.I at hgI
  rw [one_smul, UpperHalfPlane.modular_T_smul] at hgI
  have := congrArg UpperHalfPlane.re hgI
  simp [UpperHalfPlane.vadd_re] at this

/-- In `X(Γ(1))`, the cusps `0` and `∞` are the same point (`S ∞ = 0`). -/
theorem XOf_top_cusp_zero_eq_infty :
    (Quotient.mk _ (cusp ((0 : ℚ) : OnePoint ℚ)) : XOf ⊤) = Quotient.mk _ (cusp ∞) := by
  refine Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨S, Subgroup.mem_top S⟩, ?_⟩))
  change (Sum.inr (SpecialLinearGroup.mapGL ℚ S • ∞) : ℍ ⊕ OnePoint ℚ) =
    Sum.inr ((0 : ℚ) : OnePoint ℚ)
  have h10 : (SpecialLinearGroup.mapGL ℚ S) 1 0 = ((1 : ℤ) : ℚ) := rfl
  have h00 : (SpecialLinearGroup.mapGL ℚ S) 0 0 = ((0 : ℤ) : ℚ) := rfl
  rw [smul_infty_eq_ite, h10, h00]
  simp

/-- In `X` of the trivial group, the cusps `0` and `∞` are different points. -/
theorem XOf_bot_cusp_zero_ne_infty :
    (Quotient.mk _ (cusp ((0 : ℚ) : OnePoint ℚ)) : XOf ⊥) ≠ Quotient.mk _ (cusp ∞) := by
  intro h
  obtain ⟨⟨g, hg⟩, hgI⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  rw [Subgroup.mem_bot] at hg
  subst hg
  change (Sum.inr ((1 : SL(2, ℤ)) • ∞) : ℍ ⊕ OnePoint ℚ) = Sum.inr ((0 : ℚ) : OnePoint ℚ) at hgI
  rw [one_smul] at hgI
  exact OnePoint.infty_ne_coe _ (Sum.inr_injective hgI)

/-- Non-instance: the indicator of the cusp `∞` on `X(Γ)` is not holomorphic, although it pulls
back to `0` on `ℍ`: continuity at the cusps is part of the notion. -/
theorem not_isQuotientHolomorphicOn_cuspIndicator (Γ : Subgroup SL(2, ℤ)) :
    ¬ IsQuotientHolomorphicOn (fun z => (Quotient.mk _ (ofUpperHalfPlane z) : XOf Γ))
      (cuspIndicator Γ) Set.univ := by
  rintro ⟨hc, -⟩
  have h1 : Tendsto (fun z : ℍ => (Quotient.mk _ (ofUpperHalfPlane z) : XOf Γ))
      UpperHalfPlane.atImInfty (𝓝 (Quotient.mk _ (cusp ∞))) :=
    (continuous_quotient_mk'.tendsto _).comp tendsto_ofUpperHalfPlane_atImInfty
  have h2 := (hc.continuousAt Filter.univ_mem).tendsto.comp h1
  have h0 : (cuspIndicator Γ ∘ fun z : ℍ => (Quotient.mk _ (ofUpperHalfPlane z) : XOf Γ)) =
      fun _ => 0 := by
    funext z
    show Set.indicator {Quotient.mk _ (cusp ∞)} (fun _ => (1 : ℂ))
      (Quotient.mk _ (ofUpperHalfPlane z) : XOf Γ) = 0
    refine Set.indicator_of_notMem (fun hz => ?_) _
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact (Set.mem_singleton_iff.mp hz)))
    change Sum.inr ((g : SL(2, ℤ)) • (∞ : OnePoint ℚ)) = Sum.inl z at hg
    exact Sum.inr_ne_inl hg
  have h3 : cuspIndicator Γ (Quotient.mk _ (cusp ∞)) = 1 :=
    Set.indicator_of_mem (Set.mem_singleton _) _
  rw [h0, h3] at h2
  exact one_ne_zero (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- Degenerate case: constant functions are holomorphic on every subset. -/
theorem isQuotientHolomorphicOn_const {M : Type*} [TopologicalSpace M] (p : ℍ → M) (c : ℂ)
    (U : Set M) : IsQuotientHolomorphicOn p (fun _ => c) U :=
  ⟨continuousOn_const, mdifferentiableOn_const⟩

/-- The quotient map `ℍ → Y(Γ)` is holomorphic for any complex structure on `Y(Γ)`. -/
theorem YOf.mdifferentiable_mk (Γ : Subgroup SL(2, ℤ)) (S : YOf.ComplexStructure Γ) :
    letI := S.toChartedSpace
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Quotient.mk _ : ℍ → YOf Γ) :=
  mdifferentiable_of_quotientComplexStructure continuous_quotient_mk' S

/-- The map `ℍ → X(Γ)` is holomorphic for any complex structure on `X(Γ)`. -/
theorem XOf.mdifferentiable_mk (Γ : Subgroup SL(2, ℤ)) (S : XOf.ComplexStructure Γ) :
    letI := S.toChartedSpace
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => (Quotient.mk _ (ofUpperHalfPlane z) : XOf Γ)) :=
  mdifferentiable_of_quotientComplexStructure
    (continuous_quotient_mk'.comp continuous_ofUpperHalfPlane) S

/-- Non-instance: for any complex structure on `X(Γ)`, the indicator of the cusp `∞` is not
holomorphic on `X(Γ)`. -/
theorem XOf.not_mdifferentiableOn_cuspIndicator (Γ : Subgroup SL(2, ℤ))
    (S : XOf.ComplexStructure Γ) :
    letI := S.toChartedSpace
    ¬ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (cuspIndicator Γ) Set.univ := fun h =>
  not_isQuotientHolomorphicOn_cuspIndicator Γ ((S.mdifferentiableOn_iff _ isOpen_univ _).mp h)

/-- `n_P = 2` at the image of `i` in `Y(1)`. -/
theorem ellipticOrder_top_I : YOf.ellipticOrder ⊤ (Quotient.mk _ UpperHalfPlane.I) = 2 := by
  show (Subgroup.center SL(2, ℤ)).relIndex (MulAction.stabilizer SL(2, ℤ) UpperHalfPlane.I ⊓ ⊤) = 2
  rw [inf_top_eq, Subgroup.relIndex_eq_two_iff_exists_notMem_and]
  have hmem : ∀ g : SL(2, ℤ), g ∈ MulAction.stabilizer SL(2, ℤ) UpperHalfPlane.I ↔
      g ∈ ({1, -1, S, -S} : Finset SL(2, ℤ)) :=
    fun g => MulAction.mem_stabilizer_iff.trans ModularGroup.stabilizer_I
  refine ⟨S, (hmem S).mpr (by simp), S_notMem_center, fun b hb => ?_⟩
  rw [hmem] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact Or.inr (Subgroup.one_mem _)
  · exact Or.inr neg_one_mem_center
  · exact Or.inl (S_mul_S ▸ neg_one_mem_center)
  · refine Or.inl ?_
    rw [neg_mul, S_mul_S, neg_neg]
    exact Subgroup.one_mem _

/-- `n_P = 1` at the image of the non-elliptic point `2i` in `Y(1)`. -/
theorem ellipticOrder_top_twoI : YOf.ellipticOrder ⊤ (Quotient.mk _ twoI) = 1 := by
  show (Subgroup.center SL(2, ℤ)).relIndex (MulAction.stabilizer SL(2, ℤ) twoI ⊓ ⊤) = 1
  rw [Subgroup.relIndex_eq_one, inf_top_eq]
  intro g hg
  have hfdo : twoI ∈ ModularGroup.fdo := by
    show 1 < Complex.normSq (twoI : ℂ) ∧ |twoI.re| < (1 : ℝ) / 2
    constructor
    · norm_num [twoI, Complex.normSq_apply]
    · norm_num [twoI, UpperHalfPlane.re]
  have hg' : g • twoI ∈ ModularGroup.fdo := by
    rw [MulAction.mem_stabilizer_iff.mp hg]
    exact hfdo
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hfdo hg' with rfl | rfl
  · exact Subgroup.one_mem _
  · exact neg_one_mem_center

/-- Degenerate case: for `Γ ⊆ {±1}`, `Γ̄` is trivial and `n_P = 1` everywhere. -/
theorem ellipticOrder_center (P : YOf (Subgroup.center SL(2, ℤ))) :
    YOf.ellipticOrder (Subgroup.center SL(2, ℤ)) P = 1 := by
  refine Quotient.inductionOn P fun z => ?_
  show (Subgroup.center SL(2, ℤ)).relIndex
    (MulAction.stabilizer SL(2, ℤ) z ⊓ Subgroup.center SL(2, ℤ)) = 1
  exact Subgroup.relIndex_eq_one.mpr inf_le_right

/-- Degenerate level `N = 1`: one pair, `(0, 1)`, as `Γ₀(1) = Γ(1)`. -/
theorem gamma0CosetPairs_one : gamma0CosetPairs 1 = {(0, 1)} := by decide

/-- Degenerate level `N = 0` (outside the source): no pairs. -/
theorem gamma0CosetPairs_zero : gamma0CosetPairs 0 = ∅ := by decide

/-- Level `2`: the pairs are `(0, 1)`, `(1, 1)` and `(0, 2)`; the last (`d = N`) is the one
Milne's (11), as we read and formalise it, does not include. -/
theorem gamma0CosetPairs_two : gamma0CosetPairs 2 = {(0, 1), (1, 1), (0, 2)} := by decide

/-- At `N = 2` there are `(Γ(1) : Γ₀(2)) = 2 (1 + 1/2) = 3` pairs. -/
theorem card_gamma0CosetPairs_two : (gamma0CosetPairs 2).card = 3 := by decide

/-- At `N = 6` there are `(Γ(1) : Γ₀(6)) = 6 (1 + 1/2)(1 + 1/3) = 12` pairs (our formal reading of Milne's (11)
gives `8`, and that of its `c ≤ N/d` variant `11`). -/
theorem card_gamma0CosetPairs_six : (gamma0CosetPairs 6).card = 12 := by decide

/-- The lift `c'` of a pair `(c, d)` is congruent to `c` modulo `N/d` and prime to `d`. -/
theorem gamma0CosetLift_spec {N : ℕ} (p : gamma0CosetPairs N) :
    gamma0CosetLift p ≡ p.1.1 [MOD N / p.1.2] ∧ Nat.Coprime (gamma0CosetLift p) p.1.2 :=
  Nat.find_spec (p := fun x => x ≡ p.1.1 [MOD N / p.1.2] ∧ Nat.Coprime x p.1.2) _

/-- At level `6`, the pair `(0, 2)` lifts to `c' = 3`: the least `c' ≡ 0 (mod 3)` prime to `2`. -/
theorem gamma0CosetLift_six_zero_two :
    gamma0CosetLift (⟨(0, 2), by decide⟩ : gamma0CosetPairs 6) = 3 := by
  rw [gamma0CosetLift, Nat.find_eq_iff]
  decide

/-- The representative attached to `(c, d)` has bottom row `(c', d)`, `c'` the lift of `c`. -/
theorem gamma0CosetRep_bottomRow {N : ℕ} (p : gamma0CosetPairs N) :
    (gamma0CosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = gamma0CosetLift p ∧
      (gamma0CosetRep p : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.1.2 :=
  ⟨rfl, rfl⟩

/-- At level `2`, `S` lies in the coset `Γ₀(2) γ` of the representative `γ` of `(0, 2)`: the
coset of `S` (bottom row `(1, 0)`), not reached by our formal reading of Milne's (11), is covered. -/
theorem S_mul_inv_gamma0CosetRep_mem :
    S * (gamma0CosetRep (⟨(0, 2), by decide⟩ : gamma0CosetPairs 2))⁻¹ ∈ Gamma0 2 := by
  rw [Gamma0_mem]
  have h10 : ((S * (gamma0CosetRep (⟨(0, 2), by decide⟩ : gamma0CosetPairs 2))⁻¹ :
      SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 2 := by
    have h11 := (gamma0CosetRep_bottomRow (⟨(0, 2), by decide⟩ : gamma0CosetPairs 2)).2
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, h11]
  rw [h10]
  decide

instance (N : ℕ) : DecidableRel (gamma0CuspSetoid N).r := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- At level `12`, `(1, 3) ~ (2, 3)`: the modulus is `gcd(3, 4) = 1`, not `d = 3`. -/
theorem gamma0CuspSetoid_twelve :
    (gamma0CuspSetoid 12).r ⟨(1, 3), by decide⟩ ⟨(2, 3), by decide⟩ := by
  show (3 : ℕ) = 3 ∧ ((1 : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((Nat.gcd 3 (12 / 3) : ℕ) : ℤ)]
  exact ⟨rfl, by decide⟩

/-- At level `9`, `(1, 3) ≁ (2, 3)`: the modulus `gcd(3, 3) = 3` separates them. -/
theorem not_gamma0CuspSetoid_nine :
    ¬ (gamma0CuspSetoid 9).r ⟨(1, 3), by decide⟩ ⟨(2, 3), by decide⟩ := by
  show ¬ ((3 : ℕ) = 3 ∧ ((1 : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((Nat.gcd 3 (9 / 3) : ℕ) : ℤ)])
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- Degenerate level `N = 1`: one class, the single cusp of `X₀(1) = X(1)`. -/
theorem card_quotient_gamma0CuspSetoid_one :
    Fintype.card (Quotient (gamma0CuspSetoid 1)) = 1 := by decide

/-- `X₀(2)` has `φ(1) + φ(1) = 2` cusps (`0` and `∞`). -/
theorem card_quotient_gamma0CuspSetoid_two :
    Fintype.card (Quotient (gamma0CuspSetoid 2)) = 2 := by decide

/-- `X₀(4)` has `φ(1) + φ(2) + φ(1) = 3` cusps (`0`, `1/2`, `∞`). -/
theorem card_quotient_gamma0CuspSetoid_four :
    Fintype.card (Quotient (gamma0CuspSetoid 4)) = 3 := by decide

/-- `X₀(6)` has `φ(1) + φ(1) + φ(1) + φ(1) = 4` cusps. -/
theorem card_quotient_gamma0CuspSetoid_six :
    Fintype.card (Quotient (gamma0CuspSetoid 6)) = 4 := by decide

end ModularForms.ModularCurveAnalyticSanity

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
