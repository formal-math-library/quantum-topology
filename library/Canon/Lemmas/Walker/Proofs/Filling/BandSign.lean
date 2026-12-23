/-
The coefficient of a twist along a band of a marked splitting.
-/
import Canon.Casson.Morita.Proofs.Regluing.BicollarSmoothing
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.FiniteTypeFoundations.Regluing.DehnTwistBand
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Model
import Canon.Lemmas.Walker.Filling.BandCollapse
import Canon.Lemmas.Walker.Proofs.Marking.Change

/-!
# The coefficient of a twist

A twist along a band of the surface of a Heegaard splitting has a model with a coefficient `±1`.  A
disc of the band and the levels of a bicollar form a chart adapted to the splitting, and the
coefficient is read off its orientation.  A marking is carried to this disc, where the intersection
number of a map to the circle and its twist is known.  So this number, in the given marking,
determines the coefficient.

## Main results

* `ComparisonTheorems.Walker.Filling.exists_twistModel_bandTwist`: the coefficient.
-/

open Set Topology Function Module FundamentalGroup Casson.IsCassonOrientation
open FiniteTypeFoundations.Regluing
open scoped Manifold ContDiff Real

noncomputable section

namespace ComparisonTheorems.Walker.Filling

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {H₁ H₂ : Set M} {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} {c : ↥(H₁ ∩ H₂) × ℝ → M}

/-- Three-space in the coordinates of the band: twice the first angle, with a sign, and the height
and the level. -/
def bandCoord (e : ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (2 * Real.arctan (((e : ℤ) : ℝ) * v 0),
    ⟨1 / 2 + Real.arctan (v 1) / π, 2 / π * Real.arctan (v 2)⟩)

/-- The chart of the splitting given by a disc of a band and the levels of a bicollar. -/
def bandChart (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (c : ↥(H₁ ∩ H₂) × ℝ → M) (e : ℤˣ)
    (v : EuclideanSpace ℝ (Fin 3)) : M :=
  c (bandPoint b (((e : ℤ) : ℝ) * v 0) (v 1), 2 / π * Real.arctan (v 2))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The chart in the coordinates of the band. -/
theorem bandLift_comp_bandCoord (e : ℤˣ) : bandLift b c ∘ bandCoord e = bandChart b c e := by
  funext v
  simp only [comp_apply, bandCoord, bandLift, bandMap, bandChart, bandPoint, ofTan_eq_exp]

/-- The coordinates of the band keep or reverse orientation by the sign. -/
theorem preservesAt_bandCoord (e : ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) :
    let o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (bandCoord e) ∧
      (e = 1 → (Manifold.Orientation.euclidean 3).PreservesAt o (bandCoord e) v) ∧
      (e = -1 → (Manifold.Orientation.euclidean 3).PreservesAt (-o) (bandCoord e) v) := by
  intro o
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let k : Fin 3 → ℝ := ![2 * (1 / (1 + (((e : ℤ) : ℝ) * v 0) ^ 2) * ((e : ℤ) : ℝ)),
    π⁻¹ * (1 / (1 + v 1 ^ 2)), 2 / π * (1 / (1 + v 2 ^ 2))]
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
    (k 0 • p 0).prod (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((k 1 • p 1).prod (k 2 • p 2)))
  have heq : bandCoord e = fun v => (2 * Real.arctan (((e : ℤ) : ℝ) * p 0 v),
      Complex.equivRealProdCLM.symm
        (1 / 2 + Real.arctan (p 1 v) / π, 2 / π * Real.arctan (p 2 v))) := rfl
  have hD : HasFDerivAt (bandCoord e) D v := by
    rw [heq]
    refine HasFDerivAt.prodMk ?_ (Complex.equivRealProdCLM.symm.hasFDerivAt.comp v
      (HasFDerivAt.prodMk ?_ ?_))
    · convert! (((p 0).hasFDerivAt (x := v)).const_mul ((e : ℤ) : ℝ)).arctan.const_mul 2 using 1
      simp [k, p, smul_smul]
    · convert! (((p 1).hasFDerivAt (x := v)).arctan.mul_const π⁻¹).const_add (1 / 2) using 1
      simp [k, p, smul_smul]
    · convert! ((p 2).hasFDerivAt (x := v)).arctan.const_mul (2 / π) using 1
      simp [k, p, smul_smul]
  have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (bandCoord e) := by
    rw [heq, contMDiff_iff_contDiff]
    exact (contDiff_const.mul (contDiff_const.mul (p 0).contDiff).arctan).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.add
        ((p 1).contDiff.arctan.div_const π)).prodMk (contDiff_const.mul (p 2).contDiff.arctan)))
  have hdet : Manifold3.realComplexBasis.det (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (bandCoord e) v
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = k 0 * k 1 * k 2 := by
    have key : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (bandCoord e) v
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
        fun i => k i • Manifold3.realComplexBasis i := by
      funext i
      rw [mfderiv_eq_fderiv, hD.fderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      show D (EuclideanSpace.single i 1) = _
      fin_cases i <;>
        simp [D, p, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
          Manifold3.realComplexBasis_two, Complex.equivRealProdCLM_symm_apply]
    exact (congrArg Manifold3.realComplexBasis.det key).trans
      ((AlternatingMap.map_smul_univ _ _ _).trans
        (by rw [Module.Basis.det_self, Fin.prod_univ_three, smul_eq_mul, mul_one]))
  have h1 : 0 < k 1 * k 2 := by
    have := Real.pi_pos
    simp only [k, Matrix.cons_val]
    positivity
  have h0 : 0 < ((e : ℤ) : ℝ) * k 0 := by
    have : ((e : ℤ) : ℝ) * k 0 = 2 * (1 / (1 + (((e : ℤ) : ℝ) * v 0) ^ 2)) := by
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [k]
    rw [this]
    positivity
  refine ⟨hC, fun he => ?_, fun he => ?_⟩
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
      Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      Manifold3.realComplexBasis (Basis.orientation_reindex _ _).symm
      Manifold3.stdOrientationRealComplex_eq (lt_of_lt_of_eq ?_ hdet.symm)
    rw [he, Units.val_one, Int.cast_one, one_mul] at h0
    rw [mul_assoc]
    exact mul_pos h0 h1
  · refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg finrank_euclideanSpace_fin
      Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      Manifold3.realComplexBasis (Basis.orientation_reindex _ _).symm
      Manifold3.stdOrientationRealComplex_eq (lt_of_eq_of_lt hdet ?_)
    rw [he, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos] at h0
    rw [mul_assoc]
    exact mul_neg_of_neg_of_pos h0 h1

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- The chart of a disc of the band is adapted to the splitting, for one of the two signs. -/
theorem isDiscChart_bandChart (hc : IsBicollar H₁ H₂ c) (hb : IsEmbedding b)
    (hs : ∀ p ∈ (univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0) : Set (Circle × (ℝ × ℝ))),
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
        (fun q => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p) {e : ℤˣ}
    (he : e = 1 ∧ (∀ p ∈ openLift,
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
            ).PreservesAt o (bandLift b c) p) ∨
        e = -1 ∧ ∀ p ∈ openLift,
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
            ).PreservesAt (-o) (bandLift b c) p) :
    IsDiscChart o H₁ H₂ (bandChart b c e) := by
  have hπ : 0 < 2 / π := by positivity
  have hlev : ∀ v : EuclideanSpace ℝ (Fin 3), (2 / π * Real.arctan (v 2) ≤ 0 ↔ v 2 ≤ 0) ∧
      (0 ≤ 2 / π * Real.arctan (v 2) ↔ 0 ≤ v 2) := fun v =>
    ⟨not_lt.symm.trans ((not_congr ((mul_pos_iff_of_pos_left hπ).trans Real.arctan_pos)).trans
        not_lt),
      (mul_nonneg_iff_of_pos_left hπ).trans Real.arctan_nonneg⟩
  have hcont : Continuous (bandChart b c e) := by
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => Real.arctan (v 1) :=
      Real.continuous_arctan.comp (by fun_prop)
    have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => Real.arctan (v 2) :=
      Real.continuous_arctan.comp (by fun_prop)
    exact hc.isOpenEmbedding.continuous.comp ((hb.continuous.comp
      ((Circle.continuous_ofTan.comp (by fun_prop)).prodMk (continuous_projIcc.comp
        (continuous_const.add (h1.div_const π))))).prodMk (continuous_const.mul h2))
  have hinj : Injective (bandChart b c e) := fun v w h => by
    obtain ⟨h01, h2⟩ := Prod.ext_iff.1 (hc.isOpenEmbedding.injective h)
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 (hb.injective h01)
    have h1' := congrArg Subtype.val h1
    rw [coe_projIcc_arctan, coe_projIcc_arctan] at h1'
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact mul_left_cancel₀ (by exact_mod_cast e.ne_zero) (ofTan_injective h0)
    · exact Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 (add_left_cancel h1'))
    · exact Real.arctan_injective (mul_left_cancel₀ hπ.ne' h2)
  refine ⟨.of_continuous_injective_isOpenMap hcont hinj
      (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
        (F := EuclideanSpace ℝ (Fin 3)) (ι := id) rfl continuous_id injective_id
        (fun p => ⟨chartAt _ p, mem_chart_source _ p⟩)
        (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hcont hinj),
    fun v => (hc.mem_fst_iff _ _).trans (hlev v).1, fun v => (hc.mem_snd_iff _ _).trans (hlev v).2,
    fun v hv => ?_⟩
  have hmem : bandCoord e v ∈ openLift := by
    refine ⟨mem_univ _, height_mem_Ioo _, ?_, mul_neg_of_pos_of_neg hπ (Real.arctan_lt_zero.2 hv)⟩
    have h := (height_mem_Ioo (v 2)).1
    change -1 < 2 / π * Real.arctan (v 2)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  obtain ⟨hC, h1, h2⟩ := preservesAt_bandCoord e v
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (bandLift b c) (bandCoord e v) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorph_circleExp _)
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _)).comp (K := 𝓡 3) (P := M)
      (g := bandMap b c) (isLocalDiffeomorphAt_bandMap hs ⟨mem_univ _, hmem.2⟩)
  rw [← bandLift_comp_bandCoord]
  refine ⟨hL.contMDiffAt.comp v hC.contMDiffAt, ?_⟩
  have hd := hC.mdifferentiableAt (x := v) (by simp)
  rcases he with ⟨he, h⟩ | ⟨he, h⟩
  · exact (h _ hmem).comp (h1 he) (hL.mdifferentiableAt (by simp)) hd
  · exact (h _ hmem).of_neg_right.comp (h2 he) (hL.mdifferentiableAt (by simp)) hd

/-- The turns along a loop do not change when the loop is carried along a path. -/
theorem turns_mulEquivOfPath {X : Type*} [TopologicalSpace X] (r : C(X, Circle)) {x y : X}
    (τ : Path x y) (z : FundamentalGroup X x) :
    turns r y (Additive.ofMul (fundamentalGroupMulEquivOfPath τ z)) =
      turns r x (Additive.ofMul z) :=
  congrArg (fun n : Multiplicative ℤ => (n.toAdd : ℝ))
    ((congrArg (Circle.fundamentalGroupEquiv (r y)) (Canon.map_equivOfPath r τ z)).trans
      (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _))

/-- **The coefficient of a twist along a band.**  In a marking of the splitting, let a map of the
surface to the circle and its twist along an embedded band have the intersection number `1` or `-1`.
Then the twist model of the band has the opposite coefficient. -/
theorem exists_twistModel_bandTwist {g : ℕ} (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) {x₀ : M}
    {hx₀ : x₀ ∈ H₁ ∩ H₂} {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}
    {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
    {a : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
    {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ a x₁ x₂) (hb : IsEmbedding b) (k : ℤˣ) :
    ∃ D : TwistModel o H₁ H₂ (bandTwist b k), ∀ (A A' : C(↥(H₁ ∩ H₂), Circle)) (u : ℤˣ),
      (∀ x, A' x = A (bandTwist b k x)) →
      intersectionForm (evenTerms a) (oddTerms a)
        (turns (A.comp ⟨inclusion sdiff_subset, continuous_inclusion _⟩) ⟨x₀, hψ⟩)
        (turns (A'.comp ⟨inclusion sdiff_subset, continuous_inclusion _⟩) ⟨x₀, hψ⟩) = (u : ℤ) →
      D.q = -u := by
  have := hs.compactSpace
  obtain ⟨c₀, hc₀⟩ := exists_isBicollar (isTwoSidedSplitting hs)
  obtain ⟨c, hc, hsm⟩ := exists_isBicollar_smooth_band hc₀ hb
  obtain ⟨D, -, hq, -⟩ := exists_twistModel o hc (isTwistBand_bandTwist hs hb k) hsm
  refine ⟨D, fun A A' u hA hu => ?_⟩
  obtain ⟨e, he, hDq⟩ : ∃ e : ℤˣ, IsDiscChart o H₁ H₂ (bandChart b c e) ∧ D.q = -(k * e) := by
    rcases hq with ⟨h, hq⟩ | ⟨h, hq⟩
    · exact ⟨1, isDiscChart_bandChart hc hb hsm (Or.inl ⟨rfl, h⟩), by simp [hq]⟩
    · exact ⟨-1, isDiscChart_bandChart hc hb hsm (Or.inr ⟨rfl, h⟩), by simp [hq]⟩
  -- the marking is carried to the disc of the band
  obtain ⟨ℓ', hℓ'⟩ := Casson.exists_loop_eq_boundaryLoop he
  obtain ⟨τ, Θ, hΘ, hΘ'⟩ := exists_mulEquiv_puncturedSurface hs hm.1 he hψ (ℓ' 1).2 hm.2.1 hℓ'
  let i : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  let j : C(↥(puncturedSurface H₁ H₂ (bandChart b c e)), ↥(H₁ ∩ H₂)) :=
    ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  have hturn : ∀ (r : C(↥(H₁ ∩ H₂), Circle)) w, turns (r.comp j) (ℓ' 1) (Additive.ofMul (Θ w)) =
      turns (r.comp i) ⟨x₀, hψ⟩ (Additive.ofMul w) := fun r w => by
    rw [turns_comp, turns_comp]
    exact (congrArg (fun z => turns r _ (Additive.ofMul z)) (hΘ w)).trans
      (turns_mulEquivOfPath r τ _)
  have hpt : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 →
      bandChart b c e v = bandPoint b (((e : ℤ) : ℝ) * v 0) (v 1) := fun v hv => by
    rw [bandChart, hv, Real.arctan_zero, mul_zero, hc.apply_zero]
  have hee : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self e
  have hcomp : IsCompact (H₁ ∩ H₂) := hs.isCompact_fst.inter_right hs.isClosed_snd
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hcomp
  have key := intersectionForm_turns_comp_twist (k := k) hb (isOpen_image_openBand hs hb)
    (T := ⟨bandTwist b k, continuous_bandTwist hs hb k⟩)
    (fun p => hb.injective.extend_apply _ _ p) (fun x hx => extend_apply' _ _ _ hx) (e := e) j
    (ℓ := ℓ') (x := ℓ' 1) (c := a.map Θ) ?_ ?_ ?_ A (u := u) ?_
  · rw [hDq, ← key]
  · intro q x y hq
    by_contra! hlt
    refine q.2.2 ⟨!₂[((e : ℤ) : ℝ) * x, y, 0], ⟨by simp, ?_⟩, ?_⟩
    · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
      simpa [Fin.sum_univ_three, mul_pow, sq ((e : ℤ) : ℝ), hee] using hlt
    · rw [hpt _ (by simp)]
      refine (congrArg Subtype.val ?_).trans (congrArg Subtype.val hq).symm
      simp [← mul_assoc, hee]
  · intro z
    refine Subtype.ext ((hℓ' z).trans ((hpt _ (by simp)).trans ?_))
    simp
  · rw [commutatorWord_map]
    exact hΘ' _ hm.representsLoop_commutatorWord
  · have hA' : A.comp ⟨bandTwist b k, continuous_bandTwist hs hb k⟩ = A' :=
      ContinuousMap.ext fun x => (hA x).symm
    rw [hA', ← hu]
    simp only [intersectionForm, evenTerms, oddTerms, FreeGroupBasis.map_apply, hturn]
    rfl

end ComparisonTheorems.Walker.Filling

end
