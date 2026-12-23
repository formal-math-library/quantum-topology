import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Basic
import Canon.NumberTheory.Automorphic.AdelicQuotient.Sanity
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open CategoryTheory MeasureTheory NumberField AlgebraicGroup AutomorphicForm AdelicQuotient.Sanity
open scoped TensorProduct NumberField.AdeleRing

noncomputable section

namespace RelativeTraceFormula.Basic.Sanity

/-- The trivial morphism `H ⟶ G`, `h ↦ 1`. -/
def oneHom {F : Type} [Field F] (H G : CommAlgCat.{0} F ⥤ GrpCat.{0}) : H ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp

/-- `u = 1 ⊗ 2 ∈ A_{𝔾_m} ≤ (ℚ ⊗_ℚ ℝ)ˣ`. -/
def u : (ℚ ⊗[ℚ] ℝ)ˣ := unitsCocharacter.app (.of ℚ ℝ) (Units.mk0 (2 : ℝ) two_ne_zero)

theorem u_mem : u ∈ splitComponent (F := ℚ) unitsFunctor :=
  tmul_pos_mem_splitComponent _ (by norm_num [Units.val_mk0])

theorem u_ne_one : u ≠ 1 := by
  intro h
  have h1 : Algebra.TensorProduct.lid ℚ ℝ (u : ℚ ⊗[ℚ] ℝ) =
      Algebra.TensorProduct.lid ℚ ℝ ((1 : (ℚ ⊗[ℚ] ℝ)ˣ) : ℚ ⊗[ℚ] ℝ) := by rw [h]
  have h2 : Algebra.TensorProduct.lid ℚ ℝ (u : ℚ ⊗[ℚ] ℝ) = 2 := by
    show Algebra.TensorProduct.lid ℚ ℝ ((1 : ℚ) ⊗ₜ[ℚ] (2 : ℝ)) = 2
    simp
  rw [h2, Units.val_one, map_one] at h1
  norm_num at h1

/-- `-1 ∉ A_{𝔾_m, 𝔾_m}` for the trivial pair `(1, 1)`: `A_{G,H} ≤ A_H = ℝ_{>0}`, although
`ι(-1) = (1, 1) ∈ A_G × A_G`.
Catalogue: nt-con-the-group-a-g-h. -/
theorem neg_one_not_mem_relSplitComponent :
    (-1 : (ℚ ⊗[ℚ] ℝ)ˣ) ∉
      relSplitComponent (oneHom unitsFunctor unitsFunctor) (oneHom unitsFunctor unitsFunctor) :=
  fun h => neg_one_not_mem_splitComponent (Subgroup.mem_inf.mp h).1

/-- `ι_l(a), ι_r(a) ∈ A_G` for every `a ∈ A_{G,H}`.
Catalogue: nt-con-the-group-a-g-h. -/
theorem relSplitComponent_pair_mem {F : Type} [Field F] [NumberField F]
    {G H : CommAlgCat.{0} F ⥤ GrpCat.{0}} (ιₗ ιᵣ : H ⟶ G) {a : H.obj (.of F (F ⊗[ℚ] ℝ))}
    (ha : a ∈ relSplitComponent ιₗ ιᵣ) :
    (ιₗ.app _).hom a ∈ splitComponent G ∧ (ιᵣ.app _).hom a ∈ splitComponent G :=
  Subgroup.mem_prod.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp ha).2)

/-- `A ≤ A_{G,H}` for every pair `(ι_l, ι_r)`.
Catalogue: nt-con-the-group-a. -/
theorem diagSplitComponent_le_relSplitComponent {F : Type} [Field F] [NumberField F]
    {G H : CommAlgCat.{0} F ⥤ GrpCat.{0}} (ιₗ ιᵣ : H ⟶ G) :
    diagSplitComponent ιₗ ιᵣ ≤ relSplitComponent ιₗ ιᵣ := by
  intro a ha
  obtain ⟨hA, hD⟩ := Subgroup.mem_inf.mp ha
  obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hD)
  refine Subgroup.mem_inf.mpr ⟨hA, Subgroup.mem_comap.mpr ?_⟩
  rw [← hga]
  exact Subgroup.mem_prod.mpr ⟨hg, hg⟩

/-- For `(ι_l, ι_r) = (𝟙, 1)` on `𝔾_m`: `1 ⊗ 2 ∈ A_{G,H}` but `1 ⊗ 2 ∉ A`, since
`(1 ⊗ 2, 1) ∉ Δ(A_G)`.
Catalogue: nt-con-the-group-a. -/
theorem u_mem_relSplitComponent_not_mem_diagSplitComponent :
    u ∈ relSplitComponent (𝟙 unitsFunctor) (oneHom unitsFunctor unitsFunctor) ∧
      u ∉ diagSplitComponent (𝟙 unitsFunctor) (oneHom unitsFunctor unitsFunctor) := by
  refine ⟨Subgroup.mem_inf.mpr ⟨u_mem, Subgroup.mem_comap.mpr
    (Subgroup.mem_prod.mpr ⟨u_mem, (splitComponent _).one_mem⟩)⟩, fun h => ?_⟩
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp h).2)
  have h1 : g = u := congrArg Prod.fst hg
  have h2 : g = 1 := congrArg Prod.snd hg
  exact u_ne_one (h1.symm.trans h2)

/-- Group case `(𝟙, 𝟙)` on `𝔾_m`: `1 ⊗ 2 ∈ A`, since `(1 ⊗ 2, 1 ⊗ 2) ∈ Δ(A_G)`; so `A` is not
trivial.
Catalogue: nt-con-the-group-a. -/
theorem u_mem_diagSplitComponent_groupCase :
    u ∈ diagSplitComponent (𝟙 unitsFunctor) (𝟙 unitsFunctor) :=
  Subgroup.mem_inf.mpr ⟨u_mem, Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨u, u_mem, rfl⟩)⟩

/-- Group case `(𝟙, 𝟙)`: `a_l⁻¹ a_r = 1`, so the image of any `S` in `G` is trivial.
Catalogue: nt-con-the-group-a. -/
theorem diffSubgroup_groupCase {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}}
    (R : CommAlgCat.{0} F) (S : Subgroup (G.obj R)) :
    (pairHom (𝟙 G) (𝟙 G) R).diffSubgroup S = ⊥ := by
  refine Subgroup.closure_eq_bot_iff.mpr ?_
  rintro _ ⟨a, -, rfl⟩
  show (pairHom (𝟙 G) (𝟙 G) R a).1⁻¹ * (pairHom (𝟙 G) (𝟙 G) R a).2 = 1
  exact inv_mul_cancel _

/-- `A` lies in the kernel of `(a_l, a_r) ↦ a_l⁻¹ a_r`: the image of `A` in `A_G` is trivial.
Catalogue: nt-con-the-group-a. -/
theorem diffSubgroup_diagSplitComponent {F : Type} [Field F] [NumberField F]
    {G H : CommAlgCat.{0} F ⥤ GrpCat.{0}} (ιₗ ιᵣ : H ⟶ G) :
    (pairHom ιₗ ιᵣ _).diffSubgroup (diagSplitComponent ιₗ ιᵣ) = ⊥ := by
  refine Subgroup.closure_eq_bot_iff.mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp ha).2)
  show (pairHom ιₗ ιᵣ _ a).1⁻¹ * (pairHom ιₗ ιᵣ _ a).2 = 1
  rw [← hg]
  exact inv_mul_cancel g

/-- For `(𝟙, 1)` on `𝔾_m` the image of `A_{G,H}` in `A_G` is not trivial: it contains
`(1 ⊗ 2)⁻¹ = u⁻¹ · 1`.
Catalogue: nt-con-the-group-a. -/
theorem inv_u_mem_diffSubgroup :
    u⁻¹ ∈ (pairHom (𝟙 unitsFunctor) (oneHom unitsFunctor unitsFunctor) _).diffSubgroup
      (relSplitComponent (𝟙 unitsFunctor) (oneHom unitsFunctor unitsFunctor)) :=
  Subgroup.subset_closure ⟨u, u_mem_relSplitComponent_not_mem_diagSplitComponent.1, mul_one _⟩

section Orbital

variable {F : Type} [Field F] [NumberField F] {G H : CommAlgCat.{0} F ⥤ GrpCat.{0}}

/-- `RO^χ_γ(f)` only sees `f` on the orbit `O(γ)(𝔸_F)`: it vanishes if `f` does there.
Catalogue: nt-con-relative-orbital-integral. -/
theorem globalRelOrbitalIntegral_eq_zero (ιₗ ιᵣ : H ⟶ G) [TopologicalSpace (H.obj (.of F 𝔸[F]))]
    [MeasurableSpace (H.obj (.of F 𝔸[F]))] [BorelSpace (H.obj (.of F 𝔸[F]))]
    (χ : H.obj (.of F 𝔸[F]) →* ℂˣ) (γ : G.obj (.of F F))
    (μ : QuotientHaarData _ (relStabilizer ιₗ ιᵣ γ (CommAlgCat.ofHom (Algebra.ofId F 𝔸[F]))))
    (f : G.obj (.of F 𝔸[F]) → ℂ)
    (hf : ∀ g ∈ relOrbit ιₗ ιᵣ γ (CommAlgCat.ofHom (Algebra.ofId F 𝔸[F])), f g = 0) :
    globalRelOrbitalIntegral ιₗ ιᵣ χ γ μ f = 0 := by
  let _inst := (pairHom ιₗ ιᵣ (.of F 𝔸[F])).twistedMulAction
  calc globalRelOrbitalIntegral ιₗ ιᵣ χ γ μ f = ∫ _, (0 : ℂ) ∂μ.quot :=
        integral_congr_ae (Filter.Eventually.of_forall fun q =>
          mul_eq_zero_of_right _ (hf _ (MulAction.mem_orbit _ _)))
    _ = 0 := by simp

/-- Translation pair `(𝟙, 1)`: `RO^χ_γ(f) = ∫ χ(h) f(h⁻¹ γ)`, the integrand being
`f(ι_l(h)⁻¹ γ ι_r(h))` (not `f(ι_r(h)⁻¹ γ ι_l(h)) = f(γ h)`).
Catalogue: nt-con-relative-orbital-integral. -/
theorem globalRelOrbitalIntegral_translation [TopologicalSpace (G.obj (.of F 𝔸[F]))]
    [MeasurableSpace (G.obj (.of F 𝔸[F]))] [BorelSpace (G.obj (.of F 𝔸[F]))]
    (χ : G.obj (.of F 𝔸[F]) →* ℂˣ) (γ : G.obj (.of F F))
    (μ : QuotientHaarData _ (relStabilizer (𝟙 G) (oneHom G G) γ
      (CommAlgCat.ofHom (Algebra.ofId F 𝔸[F]))))
    (f : G.obj (.of F 𝔸[F]) → ℂ) :
    globalRelOrbitalIntegral (𝟙 G) (oneHom G G) χ γ μ f = ∫ q, (χ q.out : ℂ) *
      f (q.out⁻¹ * (G.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸[F]))).hom γ) ∂μ.quot := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change (χ q.out : ℂ) * f ((NatTrans.app (𝟙 G) _).hom q.out⁻¹ *
    (G.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸[F]))).hom γ *
      (((oneHom G G).app _).hom q.out⁻¹)⁻¹) = _
  simp [oneHom]

end Orbital

/-- `ℤˣ` with the discrete σ-algebra (`Units.instMeasurableSpace` is the comap from `ℤ`). -/
instance : DiscreteMeasurableSpace ℤˣ :=
  ⟨fun s => MeasurableSpace.measurableSet_comap.mpr
    ⟨Units.val '' s, MeasurableSet.of_discrete, Units.val_injective.preimage_image s⟩⟩

theorem out_mk_right {X : Type*} [Group X] {S : Subgroup X} (hS : S = ⊥) (x : X) :
    (Quotient.mk (QuotientGroup.rightRel S) x).out = x := by
  subst hS
  have := Quotient.mk_out (s := QuotientGroup.rightRel (⊥ : Subgroup X)) x
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_bot, mul_inv_eq_one] at this
  exact this.symm

theorem out_mk_left {X : Type*} [Group X] {K : Subgroup X} (hK : K = ⊥) (x : X) :
    Quotient.out (QuotientGroup.mk x : X ⧸ K) = x := by
  subst hK
  have := Quotient.mk_out (s := QuotientGroup.leftRel (⊥ : Subgroup X)) x
  rw [QuotientGroup.leftRel_apply, Subgroup.mem_bot, inv_mul_eq_one] at this
  exact this

theorem integral_count_right {X : Type*} [Group X] [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {S : Subgroup X} (hS : S = ⊥)
    (Φ : Quotient (QuotientGroup.rightRel S) → ℂ) :
    ∫ q, Φ q ∂Measure.count = ∑ x, Φ (Quotient.mk _ x) := by
  let e : X ≃ Quotient (QuotientGroup.rightRel S) :=
    ⟨Quotient.mk _, Quotient.out, out_mk_right hS, Quotient.out_eq⟩
  have := Fintype.ofEquiv X e
  rw [integral_count]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem integral_count_left {X : Type*} [Group X] [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {K : Subgroup X} (hK : K = ⊥) (Φ : X ⧸ K → ℂ) :
    ∫ q, Φ q ∂Measure.count = ∑ x, Φ (QuotientGroup.mk x) := by
  let e : X ≃ X ⧸ K := ⟨QuotientGroup.mk, Quotient.out, out_mk_left hK, Quotient.out_eq⟩
  have := Fintype.ofEquiv X e
  rw [integral_count]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

/-- The sign character `ℤˣ → ℂˣ`. -/
def sgn : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

theorem sum_sgn : ∑ x : ℤˣ, (sgn x : ℂ) = 0 := by
  rw [Fintype.sum_eq_add 1 (-1) (by decide)
    fun x hx => ((Int.units_eq_one_or x).elim hx.1 hx.2).elim]
  simp [sgn]

theorem sum_units_int (φ : ℤˣ → ℂ) : ∑ x : ℤˣ, φ x = φ 1 + φ (-1) :=
  Fintype.sum_eq_add 1 (-1) (by decide) fun x hx => ((Int.units_eq_one_or x).elim hx.1 hx.2).elim

/-- On `A_G = ℤˣ` with `B = A_{G,H}/A` trivial the complement is `C = A_G`, and
`f^1(x) = Σ_{a ∈ A_G} f(a x) = f(x) + f(-x)`.
Catalogue: nt-con-truncation-f-1-x. -/
theorem relativeTruncation_top (f : ℤˣ → ℂ) (x : ℤˣ) :
    relativeTruncation ⊤ Measure.count f x = f x + f (-x) := by
  classical
  rw [relativeTruncation, integral_count,
    Fintype.sum_equiv Subgroup.topEquiv.toEquiv (fun a : (⊤ : Subgroup ℤˣ) => f (↑a * x))
      (fun a => f (a * x)) fun _ => rfl,
    sum_units_int]
  simp

/-- `A_G = B = ℤˣ` (`B` nontrivial): every complement `C` of `B` in `A_G` is trivial, and
`f^1 = f`, with no choice of representatives.
Catalogue: nt-con-truncation-f-1-x. -/
theorem relativeTruncation_of_isComplement'_top (C : Subgroup ℤˣ)
    (hC : Subgroup.IsComplement' ⊤ C) (f : ℤˣ → ℂ) :
    relativeTruncation C Measure.count f = f := by
  obtain rfl := Subgroup.isComplement'_top_left.mp hC
  funext x
  have h1 : ((default : (⊥ : Subgroup ℤˣ)) : ℤˣ) = 1 :=
    Subgroup.mem_bot.mp (default : (⊥ : Subgroup ℤˣ)).2
  rw [relativeTruncation, integral_count]
  simp [h1]

/-- `f^1` is left `C`-invariant, `f^1(c x) = f^1(x)` for `c ∈ C`, when `dc` is invariant.
Catalogue: nt-con-truncation-f-1-x. -/
theorem relativeTruncation_mul_left {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (C : Subgroup G) (μC : Measure C) [μC.IsMulRightInvariant] (f : G → ℂ) (c : C) (x : G) :
    relativeTruncation C μC f (c * x) = relativeTruncation C μC f x := by
  have : MeasurableMul C :=
    ⟨fun a => ((measurable_const_mul (a : G)).comp measurable_subtype_coe).subtype_mk,
      fun a => ((measurable_mul_const (a : G)).comp measurable_subtype_coe).subtype_mk⟩
  have h := integral_mul_right_eq_self (μ := μC) (fun a : C => f (↑a * x)) c
  simpa only [relativeTruncation, Subgroup.coe_mul, mul_assoc] using h

theorem bot_sup_comap_id : (⊥ : Subgroup ℤˣ) ⊔ (⊥ : Subgroup ℤˣ).comap (MonoidHom.id ℤˣ) = ⊥ := by
  rw [bot_sup_eq]
  exact eq_bot_iff.mpr fun x hx => Subgroup.mem_comap.mp hx

/-- `P_sgn(1) = 0` on `ℤˣ` (`ι = id`, `H(F) = A_G = 1`, counting measure).
Catalogue: nt-con-period-integral. -/
theorem periodIntegral_sgn_one :
    periodIntegral (MonoidHom.id ℤˣ) ⊥ ⊥ Measure.count sgn (fun _ => 1) = 0 := by
  rw [periodIntegral, integral_count_right bot_sup_comap_id]
  simp only [out_mk_right bot_sup_comap_id, one_mul]
  exact sum_sgn

/-- `P_1(1) = 2 = vol(ℤˣ)` on `ℤˣ` for the trivial character.
Catalogue: nt-con-period-integral. -/
theorem periodIntegral_one_one :
    periodIntegral (MonoidHom.id ℤˣ) ⊥ ⊥ Measure.count 1 (fun _ => 1) = 2 := by
  rw [periodIntegral, integral_count_right bot_sup_comap_id]
  simp

/-- The diagonal `ℤˣ → ℤˣ × ℤˣ` (the group case). -/
abbrev diagZ : ℤˣ →* ℤˣ × ℤˣ := (MonoidHom.id ℤˣ).prod (MonoidHom.id ℤˣ)

theorem bot_sup_comap_diag :
    (⊥ : Subgroup ℤˣ) ⊔ ((⊥ : Subgroup ℤˣ).prod ⊥).comap diagZ = ⊥ := by
  rw [bot_sup_eq]
  exact eq_bot_iff.mpr fun x hx => (Subgroup.mem_prod.mp (Subgroup.mem_comap.mp hx)).1

/-- Group case, `χ = sgn`, `π = 1`: `rtr(π(f)) = Σ_h sgn(h) tr π(f) = 0` for every `f`.
Catalogue: nt-con-relative-trace-2. -/
theorem relativeTrace_sgn (f : Quotient (QuotientGroup.rightRel (⊥ : Subgroup ℤˣ)) → ℂ) :
    relativeTrace diagZ ⊥ ⊥ Measure.count sgn Measure.count f (fun (_ : Unit) _ => 1) = 0 := by
  rw [relativeTrace, periodIntegral, integral_count_right bot_sup_comap_diag]
  simp only [out_mk_right bot_sup_comap_diag, spectralKernel, quotientConvolution, tsum_fintype,
    Finset.univ_unique, Finset.sum_singleton, map_one, mul_one]
  rw [← Finset.mul_sum, sum_sgn, mul_zero]

/-- Group case, `χ = 1`, `π = 1`, `f = 1`: `rtr(π(f)) = vol · tr π(f) = 2 · 2`.
Catalogue: nt-con-relative-trace-2. -/
theorem relativeTrace_one :
    relativeTrace diagZ ⊥ ⊥ Measure.count 1 Measure.count (fun _ => 1)
      (fun (_ : Unit) _ => 1) = 4 := by
  rw [relativeTrace, periodIntegral, integral_count_right bot_sup_comap_diag]
  simp only [out_mk_right bot_sup_comap_diag, spectralKernel, quotientConvolution, tsum_fintype,
    Finset.univ_unique, Finset.sum_singleton, map_one, mul_one,
    integral_count_right (rfl : (⊥ : Subgroup ℤˣ) = ⊥)]
  simp
  norm_num

theorem diffSubgroup_diagZ (S : Subgroup ℤˣ) : (diagZ.diffSubgroup S).subgroupOf ⊤ = ⊥ := by
  have h : diagZ.diffSubgroup S = ⊥ := by
    refine Subgroup.closure_eq_bot_iff.mpr ?_
    rintro _ ⟨a, -, rfl⟩
    exact inv_mul_cancel a
  rw [h, Subgroup.bot_subgroupOf]

/-- Group case `H = Δ(ℤˣ)`, `A_G = ℤˣ`, `A_{G,H} = Δ(A_G)`, `χ = 1`, `π = 1`, `f = 1`: `B` is
trivial, so `C = A_G`, `C \ G` is a point and `rtr(π(f^0)) = f^1(1) = f(1) + f(-1) = 2`.
Catalogue: nt-con-relative-trace. -/
theorem relativeTraceTruncated_groupCase :
    relativeTraceTruncated diagZ ⊥ ⊤ (Measure.dirac (Quotient.mk _ 1)) 1 ⊤ Measure.count
      (Measure.dirac (Quotient.mk _ 1)) (fun _ => 1) (fun (_ : Unit) _ => 1) = 2 := by
  rw [relativeTraceTruncated, integral_dirac]
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, map_one, mul_one,
    quotientConvolution, integral_dirac, relativeTruncation_top]
  norm_num

/-- Test (Remark 12.27): in the group case with `χ = 1`, `π × π^∨` is `(G, 1)`-distinguished.
Catalogue: nt-def-distinguished-representation-3. -/
theorem isRelTraceDistinguished_groupCase :
    IsRelTraceDistinguished diagZ ⊥ ⊤ (Measure.dirac (Quotient.mk _ 1)) 1 ⊤ Measure.count
      (Measure.dirac (Quotient.mk _ 1)) Set.univ (fun (_ : Unit) _ => 1) :=
  ⟨fun _ => 1, trivial, by rw [relativeTraceTruncated_groupCase]; norm_num⟩

/-- For `H = Δ(ℤˣ)`, `A_{G,H} = 1`, `χ = sgn` and `π = 1`: `rtr(π(f^0)) = Σ_h sgn(h) · C_f = 0`
for every `f`.
Catalogue: nt-con-relative-trace. -/
theorem relativeTraceTruncated_sgn (f : ℤˣ → ℂ) :
    relativeTraceTruncated diagZ ⊥ ⊥ Measure.count sgn ⊤ Measure.count
      (Measure.dirac (Quotient.mk _ 1)) f (fun (_ : Unit) _ => 1) = 0 := by
  have hS : (⊥ : Subgroup ℤˣ) ⊔ ⊥ = ⊥ := bot_sup_eq _
  rw [relativeTraceTruncated, integral_count_right hS]
  simp only [out_mk_right hS, tsum_fintype, Finset.univ_unique, Finset.sum_singleton, map_one,
    mul_one, quotientConvolution]
  rw [← Finset.sum_mul, sum_sgn, zero_mul]

/-- Non-instance: for `H = Δ(ℤˣ)`, `A_{G,H} = 1` and `χ = sgn`, `rtr(π(f^0)) = 0` for every `f`,
so `1 × 1^∨` is not `(H, sgn)`-distinguished.
Catalogue: nt-def-distinguished-representation-3. -/
theorem not_isRelTraceDistinguished_sgn :
    ¬ IsRelTraceDistinguished diagZ ⊥ ⊥ Measure.count sgn ⊤ Measure.count
      (Measure.dirac (Quotient.mk _ 1)) Set.univ (fun (_ : Unit) _ => 1) :=
  fun ⟨f, _, hf⟩ => hf (relativeTraceTruncated_sgn f)

/-- `Multiplicative ℤ` with the discrete σ-algebra. -/
local instance : MeasurableSpace (Multiplicative ℤ) := ⊤

local instance : DiscreteMeasurableSpace (Multiplicative ℤ) := ⟨fun _ => trivial⟩

/-- The diagonal `ℤ → ℤ × ℤ` (the group case, `A_G = G = ℤ`). -/
abbrev diagMZ : Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ :=
  (MonoidHom.id _).prod (MonoidHom.id _)

/-- The indicator of `1 ∈ Multiplicative ℤ`. -/
def indOne : Multiplicative ℤ → ℂ := fun g => if g = 1 then 1 else 0

/-- On `A_G = C = ℤ` with counting measure, `f^1(x) = Σ_{c ∈ ℤ} 𝟙_1(c x) = 1`.
Catalogue: nt-con-truncation-f-1-x. -/
theorem relativeTruncation_top_indOne (x : Multiplicative ℤ) :
    relativeTruncation ⊤ Measure.count indOne x = 1 := by
  have h : (fun c : (⊤ : Subgroup (Multiplicative ℤ)) => indOne (↑c * x)) =
      Set.indicator {⟨x⁻¹, trivial⟩} fun _ => (1 : ℂ) := by
    funext c
    simp only [indOne, Set.indicator, Set.mem_singleton_iff, Subtype.ext_iff,
      mul_eq_one_iff_eq_inv]
  rw [relativeTruncation, h, integral_indicator_const _ (MeasurableSet.singleton _)]
  simp

/-- Group case at the infinite `A_G = G = ℤ`: `H = Δ(G)`, `A_{G,H} = Δ(A_G)`, `B = 1`, `C = A_G`
with counting measure, `χ = 1`, `π = 1`, `f = 𝟙_1`: `rtr(π(f^0)) = f^1(1) = 1 ≠ 0` (a
convolution over all of `G` against counting measure would not converge).
Catalogue: nt-con-relative-trace. -/
theorem relativeTraceTruncated_groupCase_int :
    relativeTraceTruncated diagMZ ⊥ ⊤ (Measure.dirac (Quotient.mk _ 1)) 1 ⊤ Measure.count
      (Measure.dirac (Quotient.mk _ 1)) indOne (fun (_ : Unit) _ => 1) = 1 := by
  rw [relativeTraceTruncated, integral_dirac]
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, map_one, mul_one,
    quotientConvolution, integral_dirac, relativeTruncation_top_indOne]
  simp

/-- Test (Remark 12.27) at the infinite `A_G = G = ℤ`: in the group case with `χ = 1`,
`π × π^∨` is `(G, 1)`-distinguished.
Catalogue: nt-def-distinguished-representation-3. -/
theorem isRelTraceDistinguished_groupCase_int :
    IsRelTraceDistinguished diagMZ ⊥ ⊤ (Measure.dirac (Quotient.mk _ 1)) 1 ⊤ Measure.count
      (Measure.dirac (Quotient.mk _ 1)) Set.univ (fun (_ : Unit) _ => 1) :=
  ⟨indOne, trivial, by rw [relativeTraceTruncated_groupCase_int]; exact one_ne_zero⟩

/-- The trivial representation on `ℂ` is `(H, 1)`-distinguished (`λ = id`).
Catalogue: nt-def-distinguished-representation. -/
theorem isDistinguished_trivial {G H : Type*} [Group G] [Group H] (ι : H →* G) :
    (Representation.trivial ℂ G ℂ).IsDistinguished ι 1 :=
  ⟨LinearMap.id, fun h => one_ne_zero (LinearMap.congr_fun h 1), fun h v => by
    simp⟩

/-- The zero representation is never distinguished: the functional must be nonzero.
Catalogue: nt-def-distinguished-representation. -/
theorem not_isDistinguished_zero {G H : Type*} [Group G] [Group H] (ι : H →* G)
    (χ : H →* ℂˣ) : ¬ (Representation.trivial ℂ G PUnit).IsDistinguished ι χ := by
  rintro ⟨l, hl, -⟩
  exact hl (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply])

/-- `ℂˣ` acting on `ℂ` by `g · v = g⁻¹ v`. -/
def invScalar : Representation ℂ ℂˣ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp invMonoidHom)

/-- `g ↦ g⁻¹` on `ℂ` is `(ℂˣ, id)`-distinguished: `λ(g⁻¹ v) = χ(g)⁻¹ λ(v)` for `λ = id`,
`χ = id` (and not `χ(g) λ(v)`).
Catalogue: nt-def-distinguished-representation. -/
theorem isDistinguished_invScalar :
    invScalar.IsDistinguished (MonoidHom.id ℂˣ) (MonoidHom.id ℂˣ) :=
  ⟨LinearMap.id, fun h => one_ne_zero (LinearMap.congr_fun h 1), fun h v => by
    simp [invScalar, Module.algebraMap_end_apply]⟩

end RelativeTraceFormula.Basic.Sanity
