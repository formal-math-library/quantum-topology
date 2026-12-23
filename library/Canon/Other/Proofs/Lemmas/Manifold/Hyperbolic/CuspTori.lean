import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TruncatedQuotient
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The boundary tori of the truncated quotient

The stabiliser of each cusp is the group of translations by `10 ℤ[i]`, so each boundary component
of the truncated quotient is a torus.
-/

noncomputable section

open Set Topology Real
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.Gaussian

variable (Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) [IsTorusCuspGroup Δ]

/-- The point of height three over `10 (s + u i)`. -/
def horospherePoint (v : ℝ × ℝ) : UpperHalfSpace3 :=
  ⟨10 * ((v.1 : ℂ) + v.2 * Complex.I), 3, three_pos⟩

theorem smul_inv_smul_horospherePoint (g : SL(2, GaussianInt)) (v : ℝ × ℝ) :
    (toSL g • (toSL g)⁻¹ • horospherePoint v).height = 3 := by
  rw [smul_inv_smul]
  rfl

/-- The boundary torus of the cusp `g`, on the plane of its lifts. -/
def torusLift (g : SL(2, GaussianInt)) (v : ℝ × ℝ) : TruncatedQuotient Δ :=
  ⟨proj Δ ((toSL g)⁻¹ • horospherePoint v), mem_image_of_mem _
    ((mem_truncatedSet_iff (g := g) (by rw [smul_inv_smul_horospherePoint]; norm_num)).2
      (smul_inv_smul_horospherePoint g v).le)⟩

omit [IsTorusCuspGroup Δ] in
theorem continuous_torusLift (g : SL(2, GaussianInt)) : Continuous (torusLift Δ g) :=
  ((continuous_proj Δ).comp ((continuous_const_smul _).comp
    (continuous_mk (by fun_prop) continuous_const _))).subtype_mk _

theorem horospherePoint_add (v : ℝ × ℝ) (m n : ℤ) :
    horospherePoint (v + ((m : ℝ), (n : ℝ))) =
      toSL (translation₁₀ m n) • horospherePoint v := by
  rw [toSL_translation₁₀]
  ext1
  · simp [horospherePoint, translationMatrix_smul_base]
    ring
  · simp [horospherePoint, translationMatrix_smul_height]

theorem torusLift_add (g : SL(2, GaussianInt)) (v : ℝ × ℝ) (m n : ℤ) :
    torusLift Δ g (v + ((m : ℝ), (n : ℝ))) = torusLift Δ g v := by
  refine Subtype.ext ((proj_eq_proj Δ).2
    ⟨gaussianIsometry (g⁻¹ * translation₁₀ m n * g), IsTorusCuspGroup.translation_mem g m n, ?_⟩)
  change toSL (g⁻¹ * translation₁₀ m n * g) • (toSL g)⁻¹ • horospherePoint v = _
  rw [horospherePoint_add, ← map_inv, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
    mul_inv_cancel_right]

theorem exists_eq_add_of_torusLift_eq {g : SL(2, GaussianInt)} {v w : ℝ × ℝ}
    (h : torusLift Δ g v = torusLift Δ g w) : ∃ m n : ℤ, v = w + ((m : ℝ), (n : ℝ)) := by
  obtain ⟨δ, hδ, hδw⟩ := (proj_eq_proj Δ).1 (congrArg Subtype.val h)
  obtain ⟨m, n, hmn⟩ := IsTorusCuspGroup.exists_translation g δ hδ _
    (by rw [smul_inv_smul_horospherePoint]; norm_num : 1 < (toSL g • (toSL g)⁻¹ •
      horospherePoint w).height)
    (by rw [hδw, smul_inv_smul_horospherePoint]; norm_num)
  rw [hδw, smul_inv_smul, smul_inv_smul, ← horospherePoint_add] at hmn
  refine ⟨m, n, ?_⟩
  have he := mul_left_cancel₀ (by norm_num : (10 : ℂ) ≠ 0) (congrArg UpperHalfSpace3.base hmn)
  ext
  · simpa using congrArg Complex.re he
  · simpa using congrArg Complex.im he

/-- The covering of the torus by the plane. -/
def torusExp (v : ℝ × ℝ) : Torus :=
  (Circle.exp (2 * π * v.1), Circle.exp (2 * π * v.2))

theorem isOpenQuotientMap_torusExp : IsOpenQuotientMap torusExp := by
  have h : IsOpenQuotientMap fun s : ℝ => Circle.exp (2 * π * s) := by
    refine IsOpenQuotientMap.comp (g := Circle.exp) ⟨fun z => ⟨_, Circle.exp_arg z⟩,
      Circle.exp.continuous, Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩ ?_
    exact (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenQuotientMap
  exact h.prodMap h

theorem exists_eq_add_of_torusExp_eq {v w : ℝ × ℝ} (h : torusExp v = torusExp w) :
    ∃ m n : ℤ, v = w + ((m : ℝ), (n : ℝ)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
  refine ⟨m, n, Prod.ext ?_ ?_⟩
  · change v.1 = w.1 + m
    nlinarith [pi_pos]
  · change v.2 = w.2 + n
    nlinarith [pi_pos]

/-- The boundary torus of the cusp `g`. -/
def cuspTorus (g : SL(2, GaussianInt)) (z : Torus) : (TruncatedQuotient Δ) :=
  torusLift Δ g (Complex.arg z.1 / (2 * π), Complex.arg z.2 / (2 * π))

theorem cuspTorus_torusExp (g : SL(2, GaussianInt)) (v : ℝ × ℝ) :
    cuspTorus Δ g (torusExp v) = torusLift Δ g v := by
  have h : torusExp (Complex.arg (torusExp v).1 / (2 * π),
      Complex.arg (torusExp v).2 / (2 * π)) = torusExp v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [torusExp, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), Circle.exp_arg]
  obtain ⟨m, n, hmn⟩ := exists_eq_add_of_torusExp_eq h
  rw [cuspTorus, hmn, torusLift_add Δ]

theorem isEmbedding_cuspTorus (g : SL(2, GaussianInt)) : IsEmbedding (cuspTorus Δ g) := by
  have hc : Continuous (cuspTorus Δ g) := by
    rw [isOpenQuotientMap_torusExp.continuous_comp_iff.symm]
    exact (continuous_torusLift Δ g).congr fun v => (cuspTorus_torusExp Δ g v).symm
  refine (hc.isClosedEmbedding fun z z' h => ?_).isEmbedding
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_torusExp.surjective z
  obtain ⟨w, rfl⟩ := isOpenQuotientMap_torusExp.surjective z'
  rw [cuspTorus_torusExp Δ, cuspTorus_torusExp Δ] at h
  obtain ⟨m, n, rfl⟩ := exists_eq_add_of_torusLift_eq Δ h
  refine Prod.ext ?_ ?_
  · exact Circle.exp_eq_exp.2 ⟨m, by simp; ring⟩
  · exact Circle.exp_eq_exp.2 ⟨n, by simp; ring⟩

theorem range_cuspTorus (g : SL(2, GaussianInt)) : range (cuspTorus Δ g) =
    {x : (TruncatedQuotient Δ) | ∃ p, proj Δ p = x.1 ∧ (toSL g • p).height = 3} := by
  rw [← isOpenQuotientMap_torusExp.surjective.range_comp]
  ext x
  simp only [mem_range, Function.comp_apply, cuspTorus_torusExp Δ, mem_ofPred_eq]
  refine ⟨fun ⟨v, hv⟩ => ⟨_, congrArg Subtype.val hv, smul_inv_smul_horospherePoint g v⟩,
    fun ⟨p, hp, h3⟩ => ?_⟩
  set z := (toSL g • p).base / 10 with hz
  refine ⟨(z.re, z.im), Subtype.ext (Eq.trans ?_ hp)⟩
  have he : horospherePoint (z.re, z.im) = toSL g • p := by
    ext1
    · change 10 * ((z.re : ℂ) + z.im * Complex.I) = _
      rw [Complex.re_add_im, hz, mul_div_cancel₀ _ (by norm_num : (10 : ℂ) ≠ 0)]
    · exact h3.symm
  change proj Δ ((toSL g)⁻¹ • horospherePoint _) = _
  rw [he, inv_smul_smul]

theorem range_cuspTorus_subset {g g' : SL(2, GaussianInt)}
    (h : (range (cuspTorus Δ g) ∩ range (cuspTorus Δ g')).Nonempty) :
    range (cuspTorus Δ g) ⊆ range (cuspTorus Δ g') := by
  rw [range_cuspTorus Δ, range_cuspTorus Δ] at *
  obtain ⟨x, ⟨p, hp, h3⟩, p', hp', h3'⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := (proj_eq_proj Δ).1 (hp'.trans hp.symm)
  obtain ⟨h, hh⟩ := (IsTorusCuspGroup.isGaussianIsometry δ hδ).exists_height_eq g'
  rintro y ⟨q, hq, hq3⟩
  refine ⟨δ q, ((proj_eq_proj Δ).2 ⟨δ, hδ, rfl⟩).trans hq, ?_⟩
  rw [hh] at h3' ⊢
  have hfix : (h * g⁻¹) 1 0 = 0 :=
    apply_one_zero_eq_zero (p := toSL g • p) (by rw [h3]; norm_num) (by
      rw [← mul_smul, ← map_mul, inv_mul_cancel_right, h3']; norm_num)
  have := smul_height_of_fix hfix (toSL g • q)
  rwa [← mul_smul, ← map_mul, inv_mul_cancel_right, hq3] at this

/-- The boundary tori of the truncated quotient, as subsets. -/
def boundaryTori : Set (Set (TruncatedQuotient Δ)) :=
  range fun g : SL(2, GaussianInt) => range (cuspTorus Δ g)

theorem range_cuspTorus_mul {k : SL(2, GaussianInt)} (hk : gaussianIsometry k ∈ Δ)
    (g : SL(2, GaussianInt)) : range (cuspTorus Δ (g * k)) = range (cuspTorus Δ g) := by
  rw [range_cuspTorus Δ, range_cuspTorus Δ]
  ext x
  constructor <;> rintro ⟨p, hp, h3⟩
  · exact ⟨toSL k • p, ((proj_eq_proj Δ).2 ⟨gaussianIsometry k, hk, rfl⟩).trans hp,
      by rwa [← mul_smul, ← map_mul]⟩
  · refine ⟨(toSL k)⁻¹ • p, ((proj_eq_proj Δ).2
      ⟨(gaussianIsometry k)⁻¹, inv_mem hk, ?_⟩).trans hp, by
        rwa [map_mul, mul_smul, smul_inv_smul]⟩
    rw [← map_inv, ← map_inv]
    rfl

instance : Finite (boundaryTori Δ) := by
  obtain ⟨K, hK, hKΔ⟩ := IsTorusCuspGroup.exists_finiteIndex (Δ := Δ)
  refine (Set.Finite.subset (finite_range fun c : SL(2, GaussianInt) ⧸ K =>
    range (cuspTorus Δ c.out)) ?_).to_subtype
  rintro _ ⟨g, rfl⟩
  have hk : (QuotientGroup.mk g : SL(2, GaussianInt) ⧸ K).out⁻¹ * g ∈ K :=
    QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq'])
  refine ⟨QuotientGroup.mk g, ?_⟩
  conv_rhs => rw [← mul_inv_cancel_left (QuotientGroup.mk g : SL(2, GaussianInt) ⧸ K).out g]
  exact (range_cuspTorus_mul Δ (hKΔ _ hk) _).symm

/-- A parametrisation of each boundary torus. -/
def torusParam (i : (boundaryTori Δ)) : Torus → (TruncatedQuotient Δ) :=
  cuspTorus Δ i.2.choose

omit [IsTorusCuspGroup Δ] in
theorem range_torusParam (i : (boundaryTori Δ)) : range (torusParam Δ i) = i.1 :=
  i.2.choose_spec

theorem pairwise_disjoint_range_torusParam :
    Pairwise fun i j => Disjoint (range (torusParam Δ i)) (range (torusParam Δ j)) := by
  intro i j hij
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  have hne' := nonempty_iff_ne_empty.2 hne
  refine hij (Subtype.ext ?_)
  rw [← range_torusParam Δ i, ← range_torusParam Δ j]
  exact (range_cuspTorus_subset Δ hne').antisymm (range_cuspTorus_subset Δ (inter_comm _ _ ▸ hne'))

theorem range_cuspTorus_subset_boundary (g : SL(2, GaussianInt)) :
    range (cuspTorus Δ g) ⊆ manifoldBoundary 3 (TruncatedQuotient Δ) := by
  rw [range_cuspTorus Δ]
  rintro ⟨x, hx⟩ ⟨p, rfl, h3⟩
  exact mem_manifoldBoundary_of_height_eq_three Δ h3 hx

theorem iUnion_range_torusParam :
    ⋃ i, range (torusParam Δ i) = manifoldBoundary 3 (TruncatedQuotient Δ) := by
  refine subset_antisymm (iUnion_subset fun i => ?_) ?_
  · exact range_cuspTorus_subset_boundary Δ _
  rintro ⟨x, p, hp, rfl⟩ hx
  obtain ⟨g, hg⟩ := exists_height_eq_three hp
    fun h => hx (mem_manifoldInterior_of_mem_openPart Δ ⟨p, h, rfl⟩)
  obtain ⟨i, hi⟩ : ∃ i : boundaryTori Δ, i.1 = range (cuspTorus Δ g) :=
    ⟨⟨_, mem_range_self g⟩, rfl⟩
  refine mem_iUnion.2 ⟨i, ?_⟩
  rw [range_torusParam Δ, hi, range_cuspTorus Δ]
  exact ⟨p, rfl, hg⟩

end Canon.UpperHalfSpace3.Gaussian

end
