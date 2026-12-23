import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.FactorizationHomology.PuncturedSpace

/-!
# Embeddings of Euclidean spaces and the punctured space

* `SmoothMfld.translation c`, `SmoothMfld.linearHom R`, `SmoothMfld.halfLine σ`: translations,
  linear automorphisms and the embeddings of the line onto its two half lines.
* `SmoothMfld.punctured n`: `ℝ^n ∖ {0}` as a finitary smooth manifold; from dimension `2` on it
  is no disjoint union of copies of `ℝ^n`.
* `SmoothMfld.exists_cover`: every manifold is covered by finitely many copies of `ℝ^n`, which
  may overlap.
-/

open CategoryTheory TopologicalSpace Topology Manifold Set
open scoped ContDiff

noncomputable section

namespace SmoothMfld

variable {n : ℕ}

/-- The translation by `c`. -/
def translation (c : EuclideanSpace ℝ (Fin n)) : euclidean n ⟶ euclidean n :=
  let d : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := Equiv.addRight c
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  homMk d d.toHomeomorph.isOpenEmbedding d.isLocalDiffeomorph

/-- The embedding given by a linear automorphism. -/
def linearHom (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    euclidean n ⟶ euclidean n :=
  homMk R R.toHomeomorph.isOpenEmbedding R.toDiffeomorph.isLocalDiffeomorph

/-- On a model space the tangent map is the derivative. -/
theorem tangentMap_eq_fderiv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f v =
      ⟨f v.proj, fderiv ℝ f v.proj v.2⟩ :=
  congrArg (Bundle.TotalSpace.mk (f v.proj)) (by rw [mfderiv_eq_fderiv]; rfl)

/-- The map of the line onto a half line: `x ↦ σ exp (σ x)` in the coordinate. -/
def halfLineFun (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (σ * Real.exp (σ * x 0)) • EuclideanSpace.single 0 1

/-- The coordinate of a point of the line gives the point. -/
theorem smul_single_apply (x : EuclideanSpace ℝ (Fin 1)) :
    x 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = x := by
  ext i
  fin_cases i
  simp

/-- The coordinate of the image on a half line. -/
theorem halfLineFun_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    halfLineFun σ x 0 = σ * Real.exp (σ * x 0) := by
  simp [halfLineFun]

/-- The map onto a half line is smooth. -/
theorem contDiff_halfLineFun (σ : ℝ) : ContDiff ℝ ∞ (halfLineFun σ) :=
  (contDiff_const.mul (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1)))).exp)
    |>.smul contDiff_const

/-- The derivative of the map onto a half line is a positive multiple of the identity. -/
theorem fderiv_halfLineFun {σ : ℝ} (hσ : σ * σ = 1) (x v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (halfLineFun σ) x v = Real.exp (σ * x 0) • v := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt (halfLineFun σ) _ x :=
    (((h0.const_mul σ).exp.const_mul σ).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  conv_rhs => rw [← smul_single_apply v]
  rw [smul_smul]
  congr 1
  change σ * (Real.exp (σ * x 0) * (σ * v 0)) = Real.exp (σ * x 0) * v 0
  linear_combination Real.exp (σ * x 0) * v 0 * hσ

/-- The embedding of the line onto the half line on the side of the sign `σ`. -/
def halfLine (σ : ℝ) (hσ : σ * σ = 1) : euclidean 1 ⟶ euclidean 1 :=
  let Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ∞ :=
    { toFun := halfLineFun σ
      invFun := fun y => (σ * Real.log (σ * y 0)) • EuclideanSpace.single 0 1
      source := univ
      target := {y | 0 < σ * y 0}
      map_source' := fun x _ => by
        change 0 < σ * halfLineFun σ x 0
        rw [halfLineFun_apply, ← mul_assoc, hσ, one_mul]
        exact Real.exp_pos _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => by
        rw [halfLineFun_apply, ← mul_assoc σ σ, hσ, one_mul, Real.log_exp, ← mul_assoc, hσ,
          one_mul, smul_single_apply]
      right_inv' := fun y hy => by
        conv_rhs => rw [← smul_single_apply y]
        rw [halfLineFun]
        congr 1
        simp only [PiLp.smul_apply, PiLp.single_apply, if_pos, smul_eq_mul, mul_one]
        rw [← mul_assoc σ σ, hσ, one_mul, Real.exp_log hy, ← mul_assoc, hσ, one_mul]
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (by fun_prop)
      contMDiffOn_toFun := (contDiff_halfLineFun σ).contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        refine ContDiffOn.contMDiffOn ?_
        exact (contDiffOn_const.mul ((contDiff_const.mul
          (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1)))).contDiffOn.log fun y hy =>
            ne_of_gt hy)).smul contDiffOn_const }
  have hd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (halfLineFun σ) :=
    fun x => ⟨Φ, mem_univ x, fun _ _ => rfl⟩
  homMk (halfLineFun σ) (.of_continuous_injective_isOpenMap
    (contDiff_halfLineFun σ).continuous
    (fun a b h => (Φ.left_inv' (mem_univ a)).symm.trans
      ((congrArg Φ.invFun h).trans (Φ.left_inv' (mem_univ b)))) hd.isOpenMap) hd

/-- The two half lines do not meet. -/
theorem disjoint_range_halfLine :
    Disjoint (range (halfLine 1 (one_mul 1))) (range (halfLine (-1) (by norm_num))) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) hy
  change halfLineFun (-1) y 0 = halfLineFun 1 x 0 at h
  rw [halfLineFun_apply, halfLineFun_apply] at h
  linarith [Real.exp_pos (-1 * y 0), Real.exp_pos (1 * x 0)]

/-- Every manifold is covered by finitely many embedded copies of `ℝ^n`. -/
theorem exists_cover (M : SmoothMfld n) :
    ∃ (k : ℕ) (j : Fin k → (euclidean n ⟶ M)), ⋃ a, range (j a) = univ := by
  classical
  obtain ⟨ι, _, U, hU, hP⟩ := M.isFinitary
  let J := {i : ι // (U i : Set M.carrier).Nonempty}
  have he : ∀ i : J, Nonempty (U i.1 ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n)) := fun i => by
    have h := hP {i.1} (Finset.singleton_nonempty _) (by rw [Finset.inf_singleton]; exact i.2)
    rwa [Finset.inf_singleton] at h
  let φ := fun i => (he i).some
  have hd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun x => ((φ i).symm x : M.carrier)) := fun i x =>
    ((φ i).symm.isLocalDiffeomorph x).comp _ _
      (FactorizationHomology.isLocalDiffeomorph_opens_val (U i.1) _)
  let j : J → (euclidean n ⟶ M) := fun i => homMk _
    ((U i.1).2.isOpenEmbedding_subtypeVal.comp (φ i).symm.toHomeomorph.isOpenEmbedding) (hd i)
  refine ⟨Fintype.card J, j ∘ (Fintype.equivFin J).symm, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Set.mem_univ x))
  refine mem_iUnion.2 ⟨Fintype.equivFin J ⟨i, x, hi⟩, φ ⟨i, x, hi⟩ ⟨x, hi⟩, ?_⟩
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact congrArg Subtype.val ((φ ⟨i, x, hi⟩).symm_apply_apply _)

/-- The punctured space as an open subset. -/
def puncturedOpens (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The half space of the punctured space where the coordinate `a.1` has the sign given by
`a.2`. -/
def halfSpace (a : Fin n × Bool) : Opens (puncturedOpens n) :=
  ⟨{x | 0 < (cond a.2 1 (-1) : ℝ) * x.1 a.1}, isOpen_lt continuous_const (by fun_prop)⟩

/-- The punctured space, with its half spaces as a good cover. -/
theorem isFinitary_punctured (n : ℕ) : Manifold.IsFinitary n (puncturedOpens n) := by
  classical
  refine ⟨Fin n × Bool, inferInstance, halfSpace, ?_, fun S hS hne => ?_⟩
  · refine top_unique fun x _ => Opens.mem_iSup.2 ?_
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
      by_contra! h
      exact x.2 (PiLp.ext h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨(i, false), by change 0 < (-1 : ℝ) * x.1 i; linarith⟩
    · exact ⟨(i, true), by change 0 < (1 : ℝ) * x.1 i; linarith⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hsign : ∀ i, ¬ ((i, true) ∈ S ∧ (i, false) ∈ S) := fun i ⟨h1, h2⟩ => by
    have a1 : 0 < (1 : ℝ) * x₀.1 i := Opens.mem_finset_inf.1 hx₀ _ h1
    have a2 : 0 < (-1 : ℝ) * x₀.1 i := Opens.mem_finset_inf.1 hx₀ _ h2
    linarith
  let g : Fin n → ℝ → ℝ := fun i t =>
    if (i, true) ∈ S then Real.log t else if (i, false) ∈ S then Real.log (-t) else t
  let h : Fin n → ℝ → ℝ := fun i s =>
    if (i, true) ∈ S then Real.exp s else if (i, false) ∈ S then -Real.exp s else s
  have hh : ∀ s : EuclideanSpace ℝ (Fin n), ∀ a ∈ S, 0 < (cond a.2 1 (-1) : ℝ) * h a.1 (s a.1) := by
    rintro s ⟨i, b⟩ ha
    cases b
    · simp only [h, if_neg fun h' => hsign i ⟨h', ha⟩, if_pos ha, cond_false]
      linarith [Real.exp_pos (s i)]
    · simp only [h, if_pos ha, cond_true]
      linarith [Real.exp_pos (s i)]
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun s => WithLp.toLp 2 fun i => h i (s i)
  have hF0 : ∀ s, F s ≠ 0 := fun s h0 => by
    obtain ⟨a, ha⟩ := hS
    have h1 := hh s a ha
    have h2 : h a.1 (s a.1) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v a.1) h0
    rw [h2, mul_zero] at h1
    exact lt_irrefl _ h1
  have hFS : ∀ s, (⟨F s, hF0 s⟩ : puncturedOpens n) ∈ S.inf halfSpace := fun s =>
    Opens.mem_finset_inf.2 fun a ha => hh s a ha
  have hpos : ∀ (z : ↥(S.inf halfSpace)) (a : Fin n × Bool), a ∈ S →
      0 < (cond a.2 1 (-1) : ℝ) * z.1.1 a.1 := fun z => Opens.mem_finset_inf.1 z.2
  refine ⟨{
    toFun := fun z => WithLp.toLp 2 fun i => g i (z.1.1 i)
    invFun := fun s => ⟨⟨F s, hF0 s⟩, hFS s⟩
    left_inv := fun z => Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    right_inv := fun s => PiLp.ext fun i => ?_
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }⟩
  · change h i (g i (z.1.1 i)) = z.1.1 i
    simp only [g, h]
    split_ifs with h1 h2
    · exact Real.exp_log (by have := hpos z _ h1; simpa using this)
    · have h3 : z.1.1 i < 0 := by have := hpos z _ h2; simpa using this
      rw [Real.exp_log (neg_pos.2 h3), neg_neg]
    · rfl
  · change g i (h i (s i)) = s i
    simp only [g, h]
    split_ifs with h1 h2
    · exact Real.log_exp _
    · rw [neg_neg, Real.log_exp]
    · rfl
  · intro z
    have hval : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun w : ↥(S.inf halfSpace) => w.1.1) :=
      contMDiff_subtype_val.comp contMDiff_subtype_val
    refine ContMDiffAt.comp (g := fun v : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 fun i => g i (v i) : EuclideanSpace ℝ (Fin n))) z ?_ (hval z)
    refine ContDiffAt.contMDiffAt ((contDiffAt_piLp 2).2 fun i => ?_)
    change ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => g i (v i)) z.1.1
    simp only [g]
    split_ifs with h1 h2
    · exact (contDiff_piLp_apply (p := 2)).contDiffAt.log
        (ne_of_gt (by have := hpos z _ h1; simpa using this))
    · exact (contDiff_piLp_apply (p := 2)).neg.contDiffAt.log
        (ne_of_gt (by have := hpos z _ h2; simpa using this))
    · exact (contDiff_piLp_apply (p := 2)).contDiffAt
  · refine (ContMDiff.subtypeVal_comp_iff _ _).1 ((ContMDiff.subtypeVal_comp_iff _ _).1 ?_)
    refine ((contDiff_piLp 2).2 fun i => ?_ : ContDiff ℝ ∞ F).contMDiff
    change ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin n) => h i (s i)
    simp only [h]
    split_ifs
    · exact (contDiff_piLp_apply (p := 2)).exp
    · exact (contDiff_piLp_apply (p := 2)).exp.neg
    · exact contDiff_piLp_apply (p := 2)

/-- The manifold `ℝ^n ∖ {0}`. -/
def punctured (n : ℕ) : SmoothMfld n where
  carrier := puncturedOpens n
  isFinitary := isFinitary_punctured n

/-- From dimension `2` on the punctured space is not the disjoint union of finitely many
embedded copies of `ℝ^n`. -/
theorem not_exists_disjoint_cover_punctured {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (k : ℕ) (j : Fin k → (euclidean n ⟶ punctured n)),
      Pairwise (fun a b => Disjoint (range (j a)) (range (j b))) ∧ ⋃ a, range (j a) = univ := by
  rintro ⟨k, j, hd, hc⟩
  let φ : Fin k × EuclideanSpace ℝ (Fin n) → (punctured n).carrier := fun p => j p.1 p.2
  have hb : Function.Bijective φ := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · obtain ⟨a, v⟩ := p
      obtain ⟨b, w⟩ := q
      obtain rfl : a = b := by
        by_contra hab
        exact disjoint_left.1 (hd hab) ⟨v, rfl⟩ ⟨w, h.symm⟩
      exact Prod.ext rfl ((j a).2.1.injective h)
    · obtain ⟨a, v, hv⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ a, range (j a))
      exact ⟨(a, v), hv⟩
  have e : Fin k × EuclideanSpace ℝ (Fin n) ≃ₜ (punctured n).carrier :=
    (Equiv.ofBijective φ hb).toHomeomorphOfContinuousOpen
      (continuous_prod_of_discrete_left.2 fun a => (j a).2.1.continuous)
      (isOpenMap_prod_of_discrete_left.2 fun a => (j a).2.1.isOpenMap)
  exact (FactorizationHomology.Mfld.isEmpty_homeomorph_punctured hn k).false e.symm

end SmoothMfld
