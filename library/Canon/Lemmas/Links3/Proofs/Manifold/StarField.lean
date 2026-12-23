import Canon.Lemmas.Checks.HodgeStar
import Canon.Lemmas.Links3.Proofs.Manifold.KahlerHodgeStar
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame
import Canon.Published3.Manifold.FormNorm
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Star fields and Hodge stars of Riemannian metrics

The proof of the Hodge-Riemann relations works with star fields: smooth families of operators on
the forms of an atlas with the formal properties of a Hodge star.  The Hodge stars of Riemannian
metrics are star fields, and the density of such a star field is the norm of the metric on forms.
A star field is more general: in complex dimension at least two some are the Hodge star of no
metric.

## Main definitions

* `Published3.Links.StarField.frameStar`: the star operator of a frame.
* `Published3.Links.StarField.IsFrame`: the positive orthonormal frames of a metric at a point.

## Main results

* `Published3.Links.StarField.exists_starField`: the Hodge stars of metrics are a star field.
* `Published3.Links.StarField.density_eq`: the density of a star field is the norm of the metric.
* `Published3.Links.StarField.exists_ne_hodgeStar`: some star fields are no Hodge stars.
-/

open Module HodgeRiemann HodgeRiemann.Form
open scoped Manifold ContDiff Bundle Matrix

noncomputable section

namespace Published3.Links.StarField

open CoordinateForms KahlerHodgeStar

variable {d k l : ℕ}

/-- The smooth Riemannian metrics of a chart. -/
abbrev ChartMetric (d : ℕ) :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z)

/-! ### The star operator of a frame -/

/-- The pullback along a composite map. -/
theorem pullback_pullback {e m : ℕ} (g : (Fin e → ℂ) →ₗ[ℝ] (Fin m → ℂ))
    (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (u : Form m) :
    pullback f (pullback g u) = pullback (g ∘ₗ f) u :=
  (AlgHom.congr_fun (pullback_comp g f) u).symm

/-- The operator that a frame carries to the star of the standard form. -/
def frameStar (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) : Form d →L[ℝ] Form d :=
  ((pullback G.symm.toLinearMap).toLinearMap ∘ₗ stdStar d ∘ₗ
    (pullback G.toLinearMap).toLinearMap).toContinuousLinearMap

/-- The star of a frame applied to a form. -/
theorem frameStar_apply (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) (u : Form d) :
    frameStar G u = pullback G.symm.toLinearMap (stdStar d (pullback G.toLinearMap u)) :=
  rfl

/-- The pullback along the inverse of a frame is inverse to that along the frame. -/
theorem pullback_symm_pullback (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) (u : Form d) :
    pullback G.symm.toLinearMap (pullback G.toLinearMap u) = u := by
  rw [pullback_pullback, LinearEquiv.comp_symm]
  exact AlgHom.congr_fun pullback_id u

/-- The defining property of the star of a frame. -/
theorem pullback_frameStar (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) (u : Form d) :
    pullback G.toLinearMap (frameStar G u) = stdStar d (pullback G.toLinearMap u) := by
  rw [frameStar_apply]
  exact pullback_symm_pullback G.symm _

/-- The star of a frame exchanges complementary degrees. -/
theorem frameStar_mem_gr (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) {u : Form d} (hu : u ∈ gr d k) :
    frameStar G u ∈ gr d (2 * d - k) := by
  rw [frameStar_apply]
  exact pullback_mem_gr _ (stdStar_mem_gr (pullback_mem_gr _ hu))

/-- The square of the star of a frame. -/
theorem frameStar_frameStar (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) (u : Form d) :
    frameStar G (frameStar G u) = (-1 : ℝ) ^ d • u := by
  rw [← pullback_symm_pullback G (frameStar G _), pullback_frameStar, pullback_frameStar,
    stdStar_stdStar, map_smul, pullback_symm_pullback]

/-- In a frame the pairing of the star is the sum of the products of the coefficients, divided by
the determinant. -/
theorem top_mul_frameStar {G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)} {u : Form d}
    (hu : u ∈ gr d k) (v : Form d) :
    hodgeSign k * top d (u * frameStar G v) = (LinearMap.det G.toLinearMap)⁻¹ *
      ∑ S, pullback G.toLinearMap u S * pullback G.toLinearMap v S := by
  rw [eq_inv_mul_iff_mul_eq₀ G.isUnit_det'.ne_zero, mul_left_comm, ← top_pullback, map_mul,
    pullback_frameStar, top_mul_stdStar (pullback_mem_gr _ hu)]

/-- The pairing of the star of a frame is symmetric. -/
theorem top_mul_frameStar_comm (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) {u v : Form d}
    (hu : u ∈ gr d k) (hv : v ∈ gr d k) :
    top d (u * frameStar G v) = top d (v * frameStar G u) := by
  refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hodgeSign_mul_self k)) ?_
  rw [top_mul_frameStar hu, top_mul_frameStar hv]
  simp only [mul_comm]

/-- The pairing of the star of a positive frame is positive, up to the sign of the degree. -/
theorem top_mul_frameStar_pos {G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)}
    (hG : 0 < LinearMap.det G.toLinearMap) {u : Form d} (hu : u ∈ gr d k) (h0 : u ≠ 0) :
    0 < hodgeSign k * top d (u * frameStar G u) := by
  rw [top_mul_frameStar hu]
  refine mul_pos (inv_pos.mpr hG) ?_
  obtain ⟨S, hS⟩ : ∃ S, pullback G.toLinearMap u S ≠ 0 := by
    by_contra! h
    refine h0 ((pullback_symm_pullback G u).symm.trans ?_)
    rw [show pullback G.toLinearMap u = 0 from HodgeRiemann.Form.ext h, map_zero]
  exact Finset.sum_pos' (fun T _ => mul_self_nonneg _)
    ⟨S, Finset.mem_univ _, mul_self_pos.mpr hS⟩

/-- The star of a composite frame. -/
theorem pullback_frameStar_trans (G e : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) (u : Form d) :
    pullback e.toLinearMap (frameStar (G.trans e) u) = frameStar G (pullback e.toLinearMap u) := by
  have h := pullback_frameStar (G.trans e) u
  rw [LinearEquiv.coe_trans, ← pullback_pullback, ← pullback_pullback, ← pullback_frameStar] at h
  exact (Function.LeftInverse.injective (pullback_symm_pullback G)) h

/-- Constant forms pulled back along a smooth family of linear maps are smooth. -/
theorem contDiff_pullback {G : (Fin d → ℂ) → (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)}
    (hG : ∀ v, ContDiff ℝ ∞ fun z => G z v) (x : Form d) :
    ContDiff ℝ ∞ fun z => pullback (G z) x := by
  obtain ⟨u, rfl⟩ := (exteriorAlgEquiv d).surjective x
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgEquiv.commutes, AlgHom.commutes]
    exact contDiff_const
  | add u v hu hv =>
    simp only [map_add]
    exact hu.add hv
  | ι_mul u m hu =>
    have hm : ∀ z, pullback (G z) (exteriorAlgEquiv d (ExteriorAlgebra.ι ℝ m * u)) =
        (∑ a, m a • ∑ b, coordFun a (G z (coordVec b)) • coordForm b) *
          pullback (G z) (exteriorAlgEquiv d u) := fun z => by
      simp only [map_mul, exteriorAlgEquiv_ι, map_sum, map_smul, pullback_coordForm]
    simp only [hm]
    refine ChartAtlas.contDiff_mul (ContDiff.sum fun a _ => ContDiff.const_smul (m a)
      (ContDiff.sum fun b _ => ?_)) hu
    have hb : ContDiff ℝ ∞ fun z => coordFun a (G z (coordVec b)) :=
      (coordFun a).toContinuousLinearMap.contDiff.comp (hG _)
    exact hb.smul (contDiff_const (c := coordForm b))

/-- The star of a smooth frame is smooth. -/
theorem contDiff_frameStar {G : (Fin d → ℂ) → (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)}
    (hG : ∀ v, ContDiff ℝ ∞ fun z => G z v) (hG' : ∀ v, ContDiff ℝ ∞ fun z => (G z).symm v) :
    ContDiff ℝ ∞ fun z => frameStar (G z) := by
  have h : ContDiff ℝ ∞ fun z =>
      (pullback (G z).symm.toLinearMap).toLinearMap.toContinuousLinearMap :=
    contDiff_clm_apply_iff.mpr fun v => contDiff_pullback hG' v
  exact contDiff_clm_apply_iff.mpr fun u =>
    h.clm_apply (contDiff_linearMap_apply (stdStar d) (contDiff_pullback hG u))

/-! ### Orthonormal frames -/

/-- The frame `G` is positive and orthonormal for the metric `g` at the point `z`. -/
structure IsFrame (g : ChartMetric d) (z : Fin d → ℂ) (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) :
    Prop where
  det_pos : 0 < LinearMap.det G.toLinearMap
  inner_eq : ∀ a b, g.inner z (G (coordVec a)) (G (coordVec b)) = if a = b then 1 else 0

/-- The star of an orthonormal frame is the official Hodge star, up to the sign of the degree. -/
theorem IsFrame.alternating_frameStar {g : ChartMetric d} {z : Fin d → ℂ}
    {G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)} (h : IsFrame g z G) (hkl : k + l = 2 * d)
    (f : (Fin d → ℂ) → Form d) :
    alternating l (frameStar G (f z)) = hodgeSign k •
      Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z :=
  alternating_of_frame (st := (frameStar G).toLinearMap) G h.det_pos h.inner_eq
    (pullback_frameStar G) hkl f

/-- Forms are equal if their alternating forms are, up to the top degree. -/
theorem ext_alternating {u v : Form d} (h : ∀ q ≤ 2 * d, alternating q u = alternating q v) :
    u = v :=
  HodgeRiemann.Form.ext fun S => by
    have hS := alternating_apply_coordVec (q := S.card) u ⟨S, rfl⟩
    rw [h _ (card_le_two_mul S)] at hS
    exact hS.symm.trans (alternating_apply_coordVec v ⟨S, rfl⟩)

/-- An operator that is the Hodge star of a metric in all degrees is the star of every frame. -/
theorem IsFrame.eq_frameStar {g : ChartMetric d} {z : Fin d → ℂ}
    {G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)} (h : IsFrame g z G) {st : Form d →L[ℝ] Form d}
    (hst : ∀ {k l : ℕ} (_ : k + l = 2 * d) (f : (Fin d → ℂ) → Form d),
      alternating l (st (f z)) = hodgeSign k •
        Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z) :
    st = frameStar G :=
  ContinuousLinearMap.ext fun u => ext_alternating fun _ hq =>
    (hst (Nat.sub_add_cancel hq) fun _ => u).trans
      (h.alternating_frameStar (Nat.sub_add_cancel hq) fun _ => u).symm

/-- A smooth metric of a chart has a smooth positive orthonormal frame. -/
theorem exists_isFrame (g : ChartMetric d) :
    ∃ G : (Fin d → ℂ) → (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ), (∀ z, IsFrame g z (G z)) ∧
      (∀ v, ContDiff ℝ ∞ fun z => G z v) ∧ ∀ v, ContDiff ℝ ∞ fun z => (G z).symm v := by
  let _ : Bundle.RiemannianBundle (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    ⟨g.toRiemannianMetric⟩
  let b (z : Fin d → ℂ) : Basis (Fin (finrank ℝ (Fin d → ℂ))) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    (coordBasis d).reindex (coordIndex d).symm.toEquiv
  have hb : ∀ z : Fin d → ℂ, ∃ B : Basis (Fin (finrank ℝ (Fin d → ℂ))) ℝ
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) z), B.orientation = (b z).orientation ∧
        ∀ i, B i = InnerProductSpace.gramSchmidtNormed ℝ (b z) i := fun z => by
    obtain ⟨B, hB, h⟩ := InnerProductSpace.exists_basis_lineMap_gramSchmidtNormed
      (b z) zero_le_one le_rfl
    exact ⟨B, hB, fun i => by simpa using h i⟩
  choose B hB hBi using hb
  have hon : ∀ z, Orthonormal ℝ (B z) := fun z => by
    rw [funext (hBi z)]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal (b z).linearIndependent
  have hconst : ∀ v : Fin d → ℂ, ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) Set.univ := fun v =>
    contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const
  have hsm : ∀ i, ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨z, B z i⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) Set.univ := fun i => by
    simp only [hBi]
    exact contMDiffOn_gramSchmidtNormed (fun i => hconst (b 0 i))
      (fun z _ => (b z).linearIndependent) i
  let φ := coordIndex d
  let G (z : Fin d → ℂ) : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ) := (b z).equiv (B z) (.refl _)
  have hbG : ∀ z i, G z (b z i) = B z i := fun z i => (b z).equiv_apply i (B z) (.refl _)
  have hG : ∀ z a, G z (coordVec a) = B z (φ.symm a) := fun z a => by
    rw [← hbG]
    refine congrArg (G z) ?_
    change _ = (coordBasis d).reindex φ.symm.toEquiv (φ.symm a)
    rw [Basis.reindex_apply, coordBasis_apply]
    exact congrArg coordVec (φ.apply_symm_apply a).symm
  refine ⟨G, fun z => ⟨?_, fun a b => ?_⟩, fun v => ?_, fun v => ?_⟩
  · refine (Basis.orientation_comp_linearEquiv_eq_iff_det_pos (b z) (G z)).mp ?_
    rw [← hB z]
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq (hbG z))
  · rw [hG, hG]
    refine (orthonormal_iff_ite.mp (hon z) _ _).trans ?_
    simp
  · have h : ∀ z, G z v = ∑ a, coordFun a v • B z (φ.symm a) := fun z => by
      conv_lhs => rw [← sum_coordFun v]
      simp only [map_sum, map_smul, hG]
      rfl
    simp only [h]
    exact ContDiff.sum fun a _ => ContDiff.const_smul _
      (contDiffOn_univ.mp (contMDiffOn_vectorSpace_iff_contDiffOn.mp (hsm _)))
  · have h : ∀ z, (G z).symm v = ∑ a, g.inner z (B z (φ.symm a)) v • coordVec a := fun z => by
      rw [LinearEquiv.symm_apply_eq]
      simp only [map_sum, map_smul, hG]
      refine Eq.trans ?_ (φ.symm.toEquiv.sum_comp fun i => g.inner z (B z i) v • B z i).symm
      have h := ((B z).toOrthonormalBasis (hon z)).sum_repr' v
      rw [Basis.coe_toOrthonormalBasis] at h
      exact h.symm
    simp only [h]
    refine ContDiff.sum fun a _ => ?_
    have h1 : ContDiff ℝ ∞ fun z => g.inner z (B z (φ.symm a)) v :=
      contDiffOn_univ.mp ((hsm (φ.symm a)).inner_bundle (hconst v)).contDiffOn
    exact h1.smul (contDiff_const (c := coordVec a))

/-! ### The star field of a metric -/

/-- **Compatible Riemannian metrics give a star field**: if the transitions are isometries for
metrics on the charts, then there is a star field whose operators are, in each degree, the official
Hodge stars of these metrics, up to the sign of the degree. -/
theorem exists_starField {ι : Type} [Fintype ι] (X : ChartAtlas ι d) (g : ι → ChartMetric d)
    (hg : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∀ u v : Fin d → ℂ,
      (g τ).inner (X.trans σ τ z) (fderiv ℝ (X.trans σ τ) z u) (fderiv ℝ (X.trans σ τ) z v) =
        (g σ).inner z u v) :
    ∃ P : HodgeRiemann.StarField X, ∀ (σ : ι) {k l : ℕ} (_ : k + l = 2 * d)
      (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
        alternating l (P.star σ z (f z)) = hodgeSign k •
          Manifold.hodgeStar (g σ) (complexOrientation d) l (fun z => alternating k (f z)) z := by
  choose G hG hsm hsm' using fun σ => exists_isFrame (g σ)
  have hnat : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∀ u,
      pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap (frameStar (G τ (X.trans σ τ z)) u) =
        frameStar (G σ z) (pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap u) :=
      fun σ τ z hz u => by
    have hinj : Function.Injective (fderiv ℝ (X.trans σ τ) z).toLinearMap := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => by_contra fun h0 => ?_
      refine ((g σ).pos z v h0).ne' ((hg σ τ z hz v v).symm.trans ?_)
      rw [show fderiv ℝ (X.trans σ τ) z v = 0 from hv]
      exact map_zero _
    let e : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ) := .ofInjectiveEndo _ hinj
    have he : e.toLinearMap = (fderiv ℝ (X.trans σ τ) z).toLinearMap :=
      DFunLike.coe_injective (LinearEquiv.coe_ofInjectiveEndo _ hinj)
    have hF : IsFrame (g τ) (X.trans σ τ z) ((G σ z).trans e) := by
      refine ⟨?_, fun a b => (hg σ τ z hz _ _).trans ((hG σ z).inner_eq a b)⟩
      have h : 0 < LinearMap.det e.toLinearMap :=
        lt_of_le_of_ne (X.det_fderiv_trans_nonneg hz) e.isUnit_det'.ne_zero.symm
      rw [LinearEquiv.coe_trans, LinearMap.det_comp]
      exact mul_pos h (hG σ z).det_pos
    have hs : frameStar (G τ (X.trans σ τ z)) = frameStar ((G σ z).trans e) :=
      hF.eq_frameStar fun hkl f => (hG τ _).alternating_frameStar hkl f
    rw [hs, ← he, pullback_frameStar_trans]
  exact ⟨
    { star := fun σ z => frameStar (G σ z)
      contDiff := fun σ => contDiff_frameStar (hsm σ) (hsm' σ)
      natural := hnat
      mem_gr := fun σ z _ _ hu => frameStar_mem_gr (G σ z) hu
      star_star := fun σ z => frameStar_frameStar (G σ z)
      pairing_comm := fun σ z _ _ ha _ hb => top_mul_frameStar_comm (G σ z) ha hb
      pairing_pos := fun σ z _ _ ha h0 => top_mul_frameStar_pos (hG σ z).det_pos ha h0 },
    fun σ _ _ hkl f z => (hG σ z).alternating_frameStar hkl f⟩

/-! ### The norm of a star field -/

/-- The sum over all tuples of a symmetric function that vanishes on the tuples with a repetition is
a multiple of the sum over the increasing tuples. -/
theorem sum_tuples {J : Type*} [LinearOrder J] [Fintype J] (F : (Fin k → J) → ℝ)
    (h0 : ∀ t, ¬ Function.Injective t → F t = 0)
    (hF : ∀ (t : Fin k → J) (τ : Equiv.Perm (Fin k)), F (t ∘ τ) = F t) :
    ∑ t, F t = k.factorial * ∑ S : Set.powersetCard J k,
      F (Set.powersetCard.ofFinEmbEquiv.symm S) := by
  let e (p : Set.powersetCard J k × Equiv.Perm (Fin k)) : Fin k → J :=
    Set.powersetCard.ofFinEmbEquiv.symm p.1 ∘ p.2
  have he : Function.Injective e := by
    rintro ⟨S, τ⟩ ⟨S', τ'⟩ h
    have h1 : Set.powersetCard.ofFinEmbEquiv.symm S = Set.powersetCard.ofFinEmbEquiv.symm S' := by
      refine DFunLike.coe_injective ((OrderEmbedding.strictMono _).range_inj
        (OrderEmbedding.strictMono _) |>.mp ?_)
      exact (τ.surjective.range_comp _).symm.trans
        ((congrArg Set.range h).trans (τ'.surjective.range_comp _))
    obtain rfl := Set.powersetCard.ofFinEmbEquiv.symm.injective h1
    refine Prod.ext rfl (Equiv.ext fun i => ?_)
    exact (Set.powersetCard.ofFinEmbEquiv.symm S).injective (congrFun h i)
  rw [← Fintype.sum_of_injective e he (fun p => F (Set.powersetCard.ofFinEmbEquiv.symm p.1))]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine (Finset.sum_const (F (Set.powersetCard.ofFinEmbEquiv.symm S))).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · intro t ht
    by_contra h
    have hi : Function.Injective t := by_contra fun hi => h (h0 t hi)
    have hs : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (hi.comp (Tuple.sort t).injective)
    refine ht ⟨(Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono _ hs),
      (Tuple.sort t).symm), ?_⟩
    funext i
    simp [e]
  · exact fun p => (hF _ _).symm

/-- The official norm of a form is the sum of the squares of its coefficients in an orthonormal
frame. -/
theorem IsFrame.formNormSq_eq {g : ChartMetric d} {z : Fin d → ℂ}
    {G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)} (h : IsFrame g z G) {f : (Fin d → ℂ) → Form d}
    (hf : f z ∈ gr d k) :
    Published3.Manifold.formNormSq g (fun z => alternating k (f z)) z =
      ∑ S, pullback G.toLinearMap (f z) S * pullback G.toLinearMap (f z) S := by
  let _ : Bundle.RiemannianBundle (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin d → ℂ))
  let B : Basis (Coord d) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) := (coordBasis d).map G
  have hB : ∀ a, B a = G (coordVec a) := fun a =>
    ((coordBasis d).map_apply G a).trans (congrArg G (coordBasis_apply a))
  have hon : Orthonormal ℝ B := orthonormal_iff_ite.mpr fun a b => by
    rw [hB, hB]
    exact h.inner_eq a b
  have h1 : Published3.Manifold.formNormSq g (fun z => alternating k (f z)) z =
      (k.factorial : ℝ)⁻¹ * ∑ t : Fin k → Coord d,
        alternating k (f z) (B ∘ t) * alternating k (f z) (B ∘ t) := by
    refine Eq.trans ?_ ((Checks.HodgeStar.formInner_eq (B.toOrthonormalBasis hon)
      (alternating k (f z)) (alternating k (f z))).trans ?_)
    · simp only [Published3.Manifold.formNormSq, Checks.HodgeStar.formInner, Real.norm_eq_abs, sq,
        abs_mul_abs_self]
    · rw [Basis.coe_toOrthonormalBasis]
      rfl
  have h2 : ∀ t : Fin k → Coord d, alternating k (f z) (B ∘ t) =
      alternating k (pullback G.toLinearMap (f z)) (coordVec ∘ t) := fun t => by
    rw [alternating_pullback]
    exact congrArg _ (funext fun i => hB (t i))
  simp only [h2] at h1
  rw [h1, sum_tuples, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  · simp only [alternating_apply_coordVec]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun S hS => ?_)
      fun _ => rfl
    rw [pullback_mem_gr _ hf S fun h => hS ⟨⟨S, h⟩, rfl⟩, mul_zero]
  · intro t ht
    rw [show alternating k (pullback G.toLinearMap (f z)) (coordVec ∘ t) = 0 from
      AlternatingMap.map_eq_zero_of_not_injective _ _ fun hc => ht hc.of_comp, mul_zero]
  · intro t τ
    rw [show alternating k (pullback G.toLinearMap (f z)) (coordVec ∘ t ∘ τ) =
        Equiv.Perm.sign τ • alternating k (pullback G.toLinearMap (f z)) (coordVec ∘ t) from
      AlternatingMap.map_perm _ (coordVec ∘ t) τ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

/-- The determinant of the matrix of a metric in the real coordinates is that of the inverse of an
orthonormal frame, squared. -/
theorem IsFrame.sqrt_det {g : ChartMetric d} {z : Fin d → ℂ}
    {G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)} (h : IsFrame g z G) :
    √(Matrix.of fun a b : Coord d => g.inner z (coordVec a) (coordVec b)).det =
      (LinearMap.det G.toLinearMap)⁻¹ := by
  have h1 : (coordMatrix G.toLinearMap)ᵀ *
      (Matrix.of fun a b : Coord d => g.inner z (coordVec a) (coordVec b)) *
        coordMatrix G.toLinearMap = 1 := by
    let Q : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := g.inner z
    ext a b
    have h0 : Q (G (coordVec a)) (G (coordVec b)) = ∑ c', ∑ c, coordFun c' (G (coordVec b)) *
        (coordFun c (G (coordVec a)) * Q (coordVec c) (coordVec c')) := by
      conv_lhs => rw [← sum_coordFun (G (coordVec a)), ← sum_coordFun (G (coordVec b))]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    rw [Matrix.one_apply, ← h.inner_eq a b]
    refine Eq.trans ?_ h0.symm
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
  have h2 : (coordMatrix G.toLinearMap).det = LinearMap.det G.toLinearMap := by
    rw [← LinearMap.det_toMatrix (coordBasis d)]
    congr 1
    ext a b
    rw [LinearMap.toMatrix_apply, coordBasis_apply]
    rfl
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h2, Matrix.det_one] at h3
  have h4 := h.det_pos
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.mpr h4)]
  field_simp
  linarith

/-- **The density of a star field is the norm of the metric**: if the operators of a star field in a
chart are the official Hodge stars of a metric, then its density in degree `k` is the official
squared norm of this metric, times the density `√ det g` of its volume. -/
theorem density_eq {ι : Type} [Fintype ι] {X : ChartAtlas ι d} (P : HodgeRiemann.StarField X)
    (σ : ι) {g : ChartMetric d}
    (hP : ∀ {k l : ℕ} (_ : k + l = 2 * d) (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
      alternating l (P.star σ z (f z)) = hodgeSign k •
        Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z)
    {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ} (hf : f z ∈ gr d k) :
    P.density σ k z (f z) =
      √(Matrix.of fun a b : Coord d => g.inner z (coordVec a) (coordVec b)).det *
        Published3.Manifold.formNormSq g (fun z => alternating k (f z)) z := by
  obtain ⟨G, hG, -, -⟩ := exists_isFrame g
  have h : P.star σ z = frameStar (G z) :=
    (hG z).eq_frameStar fun hkl f => hP hkl f z
  rw [(hG z).sqrt_det, (hG z).formNormSq_eq hf, ← top_mul_frameStar hf, ← h]
  rfl

/-! ### Star fields that are no Hodge stars -/

/-- The star operators of a star field may be multiplied by a positive constant in each degree, if
the constants of complementary degrees are inverse to each other. -/
theorem exists_rescale {ι : Type} [Fintype ι] {X : ChartAtlas ι d} (P : HodgeRiemann.StarField X)
    {m : ℕ → ℝ} (h0 : ∀ k, 0 < m k) (hm : ∀ k ≤ 2 * d, m (2 * d - k) * m k = 1) :
    ∃ Q : HodgeRiemann.StarField X, ∀ (σ : ι) (z : Fin d → ℂ) (k : ℕ), ∀ u ∈ gr d k,
      Q.star σ z u = m k • P.star σ z u := by
  let T : Form d →ₗ[ℝ] Form d :=
    { toFun := fun u S => m S.card * u S
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun r _ => funext fun _ => mul_left_comm _ r _ }
  have hT : ∀ {k : ℕ} {u : Form d}, u ∈ gr d k → T u = m k • u := fun {k u} hu =>
    HodgeRiemann.Form.ext fun S => by
      change m S.card * u S = m k * u S
      by_cases hS : S.card = k
      · rw [hS]
      · rw [hu S hS, mul_zero, mul_zero]
  have hstar : ∀ (σ : ι) (z : Fin d → ℂ) {k : ℕ} {u : Form d}, u ∈ gr d k →
      P.star σ z (T u) = m k • P.star σ z u := fun σ z k u hu => by
    rw [hT hu, map_smul]
  refine ⟨
    { star := fun σ z => (P.star σ z).comp T.toContinuousLinearMap
      contDiff := fun σ => (P.contDiff σ).clm_comp contDiff_const
      natural := fun σ τ z hz u => ?_
      mem_gr := fun σ z k u hu => ?_
      star_star := fun σ z u => ?_
      pairing_comm := fun σ z k a ha b hb => ?_
      pairing_pos := fun σ z k a ha ha0 => ?_ }, fun σ z k u hu => hstar σ z hu⟩
  · refine (P.natural σ τ z hz (T u)).trans (congrArg (P.star σ z) ?_)
    change pullback _ (T u) = T (pullback _ u)
    rw [← sum_smul_monomial u]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun S _ => congrArg _ ?_
    rw [hT (monomial_mem_gr S), hT (pullback_mem_gr _ (monomial_mem_gr S)), map_smul]
  · change P.star σ z (T u) ∈ _
    rw [hstar σ z hu]
    exact Submodule.smul_mem _ _ (P.mem_gr σ z k u hu)
  · change P.star σ z (T (P.star σ z (T u))) = _
    rw [← sum_smul_monomial u]
    simp only [map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hstar σ z (monomial_mem_gr S), map_smul, map_smul,
      hstar σ z (P.mem_gr σ z _ _ (monomial_mem_gr S)), P.star_star, smul_smul (m S.card),
      mul_comm (m S.card), hm _ (card_le_two_mul S), one_smul, smul_comm]
  · change top d (a * P.star σ z (T b)) = top d (b * P.star σ z (T a))
    rw [hstar σ z ha, hstar σ z hb, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
      P.pairing_comm σ z k a ha b hb]
  · change 0 < hodgeSign k * top d (a * P.star σ z (T a))
    rw [hstar σ z ha, mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos (h0 k) (P.pairing_pos σ z k a ha ha0)

/-- The square of the norm of the product of two coordinate covectors, by those of the covectors and
of their sum. -/
theorem formNormSq_mul (g : ChartMetric d) (z : Fin d → ℂ) (a b : Coord d) :
    4 * Published3.Manifold.formNormSq g (fun _ => alternating 2 (coordForm a * coordForm b)) z =
      4 * (Published3.Manifold.formNormSq g (fun _ => alternating 1 (coordForm a)) z *
        Published3.Manifold.formNormSq g (fun _ => alternating 1 (coordForm b)) z) -
      (Published3.Manifold.formNormSq g (fun _ => alternating 1 (coordForm a + coordForm b)) z -
        Published3.Manifold.formNormSq g (fun _ => alternating 1 (coordForm a)) z -
        Published3.Manifold.formNormSq g (fun _ => alternating 1 (coordForm b)) z) ^ 2 := by
  let _ : Bundle.RiemannianBundle (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin d → ℂ))
  let e (i : Fin (finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z))) : Fin d → ℂ :=
    stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) i
  have hone : ∀ u : Form d, Published3.Manifold.formNormSq g (fun _ => alternating 1 u) z =
      ∑ i, alternating 1 u ![e i] ^ 2 := fun u => by
    simp only [Published3.Manifold.formNormSq, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      Real.norm_eq_abs, sq_abs]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun t => congrArg (· ^ 2) ?_
    refine congrArg _ (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    rfl
  have htwo : Published3.Manifold.formNormSq g
      (fun _ => alternating 2 (coordForm a * coordForm b)) z =
        2⁻¹ * ∑ i, ∑ j, (coordFun a (e i) * coordFun b (e j) -
          coordFun a (e j) * coordFun b (e i)) ^ 2 := by
    simp only [Published3.Manifold.formNormSq, Nat.factorial_two, Nat.cast_ofNat, Real.norm_eq_abs,
      sq_abs]
    rw [← Fintype.sum_prod_type']
    refine congrArg _ (Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun t => ?_)
    rw [← alternating_coordForm_mul_coordForm]
    refine congrArg (· ^ 2) (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [hone, hone, hone, htwo]
  simp only [map_add, ContinuousAlternatingMap.add_apply, alternating_coordForm]
  have h1 : ∀ i j, (coordFun a (e i) * coordFun b (e j) - coordFun a (e j) * coordFun b (e i)) ^ 2 =
      coordFun a (e i) ^ 2 * coordFun b (e j) ^ 2 + coordFun b (e i) ^ 2 * coordFun a (e j) ^ 2 -
        2 * (coordFun a (e i) * coordFun b (e i) * (coordFun a (e j) * coordFun b (e j))) :=
    fun i j => by ring
  have h2 : ∀ i, (coordFun a (e i) + coordFun b (e i)) ^ 2 = coordFun a (e i) ^ 2 +
      coordFun b (e i) ^ 2 + 2 * (coordFun a (e i) * coordFun b (e i)) := fun i => by ring
  simp only [h1, Matrix.cons_val_zero, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **Not every star field is a Hodge star**: in complex dimension at least two every atlas with a
star field has a star field whose operators in a given chart are the Hodge stars of no metric. -/
theorem exists_ne_hodgeStar (hd : 2 ≤ d) {ι : Type} [Fintype ι] {X : ChartAtlas ι d}
    (P : HodgeRiemann.StarField X) (σ : ι) :
    ∃ Q : HodgeRiemann.StarField X, ¬ ∃ g : ChartMetric d,
      ∀ {k l : ℕ} (_ : k + l = 2 * d) (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
        alternating l (Q.star σ z (f z)) = hodgeSign k •
          Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z := by
  let m (k : ℕ) : ℝ := if k = 0 then 2 else if k = 2 * d then 2⁻¹ else 1
  obtain ⟨Q, hQ⟩ := exists_rescale P (m := m) (fun k => by
    change 0 < ite _ _ _
    split_ifs <;> norm_num) fun k hk => by
      change ite _ _ _ * ite _ _ _ = _
      split_ifs <;> first | omega | norm_num
  by_contra! h
  obtain ⟨g, hg⟩ := h P
  obtain ⟨g', hg'⟩ := h Q
  have hD {k : ℕ} {u : Form d} (hu : u ∈ gr d k) := density_eq P σ hg (f := fun _ => u) (z := 0) hu
  have hD' {k : ℕ} {u : Form d} (hu : u ∈ gr d k) :=
    density_eq Q σ hg' (f := fun _ => u) (z := 0) hu
  have hPQ {k : ℕ} {u : Form d} (hu : u ∈ gr d k) :
      Q.density σ k 0 u = m k * P.density σ k 0 u := by
    rw [HodgeRiemann.StarField.density, HodgeRiemann.StarField.density, hQ σ 0 k u hu,
      mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm]
  have hone : ∀ g : ChartMetric d,
      Published3.Manifold.formNormSq g (fun _ => alternating 0 (1 : Form d)) 0 = 1 := fun g => by
    have h := alternating_one (d := d)
    simp only [Published3.Manifold.formNormSq]
    rw [Fintype.sum_unique]
    refine (congrArg (fun x : ℝ => _ * ‖x‖ ^ 2) (alternating_one _)).trans ?_
    simp
  have hne : (1 : Form d) ≠ 0 := fun h => by
    have h1 := alternating_one (d := d) ![]
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hpos := (P.pairing_pos σ 0 0 1 one_mem_gr hne).trans_eq (hD one_mem_gr)
  have h0 := hPQ (one_mem_gr (d := d))
  rw [hD one_mem_gr, hD' one_mem_gr, hone, hone, mul_one, mul_one,
    show m 0 = 2 from if_pos rfl] at h0
  rw [hone, mul_one] at hpos
  have hN {k : ℕ} {u : Form d} (hk : m k = 1) (hu : u ∈ gr d k) :
      Published3.Manifold.formNormSq g (fun _ => alternating k u) 0 =
        2 * Published3.Manifold.formNormSq g' (fun _ => alternating k u) 0 := by
    have h := hPQ hu
    rw [hD hu, hD' hu, hk, one_mul, h0] at h
    exact mul_left_cancel₀ hpos.ne' (by linarith)
  have h1 : m 1 = 1 := (if_neg one_ne_zero).trans (if_neg (by omega))
  have h2 : m 2 = 1 := (if_neg two_ne_zero).trans (if_neg (by omega))
  let a : Coord d := toLex (⟨0, by omega⟩, 0)
  let b : Coord d := toLex (⟨0, by omega⟩, 1)
  have hab : coordForm a * coordForm b ∈ gr d 2 :=
    mul_mem_gr (coordForm_mem_gr a) (coordForm_mem_gr b)
  have hab0 : coordForm a * coordForm b ≠ 0 := fun h => by
    have h3 := alternating_coordForm_mul_coordForm a b (coordVec a) (coordVec b)
    rw [h, map_zero] at h3
    simp [coordFun_coordVec, a, b] at h3
  have hl := formNormSq_mul g 0 a b
  rw [hN h1 (coordForm_mem_gr a), hN h1 (coordForm_mem_gr b),
    hN h1 (add_mem (coordForm_mem_gr a) (coordForm_mem_gr b)), hN h2 hab] at hl
  have h3 := (P.pairing_pos σ 0 2 _ hab hab0).trans_eq (hD hab)
  rw [hN h2 hab] at h3
  have h4 : Published3.Manifold.formNormSq g'
      (fun _ => alternating 2 (coordForm a * coordForm b)) 0 = 0 := by
    linarith [formNormSq_mul g' 0 a b]
  rw [h4, mul_zero, mul_zero] at h3
  exact lt_irrefl _ h3

end Published3.Links.StarField
