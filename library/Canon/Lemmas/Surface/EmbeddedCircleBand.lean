/-
Embedded circles of a surface as loops, and embedded annuli about them.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.CircleImmersion
import Canon.Lemmas.Surface.OddCrossingSides
import Canon.Lemmas.Surface.OpenBand
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Embedded circles in surfaces

A smooth embedding of the circle in a surface, read at `exp (2 π i t)`, is a loop in the sense of
`Skein.KCF.IsLoop`, and transverse embeddings give transverse loops.  So an embedded circle in an
open set of an oriented surface is the core of a smoothly embedded open annulus in the set, and
does not separate a connected open set when another one crosses it in it an odd number of times.

## Main results

* `Surface.EmbeddedCircle.exists_annulus_subset`
* `Surface.EmbeddedCircle.isConnected_diff_range_of_odd`
-/

open Set Function Module Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.EmbeddedCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [TopologicalSpace F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F] {γ g : Circle → F}

/-- The curve `γ` read at `exp (2 π i t)`. -/
def unitCurve (γ : Circle → F) (t : ℝ) : F :=
  γ (Circle.exp (2 * π * t))

omit [FiniteDimensional ℝ E] in
/-- An embedded circle is a loop of period one. -/
theorem isLoop_unitCurve (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ) :
    Skein.KCF.IsLoop 𝓘(ℝ, E) (unitCurve γ) := by
  obtain ⟨hc, -, hd, hi⟩ := hγ.comp_circleExp (by simp)
  refine ⟨hc.comp (contDiff_const.mul contDiff_id).contMDiff, fun t => ?_,
    fun t => CircleImmersion.mfderiv_comp_mul_ne_zero hc (by positivity) (hd _),
    fun t t' h => ?_, fun _ => BoundarylessManifold.isInteriorPoint⟩
  · show γ (Circle.exp _) = γ (Circle.exp _)
    rw [mul_add, mul_one, Circle.periodic_exp]
  · obtain ⟨k, hk⟩ := hi (2 * π * t) (2 * π * t') h
    refine ⟨-k, mul_left_cancel₀ (a := 2 * π) (by positivity) ?_⟩
    push_cast
    linarith [hk]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  [TopologicalSpace F] [NormedAddCommGroup E] in
/-- A circle and its curve have the same points. -/
theorem range_unitCurve (γ : Circle → F) : range (unitCurve γ) = range γ := by
  refine (range_comp_subset_range (fun t : ℝ => Circle.exp (2 * π * t)) γ).antisymm ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  show γ (Circle.exp (2 * π * _)) = γ z
  rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Circle.exp_arg]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ F] in
/-- The image of the differential of a circle is spanned by the velocity of its curve. -/
theorem range_mfderiv_eq_span (hγ : MDifferentiable (𝓡 1) 𝓘(ℝ, E) γ) {s : ℝ}
    (hv : Skein.KCF.velocity 𝓘(ℝ, E) (unitCurve γ) s ≠ 0) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, E) γ (Circle.exp (2 * π * s))).toLinearMap =
      ℝ ∙ Skein.KCF.velocity 𝓘(ℝ, E) (unitCurve γ) s := by
  set A : EuclideanSpace ℝ (Fin 1) →L[ℝ] E := mfderiv (𝓡 1) 𝓘(ℝ, E) γ (Circle.exp (2 * π * s))
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) s :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
      (n := 1) one_ne_zero
  have hcomp : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (unitCurve γ) s : ℝ →L[ℝ] E) = A.comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) s :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    mfderiv_comp (f := fun t : ℝ => Circle.exp (2 * π * t)) s (hγ _) hp
  have hmem : Skein.KCF.velocity 𝓘(ℝ, E) (unitCurve γ) s ∈
      LinearMap.range (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] E) :=
    ⟨(mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) s :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 1, (congrArg (fun B : ℝ →L[ℝ] E => B 1) hcomp).symm⟩
  refine (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
    ?_).symm
  rw [finrank_span_singleton hv]
  exact (LinearMap.finrank_range_le _).trans (by simp)

omit [FiniteDimensional ℝ E] in
/-- Transverse circles have transverse curves. -/
theorem isTransverseAt_unitCurve (hE : finrank ℝ E = 2)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ g)
    (h : Manifold.IsTransverse (𝓡 1) 𝓘(ℝ, E) (𝓡 1) γ g) {s t : ℝ}
    (hst : unitCurve γ s = unitCurve g t) :
    Skein.KCF.IsTransverseAt 𝓘(ℝ, E) (unitCurve γ) (unitCurve g) s t := by
  have hvγ : Skein.KCF.velocity 𝓘(ℝ, E) (unitCurve γ) s ≠ 0 := fun h0 =>
    (isLoop_unitCurve hγ).mfderiv_ne_zero s (ContinuousLinearMap.ext_ring h0)
  have hvg : Skein.KCF.velocity 𝓘(ℝ, E) (unitCurve g) t ≠ 0 := fun h0 =>
    (isLoop_unitCurve hg).mfderiv_ne_zero t (ContinuousLinearMap.ext_ring h0)
  obtain ⟨hdγ, hdg, hsup⟩ := h (Circle.exp (2 * π * s)) (mem_univ _) (Circle.exp (2 * π * t)) hst
  have htop : ⊤ ≤ Submodule.span ℝ (range ![Skein.KCF.velocity 𝓘(ℝ, E) (unitCurve γ) s,
      Skein.KCF.velocity 𝓘(ℝ, E) (unitCurve g) t]) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
      Submodule.span_insert]
    have h1 := range_mfderiv_eq_span (hγ.contMDiff.mdifferentiable (by simp)) hvγ
    have h2 := range_mfderiv_eq_span (hg.contMDiff.mdifferentiable (by simp)) hvg
    exact (hsup.symm.trans (congrArg₂ (· ⊔ ·) h1 h2)).le
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank htop (by simp [hE])
  exact LinearIndependent.pair_iff.1 hli

variable [T2Space F]

/-- **Annular neighbourhood.** An embedded circle in an open set of an oriented surface is the
central circle of a smoothly embedded open annulus in the set. -/
theorem exists_annulus_subset (hE : finrank ℝ E = 2) (o : Manifold.Orientation 𝓘(ℝ, E) F)
    {U : Set F} (hU : IsOpen U) (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ)
    (hγU : range γ ⊆ U) :
    ∃ e : Circle × ℝ → F, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ e ∧
      range e ⊆ U ∧ ∀ z, e (z, 0) = γ z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨τ, hsm, hper, hinj, hbij, -, hcore, hτU⟩ :=
    exists_openBand_subset hE o hU (isLoop_unitCurve hγ) (by rwa [range_unitCurve])
  have h2π : (2 * π) ≠ 0 := by positivity
  set e : Circle × ℝ → F := fun p => τ (Complex.arg (p.1 : ℂ) / (2 * π), p.2) with he
  set P : ℝ × ℝ → Circle × ℝ := fun q => (Circle.exp (2 * π * q.1), q.2) with hP
  have heP : e ∘ P = τ := funext fun q => AnnulusExtension.band_eq_of_circleExp_eq hper (by
    simp only [hP]
    rw [mul_div_cancel₀ _ h2π, Circle.exp_arg]) q.2
  have hes : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ e := by
    intro p
    set σ : Circle × ℝ → ℝ × ℝ := fun q => (Manifold.circleSection p.1 q.1 / (2 * π), q.2) with hσ
    have hsec : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ σ p :=
      (((contDiff_id.div_const (2 * π)).contMDiff.contMDiffAt).comp p
        ((Manifold.contMDiffAt_circleSection p.1).comp p contMDiffAt_fst)).prodMk_space
        contMDiffAt_snd
    have heq : e = τ ∘ σ := funext fun q => AnnulusExtension.band_eq_of_circleExp_eq hper (by
      rw [mul_div_cancel₀ _ h2π, mul_div_cancel₀ _ h2π, Circle.exp_arg,
        Manifold.circleExp_circleSection]) q.2
    rw [heq]
    exact (hsm _).comp p hsec
  have hsurj : ∀ p, ∃ q, P q = p := fun p => ⟨(Complex.arg (p.1 : ℂ) / (2 * π), p.2), by
    simp only [hP]
    rw [mul_div_cancel₀ _ h2π, Circle.exp_arg]⟩
  have hed : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) e p) := by
    intro p
    obtain ⟨q, rfl⟩ := hsurj p
    have hPs : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ P :=
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
        contDiff_snd.contMDiff
    have hc := mfderiv_comp q (hes.mdifferentiableAt (by simp)) (hPs.mdifferentiableAt (by simp))
    rw [heP] at hc
    have hs : Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) e (P q)) := by
      have := (hbij q).2
      rw [hc] at this
      exact Surjective.of_comp (g := mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) P q) this
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = finrank ℝ E := by
      rw [hE, finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩
  have hei : Injective e := fun p p' h => by
    obtain ⟨h2, k, hk⟩ := hinj _ _ h
    refine Prod.ext ?_ h2
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg p'.1]
    refine (Circle.exp_eq_exp.2 ⟨k, ?_⟩).symm
    simp only at hk
    field_simp at hk
    linarith
  have hopen : IsOpenMap e := by
    intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hes y) (hed p)
    refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hW) inter_subset_left).mem_nhds ⟨p, ⟨hpΦ, hp⟩, (hΦ hpΦ).symm⟩) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr.2, hΦ hr.1⟩
  refine ⟨e, ⟨?_, (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hes.continuous hei
    hopen).isEmbedding⟩, (range_comp_subset_range _ τ).trans hτU, fun z => ?_⟩
  · have hM : IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (Circle × ℝ) := inferInstance
    have hinjd := fun p => (hed p).1
    simp only [← modelWithCornersSelf_prod] at hes hinjd hM ⊢
    exact @Manifold.isImmersion_of_injective_mfderiv (EuclideanSpace ℝ (Fin 1) × ℝ) E _ _ _ _ _ _
      (Circle × ℝ) F _ (prodChartedSpace _ _ _ _) _ _ ∞ hM _ (by simp) _ hes hinjd
  · show τ (_, 0) = γ z
    rw [hcore, unitCurve, mul_div_cancel₀ _ h2π, Circle.exp_arg]

/-- **A circle crossed oddly does not separate.** -/
theorem isConnected_diff_range_of_odd (hE : finrank ℝ E = 2)
    (o : Manifold.Orientation 𝓘(ℝ, E) F) {U : Set F} (hU : IsOpen U) (hc : IsConnected U)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ g) (hγU : range γ ⊆ U) (hgU : range g ⊆ U)
    (ht : Manifold.IsTransverse (𝓡 1) 𝓘(ℝ, E) (𝓡 1) γ g)
    (hfin : (range γ ∩ range g).Finite) (hodd : Odd (range γ ∩ range g).ncard) :
    IsConnected (U \ range γ) := by
  refine ⟨?_, ?_⟩
  · have hinf : (range g).Infinite := by
      refine Infinite.mono (image_subset_range g (Circle.exp '' Ioo 0 π)) ?_
      refine ((Ioo_infinite pi_pos).image ?_).image hg.isEmbedding.injective.injOn
      intro a ha b hb h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have h1 : (-1 : ℝ) < m := by nlinarith [ha.1, ha.2, hb.1, hb.2, pi_pos]
      have h2 : (m : ℝ) < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2, pi_pos]
      have h1' : -1 < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      rw [hm, show m = 0 by omega, Int.cast_zero, zero_mul, add_zero]
    obtain ⟨x, hx, hxγ⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨x, hgU hx, fun h => hxγ ⟨h, hx⟩⟩
  · have h := Surface.isPreconnected_diff_range_of_odd (γ := unitCurve γ) (g := unitCurve g) hE o
      hU hc.isPreconnected (isLoop_unitCurve hγ) (isLoop_unitCurve hg) (by rwa [range_unitCurve])
      (by rwa [range_unitCurve]) (fun s t hst => isTransverseAt_unitCurve hE hγ hg ht hst)
      (by rwa [range_unitCurve, range_unitCurve])
    rwa [range_unitCurve] at h

end Surface.EmbeddedCircle
