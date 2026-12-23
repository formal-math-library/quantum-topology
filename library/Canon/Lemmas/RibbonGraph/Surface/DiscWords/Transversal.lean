/-
A function on space that vanishes on the ribbons of a diagram and has derivative one along their
framing vectors.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Param
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A coordinate transverse to the ribbons of a diagram

The framing of a diagram is a field along its ribbons that is nowhere tangent to them, so there
is a smooth function on space that vanishes on all ribbons and whose derivative along every
framing vector is `1`. Multiplied by a field of vectors, it turns the framing by that field
without moving a single point of the ribbons.

* `RibbonGraphB.exists_local_transversal`: the function near one point of a framed curve.
* `RibbonGraphB.Diagram.exists_transversal`: the function for all ribbons of a diagram.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

/-- Two independent vectors have continuous coordinate functionals. -/
theorem exists_dual_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v n : E} (h : LinearIndependent ℝ ![v, n]) :
    ∃ ℓ m : E →L[ℝ] ℝ, ℓ v = 1 ∧ ℓ n = 0 ∧ m v = 0 ∧ m n = 1 := by
  obtain ⟨ℓ, hℓ⟩ := ((Module.Basis.span h).coord 0).exists_extend
  obtain ⟨m, hm⟩ := ((Module.Basis.span h).coord 1).exists_extend
  have key : ∀ (f : E →ₗ[ℝ] ℝ) (i : Fin 2),
      f.comp (Submodule.span ℝ (range ![v, n])).subtype = (Module.Basis.span h).coord i →
      f v = (if (0 : Fin 2) = i then 1 else 0) ∧ f n = if (1 : Fin 2) = i then 1 else 0 := by
    intro f i hf
    have e : ∀ j : Fin 2, f (![v, n] j) = if j = i then 1 else 0 := fun j => by
      have e₁ : ((Module.Basis.span h j : Submodule.span ℝ (range ![v, n])) : E) = ![v, n] j :=
        Module.Basis.coe_span_apply h j
      rw [← e₁]
      refine (LinearMap.congr_fun hf _).trans ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact ⟨by simpa using e 0, by simpa using e 1⟩
  obtain ⟨h1, h2⟩ := key ℓ 0 hℓ
  obtain ⟨h3, h4⟩ := key m 1 hm
  exact ⟨ℓ.toContinuousLinearMap, m.toContinuousLinearMap, by simpa using h1, by simpa using h2,
    by simpa using h3, by simpa using h4⟩

/-- Near a point of a smooth curve with a vector field that is not tangent to it there is a
smooth function that vanishes on the nearby part of the curve and has derivative `1` along the
field. -/
theorem exists_local_transversal {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) {s : ℝ} (h : LinearIndependent ℝ ![deriv γ s, ν s]) :
    ∃ (δ : ℝ) (U : Set (ℝ × ℝ × ℝ)) (g : ℝ × ℝ × ℝ → ℝ), 0 < δ ∧ IsOpen U ∧ γ s ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧
      ∀ t, |t - s| < δ → γ t ∈ U → g (γ t) = 0 ∧ fderiv ℝ g (γ t) (ν t) = 1 := by
  obtain ⟨ℓ, m, hℓv, hℓn, hmv, hmn⟩ := exists_dual_pair h
  have hu : ContDiff ℝ ∞ fun t => ℓ (γ t) := ℓ.contDiff.comp hγ
  have hd : deriv (fun t => ℓ (γ t)) s ≠ 0 := by
    have hγd : HasDerivAt γ (deriv γ s) s := (hγ.differentiable (by simp) s).hasDerivAt
    rw [show deriv (fun t => ℓ (γ t)) s = ℓ (deriv γ s) from
      (ℓ.hasFDerivAt.comp_hasDerivAt s hγd).deriv, hℓv]
    exact one_ne_zero
  obtain ⟨ε, hε, V, hV, σ, hσ, hσu⟩ :=
    IsotopyExtension.exists_local_inverse_of_deriv_ne_zero hu hd
  have hU₁ : IsOpen (ℓ ⁻¹' V) := hV.preimage ℓ.continuous
  have hmem : ∀ t, |t - s| < ε → γ t ∈ ℓ ⁻¹' V := fun t ht => (hσu t ht).1
  have hs0 : |s - s| < ε := by simpa using hε
  -- the function before normalisation
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ × ℝ × ℝ → ℝ, φ = fun x => m x - m (γ (σ (ℓ x))) := ⟨_, rfl⟩
  have hσℓ : ContDiffOn ℝ ∞ (fun x => σ (ℓ x)) (ℓ ⁻¹' V) :=
    hσ.comp ℓ.contDiff.contDiffOn fun x hx => hx
  have hφc : ContDiffOn ℝ ∞ φ (ℓ ⁻¹' V) := by
    rw [hφ]
    exact m.contDiff.contDiffOn.sub ((m.contDiff.comp hγ).comp_contDiffOn hσℓ)
  obtain ⟨den, hden⟩ : ∃ den : ℝ × ℝ × ℝ → ℝ, den = fun x => fderiv ℝ φ x (ν (σ (ℓ x))) :=
    ⟨_, rfl⟩
  have hdenc : ContDiffOn ℝ ∞ den (ℓ ⁻¹' V) := by
    rw [hden]
    exact (hφc.fderiv_of_isOpen hU₁ (m := ∞) (by simp)).clm_apply (hν.comp_contDiffOn hσℓ)
  have hden1 : den (γ s) = 1 := by
    have hσd : HasDerivAt σ (deriv σ (ℓ (γ s))) (ℓ (γ s)) :=
      (((hσ.contDiffAt (hV.mem_nhds (hσu s hs0).1)).differentiableAt (by simp))).hasDerivAt
    have hψ : HasDerivAt (fun r => m (γ (σ r))) (deriv (fun r => m (γ (σ r))) (ℓ (γ s)))
        (ℓ (γ s)) :=
      (m.differentiableAt.comp _ ((hγ.differentiable (by simp) _).comp _
        hσd.differentiableAt)).hasDerivAt
    have hφd : HasFDerivAt φ
        (m - (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (deriv (fun r => m (γ (σ r))) (ℓ (γ s)))).comp ℓ) (γ s) := by
      rw [hφ]
      exact m.hasFDerivAt.sub (hψ.hasFDerivAt.comp (γ s) ℓ.hasFDerivAt)
    rw [hden]
    show fderiv ℝ φ (γ s) (ν (σ (ℓ (γ s)))) = 1
    rw [hφd.fderiv, (hσu s hs0).2]
    simp [hℓn, hmn]
  obtain ⟨U, hU⟩ : ∃ U, U = (ℓ ⁻¹' V) ∩ den ⁻¹' {0}ᶜ := ⟨_, rfl⟩
  have hUo : IsOpen U := hU ▸ hdenc.continuousOn.isOpen_inter_preimage hU₁ isOpen_compl_singleton
  refine ⟨ε, U, fun x => φ x / den x, hε, hUo, ?_, ?_, ?_⟩
  · rw [hU]
    exact ⟨hmem s hs0, by simp [hden1]⟩
  · exact (hφc.mono (hU ▸ inter_subset_left)).div (hdenc.mono (hU ▸ inter_subset_left))
      fun x hx => by
        rw [hU] at hx
        exact hx.2
  · intro t ht htU
    have htU' : γ t ∈ (ℓ ⁻¹' V) ∩ den ⁻¹' {0}ᶜ := hU ▸ htU
    have h0 : φ (γ t) = 0 := by
      simp only [hφ]
      rw [(hσu t ht).2, sub_self]
    refine ⟨by simp [h0], ?_⟩
    have h1 : DifferentiableAt ℝ φ (γ t) :=
      (hφc.contDiffAt (hU₁.mem_nhds htU'.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun x => (den x)⁻¹) (γ t) :=
      ((hdenc.contDiffAt (hU₁.mem_nhds htU'.1)).differentiableAt (by simp)).inv htU'.2
    have h3 : den (γ t) = fderiv ℝ φ (γ t) (ν t) := by
      simp only [hden]
      rw [(hσu t ht).2]
    simp only [div_eq_mul_inv]
    rw [fderiv_fun_mul h1 h2, h0]
    simp only [zero_smul, zero_add, smul_apply, smul_eq_mul]
    rw [← h3, inv_mul_cancel₀ htU'.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- Every point of a ribbon of a diagram has an open neighbourhood with a smooth function that
vanishes on the ribbons there and has derivative `1` along their framing vectors. -/
theorem exists_transversal_near (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (g : ℝ × ℝ × ℝ → ℝ), IsOpen U ∧ D.strand r s ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ ∀ r' : Fin D.graph.ribbons, ∀ t ∈ Icc (0 : ℝ) 1, D.strand r' t ∈ U →
        g (D.strand r' t) = 0 ∧ fderiv ℝ g (D.strand r' t) (D.framing r' t) = 1 := by
  obtain ⟨δ, U, g, hδ, hUo, hsU, hg, hgt⟩ := exists_local_transversal (D.strand_contDiff r)
    (D.framing_contDiff r) (D.framing_independent r s hs)
  -- the parameters at which the ribbons are near the given parameter
  obtain ⟨N, hN⟩ : ∃ N : Fin D.graph.ribbons → Set ℝ, N = fun r' => {t | r' = r ∧
      ∃ k : ℤ, (k = 0 ∨ D.graph.annular r = true) ∧ |t + k - s| < δ} := ⟨_, rfl⟩
  have hNo : ∀ r', IsOpen (N r') := by
    intro r'
    rw [hN, isOpen_iff_mem_nhds]
    rintro t ⟨e, k, hk, hlt⟩
    have : IsOpen {t' : ℝ | |t' + k - s| < δ} :=
      isOpen_lt ((continuous_id.add continuous_const).sub continuous_const).abs continuous_const
    filter_upwards [this.mem_nhds hlt] with t' ht'
    exact ⟨e, k, hk, ht'⟩
  obtain ⟨F, hF⟩ : ∃ F : Set (ℝ × ℝ × ℝ), F = ⋃ r', D.strand r' '' (Icc (0 : ℝ) 1 \ N r') :=
    ⟨_, rfl⟩
  have hFc : IsClosed F := hF ▸ isClosed_iUnion_of_finite fun r' =>
    ((isCompact_Icc.diff (hNo r')).image (D.strand_contDiff r').continuous).isClosed
  have hsF : D.strand r s ∉ F := by
    rw [hF]
    simp only [mem_iUnion, mem_image, not_exists, not_and]
    rintro r' t ⟨ht, htN⟩ e
    refine htN ?_
    rw [hN]
    obtain ⟨rfl, h'⟩ := D.strand_injective r' r t s ht hs e
    rcases h' with rfl | ⟨han, h'⟩
    · exact ⟨rfl, 0, Or.inl rfl, by simpa using hδ⟩
    · rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h' with h' | h'
      · refine ⟨rfl, -1, Or.inr han, ?_⟩
        rw [show t + ((-1 : ℤ) : ℝ) - s = 0 by push_cast; linarith]
        simpa using hδ
      · refine ⟨rfl, 1, Or.inr han, ?_⟩
        rw [show t + ((1 : ℤ) : ℝ) - s = 0 by push_cast; linarith]
        simpa using hδ
  refine ⟨U \ F, g, hUo.sdiff hFc, ⟨hsU, hsF⟩, hg.mono sdiff_subset, ?_⟩
  rintro r' t ht ⟨htU, htF⟩
  have htN : t ∈ N r' := by
    by_contra h'
    exact htF (hF ▸ mem_iUnion.2 ⟨r', mem_image_of_mem _ ⟨ht, h'⟩⟩)
  rw [hN] at htN
  obtain ⟨rfl, k, hk, hlt⟩ := htN
  have e : D.strand r' (t + k) = D.strand r' t ∧ D.framing r' (t + k) = D.framing r' t := by
    rcases hk with rfl | hk
    · simp
    · exact ⟨D.strand_add_intCast hk t k, D.framing_add_intCast hk t k⟩
  have := hgt (t + k) hlt (by rw [e.1]; exact htU)
  rwa [e.1, e.2] at this

/-- **A coordinate transverse to the ribbons.** There is a smooth function on space that
vanishes at every point of every ribbon of a diagram and has derivative `1` along the framing
vector there. -/
theorem exists_transversal (D : Diagram A B) :
    ∃ μ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ∀ r : Fin D.graph.ribbons, ∀ s ∈ Icc (0 : ℝ) 1,
      μ (D.strand r s) = 0 ∧ fderiv ℝ μ (D.strand r s) (D.framing r s) = 1 := by
  classical
  choose U g hUo hmem hg hgr using fun q : Fin D.graph.ribbons × Icc (0 : ℝ) 1 =>
    D.exists_transversal_near q.1 q.2.2
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ × ℝ), K = ⋃ r, D.strand r '' Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ isCompact_iUnion fun r =>
    isCompact_Icc.image (D.strand_contDiff r).continuous
  have hcov : K ⊆ ⋃ q, U q := by
    rw [hK]
    simp only [iUnion_subset_iff, image_subset_iff]
    exact fun r s hs => mem_iUnion.2 ⟨(r, ⟨s, hs⟩), hmem (r, ⟨s, hs⟩)⟩
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover U hUo hcov
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ × ℝ) hKc.isClosed
    (fun i : T => U i.1) (fun i => hUo i.1) (by
      intro x hx
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hT hx)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hxq⟩)
  have hfc : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (f i).contMDiff.contDiff
  have hterm : ∀ i : T, ContDiff ℝ ∞ fun x => f i x * g i.1 x := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (f i)
    · exact (hfc i).contDiffAt.mul ((hg i.1).contDiffAt ((hUo i.1).mem_nhds (hf i hx)))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  refine ⟨fun x => ∑ i : T, f i x * g i.1 x, ContDiff.sum fun i _ => hterm i, fun r s hs => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = D.strand r s := ⟨_, rfl⟩
  rw [← hx]
  have hxK : x ∈ K := hK ▸ mem_iUnion.2 ⟨r, hx ▸ mem_image_of_mem _ hs⟩
  have key : ∀ i : T, f i x * g i.1 x = 0 ∧
      fderiv ℝ (fun y => f i y * g i.1 y) x (D.framing r s) = f i x := by
    intro i
    by_cases hi : x ∈ tsupport (f i)
    · obtain ⟨h0, h1⟩ := hgr i.1 r s hs (hx ▸ hf i hi)
      rw [← hx] at h0 h1
      refine ⟨by simp [h0], ?_⟩
      rw [fderiv_fun_mul ((hfc i).differentiable (by simp) x)
        (((hg i.1).contDiffAt ((hUo i.1).mem_nhds (hf i hi))).differentiableAt (by simp))]
      simp [h0, h1]
    · have hev : (fun y => f i y * g i.1 y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hi] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      refine ⟨hev.self_of_nhds, ?_⟩
      rw [hev.fderiv_eq, image_eq_zero_of_notMem_tsupport hi]
      simp
  refine ⟨Finset.sum_eq_zero fun i _ => (key i).1, ?_⟩
  rw [fderiv_fun_sum fun i _ => (hterm i).differentiable (by simp) x]
  simp only [FunLike.coe_sum, Finset.sum_apply, (key _).2]
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one hxK

end Diagram

end RibbonGraphB

end
