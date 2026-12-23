import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# Paths in the points of a link

A path in the points of a link is read in the parameter of one component, and this reading
increases when the path moves forwards along the link.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.Link

variable (L : Link) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} {k : Fin L.numComponents}

/-- A path in the points of a link is continuously read in the parameter of the component of any
of its points, with any parameter of that point prescribed. -/
theorem exists_lift {a₀ s : ℝ} (ha₀ : a₀ ∈ Icc a b) (hγ : ContinuousOn γ (Icc a b))
    (h : ∀ t ∈ Icc a b, γ t ∈ L.image) (h₀ : L.curve k s = γ a₀) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a b) ∧ φ a₀ = s ∧ ∀ t ∈ Icc a b, L.curve k (φ t) = γ t := by
  have hab : a ≤ b := ha₀.1.trans ha₀.2
  obtain ⟨m, hm⟩ := L.exists_subset_range (isPreconnected_Icc.image γ hγ)
    ⟨_, a₀, ha₀, rfl⟩ (image_subset_iff.2 h)
  obtain rfl : m = k := by
    obtain ⟨u, hu⟩ := hm ⟨a₀, ha₀, rfl⟩
    exact (L.eq_imp _ _ _ _ (hu.trans h₀.symm)).1
  set G : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 3) := (L.periodic m).lift with hG
  have hGc : Continuous G := (L.smooth m).continuous.quotient_liftOn' _
  have hGi : Injective G := fun x y => by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      intro hxy
      obtain ⟨n, hn⟩ := (L.eq_imp m m x y hxy).2
      exact (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨n, by rw [hn, zsmul_one]; ring⟩))
  have hemb := (hGc.isClosedEmbedding hGi).isEmbedding
  have hmem : ∀ t, γ (projIcc a b hab t) ∈ range G := fun t => by
    obtain ⟨w, hw⟩ := hm ⟨_, (projIcc a b hab t).2, rfl⟩
    exact ⟨(w : AddCircle (1 : ℝ)), hw⟩
  choose f hf using hmem
  have hfc : Continuous f := hemb.continuous_iff.2 (by
    rw [show G ∘ f = fun t => γ (projIcc a b hab t) from funext hf]
    exact hγ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => Subtype.prop _)
  have hproj : ∀ t ∈ Icc a b, (projIcc a b hab t : ℝ) = t := fun t ht => by
    rw [projIcc_of_mem _ ht]
  have hs : ((s : ℝ) : AddCircle (1 : ℝ)) = f a₀ := hGi (by
    rw [hf a₀, hproj a₀ ha₀]
    exact h₀)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨f, hfc⟩ a₀ s hs
  refine ⟨F, F.continuous.continuousOn, hF0, fun t ht => ?_⟩
  conv_rhs => rw [← hproj t ht, ← hf t,
    show f t = ((F t : ℝ) : AddCircle (1 : ℝ)) from (congrFun hF t).symm]
  rfl

variable {L}

/-- The parameter of a path in a link increases when the path moves forwards along the link. -/
theorem strictMonoOn_lift {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc a b))
    (hφ : ∀ t ∈ Icc a b, L.curve k (φ t) = γ t)
    (hd : ∀ t ∈ Ioo a b, ∃ r : ℝ, 0 < r ∧ HasDerivAt γ (r • deriv (L.curve k) (φ t)) t) :
    StrictMonoOn φ (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun t ht => ?_
  rw [interior_Icc] at ht
  obtain ⟨r, hr, hγ⟩ := hd t ht
  obtain ⟨U, hU, τ, hτ, hinv⟩ := exists_local_inverse (L.smooth k) (L.deriv_ne_zero k (φ t))
  rw [hφ t (Ioo_subset_Icc_self ht)] at hU
  have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have heq : φ =ᶠ[𝓝 t] τ ∘ γ := by
    filter_upwards [(hc.continuousAt hnhds).eventually hinv, hnhds] with u hu huI
    rw [Function.comp_apply, ← hφ u huI]
    exact hu.2.symm
  have hφd : DifferentiableAt ℝ φ t :=
    (((hτ.contDiffAt hU).differentiableAt (by simp)).comp t hγ.differentiableAt).congr_of_eventuallyEq
      heq
  have hcomp : HasDerivAt γ (deriv φ t • deriv (L.curve k) (φ t)) t :=
    ((((L.smooth k).differentiable (by simp) (φ t)).hasDerivAt).scomp t
      hφd.hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [hnhds] with u hu using (hφ u hu).symm)
  rw [smul_left_injective ℝ (L.deriv_ne_zero k (φ t)) (hcomp.unique hγ)]
  exact hr

end Canon.Link
