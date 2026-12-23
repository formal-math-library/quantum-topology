import Canon.Lemmas.Manifold.DeRhamPeriods.Flattening

/-!
# Integrals over the homotopy to the flattened simplices

The homotopy from a simplex `σ : Δᵏ → M` to its flattening consists of simplices `σ ∘ φ` with smooth
maps `φ : Δᵏ⁺¹ → Δᵏ`. If `σ` is smooth on the closed simplex, so are they, and a form of degree
`k + 1` has integral zero over them, since their differentials have rank at most `k`.

## Main results

* `Manifold.DeRhamPeriods.formIntegral_flattenHomotopy`: forms have integral zero over it.
* `Manifold.DeRhamPeriods.formIntegral_flattenChain`: integrals do not change under the flattening.
-/

open Finsupp MeasureTheory Set SingularSubdivision
open scoped ContDiff Manifold Topology

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

/-- The map between standard simplices is smooth. -/
def IsSmoothSimplexMap {m k : ℕ} (φ : C(Splx m, Splx k)) : Prop :=
  ∃ h : (Fin (m + 1) → ℝ) → Fin (k + 1) → ℝ,
    ContDiffOn ℝ ∞ h (stdSimplex ℝ (Fin (m + 1))) ∧ ∀ t : Splx m, h t = φ t

/-- The linear extension of an affine map between standard simplices is smooth. -/
theorem contDiff_affine {m k : ℕ} (w : Fin (m + 1) → Splx k) :
    ContDiff ℝ ∞ fun x : Fin (m + 1) → ℝ => fun l => ∑ i, x i * (w i : Fin (k + 1) → ℝ) l :=
  contDiff_pi.2 fun _ => ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const

/-- An affine map between standard simplices is smooth. -/
theorem isSmoothSimplexMap_affine {m k : ℕ} (w : Fin (m + 1) → Splx k) :
    IsSmoothSimplexMap (SingularSubdivision.affine w) :=
  ⟨_, (contDiff_affine w).contDiffOn, fun _ => rfl⟩

/-- The simplices of the homotopy to the flattening are smooth. -/
theorem isSmoothSimplexMap_flattenPrism {m : ℕ} (k : ℕ) (w : Fin (m + 1) → Splx (k + 1 + k)) :
    IsSmoothSimplexMap ((flattenPrism k).comp (SingularSubdivision.affine w)) := by
  let a : (Fin (m + 1) → ℝ) → Fin (k + 1 + k + 1) → ℝ := fun x l =>
    ∑ i, x i * (w i : Fin (k + 1 + k + 1) → ℝ) l
  let c : (Fin (k + 1 + k + 1) → ℝ) → Fin (k + 1) → ℝ := fun x l => ∑ i, x i *
    (vertices k (Sum.elim id id ((finSumFinEquiv (m := k + 1) (n := k + 1)).symm i)) :
      Fin (k + 1) → ℝ) l
  have ha : ContDiff ℝ ∞ a := contDiff_affine w
  have hc : ContDiff ℝ ∞ (c ∘ a) := (contDiff_affine _).comp ha
  have hs : ContDiff ℝ ∞ (secondWeight k ∘ a) := by
    refine ContDiff.comp (g := secondWeight k) ?_ ha
    exact ContDiff.sum fun l _ => (contDiff_apply ℝ ℝ l).mul contDiff_const
  exact ⟨fun x => (1 - secondWeight k (a x)) • c (a x) +
      secondWeight k (a x) • flattenVec (c (a x)),
    ((contDiff_const.sub hs).smul hc).contDiffOn.add (hs.contDiffOn.smul
      ((contDiffOn_flattenVec k).comp hc.contDiffOn fun x hx =>
        (collapse k (SingularSubdivision.affine w ⟨x, hx⟩)).2.2.trans_ne one_ne_zero)),
    fun _ => rfl⟩

/-- The simplices of the homotopy to the flattening of a chain are those of the chain, composed with
smooth maps of simplices. -/
theorem exists_comp_of_mem_support_flattenHomotopy {X : Type u} [TopologicalSpace X] {k : ℕ}
    {c : SChain X k} {τ : C(Splx (k + 1), X)} (hτ : τ ∈ (flattenHomotopy X k c).support) :
    ∃ σ ∈ c.support, ∃ φ : C(Splx (k + 1), Splx k), IsSmoothSimplexMap φ ∧ τ = σ.comp φ := by
  classical
  suffices h : flattenHomotopy X k c ∈ supported ℤ ℤ {τ | ∃ σ ∈ c.support,
      ∃ φ : C(Splx (k + 1), Splx k), IsSmoothSimplexMap φ ∧ τ = σ.comp φ} from h hτ
  rw [flattenHomotopy, prismChain, linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ fun τ hτ => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact ⟨σ, hσ, _, isSmoothSimplexMap_flattenPrism k w, ContinuousMap.comp_assoc _ _ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k m : ℕ}

/-- A simplex that is smooth on the closed simplex, composed with a smooth map of simplices, is
smooth on the closed simplex. -/
theorem IsClassWithinSimplex.comp {σ : C(Splx k, M)} (hσ : IsClassWithinSimplex I ∞ σ)
    {φ : C(Splx m, Splx k)} (hφ : IsSmoothSimplexMap φ) : IsClassWithinSimplex I ∞ (σ.comp φ) := by
  obtain ⟨h, hh, hhφ⟩ := hφ
  obtain ⟨g, hg, hgσ⟩ := hσ
  refine ⟨g ∘ h, hg.comp hh.contMDiffOn fun x hx => ?_,
    fun t => (congrArg g (hhφ t)).trans (hgσ (φ t))⟩
  rw [mem_preimage, show h x = (φ ⟨x, hx⟩).1 from hhφ ⟨x, hx⟩]
  exact (φ ⟨x, hx⟩).2

/-- The reading in affine coordinates of a simplex that is smooth on the closed simplex is
differentiable within the affine simplex. -/
theorem IsClassWithinSimplex.mdifferentiableWithinAt_readAffine {σ : C(Splx k, M)}
    (hσ : IsClassWithinSimplex I ∞ σ) {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) :
    MDifferentiableWithinAt 𝓘(ℝ, Fin k → ℝ) I (readAffine σ) (affineSimplex k) x := by
  obtain ⟨g, hg, hgσ⟩ := hσ
  have h : ∀ y ∈ affineSimplex k, readAffine σ y =
      (g ∘ fun y => (Fin.cons (1 - ∑ j, y j) y : Fin (k + 1) → ℝ)) y := fun y hy =>
    (readAffine_of_mem σ hy).trans (hgσ (affineSimplex.toStdSimplex ⟨y, hy⟩)).symm
  exact (((hg.mdifferentiableOn (by simp)).comp
    ((AffineSimplex.contDiff_cons k).contMDiff.mdifferentiable (by simp)).mdifferentiableOn
      fun y hy => (affineSimplex.toStdSimplex ⟨y, hy⟩).2) x hx).congr h (h x hx)

/-- A form of degree `k + 1` has integral zero over a simplex of dimension `k + 1` that factors
through a simplex of dimension `k`. -/
theorem IsClassWithinSimplex.formIntegral_comp_eq_zero {σ : C(Splx k, M)}
    (hσ : IsClassWithinSimplex I ∞ σ) {φ : C(Splx (k + 1), Splx k)} (hφ : IsSmoothSimplexMap φ)
    (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) (a : ℤ) :
    formIntegral I η (single (σ.comp φ) a) = 0 := by
  obtain ⟨h, hh, hhφ⟩ := hφ
  set q : (Fin (k + 1) → ℝ) → Fin (k + 2) → ℝ := fun x => Fin.cons (1 - ∑ j, x j) x
  set ψ : (Fin (k + 1) → ℝ) → Fin k → ℝ := fun x => Fin.tail (h (q x))
  have hq : ∀ x ∈ affineSimplex (k + 1), q x ∈ stdSimplex ℝ (Fin (k + 2)) := fun x hx =>
    (affineSimplex.toStdSimplex ⟨x, hx⟩).2
  have hψs : ∀ x (hx : x ∈ affineSimplex (k + 1)),
      ψ x ∈ affineSimplex k ∧
        readAffine σ (ψ x) = σ (φ (affineSimplex.toStdSimplex ⟨x, hx⟩)) := by
    intro x hx
    have hφx := hhφ (affineSimplex.toStdSimplex ⟨x, hx⟩)
    set t := φ (affineSimplex.toStdSimplex ⟨x, hx⟩)
    have h0 : t.1 0 = 1 - ∑ j : Fin k, t.1 j.succ := by
      rw [← t.2.2, Fin.sum_univ_succ, add_sub_cancel_right]
    have hψ : ψ x = fun j => t.1 j.succ := congrArg Fin.tail hφx
    have hmem : ψ x ∈ affineSimplex k := by
      rw [hψ]
      exact ⟨fun j => t.2.1 _, by linarith [t.2.1 0]⟩
    refine ⟨hmem, (readAffine_of_mem σ hmem).trans (congrArg σ (Subtype.ext (funext fun i => ?_)))⟩
    show (Fin.cons (1 - ∑ j, ψ x j) (ψ x) : Fin (k + 1) → ℝ) i = t.1 i
    rw [hψ]
    induction i using Fin.cases with
    | zero => exact h0.symm
    | succ j => rfl
  have hψd : DifferentiableOn ℝ ψ (affineSimplex (k + 1)) := by
    have h1 : DifferentiableOn ℝ (h ∘ q) (affineSimplex (k + 1)) :=
      (hh.differentiableOn (by simp)).comp
        ((AffineSimplex.contDiff_cons (k + 1)).differentiable (by simp)).differentiableOn hq
    exact differentiableOn_pi.2 fun j => differentiableOn_pi.1 h1 j.succ
  rw [formIntegral_single η (σ := σ.comp φ) a (f := readAffine σ ∘ ψ) fun x hx => (hψs x hx).2]
  refine (congrArg (a • ·) (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_)).trans
    (smul_zero a)
  set D : (Fin k → ℝ) →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (readAffine σ) (affineSimplex k) (ψ x)
  set L : (Fin (k + 1) → ℝ) →L[ℝ] Fin k → ℝ := fderivWithin ℝ ψ (affineSimplex (k + 1)) x
  have h1 : mfderivWithin 𝓘(ℝ, Fin (k + 1) → ℝ) I (readAffine σ ∘ ψ) (affineSimplex (k + 1)) x =
      D.comp L :=
    (mfderivWithin_comp x (hσ.mdifferentiableWithinAt_readAffine (hψs x hx).1)
      (hψd x hx).mdifferentiableWithinAt (fun y hy => (hψs y hy).1)
      (AffineSimplex.uniqueMDiffWithinAt hx)).trans (congrArg D.comp mfderivWithin_eq_fderivWithin)
  have h2 : (fun j => mfderivWithin 𝓘(ℝ, Fin (k + 1) → ℝ) I (readAffine σ ∘ ψ)
      (affineSimplex (k + 1)) x (Pi.single j (1 : ℝ)) : Fin (k + 1) → E) =
      fun j => D (L (Pi.single j (1 : ℝ))) :=
    funext fun j => congrArg (fun L : (Fin (k + 1) → ℝ) →L[ℝ] E => L (Pi.single j (1 : ℝ))) h1
  refine (congrArg (show E [⋀^Fin (k + 1)]→L[ℝ] ℝ from η (readAffine σ (ψ x))) h2).trans ?_
  refine ((show E [⋀^Fin (k + 1)]→L[ℝ] ℝ from
    η (readAffine σ (ψ x))).toAlternatingMap.compLinearMap D.toLinearMap).map_linearDependent
      (fun j => L (Pi.single j (1 : ℝ))) fun hli => ?_
  have := hli.fintype_card_le_finrank
  simp at this

variable (I M k) in
/-- The chains of simplices that are smooth on the closed standard simplex. -/
def closedSmoothChains : Submodule ℤ (SChain M k) :=
  supported ℤ ℤ {σ | IsClassWithinSimplex I ∞ σ}

/-- The boundary keeps the chains of simplices that are smooth on the closed simplex. -/
theorem sbdry_mem_closedSmoothChains {c : SChain M (k + 1)}
    (hc : c ∈ closedSmoothChains I M (k + 1)) : sbdry M k c ∈ closedSmoothChains I M k :=
  IsAffineStable.sbdry_mem (A := fun _ => {σ | IsClassWithinSimplex I ∞ σ})
    (fun _ _ _ hσ w => IsClassWithinSimplex.comp hσ (isSmoothSimplexMap_affine w)) hc

/-- A smooth chain is a chain of simplices that are smooth on the closed simplex. -/
theorem smoothChains_le_closedSmoothChains :
    smoothChains I M k ≤ closedSmoothChains I M k :=
  supported_mono fun _ ⟨_, g, _, hs, hg, hσ⟩ => ⟨g, hg.mono hs, hσ⟩

/-- The integral of a form over a smooth chain is its integral over the underlying chain. -/
theorem formIntegral_toSChain (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (c : SmoothSimplex I M k →₀ ℤ) : formIntegral I η (toSChain k c) = chainIntegral I η c := by
  rw [formIntegral_eq_schainIntegral η (toSChain_mem c), schainIntegral_toSChain]

/-- The homotopy to the flattening keeps the chains of simplices that are smooth on the closed
simplex. -/
theorem flattenHomotopy_mem_closedSmoothChains {c : SChain M k}
    (hc : c ∈ closedSmoothChains I M k) :
    flattenHomotopy M k c ∈ closedSmoothChains I M (k + 1) := fun τ hτ => by
  obtain ⟨σ, hσ, φ, hφ, rfl⟩ := exists_comp_of_mem_support_flattenHomotopy hτ
  exact (hc hσ).comp hφ

/-- The flattening of a chain of simplices that are smooth on the closed simplex is smooth. -/
theorem flattenChain_mem_smoothChains {c : SChain M k} (hc : c ∈ closedSmoothChains I M k) :
    flattenChain M k c ∈ smoothChains I M k :=
  flattenChain_mem_supported le_rfl fun _ hσ => hc hσ

/-- **Forms have integral zero over the homotopy to the flattening.** -/
theorem formIntegral_flattenHomotopy {c : SChain M k} (hc : c ∈ closedSmoothChains I M k)
    (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    formIntegral I η (flattenHomotopy M k c) = 0 := by
  rw [← (flattenHomotopy M k c).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  obtain ⟨σ, hσ, φ, hφ, rfl⟩ := exists_comp_of_mem_support_flattenHomotopy hτ
  exact (hc hσ).formIntegral_comp_eq_zero hφ η _

/-- **Integrals of forms do not change under the flattening.** -/
theorem formIntegral_flattenChain {c : SChain M k} (hc : c ∈ closedSmoothChains I M k)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    formIntegral I η (flattenChain M k c) = formIntegral I η c := by
  rw [closedSmoothChains, supported_eq_span_single] at hc
  refine LinearMap.eqOn_span (f := formIntegral I η ∘ₗ flattenChain M k) (g := formIntegral I η)
    ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  show formIntegral I η (flattenChain M k (single σ 1)) = formIntegral I η (single σ 1)
  rw [flattenChain_single, integral_flatten (by simp) hσ fun x hx => readAffine_of_mem σ hx]
  exact ((formIntegral_single η 1 fun x hx => readAffine_of_mem σ hx).trans (one_smul ℤ _)).symm

end Manifold.DeRhamPeriods
