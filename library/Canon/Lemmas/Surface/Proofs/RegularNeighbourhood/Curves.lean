/-
Curves in closed surfaces have regular neighbourhoods.
-/
import Canon.Lemmas.Surface.Proofs.RegularNeighbourhood.Domains
import Canon.Surface.Wajnryb.Proofs.Transport

/-!
# Regular neighbourhoods of curves

A simple closed curve in a closed oriented surface is the middle of a band, and the narrow closed
bands around it are regular neighbourhoods.

## Main result

* `Surface.IsSimpleClosedCurve.exists_isRegularNeighbourhood`
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Surface

open FurtherProofs.InstantonKnot

/-- A curve of a closed surface has annuli around it that retract onto it. -/
private theorem exists_annulus {S : Type} [TopologicalSpace S] {g : ℕ} {c U : Set S}
    (hS : IsOfType S g 0 0) (hc : IsSimpleClosedCurve c) (hU : IsOpen U) (hcU : c ⊆ U) :
    ∃ N ⊆ U, IsRegularNeighbourhood N c := by
  have := hS.t2Space
  obtain ⟨γ, hγ, rfl⟩ := hc
  obtain ⟨β, hβ, hβ0⟩ := exists_band_of_isEmbedding hS hγ
  have hβc := hβ.continuous
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ z : Circle, ∀ t ∈ Icc (-ε) ε, β (z, t) ∈ U := by
    obtain ⟨O, V, -, hV, hO, hV0, hOV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hβc) (by
        rintro ⟨z, t⟩ ⟨-, ht⟩
        obtain rfl : t = 0 := ht
        exact hcU ⟨z, (hβ0 z).symm⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
    exact ⟨ε / 2, by positivity, fun z t ht => hOV ⟨hO trivial, hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (abs_le.2 ht).trans_lt (by linarith))⟩⟩
  set A : Set (Circle × ℝ) := univ ×ˢ Icc (-ε) ε with hA
  have hAc : IsCompact A := isCompact_univ.prod isCompact_Icc
  have hint : β '' (univ ×ˢ Ioo (-ε) ε) ⊆ interior (β '' A) :=
    interior_maximal (image_mono (prod_mono_right Ioo_subset_Icc_self))
      (hβ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  -- the coordinates on the annulus
  let e := hβ.isEmbedding.toHomeomorph
  have hmem : ∀ x : β '' A, (x : S) ∈ range β := fun x => image_subset_range β A x.2
  let p : β '' A → Circle × ℝ := fun x => e.symm ⟨x, hmem x⟩
  have hp : Continuous p := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hβp : ∀ x, β (p x) = x := fun x => congrArg Subtype.val (e.apply_symm_apply ⟨x, hmem x⟩)
  have hpA : ∀ x, p x ∈ A := fun x => by
    obtain ⟨q, hq, hqx⟩ := x.2
    exact (hβ.injective ((hβp x).trans hqx.symm)) ▸ hq
  have hstay : ∀ q : I × β '' A, β ((p q.2).1, (1 - q.1) * (p q.2).2) ∈ β '' A := fun q =>
    ⟨_, ⟨trivial, abs_le.1 (by
      rw [abs_mul]
      have h1 : |(p q.2).2| ≤ ε := abs_le.2 (hpA q.2).2
      have h2 : |1 - (q.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [q.1.2.2], by linarith [q.1.2.1]⟩
      nlinarith [abs_nonneg (p q.2).2, abs_nonneg (1 - (q.1 : ℝ))])⟩, rfl⟩
  have hH : Continuous fun q : I × β '' A =>
      (⟨β ((p q.2).1, (1 - q.1) * (p q.2).2), hstay q⟩ : β '' A) :=
    (hβc.comp (by fun_prop)).subtype_mk _
  refine ⟨β '' A, ?_, hAc.image hβc, ?_, ?_,
    ⟨2, fun i => range fun z => β (z, if i = 0 then ε else -ε),
      fun i => ⟨_, hβ.isEmbedding.comp (isEmbedding_prodMkLeft _), rfl⟩, fun i j hij => ?_, ?_⟩, ?_,
    fun x _ => isPlanarAt_of_isOfType hS x⟩
  · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    exact hεU z t ht
  · rintro _ ⟨z, rfl⟩
    exact hint ⟨(z, 0), ⟨trivial, by simpa using hε⟩, hβ0 z⟩
  · refine (closure_minimal interior_subset (hAc.image hβc).isClosed).antisymm ?_
    have h1 : A = closure (univ ×ˢ Ioo (-ε) ε) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo (by linarith)]
    rw [h1]
    exact (image_closure_subset_closure_image hβc).trans (closure_mono (h1 ▸ hint))
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h1 := congrArg Prod.snd (hβ.injective hw)
    fin_cases i <;> fin_cases j <;> simp at hij h1 <;> linarith
  · rw [frontier_image_of_isCompact hβ hAc, hA, frontier_univ_prod_eq, frontier_Icc (by linarith)]
    ext x
    simp only [mem_image, mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff,
      mem_iUnion, mem_range, Fin.exists_fin_two, Prod.exists]
    constructor
    · rintro ⟨z, t, rfl | rfl, rfl⟩
      · exact .inr ⟨z, by simp⟩
      · exact .inl ⟨z, by simp⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact ⟨z, ε, .inr rfl, by simp⟩
      · exact ⟨z, -ε, .inl rfl, by simp⟩
  · refine ⟨⟨fun x => ⟨β ((p x).1, (1 - (1 : I)) * (p x).2), hstay (1, x)⟩,
      hH.comp (Continuous.prodMk_right 1)⟩, fun x => ⟨(p x).1, ?_⟩, ⟨{
        toFun := fun q => ⟨β ((p q.2).1, (1 - q.1) * (p q.2).2), hstay q⟩
        continuous_toFun := hH
        map_zero_left := fun x => Subtype.ext (by simp [hβp])
        map_one_left := fun x => rfl
        prop' := fun t x hx => Subtype.ext ?_ }⟩⟩
    · simp [hβ0]
    · obtain ⟨z, hz⟩ := hx
      have h1 : p x = (z, 0) := hβ.injective ((hβp x).trans (hz.symm.trans (hβ0 z).symm))
      simp [h1, hβ0, hz]

/-- **Curves have regular neighbourhoods**, inside every open set around them. -/
theorem IsSimpleClosedCurve.exists_isRegularNeighbourhood {S : Type*} [TopologicalSpace S] {g : ℕ}
    {c U : Set S} (hS : IsOfType S g 0 0) (hc : IsSimpleClosedCurve c) (hU : IsOpen U)
    (hcU : c ⊆ U) : ∃ N ⊆ U, IsRegularNeighbourhood N c := by
  obtain ⟨f⟩ := hS.nonempty_homeomorph_standard
  obtain ⟨γ, hγ, rfl⟩ := hc
  obtain ⟨N, hNU, hN⟩ := exists_annulus (hS.of_homeomorph f) (c := f '' range γ)
    ⟨f ∘ γ, f.isEmbedding.comp hγ, range_comp _ _⟩ (f.isOpenMap _ hU) (image_mono hcU)
  refine ⟨f.symm '' N, ?_, by simpa [image_image] using hN.image_homeomorph f.symm⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hNU hx
  simpa using hy

end Surface
