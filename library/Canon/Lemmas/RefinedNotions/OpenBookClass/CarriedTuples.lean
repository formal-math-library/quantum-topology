/-
Kept sets of tuples and gates carried by diffeomorphisms that preserve orientation.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.SURG.FarTransport
import Canon.Lemmas.RefinedNotions.OpenBookClass.KeptTuples

/-!
# Kept tuples on another surface

A diffeomorphism of Riemann surfaces with positive Jacobian reads the jumps of a function back.  So
it carries sets of tuples that domains keep to such sets.  It carries gates to gates, too.

## Main results

* `RefinedNotions.KeepsTuples.map`: tuples with points in given sets.
* `RefinedNotions.IsGate.map`: gates.
-/

open Set Filter Function Topology HeegaardFloer FloerAnalysis Manifold3 FloerAnalysis.HS
open scoped Manifold ContDiff

namespace RefinedNotions

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ} {κ : Type*}
  {a : Fin d → Circle → S} {w : S} {K C : Set S} {W : κ → Set S}

/-- **Tuples with points in given sets** are kept on the other surface if they are kept on the
first one. -/
theorem KeepsTuples.map
    (h : KeepsTuples a w K C {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j})
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) (hA : CurveFamily.IsCurveFamily a)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (he : IsOrientationPreservingOn e univ) :
    KeepsTuples (fun i => e ∘ a i) (e w) (e '' K) (e '' C)
      {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x, p ∈ e '' W j} := by
  -- the edges and the regions are read back
  have hB : ∀ {B : Set S'}, e '' (circleSet a ∪ e ⁻¹' B) = circleSet (fun i => e ∘ a i) ∪ B :=
    fun {B} => by
      rw [image_union, circleSet_diffeomorph_comp, image_preimage_eq (f := ⇑e) B e.surjective]
  have hconst : ∀ {B : Set S'} {f : S' → ℤ},
      (∀ u ∈ (circleSet (fun i => e ∘ a i) ∪ B)ᶜ,
        ∀ v ∈ connectedComponentIn (circleSet (fun i => e ∘ a i) ∪ B)ᶜ u, f v = f u) →
      ∀ u ∈ (circleSet a ∪ e ⁻¹' B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet a ∪ e ⁻¹' B)ᶜ u,
        (f ∘ e) v = (f ∘ e) u := fun {B f} hf u hu v hv => by
    rw [← hB] at hf
    refine hf (e u) (fun h => hu (e.injective.mem_set_image.1 h)) (e v) ?_
    rw [connectedComponentIn_image_compl e _ hu]
    exact mem_image_of_mem e hv
  have hcl : ∀ k, IsClosed (range (a k)) := fun k => (isCompact_range (hA.continuous k)).isClosed
  have hedge : ∀ {B : Set S'} {f : S' → ℤ} {y y' : SymmetricProductSpace S' d}, IsClosed B →
      (∀ u ∈ (circleSet (fun i => e ∘ a i) ∪ B)ᶜ,
        ∀ v ∈ connectedComponentIn (circleSet (fun i => e ∘ a i) ∪ B)ᶜ u, f v = f u) →
      HasEdgeJumps f (fun i => e ∘ a i) B y y' → ∃ P P' : Fin d → S,
        SymmetricProductSpace.mk (e ∘ P) = y ∧ SymmetricProductSpace.mk (e ∘ P') = y' ∧
          HasEdgeJumps (f ∘ e) a (e ⁻¹' B) (SymmetricProductSpace.mk P)
            (SymmetricProductSpace.mk P') := by
    rintro B f y y' hBc hf ⟨s, t, hs, ht, hj⟩
    refine ⟨_, _, hs, ht, s, t, rfl, rfl, fun k θ hk => ?_⟩
    have hBe : IsClosed (e ⁻¹' B) := hBc.preimage e.continuous
    refine hasJump_comp_diffeomorph e (C := circleSet a ∪ e ⁻¹' B)
      ((isClosed_iUnion_of_finite hcl).union hBe) (by rwa [hB]) (ha k)
      (hA.velocity_ne_zero k) (he _ trivial) ?_ (hj k θ hk)
    have h1 : a k (Circle.exp θ) ∉ (⋃ i ∈ ({k}ᶜ : Set (Fin d)), range (a i)) ∪ e ⁻¹' B := by
      rintro (h | h)
      · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hA.disjoint hi) h (mem_range_self _)
      · exact hk h
    filter_upwards [(((toFinite _).isClosed_biUnion fun i _ => hcl i).union
      hBe).isOpen_compl.mem_nhds h1] with y hy hyC
    rcases hyC with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      by_contra hne
      exact hy (.inl (mem_iUnion₂.2 ⟨i, fun e' => hne (e' ▸ hi), hi⟩))
    · exact absurd (Or.inr h) hy
  -- so are the points
  have hpt : ∀ {P : Fin d → S} {B : Set S'},
      (∀ p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk (e ∘ P)), p ∈ B) →
        ∀ p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk P), p ∈ e ⁻¹' B := by
    intro P B h p hp
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact h _ (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
  have hmem : ∀ P : Fin d → S, SymmetricProductSpace.mk (e ∘ P) ∈
      {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x, p ∈ e '' W j} ↔ SymmetricProductSpace.mk P ∈
        {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j} := fun P => by
    simp [SymmetricProductSpace.mem_points_mk]
  have hdis : ∀ {B : Set S'}, Disjoint (e '' K) B → Disjoint K (e ⁻¹' B) := fun h =>
    disjoint_left.2 fun x hx hB => disjoint_left.1 h (mem_image_of_mem e hx) hB
  refine ⟨fun {B f y y'} hBc hK hf h0 hw hj hy hy' hR => ?_,
    fun {B f y y'} hBc hK hf h0 hj hy hy' => ?_⟩
  · obtain ⟨P, P', rfl, rfl, hj'⟩ := hedge hBc hf hj
    exact (hmem P').2 (h.mem_of_nonneg (hBc.preimage e.continuous) (hdis hK) (hconst hf)
      (fun u hu => h0 _ fun h => hu (e.injective.mem_set_image.1 (hB ▸ h))) hw hj' (hpt hy)
      (hpt hy') ((hmem P).1 hR))
  · obtain ⟨P, P', rfl, rfl, hj'⟩ := hedge hBc hf hj
    exact (hmem P').trans ((h.mem_iff (hBc.preimage e.continuous) (hdis hK) (hconst hf)
      (fun p hp => h0 _ (mem_image_of_mem e hp)) hj' (hpt hy) (hpt hy')).trans (hmem P).symm)

omit [RiemannSurface S] [RiemannSurface S'] in
/-- **Gates** are carried to gates. -/
theorem IsGate.map {i₀ : Fin d} {T : Set S} {ψ : ℂ → S} {O : Set ℂ} {p q : ℝ}
    (h : IsGate a i₀ T ψ O p q) (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (he : IsOrientationPreservingOn e univ) :
    IsGate (fun i => e ∘ a i) i₀ (e '' T) (e ∘ ψ) O p q where
  isDisc := ⟨h.isDisc.isOpen, e.contMDiff.comp_contMDiffOn h.isDisc.contMDiffOn,
    e.injective.comp_injOn h.isDisc.injOn, fun z hz =>
      BP.det_mfderiv_comp_pos (h.isDisc.mdifferentiableAt hz) (e.mdifferentiable (by simp) _)
        (h.isDisc.det_pos z hz) (he _ trivial)⟩
  le := h.le
  mem := h.mem
  left_notMem := by
    rw [circleSet_diffeomorph_comp]
    exact mt e.injective.mem_set_image.1 h.left_notMem
  right_notMem := by
    rw [circleSet_diffeomorph_comp]
    exact mt e.injective.mem_set_image.1 h.right_notMem
  transverse k θ t ht hk := by
    have hk' : a k (Circle.exp θ) = ψ t := e.injective hk
    rw [MOV.velocity_comp (ha k) e.contMDiff, mfderiv_comp _ (e.mdifferentiable (by simp) _)
      (h.isDisc.mdifferentiableAt (h.mem t ht)), hk']
    refine (BP.signedArea_map_eq (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (ψ t)) _ _).trans_ne ?_
    exact mul_ne_zero (he _ trivial).ne' (h.transverse k θ t ht hk')
  mem_iff z hz := e.injective.mem_set_image.trans (h.mem_iff z hz)
  disjoint := by
    rw [range_comp]
    exact disjoint_image_of_injective e.injective h.disjoint
  eventually k θ hθ := (h.eventually k θ fun t ht => mt (congrArg e) (hθ t ht)).mono fun θ' hθ' =>
    e.injective.mem_set_image.trans (hθ'.trans e.injective.mem_set_image.symm)

end RefinedNotions
