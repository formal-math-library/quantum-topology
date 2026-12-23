/-
The linear map of stated skein modules that is induced by an embedding of surfaces with boundary.
-/
import Canon.Lemmas.Published5.StatedSkeinMap.HeightMap
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.TwoPunctures

/-!
# The relations of stated skein modules under an embedding

Let `f : S → S'` be an embedding of surfaces with boundary and `φ` a height function of `f`.  The
map `(x, t) ↦ (f x, φ (x, t))` carries the pictures of the skein relation and of the trivial loop
relation to pictures of the same kind.  The pictures of the two boundary relations stand over a
half-disc of `S`, and there one may change `φ` to a function of the height alone; then they are
carried to pictures of the same kind, too.  So there is a linear map of stated skein modules which
sends the class of every stated tangle to the class of its image.

## Main results

* `Published5.IsHeightFunction.exists_product`: a height function which depends on the height alone
  over a half-disc.
* `Published5.exists_linearMap`: the linear map of stated skein modules.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.HalfPlaneBoundary

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' o₁ : Manifold.Orientation (𝓡∂ 2) S'} {f : S → S'}
  {φ : S × ℝ → ℝ}

/-- **Height functions over a half-disc.**  For a height function `φ` and an oriented half-disc `ψ`
of the surface there is a height function whose values over the half-disc depend on the height
alone. -/
theorem IsHeightFunction.exists_product [T2Space S] [SecondCountableTopology S]
    (hφ : IsHeightFunction o₁ f φ) {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) :
    ∃ (φ' : S × ℝ → ℝ) (g : ℝ → ℝ), IsHeightFunction o₁ f φ' ∧ IsHeightChange g ∧
      ∀ x ∈ standardHalfDisc, ∀ t, φ' (ψ x, t) = g t := by
  set B := (𝓡∂ 2).boundary S with hB
  set C := connectedComponentIn B (ψ 0) with hC
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have h0 : ψ 0 ∈ B := (hψ.2.2.2 0).2 rfl
  -- the other boundary edges do not meet the half-disc
  have hK : IsClosed (ψ '' standardHalfDisc) :=
    (TwoPunctures.isCompact_standardHalfDisc.image hψ.1.continuous).isClosed
  have hD : IsClosed (B \ C) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    by_cases hzB : z ∈ B
    · filter_upwards [mem_nhdsWithin_iff_eventually.1
        (Manifold.connectedComponentIn_boundary_mem_nhdsWithin (I := 𝓡∂ 2)
          (by_contra fun h => hz ⟨hzB, h⟩ : z ∈ C))] with y hy hyD
      exact hyD.2 (hy hyD.1)
    · filter_upwards [(Surface.isClosed_boundary (K := S)).isOpen_compl.mem_nhds hzB] with y hy hyD
      exact hy hyD.1
  have hKD : Disjoint (B \ C) (ψ '' standardHalfDisc) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨hxB, hxC⟩ ⟨x, -, rfl⟩
    have hline := isPreconnected_range (hψ.1.continuous.comp continuous_bpt)
    refine hxC (hline.subset_connectedComponentIn ⟨0, ?_⟩
      (range_subset_iff.2 fun s => (hψ.2.2.2 _).2 (bpt_val_zero s)) ⟨x.1 1, ?_⟩)
    · exact congrArg ψ (eq_bpt (x := (0 : EuclideanHalfSpace 2)) rfl).symm
    · exact congrArg ψ (eq_bpt ((hψ.2.2.2 x).1 hxB)).symm
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡∂ 2) hD hK hKD
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => φ (ψ 0, t) :=
    hφ.1.comp (contMDiff_const.prodMk contMDiff_id)
  -- the new function agrees with the old one over the boundary
  have hB' : ∀ x ∈ B, ∀ t, (1 - χ x) * φ (x, t) + χ x * φ (ψ 0, t) = φ (x, t) := fun x hx t => by
    by_cases hxC : x ∈ C
    · rw [(hφ.2.2 x hx (ψ 0) h0).1 (connectedComponentIn_eq hxC).symm t]
      ring
    · rw [hχ0 ⟨hx, hxC⟩]
      simp
  refine ⟨fun p => (1 - χ p.1) * φ p + χ p.1 * φ (ψ 0, p.2), fun t => φ (ψ 0, t),
    ⟨?_, fun x t => ?_, fun x hx y hy => ⟨fun e t => ?_, fun e =>
      ⟨((hφ.2.2 x hx y hy).2 e).1, fun hxy s t => ?_⟩⟩⟩,
    ⟨contMDiff_iff_contDiff.1 hg, hφ.2.1 _⟩, fun x hx t => ?_⟩
  · have hχ' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : S × ℝ => χ p.1 :=
      χ.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub hχ').mul hφ.1).add (hχ'.mul (hg.comp contMDiff_snd))
  · have d₀ := differentiableAt_of_deriv_ne_zero (hφ.2.1 x t).ne'
    have d₁ := differentiableAt_of_deriv_ne_zero (hφ.2.1 (ψ 0) t).ne'
    show 0 < deriv (fun s => (1 - χ x) * φ (x, s) + χ x * φ (ψ 0, s)) t
    rw [deriv_fun_add (d₀.const_mul _) (d₁.const_mul _), deriv_const_mul _ d₀,
      deriv_const_mul _ d₁]
    rcases (hχ x).1.eq_or_lt with h | h
    · simpa [← h] using hφ.2.1 x t
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχ x).2) (hφ.2.1 x t).le)
        (mul_pos h (hφ.2.1 (ψ 0) t))
  · simp only [hB' x hx, hB' y hy]
    exact (hφ.2.2 x hx y hy).1 e t
  · simp only [hB' x hx, hB' y hy]
    exact ((hφ.2.2 x hx y hy).2 e).2 hxy s t
  · simp only [hχ1 ⟨x, hx, rfl⟩]
    simp

/-- An embedding with a height function carries skein triples to skein triples. -/
theorem isSkeinTriple_heightImage (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ)
    {Tp T0 Ti : StatedSurfaceTangle (𝓡∂ 2) S} (hT : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    StatedTangle.IsSkeinTriple o' (heightImage h hφ Tp) (heightImage h hφ T0)
      (heightImage h hφ Ti) := by
  obtain ⟨ρ, hρ, ⟨n, m, c, a, hc, hTp, hover, hunder⟩, hp, h0, hi, hp0, hpi, he0, hei⟩ := hT
  have hinj := injective_heightMap h hφ
  have himg : (heightMap f φ ∘ ρ) '' standardBall = heightMap f φ '' (ρ '' standardBall) :=
    image_comp _ _ _
  have hstrip : ∀ {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      IsCrossStrip c ρ σ ∨ IsArcCrossStrip a ρ σ →
        IsCrossStrip (fun i => heightMap f φ ∘ c i) (heightMap f φ ∘ ρ) σ ∨
          IsArcCrossStrip (fun j => heightMap f φ ∘ a j) (heightMap f φ ∘ ρ) σ := by
    rintro σ (⟨i, t₀, r, e, hr, he, hs⟩ | ⟨k, t₀, r, e, hr, he, hs⟩)
    · exact Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs' =>
        congrArg (heightMap f φ) (hs t ht s hs')⟩
    · exact Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1, congrArg (heightMap f φ) (hs t ht s hs').2.2⟩⟩
  refine ⟨heightMap f φ ∘ ρ, hρ.comp (contMDiff_heightMap h hφ) hinj (preserves_heightMap h hφ),
    ⟨n, m, fun i => heightMap f φ ∘ c i, fun j => heightMap f φ ∘ a j,
      isTangleParam_heightMap h hφ.1 hφ.2.1 hc
        (fun _ hp _ hq => eq_of_heightFunction_eq hφ hc hp hq), ?_, hstrip hover, hstrip hunder⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (heightMap f φ '' ·) hTp).trans (TangleStack.bandSystemSet_comp _ _ _).symm
  · rw [himg, image_comp]
    exact (image_inter hinj).symm.trans (congrArg _ hp)
  · rw [himg, image_comp]
    exact (image_inter hinj).symm.trans (congrArg _ h0)
  · rw [himg, image_comp]
    exact (image_inter hinj).symm.trans (congrArg _ hi)
  · rw [himg]
    exact (image_sdiff hinj _ _).symm.trans ((congrArg _ hp0).trans (image_sdiff hinj _ _))
  · rw [himg]
    exact (image_sdiff hinj _ _).symm.trans ((congrArg _ hpi).trans (image_sdiff hinj _ _))
  · exact funext fun l => congrArg (fun e : ℤˣ → Set (S × ℝ) => heightMap f φ '' e l) he0
  · exact funext fun l => congrArg (fun e : ℤˣ → Set (S × ℝ) => heightMap f φ '' e l) hei

/-- An embedding with a height function carries the union of a tangle with a trivial loop to the
union of the image of the tangle with a trivial loop. -/
theorem isTrivialLoopUnion_heightImage (h : IsMarkedEmbedding o o' ∅ ∅ f)
    (hφ : IsHeightFunction o₁ f φ) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : StatedTangle.IsTrivialLoopUnion o T T') :
    StatedTangle.IsTrivialLoopUnion o' (heightImage h hφ T) (heightImage h hφ T') := by
  obtain ⟨ρ, hρ, hdisj, hT', he⟩ := hT
  have hinj := injective_heightMap h hφ
  refine ⟨heightMap f φ ∘ ρ, hρ.comp (contMDiff_heightMap h hφ) hinj (preserves_heightMap h hφ),
    ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (disjoint_image_iff hinj).2 hdisj
  · rw [image_comp]
    exact (congrArg _ hT').trans (image_union _ _ _)
  · exact funext fun l => congrArg (fun e : ℤˣ → Set (S × ℝ) => heightMap f φ '' e l) he

section HalfDisc

variable {ψ : EuclideanHalfSpace 2 → S} {g k : ℝ → ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S'] in
/-- The image of a standard picture over the half-disc, for a function which depends on the height
alone there. -/
theorem image_heightMap_prodMap (hg : ∀ x ∈ standardHalfDisc, ∀ t, φ (ψ x, t) = g t)
    {A : Set (EuclideanHalfSpace 2 × ℝ)} (hA : ∀ p ∈ A, p.1 ∈ standardHalfDisc) :
    heightMap f φ '' (Prod.map ψ k '' A) = Prod.map (f ∘ ψ) (g ∘ k) '' A := by
  rw [image_image]
  exact image_congr fun p hp => Prod.ext rfl (hg p.1 (hA p hp) (k p.2))

/-- The composite of two changes of heights is a change of heights. -/
theorem isHeightChange_comp (hg : IsHeightChange g) (hk : IsHeightChange k) :
    IsHeightChange (g ∘ k) := by
  refine ⟨hg.1.comp hk.1, fun t => ?_⟩
  rw [deriv_comp t (differentiableAt_of_deriv_ne_zero (hg.2 _).ne')
    (differentiableAt_of_deriv_ne_zero (hk.2 _).ne')]
  exact mul_pos (hg.2 _) (hk.2 _)

/-- The two ends of the standard pictures stand over the half-disc. -/
theorem mem_standardHalfDisc_of_mem_ends {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ upperEnd ∪ lowerEnd) : p.1 ∈ standardHalfDisc := by
  rcases hp with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  all_goals
    refine fun i => ?_
    fin_cases i
    · simp [h1]
    · simp [h2]

/-- The standard trivial arc stands over the half-disc. -/
theorem mem_standardHalfDisc_of_mem_returnArc {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ returnArc) : p.1 ∈ standardHalfDisc := by
  have h0 : 0 ≤ p.1.1 0 := p.1.2
  have h1 := hp.1
  refine fun i => abs_le.2 ?_
  fin_cases i
  · exact ⟨by simp only [Fin.zero_eta]; linarith, by simp only [Fin.zero_eta]; nlinarith⟩
  · exact ⟨by simp only [Fin.mk_one]; nlinarith, by simp only [Fin.mk_one]; nlinarith⟩

/-- Two consecutive ends over a half-disc of `S` have consecutive images: the images of the ends
over the other boundary edges of `S` are lower or higher than both. -/
theorem noEndBetween_heightMap (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ)
    (hψ : IsOrientedHalfDisc o ψ) (hg : ∀ x ∈ standardHalfDisc, ∀ t, φ (ψ x, t) = g t)
    (hgm : StrictMono g) {B : Set (S × ℝ)}
    (hB : NoEndBetween (𝓡∂ 2) B (ψ 0) (Prod.map ψ k '' lowerEnd) (Prod.map ψ k '' upperEnd)) :
    NoEndBetween (𝓡∂ 2) (heightMap f φ '' B) (f (ψ 0)) (Prod.map (f ∘ ψ) (g ∘ k) '' lowerEnd)
      (Prod.map (f ∘ ψ) (g ∘ k) '' upperEnd) := by
  have h0 : ψ 0 ∈ (𝓡∂ 2).boundary S := (hψ.2.2.2 0).2 rfl
  have hg0 : ∀ t, φ (ψ 0, t) = g t := hg 0 (mem_of_mem_nhds standardHalfDisc_mem_nhds_zero)
  rintro _ ⟨p, hp, rfl⟩ hpb hcomp _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ ⟨h1, h2⟩
  have hpb' : p.1 ∈ (𝓡∂ 2).boundary S := h.mem_boundary_iff.1 hpb
  replace h1 : g (k q.2) ≤ φ p := h1
  replace h2 : φ p ≤ g (k q'.2) := h2
  by_cases e : connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0)
  · have h3 : φ p = g p.2 := ((hφ.2.2 p.1 hpb' (ψ 0) h0).1 e p.2).trans (hg0 p.2)
    rw [h3] at h1 h2
    exact hB p hp hpb' e _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ ⟨hgm.le_iff_le.1 h1, hgm.le_iff_le.1 h2⟩
  · rcases ((hφ.2.2 p.1 hpb' (ψ 0) h0).2 e).1 hcomp with h3 | h3
    · have h4 := ((hφ.2.2 p.1 hpb' (ψ 0) h0).2 e).2 h3 p.2 (k q.2)
      rw [hg0] at h4
      exact h1.not_gt h4
    · have h4 := ((hφ.2.2 (ψ 0) h0 p.1 hpb').2 (Ne.symm e)).2 h3 (k q'.2) p.2
      rw [hg0] at h4
      exact h2.not_gt h4

/-- An embedding with a height function which depends on the height alone over the half-disc of a
trivial arc carries the union of a tangle with this arc to a union of the same kind. -/
theorem isTrivialArcUnion_heightImage [T2Space S] [SecondCountableTopology S]
    (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ) {μ ν : ℤˣ}
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : StatedTangle.IsTrivialArcUnion o μ ν T T') :
    ∃ (φ' : S × ℝ → ℝ) (hφ' : IsHeightFunction o₁ f φ'),
      StatedTangle.IsTrivialArcUnion o' μ ν (heightImage h hφ' T) (heightImage h hφ' T') := by
  obtain ⟨ψ, k, hψ, hk, hdisj, hno, hT', he⟩ := hT
  obtain ⟨φ', g, hφ', hgc, hg⟩ := hφ.exists_product hψ
  have hinj := injective_heightMap h hφ'
  refine ⟨φ', hφ', f ∘ ψ, g ∘ k, hψ.mapEmbedding h, isHeightChange_comp hgc hk,
    ?_, noEndBetween_heightMap h hφ' hψ hg (strictMono_of_deriv_pos hgc.2) hno, ?_, ?_⟩
  · rw [← image_heightMap_prodMap hg fun p hp => hp.1]
    exact (disjoint_image_iff hinj).2 hdisj
  · rw [← image_heightMap_prodMap hg fun p hp => mem_standardHalfDisc_of_mem_returnArc hp]
    exact (congrArg _ hT').trans (image_union _ _ _)
  · rw [← image_heightMap_prodMap hg fun p hp => mem_standardHalfDisc_of_mem_ends (Or.inl hp),
      ← image_heightMap_prodMap hg fun p hp => mem_standardHalfDisc_of_mem_ends (Or.inr hp)]
    exact funext fun l => (congrArg (fun e : ℤˣ → Set (S × ℝ) => heightMap f φ' '' e l) he).trans
      (image_addEnds _ _ _ _ _ _ _)

/-- An embedding with a height function which depends on the height alone over the half-disc of an
exchange of states carries it to an exchange of states. -/
theorem isStateExchange_heightImage [T2Space S] [SecondCountableTopology S]
    (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ) {μ ν : ℤˣ}
    {T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) S} (hT : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) :
    ∃ (φ' : S × ℝ → ℝ) (hφ' : IsHeightFunction o₁ f φ'),
      StatedTangle.IsStateExchange o' μ ν (heightImage h hφ' T₁) (heightImage h hφ' T₂)
        (heightImage h hφ' T₃) := by
  obtain ⟨ψ, k, hψ, hk, h1, h3, h13, h21, hno, he1, he2⟩ := hT
  obtain ⟨φ', g, hφ', hgc, hg⟩ := hφ.exists_product hψ
  have hinj := injective_heightMap h hφ'
  have hball := image_heightMap_prodMap (f := f) (k := k) hg
    fun p (hp : p ∈ standardHalfBall) => hp.1
  refine ⟨φ', hφ', f ∘ ψ, g ∘ k, hψ.mapEmbedding h, isHeightChange_comp hgc hk,
    ?_, ?_, ?_, congrArg (fun B : Set (S × ℝ) => heightMap f φ' '' B) h21,
    noEndBetween_heightMap h hφ' hψ hg (strictMono_of_deriv_pos hgc.2) hno, ?_, ?_⟩
  · rw [← hball, ← image_heightMap_prodMap hg fun p hp => hp.2.1]
    exact (image_inter hinj).symm.trans (congrArg _ h1)
  · rw [← hball, ← image_heightMap_prodMap hg fun p hp => hp.2.1]
    exact (image_inter hinj).symm.trans (congrArg _ h3)
  · rw [← hball]
    exact (image_sdiff hinj _ _).symm.trans ((congrArg _ h13).trans (image_sdiff hinj _ _))
  · rw [← image_heightMap_prodMap hg fun p hp => mem_standardHalfDisc_of_mem_ends (Or.inl hp),
      ← image_heightMap_prodMap hg fun p hp => mem_standardHalfDisc_of_mem_ends (Or.inr hp)]
    exact funext fun l => (congrArg (fun e : ℤˣ → Set (S × ℝ) => heightMap f φ' '' e l) he1).trans
      (image_addEnds _ _ _ _ _ _ _)
  · rw [← image_heightMap_prodMap hg fun p hp => mem_standardHalfDisc_of_mem_ends (Or.inl hp),
      ← image_heightMap_prodMap hg fun p hp => mem_standardHalfDisc_of_mem_ends (Or.inr hp)]
    exact funext fun l => (congrArg (fun e : ℤˣ → Set (S × ℝ) => heightMap f φ' '' e l) he2).trans
      (image_addEnds _ _ _ _ _ _ _)

/-- **The linear map induced by an embedding.**  Let `f : S → S'` be an embedding of surfaces with
boundary that has a height function.  There is a linear map of stated skein modules which sends the
class of every stated tangle to the class of its image. -/
theorem exists_linearMap [T2Space S] [SecondCountableTopology S] (h : IsMarkedEmbedding o o' ∅ ∅ f)
    (hφ : IsHeightFunction o₁ f φ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ F : StatedSkein o R r →ₗ[R] StatedSkein o' R r, ∀ T : StatedSurfaceTangle (𝓡∂ 2) S,
      F (StatedSkein.mk o R r T) = StatedSkein.mk o' R r (heightImage h hφ T) := by
  have key : ∀ {φ' : S × ℝ → ℝ} (hφ' : IsHeightFunction o₁ f φ')
      (T : StatedSurfaceTangle (𝓡∂ 2) S), StatedSkein.mk o' R r (heightImage h hφ T) =
        StatedSkein.mk o' R r (heightImage h hφ' T) := fun hφ' T =>
    StatedSkein.mk_eq_of_isotopic (heightImage_isotopicB_of_ordered h hφ hφ'.1 hφ'.2.1
      (fun p _ q _ hp hq => ⟨fun e hlt => ((hφ'.2.2 p.1 hp q.1 hq).1 e p.2).trans_lt
        (hφ'.strictMono q.1 hlt), fun e hpq => ((hφ'.2.2 p.1 hp q.1 hq).2 e).2 hpq p.2 q.2⟩)
      rfl fun _ => rfl)
  refine StatedSkein.exists_lift o R r _
    (fun T T' hT => StatedSkein.mk_eq_of_isotopic (isotopicB_heightImage h hφ hT))
    (fun _ _ _ hT => StatedSkein.mk_skein (isSkeinTriple_heightImage h hφ hT))
    (fun _ _ hT => StatedSkein.mk_loop (isTrivialLoopUnion_heightImage h hφ hT))
    (fun T T' hT => ?_) (fun T T' hT => ?_) fun T₁ T₂ T₃ hT => ?_
  · obtain ⟨φ', hφ', hT'⟩ := isTrivialArcUnion_heightImage h hφ hT
    rw [key hφ' T, key hφ' T']
    exact StatedSkein.mk_trivialArc hT'
  · rcases hT with hT | hT <;>
      obtain ⟨φ', hφ', hT'⟩ := isTrivialArcUnion_heightImage h hφ hT <;> rw [key hφ' T']
    exacts [StatedSkein.mk_trivialArc_eq_zero (Or.inl hT'),
      StatedSkein.mk_trivialArc_eq_zero (Or.inr hT')]
  · obtain ⟨φ', hφ', hT'⟩ := isStateExchange_heightImage h hφ hT
    rw [key hφ' T₁, key hφ' T₂, key hφ' T₃]
    exact StatedSkein.mk_stateExchange hT'

end HalfDisc

end Published5
