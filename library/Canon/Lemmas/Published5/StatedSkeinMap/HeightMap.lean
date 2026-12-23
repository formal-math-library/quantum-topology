/-
The images of stated tangles under an embedding of surfaces with a height function.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.HeightChange
import Canon.Lemmas.Published5.StatedSkeinMap.HeightFunction
import Canon.Lemmas.Skein.DiagramClass.HeightChange
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# Stated tangles under an embedding with a height function

Let `f : S → S'` be an embedding of surfaces with boundary and let `φ` be a height function of `f`.
The map `(x, t) ↦ (f x, φ (x, t))` of the thickened surfaces is a smooth injective
orientation-preserving map which carries stated tangles to stated tangles and isotopic ones to
isotopic ones.  Any other smooth function which increases in the height and gives the ends of a
stated tangle the same order carries this tangle to an isotopic one: so do the convex combinations
of the two functions.

## Main definitions and results

* `Published5.heightMap f φ`: the map `(x, t) ↦ (f x, φ (x, t))`.
* `Published5.heightImage`: the images of stated tangles.
* `Published5.isotopicB_heightImage`: the images of isotopic tangles are isotopic.
* `Published5.heightImage_isotopicB_of_ordered`: the isotopy between two images of one tangle.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']

/-- The map `(x, t) ↦ (f x, φ (x, t))` of the thickened surfaces that is given by a map `f` of the
surfaces and a function `φ` on the thickened surface `S × ℝ`. -/
def heightMap (f : S → S') (φ : S × ℝ → ℝ) (p : S × ℝ) : S' × ℝ :=
  (f p.1, φ p)

/-- The image of a parametrised stated tangle under such a map of the thickened surfaces. -/
theorem image_heightMap_param {X Y : Type*} {f : X → Y} {φ : X × ℝ → ℝ} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → X × ℝ} {a : Fin m → ℝ × ℝ → X × ℝ} {σ : Fin m → Bool → ℤˣ}
    {B : Set (X × ℝ) × (ℤˣ → Set (X × ℝ))} (hB : B = (bandSystemSet c a, bandEnds a σ)) :
    (heightMap f φ '' B.1, fun l => heightMap f φ '' B.2 l) =
      (bandSystemSet (fun i => heightMap f φ ∘ c i) (fun j => heightMap f φ ∘ a j),
        bandEnds (fun j => heightMap f φ ∘ a j) σ) := by
  rw [hB]
  exact Prod.ext (TangleStack.bandSystemSet_comp _ _ _).symm
    (funext fun l => (TangleStack.bandEnds_comp _ _ _ _).symm)

variable {o : Manifold.Orientation (𝓡∂ 2) S} {o' o₁ : Manifold.Orientation (𝓡∂ 2) S'} {f : S → S'}
  {φ φ₀ : S × ℝ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A height function is strictly increasing in the height. -/
theorem IsHeightFunction.strictMono (h : IsHeightFunction o₁ f φ) (x : S) :
    StrictMono fun t => φ (x, t) :=
  strictMono_of_deriv_pos (h.2.1 x)

/-- The map of the thickened surfaces that an embedding and a height function define is
injective. -/
theorem injective_heightMap (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ) :
    Function.Injective (heightMap f φ) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ e
  obtain rfl : x = y := h.injective (congrArg Prod.fst e)
  rw [(hφ.strictMono x).injective (congrArg Prod.snd e)]

/-- This map of the thickened surfaces is smooth. -/
theorem contMDiff_heightMap (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (heightMap f φ) :=
  (h.contMDiff.comp contMDiff_fst).prodMk hφ.1

/-- This map of the thickened surfaces preserves their orientations. -/
theorem preserves_heightMap (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ) :
    (thickenedOrientation o).Preserves (thickenedOrientation o') (heightMap f φ) := fun p =>
  Manifold.Orientation.PreservesAt.comp (f := fun q : S × ℝ => (q.1, φ q))
    (h.preserves_prodMap (p.1, φ p))
    (FurtherNotions.ColouredCylinder.preservesAt_heightChange o (hφ.1.mdifferentiableAt (by simp))
      (differentiableAt_of_deriv_ne_zero (hφ.2.1 p.1 p.2).ne').hasDerivAt (hφ.2.1 p.1 p.2))
    (h.contMDiff_prodMap.mdifferentiableAt (by simp))
    ((contMDiff_fst.prodMk hφ.1).mdifferentiableAt (by simp))

/-- **The image of a parametrised tangle.**  Let `φ` be a smooth function on `S × ℝ` whose
derivative in the height is positive.  If the map `(x, t) ↦ (f x, φ (x, t))` gives different heights
to points of the bands of a boundary tangle of `S` that come to lie over one boundary edge of `S'`,
then it carries these bands to the bands of a boundary tangle of `S'`. -/
theorem isTangleParam_heightMap (h : IsMarkedEmbedding o o' ∅ ∅ f)
    (hφ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : ∀ x t, 0 < deriv (fun s => φ (x, s)) t)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hc : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (hne : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary S →
      q.1 ∈ (𝓡∂ 2).boundary S → connectedComponentIn ((𝓡∂ 2).boundary S') (f p.1) =
        connectedComponentIn ((𝓡∂ 2).boundary S') (f q.1) → φ p = φ q → p = q) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S') (fun i => heightMap f φ ∘ c i)
      (fun j => heightMap f φ ∘ a j) := by
  refine ⟨h.isBandSystem (hc.1.comp_heightChange hφ hd), fun j t ht s hs => ?_,
    fun j t ht s₁ hs₁ s₂ hs₂ hlt => ?_, ?_⟩
  · have h2 := hc.2.1 j t ht s hs
    exact ⟨h.boundary _ h2.1, congrArg f h2.2⟩
  · have e : ∀ s ∈ Icc (-1 : ℝ) 1, a j (t, s) = ((a j (t, 0)).1, (a j (t, s)).2) := fun s hs =>
      Prod.ext (hc.2.1 j t ht s hs).2 rfl
    show φ (a j (t, s₁)) < φ (a j (t, s₂))
    rw [e s₁ hs₁, e s₂ hs₂]
    exact strictMono_of_deriv_pos (hd _) (hc.2.2.1 j t ht hs₁ hs₂ hlt)
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    rw [TangleStack.mem_boundary_prod_real_iff] at hpb hqb
    rw [hne p hp q hq (h.mem_boundary_iff.1 hpb) (h.mem_boundary_iff.1 hqb) hpq hheight]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A height function gives different heights to points of the bands of a boundary tangle of `S`
that come to lie over one boundary edge of `S'`. -/
theorem eq_of_heightFunction_eq (hφ : IsHeightFunction o₁ f φ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hc : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) {p q : S × ℝ}
    (hp : p ∈ bandSystemSet c a) (hq : q ∈ bandSystemSet c a) (hpb : p.1 ∈ (𝓡∂ 2).boundary S)
    (hqb : q.1 ∈ (𝓡∂ 2).boundary S)
    (he : connectedComponentIn ((𝓡∂ 2).boundary S') (f p.1) =
      connectedComponentIn ((𝓡∂ 2).boundary S') (f q.1)) (hpq : φ p = φ q) : p = q := by
  by_cases e : connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) q.1
  · refine hc.2.2.2 p hp q hq (TangleStack.mem_boundary_prod_real_iff.2 hpb)
      (TangleStack.mem_boundary_prod_real_iff.2 hqb) e ((hφ.strictMono p.1).injective ?_)
    exact hpq.trans ((hφ.2.2 p.1 hpb q.1 hqb).1 e q.2).symm
  · rcases ((hφ.2.2 p.1 hpb q.1 hqb).2 e).1 he with h1 | h1
    · exact absurd hpq (((hφ.2.2 p.1 hpb q.1 hqb).2 e).2 h1 p.2 q.2).ne
    · exact absurd hpq (((hφ.2.2 q.1 hqb p.1 hpb).2 (Ne.symm e)).2 h1 q.2 p.2).ne'

/-- The image of a stated tangle of `S` under an embedding `f` of surfaces with a height function
`φ`: its bands and its ends with a given state are the images of those of the tangle under the map
`(x, t) ↦ (f x, φ (x, t))`. -/
def heightImage (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ)
    (T : StatedSurfaceTangle (𝓡∂ 2) S) : StatedSurfaceTangle (𝓡∂ 2) S' :=
  ⟨(heightMap f φ '' T.1.1, fun l => heightMap f φ '' T.1.2 l), by
    obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
    refine ⟨n, m, fun i => heightMap f φ ∘ c i, fun j => heightMap f φ ∘ a j, σ,
      isTangleParam_heightMap h hφ.1 hφ.2.1 hc
        (fun _ hp _ hq => eq_of_heightFunction_eq hφ hc hp hq), ?_, ?_⟩
    · rw [TangleStack.bandSystemSet_comp, hB]
    · funext l
      rw [TangleStack.bandEnds_comp, he]⟩

/-- **The images of isotopic tangles are isotopic.** -/
theorem isotopicB_heightImage (h : IsMarkedEmbedding o o' ∅ ∅ f) (hφ : IsHeightFunction o₁ f φ)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsotopicB T') :
    (heightImage h hφ T).IsotopicB (heightImage h hφ T') := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, e₀, e₁⟩ := hT
  exact ⟨n, m, fun u i => heightMap f φ ∘ c u i, fun u j => heightMap f φ ∘ a u j, σ,
    ⟨fun i => (contMDiff_heightMap h hφ).comp (hsm.1 i),
      fun j => (contMDiff_heightMap h hφ).comp_contMDiffOn (hsm.2 j)⟩,
    fun u hu => isTangleParam_heightMap h hφ.1 hφ.2.1 (hpar u hu)
      (fun _ hp _ hq => eq_of_heightFunction_eq hφ (hpar u hu) hp hq),
    image_heightMap_param e₀, image_heightMap_param e₁⟩

/-- **Two images of one tangle.**  Let `φ` be a smooth function on `S × ℝ` whose derivative in the
height is positive, and let the map `(x, t) ↦ (f x, φ (x, t))` keep the order of the ends of the
stated tangle `T` over each boundary edge of `S` and put the ends over different boundary edges in
the order of these edges along the boundary of `S'`.  Then its image of `T` is isotopic to the image
for every height function. -/
theorem heightImage_isotopicB_of_ordered (h : IsMarkedEmbedding o o' ∅ ∅ f)
    (h₀ : IsHeightFunction o₁ f φ₀) (hφ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : ∀ x t, 0 < deriv (fun s => φ (x, s)) t) {T : StatedSurfaceTangle (𝓡∂ 2) S}
    (hle : ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary S → q.1 ∈ (𝓡∂ 2).boundary S →
      (connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → p.2 < q.2 → φ p < φ q) ∧
      (connectedComponentIn ((𝓡∂ 2).boundary S) p.1 ≠
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 →
          BoundaryPrecedes o₁ (f p.1) (f q.1) → φ p < φ q))
    {T' : StatedSurfaceTangle (𝓡∂ 2) S'} (hT' : T'.1.1 = heightMap f φ '' T.1.1)
    (he' : ∀ l, T'.1.2 l = heightMap f φ '' T.1.2 l) : (heightImage h h₀ T).IsotopicB T' := by
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
  have hT : T.1 = (bandSystemSet c a, bandEnds a σ) := Prod.ext hB he
  -- the convex combinations of the two functions
  have hlt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {a₀ a₁ b₀ b₁ : ℝ}, a₀ < b₀ → a₁ < b₁ →
      (1 - u) * a₀ + u * a₁ < (1 - u) * b₀ + u * b₁ := fun u hu a₀ a₁ b₀ b₁ ha hb => by
    rcases hu.1.eq_or_lt with h | h
    · simpa [← h] using ha
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 hu.2))
        (mul_lt_mul_of_pos_left hb h)
  have hsm : ∀ u : ℝ, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p => (1 - u) * φ₀ p + u * φ p := fun u =>
    (contMDiff_const.mul h₀.1).add (contMDiff_const.mul hφ)
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t,
      0 < deriv (fun s => (1 - u) * φ₀ (x, s) + u * φ (x, s)) t := fun u hu x t => by
    have d₀ := differentiableAt_of_deriv_ne_zero (h₀.2.1 x t).ne'
    have d₁ := differentiableAt_of_deriv_ne_zero (hd x t).ne'
    rw [deriv_fun_add (d₀.const_mul _) (d₁.const_mul _), deriv_const_mul _ d₀,
      deriv_const_mul _ d₁]
    simpa using hlt u hu (h₀.2.1 x t) (hd x t)
  have hord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a,
      p.1 ∈ (𝓡∂ 2).boundary S → q.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S') (f p.1) =
        connectedComponentIn ((𝓡∂ 2).boundary S') (f q.1) →
      (1 - u) * φ₀ p + u * φ p = (1 - u) * φ₀ q + u * φ q → p = q := by
    intro u hu p hp q hq hpb hqb hcomp heq
    have hpT : p ∈ T.1.1 := hB ▸ hp
    have hqT : q ∈ T.1.1 := hB ▸ hq
    by_cases e : connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1
    · refine hc.2.2.2 p hp q hq (TangleStack.mem_boundary_prod_real_iff.2 hpb)
        (TangleStack.mem_boundary_prod_real_iff.2 hqb) e ?_
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact absurd heq (hlt u hu (((h₀.2.2 p.1 hpb q.1 hqb).1 e p.2).trans_lt
          (h₀.strictMono q.1 h1)) ((hle p hpT q hqT hpb hqb).1 e h1)).ne
      · exact absurd heq (hlt u hu (((h₀.2.2 q.1 hqb p.1 hpb).1 e.symm q.2).trans_lt
          (h₀.strictMono p.1 h1)) ((hle q hqT p hpT hqb hpb).1 e.symm h1)).ne'
    · rcases ((h₀.2.2 p.1 hpb q.1 hqb).2 e).1 hcomp with h1 | h1
      · exact absurd heq (hlt u hu (((h₀.2.2 p.1 hpb q.1 hqb).2 e).2 h1 p.2 q.2)
          ((hle p hpT q hqT hpb hqb).2 e h1)).ne
      · exact absurd heq (hlt u hu (((h₀.2.2 q.1 hqb p.1 hpb).2 (Ne.symm e)).2 h1 q.2 p.2)
          ((hle q hqT p hpT hqb hpb).2 (Ne.symm e) h1)).ne'
  have hu1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.1 :=
    contDiff_fst.contMDiff
  have hu2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.2 :=
    contDiff_snd.contMDiff
  refine ⟨n, m, fun u i => heightMap f (fun p => (1 - u) * φ₀ p + u * φ p) ∘ c i,
    fun u j => heightMap f (fun p => (1 - u) * φ₀ p + u * φ p) ∘ a j, σ,
    ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => isTangleParam_heightMap h (hsm u) (hder u hu) hc (hord u hu), ?_, ?_⟩
  · have hci := (hc.1.1.1 i).comp hu2
    exact (h.contMDiff.comp (contMDiff_fst.comp hci)).prodMk
      (((contMDiff_const.sub hu1).mul (h₀.1.comp hci)).add (hu1.mul (hφ.comp hci)))
  · have haj := (hc.1.2.1 j).comp (s := univ ×ˢ bandRect) hu2.contMDiffOn fun p hp => hp.2
    have hu1' := hu1.contMDiffOn (s := univ ×ˢ bandRect)
    exact (h.contMDiff.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn haj)).prodMk
      (((contMDiffOn_const.sub hu1').mul (h₀.1.comp_contMDiffOn haj)).add
        (hu1'.mul (hφ.comp_contMDiffOn haj)))
  · refine (image_heightMap_param hT).trans ?_
    simp
  · refine (Prod.ext hT' (funext he')).trans ((image_heightMap_param hT).trans ?_)
    simp

end Published5
