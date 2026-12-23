/-
The sign of a band in a parallelized manifold.
-/
import Canon.Lemmas.Skein.FrameSign.Flag
import Canon.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The sign of a band in a parallelized manifold

A parallelization of a manifold `M` identifies every tangent space of `M` with a subspace of
`ℝ³`, continuously in the point (`Skein.FrameSign.IsParallelization`).  Along a band
`β : ℝ × ℝ → M` the images of the derivative of `β` along the band and of its derivative across
the band are two independent vectors of `ℝ³`, and they determine a frame of `ℝ³`
(`Skein.FrameSign.bandFrame`).  As the band is run through once, these frames describe a closed
curve, whose sign is `Skein.FrameSign.bandLoop`.  The sign of the band
(`Skein.FrameSign.bandSign`) is the opposite of the sign of this closed curve, and the sign of
a family of bands (`Skein.FrameSign.linkSignOf`) is the product of the signs of its bands.

## Main definitions and results

* `Skein.FrameSign.IsParallelization J τ`: the map `τ` from the tangent bundle of `M` to `ℝ³`
  is a parallelization.
* `Skein.FrameSign.bandFrame J τ β q`: the frame of the band `β` at the point `q` of the strip.
* `Skein.FrameSign.bandLoop`, `Skein.FrameSign.bandSign`, `Skein.FrameSign.linkSignOf`: the
  sign of the curve of frames of a band, the sign of a band, the sign of a family of bands.
* `Skein.FrameSign.continuousOn_bandFrame`: the frames of a band depend continuously on the
  point of the strip.
* `Skein.FrameSign.bandFrame_add_one`: the frames of a band have period `1`.
* `Skein.FrameSign.seg_bandFrame_level`: the sign of the curve of frames along any level of a
  band is the sign of the curve of frames along its core.
-/

open scoped Manifold ContDiff
open Matrix Set FundamentalGroup

noncomputable section

namespace Skein

namespace FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `τ` from the tangent bundle of `M` to `ℝ³` is a **parallelization** of `M`: it is
continuous, and on every tangent space it is linear and injective. -/
structure IsParallelization [IsManifold J ∞ M] (τ : TangentBundle J M → Fin 3 → ℝ) : Prop where
  /-- A parallelization is continuous on the tangent bundle. -/
  continuous : Continuous τ
  /-- A parallelization is additive on every tangent space. -/
  map_add : ∀ (x : M) (v w : TangentSpace J x), τ ⟨x, v + w⟩ = τ ⟨x, v⟩ + τ ⟨x, w⟩
  /-- A parallelization is homogeneous on every tangent space. -/
  map_smul : ∀ (x : M) (c : ℝ) (v : TangentSpace J x), τ ⟨x, c • v⟩ = c • τ ⟨x, v⟩
  /-- A parallelization is injective on every tangent space. -/
  injective : ∀ (x : M) (v : TangentSpace J x), τ ⟨x, v⟩ = 0 → v = 0

/-- The **frame of a band** `β : ℝ × ℝ → M` at the point `q` of the strip, for a
parallelization `τ` of `M`: the frame of the pair of vectors of `ℝ³` that `τ` gives to the
derivative of `β` along the band and to its derivative across the band at `q`. -/
def bandFrame (τ : TangentBundle J M → Fin 3 → ℝ) (β : ℝ × ℝ → M) (q : ℝ × ℝ) : Frame :=
  flagFrame (τ ⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β q (1, 0)⟩)
    (τ ⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β q (0, 1)⟩)

/-- The sign of the closed curve of frames of a band `β` along its core, run through once. -/
def bandLoop (τ : TangentBundle J M → Fin 3 → ℝ) (β : ℝ × ℝ → M) : ℤˣ :=
  seg (fun t => bandFrame J τ β (t, 0)) 0 1

/-- The **sign of a band** for a parallelization: the opposite of the sign of the closed curve
of its frames. -/
def bandSign (τ : TangentBundle J M → Fin 3 → ℝ) (β : ℝ × ℝ → M) : ℤˣ :=
  -bandLoop J τ β

/-- The **sign of a family of bands** for a parallelization: the product of the signs of its
bands. -/
def linkSignOf {n : ℕ} (τ : TangentBundle J M → Fin 3 → ℝ) (b : Fin n → ℝ × ℝ → M) : ℤˣ :=
  ∏ i, bandSign J τ (b i)

variable {J} {τ : TangentBundle J M → Fin 3 → ℝ} {β : ℝ × ℝ → M}

/-- The sign of a family of bands in terms of the signs of the closed curves of frames. -/
theorem linkSignOf_eq {n : ℕ} (τ : TangentBundle J M → Fin 3 → ℝ) (b : Fin n → ℝ × ℝ → M) :
    linkSignOf J τ b = (-1) ^ n * ∏ i, bandLoop J τ (b i) := by
  simp only [linkSignOf, bandSign]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- The derivatives of a smooth map of the plane of period `1` in the first variable have
period `1`. -/
theorem mfderiv_apply_add_one (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ β)
    (hper : ∀ s t, β (s + 1, t) = β (s, t)) (x y : ℝ) (w : ℝ × ℝ) :
    (⟨β (x + 1, y), mfderiv 𝓘(ℝ, ℝ × ℝ) J β (x + 1, y) w⟩ : TangentBundle J M) =
      ⟨β (x, y), mfderiv 𝓘(ℝ, ℝ × ℝ) J β (x, y) w⟩ := by
  let T : ℝ × ℝ → ℝ × ℝ := fun q => q + (1, 0)
  have hT : β ∘ T = β := by
    funext q
    change β (q.1 + 1, q.2 + 0) = β q
    rw [add_zero]
    exact hper q.1 q.2
  have hdT : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T := by
    intro q
    exact (differentiableAt_id.add_const _).mdifferentiableAt
  have h1 : tangentMap 𝓘(ℝ, ℝ × ℝ) J (β ∘ T) ⟨(x, y), w⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℝ) J β (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T ⟨(x, y), w⟩) := by
    rw [tangentMap_comp (hβ.mdifferentiable (by simp)) hdT]
    rfl
  have h2 : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T ⟨(x, y), w⟩ = ⟨(x + 1, y + 0), w⟩ := by
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T (x, y) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_add_const _).trans fderiv_id
    simp only [tangentMap, h3]
    rfl
  rw [hT, h2, add_zero] at h1
  exact h1.symm

/-- The frames of a smooth band of period `1` have period `1`. -/
theorem bandFrame_add_one (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ β)
    (hper : ∀ s t, β (s + 1, t) = β (s, t)) (x y : ℝ) :
    bandFrame J τ β (x + 1, y) = bandFrame J τ β (x, y) := by
  rw [bandFrame, bandFrame, mfderiv_apply_add_one hβ hper, mfderiv_apply_add_one hβ hper]

variable [IsManifold J ∞ M]

/-- The derivative of a smooth map of the plane in a fixed direction is a continuous curve of
tangent vectors. -/
theorem continuous_mfderiv_apply (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ β) (w : ℝ × ℝ) :
    Continuous fun q : ℝ × ℝ =>
      (⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β q w⟩ : TangentBundle J M) := by
  have h1 : Continuous (tangentMap 𝓘(ℝ, ℝ × ℝ) J β) := ContMDiff.continuous_tangentMap hβ (by simp)
  have h2 : Continuous fun q : ℝ × ℝ =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (q, w) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact h1.comp h2

/-- A parallelization carries two independent tangent vectors at a point to two independent
vectors of `ℝ³`. -/
theorem IsParallelization.cross_ne_zero (hτ : IsParallelization J τ) {x : M}
    {v w : TangentSpace J x} (h : LinearIndependent ℝ ![v, w]) :
    τ ⟨x, v⟩ ⨯₃ τ ⟨x, w⟩ ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  intro c d hcd
  rw [← hτ.map_smul, ← hτ.map_smul, ← hτ.map_add] at hcd
  exact LinearIndependent.pair_iff.1 h c d (hτ.injective x _ hcd)

/-- Where the derivative of a band is injective, a parallelization carries its derivatives
along and across the band to two independent vectors of `ℝ³`. -/
theorem IsParallelization.cross_mfderiv_ne_zero (hτ : IsParallelization J τ) {q : ℝ × ℝ}
    (hq : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J β q)) :
    τ ⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β q (1, 0)⟩ ⨯₃
      τ ⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β q (0, 1)⟩ ≠ 0 := by
  refine hτ.cross_ne_zero (LinearIndependent.pair_iff.2 fun c d hcd => ?_)
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) J β q (c, d) = 0 := by
    have e : ((c, d) : ℝ × ℝ) = c • ((1, 0) : ℝ × ℝ) + d • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [← hcd]
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) J β q) e).trans
      (((mfderiv 𝓘(ℝ, ℝ × ℝ) J β q).map_add _ _).trans
        (congrArg₂ (· + ·) ((mfderiv 𝓘(ℝ, ℝ × ℝ) J β q).map_smul _ _)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) J β q).map_smul _ _)))
  have h2 : ((c, d) : ℝ × ℝ) = 0 := hq (h1.trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- The frames of a smooth band depend continuously on the point of the strip, on any set of
points at which the derivative of the band is injective. -/
theorem continuousOn_bandFrame (hτ : IsParallelization J τ)
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ β) {s : Set (ℝ × ℝ)}
    (hs : ∀ q ∈ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J β q)) :
    ContinuousOn (bandFrame J τ β) s :=
  continuousOn_flagFrame_comp (hτ.continuous.comp (continuous_mfderiv_apply hβ _)).continuousOn
    (hτ.continuous.comp (continuous_mfderiv_apply hβ _)).continuousOn
    fun q hq => hτ.cross_mfderiv_ne_zero (hs q hq)

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- The frames of the bands of a family of bands are continuous on the closed strip. -/
theorem continuousOn_bandFrame_strip (hτ : IsParallelization J τ) (hb : IsBandFamily J b)
    (i : Fin n) : ContinuousOn (bandFrame J τ (b i)) {q | |q.2| ≤ 1} :=
  continuousOn_bandFrame hτ (hb.1 i) fun q hq => hb.2.2.1 i q.1 q.2 hq

/-- The frames of a band of a family of bands along a level of the band form a continuous
curve. -/
theorem continuous_bandFrame_level (hτ : IsParallelization J τ) (hb : IsBandFamily J b)
    (i : Fin n) {s : ℝ} (hs : |s| ≤ 1) : Continuous fun t : ℝ => bandFrame J τ (b i) (t, s) :=
  (continuousOn_bandFrame_strip hτ hb i).comp_continuous (by fun_prop) fun _ => hs

/-- The sign of the closed curve of frames of a band along any of its levels is the sign of the
closed curve of its frames along its core. -/
theorem seg_bandFrame_level (hτ : IsParallelization J τ) (hb : IsBandFamily J b) (i : Fin n)
    {s : ℝ} (hs : |s| ≤ 1) :
    seg (fun t => bandFrame J τ (b i) (t, s)) 0 1 = bandLoop J τ (b i) := by
  have hG : ContinuousOn (bandFrame J τ (b i)) (uIcc (0 : ℝ) 1 ×ˢ uIcc 0 s) := by
    refine (continuousOn_bandFrame_strip hτ hb i).mono fun q hq => ?_
    have h1 := abs_sub_left_of_mem_uIcc hq.2
    rw [sub_zero, sub_zero] at h1
    exact h1.trans hs
  have h := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) hG fun u _ => by
    have h1 := bandFrame_add_one (τ := τ) (hb.1 i) (hb.2.1 i) 0 u
    rw [zero_add] at h1
    exact h1.symm
  exact h.symm

end FrameSign

end Skein
