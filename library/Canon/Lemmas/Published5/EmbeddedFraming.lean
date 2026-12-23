/-
Framed functions on embedded copies of `ℝ^m`.
-/
import Canon.Lemmas.Published5.GraphFraming
import Canon.Published5.BordFramedFunction

/-!
# Framed functions on embedded copies of `ℝ^m`

Let `γ` be a smooth embedding of `ℝ^m` in a finite-dimensional space.  The framed functions on its
image are the framed functions on `ℝ^m`.

## Main results

* `Published5.FramedFunctionOn.exists_of_framedFunction`: a framed function on `ℝ^m` gives one on
  every open part of the image.
* `Published5.FramedFunctionOn.exists_framedFunction_range`: every framed function on the image
  arises in this way.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} {S : Set V}

/-- Whether a point is critical does not depend on the local coordinates. -/
theorem IsFramedCoordinateSystem.isRegularPoint_iff [FiniteDimensional ℝ V] {f : S → ℝ} {b : S}
    {v v' : ℕ → V} {φ φ' : EuclideanSpace ℝ (Fin m) → V}
    {G G' : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (h : IsFramedCoordinateSystem f b v φ G) (h' : IsFramedCoordinateSystem f b v' φ' G') :
    IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun (0 : EuclideanSpace ℝ (Fin m)) ↔
      IsRegularPoint (𝓡 m) 𝓘(ℝ) G'.toFun (0 : EuclideanSpace ℝ (Fin m)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  obtain ⟨h1', h2', h3', h4', -⟩ := h'
  rw [← h2] at h3 h3'
  obtain ⟨Φ, h0, hΦ, hd⟩ := exists_partialDiffeomorph_of_isSmoothEmbedding h1 h1'
    (h2'.trans h2.symm) (by filter_upwards [h3, h3'] with u hu hu' h using hu.1 (hu'.2 h))
  have h5 : G'.toFun =ᶠ[𝓝 0] G.toFun ∘ Φ := by
    have h6 : Tendsto φ' (𝓝 0) (𝓝 (φ 0)) := by
      rw [h2, ← h2']
      exact h1'.contMDiff.continuous.continuousAt
    filter_upwards [hd, h6.eventually h3'] with x hx hx'
    have h : φ' x ∈ S := hx'.2 (mem_range_self x)
    rw [← h4' x h]
    simp only [hx, Function.comp_apply] at h ⊢
    exact h4 _ h
  rw [isRegularPoint_iff_of_partialDiffeomorph h0 h5, hΦ]

namespace FramedFunctionOn

/-- Every framed function is of the class of all framed functions. -/
theorem isOfClass_univ (F : FramedFunctionOn m S) : F.IsOfClass univ := fun b => by
  obtain ⟨φ, G, h⟩ := F.exists_framedFunction b
  exact ⟨φ, G, mem_univ G, h⟩

variable [FiniteDimensional ℝ V] {γ : EuclideanSpace ℝ (Fin m) → V}
  (hγ : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ γ)

include hγ

theorem isFramedCoordinateSystem_of_framedFunction
    {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))} {f : S → ℝ}
    (hf : ∀ x (h : γ x ∈ S), f ⟨γ x, h⟩ = G.toFun x) {y : EuclideanSpace ℝ (Fin m)} (hy : γ y ∈ S)
    (hS : ∀ᶠ u in 𝓝 (γ y), u ∈ S ↔ u ∈ range γ) {v : ℕ → V}
    (hv : ∀ i, v i = fderiv ℝ γ y (G.framingVector y i)) :
    IsFramedCoordinateSystem f ⟨γ y, hy⟩ v (fun x => γ (y + x)) (G.translate y) := by
  obtain ⟨h1, h2, h3, h4⟩ := add_coordinates hγ G y
  refine ⟨h1, h2, ?_, fun x h => hf _ h, funext fun i => (hv i).trans (h4 i)⟩
  filter_upwards [hS, h3] with u hu hu' using hu.trans hu'

/-- A framed function on `ℝ^m` gives a framed function on every open part of the image of `γ`. -/
theorem exists_of_framedFunction (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))
    (hS : ∀ b ∈ S, b ∈ range γ ∧ ∀ᶠ u in 𝓝 b, u ∈ S ↔ u ∈ range γ) :
    ∃ F : FramedFunctionOn m S, (∀ x h, F.toFun ⟨γ x, h⟩ = G.toFun x) ∧
      ∀ x h i, F.frame ⟨γ x, h⟩ i = fderiv ℝ γ x (G.framingVector x i) := by
  choose g hg using fun b : S => (hS b b.2).1
  have hg' : ∀ x h, g ⟨γ x, h⟩ = x := fun x h => hγ.isEmbedding.injective (hg ⟨γ x, h⟩)
  have h1 : ∀ x (h : γ x ∈ S), G.toFun (g ⟨γ x, h⟩) = G.toFun x := fun x h => by rw [hg']
  have h2 : ∀ x (h : γ x ∈ S) i, fderiv ℝ γ (g ⟨γ x, h⟩) (G.framingVector (g ⟨γ x, h⟩) i) =
      fderiv ℝ γ x (G.framingVector x i) := fun x h i => by rw [hg']
  refine ⟨⟨fun b => G.toFun (g b), fun b i => fderiv ℝ γ (g b) (G.framingVector (g b) i), ?_⟩,
    h1, h2⟩
  rintro ⟨b, hb⟩
  obtain ⟨⟨x, rfl⟩, h⟩ := hS b hb
  exact ⟨_, _, isFramedCoordinateSystem_of_framedFunction hγ h1 hb h (h2 x hb)⟩

section Chart

variable {y : EuclideanSpace ℝ (Fin m)} (hy : γ y ∈ S)
  (hS : ∀ᶠ u in 𝓝 (γ y), u ∈ S → u ∈ range γ)

include hy hS

/-- Near a point `γ y` of `S`, where `S` lies in the image of `γ`, a framed function on `S` of the
class `K` is a framed function of this class in other coordinates of `ℝ^m`. -/
theorem exists_coordinates {K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))}
    {F : FramedFunctionOn m S} (hF : F.IsOfClass K) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ∀ x h, F.toFun ⟨γ x, h⟩ = g x) :
    ∃ G ∈ K, ∃ Φ : PartialDiffeomorph (𝓡 m) (𝓡 m)
        (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ∞,
      0 ∈ Φ.source ∧ Φ 0 = y ∧ G.toFun =ᶠ[𝓝 0] g ∘ Φ ∧
      ∀ i, F.frame ⟨γ y, hy⟩ i = fderiv ℝ γ y (fderiv ℝ Φ 0 (G.framingVector 0 i)) := by
  obtain ⟨φ, G, hG, h1, h2, h3, h4, h5⟩ := hF ⟨γ y, hy⟩
  obtain ⟨Φ, h0, rfl, hΦ⟩ := exists_partialDiffeomorph_of_isSmoothEmbedding hγ h1 h2 (by
    filter_upwards [hS, h3] with u hu hu' h using hu (hu'.2 h))
  refine ⟨G, hG, Φ, h0, rfl, ?_, fun i => ?_⟩
  · have h6 : Tendsto φ (𝓝 0) (𝓝 (γ (Φ 0))) := by
      rw [← show φ 0 = γ (Φ 0) from h2]
      exact h1.contMDiff.continuous.continuousAt
    filter_upwards [hΦ, h6.eventually h3] with x hx hx'
    have h : φ x ∈ S := hx'.2 (mem_range_self x)
    have h7 := h4 x h
    simp only [hx, Function.comp_apply] at h h7
    exact h7.symm.trans (hg _ h)
  · rw [congrFun h5 i, hΦ.fderiv_eq,
      fderiv_comp 0 (hγ.contMDiff.contDiff.differentiable (by simp) _)
      (Φ.mdifferentiableAt (by simp) h0).differentiableAt]
    rfl

/-- If the framed function on `S` is `k`-typical, then so is a framed function on `ℝ^m` with the
same function. -/
theorem isKTypicalAt_of_isOfClass {k : ℤ} {F : FramedFunctionOn m S}
    (hF : F.IsOfClass {G | G.IsKTypical k})
    {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (hG : ∀ x h, F.toFun ⟨γ x, h⟩ = G.toFun x) :
    G.IsKTypicalAt k y := by
  obtain ⟨G', hG', Φ, h0, rfl, h1, -⟩ := exists_coordinates hγ hy hS hF hG
  exact FramedFunction.IsKTypicalAt.of_partialDiffeomorph (Φ := Φ.symm) (Φ.map_source h0)
    (eventuallyEq_comp_symm h0 h1) (hG' _)

/-- The framing vectors at a point `γ y` of `S` are the images of vectors that frame the function
at `y`. -/
theorem exists_framingVector (F : FramedFunctionOn m S) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hF : ∀ x h, F.toFun ⟨γ x, h⟩ = g x) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin m), (∀ i, F.frame ⟨γ y, hy⟩ i = fderiv ℝ γ y (v i)) ∧
      (∀ i, (¬ IsRegularPoint (𝓡 m) 𝓘(ℝ) g y → morseIndex (𝓡 m) g y ≤ i) → v i = 0) ∧
      (¬ IsRegularPoint (𝓡 m) 𝓘(ℝ) g y → ∀ i j : ℕ, i < morseIndex (𝓡 m) g y →
        j < morseIndex (𝓡 m) g y →
          fderiv ℝ (fderiv ℝ g) y (v i) (v j) = if i = j then -2 else 0) := by
  obtain ⟨G, -, Φ, h0, rfl, hG, h1⟩ := exists_coordinates hγ hy hS F.isOfClass_univ hF
  have hcrit : ¬ IsRegularPoint (𝓡 m) 𝓘(ℝ) g (Φ 0) → fderiv ℝ g (Φ 0) = 0 := fun h =>
    not_not.1 ((isRegularPoint_iff_fderiv_ne_zero (hg.differentiable (by simp) _)).not.1 h)
  have hreg : IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun 0 ↔ IsRegularPoint (𝓡 m) 𝓘(ℝ) g (Φ 0) :=
    isRegularPoint_iff_of_partialDiffeomorph (g := ⟨_, hg.contMDiff⟩) h0 hG
  have hg2 := (hg.of_le (show (2 : ℕ∞ω) ≤ ∞ by norm_cast)).contDiffAt (x := Φ 0)
  have hindex := fun h => morseIndex_of_partialDiffeomorph h0 hG hg2 (hcrit h)
  refine ⟨fun i => fderiv ℝ Φ 0 (G.framingVector 0 i), h1, fun i hi => ?_, fun h i j hi hj => ?_⟩
  · exact (congrArg (fderiv ℝ Φ 0) (G.framingVector_eq_zero fun h h' =>
      (hi (hreg.not.1 h)).not_gt (hindex (hreg.not.1 h) ▸ h'))).trans (map_zero _)
  · exact (fderiv_fderiv_of_partialDiffeomorph h0 hG hg2 (hcrit h) _ _).symm.trans
      (G.fderiv_fderiv_framingVector (hreg.not.2 h) (hindex h ▸ hi) (hindex h ▸ hj))

end Chart

/-- Every framed function on the image of `γ` comes from a framed function on `ℝ^m`. -/
theorem exists_framedFunction_range (F : FramedFunctionOn m (range γ)) :
    ∃ G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)),
      (∀ x h, F.toFun ⟨γ x, h⟩ = G.toFun x) ∧
        ∀ x h i, F.frame ⟨γ x, h⟩ i = fderiv ℝ γ x (G.framingVector x i) := by
  let g (x : EuclideanSpace ℝ (Fin m)) : ℝ := F.toFun ⟨γ x, mem_range_self x⟩
  have hS : ∀ y, ∀ᶠ u in 𝓝 (γ y), u ∈ range γ → u ∈ range γ :=
    fun y => Eventually.of_forall fun _ => id
  have key := fun y => exists_coordinates hγ (mem_range_self y) (hS y) F.isOfClass_univ (g := g)
    fun x h => rfl
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun y => by
    obtain ⟨G, -, Φ, h0, rfl, hG, -⟩ := key y
    exact ((G.toFun.contMDiff.contDiff.contDiffAt (x := Φ.symm (Φ 0))).comp _
      (Φ.symm.contMDiffOn.contDiffOn.contDiffAt (Φ.open_target.mem_nhds
        (Φ.map_source h0)))).congr_of_eventuallyEq
        (eventuallyEq_comp_symm h0 hG)
  choose v hF h0 h1 using fun y =>
    exists_framingVector hγ (mem_range_self y) (hS y) F hg fun x h => rfl
  let G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)) :=
    { toFun := ⟨g, hg.contMDiff⟩
      isGeneralizedMorse := fun y => by
        obtain ⟨G, -, Φ, h0, rfl, hG, -⟩ := key y
        exact isGeneralizedMorse_of_partialDiffeomorph (g := G.toFun) (f := ⟨g, hg.contMDiff⟩)
          (Φ := Φ.symm)
          (Φ.map_source h0) (eventuallyEq_comp_symm h0 hG) G.isGeneralizedMorse
      frame := fun y _ i => v y i
      hessian_frame := fun y hy i j => by
        rw [hessian_eq_fderiv]
        refine (h1 y hy i j i.2 j.2).trans ?_
        simp only [Fin.ext_iff] }
  refine ⟨G, fun x h => rfl, fun y h i => (hF y i).trans (congrArg _ ?_)⟩
  by_cases hy : ¬ IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun y ∧ i < morseIndex (𝓡 m) G.toFun y
  · exact (G.framingVector_eq_frame (x := y) hy.1 hy.2).symm
  · rw [G.framingVector_eq_zero (x := y) fun h h' => hy ⟨h, h'⟩]
    exact h0 y i fun h => not_lt.1 fun h' => hy ⟨h, h'⟩

end FramedFunctionOn

/-- The framed function on the graph of a framed function on `ℝ^m`, with the height as function. -/
def graphFramedFunction (r : ℕ) {m : ℕ} (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))) :
    FramedFunctionOn m (range (graphMap r G.toFun)) where
  toFun b := b.1 (Sum.inr (Fin.last m))
  frame b i := graphBase r m (G.framingVector (graphProj r m b) i)
  exists_framedFunction := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := graph_coordinates G y
    exact ⟨_, _, h1, h2, h3, fun x _ => h4 x, funext h5⟩

end Published5
