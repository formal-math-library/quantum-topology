/-
Marked discs: embedded discs are marked discs, and marked discs are matched chain by chain.
-/
import Canon.Lemmas.Surface.MarkedPiece
import Canon.Lemmas.Surface.ArcChainCircle
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.RadialExtension
import Canon.Lemmas.Knot.SeifertDiscParam

/-!
# Marked discs

* `Surface.isMarked_range_closedBall`: the image of the closed unit disc under an embedding is a
  marked disc, its boundary circle cut at any increasing sequence of angles;
* `Surface.IsMarked.not_isPlanarAt_iff_of_disc`: the chain of a marked disc is the set of its
  non-planar points;
* `Surface.IsMarked.exists_homeomorph_disc`: two marked discs whose chains have the same number
  of arcs are homeomorphic by a homeomorphism that matches the chains.
-/

open Set Function Metric

noncomputable section

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The closed unit disc -/

/-- The point of the unit circle at a complex number of norm one. -/
def _root_.Circle.ofNormEqOne (w : ℂ) (hw : ‖w‖ = 1) : Circle :=
  ⟨w, mem_sphere_zero_iff_norm.2 hw⟩

/-- The point of the closed unit disc at a point of the unit circle. -/
def circlePoint (z : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨z, by rw [mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

/-- In the closed unit disc the points which are not planar are those of the unit circle. -/
theorem not_isPlanarAt_closedBall_iff (w : closedBall (0 : ℂ) 1) :
    ¬ IsPlanarAt w ↔ ‖(w : ℂ)‖ = 1 := by
  rw [Knot.isPlanarAt_complex_closedBall_iff, not_lt]
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 w.2) h, fun h => h.ge⟩

/-- The homeomorphism of the closed unit disc onto the range of an embedding into a Hausdorff
space. -/
def closedBallHomeomorphRange [T2Space X] (e : C(closedBall (0 : ℂ) 1, X)) (he : Injective e) :
    closedBall (0 : ℂ) 1 ≃ₜ ↥(range e) :=
  haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  (e.continuous.isClosedEmbedding he).isEmbedding.toHomeomorph

/-! ### Marked discs -/

/-- **Embedded discs are marked discs.**  The image of the closed unit disc of `ℂ` under a
continuous injective map into a Hausdorff space, with its boundary circle cut at the angles of an
increasing sequence `θ 0 < θ 1 < ... < θ r = θ 0 + 2π`, `r ≥ 2`, is a marked disc. -/
theorem isMarked_range_closedBall [T2Space X] (e : C(closedBall (0 : ℂ) 1, X))
    (he : Injective e) {r : ℕ} (hr : 2 ≤ r) (θ : ℕ → ℝ) (hθ : ∀ a < r, θ a < θ (a + 1))
    (hθr : θ r = θ 0 + 2 * Real.pi) :
    IsMarked (range e) (List.ofFn fun a : Fin r => discArc e (θ a) (θ (a + 1))) 0 0 := by
  classical
  -- every point of the chain is the image of a point of the unit circle
  have hmem : ∀ x ∈ ⋃ c ∈ List.ofFn (fun a : Fin r => discArc e (θ a) (θ (a + 1))), range c,
      ∃ z : Circle, e (circlePoint z) = x := by
    intro x hx
    obtain ⟨c, hc, s, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hc
    exact ⟨_, rfl⟩
  refine ⟨isOfType_closedBall_complex.of_homeomorph (closedBallHomeomorphRange e he), ?_, ?_, ?_⟩
  · -- the chain is carried to the chain of the circle by the inverse of the embedding
    let f : X → Circle := fun x =>
      if h : ∃ z : Circle, e (circlePoint z) = x then h.choose else 1
    have hf : ∀ z : Circle, f (e (circlePoint z)) = z := by
      intro z
      have h : ∃ z' : Circle, e (circlePoint z') = e (circlePoint z) := ⟨z, rfl⟩
      have h1 : f (e (circlePoint z)) = h.choose := dif_pos h
      have h2 : ((circlePoint h.choose : closedBall (0 : ℂ) 1) : ℂ) = circlePoint z :=
        congrArg Subtype.val (he h.choose_spec)
      rw [h1]
      exact Circle.ext h2
    refine IsClosedChain.of_map (isClosedChain_angleArc hr θ hθ hθr) (by simp) f ?_ ?_
    · intro x hx y hy hxy
      obtain ⟨z, rfl⟩ := hmem x hx
      obtain ⟨w, rfl⟩ := hmem y hy
      rw [hf, hf] at hxy
      rw [hxy]
    · intro i hi s
      simp only [List.getElem_ofFn]
      exact hf _
  · intro c hc
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hc
    rintro _ ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · intro a ha
    obtain ⟨z, hz⟩ := hmem a ha
    have h1 : a = closedBallHomeomorphRange e he (circlePoint z) := Subtype.ext hz.symm
    rw [h1, isPlanarAt_homeomorph_iff, not_isPlanarAt_closedBall_iff]
    exact Circle.norm_coe z

/-- The chain of a marked piece lies in the piece. -/
theorem IsMarked.biUnion_range_subset {A : Set X} {l : List C(unitInterval, X)} {g n : ℕ}
    (h : IsMarked A l g n) : ⋃ c ∈ l, range c ⊆ A :=
  iUnion₂_subset h.subset

/-- The chain of a marked disc is its whole set of non-planar points. -/
theorem IsMarked.not_isPlanarAt_iff_of_disc [T2Space X] {D : Set X}
    {l : List C(unitInterval, X)} (h : IsMarked D l 0 0) (a : ↥D) :
    ¬ IsPlanarAt a ↔ (a : X) ∈ ⋃ c ∈ l, range c := by
  refine ⟨fun ha => ?_, h.not_isPlanarAt a⟩
  obtain ⟨ψ⟩ := nonempty_homeomorph_of_isOfType h.isOfType isOfType_closedBall_complex
  obtain ⟨γ, hγc, hγi, hγr, -⟩ := h.isClosedChain.exists_circle
  have hγl : ∀ z, γ z ∈ ⋃ c ∈ l, range c := fun z => hγr ▸ mem_range_self z
  have hγD : ∀ z, γ z ∈ D := fun z => h.biUnion_range_subset (hγl z)
  -- the disc is carried onto the closed unit disc, its non-planar points onto the unit circle
  have hnorm : ∀ b : ↥D, ¬ IsPlanarAt b ↔ ‖(ψ b : ℂ)‖ = 1 := fun b => by
    rw [← isPlanarAt_homeomorph_iff ψ, not_isPlanarAt_closedBall_iff]
  -- the chain is a circle inside the unit circle, hence all of it
  let g : Circle → Circle := fun z =>
    Circle.ofNormEqOne (ψ ⟨γ z, hγD z⟩ : ℂ) ((hnorm _).1 (h.not_isPlanarAt _ (hγl z)))
  have hg : Continuous g :=
    (continuous_subtype_val.comp (ψ.continuous.comp (hγc.subtype_mk _))).subtype_mk _
  have hgi : Injective g := by
    intro z w hzw
    have h0 : ((g z : Circle) : ℂ) = (g w : Circle) := congrArg Subtype.val hzw
    have h1 : ψ ⟨γ z, hγD z⟩ = ψ ⟨γ w, hγD w⟩ := Subtype.ext h0
    exact hγi (congrArg Subtype.val (ψ.injective h1))
  obtain ⟨z, hz⟩ := Circle.surjective_of_continuous_of_injective hg hgi
    (Circle.ofNormEqOne (ψ a : ℂ) ((hnorm a).1 ha))
  have h0 : ((g z : Circle) : ℂ) = (ψ a : ℂ) := congrArg Subtype.val hz
  have h1 : ψ ⟨γ z, hγD z⟩ = ψ a := Subtype.ext h0
  have h2 : γ z = (a : X) := congrArg Subtype.val (ψ.injective h1)
  exact h2 ▸ hγl z

/-- A subset `s` of a subset `t`, as a subspace of `t`. -/
def subsetHomeomorph {s t : Set X} (h : s ⊆ t) : ↥s ≃ₜ {a : ↥t // (a : X) ∈ s} where
  toFun x := ⟨⟨x, h x.2⟩, x.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A homeomorphism of a marked disc onto the closed unit disc carries the points of the chain,
and no others, to the unit circle. -/
theorem IsMarked.mem_iUnion_iff_mem_sphere [T2Space X] {D : Set X}
    {l : List C(unitInterval, X)} (h : IsMarked D l 0 0) (ψ : ↥D ≃ₜ closedBall (0 : ℂ) 1)
    (a : ↥D) : (a : X) ∈ ⋃ c ∈ l, range c ↔ (ψ a : ℂ) ∈ sphere (0 : ℂ) 1 := by
  rw [← h.not_isPlanarAt_iff_of_disc a, ← isPlanarAt_homeomorph_iff ψ,
    not_isPlanarAt_closedBall_iff, mem_sphere_zero_iff_norm]

/-- A homeomorphism of a marked disc onto the closed unit disc carries the chain of the disc
onto the unit circle. -/
def IsMarked.chainHomeomorph [T2Space X] {D : Set X} {l : List C(unitInterval, X)}
    (h : IsMarked D l 0 0) (ψ : ↥D ≃ₜ closedBall (0 : ℂ) 1) :
    ↥(⋃ c ∈ l, range c) ≃ₜ ↥(sphere (0 : ℂ) 1) :=
  (subsetHomeomorph h.biUnion_range_subset).trans
    ((ψ.subtype (p := fun a : ↥D => (a : X) ∈ ⋃ c ∈ l, range c)
      (q := fun w : closedBall (0 : ℂ) 1 => (w : ℂ) ∈ sphere (0 : ℂ) 1)
      (h.mem_iUnion_iff_mem_sphere ψ)).trans
      (subsetHomeomorph (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1))).symm)

/-- **Matching two marked discs.**  Two marked discs, in Hausdorff spaces, whose chains have the
same number of arcs are homeomorphic by a homeomorphism which matches the chains arc by arc,
parameter by parameter. -/
theorem IsMarked.exists_homeomorph_disc [T2Space X] [T2Space Y] {D : Set X} {D' : Set Y}
    {l : List C(unitInterval, X)} {l' : List C(unitInterval, Y)} (h : IsMarked D l 0 0)
    (h' : IsMarked D' l' 0 0) (hlen : l.length = l'.length) :
    ∃ e : ↥D ≃ₜ ↥D', ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval) (hs : l[i] s ∈ D),
      (e ⟨l[i] s, hs⟩ : Y) = (l'[i]'(hlen ▸ hi)) s := by
  obtain ⟨ψ⟩ := nonempty_homeomorph_of_isOfType h.isOfType isOfType_closedBall_complex
  obtain ⟨ψ'⟩ := nonempty_homeomorph_of_isOfType h'.isOfType isOfType_closedBall_complex
  obtain ⟨κ, hκ⟩ := h.isClosedChain.exists_homeomorph h'.isClosedChain hlen
  -- the homeomorphism of the unit circle which matches the two chains, extended radially
  let σ : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥(sphere (0 : ℂ) 1) :=
    (h.chainHomeomorph ψ).symm.trans (κ.trans (h'.chainHomeomorph ψ'))
  refine ⟨ψ.trans ((Homeomorph.radialExtensionClosedBall σ).trans ψ'.symm), fun i hi s hs => ?_⟩
  have hx : l[i] s ∈ ⋃ c ∈ l, range c := mem_iUnion₂.2 ⟨l[i], List.getElem_mem hi, s, rfl⟩
  have hx' : (l'[i]'(hlen ▸ hi)) s ∈ ⋃ c ∈ l', range c :=
    mem_iUnion₂.2 ⟨l'[i]'(hlen ▸ hi), List.getElem_mem _, s, rfl⟩
  have h1 : κ ⟨l[i] s, hx⟩ = ⟨(l'[i]'(hlen ▸ hi)) s, hx'⟩ := Subtype.ext (hκ i hi s hx)
  have h2 : σ (h.chainHomeomorph ψ ⟨l[i] s, hx⟩) =
      h'.chainHomeomorph ψ' ⟨(l'[i]'(hlen ▸ hi)) s, hx'⟩ := by
    change h'.chainHomeomorph ψ' (κ ((h.chainHomeomorph ψ).symm
      (h.chainHomeomorph ψ ⟨l[i] s, hx⟩))) = _
    rw [Homeomorph.symm_apply_apply, h1]
  have h3 : Homeomorph.radialExtensionClosedBall σ (ψ ⟨l[i] s, hs⟩) =
      ψ' ⟨(l'[i]'(hlen ▸ hi)) s, h'.biUnion_range_subset hx'⟩ := by
    apply Subtype.ext
    rw [Homeomorph.coe_radialExtensionClosedBall]
    have h4 := Homeomorph.radialExtension_of_mem_sphere σ (h.chainHomeomorph ψ ⟨l[i] s, hx⟩)
    rw [h2] at h4
    exact h4
  change ((ψ'.symm (Homeomorph.radialExtensionClosedBall σ (ψ ⟨l[i] s, hs⟩)) : ↥D') : Y) = _
  rw [h3, Homeomorph.symm_apply_apply]

end Surface
