/-
Link diagrams on a surface: pictures made of graphs in a window of a plane chart.
-/
import Canon.Lemmas.SurfaceDiagram.GraphIsotopyField
import Canon.Lemmas.Analysis.GraphField

/-!
# Graph pictures of a link diagram

In a closed window `|x - z₀ 0| ≤ r₁`, `|y - z₀ 1| ≤ r₂` of smooth plane coordinates a link
diagram on a surface may be the union of the graphs of finitely many smooth functions of the
first coordinate, with the marked corners at the common points of two graphs given by signs.
Such a picture determines the diagram in the window.

## Main definitions

* `Skein.SurfaceDiagram.IsGraphPicture e z₀ r₁ r₂ f δ D`: in the window of the chart `e` the
  diagram `D` is the union of the graphs of the functions `f i`, with the marks `δ i j`.
* `Skein.SurfaceDiagram.AgreeOff e z₀ r₁ r₂ D D'`: the diagrams `D` and `D'` have the same
  curves and marks outside the open window.

## Main results

* `Skein.SurfaceDiagram.IsGraphPicture.mark_eq_false`: nothing is marked at a point of the open
  window which is not on two graphs.
* `Skein.SurfaceDiagram.IsGraphPicture.eq_of_agreeOff`: two diagrams with the same graph picture
  in a window which agree outside the open window are equal.
* `Skein.SurfaceDiagram.IsGraphPicture.of_isImage`: the image of a graph picture under a map
  which carries the sides of the graphs to the sides of other graphs is a graph picture.
* `Skein.SurfaceDiagram.IsGraphPicture.exists_isotopic_of_field`,
  `Skein.SurfaceDiagram.IsGraphPicture.exists_isotopic_of_isotopy`,
  `Skein.SurfaceDiagram.IsGraphPicture.exists_isotopic_of_sign_eq`: an isotopic diagram with a
  given graph picture, from a vertical field, from a plane isotopy, and for graphs with the
  same crossings over the same abscissae.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- The link diagram `D` is a **graph picture** in the closed window `|x - z₀ 0| ≤ r₁`,
`|y - z₀ 1| ≤ r₂` of the plane chart `e`, with coordinates `(x, y) = (e q 0, e q 1)`: the
functions `f i` are smooth, their graphs over the window lie strictly inside its range of
heights, in the window the diagram is the union of these graphs, and at a common point of the
`i`-th and the `j`-th graph, `i < j`, over the abscissa `x₁` strictly inside the window, the
marked pair of corners is the set where `δ i j x₁ * ((y - f i x) * (y - f j x))` is positive:
the corners above and below both graphs for `δ i j x₁ = 1`, the corners between them for
`δ i j x₁ = -1`. -/
structure IsGraphPicture [IsManifold (𝓡∂ 2) ∞ F]
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) {n : ℕ} (f : Fin n → ℝ → ℝ)
    (δ : Fin n → Fin n → ℝ → ℝ) (D : SurfaceDiagram B) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  /-- The graphs over the window lie strictly inside its range of heights. -/
  abs_sub_lt : ∀ i x, |x - z₀ 0| ≤ r₁ → |f i x - z₀ 1| < r₂
  /-- In the window the diagram is the union of the graphs. -/
  mem_iff : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
    (q ∈ D.carrier ↔ ∃ i, e q 1 = f i (e q 0))
  /-- The marks at the common points of two graphs. -/
  mark_eq : ∀ i j, i < j → ∀ x, |x - z₀ 0| < r₁ → f i x = f j x →
    D.mark (e.symm !₂[x, f i x]) =
      ((fun q => 0 < δ i j x * ((e q 1 - f i (e q 0)) * (e q 1 - f j (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x, f i x])) Prop)

/-- The link diagrams `D` and `D'` **agree outside the open window** `|x - z₀ 0| < r₁`,
`|y - z₀ 1| < r₂` of the plane chart `e`: same curves and same marks at all points which are
not in the chart or whose coordinates are not strictly inside the window. -/
def AgreeOff [IsManifold (𝓡∂ 2) ∞ F] (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) (D D' : SurfaceDiagram B) : Prop :=
  ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
    (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}

/-- A link diagram agrees with itself outside every window. -/
theorem AgreeOff.refl [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : AgreeOff e z₀ r₁ r₂ D D :=
  fun _ _ => ⟨Iff.rfl, rfl⟩

/-- Agreement outside a window is symmetric. -/
theorem AgreeOff.symm [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : AgreeOff e z₀ r₁ r₂ D D') :
    AgreeOff e z₀ r₁ r₂ D' D :=
  fun q hq => ⟨(h q hq).1.symm, (h q hq).2.symm⟩

/-- Agreement outside a window is transitive. -/
theorem AgreeOff.trans [IsManifold (𝓡∂ 2) ∞ F]
    {D D' D'' : SurfaceDiagram B} (h : AgreeOff e z₀ r₁ r₂ D D')
    (h' : AgreeOff e z₀ r₁ r₂ D' D'') : AgreeOff e z₀ r₁ r₂ D D'' :=
  fun q hq => ⟨(h q hq).1.trans (h' q hq).1, (h q hq).2.trans (h' q hq).2⟩

/-- Diagrams which agree outside a window agree outside every larger window. -/
theorem AgreeOff.mono [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} {ρ₁ ρ₂ : ℝ} (h : AgreeOff e z₀ ρ₁ ρ₂ D D')
    (h₁ : ρ₁ ≤ r₁) (h₂ : ρ₂ ≤ r₂) : AgreeOff e z₀ r₁ r₂ D D' :=
  fun q hq => h q fun hqs hq' => hq hqs ⟨hq'.1.trans_le h₁, hq'.2.trans_le h₂⟩

/-- The open window of the plane is open. -/
theorem isOpen_window (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    IsOpen {z : EuclideanSpace ℝ (Fin 2) | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂} := by
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (isOpen_lt ((h0.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((h1.sub continuous_const).abs) continuous_const)

/-- In a graph picture nothing is marked at a point strictly inside the window which is not a
common point of two of the graphs. -/
theorem IsGraphPicture.mark_eq_false [IsManifold (𝓡∂ 2) ∞ F] (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ} {f : Fin n → ℝ → ℝ}
    {δ : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B} (hD : IsGraphPicture e z₀ r₁ r₂ f δ D)
    {z : EuclideanSpace ℝ (Fin 2)} (hz₁ : |z 0 - z₀ 0| < r₁) (hz₂ : |z 1 - z₀ 1| < r₂)
    (hz : ∀ i j, i < j → ¬ (z 1 = f i (z 0) ∧ z 1 = f j (z 0))) :
    D.mark (e.symm z) = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 (e.symm z)) Prop) := by
  have hzt : z ∈ e.target := hW ⟨hz₁.le, hz₂.le⟩
  have hq : e.symm z ∈ e.source := e.map_target hzt
  have hez : e (e.symm z) = z := e.right_inv hzt
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  refine D.mark_eq_false_of_isGraphAt he hq (P := {w | ∃ i, w 1 = f i (w 0)})
    (isOpen_window z₀ r₁ r₂) (by rw [hez]; exact ⟨hz₁, hz₂⟩)
    (fun x hx hxU => hD.mem_iff x hx hxU.1.le hxU.2.le) ?_
  rw [hez]
  rintro ⟨i, hi⟩
  refine ⟨0, f i, {w | ∀ j, j ≠ i → w 1 ≠ f j (w 0)}, hD.contDiff i, ?_, ?_, ?_⟩
  · have hset : {w : EuclideanSpace ℝ (Fin 2) | ∀ j, j ≠ i → w 1 ≠ f j (w 0)} =
        ⋂ j, ⋂ (_ : j ≠ i), {w | w 1 ≠ f j (w 0)} := by
      ext w
      simp
    rw [hset]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_ne_fun h1 ((hD.contDiff j).continuous.comp h0)
  · intro j hj hzj
    rcases lt_or_gt_of_ne hj with h | h
    · exact hz j i h ⟨hzj, hi⟩
    · exact hz i j h ⟨hi, hzj⟩
  · intro w hw
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji
        simpa using hj
      · exact absurd hj (hw j hji)
    · intro h
      exact ⟨i, by simpa using h⟩

/-- Two link diagrams which are graph pictures of the same graphs with the same signs in a
window and agree outside the open window are equal. -/
theorem IsGraphPicture.eq_of_agreeOff [IsManifold (𝓡∂ 2) ∞ F] (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ} {f : Fin n → ℝ → ℝ}
    {δ : Fin n → Fin n → ℝ → ℝ} {D D' : SurfaceDiagram B} (hD : IsGraphPicture e z₀ r₁ r₂ f δ D)
    (hD' : IsGraphPicture e z₀ r₁ r₂ f δ D') (hoff : AgreeOff e z₀ r₁ r₂ D D') : D = D' := by
  refine ext' ?_ ?_
  · ext q
    by_cases hq : q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂
    · rw [hD.mem_iff q hq.1 hq.2.1.le hq.2.2.le, hD'.mem_iff q hq.1 hq.2.1.le hq.2.2.le]
    · exact (hoff q fun h1 h2 => hq ⟨h1, h2⟩).1
  · funext q
    by_cases hq : q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂
    · obtain ⟨hqs, h1, h2⟩ := hq
      have hqe : e.symm (e q) = q := e.left_inv hqs
      by_cases hc : ∃ i j, i < j ∧ e q 1 = f i (e q 0) ∧ e q 1 = f j (e q 0)
      · obtain ⟨i, j, hij, hi, hj⟩ := hc
        have hx : f i (e q 0) = f j (e q 0) := hi.symm.trans hj
        have hp : (!₂[e q 0, f i (e q 0)] : EuclideanSpace ℝ (Fin 2)) = e q := by
          ext k
          fin_cases k <;> simp [hi]
        have m1 := hD.mark_eq i j hij (e q 0) h1 hx
        have m2 := hD'.mark_eq i j hij (e q 0) h1 hx
        have hpq : e.symm !₂[e q 0, f i (e q 0)] = q := by rw [hp, hqe]
        rw [mark_congr D hpq] at m1
        rw [mark_congr D' hpq] at m2
        exact m1.trans m2.symm
      · have hc' : ∀ i j, i < j → ¬ (e q 1 = f i (e q 0) ∧ e q 1 = f j (e q 0)) :=
          fun i j hij h => hc ⟨i, j, hij, h.1, h.2⟩
        have m1 := hD.mark_eq_false he hW h1 h2 hc'
        have m2 := hD'.mark_eq_false he hW h1 h2 hc'
        rw [mark_congr D hqe] at m1
        rw [mark_congr D' hqe] at m2
        exact m1.trans m2.symm
    · exact (hoff q fun h1 h2 => hq ⟨h1, h2⟩).2

/-! ### Images of graph pictures -/

/-- **The image of a graph picture under a map which carries graphs to graphs.**  Let `D` be a
graph picture of the graphs `f i` in a window of a plane chart `e`, and let `D₁` be the image of
`D` under a homeomorphism `φ` of the surface which is the identity near every point outside the
chart and in the chart is a map `Ψ` of the plane, the identity outside a closed subset `K` of
the open window, which carries each side of the graph of `f i` to the same side of the graph of
`g i`: the sign of `y - g i x` at `Ψ z` is the sign of `y - f i x` at `z`.  Then `D₁` is the
graph picture of the `g i` in the window, with the signs `δ'` which at the image of a common
point of two graphs are the signs `δ` at the point, and agrees with `D` outside the open
window. -/
theorem IsGraphPicture.of_isImage [IsManifold (𝓡∂ 2) ∞ F]
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ} {D D₁ : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgW : ∀ i x, |x - z₀ 0| ≤ r₁ → |g i x - z₀ 1| < r₂) {φ : F ≃ₜ F} (him : IsImage φ D D₁)
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hout : ∀ q ∉ e.source, ∀ᶠ x in 𝓝 q, φ x = x)
    (hin : ∀ q ∈ e.source, φ q ∈ e.source ∧ e (φ q) = Ψ (e q))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsClosed K)
    (hKW : K ⊆ {z | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂}) (hΨK : ∀ z ∉ K, Ψ z = z)
    (hsign : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - z₀ 0| ≤ r₁ → |z 1 - z₀ 1| ≤ r₂ → ∀ i,
      SignType.sign ((Ψ z) 1 - g i ((Ψ z) 0)) = SignType.sign (z 1 - f i (z 0)))
    (hδ : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - z₀ 0| ≤ r₁ → |z 1 - z₀ 1| ≤ r₂ → ∀ i j, i < j →
      z 1 = f i (z 0) → z 1 = f j (z 0) → δ' i j ((Ψ z) 0) = δ i j (z 0)) :
    IsGraphPicture e z₀ r₁ r₂ g δ' D₁ ∧ AgreeOff e z₀ r₁ r₂ D D₁ := by
  have hfix : ∀ q ∈ e.source, e q ∉ K → φ q = q := by
    intro q hq hqK
    obtain ⟨h1, h2⟩ := hin q hq
    rw [hΨK _ hqK] at h2
    exact e.injOn h1 hq h2
  have hoffW : ∀ q, ¬ (q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂) →
      φ q = q ∧ ∀ᶠ x in 𝓝 q, φ x = x := by
    intro q hq
    by_cases hqs : q ∈ e.source
    · have hqK : e q ∉ K := fun hqK => hq ⟨hqs, hKW hqK⟩
      refine ⟨hfix q hqs hqK, ?_⟩
      filter_upwards [(e.isOpen_inter_preimage hK.isOpen_compl).mem_nhds ⟨hqs, hqK⟩] with x hx
      exact hfix x hx.1 hx.2
    · exact ⟨(hout q hqs).self_of_nhds, hout q hqs⟩
  have hinW : ∀ q, (φ q ∈ e.source ∧ |e (φ q) 0 - z₀ 0| < r₁ ∧ |e (φ q) 1 - z₀ 1| < r₂) →
      q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂ := by
    intro q hq
    by_contra hcon
    rw [(hoffW q hcon).1] at hq
    exact hcon hq
  have hcar : ∀ q, φ q ∈ D₁.carrier ↔ q ∈ D.carrier := by
    intro q
    rw [← him.1]
    exact φ.injective.mem_set_image
  have hzero : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ → ∀ i,
      (e (φ q) 1 = g i (e (φ q) 0) ↔ e q 1 = f i (e q 0)) := by
    intro q hq h0 h1 i
    have h2 := hsign (e q) h0 h1 i
    rw [← (hin q hq).2] at h2
    rw [← sub_eq_zero, ← sign_eq_zero_iff, h2, sign_eq_zero_iff, sub_eq_zero]
  refine ⟨⟨hg, hgW, ?_, ?_⟩, ?_⟩
  · -- the curves in the window
    intro q' hq' h0 h1
    obtain ⟨q, rfl⟩ := φ.surjective q'
    have hq : q ∈ e.source ∧ |e q 0 - z₀ 0| ≤ r₁ ∧ |e q 1 - z₀ 1| ≤ r₂ := by
      by_cases hq : q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂
      · exact ⟨hq.1, hq.2.1.le, hq.2.2.le⟩
      · rw [(hoffW q hq).1] at hq' h0 h1
        exact ⟨hq', h0, h1⟩
    rw [hcar, hD.mem_iff q hq.1 hq.2.1 hq.2.2]
    exact exists_congr fun i => (hzero q hq.1 hq.2.1 hq.2.2 i).symm
  · -- the marks at the common points of two graphs
    intro i j hij x hx hgx
    have hw't : (!₂[x, g i x] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
      hW ⟨by simpa using hx.le, by simpa using (hgW i x hx.le).le⟩
    have hew' : e (e.symm !₂[x, g i x]) = !₂[x, g i x] := e.right_inv hw't
    obtain ⟨q, hqφ⟩ := φ.surjective (e.symm !₂[x, g i x])
    obtain ⟨hqs, hq0, hq1⟩ := hinW q (by
      rw [hqφ, hew']
      exact ⟨e.map_target hw't, by simpa using hx, by simpa using hgW i x hx.le⟩)
    have hfi : e q 1 = f i (e q 0) :=
      (hzero q hqs hq0.le hq1.le i).1 (by rw [hqφ, hew']; simp)
    have hfj : e q 1 = f j (e q 0) :=
      (hzero q hqs hq0.le hq1.le j).1 (by rw [hqφ, hew']; simp [hgx])
    have hqe : e.symm !₂[e q 0, f i (e q 0)] = q := by
      rw [← hfi, ← PlaneIsotopy.eq_mk_apply, e.left_inv hqs]
    have m := (mark_congr D hqe _).1 (hD.mark_eq i j hij (e q 0) hq0 (hfi.symm.trans hfj))
    have hδx : δ' i j x = δ i j (e q 0) := by
      have h3 := hδ (e q) hq0.le hq1.le i j hij hfi hfj
      rw [← (hin q hqs).2, hqφ, hew'] at h3
      simpa using h3
    have key : D₁.mark (φ q) = ((fun p => p ∈ {p : F | 0 < δ' i j x *
        ((e p 1 - g i (e p 0)) * (e p 1 - g j (e p 0)))} : F → Prop) :
        Filter.Germ (𝓝 (φ q)) Prop) := by
      refine (him.mark_iff φ q _).2 ?_
      rw [m, germ_eq_iff]
      filter_upwards [(e.isOpen_inter_preimage (isOpen_window z₀ r₁ r₂)).mem_nhds
        ⟨hqs, hq0, hq1⟩] with p hp
      obtain ⟨hps, hp0, hp1⟩ := hp
      have s1 := hsign (e p) hp0.le hp1.le i
      have s2 := hsign (e p) hp0.le hp1.le j
      rw [← (hin p hps).2] at s1 s2
      show _ ↔ 0 < δ' i j x * ((e (φ p) 1 - g i (e (φ p) 0)) * (e (φ p) 1 - g j (e (φ p) 0)))
      rw [hδx, ← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, sign_mul, sign_mul, s1,
        s2]
    exact (mark_congr D₁ hqφ _).1 key
  · -- outside the open window
    intro q hq
    obtain ⟨h1, h2⟩ := hoffW q fun h => hq h.1 h.2
    refine ⟨by rw [← hcar q, h1], ?_⟩
    obtain ⟨N, hN⟩ := exists_germ_eq (D.mark q)
    have h5 : D.mark q = ((fun x => φ x ∈ N : F → Prop) : Filter.Germ (𝓝 q) Prop) := by
      rw [hN, germ_eq_iff]
      filter_upwards [h2] with x hx
      rw [hx]
    have h6 := (him.mark_iff φ q N).2 h5
    rw [hN]
    exact ((mark_congr D₁ h1 _).1 h6).symm

/-! ### Isotopies of graph pictures -/

/-- **Graphs carried by the steps of a vertical field.**  Let `D` be a graph picture of the
graphs `g i` in a window of a smooth chart, let the `h i` be smooth functions whose graphs over
the window lie strictly inside its range of heights, and let `V (t, x, y)` be a smooth function
which vanishes unless `(x, y)` lies in a compact subset `K` of the open window, with
`V (t, x, g i x + t * (h i x - g i x)) = h i x - g i x` for the times `t` of `[0, 1]` and the
abscissae of the window.  Then there is a link diagram isotopic to `D` which is the graph
picture of the `h i` with the same signs in the window and agrees with `D` outside the open
window. -/
theorem IsGraphPicture.exists_isotopic_of_field [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {g h : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ g δ D) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hhW : ∀ i x, |x - z₀ 0| ≤ r₁ → |h i x - z₀ 1| < r₂)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKW : K ⊆ {z | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂})
    {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hVK : ∀ t x y, !₂[x, y] ∉ K → V (t, x, y) = 0)
    (hVg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i x, |x - z₀ 0| ≤ r₁ →
      V (t, x, g i x + t * (h i x - g i x)) = h i x - g i x) :
    ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧ IsGraphPicture e z₀ r₁ r₂ h δ D' ∧
      AgreeOff e z₀ r₁ r₂ D D' := by
  have hKe : K ⊆ e.target := fun z hz => hW ⟨(hKW hz).1.le, (hKW hz).2.le⟩
  obtain ⟨N, hNpos, hN⟩ := exists_homeomorph_of_vertical_field (B := B) hB he hK hKe hV hVK
  obtain ⟨φ, S, hiso, hout, hin, hmono, hSK, hnode⟩ := hN N le_rfl
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hSg : ∀ i x, |x - z₀ 0| ≤ r₁ → S x (g i x) = h i x := by
    intro i x hx
    rw [hnode x (g i x) (h i x - g i x) fun j hj => hVg _
      ⟨by positivity, (div_le_one hNpos').2 (by exact_mod_cast hj.le)⟩ i x hx,
      div_self hNpos'.ne']
    ring
  obtain ⟨D₁, him, hD₁⟩ := hiso D
  obtain ⟨h1, h2⟩ := hD.of_isImage hW hh hhW him (Ψ := fun z => !₂[z 0, S (z 0) (z 1)])
    hout hin hK.isClosed hKW (fun z hz => by
      rw [hSK (z 0) (z 1) (by rwa [← PlaneIsotopy.eq_mk_apply]), ← PlaneIsotopy.eq_mk_apply])
    (fun z hz0 _ i => by
      have h3 : (!₂[z 0, S (z 0) (z 1)] : EuclideanSpace ℝ (Fin 2)) 1 = S (z 0) (z 1) := by simp
      have h4 : (!₂[z 0, S (z 0) (z 1)] : EuclideanSpace ℝ (Fin 2)) 0 = z 0 := by simp
      rw [h3, h4, ← hSg i _ hz0]
      rcases lt_trichotomy (z 1) (g i (z 0)) with h | h | h
      · rw [sign_neg (sub_neg.2 (hmono _ h)), sign_neg (sub_neg.2 h)]
      · rw [h]
        simp
      · rw [sign_pos (sub_pos.2 (hmono _ h)), sign_pos (sub_pos.2 h)])
    (δ' := δ) (fun z _ _ i j _ _ _ => by
      show δ i j ((!₂[z 0, S (z 0) (z 1)] : EuclideanSpace ℝ (Fin 2)) 0) = δ i j (z 0)
      simp)
  exact ⟨D₁, hD₁, h1, h2⟩

/-- **A plane isotopy which carries graphs to graphs carries a graph picture to a graph
picture.**  Let `D` be a graph picture of the graphs `f i` in a window of a smooth chart, and
let `G` be an isotopy of the plane, the identity outside a compact subset `K` of the open
window, whose time-one map carries each side of the graph of `f i` in the window to the same
side of the graph of `g i`: the sign of `y - g i x` at the image of `z` is the sign of
`y - f i x` at `z`.  Then there is a link diagram isotopic to `D` which is the graph picture of
the `g i` in the window, with the signs `δ'` which at the image of a common point of two graphs
are the signs `δ` at the point, and agrees with `D` outside the open window. -/
theorem IsGraphPicture.exists_isotopic_of_isotopy [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgW : ∀ i x, |x - z₀ 0| ≤ r₁ → |g i x - z₀ 1| < r₂)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKW : K ⊆ {z | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂})
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1) (hG0 : ∀ x, G (0, x) = (0, x))
    (hGK : ∀ t, ∀ x ∉ K, G (t, x) = (t, x))
    (hsign : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - z₀ 0| ≤ r₁ → |z 1 - z₀ 1| ≤ r₂ → ∀ i,
      SignType.sign ((G (1, z)).2 1 - g i ((G (1, z)).2 0)) = SignType.sign (z 1 - f i (z 0)))
    (hδ : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - z₀ 0| ≤ r₁ → |z 1 - z₀ 1| ≤ r₂ → ∀ i j, i < j →
      z 1 = f i (z 0) → z 1 = f j (z 0) → δ' i j ((G (1, z)).2 0) = δ i j (z 0)) :
    ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧ IsGraphPicture e z₀ r₁ r₂ g δ' D' ∧
      AgreeOff e z₀ r₁ r₂ D D' := by
  have hKe : K ⊆ e.target := fun z hz => hW ⟨(hKW hz).1.le, (hKW hz).2.le⟩
  obtain ⟨φ, hφB, hφiso, -, hφi, hφev⟩ := exists_diffeomorph_of_chart hB he hK hKe G hG1 hG0 hGK
  obtain ⟨D₁, him⟩ := exists_isImage φ hφB D
  obtain ⟨h1, h2⟩ := hD.of_isImage hW hg hgW (φ := φ.toHomeomorph) him
    (Ψ := fun z => (G (1, z)).2) hφev hφi hK.isClosed hKW (fun z hz => by rw [hGK 1 z hz]) hsign
    hδ
  exact ⟨D₁, hφiso D D₁ him, h1, h2⟩

/-- **Graphs with the same crossings over the same abscissae.**  Let `D` be a graph picture of
the graphs `g i` in a window of a smooth chart, and let the `h i` be smooth functions with
graphs strictly inside the range of heights of the window which agree with the `g i` near its
two sides.  Suppose that over every abscissa of the window the differences `g i - g j` and
`h i - h j` have the same sign, that two graphs of either system which meet have different
slopes there, and that over one abscissa at most one pair of graphs meets.  Then there is a link
diagram isotopic to `D` which is the graph picture of the `h i` with the same signs in the
window and agrees with `D` outside the open window. -/
theorem IsGraphPicture.exists_isotopic_of_sign_eq [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {g h : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ g δ D) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hhW : ∀ i x, |x - z₀ 0| ≤ r₁ → |h i x - z₀ 1| < r₂) {r : ℝ} (hr : r < r₁)
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → g i x = h i x)
    (hsign : ∀ i j x, |x - z₀ 0| ≤ r₁ →
      SignType.sign (g i x - g j x) = SignType.sign (h i x - h j x))
    (htr : ∀ i j x, |x - z₀ 0| ≤ r₁ → i ≠ j → g i x = g j x →
      deriv (g i) x ≠ deriv (g j) x ∧ deriv (h i) x ≠ deriv (h j) x)
    (hone : ∀ i j i' j' x, |x - z₀ 0| ≤ r₁ → i ≠ j → i' ≠ j' → g i x = g j x →
      g i' x = g j' x → (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) :
    ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧ IsGraphPicture e z₀ r₁ r₂ h δ D' ∧
      AgreeOff e z₀ r₁ r₂ D D' := by
  obtain ⟨K, V, hK, hKW, hV, hVK, hVg⟩ := GraphField.exists_field hD.contDiff hh hr
    hD.abs_sub_lt hhW hside hsign htr hone
  exact hD.exists_isotopic_of_field hB he hW hh hhW hK hKW hV hVK hVg

end SurfaceDiagram

end Skein
