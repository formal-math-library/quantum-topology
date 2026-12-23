/-
Surfaces swept out along the components of a link by curves of the shell coordinates.
-/
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Models.BraidShell

/-!
# Shapes in the shell

In the shell of the 4-ball the points near a component of a framed link are `ρ • T i (t, z)`.  A
curve of pairs `(ρ, z)` sweeps a surface along the component.  Its shape is the set of the
oriented tangents of the curve: triples of component, pair and velocity, such that the velocity
followed by the direction of the component is positive.  Carrier, positive bases and framing (the
vector `I` of the disc) depend on the shape only, and commute with unions and with maps that act
on the pairs alone.  So cobordisms of cables may be compared in the space of pairs, of dimension
three, in place of the 4-ball.

## Main definitions and results

* `Lasagna.Shape.carrier`, `Lasagna.Shape.frames`, `Lasagna.Shape.normal`.
* `Lasagna.Surface.HasShape T S Σ`: the surface is swept by the shape.
* `Lasagna.Shape.map Φ S`: the shape moved by maps of the pairs.
* `Lasagna.Shape.image_carrier`, `image_frames`, `image_normal`: moving the surface.
* `Lasagna.Shape.isUnionAlong`: unions along a centred ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A shape: oriented tangents of curves of pairs (radius, place in the disc), one space of pairs
for each component. -/
abbrev Shape (m : ℕ) : Type := Set (Fin m × (ℝ × ℂ) × (ℝ × ℂ))

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)

/-- The point `ρ • T i (t, z)` of the coordinates `(ρ, t, z)`. -/
def shellMap (i : Fin m) (q : ℝ × ℝ × ℂ) : E4 := q.1 • BraidShell.chart T i q.2

/-- The shell coordinates are smooth. -/
theorem contDiff_shellMap (i : Fin m) : ContDiff ℝ ∞ (shellMap T i) :=
  contDiff_fst.smul ((BraidShell.contDiff_chart T i).comp contDiff_snd)

/-- The differential of the shell coordinates. -/
theorem fderiv_shellMap (i : Fin m) (q w : ℝ × ℝ × ℂ) : fderiv ℝ (shellMap T i) q w =
    w.1 • BraidShell.chart T i q.2 + q.1 • fderiv ℝ (BraidShell.chart T i) q.2 w.2 := by
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => BraidShell.chart T i q.2)
      ((fderiv ℝ (BraidShell.chart T i) q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) q :=
    (((BraidShell.contDiff_chart T i).differentiable (by simp)) q.2).hasFDerivAt.comp q
      hasFDerivAt_snd
  have h : HasFDerivAt (shellMap T i)
      (q.1 • (fderiv ℝ (BraidShell.chart T i) q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) +
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).smulRight (BraidShell.chart T i q.2)) q :=
    (hasFDerivAt_fst (p := q)).fun_smul h2
  rw [h.fderiv]
  simp [add_comm]

/-- The differential of the shell coordinates is injective off the origin. -/
theorem injective_fderiv_shellMap (i : Fin m) {q : ℝ × ℝ × ℂ} (hq : q.1 ≠ 0) :
    Function.Injective (fderiv ℝ (shellMap T i) q) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [fderiv_shellMap, ← map_smul] at hw
  obtain ⟨h1, h2⟩ := BraidShell.independent T i _ _ _ hw
  exact Prod.ext h1 ((smul_eq_zero.1 h2).resolve_left hq)

/-- The tangent vector with coordinates `w` at the point with coordinates `(p.1, t, p.2)`. -/
def shellVector (i : Fin m) (p : ℝ × ℂ) (t : ℝ) (w : ℝ × ℝ × ℂ) : TangentBundle (𝓡 4) E4 :=
  ⟨shellMap T i (p.1, t, p.2), fderiv ℝ (shellMap T i) (p.1, t, p.2) w⟩

variable {T} in
/-- The vector `I` of the disc in the shell is the scaled parallel field. -/
theorem Shape.shellVector_normal (i : Fin m) (ρ t : ℝ) (z : ℂ) :
    shellVector T i (ρ, z) t (0, 0, Complex.I) =
      radialField ρ (T.parallelField z Complex.I i t) := by
  rw [BraidShell.radialField_parallelField, shellVector]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show fderiv ℝ (shellMap T i) _ _ = _
  rw [fderiv_shellMap, zero_smul, zero_add]

namespace Shape

/-- The points swept by a shape. -/
def carrier (S : Shape m) : Set E4 :=
  {x | ∃ i p v, (i, p, v) ∈ S ∧ ∃ t : ℝ, x = shellMap T i (p.1, t, p.2)}

/-- The positive bases swept by a shape: those spanned by its velocity and the direction of the
component with a positive determinant. -/
def frames (S : Shape m) : Set (TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4) :=
  {q | ∃ i p v, (i, p, v) ∈ S ∧ ∃ t a b c e : ℝ, 0 < a * e - b * c ∧
    q = (shellVector T i p t (a * v.1, b, a • v.2), shellVector T i p t (c * v.1, e, c • v.2))}

/-- The framing of a shape: the vector `I` of the disc. -/
def normal (S : Shape m) : Set (TangentBundle (𝓡 4) E4) :=
  {x | ∃ i p v, (i, p, v) ∈ S ∧ ∃ t : ℝ, x = shellVector T i p t (0, 0, Complex.I)}

/-- A shape moved by maps of the pairs, one for each component. -/
def map (Φ : Fin m → ℝ × ℂ → ℝ × ℂ) (S : Shape m) : Shape m :=
  (fun q => (q.1, Φ q.1 q.2.1, fderiv ℝ (Φ q.1) q.2.1 q.2.2)) '' S

/-- The shape scaled in the radius. -/
def scale (c : ℝ) (S : Shape m) : Shape m :=
  (fun q => (q.1, (c * q.2.1.1, q.2.1.2), (c * q.2.2.1, q.2.2.2))) '' S

variable {T}

/-- Unions sweep unions. -/
theorem carrier_union (S S' : Shape m) : carrier T (S ∪ S') = carrier T S ∪ carrier T S' := by
  ext x
  simp only [carrier, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨i, p, v, h | h, ht⟩
    exacts [.inl ⟨i, p, v, h, ht⟩, .inr ⟨i, p, v, h, ht⟩]
  · rintro (⟨i, p, v, h, ht⟩ | ⟨i, p, v, h, ht⟩)
    exacts [⟨i, p, v, .inl h, ht⟩, ⟨i, p, v, .inr h, ht⟩]

/-- Unions have the union of the positive bases. -/
theorem frames_union (S S' : Shape m) : frames T (S ∪ S') = frames T S ∪ frames T S' := by
  ext x
  simp only [frames, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨i, p, v, h | h, ht⟩
    exacts [.inl ⟨i, p, v, h, ht⟩, .inr ⟨i, p, v, h, ht⟩]
  · rintro (⟨i, p, v, h, ht⟩ | ⟨i, p, v, h, ht⟩)
    exacts [⟨i, p, v, .inl h, ht⟩, ⟨i, p, v, .inr h, ht⟩]

/-- Unions have the union of the framings. -/
theorem normal_union (S S' : Shape m) : normal T (S ∪ S') = normal T S ∪ normal T S' := by
  ext x
  simp only [normal, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨i, p, v, h | h, ht⟩
    exacts [.inl ⟨i, p, v, h, ht⟩, .inr ⟨i, p, v, h, ht⟩]
  · rintro (⟨i, p, v, h, ht⟩ | ⟨i, p, v, h, ht⟩)
    exacts [⟨i, p, v, .inl h, ht⟩, ⟨i, p, v, .inr h, ht⟩]

/-- A map of the pairs is compatible with a map of `ℝ⁴` near a shape. -/
def Lifts (T : Knot.Tube L) (F : E4 → E4) (Φ : Fin m → ℝ × ℂ → ℝ × ℂ) (S : Shape m) : Prop :=
  ∀ i p v, (i, p, v) ∈ S → DifferentiableAt ℝ (Φ i) p ∧ ∀ t, DifferentiableAt ℝ F
    (shellMap T i (p.1, t, p.2)) ∧ ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (p.1, t, p.2),
      F (shellMap T i q) = shellMap T i ((Φ i (q.1, q.2.2)).1, q.2.1, (Φ i (q.1, q.2.2)).2)

/-- A lift carries vectors by the differential of the map of pairs. -/
theorem tangentMap_shellVector {F : E4 → E4} {Φ : Fin m → ℝ × ℂ → ℝ × ℂ} {S : Shape m}
    (h : Lifts T F Φ S) {i : Fin m} {p v : ℝ × ℂ} (hS : (i, p, v) ∈ S) (t : ℝ)
    (w : ℝ × ℝ × ℂ) :
    tangentMap (𝓡 4) (𝓡 4) F (shellVector T i p t w) = shellVector T i (Φ i p) t
      ((fderiv ℝ (Φ i) p (w.1, w.2.2)).1, w.2.1, (fderiv ℝ (Φ i) p (w.1, w.2.2)).2) := by
  obtain ⟨hΦ, hF⟩ := h i p v hS
  obtain ⟨hF, hev⟩ := hF t
  let π : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
  let τ : ℝ × ℝ × ℂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => Φ i (q.1, q.2.2))
      ((fderiv ℝ (Φ i) p).comp π) (p.1, t, p.2) :=
    hΦ.hasFDerivAt.comp (p.1, t, p.2) π.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℂ =>
      ((Φ i (q.1, q.2.2)).1, q.2.1, (Φ i (q.1, q.2.2)).2))
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).comp ((fderiv ℝ (Φ i) p).comp π)).prod
        (τ.prod ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ (Φ i) p).comp π))))
      (p.1, t, p.2) :=
    h1.fst.prodMk (τ.hasFDerivAt.prodMk h1.snd)
  have h3 := (((contDiff_shellMap T i).differentiable (by simp)) _).hasFDerivAt.comp
    (p.1, t, p.2) h2
  have h4 := hF.hasFDerivAt.comp (p.1, t, p.2)
    (((contDiff_shellMap T i).differentiable (by simp)) _).hasFDerivAt
  have h5 := (h3.congr_of_eventuallyEq hev).unique h4
  rw [tangentMap_euclidean_apply]
  refine Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
  exact (DFunLike.congr_fun h5 w).symm

/-- A lift carries the swept points to those of the moved shape. -/
theorem image_carrier {F : E4 → E4} {Φ : Fin m → ℝ × ℂ → ℝ × ℂ} {S : Shape m}
    (h : Lifts T F Φ S) : F '' carrier T S = carrier T (map Φ S) := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, p, v, hS, t, rfl⟩, rfl⟩
    exact ⟨i, _, _, ⟨(i, p, v), hS, rfl⟩, t, ((h i p v hS).2 t).2.self_of_nhds⟩
  · rintro ⟨_, _, _, ⟨⟨i, p, v⟩, hS, e⟩, t, rfl⟩
    cases e
    exact ⟨_, ⟨i, p, v, hS, t, rfl⟩, ((h i p v hS).2 t).2.self_of_nhds⟩

/-- A lift carries the positive bases to those of the moved shape. -/
theorem image_frames {F : E4 → E4} {Φ : Fin m → ℝ × ℂ → ℝ × ℂ} {S : Shape m}
    (h : Lifts T F Φ S) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) F) (tangentMap (𝓡 4) (𝓡 4) F) '' frames T S =
      frames T (map Φ S) := by
  have key : ∀ i p v, (i, p, v) ∈ S → ∀ t a b : ℝ,
      tangentMap (𝓡 4) (𝓡 4) F (shellVector T i p t (a * v.1, b, a • v.2)) =
        shellVector T i (Φ i p) t
          (a * (fderiv ℝ (Φ i) p v).1, b, a • (fderiv ℝ (Φ i) p v).2) := by
    intro i p v hS t a b
    rw [tangentMap_shellVector h hS, show ((a * v.1, a • v.2) : ℝ × ℂ) = a • v by
      ext <;> simp, map_smul]
    rfl
  ext x
  constructor
  · rintro ⟨_, ⟨i, p, v, hS, t, a, b, c, e, hd, rfl⟩, rfl⟩
    exact ⟨i, _, _, ⟨(i, p, v), hS, rfl⟩, t, a, b, c, e, hd,
      Prod.ext (key i p v hS t a b) (key i p v hS t c e)⟩
  · rintro ⟨_, _, _, ⟨⟨i, p, v⟩, hS, eq⟩, t, a, b, c, e, hd, rfl⟩
    cases eq
    exact ⟨_, ⟨i, p, v, hS, t, a, b, c, e, hd, rfl⟩,
      Prod.ext (key i p v hS t a b) (key i p v hS t c e)⟩

/-- A lift that keeps the vector `I` carries the framing to that of the moved shape. -/
theorem image_normal {F : E4 → E4} {Φ : Fin m → ℝ × ℂ → ℝ × ℂ} {S : Shape m}
    (h : Lifts T F Φ S)
    (hI : ∀ i p v, (i, p, v) ∈ S → fderiv ℝ (Φ i) p (0, Complex.I) = (0, Complex.I)) :
    tangentMap (𝓡 4) (𝓡 4) F '' normal T S = normal T (map Φ S) := by
  have key : ∀ i p v, (i, p, v) ∈ S → ∀ t,
      tangentMap (𝓡 4) (𝓡 4) F (shellVector T i p t (0, 0, Complex.I)) =
        shellVector T i (Φ i p) t (0, 0, Complex.I) := by
    intro i p v hS t
    rw [tangentMap_shellVector h hS]
    dsimp only
    rw [hI i p v hS]
  ext x
  constructor
  · rintro ⟨_, ⟨i, p, v, hS, t, rfl⟩, rfl⟩
    exact ⟨i, _, _, ⟨(i, p, v), hS, rfl⟩, t, key i p v hS t⟩
  · rintro ⟨_, _, _, ⟨⟨i, p, v⟩, hS, eq⟩, t, rfl⟩
    cases eq
    exact ⟨_, ⟨i, p, v, hS, t, rfl⟩, key i p v hS t⟩

/-- The differential of the scaling of the radius. -/
theorem hasFDerivAt_scale (c : ℝ) (p : ℝ × ℂ) :
    HasFDerivAt (fun q : ℝ × ℂ => (c * q.1, q.2))
      ((c • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
  (hasFDerivAt_fst.const_mul c).prodMk hasFDerivAt_snd

/-- Scaling is the move by the scaling of the radius. -/
theorem map_scale (c : ℝ) (S : Shape m) :
    map (fun _ q => (c * q.1, q.2)) S = scale c S := by
  refine image_congr fun q _ => ?_
  rw [(hasFDerivAt_scale c q.2.1).fderiv]
  rfl

/-- Scaling `ℝ⁴` lifts the scaling of the radius. -/
theorem lifts_scale (T : Knot.Tube L) (c : ℝ) (S : Shape m) :
    Lifts T (fun x : E4 => c • x) (fun _ q => (c * q.1, q.2)) S := fun _ p _ _ =>
  ⟨(hasFDerivAt_scale c p).differentiableAt, fun _ => ⟨differentiableAt_id.const_smul c,
    Filter.Eventually.of_forall fun q => (smul_smul c q.1 _)⟩⟩

end Shape

/-- The surface is **swept by the shape** along the components of the link. -/
structure Surface.HasShape (T : Knot.Tube L) (S : Surface (𝓡 4) E4) (s : Shape m) : Prop where
  /-- The points. -/
  carrier_eq : S.carrier = Shape.carrier T s
  /-- The positive bases. -/
  frames_eq : S.frames = Shape.frames T s
  /-- The framing. -/
  normal_eq : S.normal = Shape.normal T s

variable {T}

/-- Along a centred ball of radius `r` the union of shapes is made by scaling the inner one. -/
theorem Shape.isUnionAlong {φ : Ball (Manifold.Orientation.euclidean 4)} {r : ℝ}
    (hφ : ∀ x, φ.toFun x = r • x) {S₂ S₁ S : Surface (𝓡 4) E4} {s₂ s₁ s : Shape m}
    (h₂ : S₂.HasShape T s₂) (h₁ : S₁.HasShape T s₁) (h : S.HasShape T s)
    (hs : s = s₂ ∪ Shape.scale r s₁) : Surface.IsUnionAlong φ S₂ S₁ S := by
  have hf : φ.toFun = fun x : E4 => r • x := funext hφ
  have hl := Shape.lifts_scale T r s₁
  refine ⟨?_, ?_, ?_⟩
  · rw [h.carrier_eq, h₂.carrier_eq, h₁.carrier_eq, hs, Shape.carrier_union, hf,
      Shape.image_carrier hl, Shape.map_scale]
  · rw [h.frames_eq, h₂.frames_eq, h₁.frames_eq, hs, Shape.frames_union, hf,
      Shape.image_frames hl, Shape.map_scale]
  · rw [h.normal_eq, h₂.normal_eq, h₁.normal_eq, hs, Shape.normal_union, hf,
      Shape.image_normal hl fun i p v _ => ?_, Shape.map_scale]
    rw [(Shape.hasFDerivAt_scale r p).fderiv]
    simp

end Lasagna

end
