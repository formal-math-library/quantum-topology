import Canon.Lemmas.QuantumTrace.Unique.CollarJunction
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam
import Canon.Lemmas.QuantumTrace.Unique.DiagramSplice
import Canon.Skein.Diagram.Cross

/-!
# Diagrams over a triangulated surface as curve diagrams

The closed curves and the arcs of a diagram over the faces of an ideal triangulation are given by
barycentric coordinates in the faces.  They are the curves of a curve diagram on the surface, with
the same crossings.

## Main results

* `isTangleDiagram_iff`: regular closed curves and collared strands of the faces form a diagram
  over the faces exactly when they have different ends and form a curve diagram on the surface.
* `bijOn_crossFinset`: the crossings of the two diagrams correspond to each other.
-/

open Set Surface Surface.IdealTriangulation Skein
open scoped Manifold ContDiff Topology

namespace Published3.Links.TangleDiagram

/-! ### The ends of collared strands -/

/-- The strand `x` of a triangle is *collared*: near each of its two ends it runs on a collar line
of a side, at constant speed. -/
def IsCollaredStrand (x : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ b : Bool, ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ → x τ = collarPoint k t (c * |τ - endParam b|)

/-- The velocity at an end of a strand which runs there on a collar line of the side `k` has the
direction of the collar lines of that side. -/
theorem exists_deriv_eq_smul {x : ℝ → Fin 3 → ℝ} (hx : Differentiable ℝ x) {b : Bool} {k : Fin 3}
    {t c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      x τ = collarPoint k t (c * |τ - endParam b|)) :
    ∃ a : ℝ, deriv x (endParam b) = a • (collarPoint k 0 1 - collarPoint k 0 0) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| = s * (τ - endParam b) := by
    cases b
    · exact ⟨1, fun τ hτ => by simp [endParam, abs_of_nonneg hτ.1]⟩
    · refine ⟨-1, fun τ hτ => ?_⟩
      rw [abs_of_nonpos (by simpa [endParam] using hτ.2)]
      ring
  have he : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
  have hline (u : ℝ) : collarPoint k t u =
      collarPoint k t 0 + u • (collarPoint k 0 1 - collarPoint k 0 0) := by
    ext i
    simp only [collarPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs <;> ring
  refine ⟨c * s, (uniqueDiffOn_Icc_zero_one _ he).eq_deriv _
    (hx _).hasDerivAt.hasDerivWithinAt ?_⟩
  have h3 : HasDerivAt (fun τ => collarPoint k t 0 +
      (c * (s * (τ - endParam b))) • (collarPoint k 0 1 - collarPoint k 0 0))
      ((c * s) • (collarPoint k 0 1 - collarPoint k 0 0)) (endParam b) := by
    have h4 := ((((hasDerivAt_id (endParam b)).sub_const (endParam b)).const_mul s).const_mul
      c).smul_const (collarPoint k 0 1 - collarPoint k 0 0)
    simpa using h4.const_add (collarPoint k t 0)
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] endParam b, x τ = collarPoint k t 0 +
      (c * (s * (τ - endParam b))) • (collarPoint k 0 1 - collarPoint k 0 0) := by
    have hball : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] endParam b, |τ - endParam b| ≤ δ := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [Metric.ball_mem_nhds (endParam b) hδ] with τ hτ
      exact (Real.dist_eq τ _ ▸ Metric.mem_ball.1 hτ).le
    filter_upwards [hball, self_mem_nhdsWithin] with τ h1 h2
    rw [h τ h2 h1, hs τ h2, hline]
  exact h3.hasDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin he)

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-! ### The points of the curves -/

/-- The points of closed curves and strands of faces are points of the ideal triangle. -/
theorem curve_mem (hy : ∀ i, IsFaceLoop (y i)) (hx : ∀ j, IsFaceStrand lam.side (f j) (x j))
    {k : Fin n ⊕ Fin m} {τ : ℝ} (hτ : τ ∈ diagramDom n m k) :
    diagramCurve y x k τ ∈ idealTriangle := by
  rcases k with i | j
  · exact (hy i).mem τ
  · exact (hx j).mem τ hτ

/-- A curve which is on a side of its face is a strand at one of its two ends. -/
theorem exists_eq_endParam (hy : ∀ i, IsFaceLoop (y i))
    (hx : ∀ j, IsFaceStrand lam.side (f j) (x j)) {k : Fin n ⊕ Fin m} {τ : ℝ}
    (hτ : τ ∈ diagramDom n m k) {l : Fin 3} (hl : diagramCurve y x k τ l = 0) :
    ∃ j b, k = Sum.inr j ∧ τ = endParam b := by
  rcases k with i | j
  · exact absurd hl ((hy i).pos τ l).ne'
  · rcases ((hx j).eq_zero_iff τ hτ).1 ⟨l, hl⟩ with h | h
    exacts [⟨j, false, rfl, h⟩, ⟨j, true, rfl, h⟩]

/-- The inner times of a curve are times of the curve. -/
theorem openDom_subset (k : Fin n ⊕ Fin m) :
    CurveDiagram.openDom k.swap ⊆ diagramDom n m k := by
  rcases k with i | j
  exacts [subset_rfl, Ioo_subset_Icc_self]

/-- At its inner times a curve is in the open triangle. -/
theorem curve_pos (hy : ∀ i, IsFaceLoop (y i)) (hx : ∀ j, IsFaceStrand lam.side (f j) (x j))
    {k : Fin n ⊕ Fin m} {τ : ℝ} (hτ : τ ∈ CurveDiagram.openDom k.swap) (l : Fin 3) :
    0 < diagramCurve y x k τ l := by
  refine lt_of_le_of_ne ((curve_mem hy hx (openDom_subset k hτ)).1.1 l) fun h0 => ?_
  obtain ⟨j, b, rfl, rfl⟩ := exists_eq_endParam hy hx (openDom_subset k hτ) h0.symm
  cases b
  exacts [hτ.1.false, hτ.2.false]

/-- Two points of closed curves and strands of faces have the same image in the surface exactly
when they are the same point of the same face. -/
theorem arcCurve_eq_iff (hy : ∀ i, IsFaceLoop (y i))
    (hx : ∀ j, IsFaceStrand lam.side (f j) (x j)) {k k' : Fin n ⊕ Fin m} {τ τ' : ℝ}
    (hτ : τ ∈ diagramDom n m k) (hτ' : τ' ∈ diagramDom n m k') :
    lam.arcCurve (diagramFace g f k) (diagramCurve y x k) τ =
        lam.arcCurve (diagramFace g f k') (diagramCurve y x k') τ' ↔
      diagramFace g f k = diagramFace g f k' ∧ diagramCurve y x k τ = diagramCurve y x k' τ' := by
  refine ⟨fun h => ?_, fun h => lam.arcCurve_congr h.1 h.2⟩
  rw [lam.arcCurve_of_mem _ (curve_mem hy hx hτ), lam.arcCurve_of_mem _ (curve_mem hy hx hτ'),
    faceMap_eq_faceMap_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨l, l', hne, hside, h0, -, -, -⟩
  · exact ⟨h1, congrArg Subtype.val h2⟩
  · exfalso
    obtain ⟨j, b, rfl, rfl⟩ := exists_eq_endParam hy hx hτ h0
    have hb : IdealRealization.IsBoundarySide lam.side (f j) l := by
      cases b
      exacts [(hx j).boundary₀ l h0, (hx j).boundary₁ l h0]
    exact hne (hb (_, l') hside.symm).symm

/-- When the ends of the strands are different, no curve passes through an end of a strand at
another time. -/
theorem mem_openDom (hy : ∀ i, IsFaceLoop (y i)) (hx : ∀ j, IsFaceStrand lam.side (f j) (x j))
    (hinj : Function.Injective fun p : Fin m × Bool =>
      lam.arcCurve (f p.1) (x p.1) (endParam p.2))
    {k k' : Fin n ⊕ Fin m} {τ τ' : ℝ} (hτ : τ ∈ diagramDom n m k) (hτ' : τ' ∈ diagramDom n m k')
    (hne : (k, τ) ≠ (k', τ'))
    (h : lam.arcCurve (diagramFace g f k) (diagramCurve y x k) τ =
      lam.arcCurve (diagramFace g f k') (diagramCurve y x k') τ') :
    τ ∈ CurveDiagram.openDom k.swap := by
  rcases k with i | j
  · exact hτ
  · change τ ∈ Ioo (0 : ℝ) 1
    by_contra hcon
    have h01 : τ = 0 ∨ τ = 1 := by
      by_contra h
      rw [not_or] at h
      exact hcon ⟨lt_of_le_of_ne hτ.1 (Ne.symm h.1), lt_of_le_of_ne hτ.2 h.2⟩
    obtain ⟨l, hl⟩ := ((hx j).eq_zero_iff τ hτ).2 h01
    obtain ⟨b, rfl⟩ : ∃ b, τ = endParam b := by
      rcases h01 with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    have h2 := ((arcCurve_eq_iff hy hx hτ hτ').1 h).2
    obtain ⟨j', b', rfl, rfl⟩ := exists_eq_endParam hy hx hτ' (l := l) (h2 ▸ hl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj (a₁ := (j, b)) (a₂ := (j', b')) h)
    exact hne rfl

/-- **The ends of the strands of a diagram are different points** of the surface: two collar lines
from one point have the same direction. -/
theorem injective_end (hd : IsTangleDiagram lam g y f x) :
    Function.Injective fun p : Fin m × Bool => lam.arcCurve (f p.1) (x p.1) (endParam p.2) := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ h
  by_contra hne
  have hb (b : Bool) : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
  have hne' : ((Sum.inr j : Fin n ⊕ Fin m), endParam b) ≠ (Sum.inr j', endParam b') := by
    rintro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine hne (Prod.ext (Sum.inr_injective h1) ?_)
    cases b <;> cases b' <;> simp_all [endParam]
  obtain ⟨hf, hp⟩ := (arcCurve_eq_iff (k := .inr j) (k' := .inr j') hd.isFaceLoop hd.isFaceStrand
    (hb b) (hb b')).1 h
  have hli := hd.transverse (.inr j) (.inr j') _ _ (hb b) (hb b') hne' hf hp
  obtain ⟨k, t, c, δ, hc, hδ, hcol⟩ := hd.collar j b
  obtain ⟨k', t', c', δ', hc', hδ', hcol'⟩ := hd.collar j' b'
  have hp0 : x j (endParam b) = collarPoint k t 0 := by
    have h := hcol _ (hb b) (by simpa using hδ.le)
    simpa using h
  have hp0' : x j' (endParam b') = collarPoint k' t' 0 := by
    have h := hcol' _ (hb b') (by simpa using hδ'.le)
    simpa using h
  have hpp : collarPoint k t 0 = collarPoint k' t' 0 := hp0 ▸ hp0' ▸ hp
  have ht' := (collarPoint_zero_mem_idealTriangle_iff k').1
    (hp0' ▸ (hd.isFaceStrand j').mem _ (hb b'))
  have hkk : k = k' := by
    by_contra hkk
    have h0 : collarPoint k' t' 0 (k + 2) = 0 := by rw [← hpp, collarPoint_add_two]
    have key : ∀ a b : Fin 3, a ≠ b → a + 2 = b ∨ a + 2 = b + 1 := by decide
    rcases key k k' hkk with h | h
    · rw [h, collarPoint_self] at h0
      linarith [ht'.2]
    · rw [h, collarPoint_add_one] at h0
      linarith [ht'.1]
  subst hkk
  have hdiff (j : Fin m) : Differentiable ℝ (x j) :=
    differentiable_pi.2 fun i => ((hd.isFaceStrand j).contDiff i).differentiable (by simp)
  obtain ⟨a, ha⟩ := exists_deriv_eq_smul (hdiff j) hδ hcol
  obtain ⟨a', ha'⟩ := exists_deriv_eq_smul (hdiff j') hδ' hcol'
  change LinearIndependent ℝ ![deriv (x j) (endParam b), deriv (x j') (endParam b')] at hli
  rw [ha, ha', LinearIndependent.pair_iff] at hli
  obtain ⟨h1, h2⟩ := hli a' (-a) (by module)
  exact one_ne_zero (hli 1 0 (by simp [neg_eq_zero.1 h2])).1

/-! ### The velocities -/

section Smooth

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Over an inner point of a face the velocity of a curve of the surface is the image of the
velocity of the curve of the face under a linear map, which is injective on the directions of the
face. -/
theorem exists_velocityMap (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) {p : Fin 3 → ℝ}
    (hp : p ∈ idealTriangle) (hpos : ∀ i, 0 < p i) :
    ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, v 0 + v 1 + v 2 = 0 → L v = 0 → v = 0) ∧
        ∀ (x : ℝ → Fin 3 → ℝ) (τ : ℝ), Differentiable ℝ x → (∀ s, x s 0 + x s 1 + x s 2 = 1) →
          x τ = p → (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (lam.arcCurve f x) τ (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)) = L (deriv x τ) := by
  obtain ⟨_, hsm⟩ := h
  obtain ⟨G, hG, hGs, hGb⟩ := hsm f
  let T : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := triangleToPlane
      map_add' := fun v w => by ext i; fin_cases i <;> rfl
      map_smul' := fun a v => by ext i; fin_cases i <;> rfl }
  have hpT : planeToTriangle (T p) = p := planeToTriangle_triangleToPlane hp
  have hnhds : planeToTriangle ⁻¹' idealTriangle ∈ 𝓝 (T p) :=
    Filter.mem_of_superset (isOpen_planeToTriangle_pos.mem_nhds fun i => by rw [hpT]; exact hpos i)
      fun _ hq => planeToTriangle_mem_of_pos hq
  have hGat : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G (T p) :=
    ((hGs _ (mem_of_mem_nhds hnhds)).contMDiffAt hnhds).mdifferentiableAt (by simp)
  obtain ⟨b, hb, -⟩ := hGb (T p) (mem_of_mem_nhds hnhds)
  rw [mfderivWithin_of_mem_nhds hnhds] at hb
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G (T p) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap
  have hinj : Function.Injective D := injective_of_single_eq_basis D b hb
  refine ⟨D ∘ₗ T, fun v hv h0 => ?_, fun x τ hx hsum hxp => ?_⟩
  · have h1 : T v = 0 := hinj (h0.trans (map_zero D).symm)
    have h2 : v 1 = 0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h1
    have h3 : v 2 = 0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h1
    ext i
    fin_cases i
    exacts [by simpa [h2, h3] using hv, h2, h3]
  · subst hxp
    have hpos' : ∀ᶠ s in 𝓝 τ, ∀ i, 0 < x s i := Filter.eventually_all.2 fun i =>
      ((continuous_apply i).comp hx.continuous).continuousAt.eventually (lt_mem_nhds (hpos i))
    have hev : lam.arcCurve f x =ᶠ[𝓝 τ] G ∘ fun s => T (x s) := by
      filter_upwards [hpos'] with s hs
      have hmem := mem_idealTriangle_of_pos (hsum s) hs
      have hpl : planeToTriangle (T (x s)) = x s := planeToTriangle_triangleToPlane hmem
      rw [lam.arcCurve_of_mem f hmem, Function.comp_apply, hG _ (hpl ▸ hmem)]
      exact congrArg (lam.faceMap f) (Subtype.ext hpl.symm)
    have hT : HasDerivAt (fun s => T (x s)) (T (deriv x τ)) τ :=
      T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ (hx τ).hasDerivAt
    rw [hev.mfderiv_eq, mfderiv_comp τ hGat hT.differentiableAt.mdifferentiableAt]
    change D (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun s => T (x s)) τ (1 : ℝ)) =
      D (T (deriv x τ))
    rw [mfderiv_eq_fderiv]
    exact congrArg D hT.deriv

/-- The velocities of two curves of faces at a common inner point of a face are independent in the
surface exactly when they are independent in the face. -/
theorem linearIndependent_mfderiv_iff (h : lam.IsSmooth (𝓡∂ 2) o) (hy : ∀ i, IsFaceLoop (y i))
    (hx : ∀ j, IsFaceStrand lam.side (f j) (x j)) {k k' : Fin n ⊕ Fin m} {τ τ' : ℝ}
    (hτ : τ ∈ diagramDom n m k) (hpos : ∀ i, 0 < diagramCurve y x k τ i)
    (hf : diagramFace g f k = diagramFace g f k')
    (hp : diagramCurve y x k τ = diagramCurve y x k' τ') :
    LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (lam.arcCurve (diagramFace g f k) (diagramCurve y x k)) τ (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)),
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (lam.arcCurve (diagramFace g f k') (diagramCurve y x k')) τ' (1 : ℝ)] ↔
      LinearIndependent ℝ ![deriv (diagramCurve y x k) τ, deriv (diagramCurve y x k') τ'] := by
  have hdiff (k : Fin n ⊕ Fin m) : Differentiable ℝ (diagramCurve y x k) := by
    rcases k with i | j
    exacts [differentiable_pi.2 fun l => ((hy i).contDiff l).differentiable (by simp),
      differentiable_pi.2 fun l => ((hx j).contDiff l).differentiable (by simp)]
  have hsum (k : Fin n ⊕ Fin m) (s : ℝ) : diagramCurve y x k s 0 + diagramCurve y x k s 1 +
      diagramCurve y x k s 2 = 1 := by
    rcases k with i | j
    exacts [(hy i).sum_eq s, (hx j).sum_eq s]
  have hsum' (k : Fin n ⊕ Fin m) (s : ℝ) : deriv (diagramCurve y x k) s 0 +
      deriv (diagramCurve y x k) s 1 + deriv (diagramCurve y x k) s 2 = 0 := by
    have h1 := hasDerivAt_pi.1 (hdiff k s).hasDerivAt
    refine (((h1 0).add (h1 1)).add (h1 2)).unique ?_
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (.of_forall (hsum k))
  obtain ⟨L, hL, hv⟩ := exists_velocityMap h (diagramFace g f k) (curve_mem hy hx hτ) hpos
  have e1 := hv _ τ (hdiff k) (hsum k) rfl
  have e2 : ∀ f', f' = diagramFace g f k → (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (lam.arcCurve f' (diagramCurve y x k')) τ' (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        L (deriv (diagramCurve y x k') τ') := by
    rintro _ rfl
    exact hv _ τ' (hdiff k') (hsum k') hp.symm
  refine (iff_of_eq (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 2) =>
    LinearIndependent ℝ ![v, w]) e1 (e2 _ hf.symm))).trans ?_
  rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
  refine forall₂_congr fun a b => imp_congr_left ⟨fun h0 => hL _ ?_ ?_, fun h0 => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hsum' k τ + b * hsum' k' τ'
  · rw [map_add, map_smul, map_smul, h0]
  · rw [← map_smul, ← map_smul, ← map_add, h0, map_zero]

/-! ### The curve diagram on the surface -/

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The point of the surface with the face `p.1` and the barycentric coordinates `p.2`. -/
noncomputable def facePoint (lam : Surface.IdealTriangulation S F E) (p : F × (Fin 3 → ℝ)) : S :=
  lam.toHomeomorph (IdealRealization.mkOfPlane lam.side p.1 p.2)

/-- The curves of the curve diagram `D` are the strands `x j` of the faces `f j`, as arcs, and the
closed curves `y i` of the faces `g i`. -/
def HasCurves (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ) {P : Finset S}
    (D : CurveDiagram (𝓡∂ 2) S P) : Prop :=
  ∃ (eA : Fin m ≃ Fin D.nA) (eL : Fin n ≃ Fin D.nL),
    (∀ j, D.path (.inl (eA j)) = lam.arcCurve (f j) (x j)) ∧
      ∀ i, D.path (.inr (eL i)) = lam.arcCurve (g i) (y i)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curves of a curve diagram with given curves, in one list. -/
theorem HasCurves.exists_equiv {P : Finset S} {D : CurveDiagram (𝓡∂ 2) S P}
    (hD : HasCurves lam g y f x D) :
    ∃ e : Fin n ⊕ Fin m ≃ Fin D.nA ⊕ Fin D.nL,
      (∀ k, D.path (e k) = lam.arcCurve (diagramFace g f k) (diagramCurve y x k)) ∧
        ∀ k, CurveDiagram.openDom (e k) = CurveDiagram.openDom k.swap := by
  obtain ⟨eA, eL, hA, hL⟩ := hD
  refine ⟨(Equiv.sumComm _ _).trans (Equiv.sumCongr eA eL), fun k => ?_, fun k => ?_⟩
  · rcases k with i | j
    exacts [hL i, hA j]
  · rcases k with i | j <;> rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- When the ends of the strands are different, a crossing of the curves of faces is a crossing of
the curve diagram with these curves. -/
theorem path_eq_path (hy : ∀ i, IsFaceLoop (y i)) (hx : ∀ j, IsFaceStrand lam.side (f j) (x j))
    (hinj : Function.Injective fun p : Fin m × Bool =>
      lam.arcCurve (f p.1) (x p.1) (endParam p.2))
    {P : Finset S} {D : CurveDiagram (𝓡∂ 2) S P} {e : Fin n ⊕ Fin m ≃ Fin D.nA ⊕ Fin D.nL}
    (he : ∀ k, D.path (e k) = lam.arcCurve (diagramFace g f k) (diagramCurve y x k))
    (hdom : ∀ k, CurveDiagram.openDom (e k) = CurveDiagram.openDom k.swap)
    {k k' : Fin n ⊕ Fin m} {τ τ' : ℝ} (hτ : τ ∈ diagramDom n m k) (hτ' : τ' ∈ diagramDom n m k')
    (hne : (k, τ) ≠ (k', τ')) (hf : diagramFace g f k = diagramFace g f k')
    (hp : diagramCurve y x k τ = diagramCurve y x k' τ') :
    (e k, τ) ≠ (e k', τ') ∧ τ ∈ CurveDiagram.openDom (e k) ∧ τ' ∈ CurveDiagram.openDom (e k') ∧
      D.path (e k) τ = D.path (e k') τ' := by
  have heq := (arcCurve_eq_iff hy hx hτ hτ').2 ⟨hf, hp⟩
  rw [hdom, hdom, he, he]
  exact ⟨fun h => hne (Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2),
    mem_openDom hy hx hinj hτ hτ' hne heq, mem_openDom hy hx hinj hτ' hτ hne.symm heq.symm, heq⟩

/-- The curves of a diagram over the faces of a smooth triangulation form a curve diagram on the
surface, for every finite set of marked points of the boundary which contains the ends. -/
theorem exists_hasCurves (h : lam.IsSmooth (𝓡∂ 2) o) (hd : IsTangleDiagram lam g y f x)
    {P : Finset S} (hP : ∀ j b, lam.arcCurve (f j) (x j) (endParam b) ∈ P)
    (hP' : (P : Set S) ⊆ (𝓡∂ 2).boundary S) :
    ∃ D : CurveDiagram (𝓡∂ 2) S P, HasCurves lam g y f x D := by
  have hdom {c : Fin m ⊕ Fin n} {s : ℝ} (hs : s ∈ CurveDiagram.openDom c) :
      s ∈ CurveDiagram.openDom c.swap.swap := by rwa [Sum.swap_swap]
  have hsub {c : Fin m ⊕ Fin n} {s : ℝ} (hs : s ∈ CurveDiagram.openDom c) :=
    openDom_subset c.swap (hdom hs)
  have hswap {a b : (Fin m ⊕ Fin n) × ℝ} (hab : (a.1.swap, a.2) = (b.1.swap, b.2)) : a = b :=
    Prod.ext ((Equiv.sumComm _ _).injective (Prod.mk.inj hab).1) (Prod.mk.inj hab).2
  have hiff {c c' : Fin m ⊕ Fin n} {s s' : ℝ} (hs : s ∈ CurveDiagram.openDom c)
      (hs' : s' ∈ CurveDiagram.openDom c') :=
    arcCurve_eq_iff hd.isFaceLoop hd.isFaceStrand (g := g) (f := f) (hsub hs) (hsub hs')
  have harc (j : Fin m) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :=
    h.mfderivWithin_arcCurve_ne_zero_of_mem (f j) (hd.isFaceStrand j).contDiff
      (hd.isFaceStrand j).sum_eq (hd.isFaceStrand j).mem hτ (uniqueDiffOn_Icc_zero_one τ hτ)
      ((hd.isFaceStrand j).deriv_ne τ hτ)
  have hloop (i : Fin n) (τ : ℝ) :=
    h.mfderivWithin_arcCurve_ne_zero_of_mem (g i) (hd.isFaceLoop i).contDiff
      (hd.isFaceLoop i).sum_eq (D := univ) (fun s _ => (hd.isFaceLoop i).mem s) (mem_univ τ)
      uniqueDiffWithinAt_univ ((hd.isFaceLoop i).deriv_ne τ)
  refine ⟨{
    nA := m
    nL := n
    path := fun c => lam.arcCurve (diagramFace g f c.swap) (diagramCurve y x c.swap)
    contMDiffOn := fun c => ?_
    mfderivWithin_ne_zero := fun c => ?_
    periodic := fun i τ => lam.arcCurve_congr rfl ((hd.isFaceLoop i).periodic τ)
    end_mem := fun j => ⟨hP j false, hP j true⟩
    notMem := fun c s hs => ?_
    simple := fun a b d ha hb hd' hab had => ?_
    transverse := fun a b ha hb hne hab => ?_
    doublePoints_finite := ?_ }, .refl _, .refl _, fun _ => rfl, fun _ => rfl⟩
  · rcases c with j | i
    exacts [fun τ hτ => (harc j hτ).1, fun τ _ => (hloop i τ).1]
  · rcases c with j | i
    exacts [fun τ hτ => (harc j hτ).2, fun τ _ => (hloop i τ).2]
  · refine fun hmem => ?_
    have hb := hmem.elim id fun h => hP' h
    rcases c with j | i
    · rcases (hd.arcCurve_mem_boundary_iff j (Ioo_subset_Icc_self hs)).1 hb with rfl | rfl
      exacts [hs.1.false, hs.2.false]
    · exact hd.loop_notMem_boundary i s hb
  · obtain ⟨h1, h2⟩ := (hiff ha hb).1 hab
    obtain ⟨h3, h4⟩ := (hiff hb hd').1 (hab.symm.trans had)
    rcases hd.double _ _ _ _ _ _ (hsub ha) (hsub hb) (hsub hd') h1 h3 h2 h4 with e | e | e
    exacts [.inl (hswap e), .inr (.inr (hswap e)), .inr (.inl (hswap e))]
  · obtain ⟨h1, h2⟩ := (hiff ha hb).1 hab
    exact (linearIndependent_mfderiv_iff h hd.isFaceLoop hd.isFaceStrand (hsub ha)
      (curve_pos hd.isFaceLoop hd.isFaceStrand (hdom ha)) h1 h2).2
        (hd.transverse _ _ _ _ (hsub ha) (hsub hb) (fun e => hne (hswap e)) h1 h2)
  · refine (hd.finite.image (facePoint lam)).subset ?_
    rintro _ ⟨a, b, hne, ha, hb, rfl, hab⟩
    obtain ⟨h1, h2⟩ := (hiff ha hb).1 hab.symm
    exact ⟨_, ⟨a.1.swap, b.1.swap, a.2, b.2, hsub ha, hsub hb, fun e => hne (hswap e), rfl,
      Prod.ext h1.symm h2.symm⟩, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Different crossings of curves of faces are different points of the surface. -/
theorem injOn_facePoint (hy : ∀ i, IsFaceLoop (y i))
    (hx : ∀ j, IsFaceStrand lam.side (f j) (x j)) :
    InjOn (facePoint lam) (diagramCrossings g y f x) := by
  rintro _ ⟨k, -, τ, -, hτ, -, -, rfl, -⟩ _ ⟨k', -, τ', -, hτ', -, -, rfl, -⟩ h
  obtain ⟨h1, h2⟩ := (arcCurve_eq_iff hy hx hτ hτ').1 h
  exact Prod.ext h1 h2

/-- **Diagrams over the faces of a smooth triangulation are curve diagrams** on the surface with
different ends: regular closed curves and collared strands of the faces form a diagram over the
faces exactly when the ends of the strands are different points and the curves of the surface along
them form a curve diagram, where the marked points are any finite set of points of the boundary
which contains the ends. -/
theorem isTangleDiagram_iff (h : lam.IsSmooth (𝓡∂ 2) o) (hy : ∀ i, IsFaceLoop (y i))
    (hx : ∀ j, IsFaceStrand lam.side (f j) (x j)) (hc : ∀ j, IsCollaredStrand (x j))
    {P : Finset S} (hP : ∀ j b, lam.arcCurve (f j) (x j) (endParam b) ∈ P)
    (hP' : (P : Set S) ⊆ (𝓡∂ 2).boundary S) :
    IsTangleDiagram lam g y f x ↔
      (Function.Injective fun p : Fin m × Bool => lam.arcCurve (f p.1) (x p.1) (endParam p.2)) ∧
        ∃ D : CurveDiagram (𝓡∂ 2) S P, HasCurves lam g y f x D := by
  refine ⟨fun hd => ⟨injective_end hd, exists_hasCurves h hd hP hP'⟩, ?_⟩
  rintro ⟨hinj, D, hD⟩
  obtain ⟨e, he, hdom⟩ := hD.exists_equiv
  have key {k k' : Fin n ⊕ Fin m} {τ τ' : ℝ} (hτ : τ ∈ diagramDom n m k)
      (hτ' : τ' ∈ diagramDom n m k') (hne : (k, τ) ≠ (k', τ'))
      (hf : diagramFace g f k = diagramFace g f k')
      (hp : diagramCurve y x k τ = diagramCurve y x k' τ') :=
    path_eq_path hy hx hinj he hdom hτ hτ' hne hf hp
  refine ⟨hy, hx, hc, ?_, fun k k' τ τ' hτ hτ' hne hf hp => ?_,
    fun k k' k'' τ τ' τ'' hτ hτ' hτ'' hf hf' hp hp' => ?_⟩
  · refine Set.Finite.of_finite_image (D.doublePoints_finite.subset ?_) (injOn_facePoint hy hx)
    rintro _ ⟨_, ⟨k, k', τ, τ', hτ, hτ', hne, rfl, hP⟩, rfl⟩
    obtain ⟨hf, hp⟩ := Prod.mk.inj hP
    obtain ⟨h0, h1, h2, h3⟩ := key hτ hτ' hne hf.symm hp.symm
    exact ⟨_, _, h0, h1, h2, congrFun (he k) τ, h3.symm.trans (congrFun (he k) τ)⟩
  · obtain ⟨h0, h1, h2, h3⟩ := key hτ hτ' hne hf hp
    have hli := D.transverse (e k, τ) (e k', τ') h1 h2 h0 h3
    dsimp only at hli
    rw [he, he] at hli
    exact (linearIndependent_mfderiv_iff h hy hx hτ (curve_pos hy hx (hdom k ▸ h1)) hf hp).1 hli
  · by_contra! hcon
    obtain ⟨h0, h1, h2, h3⟩ := key hτ hτ' hcon.1 hf hp
    obtain ⟨h0', -, h4, h5⟩ := key hτ' hτ'' hcon.2.1 hf' hp'
    obtain ⟨h0'', -⟩ := key hτ hτ'' hcon.2.2 (hf.trans hf') (hp.trans hp')
    rcases D.simple (e k, τ) (e k', τ') (e k'', τ'') h1 h2 h4 h3 (h3.trans h5) with h | h | h
    exacts [h0 h, h0'' h, h0' h]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The crossings** of a diagram over the faces correspond to the crossings of the curve diagram
on the surface: a crossing, given by its face and its barycentric coordinates, goes to its point of
the surface. -/
theorem bijOn_crossFinset (hd : IsTangleDiagram lam g y f x) {P : Finset S}
    {D : CurveDiagram (𝓡∂ 2) S P} (hD : HasCurves lam g y f x D) :
    BijOn (facePoint lam) (diagramCrossings g y f x) D.crossFinset := by
  obtain ⟨e, he, hdom⟩ := hD.exists_equiv
  rw [CurveDiagram.crossFinset, Set.Finite.coe_toFinset]
  refine ⟨?_, injOn_facePoint hd.isFaceLoop hd.isFaceStrand, ?_⟩
  · rintro _ ⟨k, k', τ, τ', hτ, hτ', hne, rfl, hP⟩
    obtain ⟨hf, hp⟩ := Prod.mk.inj hP
    obtain ⟨h0, h1, h2, h3⟩ := path_eq_path hd.isFaceLoop hd.isFaceStrand (injective_end hd) he
      hdom hτ hτ' hne hf.symm hp.symm
    exact ⟨_, _, h0, h1, h2, congrFun (he k) τ, h3.symm.trans (congrFun (he k) τ)⟩
  · rintro _ ⟨⟨c, s⟩, ⟨c', s'⟩, hne, hs, hs', rfl, hp⟩
    obtain ⟨k, rfl⟩ := e.surjective c
    obtain ⟨k', rfl⟩ := e.surjective c'
    dsimp only at hs hs' hp
    rw [hdom] at hs hs'
    rw [he, he] at hp
    obtain ⟨h1, h2⟩ := (arcCurve_eq_iff hd.isFaceLoop hd.isFaceStrand (openDom_subset _ hs')
      (openDom_subset _ hs)).1 hp
    refine ⟨(diagramFace g f k, diagramCurve y x k s), ⟨k, k', s, s', openDom_subset _ hs,
      openDom_subset _ hs', fun h => hne ?_, rfl, Prod.ext h1 h2⟩, (congrFun (he k) s).symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

end Smooth

end Published3.Links.TangleDiagram
