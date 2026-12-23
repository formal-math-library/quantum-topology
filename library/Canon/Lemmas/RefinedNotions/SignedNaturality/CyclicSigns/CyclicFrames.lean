/-
The frames of three families of circles in their cyclic order.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFrame
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.LastCorner
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.TurnSign

/-!
# Frames in the cyclic order

The frames of three families of circles are chosen so that at each common point they follow a path
that depends on the order of the two families.  In the cyclic order of the three families the first
and the last are exchanged, so the frames are turned at their common points alone.

## Main definitions

* `RefinedNotions.SignedNaturality.RigidFrame.between`: the path from one rigid frame to another.
* `RefinedNotions.SignedNaturality.cyclicTriple`: the framed triple in the cyclic order.

## Main results

* `RefinedNotions.SignedNaturality.triangleOrientationSign_cyclicTriple`: the orientations of triangles
  in the two orders differ by a sign of the last corner.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis.Orientation
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip cornerRep cornerCoordinate)
open FloerTheory.RectangleSigns (reversedTori)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {L L' L'' U U' U'' : Set (Fin d → Circle → S)}
  {x y v : SymmetricProductSpace S d}

namespace RigidFrame

omit [RiemannSurface S] [Nonempty S] in
/-- The quotient of the paths of two rigid frames is smooth. -/
theorem contDiff_between (R : RigidFrame c L U) (R' : RigidFrame c L' U') (i j : Fin d) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => (R.path 1 (fun k => Circle.exp (p.2 k)) *
      ((R.path p.1 fun k => Circle.exp (p.2 k))⁻¹ * R'.path p.1 fun k => Circle.exp (p.2 k))) i j :=
  contDiff_mul_entries (fun i j => (R.contDiff i j).comp (contDiff_const.prodMk contDiff_snd))
    (contDiff_mul_entries (CR.contDiff_matrix_inv R.contDiff fun _ => R.det_ne_zero _ _)
      R'.contDiff) i j

/-- The path of fields from one rigid frame to another along the quotient of their paths. -/
def between (R : RigidFrame c L U) (R' : RigidFrame c L' U') (h : ℝ) : CrossingField c ∅ ∅ where
  matrix σ := R.path 1 σ * ((R.path h σ)⁻¹ * R'.path h σ)
  contDiff i j := (R.contDiff_between R' i j).comp (contDiff_const.prodMk contDiff_id)
  det_ne_zero σ := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (R.det_ne_zero 1 σ)
      (mul_ne_zero (inv_ne_zero (R.det_ne_zero h σ)) (R'.det_ne_zero h σ))
  lower _ h := h.elim
  upper _ h := h.elim

variable (R : RigidFrame c L U) (R' : RigidFrame c L' U')

omit [RiemannSurface S] [Nonempty S] in
/-- It is a smooth path. -/
theorem isRigidPath_between : IsRigidPath (R.between R') :=
  ⟨R.contDiff_between R', fun _ h => h.elim, fun _ h => h.elim⟩

/-- It starts at the one frame. -/
theorem frame_between_zero (x : SymmetricProductSpace S d) :
    (R.between R' 0).frame x = R.field.frame x := by
  simp only [CrossingField.frame, between, R.start, R'.start, inv_one, mul_one]
  rfl

/-- It ends at the other one. -/
theorem frame_between_one (x : SymmetricProductSpace S d) :
    (R.between R' 1).frame x = R'.field.frame x := by
  simp only [CrossingField.frame, between,
    Matrix.mul_nonsing_inv_cancel_left _ _ (R.det_ne_zero 1 _).isUnit]
  rfl

omit [RiemannSurface S] [Nonempty S] in
/-- The change of frame along it depends on the quotient of the paths. -/
theorem frameChange_between (h : ℝ) (x : SymmetricProductSpace S d) :
    frameChange (R.between R') h x = ofMatrix (((R.path h (torusParam c x))⁻¹ *
      R'.path h (torusParam c x)).map fun x : ℝ => (x : ℂ)) := by
  simp only [frameChange, between, R.start, R'.start, inv_one, mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ (R.det_ne_zero 1 _).isUnit]

omit [RiemannSurface S] [Nonempty S] in
/-- Near the common points the path of a rigid frame is constant in the place. -/
theorem eventually_path_eq (hx : x ∈ torus (range ∘ c))
    (h : (∃ a ∈ L, x ∈ torus (range ∘ a)) ∨ ∃ b ∈ U, x ∈ torus (range ∘ b)) :
    ∀ᶠ σ in 𝓝 (torusParam c x), ∀ t, R.path t σ = R.path t (torusParam c x) := by
  rcases h with ⟨a, ha, hxa⟩ | ⟨b, hb, hxb⟩
  · have h := R.lower a ha x ⟨hxa, hx⟩
    filter_upwards [h] with σ hσ t
    rw [hσ, h.self_of_nhds]
  · have h := R.upper b hb x ⟨hx, hxb⟩
    filter_upwards [h] with σ hσ t
    rw [hσ, h.self_of_nhds]

/-- Near the common points the change is constant in the place. -/
theorem eventually_frameChange_between (hc : IsSmoothFamily c) (hx : x ∈ torus (range ∘ c))
    (h : (∃ a ∈ L, x ∈ torus (range ∘ a)) ∨ ∃ b ∈ U, x ∈ torus (range ∘ b))
    (h' : (∃ a ∈ L', x ∈ torus (range ∘ a)) ∨ ∃ b ∈ U', x ∈ torus (range ∘ b)) :
    ∀ᶠ q in 𝓝 x, q ∈ torus (range ∘ c) →
      ∀ u, frameChange (R.between R') u q = frameChange (R.between R') u x := by
  have hev := (R.eventually_path_eq hx h).and (R'.eventually_path_eq hx h')
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  rw [torusParam_apply hc.1, (isClosedEmbedding_torusParam hc.1).isInducing.nhds_eq_comap] at hev
  obtain ⟨V, hV, h⟩ := hev
  filter_upwards [hV] with q hq hqc u
  obtain ⟨τ, rfl⟩ := exists_param_of_mem_torus hqc
  have := h hq
  simp only [frameChange_between, torusParam_apply hc.1, this.1 u, this.2 u]

omit [RiemannSurface S] [Nonempty S] in
/-- Where the paths of the frames are equal there is no change. -/
theorem frameChange_between_eq_one (hx : x ∈ torus (range ∘ c))
    (h : (∃ a ∈ L ∩ L', x ∈ torus (range ∘ a)) ∨ ∃ b ∈ U ∩ U', x ∈ torus (range ∘ b)) (u : ℝ) :
    frameChange (R.between R') u x = 1 := by
  have e : R.path u (torusParam c x) = R'.path u (torusParam c x) := by
    rcases h with ⟨a, ha, hxa⟩ | ⟨b, hb, hxb⟩
    · rw [(R.lower a ha.1 x ⟨hxa, hx⟩).self_of_nhds, (R'.lower a ha.2 x ⟨hxa, hx⟩).self_of_nhds]
    · rw [(R.upper b hb.1 x ⟨hx, hxb⟩).self_of_nhds, (R'.upper b hb.2 x ⟨hx, hxb⟩).self_of_nhds]
  rw [frameChange_between, ← e, Matrix.nonsing_inv_mul _ (R.det_ne_zero u _).isUnit,
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, ofMatrix_one]

end RigidFrame

/-- The edge `s = 1` of a triangle is smooth. -/
theorem contMDiff_edge_one {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr : IsOverTriangle r J ψ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => r.map (1, t) :=
  contMDiffOn_univ.1 (((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ) :
    X → Type _)).comp_contMDiffOn hr.2.2.1).comp (f := fun t : ℝ => ((1, t), (0 : Fin d → ℂ)))
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contMDiff.contMDiffOn fun _ _ =>
        ⟨⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, fun h =>
          one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h) :)⟩, mem_univ _⟩)

section Edges

variable {K : ℝ → CrossingField c L U} {r : StripRep d (SymmetricProductSpace S d)}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The change along the first torus**, from its first corner to its last one. -/
theorem exists_isCornerEdge_one {Tβ Tγ : Set (SymmetricProductSpace S d)}
    {ψ : TriangleClass (torus (range ∘ c)) Tβ Tγ x y v} (hK : IsRigidPath K)
    (hc : IsSmoothFamily c) (hr : IsOverTriangle r J ψ)
    (hx : ∀ᶠ q in 𝓝 x, q ∈ torus (range ∘ c) → ∀ u, frameChange K u q = 1)
    (hv : ∀ᶠ q in 𝓝 v, q ∈ torus (range ∘ c) → ∀ u, frameChange K u q = frameChange K u v) :
    ∃ R, IsCornerEdge (fun p => frameChange K p.1 (r.map (1, p.2))) (fun u => frameChange K u v)
      (-R) R := by
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hα : ∀ t, r.map (1, t) ∈ torus (range ∘ c) := fun t => (edge_mem_of_isOverTriangle hr t).1
  obtain ⟨R₁, h₁⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.1 hx
  obtain ⟨R₂, h₂⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.2.1 hv
  refine ⟨max R₁ R₂, hK.contDiff_frameChange hc (γ := fun t => r.map (1, t))
    (contMDiff_edge_one hr) hα, fun p => isRealMap_frameChange _ _,
    fun t => frameChange_eq_one rfl, fun u t ht => ?_, fun u t ht => ?_⟩
  · refine h₁ (1, t) ⟨m1, mem_univ _⟩ ?_ (hα t) u
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    linarith [le_max_left R₁ R₂]
  · exact h₂ (1, t) ⟨m1, mem_univ _⟩ (by simpa using (le_max_right R₁ R₂).trans ht) (hα t) u

/-- **The change along the last torus**, from its first corner to its last one. -/
theorem exists_isCornerEdge_zero {Tα Tβ : Set (SymmetricProductSpace S d)}
    {ψ : TriangleClass Tα Tβ (torus (range ∘ c)) x y v} (hK : IsRigidPath K)
    (hc : IsSmoothFamily c) (hr : IsOverTriangle r J ψ)
    (hy : ∀ᶠ q in 𝓝 y, q ∈ torus (range ∘ c) → ∀ u, frameChange K u q = 1)
    (hv : ∀ᶠ q in 𝓝 v, q ∈ torus (range ∘ c) → ∀ u, frameChange K u q = frameChange K u v) :
    ∃ B δ R, 0 < δ ∧ IsCornerEdge B (fun u => frameChange K u v) δ R ∧
      ∀ t, 0 < t → B (1, t) = frameChange K 1 (r.map (0, t)) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨R₀, h₀⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.2.2 hy
  obtain ⟨ε, hε, hε2, hεc⟩ := exists_cornerCoordinate_lt R₀
  have hcor : ∀ t ≠ 0, |t| < ε → r.map (0, t) ∈ torus (range ∘ c) →
      ∀ u, frameChange K u (r.map (0, t)) = 1 := fun t ht0 ht => by
    have hp : ((0, t) : ℝ × ℝ) ∈ triangleStrip := ⟨⟨m0, mem_univ _⟩, fun h => ht0
      (congrArg Prod.snd (mem_singleton_iff.1 h) :)⟩
    have hs : ((0, t) : ℝ × ℝ).1 < 1 / 2 := by norm_num
    have h := h₀ (cornerCoordinate (0, t)) (cornerCoordinate_mem hp hs).1 (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [hεc (0, t) hp (by simpa [Prod.norm_def] using ht)])
    simpa [cornerRep, StripRep.map, cornerPoint_cornerCoordinate hp hs] using h
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, 3 * δ ≤ ε := ⟨ε / 3, by positivity, by linarith⟩
  have hδ1 : δ ≤ 1 / 2 := by linarith
  obtain ⟨φ, hφ⟩ := exists_isOver_rightFold hr hδ hδ1
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => r.map (rightFold δ (0, t)) :=
    contMDiffOn_univ.1 ((contMDiffOn_map hφ).comp (f := fun t : ℝ => (0, t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t _ => ⟨m0, mem_univ _⟩)
  set l : ℝ → ℝ := fun t => Real.smoothTransition ((t - 2 * δ) / δ)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hl0 : ∀ t ≤ 2 * δ, l t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hl1 : ∀ t, 3 * δ ≤ t → l t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div hδ).2 (by linarith))
  obtain ⟨R₁, h₁⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.2.1 hv
  have hz : ∀ u q, frameChange K (u * 0) q = 1 := fun u q => by
    rw [mul_zero]
    exact frameChange_eq_one rfl
  have hT : ∀ t, 3 * δ ≤ t → r.map (rightFold δ (0, t)) = r.map (0, t) := fun t ht => by
    rw [(rightFold_eq hδ hδ1 (0, t)).1 (Or.inl (by linarith))]
  refine ⟨fun p => frameChange K (p.1 * l p.2) (r.map (rightFold δ (0, p.2))), 2 * δ,
    max (3 * δ) R₁, by positivity,
    ⟨(hK.contDiff_frameChange hc hγ fun t => (map_edge_mem hφ t).2).comp
      (f := fun p : ℝ × ℝ => (p.1 * l p.2, p.2))
      ((contDiff_fst.mul (hl.comp contDiff_snd)).prodMk contDiff_snd),
      fun p => isRealMap_frameChange _ _, fun t => ?_, fun h t ht => ?_, fun h t ht => ?_⟩,
    fun t ht => ?_⟩
  · rw [zero_mul]
    exact frameChange_eq_one rfl
  · simp only [hl0 t ht, hz]
  · have h3 := (le_max_left (3 * δ) R₁).trans ht
    simp only [hl1 t h3, mul_one, hT t h3]
    exact h₁ (0, t) ⟨m0, mem_univ _⟩ (by simpa using (le_max_right (3 * δ) R₁).trans ht)
      ((edge_mem_of_isOverTriangle hr t).2.2 (by linarith)) h
  · rcases le_or_gt (3 * δ) t with h | h
    · simp only [hl1 t h, mul_one, hT t h]
    · have hm := (edge_mem_of_isOverTriangle hr t).2.2 ht
      have h1 := hcor t ht.ne' (abs_lt.2 ⟨by linarith, by linarith⟩) hm
      rw [h1]
      rcases le_total (2 * δ) t with h' | h'
      · simp only [(rightFold_eq hδ hδ1 (0, t)).1 (Or.inl h'), h1]
      · simp only [hl0 t h', hz]

end Edges

section Triple

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hc : IsSmoothFamily c)
  (hab : Crosses a b) (hbc : Crosses b c)

/-- The framed triple of three fields that are in their cyclic order. -/
def cyclicTriple (A : CrossingField a L U) (B : CrossingField b L' U') (C : CrossingField c L'' U'')
    (hca : Crosses c a) (hUb : b ∈ U) (hLa : a ∈ L') (hUc : c ∈ U') (hLb : b ∈ L'') (hUa : a ∈ U'')
    (hLc : c ∈ L) : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) where
  ab := A.tori B ha hb hab hUb hLa
  bc := B.tori C hb hc hbc hUc hLb
  ac := reversedTori (C.tori A hc ha hca hUa hLc)
  frame_α _ _ := rfl
  frame_β _ _ := rfl
  frame_γ _ _ := rfl

variable {L₁ U₁ L₁'' U₁'' : Set (Fin d → Circle → S)}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **The orientations in cyclic order** and in the given one differ by the sign of a turn of the
frames at the last corner. -/
theorem triangleOrientationSign_cyclicTriple (hs : IsSignSystem s)
    (hsgn : IsTriangleSignSystem s sgn) (A : RigidFrame a L U) (B : RigidFrame b L' U')
    (C : RigidFrame c L'' U'') (hac : Crosses a c) (hUb : b ∈ U) (hUc : c ∈ U) (hLa : a ∈ L')
    (hUc' : c ∈ U') (hLa' : a ∈ L'') (hLb : b ∈ L'') (A' : RigidFrame a L₁ U₁)
    (C' : RigidFrame c L₁'' U₁'') (hca : Crosses c a) (hUb₁ : b ∈ U₁) (hLc₁ : c ∈ L₁)
    (hLb₁ : b ∈ L₁'') (hUa₁ : a ∈ U₁'') (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R₁ : ℝ} {j : ℤ}
    (hE : IsCornerMove E R₁ j (crossingFrame a c v).1 (-(crossingFrame c a v).1) (frameTurn a c v 0)
      (frameTurn a c v 1))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {r : StripRep d (SymmetricProductSpace S d)} (hr : IsOverTriangle r J ψ)
    (hJ : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) J)
    (β : StripBorder d) :
    triangleOrientationSign sgn (cyclicTriple ha hb hc hab hbc A'.field B.field C'.field hca hUb₁
        hLa hUc' hLb₁ hUa₁ hLc₁) x y v J r β =
      s (crossingFrame a c v).1 (shiftEnd j (-(crossingFrame c a v).1))
          (gaugedPotential E fun _ => diagI (crossingFrame a c v).1) (noBorder d) *
        triangleOrientationSign sgn (A.field.triple B.field C.field ha hb hc hab hbc hac hUb hUc
          hLa hUc' hLa' hLb) x y v J r β := by
  set F := A.field.triple B.field C.field ha hb hc hab hbc hac hUb hUc hLa hUc' hLa' hLb
  set F' := cyclicTriple ha hb hc hab hbc A'.field B.field C'.field hca hUb₁ hLa hUc' hLb₁ hUa₁ hLc₁
  have hA : ∀ q w, A.field.frame q (frameChange (A.between A') 1 q w) = A'.field.frame q w :=
    fun q w => by
      rw [← A.frame_between_one A' q, ← frame_frameChange, A.frame_between_zero]
  have hC : ∀ q w, C.field.frame q (frameChange (C.between C') 1 q w) = C'.field.frame q w :=
    fun q w => by
      rw [← C.frame_between_one C' q, ← frame_frameChange, C.frame_between_zero]
  have eA : (fun u => frameChange (A.between A') u v) = frameTurn a c v 0 := funext fun u => by
    rw [A.frameChange_between A', (A.upper c hUc v hv).self_of_nhds,
      (A'.lower c hLc₁ v hv.symm).self_of_nhds]
    rfl
  have eC : (fun u => frameChange (C.between C') u v) = frameTurn a c v 1 := funext fun u => by
    rw [C.frameChange_between C', (C.lower a hLa' v hv).self_of_nhds,
      (C'.upper a hUa₁ v hv.symm).self_of_nhds]
    rfl
  obtain ⟨hx, hy, -⟩ := mem_inter_of_isOverTriangle hr
  obtain ⟨R, hR⟩ := exists_isCornerEdge_one (A.isRigidPath_between A') ha hr
    (by
      filter_upwards [A.eventually_frameChange_between A' ha hx.1 (Or.inr ⟨b, hUb, hx.2⟩)
        (Or.inr ⟨b, hUb₁, hx.2⟩)] with q hq hqa u
      rw [hq hqa, A.frameChange_between_eq_one A' hx.1 (Or.inr ⟨b, ⟨hUb, hUb₁⟩, hx.2⟩)])
    (A.eventually_frameChange_between A' ha hv.1 (Or.inr ⟨c, hUc, hv.2⟩)
      (Or.inl ⟨c, hLc₁, hv.2⟩))
  obtain ⟨V, δ, R', hδ, hR', hV⟩ := exists_isCornerEdge_zero (C.isRigidPath_between C') hc hr
    (by
      filter_upwards [C.eventually_frameChange_between C' hc hy.2 (Or.inl ⟨b, hLb, hy.1⟩)
        (Or.inl ⟨b, hLb₁, hy.1⟩)] with q hq hqc u
      rw [hq hqc, C.frameChange_between_eq_one C' hy.2 (Or.inl ⟨b, ⟨hLb, hLb₁⟩, hy.1⟩)])
    (C.eventually_frameChange_between C' hc hv.2 (Or.inl ⟨a, hLa', hv.1⟩)
      (Or.inr ⟨a, hUa₁, hv.1⟩))
  refine triangleOrientationSign_eq_of_turn (F := F) (F' := F') hr hJ
    (A.field.extendsLocally_triple B.field C.field ha hb hc hab hbc hac hUb hUc hLa hUc' hLa' hLb)
    hs hsgn ⟨rfl, rfl, rfl, ?_⟩ (eA ▸ hR) (eC ▸ hR') hδ hE (fun w => ?_) (fun M hM =>
      ⟨fun t w => ?_, fun t ht w => ?_, fun t ht w => ?_⟩) β
  · show C'.field.frame y = C.field.frame y
    rw [CrossingField.frame, CrossingField.frame, C.field.lower b hLb y hy,
      C'.field.lower b hLb₁ y hy]
  · rw [← eC]
    exact (hC v w).symm
  · rw [(hM t).1]
    exact (hA _ w).symm
  · rw [(hM t).2, hR'.early 1 t (by linarith)]
    rfl
  · rw [(hM t).2, hV t ht]
    exact (hC _ w).symm

/-- The orientations in the two orders differ by a sign of the last corner. -/
theorem exists_sign_cyclicTriple (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    (A : RigidFrame a L U) (B : RigidFrame b L' U') (C : RigidFrame c L'' U'') (hac : Crosses a c)
    (hUb : b ∈ U) (hUc : c ∈ U) (hLa : a ∈ L') (hUc' : c ∈ U') (hLa' : a ∈ L'') (hLb : b ∈ L'')
    (A' : RigidFrame a L₁ U₁) (C' : RigidFrame c L₁'' U₁'') (hca : Crosses c a) (hUb₁ : b ∈ U₁)
    (hLc₁ : c ∈ L₁) (hLb₁ : b ∈ L₁'') (hUa₁ : a ∈ U₁'')
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ (x y : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
      (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (r : StripRep d (SymmetricProductSpace S d)) (β : StripBorder d), IsOverTriangle r J ψ →
      IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) J →
        triangleOrientationSign sgn (cyclicTriple ha hb hc hab hbc A'.field B.field C'.field hca
          hUb₁ hLa hUc' hLb₁ hUa₁ hLc₁) x y v J r β =
        η * triangleOrientationSign sgn (A.field.triple B.field C.field ha hb hc hab hbc hac hUb hUc
          hLa hUc' hLa' hLb) x y v J r β := by
  obtain ⟨E, R, j, hE⟩ := exists_isCornerMove_frameTurn ha.1 hc.1 hac hca hv
  exact ⟨_, hE.sign_eq_one_or hs (isCrossingFrame ha.1 hc.1 hac hv).isGeneric
    (isGeneric_neg (isCrossingFrame hc.1 ha.1 hca hv.symm).isGeneric), fun _ _ _ _ _ β hr hJ =>
      triangleOrientationSign_cyclicTriple ha hb hc hab hbc hs hsgn A B C hac hUb hUc hLa hUc' hLa'
        hLb A' C' hca hUb₁ hLc₁ hLb₁ hUa₁ hv hE hr hJ β⟩

end Triple

end RefinedNotions.SignedNaturality

end
