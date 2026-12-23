/-
Changes of frame over discs and triangles from paths of fields that do not move at the corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.LoopSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Structure
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.CrossingFields

/-!
# Changes of frame along the edges

A path of fields along a torus changes the frame there, and near the common points with the other
tori it does nothing.  So along the edges of a disc or a triangle the changes for its tori are one
near the corners, and one path of changes over the whole strip follows them.

## Main definitions

* `RefinedNotions.SignedNaturality.frameChange`: the change from the first frame to a later one.

## Main results

* `RefinedNotions.SignedNaturality.exists_isChangePath_disc`,
  `RefinedNotions.SignedNaturality.exists_isChangePath_triangle`: the changes over the strip.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip cornerRep cornerCoordinate)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {L L' L'' U U' U'' : Set (Fin d → Circle → S)}
  {K : ℝ → CrossingField c L U} {x y v : SymmetricProductSpace S d}

/-- The change from the frame at the start of a path of fields to the one at the time `u`. -/
def frameChange (K : ℝ → CrossingField c L U) (u : ℝ) (q : SymmetricProductSpace S d) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ofMatrix ((((K 0).matrix (torusParam c q))⁻¹ * (K u).matrix (torusParam c q)).map
    fun x : ℝ => (x : ℂ))

/-- It changes the one frame to the other. -/
theorem frame_frameChange (u : ℝ) (q : SymmetricProductSpace S d) (w : Fin d → ℂ) :
    (K 0).frame q (frameChange K u q w) = (K u).frame q w := by
  have h : ∀ M : Matrix (Fin d) (Fin d) ℝ, ∀ w,
      (M.map fun x : ℝ => (x : ℂ)).mulVec w = ofMatrix (M.map fun x : ℝ => (x : ℂ)) w :=
    fun M w => (ofMatrix_apply _ _).symm
  have e : (K u).matrix (torusParam c q) = (K 0).matrix (torusParam c q) *
      (((K 0).matrix (torusParam c q))⁻¹ * (K u).matrix (torusParam c q)) :=
    (Matrix.mul_nonsing_inv_cancel_left _ _ ((K 0).det_ne_zero _).isUnit).symm
  rw [CrossingField.frame, CrossingField.frame, torusFrame_apply, torusFrame_apply, frameChange,
    ← h, Matrix.mulVec_mulVec]
  conv_rhs => rw [e]
  congr 2
  exact (Matrix.map_mul (f := Complex.ofRealHom)).symm

omit [RiemannSurface S] [Nonempty S] in
/-- It is invertible and real. -/
theorem isRealMap_frameChange (u : ℝ) (q : SymmetricProductSpace S d) :
    IsRealMap (frameChange K u q) := by
  refine isRealMap_ofMatrix ?_
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (inv_ne_zero ((K 0).det_ne_zero _)) ((K u).det_ne_zero _)

omit [RiemannSurface S] [Nonempty S] in
/-- It is one where the matrices are equal. -/
theorem frameChange_eq_one {u : ℝ} {q : SymmetricProductSpace S d}
    (h : (K u).matrix (torusParam c q) = (K 0).matrix (torusParam c q)) :
    frameChange K u q = 1 := by
  rw [frameChange, h, Matrix.nonsing_inv_mul _ ((K 0).det_ne_zero _).isUnit,
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, ofMatrix_one]

namespace IsRigidPath

variable (hK : IsRigidPath K) (hc : IsSmoothFamily c)
include hK hc

/-- It is smooth along smooth curves in the torus. -/
theorem contDiff_frameChange {γ : ℝ → SymmetricProductSpace S d}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ) (hγT : ∀ t, γ t ∈ torus (range ∘ c)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => frameChange K p.1 (γ p.2) :=
  contDiff_ofMatrix_torusParam hc.1 hc.2
    (M := fun u σ => ((K 0).matrix σ)⁻¹ * (K u).matrix σ) (contDiff_mul_entries
      (CR.contDiff_matrix_inv (fun i j => (hK.contDiff i j).comp
        (contDiff_const.prodMk contDiff_snd)) fun _ => (K 0).det_ne_zero _) hK.contDiff) hγ hγT

/-- It is one near the common points. -/
theorem eventually_frameChange (hx : x ∈ torus (range ∘ c))
    (h : (∃ a ∈ L, x ∈ torus (range ∘ a)) ∨ ∃ b ∈ U, x ∈ torus (range ∘ b)) :
    ∀ᶠ q in 𝓝 x, q ∈ torus (range ∘ c) → ∀ u, frameChange K u q = 1 := by
  have hev : ∀ᶠ σ in 𝓝 (torusParam c x), ∀ u, (K u).matrix σ = (K 0).matrix σ := by
    rcases h with ⟨a, ha, hxa⟩ | ⟨b, hb, hxb⟩
    · exact hK.lower a ha x ⟨hxa, hx⟩
    · exact hK.upper b hb x ⟨hx, hxb⟩
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  rw [torusParam_apply hc.1, (isClosedEmbedding_torusParam hc.1).isInducing.nhds_eq_comap] at hev
  obtain ⟨V, hV, h⟩ := hev
  filter_upwards [hV] with q hq hqc u
  obtain ⟨τ, rfl⟩ := exists_param_of_mem_torus hqc
  refine frameChange_eq_one ?_
  rw [torusParam_apply hc.1]
  exact h hq u

end IsRigidPath

/-! ### Fields along the edges -/

section Edges

variable {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}

/-- A path of real changes along a line, which starts at one and is one at late times. -/
structure IsEdgeField (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ A
  isRealMap : ∀ p, IsRealMap (A p)
  start : ∀ t, A (0, t) = 1
  late : ∀ u t, R ≤ |t| → A (u, t) = 1

/-- Such paths are multiplied. -/
theorem IsEdgeField.mul (hA : IsEdgeField A R) (hB : IsEdgeField B R) :
    IsEdgeField (fun p => A p * B p) R where
  contDiff := hA.contDiff.mul hB.contDiff
  isRealMap p := (hA.isRealMap p).mul (hB.isRealMap p)
  start t := by rw [hA.start, hB.start, one_mul]
  late u t h := by rw [hA.late u t h, hB.late u t h, one_mul]

/-- The changes along a curve, which are made at the times where `l` is one. -/
theorem IsRigidPath.isEdgeField (hK : IsRigidPath K) (hc : IsSmoothFamily c)
    {γ : ℝ → SymmetricProductSpace S d} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ)
    (hγT : ∀ t, γ t ∈ torus (range ∘ c)) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hR : ∀ t, R ≤ |t| → l t = 0 ∨ ∀ u, frameChange K u (γ t) = 1) :
    IsEdgeField (fun p => frameChange K (p.1 * l p.2) (γ p.2)) R where
  contDiff := (hK.contDiff_frameChange hc hγ hγT).comp (f := fun p : ℝ × ℝ => (p.1 * l p.2, p.2))
    ((contDiff_fst.mul (hl.comp contDiff_snd)).prodMk contDiff_snd)
  isRealMap _ := isRealMap_frameChange _ _
  start t := by
    rw [zero_mul]
    exact frameChange_eq_one rfl
  late u t h := by
    rcases hR t h with h | h
    · simp only [h, mul_zero]
      exact frameChange_eq_one rfl
    · exact h _

/-- Fields along the two edges of the strip make a path of changes that is the first on the right
edge and the second on the left half. -/
theorem exists_isChangePath (hA : IsEdgeField A R) (hB : IsEdgeField B R) :
    ∃ Λ, IsChangePath Λ R ∧ (∀ u t, Λ (u, (1, t)) = A (u, t)) ∧
      ∀ u, ∀ s ≤ 1 / 2, ∀ t, Λ (u, (s, t)) = B (u, t) := by
  have h := isChangePath_of_edges hA.contDiff.contDiffOn (fun u _ t => hA.isRealMap _) hA.start
    (fun u _ => hA.late u) hB.contDiff.contDiffOn (fun u _ t => hB.isRealMap _) hB.start
    fun u _ => hB.late u
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h0 : ∀ s ≤ (1 / 2 : ℝ), χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : χ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hm : ∀ p ∈ strip, ((χ p.1, p.2) : ℝ × ℝ) ∈ strip := fun p _ =>
    ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, mem_univ _⟩
  refine ⟨fun q => B (q.1 * (1 - χ q.2.1), q.2.2) * A (q.1 * χ q.2.1, q.2.2),
    ⟨h.contDiffOn.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, (χ q.2.1, q.2.2)))
      (contDiff_fst.prodMk ((hχ.comp contDiff_snd.fst).prodMk contDiff_snd.snd)).contDiffOn
        fun q hq => ⟨hq.1, hm _ hq.2⟩,
    fun u hu p hp => h.isUnit u hu _ (hm p hp), fun u hu p hp => h.commute u hu _ (hm p hp),
    fun u hu p hp he => h.mem_realVectors u hu _ (hm p hp) (he.imp (fun e => ?_) fun e => ?_),
    fun u hu p hp => h.late u hu _ (hm p hp), fun p hp => h.start _ (hm p hp)⟩,
    fun u t => ?_, fun u s hs t => ?_⟩
  · exact h0 _ (by rw [e]; norm_num)
  · rwa [e]
  · simp only [h1, sub_self, mul_zero, hB.start, one_mul, mul_one]
  · simp only [h0 s hs, sub_zero, mul_zero, hA.start, mul_one]

/-- The time is any later one. -/
theorem IsEdgeField.mono {R' : ℝ} (hA : IsEdgeField A R) (h : R ≤ R') : IsEdgeField A R' where
  contDiff := hA.contDiff
  isRealMap := hA.isRealMap
  start := hA.start
  late u t ht := hA.late u t (h.trans ht)

end Edges

/-- Along an edge whose ends are common points the change is one at late times. -/
theorem IsRigidPath.exists_late (hK : IsRigidPath K) (hc : IsSmoothFamily c)
    {r : StripRep d (SymmetricProductSpace S d)} (hrx : r.HasEnd x (-1)) (hry : r.HasEnd y 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : ∀ t, r.map (s, t) ∈ torus (range ∘ c))
    (hxc : x ∈ torus (range ∘ c)) (hyc : y ∈ torus (range ∘ c))
    (hx : (∃ a ∈ L, x ∈ torus (range ∘ a)) ∨ ∃ b ∈ U, x ∈ torus (range ∘ b))
    (hy : (∃ a ∈ L, y ∈ torus (range ∘ a)) ∨ ∃ b ∈ U, y ∈ torus (range ∘ b)) :
    ∃ R, ∀ t, R ≤ |t| → ∀ u, frameChange K u (r.map (s, t)) = 1 := by
  obtain ⟨R₁, h₁⟩ := exists_map_mem_of_hasEnd hrx (hK.eventually_frameChange hc hxc hx)
  obtain ⟨R₂, h₂⟩ := exists_map_mem_of_hasEnd hry (hK.eventually_frameChange hc hyc hy)
  refine ⟨max R₁ R₂, fun t ht => ?_⟩
  rcases le_total t 0 with h | h
  · rw [abs_of_nonpos h] at ht
    exact h₁ (s, t) ⟨hs, mem_univ _⟩ (by simpa using (le_max_left _ _).trans ht) (hr t)
  · rw [abs_of_nonneg h] at ht
    exact h₂ (s, t) ⟨hs, mem_univ _⟩ (by simpa using (le_max_right _ _).trans ht) (hr t)

/-- The edges of a triangle lie on its three subsets. -/
theorem edge_mem_of_isOverTriangle {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr : IsOverTriangle r J ψ) (t : ℝ) : r.map (1, t) ∈ Tα ∧ (t < 0 → r.map (0, t) ∈ Tβ) ∧
      (0 < t → r.map (0, t) ∈ Tγ) := by
  have key : ∀ {T : Set X} {p : ℝ × ℝ}, r.frame p '' realVectors d = tangentVectors T (r.map p) →
      r.map p ∈ T := fun {T p} h => by
    obtain ⟨c, -, hc, hc0, -⟩ : r.frame p 0 ∈ tangentVectors T (r.map p) :=
      h ▸ mem_image_of_mem _ (show (0 : Fin d → ℂ) ∈ realVectors d from fun k => rfl)
    exact hc0 ▸ hc (mem_range_self 0)
  obtain ⟨h1, h2, h3⟩ := hr.2.2.2.2.1 t
  exact ⟨key h1, fun h => key (h2 h), fun h => key (h3 h)⟩

variable {Ka : ℝ → CrossingField a L U} {Kb : ℝ → CrossingField b L' U'}
  {Kc : ℝ → CrossingField c L'' U''} (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
  (hKa : IsRigidPath Ka) (hKb : IsRigidPath Kb)
include ha hb hKa hKb

/-- **Changes over a disc.**  A path of changes of the strip follows two paths of fields along the
edges of a disc. -/
theorem exists_isChangePath_disc (hU : b ∈ U) (hL : a ∈ L')
    {r : StripRep d (SymmetricProductSpace S d)}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} (hr : r.IsOver φ) :
    ∃ Λ R, IsChangePath Λ R ∧ ∀ u t, Λ (u, (1, t)) = frameChange Ka u (r.map (1, t)) ∧
      Λ (u, (0, t)) = frameChange Kb u (r.map (0, t)) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => r.map (s, t) := fun s hs =>
    contMDiffOn_univ.1 ((contMDiffOn_map hr).comp (f := fun t : ℝ => (s, t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t _ => ⟨hs, mem_univ _⟩)
  obtain ⟨R₁, h₁⟩ := hKa.exists_late ha hr.2.2.2.2.2.1 hr.2.2.2.2.2.2 m1
    (fun t => (map_edge_mem hr t).1) hx.1 hy.1 (Or.inr ⟨b, hU, hx.2⟩) (Or.inr ⟨b, hU, hy.2⟩)
  obtain ⟨R₂, h₂⟩ := hKb.exists_late hb hr.2.2.2.2.2.1 hr.2.2.2.2.2.2 m0
    (fun t => (map_edge_mem hr t).2) hx.2 hy.2 (Or.inl ⟨a, hL, hx.1⟩) (Or.inl ⟨a, hL, hy.1⟩)
  obtain ⟨Λ, hΛ, h1, h0⟩ := exists_isChangePath
    ((hKa.isEdgeField ha (hγ 1 m1) (fun t => (map_edge_mem hr t).1) (l := fun _ => 1)
      contDiff_const fun t ht => Or.inr (h₁ t ht)).mono (le_max_left R₁ R₂))
    ((hKb.isEdgeField hb (hγ 0 m0) (fun t => (map_edge_mem hr t).2) (l := fun _ => 1)
      contDiff_const fun t ht => Or.inr (h₂ t ht)).mono (le_max_right R₁ R₂))
  exact ⟨Λ, _, hΛ, fun u t => ⟨by rw [h1, mul_one], by rw [h0 u 0 (by norm_num), mul_one]⟩⟩

/-- **Changes over a triangle.**  A path of changes of the strip, which is one near the middle
corner, follows three paths of fields along the edges of a triangle. -/
theorem exists_isChangePath_triangle (hc : IsSmoothFamily c) (hKc : IsRigidPath Kc) (hUb : b ∈ U)
    (hUc : c ∈ U) (hLa : a ∈ L') (hUc' : c ∈ U') (hLa' : a ∈ L'') (hLb : b ∈ L'')
    {r : StripRep d (SymmetricProductSpace S d)}
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hr : IsOverTriangle r J ψ) :
    ∃ Λ R ρ, IsChangePath Λ R ∧ 0 < ρ ∧ (∀ u, ∀ p ∈ strip, ‖p‖ < ρ → Λ (u, p) = 1) ∧
      ∀ u t, Λ (u, (1, t)) = frameChange Ka u (r.map (1, t)) ∧
        (t < 0 → Λ (u, (0, t)) = frameChange Kb u (r.map (0, t))) ∧
        (0 < t → Λ (u, (0, t)) = frameChange Kc u (r.map (0, t))) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hx, hy, hv⟩ := mem_inter_of_isOverTriangle hr
  obtain ⟨R₀, h₀⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.2.2
    ((hKb.eventually_frameChange hb hy.1 (Or.inr ⟨c, hUc', hy.2⟩)).and
      (hKc.eventually_frameChange hc hy.2 (Or.inl ⟨b, hLb, hy.1⟩)))
  obtain ⟨ε, hε, hε2, hεc⟩ := exists_cornerCoordinate_lt R₀
  have hcor : ∀ t ≠ 0, |t| < ε →
      (r.map (0, t) ∈ torus (range ∘ b) → ∀ u, frameChange Kb u (r.map (0, t)) = 1) ∧
        (r.map (0, t) ∈ torus (range ∘ c) → ∀ u, frameChange Kc u (r.map (0, t)) = 1) :=
    fun t ht0 ht => by
      have hp : ((0, t) : ℝ × ℝ) ∈ triangleStrip := ⟨⟨m0, mem_univ _⟩, fun h => ht0
        (congrArg Prod.snd (mem_singleton_iff.1 h) :)⟩
      have hs : ((0, t) : ℝ × ℝ).1 < 1 / 2 := by norm_num
      have h := h₀ (cornerCoordinate (0, t)) (cornerCoordinate_mem hp hs).1 (by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
        linarith [hεc (0, t) hp (by simpa [Prod.norm_def] using ht)])
      simpa [cornerRep, StripRep.map, cornerPoint_cornerCoordinate hp hs] using h
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, 3 * δ ≤ ε := ⟨ε / 3, by positivity, by linarith⟩
  have hδ1 : δ ≤ 1 / 2 := by linarith
  obtain ⟨φ₁, hφ₁⟩ := exists_isOver_leftFold hr hδ hδ1
  obtain ⟨φ₂, hφ₂⟩ := exists_isOver_rightFold hr hδ hδ1
  have hγ : ∀ {w e} {T : Set (SymmetricProductSpace S d)} {r : StripRep d _}
      {φ : WhitneyClass (torus (range ∘ a)) T w e}, r.IsOver φ →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => r.map (0, t) := fun h =>
    contMDiffOn_univ.1 ((contMDiffOn_map h).comp (f := fun t : ℝ => (0, t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t _ => ⟨m0, mem_univ _⟩)
  have hγ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => r.map (1, t) :=
    contMDiffOn_univ.1 (((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ) :
      SymmetricProductSpace S d → Type _)).comp_contMDiffOn hr.2.2.1).comp
        (f := fun t : ℝ => ((1, t), (0 : Fin d → ℂ))) ((contDiff_const.prodMk
          contDiff_id).prodMk contDiff_const).contMDiff.contMDiffOn fun t _ =>
            ⟨⟨⟨m1, mem_univ _⟩, fun h => one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h) :)⟩,
              mem_univ _⟩)
  have hα : ∀ t, r.map (1, t) ∈ torus (range ∘ a) := fun t => (edge_mem_of_isOverTriangle hr t).1
  obtain ⟨R₁, h₁⟩ := hKa.exists_late ha hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 m1 hα hx.1 hv.1
    (Or.inr ⟨b, hUb, hx.2⟩) (Or.inr ⟨c, hUc, hv.2⟩)
  obtain ⟨R₂, h₂⟩ := hKb.exists_late hb hφ₁.2.2.2.2.2.1 hφ₁.2.2.2.2.2.2 m0
    (fun t => (map_edge_mem hφ₁ t).2) hx.2 hx.2 (Or.inl ⟨a, hLa, hx.1⟩) (Or.inl ⟨a, hLa, hx.1⟩)
  obtain ⟨R₃, h₃⟩ := hKc.exists_late hc hφ₂.2.2.2.2.2.1 hφ₂.2.2.2.2.2.2 m0
    (fun t => (map_edge_mem hφ₂ t).2) hv.2 hv.2 (Or.inl ⟨a, hLa', hv.1⟩) (Or.inl ⟨a, hLa', hv.1⟩)
  -- the changes stop before the corner
  set l : ℝ → ℝ := fun t => Real.smoothTransition ((-t - 2 * δ) / δ)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    ((contDiff_id.neg.sub contDiff_const).div_const _)
  have hl0 : ∀ t, -(2 * δ) ≤ t → l t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hl1 : ∀ t ≤ -(3 * δ), l t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div hδ).2 (by linarith))
  set R := max R₁ (max R₂ R₃)
  have hB := ((hKb.isEdgeField hb (hγ hφ₁) (fun t => (map_edge_mem hφ₁ t).2) hl fun t ht =>
    Or.inr (h₂ t ht)).mono ((le_max_left R₂ R₃).trans (le_max_right R₁ _))).mul
      ((hKc.isEdgeField hc (hγ hφ₂) (fun t => (map_edge_mem hφ₂ t).2) (hl.comp contDiff_neg)
        fun t ht => Or.inr (h₃ t ht)).mono ((le_max_right R₂ R₃).trans (le_max_right R₁ _)))
  obtain ⟨Λ, hΛ, e1, e0⟩ := exists_isChangePath ((hKa.isEdgeField ha hγ1 hα (l := fun _ => 1)
    contDiff_const fun t ht => Or.inr (h₁ t ht)).mono (le_max_left R₁ _)) hB
  have e0' : ∀ u, ∀ s ≤ 1 / 2, ∀ t, Λ (u, (s, t)) =
      frameChange Kb (u * l t) (r.map (leftFold δ (0, t))) *
        frameChange Kc (u * l (-t)) (r.map (rightFold δ (0, t))) := e0
  have hz : ∀ {c : Fin d → Circle → S} {L U} (K : ℝ → CrossingField c L U) (u q),
      frameChange K (u * 0) q = 1 := fun K u q => by
    rw [mul_zero]
    exact frameChange_eq_one rfl
  refine ⟨Λ, R, min (1 / 2) (2 * δ), hΛ, lt_min (by norm_num) (by linarith), fun u p hp hn => ?_,
    fun u t => ⟨by rw [e1, mul_one], fun ht => ?_, fun ht => ?_⟩⟩
  · have h1 := (le_abs_self p.1).trans (norm_fst_le p)
    have h2 := abs_le.1 (norm_snd_le p)
    have h3 := min_le_right (1 / 2) (2 * δ)
    rw [show p = (p.1, p.2) from rfl, e0' u p.1 (by linarith [min_le_left (1 / 2) (2 * δ)]) p.2,
      hl0 p.2 (by linarith), hl0 (-p.2) (by linarith), hz, hz, one_mul]
  · rw [e0' u 0 (by norm_num), hl0 (-t) (by linarith), hz, mul_one]
    have hm := (edge_mem_of_isOverTriangle hr t).2.1 ht
    rcases le_or_gt t (-(3 * δ)) with h | h
    · rw [hl1 t h, mul_one, (leftFold_eq hδ hδ1 (0, t)).1 (Or.inl (by linarith))]
    · have h1 := (hcor t ht.ne (abs_lt.2 ⟨by linarith, by linarith⟩)).1 hm
      rw [h1]
      rcases le_total t (-(2 * δ)) with h' | h'
      · rw [(leftFold_eq hδ hδ1 (0, t)).1 (Or.inl h'), h1]
      · rw [hl0 t h', hz]
  · rw [e0' u 0 (by norm_num), hl0 t (by linarith), hz, one_mul]
    have hm := (edge_mem_of_isOverTriangle hr t).2.2 ht
    rcases le_or_gt (3 * δ) t with h | h
    · rw [hl1 (-t) (by linarith), mul_one, (rightFold_eq hδ hδ1 (0, t)).1 (Or.inl (by linarith))]
    · have h1 := (hcor t ht.ne' (abs_lt.2 ⟨by linarith, by linarith⟩)).2 hm
      rw [h1]
      rcases le_total (2 * δ) t with h' | h'
      · rw [(rightFold_eq hδ hδ1 (0, t)).1 (Or.inl h'), h1]
      · rw [hl0 (-t) (by linarith), hz]

end RefinedNotions.SignedNaturality

end
