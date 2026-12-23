/-
Absolute signs of discs and triangles for crossing families that move.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingCrossings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingTriangles

/-!
# Absolute signs persist

Crossing families of circles move with diffeomorphisms of the surface.  Rigid frames of their tori
move with them, and the absolute signs are those in any rigid frames.  So near the first parameter
the absolute signs of a disc or a triangle of the moved families are those of the first families for
the structures that the diffeomorphisms pull back.

## Main results

* `RefinedNotions.AreMovingFamilies.eventually_orientationSign_eq`: discs.
* `RefinedNotions.AreMovingFamilies.eventually_triangleOrientationSign_eq`: triangles.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.Conjugation
open HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.SymFamily FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open FarFloer.Signs FarFloer.Sutured RefinedNotions.SignedNaturality
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms)

noncomputable section

namespace RefinedNotions.AreMovingFamilies

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {T : ℝ → Type*} [∀ t, TopologicalSpace (T t)] [∀ t, ChartedSpace ℂ (T t)]
  [∀ t, RiemannSurface (T t)] [∀ t, Nonempty (T t)] {h : ∀ t, S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T t}
  {Φ : ∀ t, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T t) d}
  {C : Fin n → Fin d → Circle → S} {C' : ∀ t, Fin n → Fin d → Circle → T t} {t₀ : ℝ}
  (H : AreMovingFamilies h Φ C C' t₀) {i j l : Fin n}
include H

/-- Rigid frames that differ by positive factors move with the diffeomorphisms. -/
theorem isMovingFrame {R : RigidFrame (C i) (C '' {j | j < i}) (C '' {j | i < j})}
    {R' : ∀ t, RigidFrame (C' t i) (C' t '' {j | j < i}) (C' t '' {j | i < j})}
    {c : ℝ → (Fin d → Circle) → Fin d → ℝ}
    (hc : Continuous fun p : ℝ × (Fin d → Circle) => c p.1 p.2) (hc₀ : c t₀ = 0)
    (hR : ∀ t σ, (R' t).path 1 σ = R.path 1 σ * Matrix.diagonal fun k => Real.exp (-c t σ k)) :
    IsMovingFrame Φ (torus (range ∘ C i)) R.field.frame (fun t => (R' t).field.frame)
      (fun t x => Matrix.diagonal fun k => Real.exp (-c t (torusParam (C i) x) k)) t₀ where
  apply_eq t x hx v := by
    have e : C' t i = fun k => h t ∘ C i k := funext (H.curve_eq t i)
    have hf := (H.areCrossing.isSmoothFamily i).1
    have hf' : IsCurveFamily fun k => h t ∘ C i k := e ▸ ((H.areCrossing' t).isSmoothFamily i).1
    rw [CrossingField.frame, CrossingField.frame, RigidFrame.field_matrix, RigidFrame.field_matrix,
      H.torusParam_eq t hx, hR, torusFrame_apply, torusFrame_apply, mulVec_ofReal, mulVec_ofReal,
      diffeoDeriv_torusVector hf hf' (H.map_eq t i) hx, Matrix.mulVec_mulVec, e]
  continuousOn := by
    have hf := (H.areCrossing.isSmoothFamily i).1
    have hσ : ContinuousOn (torusParam (C i)) (torus (range ∘ C i)) :=
      (isClosedEmbedding_torusParam hf).isInducing.continuousOn_iff.2
        (continuousOn_id.congr fun x hx => by
          obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
          simp only [Function.comp_apply, torusParam_apply hf, id_eq])
    have h1 : ContinuousOn (fun p : ℝ × SymmetricProductSpace S d =>
        c p.1 (torusParam (C i) p.2)) (univ ×ˢ torus (range ∘ C i)) :=
      hc.comp_continuousOn (continuousOn_fst.prodMk
        (hσ.comp continuousOn_snd fun p hp => hp.2))
    exact (Continuous.matrix_diagonal continuous_id).comp_continuousOn (continuousOn_pi.2 fun k =>
      Real.continuous_exp.comp_continuousOn (continuousOn_pi.1 h1 k).neg)
  eq_one x hx := by simp [hc₀]

/-- The angles at the common points move continuously. -/
theorem continuous_angle (hij : i < j) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j)) :
    (Continuous fun t => (crossingFrame (C' t i) (C' t j) (Φ t x)).1) ∧
      (crossingFrame (C' t₀ i) (C' t₀ j) (Φ t₀ x)).1 = (crossingFrame (C i) (C j) x).1 := by
  have hr := H.continuous_crossingRatio hij hx
  simp only [crossingFrame, standardFrame, H.crossingPerm_eq _ hx]
  refine ⟨continuous_pi fun k => continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (.inr ?_)).comp (continuous_const.mul (hr k).1).continuousAt,
    funext fun k => by rw [(hr k).2]⟩
  have him := im_crossingRatio_ne_zero ((H.areCrossing' t).isSmoothFamily i).1
    ((H.areCrossing' t).isSmoothFamily j).1 ((H.areCrossing' t).crosses i j hij) (x := Φ t x)
    ⟨H.image_torus t i ▸ mem_image_of_mem _ hx.1, H.image_torus t j ▸ mem_image_of_mem _ hx.2⟩ k
  rcases evenSign_eq_or (crossingPerm (C i) (C j) x) k with e | e <;> simpa [e] using him

/-- **Frames of the moved tori** that move with the frames of the tori. -/
theorem exists_areMovingFrames :
    ∃ (R : ∀ t i, RigidFrame (C' t i) (C' t '' {j | j < i}) (C' t '' {j | i < j}))
      (A : Fin n → ℝ → SymmetricProductSpace S d → Matrix (Fin d) (Fin d) ℝ),
      ∀ i j (hij : i < j), AreMovingFrames Φ (H.areCrossing.tori hij)
        (fun t => (R t i).field.tori (R t j).field ((H.areCrossing' t).isSmoothFamily i)
          ((H.areCrossing' t).isSmoothFamily j) ((H.areCrossing' t).crosses i j hij) ⟨j, hij, rfl⟩
          ⟨i, hij, rfl⟩) (A i) (A j) t₀ := by
  choose R c hc hc₀ hR using fun i => H.exists_rigidFrames (H.areCrossing.frame i)
  exact ⟨fun t i => R i t, _, fun i j hij =>
    { image_α := fun t => H.image_torus t i
      image_β := fun t => H.image_torus t j
      extendsLocally := H.areCrossing.extendsLocally_tori hij
      extendsLocally' := fun t => CrossingField.extendsLocally_tori ..
      frameα := H.isMovingFrame (hc i) (hc₀ i) (hR i)
      frameβ := H.isMovingFrame (hc j) (hc₀ j) (hR j)
      continuous_angle := fun x hx => (H.continuous_angle hij hx).1
      angle_eq := fun x hx => (H.continuous_angle hij hx).2 }⟩

/-- **Absolute signs of discs persist.** -/
theorem eventually_orientationSign_eq (hij : i < j)
    (ht : ∀ᶠ t in 𝓝 t₀, IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j))
      (pullbackPath (Φ t) (complexPath _ _)))
    (ht' : ∀ t, IsTamedPath (torus (range ∘ C' t i)) (torus (range ∘ C' t j)) (complexPath d _))
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j))
    (hy : y ∈ torus (range ∘ C i) ∩ torus (range ∘ C j))
    (φ : WhitneyClass (torus (range ∘ C i)) (torus (range ∘ C j)) x y) :
    ∀ᶠ t in 𝓝 t₀, ∃ (q : StripRep d (SymmetricProductSpace S d)) (b : StripBorder d), q.IsOver φ ∧
      b.IsFraming (q.operator (pullbackPath (Φ t) (complexPath _ _))) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      orientationSign (stripSigns d) ((H.areCrossing' t).tori hij) (Φ t x) (Φ t y)
          (complexPath d _) (pushRep (Φ t) q) b =
        orientationSign (stripSigns d) (H.areCrossing.tori hij) x y
          (pullbackPath (Φ t) (complexPath _ _)) q b := by
  obtain ⟨R, A, hM⟩ := H.exists_areMovingFrames
  have hf := H.areCrossing.isSmoothFamily
  have hfl := hasFlatCharts_tori (hf i).1 (hf j).1 (H.areCrossing.crosses i j hij) (hf i).2 (hf j).2
  filter_upwards [RefinedNotions.eventually_orientationSign_eq (hM i j hij) (isSteady_stripSigns d)
    (isSignSystem_stripSigns d) hfl (fun t => intertwines_pullbackPath (Φ t) _) H.pullback_eq
    H.contDiffOn ht ht' hx hy φ] with t ⟨q, b, hq, hb, e⟩
  refine ⟨q, b, hq, hb, Eq.trans ?_ e⟩
  exact orientationSign_eq_of_rigid _ _ _ (isSignSystem_stripSigns d).isModelSign (R t i) (R t j)
    _ _ ((H.areCrossing' t).frame i) ((H.areCrossing' t).frame j) _ _
    (isOver_pushRep (H.image_torus t i) (H.image_torus t j) rfl rfl hq) (ht' t) b

/-- **Absolute signs of triangles persist.** -/
theorem eventually_triangleOrientationSign_eq (hij : i < j) (hjl : j < l)
    (ht : ∀ᶠ t in 𝓝 t₀, IsTamedTriangleFamily (torus (range ∘ C i)) (torus (range ∘ C j))
      (torus (range ∘ C l)) fun _ => pullbackPath (Φ t) (complexPath _ _) 0)
    (ht' : ∀ t, IsTamedTriangleFamily (torus (range ∘ C' t i)) (torus (range ∘ C' t j))
      (torus (range ∘ C' t l)) fun _ => complexPath d _ 0) {x y v : SymmetricProductSpace S d}
    {r : StripRep d (SymmetricProductSpace S d)} {k : ℤ} {m : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {ψ : TriangleClass (torus (range ∘ C i)) (torus (range ∘ C j)) (torus (range ∘ C l)) x y v}
    (hrF : IsFramedTriangle (H.areCrossing.triple hij hjl) r x y v k m)
    (hr : IsOverTriangle r K ψ) :
    ∀ᶠ t in 𝓝 t₀, ∃ (q : StripRep d (SymmetricProductSpace S d)) (b : StripBorder d),
      IsOverTriangle q (fun _ => pullbackPath (Φ t) (complexPath _ _) 0) ψ ∧
      b.IsFraming (triangleOperator q fun _ => pullbackPath (Φ t) (complexPath _ _) 0)
        (triangleSections d) (triangleTargets d) (triangleForms d) ∧
      triangleOrientationSign (triangleSigns d) ((H.areCrossing' t).triple hij hjl) (Φ t x) (Φ t y)
          (Φ t v) (fun _ => complexPath d _ 0) (pushRep (Φ t) q) b =
        triangleOrientationSign (triangleSigns d) (H.areCrossing.triple hij hjl) x y v
          (fun _ => pullbackPath (Φ t) (complexPath _ _) 0) q b := by
  obtain ⟨R, A, hM⟩ := H.exists_areMovingFrames
  have hil := hij.trans hjl
  have hM' : AreMovingTriples Φ (H.areCrossing.triple hij hjl)
      (fun t => (R t i).field.triple (R t j).field (R t l).field
        ((H.areCrossing' t).isSmoothFamily i) ((H.areCrossing' t).isSmoothFamily j)
        ((H.areCrossing' t).isSmoothFamily l) ((H.areCrossing' t).crosses i j hij)
        ((H.areCrossing' t).crosses j l hjl) ((H.areCrossing' t).crosses i l hil) ⟨j, hij, rfl⟩
        ⟨l, hil, rfl⟩ ⟨i, hij, rfl⟩ ⟨l, hjl, rfl⟩ ⟨i, hil, rfl⟩ ⟨j, hjl, rfl⟩)
      (A i) (A j) (A l) t₀ :=
    ⟨hM i j hij, hM j l hjl, hM i l hil⟩
  filter_upwards [RefinedNotions.eventually_triangleOrientationSign_eq hM' (isSteady_stripSigns d)
    (isSignSystem_stripSigns d) (isTriangleSignSystem_triangleSigns d)
    (fun t => intertwines_pullbackPath (Φ t) _) H.pullback_eq
    (fun z => (H.contDiffOn z).continuousOn) ht ht' hrF hr] with t ⟨q, b, hq, hb, e⟩
  refine ⟨q, b, hq, hb, Eq.trans ?_ e⟩
  exact triangleOrientationSign_eq_of_rigid _ _ _ _ _ _
    (isTriangleSignSystem_triangleSigns d).isModelSign (R t i) (R t j) (R t l) _ _ _ _ _ _
    ((H.areCrossing' t).frame i) ((H.areCrossing' t).frame j) ((H.areCrossing' t).frame l)
    _ _ _ _ _ _ (isOverTriangle_pushRep (fun _ => intertwines_pullbackPath (Φ t) _)
      (H.image_torus t i) (H.image_torus t j) (H.image_torus t l) rfl rfl rfl hq) (ht' t) b

end RefinedNotions.AreMovingFamilies
