/-
Lifts of local systems on a triangulated surface through a surjection of groups.
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeSystem

/-!
# Lifts of local systems

A local system on a triangulated surface is given by its crossings from face to face and a gauge.
If the crossings lift through a surjection of groups, so does the local system, in its own
trivialisation.

## Main statements

* `Surface.IdealTriangulation.IsGauge.exists_lift`: the lift of a gauge.
* `Surface.IdealTriangulation.exists_functor_lift`: the lift of a local system.
-/

open CategoryTheory
open FockGoncharov (classTransport)

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}
  {H G : Type*} [Group H] [Group G] {p : H →* G} {A : F × Fin 3 → H} {σ : E → F × Fin 3}

/-- **A gauge for the images of crossings lifts** to one for the crossings, which have a gauge. -/
theorem IsGauge.exists_lift (hp : Function.Surjective p) {η₁ : F → idealTriangle → H}
    (h₁ : T.IsGauge A η₁) {η : F → idealTriangle → G} (hη : T.IsGauge (fun q => p (A q)) η) :
    ∃ η' : F → idealTriangle → H, T.IsGauge A η' ∧ ∀ f x, p (η' f x) = η f x := by
  choose face pt hpt using T.exists_faceMap_eq
  have hval : ∀ f y, (p (η₁ (face (T.faceMap f y)) (pt (T.faceMap f y))))⁻¹ *
      η (face (T.faceMap f y)) (pt (T.faceMap f y)) = (p (η₁ f y))⁻¹ * η f y := by
    intro f y
    rcases T.faceMap_eq_faceMap_iff.1 (hpt (T.faceMap f y)) with
      ⟨e, e'⟩ | ⟨k, l, hne, hs, hk, hl, -, -⟩
    · rw [e, e']
    · have hm : T.IsMate (face (T.faceMap f y), k) (f, l) := ⟨hne, hs⟩
      rw [h₁ hm hk hl (hpt _), hη hm hk hl (hpt _), map_mul]
      group
  choose κ hκ using fun z => hp ((p (η₁ (face z) (pt z)))⁻¹ * η (face z) (pt z))
  refine ⟨fun f x => η₁ f x * κ (T.faceMap f x), fun hm hx hy hxy => ?_, fun f x => ?_⟩
  · simp only [h₁ hm hx hy hxy, hxy, mul_assoc]
  · simp only [map_mul, hκ, hval, mul_inv_cancel_left]

/-- **A local system lifts with its crossings.** -/
theorem exists_functor_lift (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hp : Function.Surjective p)
    {η₁ : F → idealTriangle → H} (h₁ : T.IsGauge A η₁) {η : F → idealTriangle → G}
    (hη : T.IsGauge (fun q => p (A q)) η) {ρ : FundamentalGroupoid S ⥤ SingleObj G}
    (hρ : ∀ f x y, classTransport ρ (T.faceClass f x y) = (η f y)⁻¹ * η f x) :
    ∃ (ρ' : FundamentalGroupoid S ⥤ SingleObj H) (η' : F → idealTriangle → H),
      T.IsGauge A η' ∧
      (∀ f x y, classTransport ρ' (T.faceClass f x y) = (η' f y)⁻¹ * η' f x) ∧
      ∀ {a b : S} (φ : Path.Homotopic.Quotient a b),
        p (classTransport ρ' φ) = classTransport ρ φ := by
  obtain ⟨η', h', hη'⟩ := h₁.exists_lift hp hη
  refine ⟨T.gaugeFunctor h' hσ, η', h', classTransport_gaugeFunctor h' hσ, fun φ =>
    functor_ext (T := T) (ρ := T.gaugeFunctor h' hσ ⋙ p.toFunctor) (fun f x y => ?_) φ⟩
  rw [hρ, ← hη', ← hη', ← map_inv, ← map_mul]
  exact congrArg p (classTransport_gaugeFunctor h' hσ f x y)

end Surface.IdealTriangulation
