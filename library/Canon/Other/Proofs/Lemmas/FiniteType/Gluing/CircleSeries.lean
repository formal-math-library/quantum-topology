import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Summand
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnframedSeries

/-!
# Gluing series of chord diagrams into series on the circle

The gluing of upward strands into one circle, on algebras and on series of chord diagrams, and
its composite with forgetting the framing.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing FramedChordSpace

variable {R : Type*} [CommRing R] {m m₁ m₂ : ℕ} {p : Fin 1 → List (Fin m × Bool)}
  {p₁ : Fin 1 → List (Fin m₁ × Bool)} {p₂ : Fin 1 → List (Fin m₂ × Bool)}

namespace CircleChordSum

/-- Forgetting the framing, in all orders at once. -/
def unframe : CircleChordSum R →ₗ[R] UnframedCircleSum R :=
  DirectSum.toModule R ℕ _ fun n => StrandLoop.toCircle n

@[simp] theorem unframe_lof {n : ℕ} (x : FramedChordSpace R Skeleton.circle n) :
    unframe (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n x) =
      StrandLoop.toCircle n x :=
  DirectSum.toModule_lof R n x

theorem unframe_mul (x y : CircleChordSum R) : unframe (x * y) = unframe x * unframe y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, ha, hb]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add c d hc hd => simp [mul_add, hc, hd]
    | of j b =>
      rw [DirectSum.of_mul_of, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
        ← DirectSum.lof_eq_of R, unframe_lof, unframe_lof, unframe_lof, StrandLoop.toCircle_mul]
      rfl

theorem unframe_one : unframe (1 : CircleChordSum R) = 1 := by
  show unframe (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 0 circleOne) = _
  rw [unframe_lof]
  rfl

end CircleChordSum

namespace ChordSum

/-- Gluing the strands into one circle, in all orders at once. -/
def glueCircle (hp : IsGluing p) : ChordSum R m →ₗ[R] CircleChordSum R :=
  DirectSum.toModule R ℕ _ fun n =>
    DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n ∘ₗ glue hp

@[simp] theorem glueCircle_lof (hp : IsGluing p) {n : ℕ}
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    glueCircle hp (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n x) =
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n (glue hp x) :=
  DirectSum.toModule_lof R n x

/-- Gluing the strands into one circle and forgetting the framing. -/
def glueUnframed (hp : IsGluing p) : ChordSum R m →ₗ[R] UnframedCircleSum R :=
  CircleChordSum.unframe ∘ₗ glueCircle hp

theorem glueUnframed_lof (hp : IsGluing p) {n : ℕ}
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    glueUnframed hp (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n x) =
      StrandLoop.toCircle n (glue hp x) := by
  simp [glueUnframed]

end ChordSum

namespace CircleChordSeries

/-- Forgetting the framing of a series. -/
def unframe : CircleChordSeries R →ₗ[R] UnframedCircleSeries R where
  toFun x := UnframedCircleSeries.mk fun n => ChordSpace.ofFramed R (component R n x)
  map_add' x y := UnframedCircleSeries.ext fun n => by simp
  map_smul' c x := UnframedCircleSeries.ext fun n => by simp

@[simp] theorem component_unframe (x : CircleChordSeries R) (n : ℕ) :
    UnframedCircleSeries.component R n (unframe x) = ChordSpace.ofFramed R (component R n x) :=
  UnframedCircleSeries.component_mk _ n

theorem gradedComponent_unframe (x : CircleChordSeries R) (n : ℕ) :
    GradedCompletion.component n (unframe x) =
      CircleChordSum.unframe (GradedCompletion.component n x) := by
  rw [← UnframedCircleSeries.lof_component, component_unframe, ← lof_component,
    CircleChordSum.unframe_lof]
  rfl

theorem unframe_mul (x y : CircleChordSeries R) : unframe (x * y) = unframe x * unframe y := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_unframe, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum]
  simp only [CircleChordSum.unframe_mul, gradedComponent_unframe]

theorem unframe_one : unframe (1 : CircleChordSeries R) = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_unframe, GradedCompletion.component_one, GradedCompletion.component_one]
  split_ifs
  · exact CircleChordSum.unframe_one
  · exact map_zero _

end CircleChordSeries

namespace ChordSeries

/-- Gluing the strands into one circle, on series. -/
def glueCircle (hp : IsGluing p) : ChordSeries R m →ₗ[R] CircleChordSeries R where
  toFun x := CircleChordSeries.mk fun n => glue hp (component R m n x)
  map_add' x y := CircleChordSeries.ext fun n => by simp
  map_smul' c x := CircleChordSeries.ext fun n => by simp

@[simp] theorem component_glueCircle (hp : IsGluing p) (x : ChordSeries R m) (n : ℕ) :
    CircleChordSeries.component R n (glueCircle hp x) = glue hp (component R m n x) :=
  CircleChordSeries.component_mk _ n

theorem gradedComponent_glueCircle (hp : IsGluing p) (x : ChordSeries R m) (n : ℕ) :
    GradedCompletion.component n (glueCircle hp x) =
      ChordSum.glueCircle hp (GradedCompletion.component n x) := by
  rw [← CircleChordSeries.lof_component, component_glueCircle, ← lof_component,
    ChordSum.glueCircle_lof]

/-- Gluing the strands into one circle and forgetting the framing, on series. -/
def glueUnframed (hp : IsGluing p) : ChordSeries R m →ₗ[R] UnframedCircleSeries R :=
  CircleChordSeries.unframe ∘ₗ glueCircle hp

theorem gradedComponent_glueUnframed (hp : IsGluing p) (x : ChordSeries R m) (n : ℕ) :
    GradedCompletion.component n (glueUnframed hp x) =
      ChordSum.glueUnframed hp (GradedCompletion.component n x) := by
  rw [glueUnframed, LinearMap.comp_apply, CircleChordSeries.gradedComponent_unframe,
    gradedComponent_glueCircle]
  rfl

/-- Where the circle starts does not matter. -/
theorem glueCircle_eq_of_isRotated {q : Fin 1 → List (Fin m × Bool)} (hp : IsGluing p)
    (hq : IsGluing q) (h : p 0 ~r q 0) (x : ChordSeries R m) :
    glueCircle hp x = glueCircle hq x :=
  CircleChordSeries.ext fun n => by simp [glue_eq_of_isRotated hp hq h]

/-- Series on two families of strands that follow each other along the circle glue to the
product. -/
theorem glueCircle_extendStrands_mul (hp : IsGluing p) (hp₁ : IsGluing p₁) (hp₂ : IsGluing p₂)
    (ι : Fin m₁ ↪ Fin m) (κ : Fin m₂ ↪ Fin m) (hικ : ∀ a b, ι a ≠ κ b)
    (h : p 0 ~r (p₁ 0).map (Prod.map ι id) ++ (p₂ 0).map (Prod.map κ id))
    (x : ChordSeries R m₁) (y : ChordSeries R m₂) :
    glueCircle hp (extendStrands ι x * extendStrands κ y) =
      glueCircle hp₁ x * glueCircle hp₂ y := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_glueCircle, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [gradedComponent_glueCircle, gradedComponent_glueCircle, ← lof_component, ← lof_component,
    ← lof_component, ← lof_component, component_extendStrands, component_extendStrands,
    ChordSum.glueCircle_lof, ChordSum.glueCircle_lof]
  refine Eq.trans (congrArg (ChordSum.glueCircle hp) (DirectSum.of_mul_of _ _)) ?_
  refine Eq.trans (ChordSum.glueCircle_lof hp _) ?_
  refine Eq.trans (congrArg _ (glue_stack_extendStrands hp hp₁ hp₂ ι κ hικ h _ _)) ?_
  exact (DirectSum.of_mul_of (A := FramedChordSpace R Skeleton.circle) _ _).symm

/-- The unframed form of `glueCircle_extendStrands_mul`. -/
theorem glueUnframed_extendStrands_mul (hp : IsGluing p) (hp₁ : IsGluing p₁) (hp₂ : IsGluing p₂)
    (ι : Fin m₁ ↪ Fin m) (κ : Fin m₂ ↪ Fin m) (hικ : ∀ a b, ι a ≠ κ b)
    (h : p 0 ~r (p₁ 0).map (Prod.map ι id) ++ (p₂ 0).map (Prod.map κ id))
    (x : ChordSeries R m₁) (y : ChordSeries R m₂) :
    glueUnframed hp (extendStrands ι x * extendStrands κ y) =
      glueUnframed hp₁ x * glueUnframed hp₂ y := by
  simp only [glueUnframed, LinearMap.comp_apply,
    glueCircle_extendStrands_mul hp hp₁ hp₂ ι κ hικ h, CircleChordSeries.unframe_mul]

end ChordSeries

end Canon.FiniteType
