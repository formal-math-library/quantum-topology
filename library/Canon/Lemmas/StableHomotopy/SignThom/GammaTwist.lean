import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Canon.Lemmas.StableHomotopy.SignLoopFunctor
import Canon.Lemmas.StableHomotopy.SignThom.SphereRound

/-!
# The Thom spectrum of `1 - σ` is the twist of the sphere spectrum

In `ho Sh_{ℤ/2}` the twist `S^γ` of the sphere spectrum by the virtual representation `γ = 1 - σ` is
the spectrum of the Thom spaces of the tangent bundles of the spheres, with the antipodal action.

## Main statements

* `GSpectrum.nonempty_iso_signThom_gammaTwist`
-/

open CategoryTheory Matrix SequentialSpectrum GenLoop
open scoped unitInterval Topology

noncomputable section

namespace GSpectrum.SignThom

variable {n : ℕ}

/-- The map `Thom(S^n; TS^n) ∧ S^σ → S^{n+1}` as a map of spectra. -/
def evalHom : signThom.toSequentialSpectrum.suspension ⟶ roundSpectrum where
  app n := ⟨Quot.lift (fun p : Space n × I => eval n p.swap) fun _ _ h =>
      have key (p : Space n × I)
          (hp : signThom.toSequentialSpectrum.IsCollapsed I {0, 1} n p) :
          eval n p.swap = round 1 := eval_collar n _ (by
        rcases hp with h | h | h
        exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)])
      (key _ h.1).trans (key _ h.2).symm,
    continuous_quot_lift _ ((eval n).continuous.comp continuous_swap)⟩
  app_base _ := rfl
  app_structMap n s := Quot.ind fun p => eval_structMap s p.2 p.1

theorem weakEquivalences_evalHom : weakEquivalences evalHom :=
  weakEquivalences_of_suspensionBack back back_base structMap_homotopicRel
    roundSpectrum_structMap_homotopicRel

theorem eval_act (g : ℤˣ) (t : I) (z : Space n) :
    eval n (t, act n g z) = eval n (signReflection g t, z) := by
  induction z using SignThom.induction with
  | hb => rfl
  | hq q =>
    refine congrArg round ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp [translate]
    · show q.1.2 + (2 * (t : ℝ) - 1) • (((-1 : ℤˣ) : ℤ) : ℝ) • q.1.1 =
        q.1.2 + (2 * ((σ t : I) : ℝ) - 1) • q.1.1
      rw [unitInterval.coe_symm_eq, smul_smul]
      congr 2
      push_cast
      ring

/-- The map from the Thom spectrum of `1 - σ` to the maps from `S^σ` to the round spheres. -/
def toSignLoop : signThom ⟶ ((trivial ℤˣ).obj roundSpectrum).signLoop :=
  Hom.mk (Y := ((trivial ℤˣ).obj roundSpectrum).signLoop)
    (signThom.toSequentialSpectrum.loopUnit ≫ loopMap evalHom)
    fun _ g z => Path.ext (funext fun t => eval_act g t z)

/-- The twist by `1 - σ` of the sphere spectrum maps to the maps from `S^σ` to the round spheres. -/
def gammaTwistSphereHom : gammaTwist ((trivial ℤˣ).obj sphereSpectrum) ⟶
    ((trivial ℤˣ).obj roundSpectrum).signLoop :=
  signLoopMap (Hom.mk (X := ((trivial ℤˣ).obj sphereSpectrum).suspension)
    (Y := (trivial ℤˣ).obj roundSpectrum) sphereRoundHom fun _ _ => Quot.ind fun _ => rfl)

end GSpectrum.SignThom

namespace GSpectrum

open SignThom

/-- In `ho Sh_{ℤ/2}` the Thom spectrum of the virtual bundle `1 - σ` over the projective spaces, the
spectrum of the Thom spaces of the tangent bundles of the spheres with the antipodal action, is the
twist `S^γ` of the sphere spectrum. -/
theorem nonempty_iso_signThom_gammaTwist :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj signThom ≅ (toBorelHomotopyCategory ℤˣ).obj
      (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum))) := by
  have h₁ : borelWeakEquivalences ℤˣ toSignLoop :=
    weakEquivalences.comp_mem _ _ (weakEquivalences_loopUnit _)
      ((weakEquivalences_loopMap_iff _).2 weakEquivalences_evalHom)
  have h₂ : borelWeakEquivalences ℤˣ gammaTwistSphereHom :=
    (weakEquivalences_loopMap_iff _).2 weakEquivalences_sphereRoundHom
  have := (borelWeakEquivalences ℤˣ).Q_inverts _ h₁
  have := (borelWeakEquivalences ℤˣ).Q_inverts _ h₂
  exact ⟨asIso ((borelWeakEquivalences ℤˣ).Q.map toSignLoop) ≪≫
    (asIso ((borelWeakEquivalences ℤˣ).Q.map gammaTwistSphereHom)).symm⟩

end GSpectrum
