import Canon.Lemmas.Supergeometry.OddIsometries
import Canon.Supergeometry.EuclideanFieldTheory.Bordism

/-!
# Frames of families of odd lines

## Main definitions

* `Supermanifold.OddFamily.Frame.comp`, `Supermanifold.OddFamily.Frame.reparam`: base change and
  change of a frame, with the coefficients of sections of the twist.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (ThetaPair OddIsometry)

variable {S S' T T' : Supermanifold.{u}}

namespace OddFamily

namespace Frame

variable {Y : OddFamily S} {k : ℕ}

/-- The base change of a frame along a morphism of parameters. -/
def comp (φ : Y.Frame T k) (f : Hom T' T) : Y.Frame T' k :=
  ⟨⟨φ.base.comp f, fun i => (φ.map i).comp (lineIsometry f 1)⟩,
    fun t => φ.2 (f.toContinuousMap t)⟩

/-- The frame with permuted members, each composed with an isometry of the odd line. -/
def reparam (φ : Y.Frame T k) (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry (T.functions ⊤)) :
    Y.Frame T k :=
  ⟨⟨φ.base, fun i => (φ.map (σ i)).comp (lineIsometry (.id T) (g i))⟩, fun t y h =>
    let ⟨i, hi, hu⟩ := φ.2 t y h
    ⟨σ.symm i, (congrArg (fun i => (φ.map i).map.toContinuousMap t)
      (σ.apply_symm_apply i)).trans hi, fun _ hj => σ.eq_symm_apply.2 (hu _ hj)⟩⟩

end Frame

theorem multiplier_lineIsometry (n : ℤ) (f : Hom T' T) {k : ℕ} (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry (T'.functions ⊤)) : multiplier n σ (fun i => lineIsometry f (g i)) =
      (((Equiv.Perm.sign σ : ℤ) : T'.functions ⊤) *
        (List.ofFn fun i => (g i).sign).prod) ^ n.natAbs :=
  congrArg (fun l : Fin k → T'.functions ⊤ => (_ * (List.ofFn l).prod) ^ n.natAbs)
    (funext fun i => sign_lineIsometry f (g i))

namespace TwistSection

variable {Y : OddFamily S} {U : Opens S.space} {k : ℕ} {n : ℤ} (s : Y.TwistSection n U)

theorem coeff_comp (φ : Y.Frame T k) (f : Hom T' T) (h : φ.IsOver U := by exact le_rfl)
    (h' : (φ.comp f).IsOver U := by exact le_rfl) :
    s.coeff (φ.comp f) h' = f.onGlobal (s.coeff φ h) := by
  refine (s.coeff_change φ (φ.comp f) f 1 (fun _ => lineIsometry f 1) rfl (fun _ => rfl) h
    h').trans ?_
  rw [multiplier_lineIsometry]
  simp

theorem coeff_reparam (φ : Y.Frame T k) (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry (T.functions ⊤)) (h : φ.IsOver U := by exact le_rfl) :
    s.coeff (φ.reparam σ g) h = (((Equiv.Perm.sign σ : ℤ) : T.functions ⊤) *
      (List.ofFn fun i => (g i).sign).prod) ^ n.natAbs * s.coeff φ h := by
  refine (s.coeff_change φ (φ.reparam σ g) (.id T) σ (fun i => lineIsometry (.id T) (g i)) rfl
    (fun _ => rfl) h h).trans ?_
  rw [multiplier_lineIsometry]
  exact congrArg (_ * ·) (T.restrict_refl _ _)

end TwistSection

end OddFamily

end Supermanifold

end
