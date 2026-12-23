import Canon.GroupTheory.LowerCentralQuotient
import Canon.Skein.Cluster.FockGoncharov.QuantumTorus

/-!
# Coordinates of the second quotient of the lower central series of a free group

Two homomorphisms `f`, `g` from a free group to the integers give a homomorphism `Γ₂ / Γ₃ → ℤ` that
takes the class of the commutator of `x` and `y` to `f(x) g(y) - f(y) g(x)`.  It comes from a
homomorphism to a Heisenberg group.
-/

open scoped commutatorElement

namespace LinearMap.BilinForm.HeisenbergGroup

variable {Λ : Type*} [AddCommGroup Λ] {B : LinearMap.BilinForm ℤ Λ}

/-- The commutator in a Heisenberg group. -/
theorem commutator_eq (x y : HeisenbergGroup B) :
    ⁅x, y⁆ = ⟨0, B x.vec y.vec - B y.vec x.vec⟩ := by
  refine HeisenbergGroup.ext ?_ ?_
  · change x.vec + y.vec + -x.vec + -y.vec = 0
    abel
  · change x.center + y.center + B x.vec y.vec + (-x.center + B x.vec x.vec) +
      B (x.vec + y.vec) (-x.vec) + (-y.center + B y.vec y.vec) +
        B (x.vec + y.vec + -x.vec) (-y.vec) = B x.vec y.vec - B y.vec x.vec
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
    ring

end LinearMap.BilinForm.HeisenbergGroup

namespace Published3

open LinearMap.BilinForm

/-- Two homomorphisms from a free group to the integers give coordinates of the classes of
commutators. -/
theorem exists_commutatorCoordinate {X : Type*} (f g : FreeGroup X →* Multiplicative ℤ) :
    ∃ φ : Group.lowerCentralPiece (FreeGroup X) 1 →* Multiplicative ℤ,
      ∀ (x y : FreeGroup X) (c : Group.lowerCentralPiece (FreeGroup X) 1),
        c.1 = QuotientGroup.mk ⁅x, y⁆ →
          (φ c).toAdd = (f x).toAdd * (g y).toAdd - (f y).toAdd * (g x).toAdd := by
  let B : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
  let Φ : FreeGroup X →* HeisenbergGroup B :=
    FreeGroup.lift fun x => ⟨((f (.of x)).toAdd, (g (.of x)).toAdd), 0⟩
  have hv : ∀ z, (Φ z).vec = ((f z).toAdd, (g z).toAdd) := by
    have h : (HeisenbergGroup.proj (B := B)).comp Φ =
        (MulEquiv.prodMultiplicative ℤ ℤ).symm.toMonoidHom.comp (f.prod g) :=
      FreeGroup.ext_hom _ _ fun x => by simp [Φ]; rfl
    exact fun z => congrArg Multiplicative.toAdd (DFunLike.congr_fun h z)
  have h2 : ∀ z ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 1, (Φ z).vec = 0 := by
    have h (k : FreeGroup X →* Multiplicative ℤ) :
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 1 ≤ k.ker :=
      Subgroup.commutator_le.2 fun a _ b _ => by
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
          mul_comm]
    intro z hz
    rw [hv, h f hz, h g hz]
    rfl
  have h3 : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 2 ≤ Φ.ker := by
    refine Subgroup.commutator_le.2 fun a ha b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, HeisenbergGroup.commutator_eq, h2 a ha]
    simp; rfl
  let ψ := QuotientGroup.lift _ Φ h3
  have h4 : ∀ c ∈ Group.lowerCentralPiece (FreeGroup X) 1, (ψ c).vec = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact h2 z hz
  refine ⟨MonoidHom.mk' (fun c => .ofAdd (ψ c.1).center) fun c d => ?_, fun x y c hc => ?_⟩
  · have h : (ψ (c.1 * d.1)).center = (ψ c.1).center + (ψ d.1).center +
      B (ψ c.1).vec (ψ d.1).vec := by rw [map_mul]; rfl
    rw [h4 _ c.2, map_zero, LinearMap.zero_apply, add_zero] at h
    exact congrArg Multiplicative.ofAdd h
  · have h : ψ c.1 = ⁅Φ x, Φ y⁆ := by rw [hc, ← map_commutatorElement]; rfl
    have h5 := congrArg HeisenbergGroup.center h
    rw [HeisenbergGroup.commutator_eq, hv, hv] at h5
    exact h5

end Published3
