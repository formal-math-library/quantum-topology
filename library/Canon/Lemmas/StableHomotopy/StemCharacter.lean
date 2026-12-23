import Canon.Lemmas.StableHomotopy.CharacterShift
import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.IntegerShift
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Homotopy groups of a spectrum that represents characters

If a spectrum `I` with a homomorphism `ε : π_0 I → A` represents the characters of `π_0`, in that
`f ↦ ε ∘ π_0 f` is a bijection `[B, I] → Hom (π_0 B, A)` for every spectrum `B`, then its homotopy
group `π_{-j} I` is isomorphic to the group `Hom (π_j S, A)` of characters of the `j`-th homotopy
group of the sphere spectrum.  The file also records that the bijection `[S, X] ≃ π_0 X` is
additive, and that the connecting homomorphism of a homotopy fibre is an isomorphism between two
trivial homotopy groups of the source.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}}

/-- The connecting homomorphism `π_{n+1} Y → π_n (fiber f)` is bijective when the homotopy groups
`π_{n+1} X` and `π_n X` of the source are trivial. -/
theorem bijective_fiberBoundary (f : X ⟶ Y) (n : ℤ) (h₁ : Subsingleton (X.homotopyGroup (n + 1)))
    (h₀ : Subsingleton (X.homotopyGroup n)) : Function.Bijective (fiberBoundary f n) := by
  constructor
  · refine (injective_iff_map_eq_one _).2 fun w hw => ?_
    obtain ⟨v, rfl⟩ := exists_homotopyGroupMap_eq_of_fiberBoundary f n w hw
    rw [Subsingleton.elim v 1, map_one]
  · intro z
    exact exists_fiberBoundary_eq f n z (Subsingleton.elim _ _)

/-- The bijection `[S, X] ≃ π_0 X` takes the sum of two morphisms to the product of their
images. -/
theorem sphereHomotopyClassesEquiv_add (φ ψ : HomotopyClasses sphereSpectrum.{u} X) :
    sphereHomotopyClassesEquiv X (φ + ψ) =
      sphereHomotopyClassesEquiv X φ * sphereHomotopyClassesEquiv X ψ := by
  have h (χ : HomotopyClasses sphereSpectrum.{u} X) : sphereHomotopyClassesEquiv X χ =
      ((hoHomotopyGroupCommGrp 0).map χ).hom sphereUnit :=
    (sphereHomotopyClassesEquiv_apply χ).trans (hoHomotopyGroup_map_apply 0 χ sphereUnit)
  exact (h _).trans ((hoHomotopyGroupCommGrp_map_add 0 φ ψ sphereUnit).trans
    (congrArg₂ (· * ·) (h φ).symm (h ψ).symm))

/-- The inverse of the bijection `[S, X] ≃ π_0 X` takes a product to the sum of the
morphisms. -/
theorem sphereHomotopyClassesEquiv_symm_mul (z w : X.homotopyGroup 0) :
    (sphereHomotopyClassesEquiv X).symm (z * w) =
      (sphereHomotopyClassesEquiv X).symm z + (sphereHomotopyClassesEquiv X).symm w := by
  rw [Equiv.symm_apply_eq, sphereHomotopyClassesEquiv_add, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

variable {A : Type*} [CommGroup A]

/-- If `f ↦ ε ∘ π_m f` is a bijection `[B, Y] → Hom (π_m B, A)` for every spectrum `B`, then the
group `π_0 Y` is isomorphic to the group of characters `Hom (π_m S, A)` of the `m`-th homotopy
group of the sphere spectrum. -/
theorem nonempty_mulEquiv_sphere_character (m : ℤ) (ε : Y.homotopyGroup m →* A)
    (h : ∀ B : SequentialSpectrum.{u}, Function.Bijective fun f : HomotopyClasses B Y =>
      ε.comp ((hoHomotopyGroupCommGrp m).map f).hom) :
    Nonempty (Y.homotopyGroup 0 ≃* (sphereSpectrum.{u}.homotopyGroup m →* A)) := by
  refine ⟨MulEquiv.mk' (Equiv.ofBijective _
    ((h sphereSpectrum).comp (sphereHomotopyClassesEquiv Y).symm.bijective)) fun z w => ?_⟩
  refine MonoidHom.ext fun x => ?_
  change ε (((hoHomotopyGroupCommGrp m).map ((sphereHomotopyClassesEquiv Y).symm (z * w))).hom x) =
    ε (((hoHomotopyGroupCommGrp m).map ((sphereHomotopyClassesEquiv Y).symm z)).hom x) *
      ε (((hoHomotopyGroupCommGrp m).map ((sphereHomotopyClassesEquiv Y).symm w)).hom x)
  exact (congrArg (fun χ : HomotopyClasses sphereSpectrum.{u} Y =>
      ε (((hoHomotopyGroupCommGrp m).map χ).hom x)) (sphereHomotopyClassesEquiv_symm_mul z w)).trans
    ((congrArg ε (hoHomotopyGroupCommGrp_map_add m ((sphereHomotopyClassesEquiv Y).symm z)
      ((sphereHomotopyClassesEquiv Y).symm w) x)).trans (map_mul ε _ _))

/-- If `f ↦ ε ∘ π_0 f` is a bijection `[B, I] → Hom (π_0 B, A)` for every spectrum `B`, then the
homotopy group `π_{-j} I` is isomorphic to the group of characters `Hom (π_j S, A)` of the `j`-th
homotopy group of the sphere spectrum. -/
theorem nonempty_mulEquiv_homotopyGroup_neg_character (I : SequentialSpectrum.{u})
    (ε : I.homotopyGroup 0 →* A)
    (h : ∀ B : SequentialSpectrum.{u}, Function.Bijective fun f : HomotopyClasses B I =>
      ε.comp ((hoHomotopyGroupCommGrp 0).map f).hom) (j : ℕ) :
    Nonempty (I.homotopyGroup (-(j : ℤ)) ≃* (sphereSpectrum.{u}.homotopyGroup j →* A)) := by
  obtain ⟨ε', hε'⟩ := exists_bijective_character_iterate_suspension j I 0 ε h j (zero_add _).symm
  obtain ⟨e₁⟩ := nonempty_mulEquiv_sphere_character (j : ℤ) ε' hε'
  obtain ⟨e₂⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension I j (-(j : ℤ))
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (suspension^[j] I)
    (show -(j : ℤ) + j = 0 by omega)
  exact ⟨e₂.symm.trans (c.trans e₁)⟩

end SequentialSpectrum
