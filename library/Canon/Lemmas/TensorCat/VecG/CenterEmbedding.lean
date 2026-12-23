/-
The canonical embedding in the Drinfeld centre among graded vector spaces, and the toric code.
-/
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The canonical embedding in the centre of graded vector spaces

Let `G` and `H` be commutative groups, `φ : H →* G` and `ψ : G →* H` homomorphisms with
`φ ∘ ψ = id`, and `σ : H →* G →* kˣ` a pairing.  The functor `centerLift φ σ` sends the
`H`-graded vector spaces to the Drinfeld centre of the `G`-graded vector spaces with trivial
associativity constraint.  If the `G`-graded vector spaces are braided by scalars `c` with
`σ (ψ a) u = c a u`, then relabelling degrees along `ψ` and applying `centerLift φ σ` is the
canonical embedding of the braided category in its centre.

## Main definitions

* `TensorCat.VecG.centerLiftPushIso`: the isomorphism
  `pushforward ψ ⋙ centerLift φ σ ≅ DrinfeldCenter.ofBraided (VecG k 1)`; it is monoidal
  (`TensorCat.VecG.isMonoidal_centerLiftPushIso_hom`).
* `TensorCat.VecG.toricLift`: the functor from the toric code to the Drinfeld centre of the
  pointed model of super vector spaces; it is a linear braided equivalence (instances).
* `TensorCat.VecG.toricLiftDiagIso`: the diagonal embedding of super vector spaces in the toric
  code followed by `toricLift` is the canonical embedding in the centre, by a monoidal
  isomorphism.
-/

universe w v₁ v₂

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology DrinfeldCenter

section LiftPush

variable {k : Type w} [CommRing k] {H : Type v₁} [CommGroup H] {G : Type v₂} [CommGroup G]
  {ωH : mulCocycles₃ H kˣ} (φ : CocycleHom ωH (1 : mulCocycles₃ G kˣ)) (σ : H →* G →* kˣ)
  (ψ : CocycleHom (1 : mulCocycles₃ G kˣ) ωH) (c : G → G → kˣ)
  (hφψ : ∀ a, φ.toMonoidHom (ψ.toMonoidHom a) = a)
  (hσ : ∀ a u, σ (ψ.toMonoidHom a) u = c a u)

include hφψ in
/-- When `φ ∘ ψ` is the identity, relabelling the degrees of an object along `ψ` and then
along `φ` gives the object back. -/
theorem degPreserving_pushPush (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving
      (pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom (pushObj ωH ψ.toMonoidHom X)) X
      (Equiv.refl X.ι) :=
  fun i => (hφψ (X.deg i)).symm

/-- When `φ ∘ ψ` is the identity, the object with degrees relabelled along `ψ` and then along
`φ` is isomorphic to the object, by the identity matrix. -/
def pushPushIso (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom (pushObj ωH ψ.toMonoidHom X) ≅ X :=
  monoIso (X := pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom (pushObj ωH ψ.toMonoidHom X))
    (Y := X) (Equiv.refl X.ι) (degPreserving_pushPush φ ψ hφψ X) (fun _ => 1)

/-- The isomorphism of the object with relabelled degrees and the object is the monomial
morphism of the identity bijection with coefficients `1`. -/
theorem pushPushIso_hom (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (pushPushIso φ ψ hφψ X).hom =
      mono (X := pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom (pushObj ωH ψ.toMonoidHom X))
        (Y := X) (Equiv.refl X.ι) (degPreserving_pushPush φ ψ hφψ X) (fun _ => 1) :=
  mono_congr (he := degPreserving_pushPush φ ψ hφψ X) (fun _ => rfl) (fun _ => Units.val_one)

include hσ in
/-- When the pairing of `ψ a` with `u` is `c a u`, the identity matrix of an object commutes
with the exchange given by the pairing and the exchange given by the scalars `c`. -/
theorem pushPushIso_comm (X U : VecG k (1 : mulCocycles₃ G kˣ)) :
    (pushPushIso φ ψ hφψ X).hom ▷ U ≫ (braidingIso c X U).hom =
      (liftBraidingIso φ σ (pushObj ωH ψ.toMonoidHom X) U).hom ≫
        U ◁ (pushPushIso φ ψ hφψ X).hom := by
  rw [pushPushIso_hom, braidingIso_hom, liftBraidingIso_hom, mono_whiskerRight,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr ?_ ?_
  · rintro ⟨x, u⟩
    rfl
  · rintro ⟨x, u⟩
    change (1 : k) * (c (X.deg x) (U.deg u) : k) =
      (σ (ψ.toMonoidHom (X.deg x)) (U.deg u) : k) * 1
    rw [hσ, mul_comm]

/-- The isomorphism of the object with relabelled degrees and the object is natural. -/
theorem pushPushIso_naturality {X Y : VecG k (1 : mulCocycles₃ G kˣ)} (f : X ⟶ Y) :
    pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom (pushMap ωH ψ.toMonoidHom f) ≫
        (pushPushIso φ ψ hφψ Y).hom = (pushPushIso φ ψ hφψ X).hom ≫ f := by
  apply hom_ext
  intro i j
  rw [pushPushIso_hom, pushPushIso_hom, mat_comp_mono, mat_mono_comp]
  change mat f i j * 1 = 1 * mat f i j
  rw [mul_comm]

variable (h : IsAbelianMulCocycle₃ (1 : mulCocycles₃ G kˣ).1 c)

/-- When `φ ∘ ψ` is the identity and the pairing of `ψ a` with `u` is the braiding scalar
`c a u`, the relabelling of degrees along `ψ` followed by the functor to the centre is the
canonical embedding of the braided category in its centre: the isomorphism is the identity
matrix on underlying objects. -/
noncomputable def centerLiftPushIso :
    letI := braidedOfScalars c h
    pushforward ψ ⋙ centerLift φ σ ≅ DrinfeldCenter.ofBraided (VecG k (1 : mulCocycles₃ G kˣ)) :=
  letI := braidedOfScalars c h
  NatIso.ofComponents
    (fun X => isoOfHalfBraidingComm
      (X := (centerLift φ σ).obj ((pushforward ψ).obj X))
      (Y := (DrinfeldCenter.ofBraided (VecG k (1 : mulCocycles₃ G kˣ))).obj X)
      (pushPushIso φ ψ hφψ X) (pushPushIso_comm φ σ ψ c hφψ hσ X))
    (fun f => DrinfeldCenter.hom_ext (pushPushIso_naturality φ ψ hφψ f))

/-- The isomorphism with the canonical embedding in the centre is monoidal. -/
theorem isMonoidal_centerLiftPushIso_hom :
    letI := braidedOfScalars c h
    NatTrans.IsMonoidal (centerLiftPushIso φ σ ψ c hφψ hσ h).hom :=
  letI := braidedOfScalars c h
  { unit := DrinfeldCenter.hom_ext (by
      change ((pushε φ).hom ≫ pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom (pushε ψ).hom) ≫
        (pushPushIso φ ψ hφψ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom = 𝟙 _
      rw [pushε_hom_eq, pushε_hom_eq, pushMap_mono, pushPushIso_hom, mono_comp_mono,
        mono_comp_mono, id_eq_mono]
      exact mono_congr (fun _ => rfl) (fun _ => by simp))
    tensor := fun X Y => DrinfeldCenter.hom_ext (by
      change ((pushμ φ (pushObj ωH ψ.toMonoidHom X) (pushObj ωH ψ.toMonoidHom Y)).hom ≫
          pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom (pushμ ψ X Y).hom) ≫
          (pushPushIso φ ψ hφψ (X ⊗ Y)).hom =
        ((pushPushIso φ ψ hφψ X).hom ⊗ₘ (pushPushIso φ ψ hφψ Y).hom) ≫ 𝟙 _
      rw [pushμ_hom_eq, pushμ_hom_eq, pushMap_mono, pushPushIso_hom, pushPushIso_hom,
        pushPushIso_hom, tensorHom_mono, mono_comp_mono, mono_comp_mono, Category.comp_id]
      exact mono_congr (fun _ => rfl) (fun _ => by simp)) }

end LiftPush

section Toric

/-- The associativity constraint of the toric code is trivial. -/
theorem toricCocycle_assoc_eq_one (a b c : Multiplicative (ZMod 2 × ZMod 2)) :
    (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)).1 a b c = 1 :=
  rfl

/-- The functor from the toric code to the Drinfeld centre of the pointed model of super
vector spaces: the degree `(a, b)` becomes the degree `b`, with the half-braiding that
multiplies the exchange with an object of degree `u` by `(-1) ^ (a * u)`. -/
noncomputable def toricLift : VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) ⥤
    DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
  centerLift (CocycleHom.ofTrivial toricProj toricCocycle_assoc_eq_one) (toricPairing ℂ)

/-- The functor from the toric code to the Drinfeld centre of super vector spaces is
braided. -/
noncomputable instance toricLiftBraided : toricLift.Braided :=
  centerLiftBraided (ωH := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
    (CocycleHom.ofTrivial toricProj toricCocycle_assoc_eq_one) (toricPairing ℂ)
    (toricCocycle ℂ).1.2 (toricCocycle ℂ).2 (fun x y => by
      rw [toricCocycle_braid_eq_ite, toricPairing_apply]
      rfl)

instance toricLift_additive : toricLift.Additive :=
  centerLift_additive _ _

instance toricLift_linear : toricLift.Linear ℂ :=
  centerLift_linear _ _

/-- The functor from the toric code to the Drinfeld centre of super vector spaces is an
equivalence of categories. -/
instance toricLift_isEquivalence : toricLift.IsEquivalence :=
  have : toricLift.Full := centerLift_toric_full (k := ℂ) two_ne_zero toricCocycle_assoc_eq_one
  have : toricLift.EssSurj :=
    centerLift_toric_essSurj (k := ℂ) two_ne_zero toricCocycle_assoc_eq_one
  have : toricLift.Faithful := centerLift_faithful _ _
  { }

/-- The pairing of the diagonal element `(a, a)` with `u` is the braiding scalar
`(-1) ^ (a * u)` of super vector spaces. -/
theorem toricPairing_diag (a u : Multiplicative (ZMod 2)) :
    toricPairing ℂ ((sVecToToric ℂ).toMonoidHom a) u = (sVecCocycle ℂ).1.2 a u := by
  rw [toricPairing_apply, sVecCocycle_braid]
  have h : ∀ x y : ZMod 2, x * y = 0 ↔ ¬ (x = 1 ∧ y = 1) := by decide
  change (if a.toAdd = 1 ∧ u.toAdd = 1 then (-1 : ℂˣ) else 1) = zsign ℂ (a.toAdd * u.toAdd)
  by_cases h1 : a.toAdd = 1 ∧ u.toAdd = 1
  · rw [if_pos h1, h1.1, h1.2, mul_one, zsign_one]
  · rw [if_neg h1, (h _ _).2 h1, zsign_zero]

/-- The diagonal embedding of the model of super vector spaces in the toric code, followed by
the functor to the centre, is the canonical embedding of super vector spaces in their
centre. -/
noncomputable def toricLiftDiagIso :
    pushforward (sVecToToric ℂ).toCocycleHom ⋙ toricLift ≅
      DrinfeldCenter.ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
  centerLiftPushIso (CocycleHom.ofTrivial toricProj toricCocycle_assoc_eq_one) (toricPairing ℂ)
    (sVecToToric ℂ).toCocycleHom (sVecCocycle ℂ).1.2 (fun _ => rfl) toricPairing_diag
    (sVecCocycle ℂ).2

instance isMonoidal_toricLiftDiagIso_hom : NatTrans.IsMonoidal toricLiftDiagIso.hom :=
  isMonoidal_centerLiftPushIso_hom _ _ _ _ _ _ _

end Toric

end VecG

end TensorCat
