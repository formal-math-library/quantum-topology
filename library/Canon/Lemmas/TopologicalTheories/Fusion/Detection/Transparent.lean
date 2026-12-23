/-
Trivialised double half-braidings of an image in an invisible degree.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Mirror

/-!
# An image that is transparent

Let an image have one summand, in an invisible degree, and let its function `C` times the mirror
be a coboundary `φ g * φ g' / φ (g * g')`.  Then the double half-braidings with all images are
trivialised by weights divided by `φ`, compatibly with the centre.

## Main definitions

* `FarTopology.Fusion.Detection.trivialise`: the trivialisations.

## Main results

* `FarTopology.Fusion.Detection.cellCompatible_trivialise`: they are 2-morphisms of the centre.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)} {x : G} (hx : IsInvisible K x)
  {y : Z} {i₀ : (K.obj y).ι} (huniq : ∀ l, l = i₀) (hdeg : (K.obj y).deg i₀ = x)

/-- A composite half-braiding of two images moves both summands by the degree passed. -/
theorem moves_pair (a b : Z) (X : GradedTwoVect k G) :
    Moves (tensorFamily (TwistedCentre.appHom (K.halfBraiding a))
        (TwistedCentre.appHom (K.halfBraiding b)) X) fun p =>
      (p.2, (TwistedCentre.perm (K.halfBraiding a) (X.deg p.2) p.1.1,
        TwistedCentre.perm (K.halfBraiding b) (X.deg p.2) p.1.2)) :=
  (moves_assocApp (K.obj a) (K.obj b) X rfl).comp
    (((moves_id (K.obj a)).tensorHom (moves_appHom (K.halfBraiding b) X) rfl).comp
      ((moves_assocInvApp (K.obj a) X (K.obj b) rfl).comp
        (((moves_appHom (K.halfBraiding a) X).tensorHom (moves_id (K.obj b)) rfl).comp
          (moves_assocApp X (K.obj a) (K.obj b) rfl))))

variable (K y) in
/-- The double half-braiding of the image of `y` with that of `d`. -/
abbrev doubleHom (d : Z) :
    (tensorAssociator k G).tensorObj (K.obj y) (K.obj d) ⟶
      (tensorAssociator k G).tensorObj (K.obj y) (K.obj d) :=
  TwistedCentre.appHom (K.halfBraiding y) (K.obj d) ≫
    TwistedCentre.appHom (K.halfBraiding d) (K.obj y)

variable (K y) in
/-- The double half-braiding has one basis vector from each pair of summands. -/
theorem bijective_doubleHom (d : Z) : Function.Bijective (doubleHom K y d).src :=
  bijective_src_comp (TwistedCentre.bijective_app _ _).1 (TwistedCentre.bijective_app _ _).1

include hx huniq hdeg in
/-- The double half-braiding moves no summand. -/
theorem moves_doubleHom (d : Z) : Moves (doubleHom K y d) fun p => p := by
  intro b
  refine ((moves_appHom (K.halfBraiding y) _).comp (moves_appHom (K.halfBraiding d) _) b).trans
    (Prod.ext (huniq _ |>.trans (huniq _).symm) ?_)
  change TwistedCentre.perm (K.halfBraiding d) ((K.obj y).deg _) _ = _
  rw [huniq (TwistedCentre.perm _ _ _), hdeg, hx.perm_eq]

variable
  (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
    ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
  (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)
  {φ : G → k} (hφ₀ : ∀ g, φ g ≠ 0)

/-- The scalar of a trivialisation at a pair of summands. -/
def trivialScalar (φ : G → k) (d : Z)
    (p : ((tensorAssociator k G).tensorObj (K.obj y) (K.obj d)).ι) : k :=
  weight hx hdom hcov d p.2 * TwistedCentre.summandScalar (K.halfBraiding y) (K.obj d) p.1 p.2 *
    TwistedCentre.summandScalar (K.halfBraiding d) (K.obj y) p.2 p.1 / φ ((K.obj d).deg p.2)

include hφ₀ in
/-- The scalar of a trivialisation does not vanish. -/
theorem trivialScalar_ne_zero (d : Z)
    (p : ((tensorAssociator k G).tensorObj (K.obj y) (K.obj d)).ι) :
    trivialScalar hx hdom hcov φ d p ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (weight_ne_zero hx hdom hcov d p.2)
    (TwistedCentre.summandScalar_ne_zero _ _ _ _)) (TwistedCentre.summandScalar_ne_zero _ _ _ _))
    (hφ₀ _)

/-- **The trivialisation of a double half-braiding.** -/
def trivialise (d : Z) :
    doubleHom K y d ≅ 𝟙 ((tensorAssociator k G).tensorObj (K.obj y) (K.obj d)) :=
  monoIso (g := 𝟙 ((tensorAssociator k G).tensorObj (K.obj y) (K.obj d)))
    (Equiv.ofBijective _ (bijective_doubleHom K y d))
    (fun b => Units.mk0 _ (trivialScalar_ne_zero hx hdom hcov hφ₀ d ((doubleHom K y d).src b)))
    (fun _ => rfl) fun b => (moves_doubleHom hx huniq hdeg d b).symm

/-- A trivialisation scales by its scalar. -/
theorem scalesBy_trivialise (d : Z) :
    ScalesBy (trivialise hx huniq hdeg hdom hcov hφ₀ d).hom
      (trivialScalar hx hdom hcov φ d) :=
  ⟨Equiv.ofBijective _ (bijective_doubleHom K y d), fun _ => rfl,
    fun b => (moves_doubleHom hx huniq hdeg d b).symm, rfl⟩

/-- An identity cell only relabels. -/
theorem scalesBy_idCell' {A : GradedTwoVect k G} (h : BraidFamily (tensorAssociator k G) A)
    (X : GradedTwoVect k G) : ScalesBy (idCell h X).hom fun _ => (1 : k) := by
  have : IsPlain (idCell h X).hom := by
    unfold idCell
    infer_instance
  exact ScalesBy.of_isPlain _

variable (hφ : ∀ g g', TwistedCentre.coeff (K.halfBraiding y) g g' i₀ *
  mirror hx hdom hcov g g' * φ (g * g') = φ g * φ g')

include hφ in
/-- **The trivialisations are 2-morphisms of the centre.** -/
theorem cellCompatible_trivialise (d : Z) : CellCompatible
    (compCell
      (braidingCell (S := tensorAssociator k G) (h := TwistedCentre.appHom (K.halfBraiding y))
        (fun g => TwistedCentre.appSquare (K.halfBraiding y) g)
        (TwistedCentre.appMon (K.halfBraiding y)) (TwistedCentre.appHom (K.halfBraiding d)))
      (braidingCell (S := tensorAssociator k G) (h := TwistedCentre.appHom (K.halfBraiding d))
        (fun g => TwistedCentre.appSquare (K.halfBraiding d) g)
        (TwistedCentre.appMon (K.halfBraiding d)) (TwistedCentre.appHom (K.halfBraiding y))))
    (idCell (tensorFamily (TwistedCentre.appHom (K.halfBraiding y))
      (TwistedCentre.appHom (K.halfBraiding d))))
    (trivialise hx huniq hdeg hdom hcov hφ₀ d).hom := by
  intro X
  have ht := scalesBy_trivialise hx huniq hdeg hdom hcov hφ₀ d
  have h1 := ScalesBy.of_isPlain (k := k) (𝟙 (𝟙 X))
  have hr := ht.tensor₂ h1
  have hl := h1.tensor₂ ht
  simp only [compCell, HigherFusion.rightComp_eq, HigherFusion.leftComp_eq, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorHomIso_inv]
  apply ScalesBy.eq
  case hg => repeat' first
    | exact Function.injective_id
    | exact (TwistedCentre.bijective_app _ _).1.1
    | apply TwistedCentre.injective_src_tensor
    | apply injective_src_comp
  repeat' with_reducible first
    | exact scalesBy_idCell' _ _
    | exact scalesBy_braidingCell _ _ _
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  any_goals exact hr
  any_goals exact hl
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  any_goals exact moves_appHom _ _
  any_goals exact moves_pair y d X
  all_goals first | exact rfl | skip
  rintro ⟨⟨j, i⟩, z⟩
  obtain rfl := huniq j
  simp only [one_mul, mul_one]
  change trivialScalar hx hdom hcov φ d (j, i) =
    TwistedCentre.coeff (K.halfBraiding d) (X.deg z)
          ((K.obj y).deg (TwistedCentre.perm (K.halfBraiding y) (X.deg z)
            (TwistedCentre.perm (K.halfBraiding y) ((K.obj d).deg i) j))) i /
        TwistedCentre.coeff (K.halfBraiding d)
          ((K.obj y).deg (TwistedCentre.perm (K.halfBraiding y) ((K.obj d).deg i) j)) (X.deg z) i *
        (TwistedCentre.summandScalar (K.halfBraiding d) (K.obj y) i
            (TwistedCentre.perm (K.halfBraiding y) ((K.obj d).deg i) j) /
          TwistedCentre.summandScalar (K.halfBraiding d) (K.obj y)
            (TwistedCentre.perm (K.halfBraiding d) (X.deg z) i)
            (TwistedCentre.perm (K.halfBraiding y) (X.deg z)
              (TwistedCentre.perm (K.halfBraiding y) ((K.obj d).deg i) j))) *
        (TwistedCentre.summandScalar (K.halfBraiding d) X
            (TwistedCentre.perm (K.halfBraiding d)
              ((K.obj y).deg (TwistedCentre.perm (K.halfBraiding y) ((K.obj d).deg i) j)) i) z /
          TwistedCentre.summandScalar (K.halfBraiding d) X i z) *
      (TwistedCentre.coeff (K.halfBraiding y) (X.deg z)
            ((K.obj d).deg (TwistedCentre.perm (K.halfBraiding d) (X.deg z) i)) j /
          TwistedCentre.coeff (K.halfBraiding y) ((K.obj d).deg i) (X.deg z) j *
          (TwistedCentre.summandScalar (K.halfBraiding y) (K.obj d) j i /
            TwistedCentre.summandScalar (K.halfBraiding y) (K.obj d)
              (TwistedCentre.perm (K.halfBraiding y) (X.deg z) j)
              (TwistedCentre.perm (K.halfBraiding d) (X.deg z) i)) *
        (TwistedCentre.summandScalar (K.halfBraiding y) X
            (TwistedCentre.perm (K.halfBraiding y) ((K.obj d).deg i) j) z /
          TwistedCentre.summandScalar (K.halfBraiding y) X j z)) *
      trivialScalar hx hdom hcov φ d
        (TwistedCentre.perm (K.halfBraiding y) (X.deg z) j,
          TwistedCentre.perm (K.halfBraiding d) (X.deg z) i)
  have hy : ∀ g, TwistedCentre.perm (K.halfBraiding y) g j = j := fun g => huniq _
  simp only [hy, hdeg, hx.perm_eq, TwistedCentre.deg_perm', trivialScalar]
  have hm := coeff_div_coeff hx hdom hcov d i (X.deg z)
  have hc₁ := hφ (X.deg z) ((X.deg z)⁻¹ * (K.obj d).deg i * X.deg z)
  have hc₂ := hφ ((K.obj d).deg i) (X.deg z)
  rw [mul_assoc ((X.deg z)⁻¹), mul_inv_cancel_left, ← mul_assoc ((X.deg z)⁻¹)] at hc₁
  have := TwistedCentre.summandScalar_ne_zero (K.halfBraiding d) X i z
  have := TwistedCentre.summandScalar_ne_zero (K.halfBraiding y) X j z
  have := TwistedCentre.summandScalar_ne_zero (K.halfBraiding d) (K.obj y)
    (TwistedCentre.perm (K.halfBraiding d) (X.deg z) i) j
  have := TwistedCentre.summandScalar_ne_zero (K.halfBraiding y) (K.obj d) j
    (TwistedCentre.perm (K.halfBraiding d) (X.deg z) i)
  have := TwistedCentre.coeff_ne_zero' (K.halfBraiding d) x (X.deg z) i
  have := TwistedCentre.coeff_ne_zero' (K.halfBraiding d) (X.deg z) x i
  have := TwistedCentre.coeff_ne_zero' (K.halfBraiding y) ((K.obj d).deg i) (X.deg z) j
  have := mirror_ne_zero hx hdom hcov (X.deg z) ((X.deg z)⁻¹ * (K.obj d).deg i * X.deg z)
  have := mirror_ne_zero hx hdom hcov ((K.obj d).deg i) (X.deg z)
  have := weight_ne_zero hx hdom hcov d i
  have := hφ₀ ((K.obj d).deg i)
  have := hφ₀ ((X.deg z)⁻¹ * (K.obj d).deg i * X.deg z)
  have := hφ₀ ((K.obj d).deg i * X.deg z)
  have := hφ₀ (X.deg z)
  field_simp at hm ⊢
  grind

end FarTopology.Fusion.Detection

end
