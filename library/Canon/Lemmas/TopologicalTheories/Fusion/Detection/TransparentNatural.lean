/-
Naturality of the trivialised double half-braidings of a transparent image.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.ImageCell

/-!
# The trivialisations are natural

The trivialisations of the double half-braidings of an image with one summand in an invisible
degree commute with the cells of all 1-morphisms of the source.

## Main results

* `FarTopology.Fusion.Detection.trivialise_natural`.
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
  (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
    ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
  (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)
  {φ : G → k} (hφ₀ : ∀ g, φ g ≠ 0)

variable (K y) in
/-- The bases of the two sides of a trivialisation. -/
def doubleEquiv (d : Z) : (doubleHom K y d).basis ≃
    GradedTwoVect.Hom.basis (𝟙 ((tensorAssociator k G).tensorObj (K.obj y) (K.obj d))) :=
  Equiv.ofBijective _ (bijective_doubleHom K y d)

include hx huniq hdeg in
/-- A trivialisation as a monomial matrix. -/
theorem trivialise_hom (d : Z) :
    (trivialise hx huniq hdeg hdom hcov hφ₀ d).hom =
      monoHom (f := doubleHom K y d)
        (g := 𝟙 ((tensorAssociator k G).tensorObj (K.obj y) (K.obj d)))
        (doubleEquiv K y d)
        (fun b => trivialScalar hx hdom hcov φ d ((doubleHom K y d).src b))
        (fun _ => rfl) (fun b => (moves_doubleHom hx huniq hdeg d b).symm) :=
  rfl

include hx huniq hdeg hdom hcov hφ₀ in
/-- **The trivialisations are natural.** -/
theorem trivialise_natural {d d' : Z} (f : d ⟶ d') :
    (pasteNat (TwistedCentre.appSquare (K.halfBraiding y) (K.map f))
          (K.cell f (K.obj y))).hom ≫
        (trivialise hx huniq hdeg hdom hcov hφ₀ d).hom ▷
          (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f) ≫ (λ_ _).hom =
      (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f) ◁
          (trivialise hx huniq hdeg hdom hcov hφ₀ d').hom ≫ (ρ_ _).hom := by
  obtain ⟨hs, ht, hc⟩ := cell_hom_eq hx huniq hdeg f
  let c : (tensorAssociator k G).tensorHom (K.map f) (𝟙 (K.obj y)) ≫
        TwistedCentre.appHom (K.halfBraiding d') (K.obj y) ≅
      TwistedCentre.appHom (K.halfBraiding d) (K.obj y) ≫
        (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f) := K.cell f (K.obj y)
  have hc' : c.hom = _ := hc
  suffices
      (pasteNat (TwistedCentre.appSquare (K.halfBraiding y) (K.map f)) c).hom ≫
          (trivialise hx huniq hdeg hdom hcov hφ₀ d).hom ▷
            (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f) ≫ (λ_ _).hom =
        (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f) ◁
            (trivialise hx huniq hdeg hdom hcov hφ₀ d').hom ≫ (ρ_ _).hom from this
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    trivialise_hom, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
    whiskerLeft_monoHom, hc', TwistedCentre.squares_eq, monoHom_whiskerRight, monoHom_comp]
  erw [monoHom_whiskerRight, whiskerLeft_monoHom, monoHom_comp, monoHom_comp, monoHom_comp]
  refine monoHom_congr (fun p => ?_) fun p => ?_
  · exact Prod.ext (huniq _).symm rfl
  · obtain ⟨⟨⟨i, b⟩, v⟩, hv⟩ := p
    obtain rfl := huniq i
    simp only [TwistedCentre.squareScalar_eq, mul_one, one_mul, inv_one, Units.val_one]
    change TwistedCentre.summandScalar (K.halfBraiding y) (K.obj d') i ((K.map f).tgt b) /
          TwistedCentre.summandScalar (K.halfBraiding y) (K.obj d) i ((K.map f).src b) *
        (cellScalar hx f b * (TwistedCentre.summandScalar (K.halfBraiding d') (K.obj y)
            ((K.map f).tgt b) i /
          TwistedCentre.summandScalar (K.halfBraiding d) (K.obj y) ((K.map f).src b) i)) *
      trivialScalar hx hdom hcov φ d ((TwistedCentre.appHom (K.halfBraiding y) (K.obj d)).src
        ((TwistedCentre.appEquiv (K.halfBraiding y) (K.obj d)).symm (i, (K.map f).src b))) =
      trivialScalar hx hdom hcov φ d' ((doubleHom K y d').src v)
    rw [TwistedCentre.src_appEquiv_symm, show (doubleHom K y d').src v = (i, (K.map f).tgt b) from
      hv.symm.trans (Prod.ext rfl rfl)]
    simp only [trivialScalar, (K.map f).deg_tgt, ← cellScalar_mul_weight hx hdom hcov f b]
    have := TwistedCentre.summandScalar_ne_zero (K.halfBraiding y) (K.obj d) i ((K.map f).src b)
    have := TwistedCentre.summandScalar_ne_zero (K.halfBraiding d) (K.obj y) ((K.map f).src b) i
    field_simp



end FarTopology.Fusion.Detection

end
