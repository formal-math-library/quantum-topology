/-
Degrees that act trivially by conjugation on all images.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.TopologicalTheories.Fusion.CentreNormalForm
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.TensorGalois

/-!
# Invisible degrees

A degree is invisible for a central homomorphism into `2Vect_G^ω` when conjugation at its point
fixes every 2-morphism between images of 1-morphisms. A degree that fixes a point seeing all
2-morphisms is invisible, the half-braidings of images do not permute summands at an invisible
degree, and so an invisible degree commutes with every degree of an image.

## Main results

* `FarTopology.Fusion.Detection.isInvisible_of_conj_point`: the criterion.
* `FarTopology.Fusion.Detection.IsInvisible.perm_eq`, `IsInvisible.commute_deg`.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))

/-- The degree `x` is invisible: conjugation at its point fixes all 2-morphisms between images. -/
def IsInvisible (x : G) : Prop :=
  ∀ ⦃b b' : Z⦄ ⦃f f' : b ⟶ b'⦄ (θ : K.map f ⟶ K.map f'),
    Related (K.cell f) (K.cell f') (point x) θ θ

section Criterion

variable {K} [∀ a b : Z, Preadditive (a ⟶ b)] [Fintype G]

/-- **A degree fixing a point that sees all 2-morphisms is invisible.** -/
theorem isInvisible_of_conj_point (P : UnitPoint K)
    (hsurj : ∀ ⦃b b' : Z⦄ (f f' : b ⟶ b'),
      Function.Surjective fun φ : f ⟶ P.extension f' => K.map₂ φ ≫ P.extensionPoint f')
    {x : G} (hx : conj ((K.lift _ _).obj P.a) ((K.lift _ _).obj (𝟙 _)) x P.r = P.r) :
    IsInvisible K x := by
  intro b b' f f' θ
  have hγ : K.map₂ (P.γ x) ≫ P.r = P.r :=
    (unique (F := (K.lift _ _).obj P.a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
      (related_conj (F := (K.lift _ _).obj P.a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
        x P.r) (P.related_r x)).symm.trans hx
  have hat : K.map₂ (twist₂ MZ (P.γ x) b') ≫ P.pointAt b' = P.pointAt b' := by
    rw [UnitPoint.pointAt, ← transport_map₂, ← Category.assoc, ← transport_comp, hγ]
  have h := P.related_pointAt x b'
  rw [hat] at h
  have hext : Related (K.cell (P.extension f')) (K.cell f') (point x) (P.extensionPoint f')
      (P.extensionPoint f') :=
    (related_mapLeft K f' h).comp (Related.of_compatible (K.cell_map₂ (ρ_ f').hom) (point x))
  obtain ⟨φ, rfl⟩ := hsurj f f' θ
  exact (Related.of_compatible (K.cell_map₂ φ) (point x)).comp hext

end Criterion

variable {K} {x : G}

/-- The unit cell at a point only relabels. -/
theorem scalesBy_idCell {a : GradedTwoVect k G} (h : TwoHalfBraiding (monoidal ω hω) a)
    (y : GradedTwoVect k G) :
    ScalesBy (idCell (S := tensorAssociator k G) (TwistedCentre.appHom h) y).hom fun _ => 1 := by
  have : IsPlain (idCell (S := tensorAssociator k G) (TwistedCentre.appHom h) y).hom := by
    unfold idCell
    infer_instance
  exact ScalesBy.of_isPlain _

/-- **An invisible degree does not move summands of images.** -/
theorem IsInvisible.perm_eq (hx : IsInvisible K x) (d : Z) (i : (K.obj d).ι) :
    TwistedCentre.perm (K.halfBraiding d) x i = i := by
  by_contra hne
  let w : (K.obj d).ι → k := fun j => if j = i then 1 else 0
  let p : (𝟙 (K.obj d) : K.obj d ⟶ K.obj d) ⟶ 𝟙 (K.obj d) :=
    monoHom (Equiv.refl _) w (fun _ => rfl) (fun _ => rfl)
  have hp : ScalesBy p w := ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  let P : GradedTwoVect k G := point x
  have hl : LegsComm (idCell (S := tensorAssociator k G) (TwistedCentre.appHom
      (K.halfBraiding d)) P)
      (idCell (S := tensorAssociator k G) (TwistedCentre.appHom (K.halfBraiding d)) P)
      (tensor₂ p (𝟙 (𝟙 P))) (tensor₂ (𝟙 (𝟙 P)) p) := by
    have h := ((Related.of_compatible (CellCompatible.symm (K.cell_id d)) P).comp
      (hx ((K.mapId d).hom ≫ p ≫ (K.mapId d).inv))).comp
      (Related.of_compatible (K.cell_id d) P)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  unfold LegsComm at hl
  have hA := (((hp.tensor₂ (ScalesBy.of_isPlain (𝟙 (𝟙 P)))).whiskerRight
    (TwistedCentre.appHom (K.halfBraiding d) P)).comp (scalesBy_idCell (K.halfBraiding d) P))
  have hB := (scalesBy_idCell (K.halfBraiding d) P).comp
    (((ScalesBy.of_isPlain (𝟙 (𝟙 P))).tensor₂ hp).whiskerLeft
      (TwistedCentre.appHom (K.halfBraiding d) P)
      (TwistedCentre.moves_app (K.halfBraiding d) P rfl))
  rw [hl] at hA
  have h := ScalesBy.weight_eq hA hB
    (Meet.mk (i, ()) ((TwistedCentre.appEquiv (K.halfBraiding d) P).symm (i, ()))
      (TwistedCentre.src_appEquiv_symm (K.halfBraiding d) P (i, ())).symm)
    (by change (w i * 1) * 1 ≠ 0; simp [w])
  change (w i * 1) * 1 = 1 * (1 * w (TwistedCentre.perm (K.halfBraiding d) x i)) at h
  simp [w, hne] at h

/-- **An invisible degree commutes with the degrees of images.** -/
theorem IsInvisible.commute_deg (hx : IsInvisible K x) (d : Z) (i : (K.obj d).ι) :
    Commute x ((K.obj d).deg i) := by
  have h := TwistedCentre.deg_perm (K.halfBraiding d) x i
  rwa [hx.perm_eq] at h

/-- **An invisible degree is central when every degree is that of an image.** -/
theorem IsInvisible.mem_center (hx : IsInvisible K x)
    (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g) (g : G) :
    Commute x g := by
  obtain ⟨d, i, rfl⟩ := hcov g
  exact hx.commute_deg d i

end FarTopology.Fusion.Detection

end
