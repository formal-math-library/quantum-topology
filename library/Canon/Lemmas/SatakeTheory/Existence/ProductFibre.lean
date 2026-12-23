import Canon.Lemmas.InfinityCat.Descent.TransportComposite
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.SatakeTheory.Existence.MemberMaps

/-!
# Fibres that are products by transport

Let transports along some morphisms out of one object identify its fibre with the product of the
fibres at their ends.  Then objects at the ends are the ends of coCartesian arrows out of one
object, and a morphism to an object is a family of morphisms to the ends of coCartesian arrows out
of it.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10 and Remark 2.1.2.18.

## Main definitions and results

* `SatakeTheory.HasProductFibre q f`: transports along the `f i` identify the fibre with a product.
* `SatakeTheory.HasProductFibre.existsUnique`: morphisms to an object.
* `SatakeTheory.HasProductFibre.exists_tuple`: families of objects.
-/

universe v u

open CategoryTheory Functor SSet Simplicial InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type u} [Category.{v} O] {M : SSet.{max u v}} (q : M ⟶ nerve O) [InnerFibration q]
  {X : O} {I : Type*} {Y : I → O} (f : ∀ i, X ⟶ Y i)

/-- Transports along the `f i` identify the fibre over `X`, up to homotopy, with the product of
those over the `Y i`. -/
def HasProductFibre : Prop :=
  ∃ t : ∀ i, Transport q (f i), (Functor.pi' fun i => HoCat.functor (t i).functor).IsEquivalence

variable {q f}

/-- The condition for fibres that are given up to equivalence. -/
theorem HasProductFibre.of_model (hq : IsCoCartesianFibration q) {V : SSet.{max u v}}
    {V' : I → SSet.{max u v}} {j : V ⟶ (fibreQCat q X).obj} (hj : IsEquivalence j)
    {j' : ∀ i, V' i ⟶ (fibreQCat q (Y i)).obj} (hj' : ∀ i, IsEquivalence (j' i))
    {G : ∀ i, V ⟶ V' i}
    (hG : (Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (G i))).IsEquivalence)
    (h : ∀ i (t : Transport q (f i)),
      AreNaturallyEquivalent (j ≫ t.functor.hom) (G i ≫ j' i)) : HasProductFibre q f := by
  let t : ∀ i, Transport q (f i) := fun i => (Transport.exists_transport hq (f i)).some
  refine ⟨t, ?_⟩
  let E := mapHomotopyCategory ((truncation 2).map j)
  let E' := fun i => mapHomotopyCategory ((truncation 2).map (j' i))
  have : E.IsEquivalence := isEquivalence_hoFunctor_map hj
  have : ∀ i, (E' i).IsEquivalence := fun i => isEquivalence_hoFunctor_map (hj' i)
  obtain ⟨_, _, -⟩ := id hj
  have : ∀ i, Quasicategory (fibreQCat q (Y i)).obj := fun i => (fibreQCat q (Y i)).property
  have e : ∀ i, Nonempty (mapHomotopyCategory ((truncation 2).map (G i)) ⋙ E' i ≅
      E ⋙ HoCat.functor (t i).functor) := fun i => by
    obtain ⟨e⟩ := (h i (t i)).nonempty_iso_hoFunctor
    rw [hoFunctor.map_comp, hoFunctor.map_comp] at e
    exact ⟨e.symm⟩
  let e' : (Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (G i))) ⋙ Functor.pi E' ≅
      E ⋙ Functor.pi' fun i => HoCat.functor (t i).functor := NatIso.pi' fun i => (e i).some
  have := Functor.isEquivalence_of_iso e'
  exact Functor.isEquivalence_of_comp_left E _

/-- **A morphism to an object is a family of morphisms** to the ends of coCartesian arrows out of
it. -/
theorem HasProductFibre.existsUnique (h : HasProductFibre q f)
    {D T : ((truncation 2).obj M).HomotopyCategory} {R : O} {g : R ⟶ X}
    {Z : ((truncation 2).obj M).HomotopyCategory} {c : D ⟶ Z}
    (hc : (indexFunctor q).IsStronglyCocartesian g c) (hT : (indexFunctor q).obj T = X)
    {M' : I → ((truncation 2).obj M).HomotopyCategory} {m : ∀ i, T ⟶ M' i}
    (hm : ∀ i, (indexFunctor q).IsStronglyCocartesian (f i) (m i)) (φ : ∀ i, D ⟶ M' i)
    (hφ : ∀ i, (indexFunctor q).IsHomLift (g ≫ f i) (φ i)) :
    ∃! θ : D ⟶ T, (indexFunctor q).IsHomLift g θ ∧ ∀ i, θ ≫ m i = φ i := by
  obtain ⟨t, ht⟩ := h
  refine existsUnique_members hc (fun i => (hm i).toIsHomLift) (fun φ hφ => ?_) φ hφ
  exact existsUnique_vertical (isFibreModel_fibreHo (p := q) X)
    (fun i => isFibreModel_fibreHo (p := q) (Y i))
    (G := fun i => HoCat.functor (t i).functor) (τ := fun i => (t i).arrowAt)
    (fun x y => (Functor.FullyFaithful.ofFullyFaithful
      (Functor.pi' fun i => HoCat.functor (t i).functor)).map_bijective x y)
    (fun i => (t i).isStronglyCocartesian_arrowAt) (fun i _ _ n => (t i).map_comp_arrowAt n) hT hm
    (IsHomLift.codomain_eq (indexFunctor q) g c) φ hφ

/-- **Objects at the ends** are the ends of coCartesian arrows out of one object. -/
theorem HasProductFibre.exists_tuple (h : HasProductFibre q f)
    (A : I → ((truncation 2).obj M).HomotopyCategory) (hA : ∀ i, (indexFunctor q).obj (A i) = Y i) :
    ∃ (Z : ((truncation 2).obj M).HomotopyCategory) (a : ∀ i, Z ⟶ A i),
      (indexFunctor q).obj Z = X ∧ ∀ i, (indexFunctor q).IsStronglyCocartesian (f i) (a i) := by
  obtain ⟨t, ht⟩ := h
  choose b hb using fun i => (isFibreModel_fibreHo (p := q) (Y i)).exists_obj_eq (A i) (hA i)
  obtain rfl : (fun i => (fibreHo q (Y i)).obj (b i)) = A := funext fun i => (hb i).symm
  let F := Functor.pi' fun i => HoCat.functor (t i).functor
  let z := F.objPreimage b
  let e : ∀ i, (HoCat.functor (t i).functor).obj z ≅ b i := fun i =>
    Pi.isoApp (F.objObjPreimageIso b) i
  refine ⟨(fibreHo q X).obj z, fun i => (t i).arrowAt z ≫ (fibreHo q (Y i)).map (e i).hom, ?_,
    fun i => ?_⟩
  · have := (isFibreModel_fibreHo (p := q) X).isHomLift (𝟙 z)
    exact IsHomLift.domain_eq (indexFunctor q) (𝟙 X) ((fibreHo q X).map (𝟙 z))
  · have := (t i).isStronglyCocartesian_arrowAt z
    have : (indexFunctor q).IsHomLift (𝟙 (Y i)) ((fibreHo q (Y i)).mapIso (e i)).hom :=
      (isFibreModel_fibreHo (p := q) (Y i)).isHomLift (e i).hom
    have := IsStronglyCocartesian.of_iso (indexFunctor q) (𝟙 (Y i))
      ((fibreHo q (Y i)).mapIso (e i))
    have := IsStronglyCocartesian.comp (p := indexFunctor q) (f := f i) (g := 𝟙 (Y i))
      (φ := (t i).arrowAt z) (ψ := ((fibreHo q (Y i)).mapIso (e i)).hom)
    rwa [Category.comp_id] at this

end SatakeTheory

end
