import Canon.Lemmas.Checks.PointedMorita.OpenLifts
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.MapsOver

/-!
# Maps to the pointed objects

Let `O` be a simplicial set over pointed finite sets with an initial object over the pointed set
without other points, such as the finite families of open subsets of a space.  Then maps from `O` to
a symmetric monoidal infinity-category are the same as maps to its pointed objects, and this is an
equivalence of infinity-categories.

## Main results

* `InfinityCat.IsPointedObjects.exists_lift_family`: families of maps lift, relative to subfamilies.
* `InfinityCat.IsPointedObjects.isEquivalence_mapsOverMap`
* `InfinityCat.IsPointedObjects.isEquivalence_mapsOverMap_openFam`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed FactorizationHomology

noncomputable section

namespace InfinityCat

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- Families of maps to a symmetric monoidal infinity-category lift to the pointed objects, relative
to subfamilies, if the source has an initial object that goes to the empty tensor product. -/
theorem IsPointedObjects.exists_lift_family (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {O K L : SSet.{u}} {p : O ⟶ NFin.{u}} {o : O _⦋0⦌}
    (ho : IsStronglyInitial o) (hp : p.app _ o = NFin.pt 0) (i : K ⟶ L) [Mono i] (f : O ⊗ K ⟶ V')
    (g : O ⊗ L ⟶ V) (hg : g ≫ q = fst O L ≫ p) (hfg : f ≫ U = O ◁ i ≫ g) :
    ∃ l : O ⊗ L ⟶ V', O ◁ i ≫ l = f ∧ l ≫ U = g := by
  let T := fibre q (NFin.pt 0)
  let b : L ⟶ (T : SSet.{u}) := Subcomplex.lift (lift (SSet.const o) (𝟙 L) ≫ g)
    (range_le_fibre _ _ _ (by rw [Category.assoc, hg, lift_fst_assoc, const_comp, hp]))
  have e : (lift (SSet.const o) (𝟙 K) ≫ f) ≫ U = i ≫ b ≫ T.ι := by
    rw [Category.assoc, hfg, lift_whiskerLeft_assoc, Category.id_comp, Subcomplex.lift_ι,
      comp_lift_assoc, comp_const, Category.comp_id]
  let a : K ⟶ (T.preimage U : SSet.{u}) := Subcomplex.lift (lift (SSet.const o) (𝟙 K) ≫ f) (by
    rintro d _ ⟨x, rfl⟩
    change ((lift (SSet.const o) (𝟙 K) ≫ f) ≫ U).app d x ∈ T.obj d
    rw [e]
    exact (b.app d (i.app d x)).2)
  have := (h.trivialFibrations_fromPreimage hq) i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq a i (T.fromPreimage U) b := ⟨by
    rw [← cancel_mono T.ι, Category.assoc, Category.assoc, Subcomplex.fromPreimage_ι]
    exact e⟩
  have he (M : SSet.{u}) : SSet.yonedaEquiv.symm o ▷ M = snd _ _ ≫ lift (SSet.const o) (𝟙 M) := by
    ext1
    · rw [SSet.yonedaEquiv_symm_zero, whiskerRight_fst, Category.assoc, lift_fst, comp_const,
        comp_const]
    · simp
  have hU := FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge h.2.2.1 h.2.2.2.1
  obtain ⟨l, hl, -, hli⟩ := hU.exists_lift_pushoutProduct (SSet.yonedaEquiv.symm o) i
    (leftAnodyne_pushoutObjObjι' _ ho.leftAnodyne) g (snd _ _ ≫ sq.lift ≫ (T.preimage U).ι) f
    (by
      rw [he, Category.assoc, Category.assoc, Category.assoc, ← Subcomplex.fromPreimage_ι,
        sq.fac_right_assoc, Subcomplex.lift_ι])
    hfg (by rw [he, Category.assoc, whiskerLeft_snd_assoc, sq.fac_left_assoc]; rfl)
  exact ⟨l, hli, hl⟩

/-- Maps over a base whose composites with a map over the base belong to a given set. -/
theorem preimage_mapsOver {B O P P' : SSet.{u}} {p : O ⟶ B} {r : P ⟶ B} {r' : P' ⟶ B} {G : P' ⟶ P}
    (hG : G ≫ r = r') (A : Set (O ⟶ P)) :
    (mapsOver p r A).preimage ((ihom O).map G) = mapsOver p r' {a | a ≫ G ∈ A} := by
  subst hG
  rfl

/-- **Maps to pointed objects**: maps from `O` to the pointed objects of a symmetric monoidal
infinity-category, with a condition on the maps without pointings, form a trivial fibration over the
maps to the infinity-category itself, if `O` has an initial object that goes to the empty tensor
product. -/
theorem IsPointedObjects.trivialFibrations_mapsOverMap (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {O : SSet.{u}} {p : O ⟶ NFin.{u}} {o : O _⦋0⦌}
    (ho : IsStronglyInitial o) (hp : p.app _ o = NFin.pt 0) (A : Set (O ⟶ V)) :
    trivialFibrations (mapsOverMap (𝟙 O) U (Category.id_comp p) h.2.1.1
      (A := {a | a ≫ U ∈ A}) (A' := A) fun a ha => by rwa [Category.id_comp]) := by
  intro K L i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hM : (mapsOver p q A).ι ≫ (ihom O).map q = SSet.const (homVertexEquiv O _ p) := by
    have h' : mapsOver p q A ≤ fibre ((ihom O).map q) (homVertexEquiv O _ p) := inf_le_left
    rw [← Subcomplex.homOfLE_ι h', Category.assoc, fibre_ι_comp, comp_const]
  obtain ⟨l, hl, hlU⟩ := h.exists_lift_family hq ho hp i (uncurry (a ≫ Subcomplex.ι _))
    (uncurry (b ≫ (mapsOver p q A).ι)) (by
      rw [← uncurry_natural_right, Category.assoc, hM, comp_const]
      refine curry_injective ?_
      rw [curry_uncurry]
      ext m t
      apply Functor.functorHom_ext
      intro Y f
      rfl) (by
      rw [← uncurry_natural_right, ← uncurry_natural_left, ← Category.assoc i, ← sq.w]
      rfl)
  have hc : curry l ≫ (ihom O).map U = b ≫ (mapsOver p q A).ι := by
    rw [← curry_natural_right, hlU, curry_uncurry]
  refine ⟨⟨⟨Subcomplex.lift (curry l) ?_, ?_, ?_⟩⟩⟩
  · rw [← preimage_mapsOver h.2.1.1]
    rintro d _ ⟨x, rfl⟩
    change (curry l ≫ (ihom O).map U).app d x ∈ (mapsOver p q A).obj d
    rw [hc]
    exact (b.app d x).2
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, ← curry_natural_left, hl,
      curry_uncurry]
  · rw [← cancel_mono (mapsOver p q A).ι, Category.assoc, mapsOverMap_ι, ← Category.assoc,
      Subcomplex.lift_ι, ihomMap, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp, hc]

/-- Maps over the base of an inner fibration with values in a given set form an infinity-category.
-/
theorem quasicategory_mapsOver {B O P : SSet.{u}} (p : O ⟶ B) (r : P ⟶ B) [InnerFibration r]
    (A : Set (O ⟶ P)) : Quasicategory (mapsOver p r A : SSet.{u}) :=
  have : Quasicategory (fibre ((ihom O).map r) (homVertexEquiv O B p) : SSet.{u}) :=
    quasicategory_fibre _ _
  quasicategory_inf_fullSubcomplex _ _

/-- **Maps to pointed objects are maps to the infinity-category**, if the source has an initial
object that goes to the empty tensor product. -/
theorem IsPointedObjects.isEquivalence_mapsOverMap (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {O : SSet.{u}} {p : O ⟶ NFin.{u}} {o : O _⦋0⦌}
    (ho : IsStronglyInitial o) (hp : p.app _ o = NFin.pt 0) (A : Set (O ⟶ V)) :
    IsEquivalence (mapsOverMap (𝟙 O) U (Category.id_comp p) h.2.1.1
      (A := {a | a ≫ U ∈ A}) (A' := A) fun a ha => by rwa [Category.id_comp]) := by
  have := hq.isCoCartesianFibration.1
  have := h.1.isCoCartesianFibration.1
  have := quasicategory_mapsOver p q A
  have := quasicategory_mapsOver p q' {a | a ≫ U ∈ A}
  exact isEquivalence_of_trivialFibration _ fun n =>
    h.trivialFibrations_mapsOverMap hq ho hp A _ (MorphismProperty.monomorphisms.infer_property _)

/-- Maps from the families of open subsets of a space to the pointed objects are maps to the
infinity-category itself. -/
theorem IsPointedObjects.isEquivalence_mapsOverMap_openFam (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) (X : Type u) [TopologicalSpace X]
    (A : Set (nerve (OpenFam X) ⟶ V)) :
    IsEquivalence (mapsOverMap (𝟙 _) U (Category.id_comp (OpenFam.proj X)) h.2.1.1
      (A := {a | a ≫ U ∈ A}) (A' := A) fun a ha => by rwa [Category.id_comp]) :=
  h.isEquivalence_mapsOverMap hq (o := nerveEquiv.symm ⟨0, Fin.elim0⟩)
    (fun m σ hσ => nerve_boundary_extension_of_isInitial (openFamInitial X) m σ hσ) rfl A

end InfinityCat
