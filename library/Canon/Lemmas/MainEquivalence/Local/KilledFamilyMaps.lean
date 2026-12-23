import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Strata.FamilyMaps

/-!
# Maps in the fibres of a family, and maps of families

Two maps in a fibre with the same transport have images with the same transport under a map of
families.  A full subfamily has the maps of the whole family.  So a map that comes from another
family after an inclusion comes from it before.

## Main definitions and results

* `SatakeTheory.fibreFunctor_map_eq`: maps with the same transport.
* `SatakeTheory.hoFiber`: the fibres of a family, and of its homotopy category.
* `SatakeTheory.fibreTransport_inv_map_eq`: transports of maps between objects over the base.
* `SatakeTheory.full_faithful_map_fullSubfamily`: full subfamilies.
* `SatakeTheory.exists_map_comp_eq_of_comp_iso`: maps that come from another category.
-/

universe u

open CategoryTheory Limits SSet InfinityCat Simplicial

noncomputable section

namespace SatakeTheory

/-- **A full subfamily** has the same maps in its fibres. -/
theorem full_faithful_map_fullSubfamily {A S : SSet.{u}} {q : A ⟶ S} [InnerFibration q]
    (P : Set (A _⦋0⦌)) (s : S _⦋0⦌)
    (hC : IsStableCategory (fibre ((InfinityCat.fullSubcomplex A P).ι ≫ q) s : SSet.{u}))
    (hD : IsStableCategory (fibre q s : SSet.{u})) :
    (StableHomotopy.map hC hD (fibreMap (InfinityCat.fullSubcomplex A P).ι rfl s)).Full ∧
      (StableHomotopy.map hC hD (fibreMap (InfinityCat.fullSubcomplex A P).ι rfl s)).Faithful := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨θ, hθ, h⟩ := exists_isIso_fibre_fullSubfamily q P s
  have e : fibreMap (q := q) (InfinityCat.fullSubcomplex A P).ι rfl s =
      θ ≫ (InfinityCat.fullSubcomplex _ _).ι :=
    (cancel_mono (fibre q s).ι).1 ((Subcomplex.lift_ι _ _).trans
      (h.symm.trans (Category.assoc _ _ _).symm))
  obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι (C := (fibre q s : SSet.{u}))
    {x | x.1 ∈ P}
  have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso_map θ)
  rw [e, StableHomotopy.map, Functor.map_comp]
  exact ⟨Functor.Full.comp (hoFunctor.map θ).toFunctor (hoFunctor.map _).toFunctor,
    Functor.Faithful.comp (hoFunctor.map θ).toFunctor (hoFunctor.map _).toFunctor⟩

/-- A full subfamily has no new relations between maps in its fibres. -/
theorem faithful_map_fullSubfamily {A S : SSet.{u}} {q : A ⟶ S} [InnerFibration q]
    (P : Set (A _⦋0⦌)) (s : S _⦋0⦌)
    (hC : IsStableCategory (fibre ((InfinityCat.fullSubcomplex A P).ι ≫ q) s : SSet.{u}))
    (hD : IsStableCategory (fibre q s : SSet.{u})) :
    (StableHomotopy.map hC hD (fibreMap (InfinityCat.fullSubcomplex A P).ι rfl s)).Faithful :=
  (full_faithful_map_fullSubfamily P s hC hD).2

/-- Let `F ⋙ G` be `Q ⋙ I` with `F` full and `I` faithful.  If all maps that `T` kills come along
`G` from maps through `F t`, then a map that `I ⋙ T` kills comes along `Q` from one through `t`. -/
theorem exists_map_comp_eq_of_comp_iso {A B C D E : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [Category* E] [HasZeroMorphisms E] {Q : A ⥤ B} {I : B ⥤ D}
    [I.Faithful] {F : A ⥤ C} [F.Full] {G : C ⥤ D} (ε : Q ⋙ I ≅ F ⋙ G) {T : D ⥤ E} {x y z : A}
    {t : x ⟶ z} (h : ∀ φ : G.obj (F.obj x) ⟶ G.obj (F.obj y), T.map φ = 0 →
      ∃ g : F.obj z ⟶ F.obj y, G.map (F.map t ≫ g) = φ)
    {φ : Q.obj x ⟶ Q.obj y} (hφ : T.map (I.map φ) = 0) : ∃ g : z ⟶ y, Q.map (t ≫ g) = φ := by
  obtain ⟨g, hg⟩ := h (ε.inv.app x ≫ I.map φ ≫ ε.hom.app y) (by simp [hφ])
  obtain ⟨g, rfl⟩ := F.map_surjective g
  refine ⟨g, I.map_injective ?_⟩
  have h₁ := ε.hom.naturality (t ≫ g)
  rw [← F.map_comp] at hg
  simp only [Functor.comp_map] at h₁
  rw [← cancel_mono (ε.hom.app y), h₁, hg]
  simp

variable {O : Type u} [Category.{0} O] {E E' : SSet.{u}} {q : E ⟶ nerve O} {q' : E' ⟶ nerve O}
  [InnerFibration q] [InnerFibration q'] (hst : ∀ X : O, IsStableCategory (fibreQCat q X).obj)
  (hst' : ∀ X : O, IsStableCategory (fibreQCat q' X).obj) {S : E ⟶ E'} (hS : S ≫ q' = q)

/-- **Maps with the same transport** have images with the same transport. -/
theorem fibreFunctor_map_eq {hq : IsCoCartesianFibration q} (hq' : IsCoCartesianFibration q')
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (S.app _ e)) {X Y : O} {f : X ⟶ Y}
    {M N : StableHomotopy (hst X)} {φ ψ : M ⟶ N}
    (h : (fibreTransport hq hst f).map φ = (fibreTransport hq hst f).map ψ) :
    (fibreTransport hq' hst' f).map ((fibreFunctor hst hst' hS X).map φ) =
      (fibreTransport hq' hst' f).map ((fibreFunctor hst hst' hS X).map ψ) := by
  obtain ⟨c⟩ := nonempty_fibreTransport_comp_fibreFunctor hst hst' hS hq hq' hc f
  refine (cancel_epi (c.hom.app M)).1 ((c.hom.naturality φ).symm.trans
    (Eq.trans ?_ (c.hom.naturality ψ)))
  rw [Functor.comp_map, h, Functor.comp_map]

/-- **Maps that agree after an arrow** to a transport have the same transport. -/
theorem fibreTransport_map_eq (hq : IsCoCartesianFibration q) {X Y : O} {f : X ⟶ Y}
    {M N : StableHomotopy (hst X)} {φ ψ : M ⟶ N} {z} {u : (fibreHo q X).obj N ⟶ z}
    (hu : (indexFunctor q).IsStronglyCocartesian f u)
    (h : (fibreHo q X).map φ ≫ u = (fibreHo q X).map ψ ≫ u) :
    (fibreTransport hq hst f).map φ = (fibreTransport hq hst f).map ψ := by
  let T := chosenTransport hq f
  have hY := isFibreModel_fibreHo (p := q) Y
  have hN := (T.isStronglyCocartesian_arrowAt N).toIsHomLift
  obtain ⟨v, ⟨-, hv⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (indexFunctor q) f u
    (𝟙 Y) f (Category.comp_id f).symm (T.arrowAt N)
  refine hY.map_injective (@Functor.IsStronglyCocartesian.ext _ _ _ _ _ _ _ _ _ f _
    (T.isStronglyCocartesian_arrowAt M) _ _ (𝟙 Y) _ _ (hY.isHomLift _) (hY.isHomLift _)
    ((T.map_comp_arrowAt φ).symm.trans (Eq.trans ?_ (T.map_comp_arrowAt ψ))))
  rw [← hv]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) h).trans (Category.assoc _ _ _))

/-- The homotopy category of a fibre, as the fibre of the homotopy category. -/
@[reducible] def hoFiber (X : O) : StableHomotopy (hst X) ⥤ (indexFunctor q).Fiber X :=
  fibreToFiber q (nerveEquiv.symm X)

instance (X : O) : (hoFiber hst X).IsEquivalence :=
  have := quasicategory_of_innerFibration q
  isEquivalence_fibreToFiber q (nerveEquiv.symm X)

instance (X : O) [Preadditive ((indexFunctor q).Fiber X)] : (hoFiber hst X).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (hoFiber hst X)
  Functor.additive_of_preservesBinaryBiproducts _

/-- **Maps that agree after an arrow over an operation** have the same transport along it. -/
theorem fibreTransport_inv_map_eq (hq : IsCoCartesianFibration q) {X Y : O} {r : X ⟶ Y}
    {a b : (indexFunctor q).Fiber X} {f g : a ⟶ b} {z} {u : b.1 ⟶ z}
    (hu : (indexFunctor q).IsStronglyCocartesian r u) (h : f.1 ≫ u = g.1 ≫ u) :
    (fibreTransport hq hst r).map ((hoFiber hst X).inv.map f) =
      (fibreTransport hq hst r).map ((hoFiber hst X).inv.map g) := by
  let J := hoFiber hst X
  let c (x) : J.obj (J.inv.obj x) ≅ x := J.asEquivalence.counitIso.app x
  have hc {x y} (s : x ⟶ y) : J.map (J.inv.map s) ≫ (c y).hom = (c x).hom ≫ s :=
    J.asEquivalence.counitIso.hom.naturality s
  have hb : (indexFunctor q).IsStronglyCocartesian (𝟙 X ≫ r) ((c b).hom.1 ≫ u) := by
    have := (c b).hom.2
    have : IsIso (c b).hom.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map (c b).hom))
    have := Functor.IsStronglyCocartesian.of_isIso (indexFunctor q) (𝟙 X) (c b).hom.1
    infer_instance
  have key (s : a ⟶ b) : (fibreHo q X).map (J.inv.map s) ≫ (c b).hom.1 ≫ u =
      (c a).hom.1 ≫ s.1 ≫ u := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ u) (congrArg Subtype.val (hc s))).trans (Category.assoc _ _ _))
  exact fibreTransport_map_eq hst hq (Category.id_comp r ▸ hb)
    ((key f).trans ((congrArg (_ ≫ ·) h).trans (key g).symm))

end SatakeTheory

end
