import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.DiscreteSections
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Contraction

/-!
# Descent of maps of sheaves with discrete mapping spaces

Let `g` be a map of prestacks whose map of dg points is a left fibration that is surjective on
vertices.  If the mapping spaces between the pullbacks of two quasi-coherent sheaves to the fibre
powers of `g` are discrete, so is the mapping space of the sheaves, and the maps of the sheaves are
the maps of their pullbacks along `g` with equal pullbacks to pairs.

## Main definitions and results

* `SatakeTheory.mapClass`: the morphism of the homotopy category of a vertex of a mapping space.
* `SatakeTheory.descends_maps_of_spheresBound`: descent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section Classes

variable {C D : SSet.{u}} {x y : C _⦋0⦌}

/-- The class of a vertex of a mapping space. -/
def mapClass (v : (C.mapSpace x y) _⦋0⦌) : hoObj x ⟶ hoObj y :=
  HomotopyCategory.homMk (mapSpace.edge (SSet.const v : Δ[0] ⟶ _)).toTruncated

/-- A functor acts on classes as on the mapping space. -/
theorem map_mapClass (F : C ⟶ D) (v : (C.mapSpace x y) _⦋0⦌) :
    (hoFunctor.map F).toFunctor.map (mapClass v) = mapClass ((mapSpaceMap F x y).app _ v) := by
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
  rw [mapClass, ← const_comp, LanglandsTheory.edge_comp_mapSpaceMap]
  rfl

variable [Quasicategory C]

/-- Every morphism is the class of a vertex. -/
theorem exists_mapClass_eq (φ : hoObj x ⟶ hoObj y) :
    ∃ v : (C.mapSpace x y) _⦋0⦌, mapClass v = φ := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨g, rfl⟩ := mapSpace.edge_bijective.2 e
  exact ⟨yonedaEquiv g, congrArg (fun g => HomotopyCategory.homMk (mapSpace.edge g).toTruncated)
    (yonedaEquiv.injective (yonedaEquiv_const _))⟩

/-- Vertices of a mapping space have one class if they lie in one component. -/
theorem mapClass_eq_iff {v w : (C.mapSpace x y) _⦋0⦌} :
    mapClass v = mapClass w ↔ π₀.mk v = π₀.mk w := by
  have := underObjects.kanComplex_mapSpace (C := C) x y
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨H⟩ := LanglandsTheory.nonempty_homotopy_of_homMk_edge_eq h
    have := mapπ₀_eq_of_homotopy H (π₀.mk (stdSimplex.obj₀Equiv.symm 0))
    rwa [mapπ₀_mk, mapπ₀_mk, SSet.const_app_vertex, SSet.const_app_vertex] at this
  · obtain ⟨e⟩ := exists_edge_of_π₀_eq h
    have h' := LanglandsTheory.homMk_edge_eq_of_edge (𝟙 _) e
    rwa [Category.comp_id, Category.comp_id] at h'

end Classes

variable {k : Type u} [Field k] [CharZero k] {S X Y : Prestack k}

/-- The module of a sheaf at the dg points. -/
abbrev qcohValue (a : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints X : SSet.{u + 1}) ⟶ moduleFamily k :=
  sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra X ▷ NFin.{u + 1}) (NFin.pt 1) a

theorem qcohValue_underlyingPullback (c : Y ⟶ X) (a : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    qcohValue ((underlyingPullback c).app _ a) = dgPointsMap c ≫ qcohValue a :=
  sectionsAt.value_app_of_whiskerLeft_family
    (RanContractible.whiskerLeft_underlyingPullback_family c) a

section Arrows

variable {M N : (QCoh S : SSet.{u + 1}) _⦋0⦌} {a b a' b' : (QCoh X : SSet.{u + 1}) _⦋0⦌}
  {p : (dgPoints X : SSet.{u + 1}) ⟶ dgPoints S}

/-- An identification of maps of sheaves with sections of arrows, given by their values. -/
def IsArrowsIso (φ : (QCoh X : SSet.{u + 1}).mapSpace a b ≅ mapOver p (sheafArrows M N).hom) :
    Prop :=
  ∀ (Z : SSet.{u + 1}) (l : Z ⟶ (QCoh X : SSet.{u + 1}).mapSpace a b),
    sectionArrows.arrow ((dgPoints X : SSet.{u + 1}) ◁ (l ≫ φ.hom) ≫ mapOver.ev p _) =
      intervalInward _ Z ≫ (dgPoints X : SSet.{u + 1}) ◁ homSpaceCylinder l ≫
        sectionsAt.family (moduleFamilyProj k) (dgPoints.algebra X ▷ NFin.{u + 1}) (NFin.pt 1)

/-- Maps of the pullbacks of two sheaves are the sections of the arrows between them. -/
theorem exists_isArrowsIso (ha : qcohValue a = p ≫ qcohValue M)
    (hb : qcohValue b = p ≫ qcohValue N) :
    ∃ φ : (QCoh X : SSet.{u + 1}).mapSpace a b ≅ mapOver p (sheafArrows M N).hom, IsArrowsIso φ :=
  let ⟨φ, hφ⟩ := sectionsAt.exists_mapSpaceIso p _ _ ha hb
  ⟨φ, fun _ => hφ⟩

namespace IsArrowsIso

variable {φ : (QCoh X : SSet.{u + 1}).mapSpace a b ≅ mapOver p (sheafArrows M N).hom}
  (hφ : IsArrowsIso φ)

include hφ

theorem arrow_hom :
    sectionArrows.arrow ((dgPoints X : SSet.{u + 1}) ◁ φ.hom ≫ mapOver.ev p _) =
      intervalInward _ _ ≫ (dgPoints X : SSet.{u + 1}) ◁ homSpaceCylinder (𝟙 _) ≫
        sectionsAt.family (moduleFamilyProj k) (dgPoints.algebra X ▷ NFin.{u + 1}) (NFin.pt 1) := by
  have h := hφ _ (𝟙 _)
  rwa [Category.id_comp] at h

/-- Pullback of maps is composition of sections. -/
theorem mapSpaceMap_comp (c : Y ⟶ X) {p' : (dgPoints Y : SSet.{u + 1}) ⟶ dgPoints S}
    (hp : dgPointsMap c ≫ p = p')
    {ψ : (QCoh Y : SSet.{u + 1}).mapSpace ((underlyingPullback c).app _ a)
      ((underlyingPullback c).app _ b) ≅ mapOver p' (sheafArrows M N).hom} (hψ : IsArrowsIso ψ) :
    mapSpaceMap (underlyingPullback c) a b ≫ ψ.hom =
      φ.hom ≫ mapOver.precomp (dgPointsMap c) hp _ :=
  sectionsAt.mapSpaceMap_comp_precomp hp (RanContractible.whiskerLeft_underlyingPullback_family c) φ
    hφ.arrow_hom ψ (hψ _ _)

/-- Equal morphisms give sections in one component. -/
theorem mapπ₀_eq {φ' : (QCoh X : SSet.{u + 1}).mapSpace a' b' ≅ mapOver p (sheafArrows M N).hom}
    (hφ' : IsArrowsIso φ') {v : ((QCoh X : SSet.{u + 1}).mapSpace a b) _⦋0⦌}
    {w : ((QCoh X : SSet.{u + 1}).mapSpace a' b') _⦋0⦌}
    (h : Arrow.mk (mapClass v) = Arrow.mk (mapClass w)) :
    mapπ₀ φ.hom (π₀.mk v) = mapπ₀ φ'.hom (π₀.mk w) := by
  obtain rfl : a = a' := congrArg (fun t : Arrow _ => t.left.as.as) h
  obtain rfl : b = b' := congrArg (fun t : Arrow _ => t.right.as.as) h
  have := quasicategory_qcoh X
  have e : φ.hom = φ'.hom :=
    sectionArrows.mapOver_hom_ext (hφ.arrow_hom.trans hφ'.arrow_hom.symm)
  rw [mapClass_eq_iff.1 (Arrow.mk_injective _ _ h), e]

end IsArrowsIso

end Arrows

theorem precomp_comp_precomp {A B C K X : SSet.{u}} {p : X ⟶ K} {a : A ⟶ K} {b : B ⟶ K}
    {c : C ⟶ K} {i : B ⟶ A} {j : C ⟶ B} {l : C ⟶ A} (hi : i ≫ a = b) (hj : j ≫ b = c)
    (hl : l ≫ a = c) (h : j ≫ i = l) :
    mapOver.precomp i hi p ≫ mapOver.precomp j hj p = mapOver.precomp l hl p := by
  subst h
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev, mapOver.whiskerLeft_precomp_ev,
    comp_whiskerRight, Category.assoc]

theorem precomp_id {A K X : SSet.{u}} {p : X ⟶ K} {a : A ⟶ K} :
    mapOver.precomp (𝟙 A) (Category.id_comp a) p = 𝟙 _ := by
  refine mapOver.hom_ext _ _ ?_
  rw [mapOver.whiskerLeft_precomp_ev, id_whiskerRight, MonoidalCategory.whiskerLeft_id]

/-- **Maps of sheaves descend** along a map whose fibre powers have discrete mapping spaces. -/
theorem descends_maps_of_spheresBound {V W : Prestack k} {g : V ⟶ W}
    (hg : SSet.leftFibrations (dgPointsMap g))
    (hsurj : ∀ z, ∃ u, (dgPointsMap g).app (op ⦋0⦌) u = z)
    {T : SimplexCategory → Prestack k} {r : ∀ m, T m ⟶ W}
    {κ : ∀ m, (dgPoints (T m) : SSet.{u + 1}) ⟶ fibrePowerObj (dgPointsMap g) m}
    (hκ : ∀ m, IsIso (κ m)) (hr : ∀ m, κ m ≫ fibrePowerObj.image _ m = dgPointsMap (r m))
    {t : Fin 2 → (T ⦋1⦌ ⟶ V)} (ht : ∀ i, κ ⦋1⦌ ≫ fibreMember _ ⦋1⦌ i = dgPointsMap (t i))
    {M N : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hfill : ∀ m, SpheresBound ((QCoh (T m) : SSet.{u + 1}).mapSpace
      ((underlyingPullback (r m)).app _ M) ((underlyingPullback (r m)).app _ N))) :
    SpheresBound ((QCoh W : SSet.{u + 1}).mapSpace M N) ∧
      Function.Injective ((hoFunctor.map (underlyingPullback g)).toFunctor.map :
        (hoObj M ⟶ hoObj N) → _) ∧
      ∀ φ : hoObj ((underlyingPullback g).app _ M) ⟶ hoObj ((underlyingPullback g).app _ N),
        Arrow.mk ((hoFunctor.map (underlyingPullback (t 0))).toFunctor.map φ) =
            Arrow.mk ((hoFunctor.map (underlyingPullback (t 1))).toFunctor.map φ) →
          ∃ ψ : hoObj M ⟶ hoObj N, (hoFunctor.map (underlyingPullback g)).toFunctor.map ψ = φ := by
  have := quasicategory_dgAlgebra k
  have hK : SSet.leftFibrations (dgPoints.algebra W) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  have := hK.innerFibration
  have := quasicategory_of_innerFibration (dgPoints.algebra W)
  have := fun X : Prestack k => quasicategory_qcoh X
  let f := dgPointsMap g
  let p := (sheafArrows M N).hom
  have hkm : ∀ m, fibrePowerObj.image f m = inv (κ m) ≫ dgPointsMap (r m) := fun m => by
    rw [← hr, IsIso.inv_hom_id_assoc]
  obtain ⟨Φ, hΦ⟩ := exists_isArrowsIso (M := M) (N := N) (p := 𝟙 (dgPoints W : SSet.{u + 1}))
    (Category.id_comp _).symm (Category.id_comp _).symm
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isArrowsIso (qcohValue_underlyingPullback g M)
    (qcohValue_underlyingPullback g N)
  have hfill' : ∀ m, SpheresBound (mapOver (fibrePowerObj.image f m) p) := fun m => by
    obtain ⟨φ, -⟩ := exists_isArrowsIso (qcohValue_underlyingPullback (r m) M)
      (qcohValue_underlyingPullback (r m) N)
    refine ((hfill m).of_retract φ.inv_hom_id).of_retract
      (i := mapOver.precomp (κ m) (hr m) p) (r := mapOver.precomp (inv (κ m)) (hkm m).symm p) ?_
    rw [precomp_comp_precomp _ _ (Category.id_comp _) (IsIso.inv_hom_id (κ m)), precomp_id]
  obtain ⟨h₁, h₂, h₃⟩ := descends_sections_of_spheresBound (leftFibrations_sheafArrows M N) hg hsurj
    hfill'
  have hsq : ∀ v, mapπ₀ (mapOver.precomp f (Category.comp_id f) p) (mapπ₀ Φ.hom (π₀.mk v)) =
      mapπ₀ Φ₀.hom (π₀.mk ((mapSpaceMap (underlyingPullback g) M N).app _ v)) := fun v => by
    rw [← mapπ₀_comp_apply, ← hΦ.mapSpaceMap_comp g (Category.comp_id f) hΦ₀, mapπ₀_comp_apply]
    rfl
  refine ⟨h₁.of_retract Φ.hom_inv_id, fun φ φ' h => ?_, fun φ h => ?_⟩
  · obtain ⟨v, rfl⟩ := exists_mapClass_eq φ
    obtain ⟨w, rfl⟩ := exists_mapClass_eq φ'
    have h' := mapClass_eq_iff.1 ((map_mapClass _ v).symm.trans (h.trans (map_mapClass _ w)))
    exact mapClass_eq_iff.2 (injective_mapπ₀_of_retract Φ.hom_inv_id (h₂ ((hsq v).trans
      ((congrArg (mapπ₀ Φ₀.hom) h').trans (hsq w).symm))))
  · obtain ⟨v, rfl⟩ := exists_mapClass_eq φ
    have htg : ∀ i, dgPointsMap (t i) ≫ f = dgPointsMap (r ⦋1⦌) := fun i => by
      rw [← ht, Category.assoc, fibreMember_comp, hr]
    have hval : ∀ i (A : (QCoh W : SSet.{u + 1}) _⦋0⦌), qcohValue ((underlyingPullback (t i)).app _
        ((underlyingPullback g).app _ A)) = dgPointsMap (r ⦋1⦌) ≫ qcohValue A := fun i A => by
      rw [qcohValue_underlyingPullback, qcohValue_underlyingPullback, ← htg i, Category.assoc]
    choose Ψ hΨ using fun i => exists_isArrowsIso (hval i M) (hval i N)
    let x := mapπ₀ Φ₀.hom (π₀.mk v)
    have hx : ∀ i, mapπ₀ (mapOver.precomp (fibreMember f ⦋1⦌ i) (fibreMember_comp f _ _) p) x =
        mapπ₀ (mapOver.precomp (inv (κ ⦋1⦌)) (hkm _).symm p) (mapπ₀ (Ψ i).hom
          (π₀.mk ((mapSpaceMap (underlyingPullback (t i)) _ _).app _ v))) := fun i => by
      rw [← precomp_comp_precomp (htg i) (hkm _).symm (fibreMember_comp f _ _)
        (by rw [← ht, IsIso.inv_hom_id_assoc]), mapπ₀_comp_apply]
      refine congrArg _ ?_
      rw [← mapπ₀_comp_apply, ← hΦ₀.mapSpaceMap_comp (t i) (htg i) (hΨ i), mapπ₀_comp_apply]
      rfl
    obtain ⟨s, hs⟩ := h₃ x (((hx 0).trans (congrArg _ ((hΨ 0).mapπ₀_eq (hΨ 1)
      ((congrArg Arrow.mk (map_mapClass _ v)).symm.trans (h.trans
        (congrArg Arrow.mk (map_mapClass _ v))))))).trans (hx 1).symm)
    obtain ⟨w, hw⟩ := π₀.mk_surjective (mapπ₀ Φ.inv s)
    refine ⟨mapClass w, (map_mapClass _ w).trans (mapClass_eq_iff.2
      (injective_mapπ₀_of_retract Φ₀.hom_inv_id ((hsq w).symm.trans (Eq.trans ?_ hs))))⟩
    rw [hw, ← mapπ₀_comp_apply Φ.inv, Φ.inv_hom_id, mapπ₀_id_apply]

end SatakeTheory
