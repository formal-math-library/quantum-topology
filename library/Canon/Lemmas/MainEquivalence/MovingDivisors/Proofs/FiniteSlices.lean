import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteCover
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothDetection
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.LocusSlices

/-!
# Left adjoints for crystals, after finite surjective maps of the base

Let `F : W ⟶ V` be a morphism of prestacks in groupoids and `v ⟶ v'` a map of points of `V` whose
map of algebras is finite and onto on spectra.  If the slice of `F` at `v'` has a universally left
adjointable de Rham map, so has that at `v`.  So points of `V` may be replaced by finite covers in
order to show this for `F`.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_pointsMap_elementsMap`: maps of functors of sets on the
  points of a prestack, along a morphism.
* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_deRhamMap_of_finite_slices`: the
  criterion.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet Simplicial Opposite DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.Hecke (elementsPullback)

namespace SatakeTheory.MainEquivalence

section Elements

variable {k : Type u} [CommRing k] {Q W : ClassicalPrestack k} {G' G : Q.obj ⥤ Type u} (c : G' ⟶ G)
  (F : W.toBasedCategory ⥤ᵇ Q.toBasedCategory)

/-- Maps of functors of sets give left fibrations on the points with elements. -/
theorem leftFibrations_pointsMap_elementsMap :
    SSet.leftFibrations (pointsMap (elementsMap c)) := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique (CategoryOfElements.map c)
    (fun a b f => ?_) fun {a b} φ d g w h => ?_
  · have h₁ : c.app b.1 (G'.map f.1 a.2) = b.2 :=
      (NatTrans.naturality_apply c f.1 a.2).trans f.2
    have e : (CategoryOfElements.map c).obj ⟨b.1, G'.map f.1 a.2⟩ = b :=
      Sigma.ext rfl (heq_of_eq h₁)
    refine ⟨⟨b.1, G'.map f.1 a.2⟩, CategoryOfElements.homMk _ _ f.1 rfl,
      IsHomLift.of_fac' _ _ _ rfl e ((CategoryOfElements.π G).map_injective ?_)⟩
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · have h' : φ.1 ≫ w.1 = g.1 := congrArg Subtype.val h
    refine ⟨CategoryOfElements.homMk b d w.1 ?_, ⟨rfl, CategoryOfElements.ext _ _ _ h'⟩,
      fun χ ⟨hχ, _⟩ => ?_⟩
    · rw [← φ.2, ← g.2, ← h']
      exact (Functor.map_comp_apply G' φ.1 w.1 a.2).symm
    · have h₂ := congrArg Subtype.val hχ
      exact CategoryOfElements.ext _ _ _ h₂

/-- **Maps of functors of sets along a morphism** are base changes. -/
theorem isPullback_pointsMap_elementsMap :
    IsPullback (pointsMap (elementsMap (Functor.whiskerLeft F.toFunctor c)))
      (pointsMap (elementsPullback F G')) (pointsMap (elementsPullback F G))
      (pointsMap (elementsMap c)) :=
  IsPullback.of_right (InfinityCat.isPullback_nerve_elementsBaseMap F.toFunctor G') rfl
    (InfinityCat.isPullback_nerve_elementsBaseMap F.toFunctor G)

end Elements

/-- **Field points lift along maps that are onto on spectra**, after an extension of the field. -/
theorem exists_lift_of_surjective_comap {k R R' L : Type u} [Field k] [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] [Field L] [Algebra k L] {θ : R →ₐ[k] R'}
    (hθ : Function.Surjective (PrimeSpectrum.comap θ.toRingHom)) (φ : R →ₐ[k] L) :
    ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (γ : L →ₐ[k] L') (r : R' →ₐ[k] L'),
      r.comp θ = γ.comp φ := by
  obtain ⟨P, hP⟩ := hθ ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have h : RingHom.ker φ = P.asIdeal.comap θ := (congrArg PrimeSpectrum.asIdeal hP).symm
  have hj : Function.Injective (Ideal.quotientMapₐ P.asIdeal θ h.le) :=
    Ideal.quotientMap_injective' (H := h.le) h.ge
  obtain ⟨L', _, _, γ, r, hr⟩ := exists_common_field (Ideal.kerLiftAlg_injective φ) hj
  refine ⟨L', inferInstance, inferInstance, γ, r.comp (Ideal.Quotient.mkₐ k P.asIdeal),
    AlgHom.ext fun x => ?_⟩
  exact (AlgHom.congr_fun hr (Ideal.Quotient.mk _ x)).symm

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k} {v v' : V.obj}

/-- The slices of points that are finite over each other. -/
theorem isUniversallyLeftAdjointable_elementsMap_slice (m : v ⟶ v')
    (hv : Algebra.FiniteType k (V.p.obj v)) (hv' : IsReduced (V.p.obj v))
    (hm : (V.p.map m).hom.toRingHom.Finite) :
    IsUniversallyLeftAdjointable (deRhamMap (elementsMap (Q := V) (coyoneda.map m.op))) := by
  let s : (sliceBase v').obj := (⟨v', 𝟙 v'⟩ : (coyoneda.obj (op v')).Elements)
  refine isUniversallyLeftAdjointable_deRhamMap_of_initial_finite hv hv' _ (sliceToPoints v)
    (isPointwiseEquivalence_deRhamMap_sliceToPoints v) s (fun t _ => ?_) ?_
  · exact ⟨⟨CategoryOfElements.homMk _ _ t.2 (Category.id_comp _)⟩, ⟨fun f g =>
      CategoryOfElements.ext _ _ _ (((Category.id_comp _).symm.trans f.2).trans
        (g.2.symm.trans (Category.id_comp _)))⟩⟩
  · have e : (ClassicalPrestack.valueAt ((elementsMap (Q := V) (coyoneda.map m.op)).comp
        (sliceToPoints v)) s : V.p.obj v ⟶ V.p.obj v') = V.p.map m :=
      (valueAt_sliceToPoints v ((elementsMap (Q := V) (coyoneda.map m.op)).obj s)).trans
        (congrArg V.p.map (Category.comp_id m))
    exact e ▸ hm

variable (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- **Descent along finite surjective maps of points.** -/
theorem isUniversallyLeftAdjointable_sliceMap_of_finite_surjective (m : v ⟶ v')
    (hv : Algebra.FiniteType k (V.p.obj v)) (hv' : IsReduced (V.p.obj v))
    (hm : (V.p.map m).hom.toRingHom.Finite)
    (hm' : Function.Surjective (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))
    (h : IsUniversallyLeftAdjointable (deRhamMap (sliceMap F v'))) :
    IsUniversallyLeftAdjointable (deRhamMap (sliceMap F v)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
  let c : coyoneda.obj (op v') ⟶ coyoneda.obj (op v) := coyoneda.map m.op
  let g := elementsMap (Functor.whiskerLeft F.toFunctor c)
  have w : deRhamMap g ≫ deRhamMap (sliceMap F v) =
      deRhamMap (sliceMap F v') ≫ deRhamMap (elementsMap c) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  have hc := isUniversallyLeftAdjointable_elementsMap_slice m hv hv' hm
  have hg : IsUniversallyLeftAdjointable (deRhamMap g) :=
    hc.of_isPullback (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsMap c))
      (isPullback_points_deRhamMap (isPullback_pointsMap_elementsMap c F) w).flip
  have hgF : IsUniversallyLeftAdjointable (deRhamMap g ≫ deRhamMap (sliceMap F v)) := by
    rw [w]
    exact Prestack.IsUniversallyLeftAdjointable.comp (fun A t => h.isLeftAdjointableAt_field _) hc
  refine Prestack.IsUniversallyLeftAdjointable.of_forall_comp
    (ι₀ := PUnit.{u + 1}) (W := fun _ => _) (g := fun _ => deRhamMap g)
    (fun _ A t => hg.isLeftAdjointableAt_field _) (fun A t M hM => ?_) fun _ => hgF
  refine isZero_of_classical_pullback (g := g) (fun B _ b => exists_coyoneda_descended hv B b)
    ((sliceMap F v).comp (sliceToPoints v)) (fun L _ _ φ => ?_)
    (fun T => Prestack.isStableCategory_qcoh T)
    (fun T => (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange T).2.2) M (hM PUnit.unit)
  -- every point of the slice at `v` over a larger field comes from one of the slice at `v'`
  let φ' : V.p.obj v ⟶ CommAlgCat.of k L := φ
  obtain ⟨L', _, _, γ, r, hr⟩ := exists_lift_of_surjective_comap (θ := (V.p.map m).hom) hm' φ'.hom
  refine ⟨L', inferInstance, inferInstance, γ, fun x B ι hx _ P => ?_⟩
  have key : ∀ (a : (coyoneda.obj (op (V.p.obj v))).Elements) (e : V.p.obj v ⟶ B), a = ⟨B, e⟩ →
      ∃ h : B = a.1, a.2 = e ≫ eqToHom h := by
    rintro _ e rfl
    exact ⟨rfl, (Category.comp_id e).symm⟩
  obtain ⟨hB, hf⟩ := key _ (φ' ≫ CommAlgCat.ofHom γ ≫ ι) hx
  have h₁ : V.p.map m ≫ CommAlgCat.ofHom r = φ' ≫ CommAlgCat.ofHom γ := CommAlgCat.hom_ext hr
  have h₂ : V.p.map m ≫ CommAlgCat.ofHom r ≫ ι ≫ eqToHom hB = V.p.map x.2 :=
    ((reassoc_of% h₁) (ι ≫ eqToHom hB)).trans (Eq.trans (by simp only [Category.assoc]) hf.symm)
  obtain ⟨f, ⟨-, hf'⟩, -⟩ := ClassicalPrestack.existsUnique_factor V m x.2 _ h₂
  have hx' : g.obj ⟨x.1, f⟩ = x := Sigma.ext rfl (heq_of_eq hf')
  have hi : (sliceTotal F v).p.map (𝟙 x) = 𝟙 _ := (sliceTotal F v).p.map_id x
  exact ⟨⟨x.1, f⟩, x, 𝟙 x, ⟨eqToHom hx'⟩, hi.symm ▸ RingHom.Smooth.id _, P, hi.symm ▸ rfl⟩

/-- **Universal left adjointability, slice by slice, after finite covers**: it suffices that every
point of `V` over a reduced algebra receives a morphism from a point of finite type with a finite
surjective map to a point whose slice of `F` has it. -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_finite_slices
    (h : ∀ x : V.obj, IsReduced (V.p.obj x) → ∃ (v v' : V.obj) (m : v ⟶ v'), Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k (V.p.obj v) ∧ IsReduced (V.p.obj v) ∧
        (V.p.map m).hom.toRingHom.Finite ∧
          Function.Surjective (PrimeSpectrum.comap (V.p.map m).hom.toRingHom) ∧
            IsUniversallyLeftAdjointable (deRhamMap (sliceMap F v'))) :
    IsUniversallyLeftAdjointable (deRhamMap F) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine isUniversallyLeftAdjointable_deRhamMap_of_slices F fun x hx => ?_
  obtain ⟨v, v', m, hvx, hv, hv', hm, hm', hF⟩ := h x hx
  exact ⟨v, hvx, isUniversallyLeftAdjointable_sliceMap_of_finite_surjective F m hv hv' hm hm' hF⟩

end SatakeTheory.MainEquivalence

end
