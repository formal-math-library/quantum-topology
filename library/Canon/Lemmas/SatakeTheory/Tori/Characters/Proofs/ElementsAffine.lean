import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.LanglandsSpectral.SL.EtaleDeRhamSquare

/-!
# Affine parts of the elements over reductions

Let the points of a prestack over an animated algebra `A` be the elements of a functor `F` over the
reduction of `π₀ A`, and let a property of elements be kept by maps.  If under every algebra the
elements with the property that come from one element are corepresented by an étale algebra, then
the inclusion of the part of the prestack with the property is affine on dg points: the étale
algebra lifts to an étale algebra over `A`.

## Main definitions and results

* `SatakeTheory.exists_isStronglyInitial_fullSubcomplex`: strongly initial vertices of parts.
* `SatakeTheory.elementsUnder`, with `SatakeTheory.exists_elementsUnder_eq`: the elements that come
  from one element.
* `SatakeTheory.isAffineMorphism_dgPointsMap_elements`: affineness.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open LanglandsSpectral (nerveMap_app_symm)

noncomputable section

namespace SatakeTheory

/-- Let `s` be initial over a map to the nerve of a category, and let its object be initial among
those with a property.  Then the vertices whose objects have the property span a simplicial set
with a strongly initial vertex. -/
theorem exists_isStronglyInitial_fullSubcomplex {D : Type (u + 1)} [Category.{u} D]
    {S : SSet.{u + 1}} {π : S ⟶ nerve D} {Q : ObjectProperty D} {P : Set (S _⦋0⦌)}
    (hP : ∀ s, s ∈ P ↔ Q (nerveEquiv (π.app _ s))) {s : S _⦋0⦌} (hs : IsInitialOver π s)
    {p : Q.FullSubcategory} (hp : IsInitial p) (hps : π.app _ s = nerveEquiv.symm p.obj) :
    ∃ v : (InfinityCat.fullSubcomplex S P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v := by
  have hsP : s ∈ P := (hP s).2 (by rw [hps, Equiv.apply_symm_apply]; exact p.property)
  refine ⟨⟨s, (vertex_mem_fullSubcomplex_iff _).2 hsP⟩, fun n σ hσ => ?_⟩
  let i := (InfinityCat.fullSubcomplex S P).ι
  have hu : ∀ x : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌, Q (nerveEquiv ((σ ≫ i ≫ π).app _ x)) :=
    fun x => (hP _).1 ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ x).2)
  obtain ⟨l, hl⟩ := nerve_boundary_extension_of_isInitial hp n (toNerveFull Q (σ ≫ i ≫ π) hu) (by
    refine nerveEquiv.injective (ObjectProperty.FullSubcategory.ext ?_)
    have h := congrArg nerveEquiv ((congrArg (fun v => (i ≫ π).app (op ⦋0⦌) v) hσ).trans hps)
    exact h.trans (Equiv.apply_symm_apply _ _))
  obtain ⟨L, hL, hLπ⟩ := hs n (σ ≫ i) (l ≫ nerveMap Q.ι)
    ((congrArg (· ≫ nerveMap Q.ι) hl).symm) (congrArg Subtype.val hσ)
  refine ⟨Subcomplex.lift L (range_le_fullSubcomplex L fun x => (hP _).2 ?_), ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hLπ (op ⦋0⦌)) x
    exact (congrArg (fun y => Q (nerveEquiv y)) h).mpr (nerveEquiv (l.app _ x)).property
  · exact (cancel_mono i).1 hL

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type (u + 1)}

/-- An element over the reduction of an algebra gives, under the algebra, the elements over the
reductions. -/
def elementsUnder {a : CommAlgCat.{u} k} (x : F.obj ((CommAlgCat.nilradicalReduction k).obj a)) :
    Under a ⥤ F.Elements where
  obj C := ⟨(CommAlgCat.nilradicalReduction k).obj C.right,
    F.map ((CommAlgCat.nilradicalReduction k).map C.hom) x⟩
  map m := CategoryOfElements.homMk _ _ ((CommAlgCat.nilradicalReduction k).map m.right) (by
    change F.map ((CommAlgCat.nilradicalReduction k).map m.right) _ = _
    rw [← Functor.map_comp_apply, ← Functor.map_comp, Under.w m])
  map_id _ := CategoryOfElements.ext _ _ _ ((CommAlgCat.nilradicalReduction k).map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ ((CommAlgCat.nilradicalReduction k).map_comp _ _)

/-- A map from the algebras under `A` to the elements over the reductions of `π₀` is given by an
element over the reduction of `π₀ A`. -/
theorem exists_elementsUnder_eq {A : (animatedAlgebras k) _⦋0⦌}
    (ψ : (Spec A).points ⟶ nerve F.Elements)
    (hψ : ψ ≫ nerveMap (CategoryOfElements.π F) =
      (Spec A).proj ≫ animatedAlgebras.reducedPiZero k) :
    ∃ x : F.obj ((CommAlgCat.nilradicalReduction k).obj
        ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))),
      ψ = animatedAlgebras.underPiZero A ≫ nerveMap (elementsUnder x) := by
  have := animatedAlgebras.quasicategory k
  let a := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  obtain ⟨c, hc⟩ : ∃ c, nerveEquiv (ψ.app _ (Spec.identityPoint A)) = c := ⟨_, rfl⟩
  have hc₁ : c.1 = (CommAlgCat.nilradicalReduction k).obj a := by
    rw [← hc]
    exact congrArg (fun x : ComposableArrows (CommAlgCat.{u} k) 0 => x.obj 0)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op ⦋0⦌)) (Spec.identityPoint A)).trans
        (congrArg ((animatedAlgebras.reducedPiZero k).app _) (Spec.proj_identityPoint A)))
  obtain ⟨x, hx⟩ : ∃ x : F.obj ((CommAlgCat.nilradicalReduction k).obj a),
      c = ⟨(CommAlgCat.nilradicalReduction k).obj a, x⟩ := by
    obtain ⟨c₁, c₂⟩ := c
    subst hc₁
    exact ⟨c₂, rfl⟩
  refine ⟨x, (isDiscreteLeftFibration_nerveMap_π F).hom_ext_of_isStronglyInitial
    (b := Spec.identityPoint A) (HomInitial.isStronglyInitial_identity A) (hψ.trans ?_) ?_⟩
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (animatedAlgebras.underPiZero A ≫ ·)
      (rfl : nerveMap (Under.forget a) ≫ nerveMap (CommAlgCat.nilradicalReduction k) =
        nerveMap (elementsUnder x) ≫ nerveMap (CategoryOfElements.π F)))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (congrArg ((Spec A).proj ≫ ·) (rfl : animatedAlgebras.reducedPiZero k =
      animatedAlgebras.piZero k ≫ nerveMap (CommAlgCat.nilradicalReduction k))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg
          (· ≫ nerveMap (CommAlgCat.nilradicalReduction k))
            (animatedAlgebras.nerveLift_comp_forget A).symm))
  · have hid : (elementsUnder x).obj (Under.mk (𝟙 a)) =
        ⟨(CommAlgCat.nilradicalReduction k).obj a, x⟩ :=
      congrArg (Sigma.mk ((CommAlgCat.nilradicalReduction k).obj a)) (by simp)
    have h₁ : nerveEquiv.symm c = (nerveMap (elementsUnder x)).app (op ⦋0⦌)
        ((animatedAlgebras.underPiZero A).app (op ⦋0⦌) (Spec.identityPoint A)) := by
      rw [hx, ← hid, ← nerveMap_app_symm]
      exact congrArg ((nerveMap (elementsUnder x)).app (op ⦋0⦌))
        (underPiZero_identityPoint A).symm
    exact ((nerveEquiv.symm_apply_eq.2 hc.symm).symm.trans h₁).trans
      (NatTrans.comp_app_apply _ _ _ _).symm

/-- **A part of the elements over reductions is affine when étale algebras corepresent it.** -/
theorem isAffineMorphism_dgPointsMap_elements [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {Z : Prestack k}
    (hZ : IsDiscreteLeftFibration Z.proj) {ε : Z.points ⟶ nerve F.Elements}
    (hε : ε ≫ nerveMap (CategoryOfElements.π F) = Z.proj ≫ animatedAlgebras.reducedPiZero k)
    {D : ObjectProperty F.Elements} (hD : ∀ {c d : F.Elements}, (c ⟶ d) → D c → D d)
    {P : Set (Z.points _⦋0⦌)} (hP : ∀ z, z ∈ P ↔ D (nerveEquiv (ε.app _ z)))
    (hclosed : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    (hlift : ∀ (a : CommAlgCat.{u} k) (x : F.obj ((CommAlgCat.nilradicalReduction k).obj a)),
      ∃ (E : CommAlgCat.{u} k) (f : a ⟶ E), f.hom.toRingHom.Etale ∧
        D ((elementsUnder x).obj (Under.mk f)) ∧ ∀ {C : CommAlgCat.{u} k} (g : a ⟶ C),
          D ((elementsUnder x).obj (Under.mk g)) → ∃! h : E ⟶ C, f ≫ h = g) :
    IsAffineMorphism (dgPointsMap (subprestackMap Z hclosed)) := by
  have := animatedAlgebras.quasicategory k
  let γ := subprestackMap Z hclosed
  have hγ : SSet.leftFibrations (Hom.points γ) := leftFibrations_fullSubcomplex_ι P hclosed
  have := quasicategory_dgPoints Z
  have := pointSlice.quasicategory_base Z
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  let s := pointSlice.toBase Z y.1.1
  rw [← pointSlice.dgPointsMap_identityDGPoint Z y,
    ← exists_isStronglyInitial_pullback_iff (pointSlice.leftFibrations_dgPointsMap Z y.1.1)
      (pointSlice.isStronglyInitial_identityDGPoint Z y hT)]
  refine (exists_isStronglyInitial_iff_of_iso
    (strictPullback.isPullback_dgPointsMap s γ hγ).isoPullback).1
      ((exists_isStronglyInitial_iff_of_isEquivalence
        (isEquivalence_dgPoints_fst hT (strictPullback s γ hγ))).2
        ((exists_isStronglyInitial_pullback_iff (pointSlice.leftFibrations_points Z y.1.1)
          (HomInitial.isStronglyInitial_identity y.1.1) _).2 ?_))
  -- the point as a map from a spectrum, given by an element `x` over a reduction
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Z).app _ y)
  let A := (toAnimated k).app _ (algebraVertex R)
  have hy : Z.proj.app _ y.1.1 = A := y.2.trans (congrArg ((toAnimated k).app _) hR.symm)
  obtain ⟨m, hm, hmy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Z.property
    (Spec A).proj (HomInitial.isStronglyInitial_identity A) y.1.1
    (hy.trans (Spec.proj_identityPoint A).symm)
  obtain ⟨x, hx⟩ := exists_elementsUnder_eq (A := A) (m ≫ ε) (by
    rw [Category.assoc, hε, ← Category.assoc]
    exact congrArg (· ≫ animatedAlgebras.reducedPiZero k) hm)
  -- the étale algebra and its lift
  obtain ⟨E, f, hf, hfD, huniv⟩ := hlift _ x
  obtain ⟨E', e, i, -, hec, hi⟩ := animatedAlgebras.exists_etale_algebraEdge hT R f hf
  let Q : ObjectProperty (Under ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) :=
    fun C => D ((elementsUnder x).obj C)
  let iso : Under.mk f ≅ Under.mk (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) :=
    (Under.isoMk i hi).symm
  let p₀ : Q.FullSubcategory := ⟨Under.mk f, hfD⟩
  have hp₀ : IsInitial p₀ := IsInitial.ofUniqueHom
    (fun q => ObjectProperty.homMk (Under.homMk _ (huniv q.obj.hom q.property).choose_spec.1))
    fun q h => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
      ((huniv q.obj.hom q.property).choose_spec.2 _ (Under.w h.hom)))
  let p : Q.FullSubcategory := ⟨Under.mk (nerve.homEquiv (e.map (animatedAlgebras.piZero k))),
    hD ((elementsUnder x).map iso.hom) hfD⟩
  have hs : IsInitialOver (animatedAlgebras.underPiZero A) (Spec.edgePoint e) :=
    animatedAlgebras.isInitialOver_underPiZero A
      ((congrArg (IsCoCartesianEdge _) (SSet.yonedaEquiv_symm_app_id e.edge)).mpr hec)
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_fullSubcomplex (Q := Q) (P := m.app _ ⁻¹' P)
    (fun b => (hP _).trans (Iff.of_eq (congrArg (fun c => D (nerveEquiv c))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hx (op ⦋0⦌)) b)))) hs
    (p := p) (hp₀.ofIso (ObjectProperty.isoMk Q iso)) (underPiZero_edgePoint e)
  exact ((hmy.trans (pointSlice.toBase_identityPoint Z y.1.1).symm) ▸
    (exists_isStronglyInitial_pullback_iff (hZ.leftFibrations_of_comp hm (Spec A).property)
      (HomInitial.isStronglyInitial_identity A) (Hom.points γ)).1
        ((exists_isStronglyInitial_iff_of_iso
          (InfinityCat.isPullback_fullMap m rfl).flip.isoPullback).1 ⟨v, hv⟩) :)

end SatakeTheory

end
