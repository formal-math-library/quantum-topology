import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.SliceValues
import Canon.Lemmas.MainEquivalence.AffineQuotient.EquivariantMaps
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DenseOrbits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SectionIdeals

/-!
# The open orbit on a cone is where a section splits

Let a connected reductive group act on a cone with an open orbit, and let `E` be a vector bundle on
the classifying stack without sections. The inverse image of `E` on the quotient of the cone can
have sections. Such a section `κ` vanishes at the vertex, for the vertex gives a section of the
quotient over the classifying stack. So the coefficients of `κ` vanish at most on the complement of
the orbit, and there they do, unless `κ` is zero: the orbit is where `κ` splits.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_section`: fixed points give sections of the quotient.
* `MainEquivalence.IsOpenOrbit.isSplitMono_iff`: the open orbit is where a section splits.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits DerivedGeometry DerivedGeometry.Prestack SSet Opposite
  Simplicial InfinityCat MonoidalCategory Pretriangulated InfinityCat.LeftLocalization
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence.PointIdeals

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
variable {H R P : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing P] [HopfAlgebra k P] {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

omit [CharZero k] in
/-- **A fixed point of the group gives a section** of the quotient over the classifying stack. -/
theorem IsAffineQuotient.exists_section (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) {o : R →ₐ[k] k}
    (ho : orbitMap c o = (Algebra.ofId k H).comp o) :
    ∃ s : BG ⟶ Z, s ≫ f = 𝟙 BG ∧ ∃ y : BG.points _⦋0⦌, BG.proj.app _ y = discreteVertex (.of k k) ∧
      Nonempty (Edge (imagePoint ζ (quotientPoint c (.of k k) o)) ((Hom.points s).app _ y)) := by
  have := animatedAlgebras.quasicategory k
  let g := stabiliserMap (π := BialgHom.id k H) o ho
  obtain ⟨θ, hθ, e⟩ := SSet.IsUniversalMapTo.exists_lift (η := η) hη hη.1 hη.2.1
    hζ.isUniversalMapTo.1 hζ.isUniversalMapTo.2.1 (φ := f.hom) hζ.leftFibrations_points (b := 𝟙 _)
    (τ := ClassicalPrestack.animatedPointsMap g ≫ ζ)
    (Over.OverMorphism.ext ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hζ.comp_points).trans rfl)))
  let a : (ClassicalPrestack.classifying (affineGroupFunctor k H)).obj :=
    (⟨.of k k, ⟨⟩⟩ : TrivialTorsors k H)
  obtain ⟨d, -⟩ := e.areNaturallyEquivalent.exists_edge (nerveEquiv.symm a)
  refine ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ hθ, imagePoint η a,
    hom_app_imagePoint η _, ⟨d.ofEq ?_ rfl⟩⟩
  refine (congrArg (ζ.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans (congrArg
    (fun κ => imagePoint ζ (quotientPoint c (.of k k) κ)) (?_ : (Algebra.ofId k k).comp o = o))
  exact AlgHom.ext fun _ => rfl

section Sections

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

open Functor.LaxMonoidal

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

/-- A section whose inverse image vanishes does not split at the points of the source. -/
theorem not_isSplitMono_of_comp {Y : Prestack k} (s : Y ⟶ Z) {A : CommAlgCat.{u} k} [Nontrivial A]
    {y : Y.points _⦋0⦌} (hA : Y.proj.app _ y = discreteVertex A) {E : ColoursQCoh hm Z}
    {κ : 𝟙_ _ ⟶ E} (hκ : (pullbackColourMap hm s).map κ = 0) :
    ¬ IsSplitMono
      ((pullbackColourMap hm (pointSlice.toBase Z ((Hom.points s).app _ y))).map κ) := by
  intro h
  obtain ⟨j₀, hj₀, -⟩ := (pointSlice.leftFibrations_points Z ((Hom.points s).app _ y))
    |>.exists_map_of_isStronglyInitial (Hom.points (pointSlice.toBase Y y ≫ s))
    (HomInitial.isStronglyInitial_identity y) (pointSlice.identityPoint Z _)
    ((pointSlice.toBase_identityPoint Z _).trans
      (congrArg ((Hom.points s).app _) (pointSlice.toBase_identityPoint Y y)).symm)
  have hj₁ : j₀ ≫ (pointSlice Z _).proj = (pointSlice Y y).proj := by
    rw [← Hom.points_proj (pointSlice.toBase Z _), ← Category.assoc, hj₀, Hom.points_proj]
  let j : pointSlice Y y ⟶ pointSlice Z _ := ObjectProperty.homMk (Over.homMk j₀ hj₁)
  have hj : j ≫ pointSlice.toBase Z _ = pointSlice.toBase Y y ≫ s :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hj₀)
  let F := pullbackColourMap hm (pointSlice.toBase Y y)
  let i : pullbackColourMap hm (pointSlice.toBase Z _) ⋙ pullbackColourMap hm j ≅
      pullbackColourMap hm s ⋙ F :=
    eqToIso ((pullbackColourMap_comp hm hj).trans (pullbackColourMap_comp hm rfl).symm)
  refine not_isSplitMono_of_map_eq_zero hA (κ := ε (pullbackColourMap hm s) ≫
    (pullbackColourMap hm s).map κ) (by rw [hκ, comp_zero, Functor.map_zero]) ?_
  rw [Functor.map_comp, isSplitMono_isIso_comp_iff]
  exact isSplitMono_map_of_iso i (inferInstanceAs (IsSplitMono ((pullbackColourMap hm j).map _)))

/-- A section of `f^* E` vanishes on a section of `f` if `E` has no sections. -/
theorem map_eq_zero_of_comp_eq_id {s : BG ⟶ Z} (hs : s ≫ f = 𝟙 BG) {E : ColoursQCoh hm BG}
    (hE : ∀ φ : 𝟙_ _ ⟶ E, φ = 0) (κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E) :
    (pullbackColourMap hm s).map κ = 0 := by
  obtain ⟨i⟩ := nonempty_pullbackColourMap_id_iso hm BG
  let c : pullbackColourMap hm f ⋙ pullbackColourMap hm s ≅ 𝟭 _ :=
    eqToIso (pullbackColourMap_comp hm hs) ≪≫ i
  rw [← cancel_epi (ε (pullbackColourMap hm s)), ← cancel_mono (c.hom.app E), comp_zero, zero_comp]
  exact hE _

end Sections

section Orbit

omit [CharZero k] in
/-- The map of points of a quotient given by a map of algebras. -/
theorem nonempty_hom_quotientPoint (c : AffineCoaction k H R) {A B : CommAlgCat.{u} k}
    {κ : R →ₐ[k] A} {τ : R →ₐ[k] B} (φ : A →ₐ[k] B) (h : φ.comp κ = τ) :
    Nonempty (quotientPoint c A κ ⟶ quotientPoint c B τ) :=
  ⟨ActedFunctor.QuotientPoint.Hom.mk (A := affineAction c) (CommAlgCat.ofHom φ) 1
    (by subst h; rw [map_one]; rfl)⟩

omit [CharZero k] in
/-- Ideals that are carried by edges and vanish at a point `o` are the whole ring at most where the
ideal `I` is, if `I` has at most the zero `o`. -/
theorem map_eq_top_of_ker_le {o : R →ₐ[k] k} {I : Ideal R} (ho : RingHom.ker o ≤ I.radical)
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    (hJo : J (imagePoint ζ (quotientPoint c (.of k k) o)) = ⊥) {B : CommAlgCat.{u} k}
    {κ : R →ₐ[k] B} (hκ : J (imagePoint ζ (quotientPoint c B κ)) = ⊤) : I.map κ = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let L : CommAlgCat.{u} k := .of k (B ⧸ m)
  let q : B →ₐ[k] L := Ideal.Quotient.mkₐ k m
  have hq : (Algebra.ofId k L).comp o = q.comp κ := by
    ext r
    have h : r - algebraMap k R (o r) ∈ RingHom.ker o := by simp [RingHom.mem_ker]
    obtain ⟨n, hn⟩ := ho h
    have h' : q (κ (r - algebraMap k R (o r))) = 0 := Ideal.Quotient.eq_zero_iff_mem.2
      (hm.isPrime.mem_of_pow_mem n (map_pow κ _ n ▸ hIm (Ideal.mem_map_of_mem κ hn)))
    rw [map_sub, map_sub, sub_eq_zero, AlgHom.commutes, AlgHom.commutes] at h'
    exact h'.symm
  obtain ⟨a⟩ := nonempty_hom_quotientPoint c (B := L) q (rfl : q.comp κ = _)
  obtain ⟨b⟩ := nonempty_hom_quotientPoint c (A := .of k k) (B := L) (Algebra.ofId k L) hq
  have h := (hJ (imageEdge ζ b)).trans (hJ (imageEdge ζ a)).symm
  rw [hJo, hκ, Ideal.map_bot, Ideal.map_top] at h
  let x := discreteImage ζ (quotientPoint c L (q.comp κ))
  have : Nontrivial x.R := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  have := (CommAlgCat.algEquivOfIso x.ringIso).toEquiv.nontrivial
  exact bot_ne_top h

end Orbit

variable [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η) (hζ : IsAffineQuotient η c ζ f)
  {v : R →ₐ[k] k} {π : H →ₐc[k] P} {I : Ideal R} (hv : IsOpenOrbit c v π I)

include hη hζ hv

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- **On a cone the open orbit is where a section splits.** The section is not zero and lies in the
inverse image of a vector bundle on the classifying stack that has no sections; `o` is the vertex of
the cone. -/
theorem IsOpenOrbit.isSplitMono_iff [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hinj : Function.Injective (orbitMap c v)) {o : R →ₐ[k] k}
    (ho : orbitMap c o = (Algebra.ofId k H).comp o) (ho' : RingHom.ker o ≤ I.radical)
    {E : ColoursQCoh hm BG} (hE : toSkeleton E ∈ bundleClasses BG) (hE' : ∀ φ : 𝟙_ _ ⟶ E, φ = 0)
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E} (hκ : κ ≠ 0) (z : Z.points _⦋0⦌) :
    IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ) ↔
      z ∈ coveredPoints (D := Z) (𝟙 Z.obj) (fun _ : PUnit.{u + 2} =>
        ζ.left.app (op ⦋0⦌) (nerveEquiv.symm (quotientPoint c (.of k k) v))) := by
  obtain ⟨J, hJ, hJs, hJ₀⟩ := exists_pointIdeals_of_section
    (toSkeleton_pullbackColourMap hm f E ▸ pullbackClass_mem_bundleClasses f hE) κ
  have hJo : J (imagePoint ζ (quotientPoint c (.of k k) o)) ≠ ⊤ := fun h => by
    obtain ⟨s, hs, y, hy, ⟨d⟩⟩ := hζ.exists_section hη ho
    exact not_isSplitMono_of_comp (A := .of k k) s hy (map_eq_zero_of_comp_eq_id hs hE' κ)
      ((hJs _).1 (hJ d ▸ h ▸ Ideal.map_top _))
  refine (hJs z).symm.trans (hv.mem_coveredPoints_iff hζ hJ ?_ (fun B τ => map_eq_top_of_ker_le ho'
    hJ (eq_bot_of_isField (discreteImage ζ (quotientPoint c (.of k k) o)) (Field.toIsField k)
      hJo)) z).symm
  by_contra h
  exact hκ (hζ.eq_zero_of_orbitMap hη hH hinj hJ (fun z => (hJs z).1) hJ₀ (hJ₀ _
    (eq_bot_of_isField (discreteImage ζ (quotientPoint c (.of k k) v)) (Field.toIsField k) h)))

end MainEquivalence

end
