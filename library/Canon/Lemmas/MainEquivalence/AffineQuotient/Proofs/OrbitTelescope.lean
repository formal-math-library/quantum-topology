import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourEquivalence
import Canon.Lemmas.MainEquivalence.AffineQuotient.Couniversal
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitSections
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.SectionTelescope
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles

/-!
# Functions on an orbit as a telescope of bundles

Let `κ` be a section of the bundle of an irreducible representation on `Z`, and let the part of `Z`
where `κ` splits be the classifying stack of a group `P`.  If the functions on an affine scheme with
an action of `P` are the union of the inverse images of bundles `E n` on `Z`, then the functions on
its quotient by `P` are the inverse image of the telescope of the `E n` along `κ` and products.

## Main results

* `MainEquivalence.exists_couniversal_of_orbit`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated Triangulated.CompactThick Opposite
  Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.DerivedFoundations Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k} [IsAlgClosed k] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {BG BP : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {P : Type u} [CommRing P]
  [HopfAlgebra k P] [Algebra.FiniteType k P] {ηP : classifyingPoints k P ⟶ BP.obj}

/-- **Functions on an orbit as a telescope**: `hi` says that the functions on `Z'` are those of the
representation `functionComodule c`, which is the union of the representations `W n`. -/
theorem exists_couniversal_of_orbit (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) (hP : IsClassifyingStack k P ηP) {V₁ : FDComod.{u, u} k H}
    [Simple V₁] {V : ℕ → FDComod.{u, u} k H} {E₁ : ColoursQCoh hm BG} {E : ℕ → ColoursQCoh hm BG}
    (hE₁ : IsRepresentationClass η (degreeZero V₁) (toSkeleton E₁))
    (hE : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (E n)))
    {p : ∀ n, E₁ ⊗ E n ⟶ E (n + 1)} (hp : ∀ n, p n ≠ 0) {f : Z ⟶ BG}
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E₁} {S : Set (Z.points _⦋0⦌)}
    (hS : ∀ x y, SSet.Edge x y → x ∈ S → y ∈ S)
    (hκ : ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {T : ColoursQCoh hm Z} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (E n)) fun n =>
      (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) E₁ (E n) ≫
        (pullbackColourMap hm f).map (p n)) a b ∈ distTriang (ColoursQCoh hm Z))
    {t : BP ⟶ subprestack Z hS} (ht : InfinityCat.IsEquivalence (Hom.points t))
    {R : Type u} [CommRing R] [Algebra k R] {c : AffineCoaction k P R}
    {W : ℕ → Comod.{u, u, u} k P} (hW : ∀ n, IsRepresentationClass ηP (inDegreeZero (W n))
      (pullbackClass (t ≫ subprestackMap Z hS ≫ f) (toSkeleton (E n))))
    {q : ∀ n, W n ⟶ functionComodule c} (hq : ∀ n, Mono (q n))
    {w : ∀ n, W n ⟶ W (n + 1)} (hw : ∀ n, w n ≫ q (n + 1) = q n)
    (hQ : ∀ r : R, ∃ n, r ∈ LinearMap.range (Comod.Hom.toLinearMap (q n)))
    (hw' : ∀ n (w' : W n ⟶ W (n + 1)), ∃ a : k, w' = a • w n) {BM Z' : Prestack k} {i' : Z' ⟶ BP}
    (hi : ∀ {F : (QCoh BP : SSet.{u + 1}) _⦋0⦌},
      IsRepresentationClass ηP (inDegreeZero (functionComodule c)) (sheafClass F) →
        ∃ α : (sheafPullback i').obj (hoObj F) ⟶ Tori.unitSheaf Z',
          ∀ M, Function.Bijective fun φ : M ⟶ hoObj F => (sheafPullback i').map φ ≫ α)
    {e : BM ⟶ Z'} (he : InfinityCat.IsEquivalence (Hom.points e)) {i : BM ⟶ BP} (hi' : e ≫ i' = i) :
    ∃ α : (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).obj T ⟶ 𝟙_ _, ∀ N,
      Function.Bijective fun φ : N ⟶ T =>
        (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).map φ ≫ α := by
  have := isEquivalence_pullbackColourMap hm t ht
  have := isEquivalence_pullbackColourMap hm e he
  have h₁ := bijective_map_of_telescope (hm := hm) (E := (pullbackColourMap hm f).obj E₁) (by
    rw [RK1.toSkeleton_pullbackColourMap]
    exact pullbackClass_mem_bundleClasses f (mem_bundleClasses_of_isRepresentationClass hη hE₁)) κ
      hS hκ _ hT
  obtain ⟨s, -⟩ := exists_isTrivialTorsorPoint k P (isEquivalence_toAnimated k) ηP
  have h₂ := isRepresentationClass_of_products hH hη hP hE₁ hE hp hT (g := t ≫ subprestackMap Z hS)
    (map_ne_zero_of_isSplitMono s _ ((hκ _).1 ((vertex_mem_fullSubcomplex_iff _).1
      ((Hom.points (s ≫ t)).app _ (groundPoint k).1.1).2))) hW hq hw hQ hw'
  obtain ⟨F, hF⟩ := exists_sheafClass_eq
    (toSkeleton ((pullbackColourMap hm (t ≫ subprestackMap Z hS)).obj T))
  obtain ⟨α, hα⟩ := exists_couniversal_colours i' (hi (hF ▸ h₂)) hF.symm
  obtain ⟨β, hβ⟩ := exists_couniversal_of_bijective_map
    (pullbackColourMapComp hm i' (t ≫ subprestackMap Z hS))
    (bijective_map_of_comp_equivalence (pullbackColourMapComp hm t (subprestackMap Z hS)) h₁) hα
  rw [← hi', Category.assoc]
  exact exists_couniversal_of_comp_equivalence (pullbackColourMapComp hm e _)
    (Functor.Monoidal.εIso _).symm hβ

end MainEquivalence

end
