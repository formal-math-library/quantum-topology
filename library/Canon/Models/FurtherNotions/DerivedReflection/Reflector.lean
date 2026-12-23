import Canon.Lemmas.InfinityCat.DerivedColimit.ExtensionEdge
import Canon.Lemmas.InfinityCat.LocalObjects.Colimits
import Canon.Lemmas.InfinityCat.LocalObjects.ReflectionEdges
import Canon.Lemmas.FurtherNotions.DerivedReflection.ExtensionHorns
import Canon.Models.FurtherTheory.DerivedInfinityCategory.ChainLocalization

/-!
# The reflection of chain complexes onto fibrant ones

For a Grothendieck abelian category a monomorphic quasi-isomorphism into a fibrant complex is a
universal arrow, so the inclusion of the derived infinity-category in the differential graded
nerve of all chain complexes has a left adjoint `L`.  It inverts these arrows, and therefore the
map from the nerve of the category of chain complexes followed by `L` is a localisation at the
quasi-isomorphisms.  On fibrant complexes `L` is the identity up to equivalence.

See more: Lurie, *Higher algebra*, Propositions 1.3.5.13 and 1.3.5.15.

## Main results

* `FurtherNotions.DerivedReflection.exists_isLeftAdjoint_ι`: the left adjoint exists.
* `FurtherNotions.DerivedReflection.isLocalization_chains_comp`: the localisation.
* `FurtherNotions.DerivedReflection.natEquiv_fibrant_comp`: its restriction to the fibrant complexes.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherNotions.DerivedReflection

/-- A left adjoint of the inclusion of a full subcategory inverts its reflection edges. -/
theorem isInvertibleEdge_app_of_isReflectionEdge {C : SSet.{u}} [Quasicategory C]
    {P : Set (C _⦋0⦌)} {L : C ⟶ (InfinityCat.fullSubcomplex C P : SSet.{u})}
    (hL : IsLeftAdjoint L (InfinityCat.fullSubcomplex C P).ι) {x y : C _⦋0⦌} {e : Edge x y}
    (he : IsReflectionEdge P e) :
    (InfinityCat.fullSubcomplex C P : SSet.{u}).IsInvertibleEdge (L.app _ e.edge) := by
  obtain ⟨u, hu₀, hu₁, hu⟩ := hL
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let ι := (InfinityCat.fullSubcomplex C P).ι
  let f : C' ⟶ C' := ObjectProperty.homMk (𝟙 C)
  let g : C' ⟶ C' := ObjectProperty.homMk (L ≫ ι)
  obtain ⟨ex, hex, hx⟩ := hu x
  obtain ⟨ey, hey, hy⟩ := hu y
  have sq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk ey.toTruncated =
      HomotopyCategory.homMk ex.toTruncated ≫ HomotopyCategory.homMk (e.map (L ≫ ι)).toTruncated :=
    HoCat.square_congr (X := C)
      (HoCat.component_natural (C := C') (D := C') (f := f) (g := g) u hu₀ hu₁ e)
      rfl hey.symm hex.symm rfl
  have hloc : ∀ v : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌, ι.app _ v ∈ P := fun v =>
    (vertex_mem_fullSubcomplex_iff _).1 v.2
  have hP : IsReflectionEdge P (e.map (L ≫ ι)) := fun z hz =>
    (Function.Bijective.of_comp_iff' (hx.isReflectionEdge z hz) _).1
      (Eq.subst (motive := fun ψ => Function.Bijective ψ)
        (funext fun k => ((Category.assoc _ _ k).symm.trans (congrArg (· ≫ k) sq)).trans
          (Category.assoc _ _ k)) ((he z hz).comp (hy.isReflectionEdge z hz)))
  obtain ⟨I⟩ := hP.isInvertibleEdge (hloc _) (hloc _)
  exact (isInvertibleEdge_fullSubcomplex (P := P) (L.app _ e.edge)
    ⟨_, _, ⟨(I.ofEq rfl).homInvId⟩, ⟨(I.ofEq rfl).invHomId⟩⟩).nonempty_invStruct

variable {A : Type u} [Category.{v} A] [Abelian A]

variable (A) in
/-- The map from the nerve of the category of chain complexes to their differential graded
nerve. -/
abbrev chains : nerve (ChainComplex A ℤ) ⟶ dgNerve ℤ (ChainComplex A ℤ) :=
  nerveMap (EnrichedDGCategory.chainMapCycles A) ≫ nerveToDGNerve ℤ (ChainComplex A ℤ)

variable (A) in
/-- The objects of the differential graded nerve that are fibrant complexes. -/
abbrev fibrantObjects : Set ((dgNerve ℤ (ChainComplex A ℤ)) _⦋0⦌) :=
  {x | IsFibrantComplex A (DGNerve.Simplex.obj x 0)}

variable (A) in
/-- The inclusion of the derived infinity-category. -/
abbrev inclusion : derivedInfinityCategory A ⟶ dgNerve ℤ (ChainComplex A ℤ) :=
  (InfinityCat.fullSubcomplex _ (fibrantObjects A)).ι

/-- The edge of a chain map. -/
def chainsEdge {M N : ChainComplex A ℤ} (φ : M ⟶ N) :
    Edge ((chains A).app _ (nerveEquiv.symm M)) ((chains A).app _ (nerveEquiv.symm N)) :=
  (nerve.homEquiv.symm φ).map (chains A)

/-- A fibrant complex as an object of the derived infinity-category. -/
def ofFibrant (Q : ChainComplex A ℤ) (hQ : IsFibrantComplex A Q) :
    (InfinityCat.fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ)) (fibrantObjects A) :
      SSet.{max u v}) _⦋0⦌ :=
  ⟨(chains A).app _ (nerveEquiv.symm Q), fun _ => hQ⟩

/-- A monomorphic quasi-isomorphism into a fibrant complex is a universal arrow to the derived
infinity-category. -/
theorem isUniversalArrow_chainsEdge {M Q : ChainComplex A ℤ} (i : M ⟶ Q) [Mono i] [QuasiIso i]
    (hQ : IsFibrantComplex A Q) :
    IsUniversalArrow (InfinityCat.fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
      (fibrantObjects A)).ι (d := ofFibrant Q hQ) (chainsEdge i) :=
  FillsInitialHorns.isUniversalArrow (fillsInitialHorns_of_isExtensionEdge
    (P := {M | IsFibrantComplex A M}) fun _ hV => isExtensionEdge_of_mono_quasiIso i hV)

variable (A) in
/-- **The derived infinity-category is a reflective part** of the differential graded nerve of all
chain complexes of a Grothendieck abelian category. -/
theorem exists_isLeftAdjoint_ι [IsGrothendieckAbelian.{w} A] :
    ∃ L : dgNerve ℤ (ChainComplex A ℤ) ⟶ derivedInfinityCategory A,
      IsLeftAdjoint L (inclusion A) := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  let C : SSet.QCat.{max u v} := ⟨dgNerve ℤ (ChainComplex A ℤ), inferInstance⟩
  let D : SSet.QCat.{max u v} := ⟨derivedInfinityCategory A, inferInstance⟩
  let G : D ⟶ C := ObjectProperty.homMk (inclusion A)
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects G fun c => by
    obtain ⟨M, rfl⟩ : ∃ M, (chains A).app (op ⦋0⦌) (nerveEquiv.symm M) = c :=
      ⟨DGNerve.Simplex.obj c 0, DerivedRectification.simplex_zero_ext (funext fun i => by
        obtain rfl := Fin.fin_one_eq_zero i
        rfl)⟩
    have := (hη M).1
    have := (hη M).2
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow
      (isUniversalArrow_chainsEdge (η.app M) (R.obj M).property)⟩
  exact ⟨L.hom, hL⟩

variable {L : dgNerve ℤ (ChainComplex A ℤ) ⟶ derivedInfinityCategory A}
  (hL : IsLeftAdjoint L (inclusion A))

include hL

open CobordismGeneral.Localisation

/-- On fibrant complexes a left adjoint of the inclusion is the identity, up to equivalence: the
map from their nerve is the one to the derived infinity-category. -/
theorem natEquiv_fibrant_comp :
    NatEquiv (nerveMap (IsFibrantComplex A).ι ≫ chains A ≫ L) (derivedOfFibrant A) := by
  have h : NatEquiv (inclusion A ≫ L) (𝟙 _) :=
    natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_ι_comp hL).symm
  have e : nerveMap (IsFibrantComplex A).ι ≫ chains A = derivedOfFibrant A ≫ inclusion A :=
    (Subcomplex.lift_ι _ _).symm
  have h' := natEquiv_comp_left (derivedOfFibrant A) h
  rwa [Category.comp_id, ← Category.assoc, ← e, Category.assoc] at h'

/-- **The map through a left adjoint is a localisation** of the nerve of the category of chain
complexes at the quasi-isomorphisms. -/
theorem isLocalization_chains_comp [IsGrothendieckAbelian.{w} A] :
    IsLocalization (chains A ≫ L)
      {e | QuasiIso (show ComposableArrows (ChainComplex A ℤ) 1 from e).hom} := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  let T : MorphismProperty (ChainComplex A ℤ) := fun M N φ =>
    (derivedInfinityCategory A).IsInvertibleEdge ((chains A ≫ L).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ))
  have hη' : ∀ M, T (η.app M) := fun M => by
    have := (hη M).1
    have := (hη M).2
    exact isInvertibleEdge_app_of_isReflectionEdge hL
      (isUniversalArrow_chainsEdge (η.app M) (R.obj M).property).isReflectionEdge
  have hT : ∀ e : (nerve (ChainComplex A ℤ)) _⦋1⦌, nerveEdges T e →
      (derivedInfinityCategory A).IsInvertibleEdge ((chains A ≫ L).app (op ⦋1⦌) e) := fun e he => by
    have h : ComposableArrows.mk₁ (e : ComposableArrows (ChainComplex A ℤ) 1).hom = e :=
      ComposableArrows.mk₁_hom e
    rw [← h]
    exact he
  have h₁ : NatEquiv (chains A ≫ L)
      (nerveMap R ≫ nerveMap (IsFibrantComplex A).ι ≫ chains A ≫ L) := by
    have h := natEquiv_nerveMap_comp_of_app hT η hη'
    have h₂ : nerveMap (R ⋙ (IsFibrantComplex A).ι) ≫ chains A ≫ L =
        nerveMap R ≫ nerveMap (IsFibrantComplex A).ι ≫ chains A ≫ L := rfl
    have h₃ : nerveMap (𝟭 (ChainComplex A ℤ)) ≫ chains A ≫ L = chains A ≫ L := rfl
    rwa [h₂, h₃] at h
  have hr : ∀ ⦃X Y : ChainComplex A ℤ⦄ (f : X ⟶ Y), QuasiIso f → QuasiIso (R.map f).hom :=
    fun X Y f _ => by
      have := (hη X).2
      have := (hη Y).2
      have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
      have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
      exact quasiIso_of_comp_left (η.app X) _
  let β : 𝟭 (IsFibrantComplex A).FullSubcategory ⟶ (IsFibrantComplex A).ι ⋙ R :=
    { app := fun X => ObjectProperty.homMk (η.app X.obj)
      naturality := fun X Y f => by ext : 1; exact η.naturality f.hom }
  have hloc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.down ℤ)))
      (nerveMap R ≫ derivedOfFibrant A) :=
    isLocalizationAt_nerveMap_comp_of_deformation (isLocalizationAt_derivedOfFibrant A) R
      (IsFibrantComplex A).ι hr (fun _ _ _ h => h) η (fun M => (hη M).2) β fun X => (hη X.obj).2
  have h₂ : NatEquiv (nerveMap R ≫ derivedOfFibrant A) (chains A ≫ L) :=
    natEquiv_symm (natEquiv_trans h₁ (natEquiv_comp_left _ (natEquiv_fibrant_comp hL)))
  exact isLocalization_of_isLocalizationAt_mem
    (isLocalizationAt_of_natEquiv inferInstance inferInstance hloc h₂)

end FurtherNotions.DerivedReflection
