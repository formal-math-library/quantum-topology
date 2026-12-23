import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.InverseLattices
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeSupport
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeVariety

/-!
# The crystal of a weight at the lattices of inverse loops

Over an open part of a scheme of lattices that come from a loop, the lattices of the inverse loop
give a map to the ambient scheme.  The inverse image of the crystal of a weight is a shifted
structure sheaf near some point of the variety of the opposite weight.

## Main definitions and results

* `SatakeTheory.HeckeSlices.HasLoop.inverse`: the lattices of the inverse loop.
* `SatakeTheory.HeckeSlices.typeCrystal`: the inverse image of a crystal.
* `SatakeTheory.HeckeSlices.exists_typeCrystal_retract`: the structure sheaf.
-/

noncomputable section

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsTheory HopfAlgebra SatakeTheory.Transforms LanglandsStatement.PuncturedDiscData
open SatakeTheory.OneLabel (IsLoopClass ambientSmooth classWindow classWindow_eq_iff
  classWindow_left hasLevel_iff_isBounded map_classWindow map_loopTorsorClass windowPoint)
open SatakeTheory.OpenWindow (isLoopClass_loopTorsorClass)
open LanglandsTheory (loopTranslation)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open FurtherNotions.SchubertVariety (isBounded_loopTranslation_iff)

namespace SatakeTheory.HeckeSlices

section Loop

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {A : CommAlgCat.{u} k} {g : LoopGroup k H A}

/-- Loops of a level have inverses of this level. -/
theorem isLoopClass_inv (h : IsLoopClass ρ N (loopTorsorClass k H A g)) :
    IsLoopClass ρ N (loopTorsorClass k H A g⁻¹) :=
  have h' := isLoopClass_loopTorsorClass.1 h
  isLoopClass_loopTorsorClass.2 ⟨h'.2, (inv_inv g).symm ▸ h'.1⟩

end Loop

section Inverse

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {Γ : Over (Spec (CommRingCat.of k))}
  {i : Γ ⟶ ρ.latticeAmbient N k} {U : Γ.left.Opens}

/-- **The lattices of the inverse loop** over a part with a loop. -/
def HasLoop.inverse (hU : HasLoop i U) : openPart U ⟶ ρ.latticeAmbient N k :=
  hU.choose_spec.choose.inv ≫
    classWindow (isLoopClass_inv hU.choose_spec.choose_spec.choose_spec.choose)

/-- At each point of the part there is a loop with this lattice and that of the inverse. -/
theorem HasLoop.exists_loop (hU : HasLoop i U) {A : CommAlgCat.{u} k}
    (y : testScheme A ⟶ openPart U) :
    ∃ (g : LoopGroup k H A) (h : IsLoopClass ρ N (loopTorsorClass k H A g)),
      classWindow h = y ≫ openPartι U ≫ i ∧ classWindow (isLoopClass_inv h) = y ≫ hU.inverse := by
  let e := hU.choose_spec.choose
  let g := hU.choose_spec.choose_spec.choose
  have h : IsLoopClass ρ N (loopTorsorClass k H hU.choose g) :=
    hU.choose_spec.choose_spec.choose_spec.choose
  have hg : classWindow h = e.hom ≫ openPartι U ≫ i :=
    hU.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨φ, hφ⟩ : ∃ φ : hU.choose ⟶ A, testHom φ = y ≫ e.inv := by
    obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective (y ≫ e.inv)
    exact ⟨CommAlgCat.ofHom φ, hφ⟩
  have key (g : LoopGroup k H hU.choose) (h : IsLoopClass ρ N (loopTorsorClass k H hU.choose g))
      (h' : IsLoopClass ρ N (loopTorsorClass k H A
        (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g))) :
      classWindow h' = testHom φ ≫ classWindow h :=
    ((map_classWindow h φ).trans ((classWindow_eq_iff _ _).2 (map_loopTorsorClass φ g))).symm
  have h₁ : IsLoopClass ρ N (loopTorsorClass k H A
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g)) :=
    map_loopTorsorClass φ g ▸ h.map φ
  refine ⟨_, h₁, (key g h h₁).trans ?_, ?_⟩
  · rw [hg, hφ, Category.assoc, Iso.inv_hom_id_assoc]
  · have h₂ := key g⁻¹ (isLoopClass_inv h) (by rw [map_inv]; exact isLoopClass_inv h₁)
    rw [HasLoop.inverse, ← Category.assoc, ← hφ, ← h₂]
    exact (classWindow_eq_iff _ _).2 (by rw [map_inv])

end Inverse

/-- Each point of a scheme over the field is the value of a map from a field. -/
theorem exists_testScheme_apply_eq {k : Type u} [Field k] {Q : Over (Spec (CommRingCat.of k))}
    (y : Q.left) : ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
      (u : testScheme (CommAlgCat.of k K) ⟶ Q), ∀ t, u.left t = y := by
  let f : CommRingCat.of k ⟶ Q.left.residueField y :=
    Spec.preimage (Q.left.fromSpecResidueField y ≫ Q.hom)
  let : Algebra k (Q.left.residueField y) := f.hom.toAlgebra
  exact ⟨Q.left.residueField y, inferInstance, this, Over.homMk (Q.left.fromSpecResidueField y)
    (Spec.map_preimage _).symm, fun t => Scheme.fromSpecResidueField_apply y t⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {ρ : MatrixRealisation k H} {N : ℕ}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)) (I : DModule (ambientSmooth ρ N).obj)

/-- The crystal of a module at the lattices of the inverse loop. -/
abbrev typeCrystal {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k}
    {U : Γ.left.Opens} (hU : HasLoop i U) : Transforms.Crystals (schemePoints (openPart U)) :=
  (Crystals.pull (schemeMap hU.inverse)).obj (latticeCrystal N E I)

variable {E I} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **The crystal of a weight at the inverse lattices** of the opposite weight is a shifted
structure sheaf on an open part. -/
theorem exists_typeCrystal_retract [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (hE : AreComparisons E) (hI : ρ.IsIntersectionCohomology T N l I.obj)
    {U : (schubertScheme T ρ N (-l)).left.Opens} [Nonempty U]
    (hU : HasLoop (schubertι T ρ N (-l)) U) :
    ∃ (O : (openPart U).left.Opens) (_ : Nonempty O) (n : ℤ), Nonempty (Retract
      ((𝟙_ (Transforms.Crystals _))⟦n⟧) ((openPull O).obj (typeCrystal E I hU))) := by
  have hb : ρ.IsBounded N (loopTranslation T (-l) k) := by
    rw [loopTranslation_neg, ρ.isBounded_iff N, inv_inv]
    exact fun j => ((ρ.isBounded_iff N).1 ((isBounded_loopTranslation_iff T ρ).2 hI.1) j).symm
  have := isIntegral_schubertScheme T hH ((isBounded_loopTranslation_iff T ρ).1 hb)
  -- the points over the orbit
  let i := schubertι T ρ N (-l)
  obtain ⟨W, hW⟩ : ∃ W : (schubertScheme T ρ N (-l)).left.Opens,
      ∀ x, x ∈ W ↔ i.left x ∈ ρ.schubertCell T N (-l) :=
    ⟨i.left ⁻¹ᵁ ⟨_, isClosed_closure.isOpen_compl⟩, fun x =>
      (and_iff_right ((range_schubertι T ρ N (-l)).subset ⟨x, rfl⟩)).symm⟩
  have hWn : (W : Set (schubertScheme T ρ N (-l)).left).Nonempty := by
    have h := (range_subset_iff_of_field _).1 ((range_windowPoint_subset_cell_iff T (l := -l)
      (hasLevel_iff_isBounded.2 hb) hH).2 ⟨1, 1, by simp⟩)
    obtain ⟨x, hx⟩ := (range_schubertι T ρ N (-l)).superset h.1
    exact ⟨x, (hW x).2 (hx ▸ h)⟩
  obtain ⟨x, hxU, hxW⟩ := nonempty_preirreducible_inter U.isOpen W.isOpen
    (Set.nonempty_coe_sort.1 ‹_›) hWn
  -- the inverse loops
  have hinv (y : (openPart U).left) (hy : (openPartι U).left y ∈ W) :
      hU.inverse.left y ∈ ρ.schubertCell T N l := by
    obtain ⟨K, _, _, u, hu⟩ := exists_testScheme_apply_eq y
    obtain ⟨g, h, h₁, h₂⟩ := hU.exists_loop u
    have hg := isLoopClass_loopTorsorClass.1 h
    have hg' := isLoopClass_loopTorsorClass.1 (isLoopClass_inv h)
    have e₁ : windowPoint hg = (u ≫ openPartι U ≫ i).left :=
      (classWindow_left h hg rfl).symm.trans (congrArg Over.Hom.left h₁)
    have e₂ : windowPoint hg' = (u ≫ hU.inverse).left :=
      (classWindow_left _ hg' rfl).symm.trans (congrArg Over.Hom.left h₂)
    have e₃ (t) : windowPoint hg t = i.left ((openPartι U).left y) :=
      (congrArg (fun f : Spec (.of K) ⟶ (ρ.latticeAmbient N k).left => f t) e₁).trans
        (congrArg (fun z => i.left ((openPartι U).left z)) (hu t))
    have e₄ (t) : windowPoint hg' t = hU.inverse.left y :=
      (congrArg (fun f : Spec (.of K) ⟶ (ρ.latticeAmbient N k).left => f t) e₂).trans
        (congrArg hU.inverse.left (hu t))
    exact e₄ (IsLocalRing.closedPoint K) ▸ (range_windowPoint_inv_subset_cell T hg hg' hH).2
      (Set.range_subset_iff.2 fun t => (e₃ t).symm ▸ (hW _).1 hy) ⟨_, rfl⟩
  obtain ⟨V, n, hxV, hV⟩ := exists_pull_latticeCrystal_iso hE hI (hinv ⟨x, hxU⟩ hxW)
  let O : (openPart U).left.Opens := (openPartι U).left ⁻¹ᵁ W ⊓ hU.inverse.left ⁻¹ᵁ V
  have : LocallyOfFiniteType (openPart O).hom := by
    have := ρ.isProper_latticeAmbient N k
    exact inferInstanceAs (LocallyOfFiniteType (O.ι ≫ U.ι ≫ (schubertScheme T ρ N (-l)).hom))
  have : IsReduced (openPart O).left := isReduced_of_isOpenImmersion (O.ι ≫ U.ι)
  obtain ⟨e⟩ := hV (openPartι O ≫ hU.inverse) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨hinv _ y.2.1, y.2.2⟩)
  refine ⟨O, ⟨⟨⟨x, hxU⟩, hxW, hxV⟩⟩, n, ⟨.ofIso (e.symm ≪≫ eqToIso ?_)⟩⟩
  exact Functor.congr_obj (Crystals.pull_comp (schemeMap (openPartι O)) (schemeMap hU.inverse)) _

end SatakeTheory.HeckeSlices

end
