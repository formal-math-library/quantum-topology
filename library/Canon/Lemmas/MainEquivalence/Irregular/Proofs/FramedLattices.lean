import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopImage
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Crystals on the affine Grassmannian with parameters, on lattices

The loops of a given level, with parameters in a scheme `Z`, cover a closed part of the product of
the ambient scheme of their lattices with `Z`.  So crystals that live on them are crystals on this
product, with the same direct images to `Z`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.framedOver`: the affine Grassmannian with parameters.
* `SatakeTheory.MainEquivalence.latticeOver`: the lattices of loops and the parameters.
* `SatakeTheory.MainEquivalence.coversLocus_latticeOver`: they cover a closed part of the product.
* `SatakeTheory.MainEquivalence.exists_universal_latticeOver`: crystals and their direct images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry LanglandsTheory
  MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap restrictPoints restrictPointsι
  valueAt deRhamMap valueAt_naturality toFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (zeroCrystals avoiding CutOut)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (Z : Over (Spec (CommRingCat.of k)))

/-- The points of the affine Grassmannian with parameters in a scheme. -/
abbrev framedOver (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (Z : Over (Spec (CommRingCat.of k))) : ClassicalPrestack k :=
  (framedChains k H 1).prod (ofFunctor ((Scheme.schemePoints (.of k)).obj Z))

variable {Z} in
/-- The point of a loop and a parameter. -/
def pointOver {S : CommAlgCat.{u} k} (g : LoopGroup k H S) (z : testScheme S ⟶ Z) :
    (framedOver k H Z).obj where
  fst := (⟨S, fun _ => g⟩ : FramedChain k H 1)
  snd := ⟨S, z⟩
  iso := Iso.refl _
  isHomLift := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 S)

variable (ρ : MatrixRealisation k H) (N : ℕ)

/-- The points with a loop of given level. -/
def levelOver : ObjectProperty (framedOver k H Z).obj := fun P => lineLevel ρ N P.fst

variable {Z ρ N} in
/-- Maps of points keep the level of the loop. -/
theorem levelOver_of_hom {P Q : (framedOver k H Z).obj} (f : P ⟶ Q) (h : levelOver Z ρ N P) :
    levelOver Z ρ N Q :=
  lineLevel_of_hom f.fst h

/-- The points over the scheme with a loop of given level. -/
abbrev latticesOver : ClassicalPrestack k :=
  restrictPoints (framedOver k H Z) (levelOver Z ρ N) levelOver_of_hom

variable {Z ρ N} in
/-- The lattice of the loop and the parameter. -/
def latticeAt (a : (latticesOver Z ρ N).obj) :
    testScheme ((latticesOver Z ρ N).p.obj a) ⟶ ρ.latticeAmbient N k ⊗ Z :=
  lift ((framedLinePoint ρ N).app ⟨a.obj.fst, a.property⟩) (valueAt (prodSnd _ _) a.obj)

variable {Z ρ N} in
/-- The lattice and the parameter at the point of a loop. -/
theorem latticeAt_pointOver {S : CommAlgCat.{u} k} {g : LoopGroup k H S} (hg : HasLevel ρ N g)
    (z : testScheme S ⟶ Z) :
    latticeAt (Z := Z) ⟨pointOver g z, hg⟩ = lift (loopPointOver hg) z := by
  refine congrArg (lift _) ?_
  exact Functor.map_id_apply ((Scheme.schemePoints (.of k)).obj Z) _ _

/-- Maps to the points of a functor over a map of algebras. -/
theorem exists_hom_of_map_eq {F : CommAlgCat.{u} k ⥤ Type u} {x y : F.Elements}
    {A B : CommAlgCat.{u} k} {p : x.1 = A} {q : y.1 = B} {g : A ⟶ B}
    (h : F.map g (F.map (eqToHom p) x.2) = F.map (eqToHom q) y.2) :
    ∃ ψ : x ⟶ y, (ofFunctor F).p.IsHomLift g ψ := by
  obtain ⟨A, a⟩ := x
  obtain ⟨B, b⟩ := y
  subst p q
  simp only [eqToHom_refl, Functor.map_id_apply] at h
  exact ⟨CategoryOfElements.homMk _ _ g h, IsHomLift.map (ofFunctor F).p
    (CategoryOfElements.homMk (⟨A, a⟩ : F.Elements) ⟨B, b⟩ g h)⟩

/-- Maps of pairs of maps. -/
theorem comp_lift_eq_lift_iff {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {R S T Z : C} {g : S ⟶ R} {u : R ⟶ T} {z : R ⟶ Z} {u' : S ⟶ T} {z' : S ⟶ Z} :
    g ≫ lift u z = lift u' z' ↔ g ≫ u = u' ∧ g ≫ z = z' := by
  rw [comp_lift, CartesianMonoidalCategory.hom_ext_iff]
  simp

/-- **Maps of points are maps of lattices and parameters.** -/
theorem existsUnique_hom_of_latticeAt {a b : (latticesOver Z ρ N).obj}
    (g : (latticesOver Z ρ N).p.obj a ⟶ (latticesOver Z ρ N).p.obj b)
    (h : testHom g ≫ latticeAt a = latticeAt b) :
    ∃! f : a ⟶ b, (latticesOver Z ρ N).p.map f = g := by
  obtain ⟨h₁, h₂⟩ := comp_lift_eq_lift_iff.1 h
  obtain ⟨φ, hφ⟩ := (bijective_map_framedLinePoint (ρ := ρ) (N := N) ⟨a.obj.fst, a.property⟩
    ⟨b.obj.fst, b.property⟩).2 ⟨g, h₁⟩
  obtain ⟨ψ, hψ⟩ := exists_hom_of_map_eq (F := (Scheme.schemePoints (.of k)).obj Z)
    (p := (prodSnd (framedChains k H 1) _).w_obj a.obj)
    (q := (prodSnd (framedChains k H 1) _).w_obj b.obj) h₂
  have hφ' : (framedChains k H 1).p.map φ.hom = g := congrArg Subtype.val hφ
  obtain ⟨f, hf, hf'⟩ := exists_prod_hom_of_isHomLift (P := a.obj) (Q := b.obj) g φ.hom ψ
    (hφ' ▸ IsHomLift.map _ φ.hom) hψ
  refine ⟨ObjectProperty.homMk f, (congrArg (framedChains k H 1).p.map hf).trans hφ', fun f' e =>
    ObjectProperty.hom_ext _ (ClassicalPrestack.FiberProductPoint.Hom.ext ?_ ?_)⟩
  · exact FramedChain.Hom.ext (e.trans (hφ'.symm.trans (congrArg _ hf.symm)))
  · obtain rfl : (framedChains k H 1).p.map f'.hom.fst = g := e
    have h₃ := ClassicalPrestack.FiberProductPoint.isHomLift_snd f'.hom
    have key {A B : CommAlgCat.{u} k} {g : A ⟶ B} {x y : (ofFunctor
        ((Scheme.schemePoints (.of k)).obj Z)).obj} {ψ ψ' : x ⟶ y}
        (h : (ofFunctor _).p.IsHomLift g ψ) (h' : (ofFunctor _).p.IsHomLift g ψ') : ψ = ψ' :=
      CategoryOfElements.ext _ _ _ ((IsHomLift.fac' (ofFunctor _).p g ψ).trans
        (IsHomLift.fac' (ofFunctor _).p g ψ').symm)
    exact (key h₃ hψ).trans hf'.symm

/-- Lattices and parameters are natural. -/
theorem map_latticeAt {a b : (latticesOver Z ρ N).obj} (f : a ⟶ b) :
    testHom ((latticesOver Z ρ N).p.map f) ≫ latticeAt a = latticeAt b :=
  comp_lift_eq_lift_iff.2 ⟨(framedLinePoint ρ N).map_app (x := ⟨a.obj.fst, a.property⟩)
    (y := ⟨b.obj.fst, b.property⟩) (ObjectProperty.homMk f.hom.fst), valueAt_naturality (prodSnd
      (framedChains k H 1) (ofFunctor ((Scheme.schemePoints (.of k)).obj Z))) f.hom⟩

/-- The product of the lattice of a loop of given level and the parameter. -/
def latticeOver : (latticesOver Z ρ N).toBasedCategory ⥤ᵇ
    (ofFunctor ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k ⊗ Z))).toBasedCategory :=
  toFunctor latticeAt (map_latticeAt Z ρ N)

/-- The parameters of lattices of loops. -/
theorem latticeOver_comp :
    (latticeOver Z ρ N).comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map (snd _ Z))) =
      (restrictPointsι (framedOver k H Z) (levelOver Z ρ N) levelOver_of_hom).comp
        (prodSnd (framedChains k H 1) _) :=
  toFunctor_comp_ofFunctorMap (map_latticeAt Z ρ N) _ fun a =>
    (ClassicalPrestack.valueAt_comp _ _ a).trans
      ((Functor.map_id_apply _ _ _).trans (lift_snd _ _).symm)

variable {Z ρ N}

/-- **The points of lattices and parameters** have the same maps. -/
theorem bijective_map_latticeOver (a b : (latticesOver Z ρ N).obj) :
    Function.Bijective ((latticeOver Z ρ N).map : (a ⟶ b) → _) := by
  refine Function.bijective_iff_existsUnique _ |>.2 fun y => ?_
  obtain ⟨f, hf, hu⟩ := existsUnique_hom_of_latticeAt Z ρ N y.1 y.2
  exact ⟨f, CategoryOfElements.ext _ _ _ hf, fun f' hf' => hu _ (congrArg (·.1) hf')⟩

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

variable (Z ρ N) in
/-- The points of the product over the limits of lattices of loops of the level. -/
def latticeLocusOver : Set (ρ.latticeAmbient N k ⊗ Z).left :=
  (fst (ρ.latticeAmbient N k) Z).left ⁻¹' latticeLocus ρ N N

include hH P in
/-- **Loops of given level with parameters** cover the closed part of the product. -/
theorem coversLocus_latticeOver : CoversLocus (latticeOver Z ρ N)
    {x | pointRange x ⊆ latticeLocusOver Z ρ N} where
  mem b _ := by
    rintro _ ⟨p, rfl⟩
    refine range_loopPointOver_subset hH P b.property le_rfl ⟨p, ?_⟩
    exact (congrArg (fun f : testScheme _ ⟶ _ => f.left p) (lift_fst _ _)).symm
  exists_smooth x hx hred p := by
    have : _root_.IsReduced x.1 := hred
    obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_lattice hH P le_rfl (R := x.1) (x.2 ≫ fst _ _) (by
      rintro _ ⟨t, rfl⟩
      exact hx ⟨t, rfl⟩) p
    let m : x.1 ⟶ CommAlgCat.of k (Localization.Away f) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k x.1 (Localization.Away f))
    have hm : (algebraMap x.1 (Localization.Away f)).Smooth :=
      RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)
    refine ⟨⟨pointOver g (testHom m ≫ x.2 ≫ snd _ _), hg⟩, ⟨m, ?_⟩, hm,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf⟩
    refine Eq.trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) (latticeAt_pointOver hg _).symm
    · exact (Category.assoc _ _ _).trans (e.symm.trans (lift_fst _ _).symm)
    · exact (Category.assoc _ _ _).trans (lift_snd _ _).symm

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The points of given level are cut out. -/
theorem cutOut_levelOver : CutOut (framedOver k H Z) {P | levelOver Z ρ N P}
    ((prodFst (framedChains k H 1) _).obj ⁻¹' avoiding _ {P | lineLevel ρ N P}) := by
  have h := cutOut_ofLevel (T := framedChains k H 1) (FramedChain.chain k H 1) ρ N 0 1
  have e : {P | lineLevel ρ N P} =
    {P | ofLevel (T := framedChains k H 1) (FramedChain.chain k H 1) ρ N 0 1 P} :=
      Set.ext fun _ => lineLevel_iff
  rw [← e] at h
  exact fun a ha => (h a.fst ha).imp fun _ ht b φ hb => ht b.fst φ.fst hb

include hH P in
/-- **Crystals on the affine Grassmannian with parameters** that are supported on the loops of a
level, with the action of an algebra, are crystals on the product of lattices and parameters. -/
theorem exists_universal_latticeOver [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] {A : Type*} [Semiring A] [Algebra k A]
    {M : StableHomotopy (isStableCategory_qcoh (framedOver k H Z).deRham)} (α : A →ₐ[k] End M)
    (hM : ZeroOver (avoiding _ {P | levelOver Z ρ N P}) M)
    {V : SchemeCrystals Z} (β : A →ₐ[k] End V)
    {η : M ⟶ (hoPull (deRhamMap (prodSnd (framedChains k H 1) _))).obj V}
    (hη : (hoPull (deRhamMap (prodSnd (framedChains k H 1) _))).IsUniversalArrowTo η)
    (hαβ : ∀ r, (α r : M ⟶ M) ≫ η =
      η ≫ (hoPull (deRhamMap (prodSnd (framedChains k H 1) _))).map (β r : V ⟶ V)) :
    ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ Z)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ Z)).obj V)
      (j : (hoPull (deRhamMap (latticeOver Z ρ N))).obj E ≅
        (hoPull (deRhamMap (restrictPointsι _ _ levelOver_of_hom))).obj M),
      vanishesOff (ρ.latticeAmbient N k ⊗ Z) (latticeLocusOver Z ρ N) E ∧
        (schemeInverse (snd _ Z)).IsUniversalArrowTo ε ∧
        (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ Z)).map (β r : V ⟶ V)) ∧
        ∀ r, (hoPull _).map (γ r : E ⟶ E) ≫ j.hom = j.hom ≫ (hoPull _).map (α r : M ⟶ M) := by
  have : IsSeparated (ρ.latticeAmbient N k ⊗ Z).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.fst (ρ.latticeAmbient N k).hom Z.hom ≫ _))
  have : LocallyOfFiniteType (ρ.latticeAmbient N k ⊗ Z).hom := inferInstanceAs
    (LocallyOfFiniteType (Limits.pullback.fst (ρ.latticeAmbient N k).hom Z.hom ≫ _))
  have : QuasiCompact (ρ.latticeAmbient N k ⊗ Z).hom :=
    inferInstanceAs (QuasiCompact (Limits.pullback.fst (ρ.latticeAmbient N k).hom Z.hom ≫ _))
  have hc : IsClosed (latticeLocusOver Z ρ N) := (latticeLocus ρ N N).isClosed.preimage
    (fst (ρ.latticeAmbient N k) Z).left.continuous
  have h' := LanglandsTheory.Kashiwara.cutOut_pointRange (X₀ := ρ.latticeAmbient N k ⊗ Z)
    (ρ.latticeAmbient N k ⊗ Z).hom hc.isOpen_compl
  rw [compl_compl] at h'
  obtain ⟨E, γ, ε, j, hE, hε, h₁, h₂⟩ := exists_action_covered (fun _ _ _ =>
      ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    (fun a b _ => bijective_map_latticeOver (Z := Z) (ρ := ρ) (N := N) a b) cutOut_levelOver
      (coversLocus_restrictPointsι levelOver_of_hom)
    h' (coversLocus_latticeOver hH P) (latticeOver_comp Z ρ N).symm α
      (mem_zeroCrystals_iff.2 fun y hy => hM y fun c f hc hl => hy c.fst f.fst hc hl) β hη hαβ
  exact ⟨E, γ, ε, j, fun R p _ _ hp d => homologyVanishes_of_mem_zeroCrystals hE hp d, hε, h₁, h₂⟩

end SatakeTheory.MainEquivalence

end
