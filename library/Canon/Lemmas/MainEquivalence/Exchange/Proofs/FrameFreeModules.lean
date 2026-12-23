import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OrbitModules
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Basic
import Canon.Lemmas.SatakeTheory.Unique.Values.ArcStability
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.InvariantPoints

/-!
# D-modules of crystals that do not see frames

A jet moves the points of a level of the affine Grassmannian, which are chains of two bundles with
a frame of the first one, and keeps the chains.  So a crystal on the affine Grassmannian that only
depends on the chains is invariant under jets, and the cohomology of its complex of D-modules
consists of big Satake modules.

## Main definitions and results

* `SatakeTheory.MainEquivalence.jetLinePoint`: the lattices of the points with jets.
* `SatakeTheory.MainEquivalence.moveLines`: the action of the jets on the points.
* `SatakeTheory.MainEquivalence.isBigSatakeModule_homology`: the D-modules.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
  Opposite
open ClassicalLanglands (IsInvariantAlong)
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory (hoPullback hoPullback_comp)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

section Jets

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

/-- Arcs move the lattices of a level. -/
theorem exists_loopPointOver_eq_act {R : CommAlgCat.{u} k} {g : LoopGroup k H R}
    (hg : OneLabel.HasLevel ρ N g) (a : ArcGroup k H R) :
    ∃ h : OneLabel.HasLevel ρ N (ArcGroup.toLoopGroup k H R a * g), loopPointOver h =
      (ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a) (loopPointOver hg) := by
  have e : ArcGroup.toLoopGroup k H R a * (DiscChange.id R).loops H g *
      ArcGroup.toLoopGroup k H R 1 = ArcGroup.toLoopGroup k H R a * g := by
    rw [map_one, mul_one, DiscChange.loops_id]
  exact e ▸ ⟨_, (act_jet_loopPointOver hg a).symm⟩

variable (ρ N) in
/-- The points of a level of the affine Grassmannian with jets. -/
abbrev jetLines : ClassicalPrestack k :=
  elementsPrestack (framedLines ρ N)
    ((framedLines ρ N).p ⋙ coyoneda.obj (op (.of k (JetAlgebra k H (2 * N)))))

variable (ρ N) in
/-- The lattices of these points, with the jets. -/
def jetLinePoint :
    NaturalPoint (jetLines ρ N) (ambientFamily ρ N (.of k (JetAlgebra k H (2 * N)))) where
  app x := familyPoint ρ N ((framedLinePoint ρ N).app x.1) x.2.hom
  map_app f := (map_familyPoint ρ _ _ _).trans
    (congrArg₂ (familyPoint ρ N) ((framedLinePoint ρ N).map_app f.1) congr(($(f.2)).hom))

/-- Lattices with jets have one lattice and one jet. -/
theorem familyPoint_injective {K R : CommAlgCat.{u} k}
    {x y : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k} {φ ψ : K →ₐ[k] R}
    (h : familyPoint ρ N x φ = familyPoint ρ N y ψ) : x = y ∧ φ = ψ := by
  refine ⟨by rw [← familyPoint_projection ρ x φ, h, familyPoint_projection], ?_⟩
  have e := (familyPoint_hom ρ x φ).symm.trans
    ((congrArg (·.left ≫ (ρ.latticeAmbient N K).hom) h).trans (familyPoint_hom ρ y ψ))
  exact AlgHom.coe_ringHom_injective congr(($(Spec.map_injective e)).hom)

/-- Maps of points with jets are those of their lattices. -/
theorem bijective_map_jetLinePoint (x y : (jetLines ρ N).obj) :
    Function.Bijective ((jetLinePoint ρ N).functor.map : (x ⟶ y) → _) := by
  have h := bijective_map_framedLinePoint x.1 y.1
  refine ⟨fun f g e => Subtype.ext (h.1 (Subtype.ext congr(($e).1))), fun g => ?_⟩
  obtain ⟨h₁, h₂⟩ := familyPoint_injective ((map_familyPoint ρ _ _ _).symm.trans g.2)
  obtain ⟨f, hf⟩ := h.2 ⟨g.1, h₁⟩
  exact ⟨⟨f, CommAlgCat.hom_ext ((congrArg (fun f => f.1.hom.comp x.2.hom) hf).trans h₂)⟩,
    Subtype.ext congr(($hf).1)⟩

/-- The lattices without their jets. -/
theorem elementsProj_comp_framedLinePoint :
    (elementsProj (framedLines ρ N) _).comp (framedLinePoint ρ N).functor =
      (jetLinePoint ρ N).functor.comp
        (schemeMap (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) :=
  ofFunctor_based_ext fun _ => congrArg (Sigma.mk _) (familyPoint_projection ρ _ _).symm

variable [Algebra.FormallySmooth k H]

/-- The arcs of jets are natural. -/
theorem loops_jetArc {m : ℕ} {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (γ : JetAlgebra k H m →ₐ[k] R) :
    (DiscChange.ofUnit φ 1).loops H (ArcGroup.toLoopGroup k H R (jetArc γ)) =
      ArcGroup.toLoopGroup k H S (jetArc (φ.hom.comp γ)) := by
  rw [DiscChange.loops_ofUnit_one, ← map_jetArc]
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
    DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k φ) ((jetArc γ).val.ofConv h)))

/-- A chain moved by a jet. -/
def movedChain {m : ℕ} (P : FramedChain k H 1) (γ : JetAlgebra k H m →ₐ[k] P.base) :
    FramedChain k H 1 :=
  ⟨P.base, fun i => ArcGroup.toLoopGroup k H P.base (jetArc γ) * P.loop i⟩

/-- Maps of chains are maps of the moved ones. -/
def movedChainHom {m : ℕ} {P Q : FramedChain k H 1} (f : P ⟶ Q) {γ : JetAlgebra k H m →ₐ[k] P.base}
    {δ : JetAlgebra k H m →ₐ[k] Q.base} (h : (FramedChain.Hom.base f).hom.comp γ = δ) :
    movedChain P γ ⟶ movedChain Q δ :=
  ⟨FramedChain.Hom.base (P := P) (Q := Q) f, fun i => by
    subst h
    have h' := FramedChain.Hom.isArc f i
    change (ArcGroup.toLoopGroup k H Q.base _ * Q.loop i)⁻¹ *
      (DiscChange.ofUnit (FramedChain.Hom.base f) 1).loops H
        (ArcGroup.toLoopGroup k H P.base (jetArc γ) * P.loop i) ∈ _
    rwa [map_mul, loops_jetArc, mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩

variable (ρ N) in
/-- **The jets move the points** of a level of the affine Grassmannian. -/
def moveLines : (jetLines ρ N).toBasedCategory ⥤ᵇ (framedLines ρ N).toBasedCategory where
  toFunctor :=
    { obj := fun x => ⟨movedChain x.1.obj x.2.hom, (exists_loopPointOver_eq_act x.1.property _).1⟩
      map := fun f => (lineLevel ρ N).homMk (movedChainHom f.1.hom congr(($(f.2)).hom))
      map_id := fun _ => ObjectProperty.hom_ext _ (FramedChain.Hom.ext rfl)
      map_comp := fun _ _ => ObjectProperty.hom_ext _ (FramedChain.Hom.ext rfl) }
  w := rfl

/-- **The lattices of the moved points** are moved by the jets. -/
theorem moveLines_comp_framedLinePoint : (moveLines ρ N).comp (framedLinePoint ρ N).functor =
    (jetLinePoint ρ N).functor.comp (schemeMap (ρ.ambientAction N)) :=
  ofFunctor_based_ext fun x => congrArg (Sigma.mk _)
    ((exists_loopPointOver_eq_act x.1.property _).2.trans
      (familyPoint_ambientAction ρ x.2.hom _).symm)

/-- A chain is isomorphic to the moved one when the frame is forgotten. -/
def movedChainShift {m : ℕ} (P : FramedChain k H 1) (γ : JetAlgebra k H m →ₐ[k] P.base) :
    (⟨P.base, Fin.cons 1 (movedChain P γ).loop⟩ : LoopChain k H (Fin 2)) ⟶
      ⟨P.base, Fin.cons 1 P.loop⟩ :=
  ⟨DiscChange.id P.base, (ArcGroup.toLoopGroup k H P.base (jetArc γ))⁻¹, Fin.forall_fin_two.2
    ⟨by
      change (1 : LoopGroup k H P.base)⁻¹ * (ArcGroup.toLoopGroup k H P.base (jetArc γ))⁻¹ *
        (DiscChange.id P.base).loops H 1 ∈ _
      rw [map_one, inv_one, one_mul, mul_one, ← map_inv]
      exact ⟨_, rfl⟩, by
      change (P.loop 0)⁻¹ * (ArcGroup.toLoopGroup k H P.base (jetArc γ))⁻¹ *
        (ArcGroup.toLoopGroup k H P.base (jetArc γ) * P.loop 0) ∈ _
      rw [mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
      exact one_mem _⟩⟩

theorem movedChainShift_naturality {m : ℕ} {P Q : FramedChain k H 1} (f : P ⟶ Q)
    {γ : JetAlgebra k H m →ₐ[k] P.base} {δ : JetAlgebra k H m →ₐ[k] Q.base}
    (h : (FramedChain.Hom.base f).hom.comp γ = δ) :
    (FramedChain.chain k H 1).map (movedChainHom f h) ≫ movedChainShift Q δ =
      movedChainShift P γ ≫ (FramedChain.chain k H 1).map f := by
  subst h
  refine LoopChain.Hom.ext (DiscChange.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((AlgHom.id_comp _).trans (AlgHom.comp_id _).symm)
      ((AlgHom.id_comp _).trans (AlgHom.comp_id _).symm)) ?_
  change (ArcGroup.toLoopGroup k H Q.base (jetArc ((FramedChain.Hom.base f).hom.comp γ)))⁻¹ * 1 =
    1 * (DiscChange.ofUnit (FramedChain.Hom.base f) 1).loops H
      (ArcGroup.toLoopGroup k H P.base (jetArc γ))⁻¹
  rw [map_inv, loops_jetArc, mul_one, one_mul]

variable (ρ N) in
/-- **The chains of the moved points** are those of the points. -/
def moveLinesShift :
    ((moveLines ρ N).comp (framedLevelι ρ N)).comp (framedToLoops k H 1) ⟶
      ((elementsProj (framedLines ρ N) _).comp (framedLevelι ρ N)).comp (framedToLoops k H 1) :=
  BasedNatTrans.mk ⟨fun x => movedChainShift x.1.obj x.2.hom, fun _ _ f =>
    movedChainShift_naturality f.1.hom congr(($(f.2)).hom)⟩ fun _ =>
      IsHomLift.of_fac' (loopPrestack k H (Fin 2)).p _ _ rfl rfl
        ((Category.id_comp _).trans (Category.id_comp _)).symm

end Jets

/-- Crystals with isomorphic pullbacks keep them on further points. -/
theorem nonempty_iso_of_comp_based {k : Type u} [Field k] [CharZero k]
    {S L A B : ClassicalPrestack k}
    {ι : L.toBasedCategory ⥤ᵇ A.toBasedCategory} {Φ : L.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {F G : S.toBasedCategory ⥤ᵇ L.toBasedCategory} {K : HoCrystals A} {M : HoCrystals B}
    (e : (hoPullback ι).obj K ≅ (hoPullback Φ).obj M)
    (i : (hoPullback (F.comp ι)).obj K ≅ (hoPullback (G.comp ι)).obj K) :
    Nonempty ((hoPullback (F.comp Φ)).obj M ≅ (hoPullback (G.comp Φ)).obj M) := by
  rw [← hoPullback_comp, ← hoPullback_comp] at i ⊢
  exact ⟨(hoPullback F).mapIso e.symm ≪≫ i ≪≫ (hoPullback G).mapIso e⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}

include hH

/-- **The points of a level with jets cover** the lattices of the level with jets. -/
theorem coversLocus_jetLinePoint (P : BorelTorus k H X) (N : ℕ) :
    CoversLocus (jetLinePoint ρ N).functor {x | Set.range x.2.left ⊆ (SetLike.coe
      ((ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹ᵁ
        (latticeLocus ρ N N).compl))ᶜ} := by
  have h := coversLocus_framedLinePoint (ρ := ρ) (N := N) hH P
  have key {R : CommAlgCat.{u} k} (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k)
      (φ : CommAlgCat.of k (JetAlgebra k H (2 * N)) →ₐ[k] R) :
      Set.range (familyPoint ρ N x φ).left ⊆ (SetLike.coe ((ρ.ambientProjection N
        (JetAlgebra k H (2 * N))).left ⁻¹ᵁ (latticeLocus ρ N N).compl))ᶜ ↔
          Set.range x.left ⊆ latticeLocus ρ N N := by
    rw [Set.range_subset_iff, Set.range_subset_iff]
    exact forall_congr' fun t => Set.notMem_compl_iff.trans (iff_of_eq
      congr(($(familyPoint_projection ρ x φ)).left t ∈ latticeLocus ρ N N))
  refine ⟨fun b hb => (key _ _).2 (h.mem b.1 hb), fun y hy hR p => ?_⟩
  obtain ⟨R, y⟩ := y
  obtain ⟨x, φ, rfl⟩ := exists_familyPoint ρ y
  obtain ⟨b, m, hm, hp⟩ := h.exists_smooth ⟨R, x⟩ ((key x φ).1 hy) hR p
  exact ⟨⟨b, CommAlgCat.ofHom (m.1.hom.comp φ)⟩, ⟨m.1, (map_familyPoint ρ _ _ _).trans
    (congrArg (familyPoint ρ N · _) m.2)⟩, hm, hp⟩

/-- **Jets keep the lattices of a level.** -/
theorem preimage_latticeLocus (P : BorelTorus k H X) (N : ℕ) :
    (ρ.ambientAction N).left ⁻¹ᵁ (latticeLocus ρ N N).compl =
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹ᵁ (latticeLocus ρ N N).compl := by
  have := hH.1
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have h : (latticeLocus ρ N N : Set (ρ.latticeAmbient N k).left) =
      closure (ρ.levelPoints N Set.univ) := by
    exact congrArg closure (congrArg _ (Set.ext fun g => (and_true _).symm.to_iff))
  ext y
  have e := ambientAction_mem_iff hH P (projectiveLine k) (ρ := ρ) (N := N) y
  rw [← h] at e
  exact not_congr e

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ (SSet.hoFunctor.map
        (Prestack.underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull in
/-- **The D-modules of a crystal that does not see frames** are big Satake modules. -/
theorem isBigSatakeModule_homology {N : ℕ} {K : DerivedCategory (DModule (ambientSmooth ρ N).obj)}
    (hK : withCohomology (dModulesOff (ambientSmooth ρ N) (latticeLocus ρ N N).compl) K)
    {B : HoCrystals (framedChains k H 1)}
    (hB : ∀ (S : ClassicalPrestack k) (F G : S.toBasedCategory ⥤ᵇ
      (framedChains k H 1).toBasedCategory), (F.comp (framedToLoops k H 1) ⟶
        G.comp (framedToLoops k H 1)) → Nonempty ((hoPullback F).obj B ≅ (hoPullback G).obj B))
    (e : (hoPullback (framedLevelι ρ N)).obj B ≅
      (hoPullback (framedLinePoint ρ N).functor).obj ((E (ambientSmooth ρ N)).obj K)) (d : ℤ) :
    IsBigSatakeModule ρ P N
      ((DerivedCategory.homologyFunctor (DModule (ambientSmooth ρ N).obj) d).obj K).obj := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k (CommAlgCat.of k (JetAlgebra k H (2 * N))) :=
    JetAlgebra.smooth k H (2 * N)
  let Z : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨ambientFamily ρ N (.of k (JetAlgebra k H (2 * N))),
      smoothSeparatedFiniteType_ambientFamily ρ N _⟩
  let a : Z ⟶ ambientSmooth ρ N := ObjectProperty.homMk (ρ.ambientAction N)
  let p : Z ⟶ ambientSmooth ρ N :=
    ObjectProperty.homMk (ρ.ambientProjection N (JetAlgebra k H (2 * N)))
  have : Smooth a.hom.left := ρ.smooth_ambientAction N
  have : Smooth p.hom.left := ρ.smooth_ambientProjection N
  have hw := coversLocus_jetLinePoint (ρ := ρ) hH P N
  rw [← preimage_latticeLocus hH P N] at hw
  obtain ⟨i⟩ := hB _ _ _ (moveLinesShift ρ N)
  have j := nonempty_iso_of_comp_based e i
  rw [moveLines_comp_framedLinePoint, elementsProj_comp_framedLinePoint] at j
  obtain ⟨j⟩ := j
  have h : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N)))
    ((DerivedCategory.homologyFunctor (DModule (ambientSmooth ρ N).obj) d).obj K).obj :=
    isInvariantAlong_of_points hE hloc hpull (a := a) (p := p) (preimage_latticeLocus hH P N)
      (fun b c _ => bijective_map_jetLinePoint b c) hw hK j d
  obtain ⟨T, -, hT⟩ := closure_boundedPoints_eq_biUnion hH P ρ (le_refl N)
  refine ⟨((DerivedCategory.homologyFunctor _ d).obj K).property, ⟨T, fun W hW O hO => ?_⟩, h⟩
  exact dModulesOff_iff_isZeroOn.1 (hK d) O fun z hz hz' =>
    Set.disjoint_left.1 hW (hO hz) (hT.subset hz')

end SatakeTheory.MainEquivalence

end
