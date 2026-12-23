import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingAtPoints
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ModificationImage
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SliceArrow

/-!
# The crystal of a Hecke colour on the lattice ambient

Let one Hecke colour act on a half-twisted crystal `F`.  Over the affine scheme of a bundle with a
section on the disc at the point of the colour, its value is the direct image of one crystal on the
product of a lattice ambient with this scheme.  The values of this crystal at the lattices of loops
are those of the crystal whose direct image the colour takes, at the modifications of the bundle by
these loops.  An algebra that acts on all crystals acts on this one.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_actionSlice`: the chains whose last bundle is given.
* `SatakeTheory.MainEquivalence.exists_pairCrystal`: the crystal on the lattice ambient.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap pointFunctor pointSpec)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- An algebra that acts on an object acts on a universal arrow with the same restriction, and on
its images. -/
theorem exists_action_square {k A B P W E S : Type*} [CommRing k] [Semiring A] [Algebra k A]
    [Category* B] [Category* P] [Category* W] [Category* E] [Category* S] [Preadditive P]
    [Preadditive W] [CategoryTheory.Linear k P] [CategoryTheory.Linear k W] {q : P ⥤ W} [q.Additive]
    [q.Linear k] {a : B ⥤ W} {b : B ⥤ P} (i : a ≅ b ⋙ q) {M : W} {M₁ : P} (j : M ≅ q.obj M₁)
    (hq : ∀ X, Function.Bijective (q.map : (M₁ ⟶ X) → _)) {F : B} {η : M ⟶ a.obj F}
    {θ : M₁ ⟶ b.obj F} (hj : η ≫ i.hom.app F = j.hom ≫ q.map θ) (α : A →ₐ[k] End M)
    {β : A → (F ⟶ F)} (hαβ : ∀ r, (α r : M ⟶ M) ≫ η = η ≫ a.map (β r)) {p : P ⥤ E} {c : B ⥤ S}
    {d : S ⥤ E} (i' : b ⋙ p ≅ c ⋙ d) : ∃ α₁ : A →ₐ[k] End M₁,
      (∀ r, q.map (α₁ r : M₁ ⟶ M₁) ≫ j.inv = j.inv ≫ (α r : M ⟶ M)) ∧
        ∀ r, p.map (α₁ r : M₁ ⟶ M₁) ≫ p.map θ ≫ i'.hom.app F =
          (p.map θ ≫ i'.hom.app F) ≫ d.map (c.map (β r)) := by
  obtain ⟨α₁, h₁, h₂⟩ := exists_algHom_commonPart (k := k) (u := 𝟭 _) (q := q) (B := B) hq j.symm α
  refine ⟨α₁, h₁, fun r => ?_⟩
  have h₃ : (α₁ r : M₁ ⟶ M₁) ≫ θ = θ ≫ b.map (β r) :=
    h₂ (Functor.rightUnitor _ ≪≫ i) (η := η) (by simp [hj]) (hαβ r)
  have h₄ := i'.hom.naturality (β r)
  dsimp at h₄
  rw [← p.map_comp_assoc, h₃, p.map_comp_assoc, h₄, Category.assoc]

/-- Isomorphisms between objects on which a set acts compose. -/
theorem exists_iso_trans {A R : Type*} [Category* R] {x y z : R} {f : A → (x ⟶ x)}
    {g : A → (y ⟶ y)} {h : A → (z ⟶ z)} (hi : ∃ i : x ≅ y, ∀ a, f a ≫ i.hom = i.hom ≫ g a)
    (hj : ∃ i : y ≅ z, ∀ a, g a ≫ i.hom = i.hom ≫ h a) :
    ∃ i : x ≅ z, ∀ a, f a ≫ i.hom = i.hom ≫ h a := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  exact ⟨i ≪≫ j, fun a => by simp [reassoc_of% (hi a), hj a]⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

section Slice

variable {v : (rootedCurveFibre L (identityOperation Z)).obj}

/-- A chain with roots whose last bundle comes from a given one, without its first root. -/
abbrev lastPoint (c : (rootedCurveFibre L (mapOperation h)).obj)
    (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c)) : (lastSlice h v).obj :=
  ⟨(toRootedTarget (toEnd h)).obj c, n⟩

/-- The map to the scheme of the last bundle. -/
abbrev chainParam (y : (lastSlice h v).obj) :=
  IsModifications.param (P := stepBundle ((forgetCurveRoots L (identityOperation Z)).obj v))
    (y := stepPoints (endNode h a) ((forgetCurveRoots L (identityOperation Z)).obj v))
    (lastModification ha) y

variable (v)

/-- The restriction of half-twisted crystals to the affine scheme of a bundle. -/
abbrev bundleRestriction := chartRestriction (X := rootedTuples L Z.size) ((idleTuple L Z).obj v)

variable {A : Type u} [CommRing A] [Algebra k A]
  {M : StableHomotopy (isStableCategory_qcoh (rootedCurveFibre L (mapOperation h)).deRham)}
  (α : A →ₐ[k] End M) {F : StableHomotopy (isStableCategory_qcoh (rootedTuples L Z.size).deRham)}
  (β : A →ₐ[k] End F) {η : M ⟶ (hoPull (deRhamMap (Tori.endTuple L h))).obj F}

variable (h) in
/-- The chains with a given last bundle, as chains. -/
abbrev lastProj : (lastSlice h v).toBasedCategory ⥤ᵇ (rootedTarget (toEnd h) L).toBasedCategory :=
  DerivedGeometry.ClassicalPrestack.elementsProj _ _

include hH ha in
/-- The universal arrow over the chart of a bundle, with an algebra that acts. -/
theorem exists_actionSlice
    (hη : (hoPull (deRhamMap (Tori.endTuple L h))).IsUniversalArrowTo η)
    (hαβ : ∀ r, (α r : M ⟶ M) ≫ η = η ≫ (hoPull (deRhamMap (Tori.endTuple L h))).map (β r : F ⟶ F))
    (hP : ((rootedCurveFibre L (mapOperation h)).hoCentre
      (startCentre L (mapOperation h))).app M = 𝟙 M) :
    ∃ (M₁ : StableHomotopy (isStableCategory_qcoh (rootedTarget (toEnd h) L).deRham))
      (α₁ : A →ₐ[k] End M₁) (j : (hoPull (deRhamMap (toRootedTarget (toEnd h)))).obj M₁ ≅ M)
      (θ : (hoPull (deRhamMap (lastProj h v))).obj M₁ ⟶
        (hoPull (deRhamMap (chartMap (lastChain L h) v))).obj ((bundleRestriction v).obj F)),
      (∀ r, (hoPull _).map (α₁ r : M₁ ⟶ M₁) ≫ j.hom = j.hom ≫ (α r : M ⟶ M)) ∧
      (hoPull (deRhamMap (chartMap (lastChain L h) v))).IsUniversalArrowTo θ ∧
        ∀ r, (hoPull _).map (α₁ r : M₁ ⟶ M₁) ≫ θ =
          θ ≫ (hoPull _).map ((chartRestriction _).map (β r : F ⟶ F)) := by
  have := fun Y : Prestack k => (Prestack.isStableCategory_qcoh Y).quasicategory
  obtain ⟨i, hi⟩ := exists_lastRoot hH (L := L) ha
  obtain ⟨M₁, j, θ, hθ, hj⟩ := hi hη hP
  obtain ⟨i', hi'⟩ := exists_sliceArrow hH (L := L) (h := h) v
  let q := hoPull (deRhamMap (toRootedTarget (L := L) (toEnd h)))
  obtain ⟨α₁, h₁, h₂⟩ := exists_action_square (k := k) (q := q)
    (a := hoPull (deRhamMap (Tori.endTuple L h))) (b := hoPull (deRhamMap (lastPair L h))) i j
    (fun X => bijective_map_toRootedTarget hH ha M₁ X) hj α hαβ
    (p := hoPull (deRhamMap (lastProj h v)))
    (c := chartRestriction (X := rootedTuples L Z.size) ((idleTuple L Z).obj v))
    (d := hoPull (deRhamMap (chartMap (lastChain L h) v))) i'
  exact ⟨M₁, α₁, j.symm, _, h₁, hi' hθ, h₂⟩

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
/-- The value at a chain with roots of the crystal on the chains with a given last bundle. -/
theorem exists_lastValue_iso {S : Type*}
    {M₁ : StableHomotopy (isStableCategory_qcoh (rootedTarget (toEnd h) L).deRham)}
    (j : (hoPull (deRhamMap (toRootedTarget (toEnd h)))).obj M₁ ≅ M) {α₁ : S → (M₁ ⟶ M₁)}
    {α : S → (M ⟶ M)} (hj : ∀ r, (hoPull _).map (α₁ r) ≫ j.hom = j.hom ≫ α r)
    (c : (rootedCurveFibre L (mapOperation h)).obj)
    (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c)) :
    ∃ i : (chartRestriction (lastPoint c n)).obj ((hoPull (deRhamMap (lastProj h v))).obj M₁) ≅
        (chartRestriction c).obj M,
      ∀ r, (chartRestriction _).map ((hoPull (deRhamMap (lastProj h v))).map (α₁ r)) ≫ i.hom =
        i.hom ≫ (chartRestriction c).map (α r) := by
  let e : (algSpec (CommRingCat.of k)).obj (.op ((rootedTarget (toEnd h) L).p.obj
      ((lastProj h v).obj (lastPoint c n)))) ⟶ pointSpec (lastPoint c n) := 𝟙 (pointSpec c)
  have : IsIso e := inferInstanceAs (IsIso (𝟙 (pointSpec c)))
  obtain ⟨i⟩ := nonempty_chartRestriction_iso (lastProj h v) (lastPoint c n) e
    ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
  let e' : (algSpec (CommRingCat.of k)).obj (.op ((rootedTarget (toEnd h) L).p.obj
      ((toRootedTarget (toEnd h)).obj c))) ⟶ pointSpec c := 𝟙 (pointSpec c)
  have : IsIso e' := inferInstanceAs (IsIso (𝟙 (pointSpec c)))
  obtain ⟨i'⟩ := nonempty_chartRestriction_iso (toRootedTarget (toEnd h)) c e'
    ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
  exact exists_iso_of_square
    (s := hoPull (deRhamMap (lastProj h v)) ⋙ chartRestriction (lastPoint c n)) (i' ≪≫ i.symm)
    (Functor.leftUnitor (chartRestriction c)) j hj

end Slice

variable [Algebra.FinitePresentation k H] {v : (rootedCurveFibre L (identityOperation Z)).obj}
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode h a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode h a) ((forgetCurveRoots L _).obj v) i = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) {ρ : MatrixRealisation k H} {N : ℕ}
  {A : Type u} [CommRing A] [Algebra k A]
  {M : StableHomotopy (isStableCategory_qcoh (rootedCurveFibre L (mapOperation h)).deRham)}
  (α : A →ₐ[k] End M) {F : StableHomotopy (isStableCategory_qcoh (rootedTuples L Z.size).deRham)}
  (β : A →ₐ[k] End F) {η : M ⟶ (hoPull (deRhamMap (Tori.endTuple L h))).obj F}

/-- The classes of the chains with a given last bundle. -/
abbrev lastClass : NaturalClass H (lastSlice h v) :=
  (isModifications_lastSlice h v ha).naturalClass hy σ hV ht hx

include hH T in
/-- **The crystal of a Hecke colour on the lattice ambient**, with its direct image and its values
at the lattices of loops. -/
theorem exists_pairCrystal (hη : (hoPull (deRhamMap (Tori.endTuple L h))).IsUniversalArrowTo η)
    (hαβ : ∀ r, (α r : M ⟶ M) ≫ η = η ≫ (hoPull (deRhamMap (Tori.endTuple L h))).map (β r : F ⟶ F))
    (hP : ((rootedCurveFibre L (mapOperation h)).hoCentre
      (startCentre L (mapOperation h))).app M = 𝟙 M)
    (hM : ∀ (c : (rootedCurveFibre L (mapOperation h)).obj)
      (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c))
      {g : LoopGroup k H ((rootedCurveFibre L (mapOperation h)).p.obj c)},
      (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
        lastPoint c n ∈ avoiding (lastSlice h v) {y | (lastClass ha hy σ hV ht hx).level ρ N y} →
          IsZero ((chartRestriction c).obj M)) :
    ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗
        testScheme ((rootedCurveFibre L (identityOperation Z)).p.obj v))) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ _)).obj ((bundleRestriction v).obj F)),
      vanishesOff _ (loopClosed _ ρ N) E ∧ (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧
        (∀ r, (γ r : E ⟶ E) ≫ ε =
          ε ≫ (schemeInverse (snd _ _)).map ((bundleRestriction v).map (β r : F ⟶ F))) ∧
        ∀ (c : (rootedCurveFibre L (mapOperation h)).obj)
          (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c))
          {g : LoopGroup k H ((rootedCurveFibre L (mapOperation h)).p.obj c)} (hg : HasLevel ρ N g),
          (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
            ∃ i : (schemeInverse (lift (loopPointOver hg) (chainParam ha (lastPoint c n)))).obj E ≅
                (chartRestriction c).obj M,
              ∀ r, (schemeInverse _).map (γ r : E ⟶ E) ≫ i.hom =
                i.hom ≫ (chartRestriction c).map (α r : M ⟶ M) := by
  obtain ⟨M₁, α₁, j, θ, h₁, hθ, h₂⟩ := exists_actionSlice hH ha v α β hη hαβ hP
  let q := hoPull (deRhamMap (lastProj h v))
  let f := hoPull (deRhamMap (pointFunctor (rootedTuples L Z.size)
    (𝟙 (pointSpec ((idleTuple L Z).obj v)))))
  let β' := (f.mapEndAlgHom F).comp β
  have := (isIdle_identityOperation Z).subsingleton_globalCut
  let c₀ := GlobalCut.start (identityOperation Z)
  have hR := holdsSmoothLocally_toRootedTarget (L := L) (toEnd h) c₀
    (eq_start_or_eq_lift_toEnd ha c₀) fun h' => inputs_lift_toEnd_ne ha c₀ (h' ▸ rfl)
  have hz := zeroOver_elements hR (O := fun y => hasLoop (lastClass ha hy σ hV ht hx) y ∧
      y ∈ avoiding (lastSlice h v) {y | (lastClass ha hy σ hV ht hx).level ρ N y})
    (fun f h => ⟨hasLoop_of_hom _ f h.1, fun b g => h.2 b (f ≫ g)⟩) j
      fun c n ⟨⟨_, hg⟩, hn⟩ => hM c n hg.symm hn
  obtain ⟨E, γ, ε, hE, hε, h₃, h₄⟩ := (isModifications_lastSlice h v ha).exists_universal hy σ hV ht
    hx hH T (Z := testScheme ((rootedCurveFibre L (identityOperation Z)).p.obj v)) rfl
    (fun w => (Category.comp_id _).trans (valueAt_chartMap_lastChain ha w))
    ((q.mapEndAlgHom M₁).comp α₁) hz β' hθ h₂
  refine ⟨E, γ, ε, hE, hε, h₃, fun c n g hg hc => ?_⟩
  have hi := exists_iso_trans (h₄ (lastPoint c n) hg hc.symm) (exists_lastValue_iso v j h₁ c n)
  have hp := congrArg (lift (loopPointOver hg)) (valueAt_chartMap_lastChain ha (lastPoint c n))
  have hi' := hp ▸ hi
  exact hi'

end SatakeTheory.MainEquivalence

end
