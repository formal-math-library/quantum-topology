import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.RanStrata
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.CoveredFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.DistinctCoordinates
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.MatrixFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.NearSections
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.TrivialisingCover

/-!
# Functions near finite subsets

Let `Z ⟶ BG` be an affine family, for a connected reductive group `G`, whose pullback to the trivial
torsor has coordinates that are linear in a representation.  The torsors at finitely many points of
a curve become trivial on a cover.  There the functions on sections near the points are polynomials
in the coordinates at the points.  So near finite subsets the functions on sections of the family
are the symmetric algebra of the functions that are linear in the sum of the representation over the
points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.exists_isSymmetricAlgebra_nearTuple`: functions near the points of a tuple.
* `MainEquivalence.isSymmetricAlgebra_of_isSumOfValues`: functions near finite subsets.
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Functor.LaxMonoidal

noncomputable section

namespace MainEquivalence

section Squares

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {B Z : Prestack k} {f : Z ⟶ B}
  (hf : SSet.leftFibrations (Hom.points f)) {K : Type u} [Finite K] [Nonempty K]

/-- Over tuples of points sections near finite subsets are sections near the points. -/
theorem isPullback_spreadRange_ranSpreadMap :
    IsPullback (Hom.points (spreadRange X Z K)) (Hom.points (spreadMap X f K))
      (Hom.points (ranSpreadMap X f)) (Hom.points (spreadRange X B K)) := by
  refine .of_bot ?_ (congrArg Hom.points (spreadRange_ranSpreadMap X f K))
    (isPullback_spreadRange X B K)
  rw [show Hom.points (ranSpreadMap X f) ≫ Hom.points (ranSpreadProj X B) = _ from
    congrArg Hom.points (ranSpreadMap_proj X f), show Hom.points (spreadMap X f K) ≫
      Hom.points (spreadProj X B K) = _ from congrArg Hom.points (spreadMap_proj X f K)]
  exact isPullback_spreadRange X Z K

/-- Evaluation at the entries of tuples of distinct points. -/
theorem distinctRange_ranEvaluation :
    prod.map (𝟙 _) (distinctRange X K) ≫ ranEvaluation X B =
      (prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K) ≫ spreadRange X B K := by
  have h : withTuplesRange X B K = prod.map (𝟙 (localSystems X B)) (tupleRange X K) := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
    · exact (pullback.lift_fst _ _ _).trans
        (congrArg Hom.points (prodMap_fst (localSystems X B) (tupleRange X K))).symm
    · exact (pullback.lift_snd _ _ _).trans
        (congrArg Hom.points (prod.map_snd (𝟙 (localSystems X B)) (tupleRange X K))).symm
  refine Eq.trans ?_ ((congrArg (prod.map (𝟙 _) (distinctInclusion X K) ≫ ·)
    (restrictToTuple_spreadRange X B K)).symm.trans (Category.assoc _ _ _).symm)
  rw [h]
  exact (congrArg (· ≫ ranEvaluation X B) (prodMap_of_comp (localSystems X B) rfl)).symm.trans
    (Category.assoc _ _ _)

/-- **Over a family of tuples** the sections near the points are a base change of those near finite
subsets. -/
theorem exists_isPullback_nearSections {T : Prestack k}
    (s : T ⟶ prod (localSystems X B) (distinctTuples X K)) :
    let t := s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K
    let hm := leftFibrations_spreadMap X hf K
    ∃ n : strictPullback t (spreadMap X f K) hm ⟶ nearSections X hf,
      n ≫ strictPullback.snd _ _ _ = strictPullback.snd t _ hm ≫ spreadRange X Z K ∧
        n ≫ nearSections.toBase X hf = strictPullback.fst t _ hm ≫
          s ≫ prod.map (𝟙 _) (distinctRange X K) ∧
        IsPullback (Hom.points n) (Hom.points (strictPullback.fst t _ hm))
          (Hom.points (nearSections.toBase X hf))
          (Hom.points (s ≫ prod.map (𝟙 _) (distinctRange X K))) := by
  intro t hm
  have h₁ := isPullback_of_points (isPullback_spreadRange_ranSpreadMap X (f := f) (K := K))
  have h₂ := isPullback_of_points (strictPullback.isPullback_points t (spreadMap X f K) hm)
  have h₃ := isPullback_of_points (strictPullback.isPullback_points (ranEvaluation X B)
    (ranSpreadMap X f) (leftFibrations_ranSpreadMap X hf))
  have h₄ := h₂.flip.paste_horiz h₁
  have h₅ : t ≫ spreadRange X B K = (s ≫ prod.map (𝟙 _) (distinctRange X K)) ≫
      ranEvaluation X B := (Category.assoc _ _ _).trans
    ((congrArg (s ≫ ·) (distinctRange_ranEvaluation X)).symm.trans (Category.assoc _ _ _).symm)
  rw [h₅] at h₄
  refine ⟨h₃.lift (strictPullback.fst t _ hm ≫ s ≫ prod.map (𝟙 _) (distinctRange X K))
    (strictPullback.snd t _ hm ≫ spreadRange X Z K) ((Category.assoc _ _ _).trans h₄.w.symm),
    h₃.lift_snd _ _ _, h₃.lift_fst _ _ _, (isPullback_points_of_isPullback ?_ ?_).flip⟩
  · exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (strictPullback.isPullback_points _ _ _).flip (leftFibrations_ranSpreadMap X hf)
  · refine (IsPullback.of_right ?_ (h₃.lift_fst _ _ _) h₃.flip).flip
    rw [h₃.lift_snd]
    exact h₄

end Squares

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback
  quasicategory_dgAlgebra

/-- Matrix functions of vectors on `W'` that come from `W`. -/
theorem matrixFunction_pull {R T W W' Z : Prestack k} {a : W' ⟶ W} {r : R ⟶ W'} {v : W ⟶ Z}
    {v' : W' ⟶ Z} {s : R ⟶ T} {q : T ⟶ Z} (ha : a ≫ v = v') (h : (r ≫ a) ≫ v = s ≫ q)
    (h' : r ≫ v' = s ≫ q) {E : sheafColours Z} (u : 𝟙_ _ ⟶ (colourPullback v).obj E)
    (w : (colourPullback q).obj E ⟶ 𝟙_ _)
    (p : (colourPullback a).obj ((colourPullback v).obj E) = (colourPullback v').obj E) :
    matrixFunction h' (ε (colourPullback a) ≫ (colourPullback a).map u ≫ eqToHom p) w =
      matrixFunction h u w := by
  subst ha
  obtain ⟨e, he, he'⟩ := SatakeTheory.CoarseFunctor.exists_colourPullback_comp r a
  have h₁ : ε (colourPullback r) ≫ (colourPullback r).map (ε (colourPullback a)) ≫
      e.hom.app (𝟙_ _) = ε (colourPullback (r ≫ a)) := by
    simpa using NatTrans.IsMonoidal.unit (τ := e.hom)
  have h₃ := e.hom.naturality u
  obtain ⟨p, hp⟩ := he' ((colourPullback v).obj E)
  dsimp only [Functor.comp_map] at h₃
  simp only [matrixFunction, restrictFunctions, Functor.map_comp, Category.assoc, ← h₁]
  rw [← reassoc_of% h₃, hp, eqToHom_map]
  simp only [eqToHom_trans_assoc]

/-- **Maps of sheaves over the Ran space** are invertible when they are so at all tuples of distinct
points. -/
theorem isIso_of_forall_colourPullback_distinctRange {S : Prestack k}
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {M N : sheafColours (prod S (ranSpace X))}
    (f : M ⟶ N) (h : ∀ (K : Type u) [Finite K] [Nonempty K],
      IsIso ((colourPullback (prod.map (𝟙 S) (distinctRange X K))).map f)) : IsIso f := by
  let T := toSheafColours (prod S (ranSpace X))
  have : T.IsEquivalence := InfinityCat.Operators.isEquivalence_underlyingToColours _
  have h' : IsIso (T.inv.map f) := isIso_of_forall_distinctRange _ fun K _ _ => by
    have : (toSheafColours (prod S (distinctTuples X K))).IsEquivalence :=
      InfinityCat.Operators.isEquivalence_underlyingToColours _
    have e := colourPullback_map_toSheafColours (prod.map (𝟙 S) (distinctRange X K)) (T.inv.map f)
    have h₁ : IsIso ((colourPullback (prod.map (𝟙 S) (distinctRange X K))).map
      (T.map (T.inv.map f))) := (NatIso.isIso_map_iff (Functor.isoWhiskerRight
        T.asEquivalence.counitIso (colourPullback (prod.map (𝟙 S) (distinctRange X K)))) f).2 (h K)
    rw [e] at h₁
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (toSheafColours (prod S (distinctTuples X K))) h₁ _
  exact isIso_of_reflects_iso f T.inv

variable {B Z : Prestack k} {f : Z ⟶ B}

/-- **Near the points of a tuple** that trivialises a family with linear coordinates, functions are
the symmetric algebra of the linear functions. -/
theorem exists_isSymmetricAlgebra_nearTuple {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) (hZ : IsDerivedStack Z.obj) (hB : IsDerivedStack B.obj)
    {P : Prestack k} {p : P ⟶ B} {J : Type u} [Finite J] {N : sheafColours B}
    {α : (colourPullback f).obj N ⟶ 𝟙_ _} {u : J → (𝟙_ _ ⟶ (colourPullback p).obj N)}
    (hu : Nonempty (IsColimit (Cofan.mk _ u)))
    (hx : HasCoordinates (colourPullback (strictPullback.fst p f hf)) fun j =>
      matrixFunction (strictPullback.condition p f hf) (u j) α) {K : Type u} [Finite K] [Nonempty K]
    {T : Prestack k} (s : T ⟶ prod (localSystems X B) (distinctTuples X K)) {a : K → (T ⟶ P)}
    (hta : ∀ i, a i ≫ p = (s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K) ≫
      entryValue X B i) {M} {α' : (colourPullback (nearSections.toBase X hf)).obj M ⟶ 𝟙_ _}
    (hα' : IsSumOfValues X hf α α') {b}
    {β : (colourPullback (nearSections.toBase X hf)).obj b ⟶ 𝟙_ _}
    (hβ : ∀ E, Function.Bijective fun φ : E ⟶ b =>
      (colourPullback (nearSections.toBase X hf)).map φ ≫ β) :
    ∃ (R : Prestack k) (n : R ⟶ nearSections X hf) (r : R ⟶ T)
      (w : n ≫ nearSections.toBase X hf = r ≫ s ≫ prod.map (𝟙 _) (distinctRange X K)),
      (∀ E, Function.Bijective fun φ : E ⟶ _ =>
        (colourPullback r).map φ ≫ restrictFunctions w β) ∧
      IsSymmetricAlgebra (colourPullback r) (restrictFunctions w α') (restrictFunctions w β) := by
  obtain ⟨n, hn, w, sq⟩ := exists_isPullback_nearSections X hf s
  have sq₀ := (strictPullback.isPullback_points (ranEvaluation X B) (ranSpreadMap X f)
    (leftFibrations_ranSpreadMap X hf)).flip
  have hb := bijective_map_restrictFunctions (g := nearSections.toBase X hf)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq₀
      (leftFibrations_ranSpreadMap X hf))
    ((isAffineMorphism_ranSpreadMap X hf ha).of_isPullback_over (leftFibrations_ranSpreadMap X hf)
      (ranSpread X B).property (by
        rw [Hom.points_proj (ranEvaluation X B)]
        exact (Prestack.prod _ _).property) sq₀) sq w hβ
  refine ⟨_, n, _, w, hb, ?_⟩
  obtain ⟨e, ⟨he⟩, hαe⟩ := hα' s
  let t := s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K
  let hm := leftFibrations_spreadMap X hf K
  have hta' (i : K) : a i ≫ p = t ≫ entryValue X B i := hta i
  have h₁ (i : K) : (strictPullback.fst t _ hm ≫ a i) ≫ p =
      (strictPullback.snd t _ hm ≫ entryValue X Z i) ≫ f := by
    rw [Category.assoc, hta', ← Category.assoc, strictPullback.condition, Category.assoc,
      spreadMap_entryValue, Category.assoc]
  let q (i : K) : strictPullback t _ hm ⟶ strictPullback p f hf :=
    (isPullback_of_points (strictPullback.isPullback_points p f hf)).lift _ _ (h₁ i)
  have hd : t ≫ spreadProj X B K = (s ≫ prod.snd _ _) ≫ distinctInclusion X K := by
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (s ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (prod.map (𝟙 _) (distinctInclusion X K) ≫ ·)
      (restrictToTuple_comp_spreadProj X B K)).trans (prod.map_snd _ _))
  have hc := hasCoordinates_spreadMap hf ha X hZ hB hx hd hta' (q := q)
    (fun i => IsPullback.lift_fst _ _ _ _) fun i => IsPullback.lift_snd _ _ _ _
  have hN (i : K) : (colourPullback (a i)).obj ((colourPullback p).obj N) =
      (colourPullback (t ≫ entryValue X B i)).obj N := by
    rw [← hta', colourPullback_comp rfl]
    rfl
  refine hc.isSymmetricAlgebra (e := fun i => (ε (colourPullback (a i.2)) ≫
    (colourPullback (a i.2)).map (u i.1) ≫ eqToHom (hN i.2)) ≫ e i.2) ?_ (fun i => ?_) hb
  · have h (i : K) : Nonempty (IsColimit (Cofan.mk _ fun j => ε (colourPullback (a i)) ≫
        (colourPullback (a i)).map (u j) ≫ eqToHom (hN i))) := by
      have := Tori.preservesCoproducts_pullbackColourMap
        (hq := isCoCartesianFamily_moduleFamilyProj k) (a i) J
      exact nonempty_isColimit_cofan_of_iso (Functor.Monoidal.εIso (colourPullback (a i)))
        ⟨IsColimit.ofIsoColimit (isColimitCofanMkObjOfIsColimit (colourPullback (a i)) _ _ hu.some)
          (Cofan.ext (eqToIso (hN i)) fun _ => rfl)⟩
    exact ⟨Cofan.isColimitEquivOfEquiv ((Equiv.prodComm J K).trans (Equiv.sigmaEquivProd K J).symm)
      _ (Cofan.isColimitTrans _ he _ fun i => (h i).some)⟩
  · rw [Functor.map_comp, Category.assoc]
    have h₂ : strictPullback.fst t _ hm ≫ t ≫ entryValue X B i.2 =
        (strictPullback.snd t _ hm ≫ entryValue X Z i.2) ≫ f :=
      ((Category.assoc _ _ _).trans (congrArg _ (hta' i.2))).symm.trans (h₁ i.2)
    rw [hαe w hn (strictPullback.condition t _ hm).symm h₂.symm, Iso.eq_inv_comp]
    exact (matrixFunction_pull (hta' i.2) (h₁ i.2) h₂ (u i.1) α (hN i.2)).trans
      (map_matrixFunction _ _ _ (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _) _).symm

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {η₀ : classifyingPoints k H ⟶ B.obj}

/-- **Functions near finite subsets are the symmetric algebra** of the linear functions, for
families with linear coordinates over the trivial torsor. -/
theorem isSymmetricAlgebra_of_isSumOfValues (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η₀) (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) (hZ : IsDerivedStack Z.obj) {J : Type u} [Finite J]
    {N : sheafColours B} {α : (colourPullback f).obj N ⟶ 𝟙_ _} :
    let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
    let g := strictPullback.fst p f hf
    ∀ {u : J → (𝟙_ _ ⟶ (colourPullback p).obj N)}, Nonempty (IsColimit (Cofan.mk _ u)) →
      (HasCoordinates (colourPullback g) fun j => ε (colourPullback g) ≫
        (colourPullback g).map (u j) ≫ restrictFunctions (strictPullback.condition p f hf).symm α) →
      ∀ {b : sheafColours (ranSpread X B)} {β : (colourPullback (ranSpreadMap X f)).obj b ⟶ 𝟙_ _},
      (∀ E, Function.Bijective fun φ : E ⟶ b => (colourPullback (ranSpreadMap X f)).map φ ≫ β) →
      ∀ {M} {α' : (colourPullback (nearSections.toBase X hf)).obj M ⟶ 𝟙_ _},
      IsSumOfValues X hf α α' → IsSymmetricAlgebra (colourPullback (nearSections.toBase X hf)) α'
        (restrictFunctions (strictPullback.condition (ranEvaluation X B) (ranSpreadMap X f)
          (leftFibrations_ranSpreadMap X hf)).symm β) := by
  intro p g u hu hx b β hβ M α' hα'
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hB : IsDerivedStack B.obj := hη.2.1
  have hb := bijective_map_restrictFunctions (leftFibrations_ranSpreadMap X hf)
    (isAffineMorphism_ranSpreadMap X hf ha) (strictPullback.isPullback_points (ranEvaluation X B)
      (ranSpreadMap X f) (leftFibrations_ranSpreadMap X hf)).flip
    (strictPullback.condition (ranEvaluation X B) (ranSpreadMap X f)
      (leftFibrations_ranSpreadMap X hf)).symm hβ
  have (K : {K : Type u // Finite K ∧ Nonempty K}) : Finite K.1 := K.2.1
  have (K : {K : Type u // Finite K ∧ Nonempty K}) : Nonempty K.1 := K.2.2
  choose T s a hta hs using fun K : {K : Type u // Finite K ∧ Nonempty K} =>
    exists_trivialising_cover hH hη fun i : K.1 =>
      (prod.map (𝟙 _) (distinctInclusion X K.1) ≫ restrictToTuple X B K.1) ≫ entryValue X B i
  choose R n r w hb' h using fun K => exists_isSymmetricAlgebra_nearTuple hf ha hZ hB hu hx (s K)
    (fun i => (hta K i).trans (Category.assoc _ _ _).symm) hα' hb
  refine isSymmetricAlgebra_of_cover hb (fun φ hφ => ?_) w hb' h
  refine isIso_of_forall_colourPullback_distinctRange φ fun K h₂ h₃ => hs ⟨K, h₂, h₃⟩ _ ?_
  have h₄ := hφ ⟨K, h₂, h₃⟩
  rw [colourPullback_comp rfl] at h₄
  exact h₄

end MainEquivalence

end
