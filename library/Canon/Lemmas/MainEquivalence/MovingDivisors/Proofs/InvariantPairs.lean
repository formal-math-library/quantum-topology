import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainComparison
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ComparedChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FiniteTypeRoots
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledRetracts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PartsOffPoints
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.CoverRetracts
import Canon.Lemmas.MainEquivalence.Zeros.OrderedLabels

/-!
# The invariants of the sheaf of a colour over ordered zeros

Take pairs of bundles that agree off the zeros of a section of a line. Over the scheme of ordered
zeros a Hecke colour gives a sheaf on these pairs, and the permutations of the zeros act on it. Its
invariants are a sheaf on all pairs. Where the zeros have labels that are equal or do not meet, they
are a retract of the sheaf of the colour on labelled chains.

## Main result

* `SatakeTheory.MainEquivalence.isLabelledRetract_of_isOrderedZeros`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry LanglandsSpectral HopfAlgebra
open LanglandsTheory InfinityCat MainEquivalence SSet SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd)

namespace SatakeTheory.MainEquivalence

/-- Retracts of an inverse image of an inverse image. -/
theorem nonempty_retract_colourPullback_comp {k : Type u} [Field k] [CharZero k]
    {P Q T : ClassicalPrestack k} (x : P.toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (c : Q.toBasedCategory ⥤ᵇ T.toBasedCategory) {a : sheafColours P.deRham}
    {M : sheafColours Q.deRham} {N : sheafColours T.deRham}
    (r : Retract a ((colourPullback (deRhamMap x)).obj M))
    (i : M ≅ (colourPullback (deRhamMap c)).obj N) :
    Nonempty (Retract a ((colourPullback (deRhamMap (x.comp c))).obj N)) := by
  rw [← colourPullback_of_comp (LanglandsTheory.deRhamMap_comp_eq x c)]
  exact ⟨r.trans (.ofIso ((colourPullback (deRhamMap x)).mapIso i))⟩

section Families

variable {k : Type u} [CommRing k] {S R A : CommAlgCat.{u} k}

/-- Base changes of quasi-compact and quasi-separated families are such families. -/
theorem compactSpace_familyPullback {U : Over (Spec (CommRingCat.of k))}
    (p : U ⟶ (algSpec (.of k)).obj (op S)) [CompactSpace U.left] [QuasiSeparatedSpace U.left]
    (f : S ⟶ R) : CompactSpace (familyPullback p f).left ∧
      QuasiSeparatedSpace (familyPullback p f).left := by
  let q := Limits.pullback.fst p ((algSpec (.of k)).map f.op)
  have : IsAffineHom q.left :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback p _).map (Over.forget _)).flip
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  exact ⟨QuasiCompact.compactSpace_of_compactSpace q.left,
    quasiSeparatedSpace_of_quasiSeparated q.left⟩

variable {X : Over (Spec (CommRingCat.of k))} {ι : Type*} {G : Type*}
  {b : G → ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
  {z : ι → ((algSpec (.of k)).obj (op A) ⟶ X)}
  (hz : ∀ σ j, ∃ i, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z i)
  {g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
  {x : ι → (testScheme R ⟶ X)} (hg : ∀ j, testHom (affineMap g) ≫ z j = x j)

include hz hg in
/-- A map that permutes labels keeps those that are equal or do not meet if it fixes a point. -/
theorem label_eq_of_fixed (hx : ∀ i j, x i = x j ∨
      LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left) {F : Type u} [Field F]
    [Algebra k F] (y : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)
    {σ : G} (h : (y.comp g).comp (b σ) = y.comp g) (j) :
    testHom (affineMap (g.comp (b σ))) ≫ z j = x j := by
  obtain ⟨i, hi⟩ := hz σ j
  have h₁ : testHom (affineMap (g.comp (b σ))) ≫ z j = x i := by
    rw [affineMap_comp, PuncturedDiscData.testHom_comp, Category.assoc, ← hg]
    exact congrArg (_ ≫ ·) hi
  have h₂ : testHom (affineMap y) ≫ x i = testHom (affineMap y) ≫ x j := by
    rw [← h₁, ← hg, ← Category.assoc, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
      ← PuncturedDiscData.testHom_comp, ← affineMap_comp, ← affineMap_comp]
    exact congrArg (fun m => testHom (affineMap m) ≫ z j) h
  refine h₁.trans ((hx i j).resolve_right fun h' => ?_)
  obtain ⟨t⟩ : Nonempty (testScheme (.of k F)).left := inferInstanceAs (Nonempty (Spec (.of F)))
  refine LiesOffGraphs.restrict h' (testHom (affineMap y)).left t PUnit.unit ?_
  exact congrArg (_ ≫ ·) ((congrArg (fun m => m.left) h₂.symm).trans (Category.id_comp _).symm)

end Families

section Base

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H)))
  {S R A : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {p' : U' ⟶ (algSpec (.of k)).obj (op R)}
  {q : U' ⟶ U} {f : S ⟶ R} (hq : IsPullback q p' p ((algSpec (.of k)).map f.op))

/-- Pairs over an extension of the base lie over the extension. -/
theorem extendPairs_comp_pairsToBase
    {g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} (hg : affineMap g = f) :
    (extendPairs L hq v).comp (pairsToBase L) = (pairsToBase L).comp g := by
  rw [affineMap_injective (hg.trans (Category.comp_id f).symm :
    affineMap g = affineMap (ClassicalPrestack.ofFunctorMap (coyoneda.map f.op)))]
  rfl

/-- Pairs over an extension with a map to another one, as pairs over that. -/
abbrev pairsOverMap {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    {g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
    (hg : affineMap (g.comp φ) = f) : (rootedPairsOff L p' (q ≫ v)).toBasedCategory ⥤ᵇ
      (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory :=
  pairOfEq (A := (pairsToBase L).comp g) (B := extendPairs L hq v)
    (extendPairs_comp_pairsToBase L hq hg).symm

end Base

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {S A : CommAlgCat.{u} k}

/-- **Pairs of bundles with roots that agree on a part** come from algebras of finite type. -/
theorem exists_finiteType_rootedPairsOff {U : Over (Spec (CommRingCat.of k))}
    {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} (hH : IsReductive k H)
    [Algebra.FiniteType k S] [CompactSpace U.left] [QuasiSeparatedSpace U.left]
    (a : (rootedPairsOff L p v).obj) :
    ∃ x, Algebra.FiniteType k ((rootedPairsOff L p v).p.obj x) ∧ Nonempty (x ⟶ a) :=
  _root_.MainEquivalence.exists_finiteType_fiberProduct
    (fun y => exists_finiteType_squareRootPoint y (exists_finiteType_bundlesOver hH _))
    (fun y => exists_finiteType_squareRootPoint y (exists_finiteType_bundlesOver hH _))
    PartialBundle.exists_finiteType_factor a

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  {U : Over (Spec (CommRingCat.of k))} {p' : U ⟶ (algSpec (.of k)).obj (op A)}
  {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}

section Retract

variable {G : Type*} [Group G] [Finite G]
  {b : G → ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hbφ : ∀ σ, (b σ).comp φ = φ}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op A) ⟶ X)}
  (hz : ∀ σ j, ∃ i, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z i)
  {W : Over (Spec (CommRingCat.of k))} {p : W ⟶ (algSpec (.of k)).obj (op S)} {v : W ⟶ X}
  [Mono (lift v p)] [CompactSpace W.left] [QuasiSeparatedSpace W.left] {q : U ⟶ W}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U)
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)
  (M : ActedSheaf (deRhamMap_moveFirst_comp hb hbφ (pairsToBase (p := p) (v := v) L)))
  {K : sheafColours (rootedPairsOff L p v).deRham}
  {κ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ (pairsToBase L)))).obj K}
  {R : CommAlgCat.{u} k} {f : S ⟶ R} {x : Fin (n + 1) → (testScheme R ⟶ X)}
  {g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
  (hg : affineMap (g.comp φ) = f) (hgx : ∀ j, testHom (affineMap g) ≫ z j = x j)
  (e : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => x i.down) ≅ familyPullback p f)
  (he : e.hom ≫ lift (Limits.pullback.fst p (testHom f) ≫ v) (Limits.pullback.snd _ _) =
    graphsComplementι _)

include hz hg hgx he in
/-- **Invariants are a retract** of the sheaf on labelled chains, over extensions with a map to the
cover. -/
theorem exists_retract_of_isUniversalInvariant (hH : IsReductive k H)
    (hφ : (affineMap φ).hom.toRingHom.Finite) (hb₁ : b 1 = BasedFunctor.id _)
    (hS : Algebra.FiniteType k S) (hS' : IsReduced S)
    (ht : ∀ {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
      (x x' : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory),
        x.comp φ = x'.comp φ → ∃ σ, x.comp (b σ) = x')
    (i : M.obj ≅ (colourPullback (deRhamMap
      ((coverLabels L hq d hd).chains (isStep_colourAction id)))).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀))))
    (hκ : IsUniversalInvariant (fun _ : Unit => M.toBase fun σ =>
      deRhamMap_moveFirst_snd (pairsToBase L) (hbφ σ)) fun _ => κ)
    (hR : Algebra.FiniteType k R)
    (hx : ∀ i j, x i = x j ∨ LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left)
    (hu : ∀ g' : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory,
      affineMap (g'.comp φ) = f → (∀ j, testHom (affineMap g') ≫ z j = x j) → g' = g) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (p₁ : U ⟶ testScheme R) (q₁ : U ⟶ W)
      (hq : IsPullback q₁ p₁ p (testHom f))
      (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => x i.down) ≅ U)
      (hd : d.hom ≫ lift (q₁ ≫ v) p₁ = graphsComplementι _)
      (c : (rootedPairsOff L p₁ (q₁ ≫ v)).toBasedCategory ⥤ᵇ
        (labelsActionFibre L (id : Fin (n + 1) → _)).toBasedCategory)
      (_ : labelledPairs (ρ := mapOperation (colourAction.{u + 1} n id)) (l := actionLabels.{u} id)
        L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction id))),
        Nonempty (Retract ((colourPullback (deRhamMap (extendPairs L hq v))).obj K)
          ((colourPullback (deRhamMap c)).obj
            ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀))))) := by
  have hq' : IsPullback (Limits.pullback.fst p (testHom f)) (Limits.pullback.snd _ _) p
    (testHom f) := .of_hasPullback _ _
  let x₀ := pairsOverMap (v := v) L hq' hg
  obtain ⟨w, hw, hw'⟩ := exists_labels_of_comp (ρ := mapOperation (colourAction.{u + 1} n id))
    (l := actionLabels.{u} id) (fiberProduct_condition φ (pairsToBase L)) hq d hd (x := x₀)
    (t := pairsToBase L) (g := g) rfl (pairOfEq_comp_snd _) hgx (isStep_colourAction id)
  let N : Subgroup G :=
    { carrier := {σ | g.comp (b σ) = g}
      mul_mem' {σ τ} h h' := (congrArg g.comp (hb σ τ)).symm.trans
        ((congrArg (fun m => BasedFunctor.comp m (b τ)) h).trans h')
      one_mem' := congrArg g.comp hb₁
      inv_mem' {σ} h := (congrArg (fun m => BasedFunctor.comp m (b σ⁻¹)) h).symm.trans
        (congrArg g.comp ((hb σ σ⁻¹).trans ((congrArg b (mul_inv_cancel σ)).trans hb₁))) }
  obtain ⟨_, _⟩ := compactSpace_familyPullback p f
  obtain ⟨r⟩ := nonempty_retract_of_stabiliser (ha := hb) (g := (pairsToBase L).comp g) M hφ hb₁ hS
    hS' ht hκ (fun a _ => exists_finiteType_rootedPairsOff hH a)
    (extendPairs_comp_pairsToBase (v := v) L hq' hg).symm N
    (fun σ hσ => congrArg (pairsToBase L).comp hσ)
    fun y σ h => hu _ ((congrArg (fun m => affineMap (g.comp m)) (hbφ σ)).trans hg)
      (label_eq_of_fixed hz hgx hx (y.comp (pairsToBase L)) h)
  have θ := nonempty_labelledPairs_chains (ρ := mapOperation (colourAction.{u + 1} n id))
    (l := actionLabels.{u} id) hq' hw e.hom he (h := isStep_colourAction id)
  rw [hw'] at θ
  exact ⟨familyPullback p f, Limits.pullback.snd _ _, Limits.pullback.fst _ _, hq', e, he,
    x₀.comp ((coverLabels L hq d hd).chains (isStep_colourAction id)), θ.some,
      nonempty_retract_colourPullback_comp (M := M.obj) x₀ _ r i⟩

end Retract

/-- **The invariants of the sheaf of a colour over ordered zeros** are a retract of the sheaf on
labelled chains. -/
theorem isLabelledRetract_of_isOrderedZeros (hH : IsReductive k H) (hS : Algebra.FiniteType k S)
    (hS' : IsReduced S) {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
    {s : SectionOfLine ℓ} [Mono (lift s.partToCurve s.partToBase)]
    {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (algSpec (.of k)).obj (op S)}
    {y : ULift.{u} (Fin (n + 1)) → (T ⟶ X)} {a : Equiv.Perm (ULift.{u} (Fin (n + 1))) → (T ⟶ T)}
    (h : s.IsOrderedZeros p y a) (e : (algSpec (.of k)).obj (op A) ≅ T)
    (he : e.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op)
    {b : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
      ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
    (hba : ∀ σ, e.hom ≫ a σ = (algSpec (.of k)).map (affineMap (b σ)).op ≫ e.hom)
    {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hbφ : ∀ σ, (b σ).comp φ = φ} {q : U ⟶ s.part}
    (hq : IsPullback q p' s.partToBase ((algSpec (.of k)).map (affineMap φ).op))
    (d : graphsComplement (fun i => e.hom ≫ y i) ⟶ U)
    (hd : d ≫ lift (q ≫ s.partToCurve) p' = graphsComplementι _)
    (M : ActedSheaf (deRhamMap_moveFirst_comp hb hbφ (pairsToBase L)))
    (i : M.obj ≅ (colourPullback (deRhamMap
      ((coverLabels L (z := fun j => e.hom ≫ y ⟨j⟩) hq d hd).chains (isStep_colourAction id)))).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀))))
    {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    {κ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ (pairsToBase L)))).obj K}
    (hκ : IsUniversalInvariant (fun _ : Unit => M.toBase fun σ =>
      deRhamMap_moveFirst_snd (pairsToBase L) (hbφ σ)) fun _ => κ)
    (hφ : (affineMap φ).hom.toRingHom.Finite) (hb₁ : b 1 = BasedFunctor.id _)
    (ht : ∀ {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
      (x x' : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory),
        x.comp φ = x'.comp φ → ∃ σ, x.comp (b σ) = x') :
    IsLabelledRetract hG id hv₀ s K := fun {R} f x hR _ hx hx' => by
  have hg := (h.existsUnique_affineMap e he hx).choose_spec
  have hs := s.compactSpace_part
  have := hs.1
  have := hs.2
  have hc := hx.isComplement.choose_spec
  have := hc.1
  exact exists_retract_of_isUniversalInvariant (hb := hb) (v := s.partToCurve) hG hv₀
    (z := fun j => e.hom ≫ y ⟨j⟩) (fun σ j => ⟨(σ ⟨j⟩).down, by
      rw [← Category.assoc, ← hba, Category.assoc, h.comp_zero]⟩) hq d hd M hg.1.1
    (fun j => hg.1.2 ⟨j⟩) (asIso hx.isComplement.choose) hc.2 hH hφ hb₁ hS hS' ht i hκ
      inferInstance hx' fun g' h h' => hg.2 g' ⟨h, fun j => h' j.down⟩

end SatakeTheory.MainEquivalence

end
