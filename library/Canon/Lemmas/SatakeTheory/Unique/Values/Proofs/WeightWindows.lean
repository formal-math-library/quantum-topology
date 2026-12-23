import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SystemMaps
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LowerWindows
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenTwists

/-!
# The windows of half-twisted crystals of `IC_l`

Over an affine open of the curve with a coordinate the half-twisted crystal of a system `IC_l` is
that of the modules `IC_l` at the windows of all levels of `t^l`, and it vanishes off each of these
levels, as the system is isomorphic to one that is stable from there on.

## Main results

* `SatakeTheory.OpenWindow.zeroOver_openValue_of_isBounded`: the support.
* `SatakeTheory.OpenWindow.hasWeightWindows_rootedCrystals`: the windows.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry
open ClassicalLanglands hiding schemePrestack
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.OpenWindow

section Forms

variable {k : Type u} [Field k] [CharZero k] {T T' : ClassicalPrestack k}

/-- The two forms of pullback of crystals. -/
theorem crystalPullback_eq_hoPullback (F : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    crystalPullback F = hoPullback F :=
  rfl

/-- A value over which a crystal vanishes, with the functor in another form. -/
theorem mem_zeroCrystals_of_functor_eq {𝒞 : Type*} [Category* 𝒞] {P : 𝒞 ⥤ Crystals T'}
    {Q : 𝒞 ⥤ Crystals T} {R : Crystals T ⥤ Crystals T'} {O : Set T'.obj} {J : 𝒞}
    (h : ZeroOver O (P.obj J)) (e : P = Q ⋙ R) :
    (R.obj (Q.obj J)).as.as ∈ LanglandsTheory.Kashiwara.zeroCrystals T' O := by
  subst e
  exact mem_zeroCrystals_iff.2 h

end Forms

/-- Isomorphic values of functors, with the functors in another form. -/
theorem nonempty_iso_of_functor_eq {𝒮 ℳ 𝒟 𝒞 𝒞' ℬ ℒ : Type*} [Category* 𝒮] [Category* ℳ]
    [Category* 𝒟] [Category* 𝒞] [Category* 𝒞'] [Category* ℬ] [Category* ℒ] {P P' : ℒ ⥤ ℬ}
    {Q Q' : 𝒞' ⥤ ℬ} {R R' : 𝒞 ⥤ 𝒞'} {C : 𝒮 ⥤ 𝒞} {ι : 𝒮 ⥤ ℳ} {S : ℳ ⥤ 𝒟} {E : 𝒟 ⥤ 𝒞} {J : ℒ}
    {I : 𝒮} {M : ℳ} (e : P.obj J ≅ Q.obj (R.obj (C.obj I))) (hC : C = ι ⋙ S ⋙ E) (hM : ι.obj I = M)
    (hP : P = P') (hQ : Q = Q') (hR : R = R') :
    Nonempty (P'.obj J ≅ Q'.obj (R'.obj (E.obj (S.obj M)))) := by
  subst hC hM hP hQ hR
  exact ⟨e⟩

section Dominant

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) (T : BorelTorus k H Λ) (σ : MatrixRealisation k H)

include hH in
/-- The levels and the modules `IC_l` of a weight are those of a dominant one. -/
theorem exists_isDominant_isIntersectionCohomology (l : Λ →+ ℤ) :
    ∃ m, T.IsDominant m ∧ (∀ N, σ.IsBounded N (T.loopPoint l) → σ.IsBounded N (T.loopPoint m)) ∧
      ∀ N M, σ.IsIntersectionCohomology T N l M → σ.IsIntersectionCohomology T N m M := by
  obtain ⟨m, ⟨hm, hlm⟩, -⟩ := T.existsUnique_mem_arcOrbit hH (T.grassmannianPoint l)
  have h := LanglandsSatake.arcOrbit_eq_of_mem T hlm
  have hpts (N) : σ.schubertPoints T N l = σ.schubertPoints T N m := by
    simp only [MatrixRealisation.schubertPoints, h]
  have hcell (N) : σ.schubertCell T N l = σ.schubertCell T N m := by
    simp only [MatrixRealisation.schubertCell, MatrixRealisation.schubertVariety, hpts, h]
  have hb (N) (hl : σ.IsBounded N (T.loopPoint l)) : σ.IsBounded N (T.loopPoint m) :=
    (σ.schubertPoints_nonempty_iff T).1 (hpts N ▸ (σ.schubertPoints_nonempty_iff T).2 hl)
  exact ⟨m, hm, hb, fun N M hM => ⟨hb N hM.1, hcell N ▸ hM.2⟩⟩

end Dominant

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {σ : MatrixRealisation k H}
  (L : LatticeCrystals σ (P := σ.IsSatakeModule T)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k))
    fun _ _ => LanglandsSatake.isSatakeModule_pushforward σ hH)
  {l : Λ →+ ℤ} {A : σ.SatakeCategory T} (hσ : IsSelfDual σ)
  (hA : σ.IsIntersectionCohomologySystem T l A)

include hA

/-- **The half-twisted crystal of `IC_l`** over an open vanishes off every level of `t^l`. -/
theorem zeroOver_openValue_of_isBounded {N : ℕ} (hl : σ.IsBounded N (T.loopPoint l)) :
    ZeroOver (openSchemeWindow hV hs hH 𝒜 F T hσ N).off
      ((crystalPullback ((chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0))).obj
        ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj
          ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj
            A))) := by
  obtain ⟨m, hm, hb, hI⟩ := exists_isDominant_isIntersectionCohomology hH T σ l
  obtain ⟨B, hB, hB'⟩ := σ.exists_isIntersectionCohomology_stableFrom hH T hm (hb N hl)
  obtain ⟨e⟩ := (σ.nonempty_iso_intersectionCohomologySystem_iff hH T hm hm ⟨N, hB'⟩
    ⟨hA.choose, fun n hn => hI n _ (hA.choose_spec n hn)⟩).2 rfl
  obtain ⟨i⟩ := (L.levelFunctors (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0
    1).nonempty_functor_obj_iso (R := k) (A := B) hB fun n hn =>
      MatrixRealisation.IsIntersectionCohomology.isSatakeModule hH T σ hm (hB' n hn)
  let K := (chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0)
  obtain ⟨α⟩ := nonempty_openLoops_hom hH 𝒜 F hL hV hs
  have hS : {a | (chartedMovingClass hV hs hH 𝒜 F).level σ N a} =
      {z | LoopChain.hasLevel σ N 0 1 ((loopsOf hH 𝒜 F hasOneLabel_identity hL startEnd K
        fun a => a.property).obj z)} :=
    Set.ext fun a => (ofLevel_iff_of_class α).symm
  have h := zeroOver_pullback_rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd K
    (fun a => a.property) (β := restrictCentre (isChartedIn.map hH) (openSign H V))
    (isDoubleCover_canonicalRoots hH (spinorRootChain hH 𝒜 F)
      (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) (fun a => a.property) (Iso.refl _)
      fun a => isNegation_grassmannianSign a.obj.obj) σ
    (mem_zeroCrystals_iff.2 ((mem_zeroCrystals_iff.1 ((L.spread _ 0 1 N).property _)).of_iso
      (i ≪≫ (L.toCrystals _ 0 1 k).mapIso e)))
  rw [← hS] at h
  exact h

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}

/-- **The half-twisted crystal of `IC_l`** has the windows of `l`. -/
theorem hasWeightWindows_rootedCrystals (hLE : L.crystal = levelCrystal σ T E) :
    HasWeightWindows hV hs hH 𝒜 F hL T hσ E
      ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj
        ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj A))
      l where
  nonempty_iso {N I} hI := by
    obtain ⟨m, hm, -, h⟩ := exists_isDominant_isIntersectionCohomology hH T σ l
    obtain ⟨e⟩ := nonempty_openValue_iso_of_isIntersectionCohomology hV hs hH 𝒜 F hL T L hσ hA
      ⟨I.obj, MatrixRealisation.IsIntersectionCohomology.isSatakeModule hH T σ hm (h N _ hI)⟩ hI
    rw [hLE] at e
    exact nonempty_iso_of_functor_eq e (levelCrystal_eq _ _ _ _) rfl rfl rfl rfl
  mem_zeroCrystals hl :=
    mem_zeroCrystals_of_functor_eq (zeroOver_openValue_of_isBounded hV hs hH 𝒜 F hL T L hσ hA hl)
      ((crystalPullback_comp (LocalHecke.openChains hL hH 𝒜 F) (LocalHecke.chainsInι hL V)).trans
        (congrArg₂ (· ⋙ ·) (crystalPullback_eq_hoPullback _) (crystalPullback_eq_hoPullback _)))

end SatakeTheory.OpenWindow

end
