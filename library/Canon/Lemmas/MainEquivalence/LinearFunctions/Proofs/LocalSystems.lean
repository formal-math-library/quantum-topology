import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LocalSystemsFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Functions on local systems

Let `f : Z ⟶ B` be an affine left fibration of prestacks and `X` a smooth proper connected curve.
The functions on the local systems on `X` with values in `Z`, as a sheaf on those with values in
`B`, are the homology of the functions on maps to `Z` near finite subsets of `X`, by restriction.
This is `MainEquivalence.exists_isUniversalArrowTo_ranEvaluation` in monoidal homotopy categories.

## Main results

* `MainEquivalence.map_restrictFunctions`: functions restrict along composites.
* `MainEquivalence.exists_isUniversalArrowTo_functions`: functions on local systems.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section

variable {S S' Y Y' Z : Prestack k} {p : S' ⟶ S} {p' : Y' ⟶ Y} {π : Y ⟶ S} {g : Y' ⟶ S'}
  (w : p' ≫ π = g ≫ p) {r : Z ⟶ S'} {c : Y' ⟶ Z} (hc : c ≫ r = g)

/-- Functions restrict along composites. -/
theorem map_restrictFunctions {V V' : Prestack k} {f : V' ⟶ V} {u : Z ⟶ V'} {v : S' ⟶ V}
    (h : u ≫ f = r ≫ v) {u' : Y' ⟶ V'} (hu : c ≫ u = u') (h' : u' ≫ f = g ≫ v)
    {b : sheafColours V} (β : (colourPullback f).obj b ⟶ 𝟙_ _)
    (h₀ : (colourPullback g).obj ((colourPullback v).obj b) =
      (colourPullback c).obj ((colourPullback r).obj ((colourPullback v).obj b))) :
    eqToHom h₀ ≫ (colourPullback c).map (restrictFunctions h β) ≫ η (colourPullback c) =
      restrictFunctions h' β := by
  subst hu
  obtain ⟨d, hd, hd'⟩ := SatakeTheory.CoarseFunctor.exists_colourPullback_comp c u
  have hη : d.hom.app (𝟙_ _) ≫ η (colourPullback (c ≫ u)) =
      (colourPullback c).map (η (colourPullback u)) ≫ η (colourPullback c) := by
    rw [← cancel_epi (ε (colourPullback u ⋙ colourPullback c)),
      NatTrans.IsMonoidal.unit_assoc (τ := d.hom), Functor.Monoidal.ε_η]
    exact (Functor.Monoidal.ε_η (colourPullback u ⋙ colourPullback c)).symm
  obtain ⟨e₁, h₁⟩ : ∃ e : (colourPullback r).obj ((colourPullback v).obj b) =
      (colourPullback u).obj ((colourPullback f).obj b), restrictFunctions h β =
        eqToHom e ≫ (colourPullback u).map β ≫ η (colourPullback u) := ⟨_, rfl⟩
  obtain ⟨e₂, h₂⟩ : ∃ e : (colourPullback g).obj ((colourPullback v).obj b) =
      (colourPullback (c ≫ u)).obj ((colourPullback f).obj b), restrictFunctions h' β =
        eqToHom e ≫ (colourPullback (c ≫ u)).map β ≫ η (colourPullback (c ≫ u)) := ⟨_, rfl⟩
  -- The kernel is slow to compare identifications of pullbacks, so the pullbacks are generalised.
  generalize restrictFunctions h β = x at h₁ ⊢
  generalize (colourPullback r).obj ((colourPullback v).obj b) = B at *
  subst e₁
  obtain ⟨q, hq⟩ := hd' ((colourPullback f).obj b)
  have hn := congrArg (eqToHom h₀ ≫ · ≫ η (colourPullback (c ≫ u))) (d.hom.naturality β)
  simp only [hq, Category.assoc, eqToHom_trans_assoc] at hn
  rw [eqToHom_refl, Category.id_comp] at h₁
  rw [h₁, h₂, Functor.map_comp, Category.assoc, ← hη]
  exact hn

/-- **Restriction of functions as a universal arrow**, for the base change of an affine map. -/
theorem exists_isUniversalArrowTo_restrictFunctions [(colourPullback p').Full]
    [(colourPullback p').Faithful] {R} (adj : colourPullback r ⊣ R) {Q}
    (adjq : colourPullback π ⊣ Q) {e : R.obj (𝟙_ _) ⟶ (colourPullback p).obj (Q.obj (𝟙_ _))}
    (he : (colourPullback p).IsUniversalArrowTo e)
    (H : (colourPullback g).map e ≫ pullImage w (adjq.counit.app (𝟙_ _)) ≫ η (colourPullback p') =
      restrictImage hc (adj.counit.app (𝟙_ _)) ≫ η (colourPullback c))
    {V V' : Prestack k} {f : V' ⟶ V} (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) {u : Z ⟶ V'} {v : S' ⟶ V}
    (sq : IsPullback (Hom.points u) (Hom.points r) (Hom.points f) (Hom.points v)) {u' : Y' ⟶ V'}
    (hu : c ≫ u = u') (w' : u' ≫ f = g ≫ v) {b : sheafColours V}
    {β : (colourPullback f).obj b ⟶ 𝟙_ _} (hβ : IsDirectImage f β)
    {C : sheafColours S} {α : (colourPullback π).obj C ⟶ 𝟙_ _} (hα : IsDirectImage π α) :
    ∃ η : (colourPullback v).obj b ⟶ (colourPullback p).obj C,
      (colourPullback p).IsUniversalArrowTo η ∧
        (colourPullback g).map η ≫ restrictFunctions w α = restrictFunctions w' β := by
  have hw : u ≫ f = r ≫ v := prestackHom_ext sq.w
  have h : IsDirectImage r (restrictFunctions hw β) := by
    have h := (hβ.pullImage_of_isAffineMorphism hw hf ha sq).comp_iso
      (Functor.Monoidal.εIso (colourPullback u)).symm
    rw [pullImage, Category.assoc] at h
    exact h
  let θ := (Functor.Monoidal.εIso (colourPullback p')).symm ≪≫
    Functor.Monoidal.εIso (colourPullback c)
  obtain ⟨e₁, he₁, H₁⟩ := exists_isUniversalArrowTo_directImages w hc
    (isDirectImage_counit adj _) (isDirectImage_counit adjq _) he θ
    (by simpa [θ] using congrArg (· ≫ ε (colourPullback c)) H) h hα (Iso.refl _) θ
  refine ⟨e₁, he₁, ?_⟩
  have hθ : θ.hom ≫ η (colourPullback c) = η (colourPullback p') := by simp [θ]
  have hα' : restrictFunctions w α = pullImage w α ≫ η (colourPullback p') :=
    (Category.assoc _ _ _).symm
  rw [hα', ← hθ]
  refine Eq.trans ?_ ((congrArg (· ≫ η (colourPullback c)) H₁).trans ((Category.assoc _ _ _).trans
    (map_restrictFunctions hw hu w' β _)))
  simp only [Category.assoc]

end

section

variable (X : Over (Spec (CommRingCat.of k))) [GeometricallyConnected X.hom] [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left] {B Z : Prestack k} {f : Z ⟶ B}

/-- **Functions on local systems with values in an affine family** are the homology of functions
near finite subsets. -/
theorem exists_isUniversalArrowTo_functions (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) {b : sheafColours (ranSpread X B)}
    {β : (colourPullback (ranSpreadMap X f)).obj b ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ b => (colourPullback (ranSpreadMap X f)).map φ ≫ β)
    {M : sheafColours (localSystems X B)} {α : (colourPullback (localSystemsMap X f)).obj M ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ M =>
      (colourPullback (localSystemsMap X f)).map φ ≫ α) :
    ∃ η : (colourPullback (ranEvaluation X B)).obj b ⟶
        (colourPullback (prod.fst (localSystems X B) (ranSpace X))).obj M,
      (colourPullback (prod.fst (localSystems X B) (ranSpace X))).IsUniversalArrowTo η ∧
        (colourPullback (prod.map (localSystemsMap X f) (𝟙 (ranSpace X)))).map η ≫
            restrictFunctions (prod.map_fst (localSystemsMap X f) (𝟙 (ranSpace X))).symm α =
          restrictFunctions (ranEvaluation_ranSpreadMap X f) β := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hr := leftFibrations_ranSpreadMap X hf
  have hr' := isAffineMorphism_ranSpreadMap X hf ha
  let a := strictPullback.fst (ranEvaluation X B) (ranSpreadMap X f) hr
  have sq := (strictPullback.isPullback_points (ranEvaluation X B) (ranSpreadMap X f) hr).flip
  obtain ⟨c, hc', hc⟩ :=
    SatakeTheory.exists_hom_of_isPullback sq _ _ (ranEvaluation_ranSpreadMap X f)
  obtain ⟨R, adj, -⟩ := exists_iso_tensorRight_of_affine hm a
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hr)
    (hr'.of_isPullback_over hr (ranSpread X B).property (by
      rw [Hom.points_proj (ranEvaluation X B)]
      exact (Prestack.prod (localSystems X B) (ranSpace X)).property) sq)
  obtain ⟨Q, adjq, -⟩ := exists_iso_tensorRight_of_affine hm (localSystemsMap X f)
    (mappingFibration.leftFibrations_postcomp hf) (isAffineMorphism_localSystemsMap hf ha)
  obtain ⟨e, he, H⟩ := exists_isUniversalArrowTo_localSystemsMap X hf ha sq hc hc' adj adjq
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X (localSystems X Z)
  have := full_colourPullback (ranBase X (localSystems X Z))
  have := faithful_colourPullback (ranBase X (localSystems X Z))
  exact exists_isUniversalArrowTo_restrictFunctions (ranChange_fst X (localSystemsMap X f)).symm hc
    adj adjq he H hr hr' sq hc' (ranEvaluation_ranSpreadMap X f) hβ hα

end

end MainEquivalence
