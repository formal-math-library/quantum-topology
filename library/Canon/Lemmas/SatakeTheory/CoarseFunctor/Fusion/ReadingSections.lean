/-
Sections given by points, read over one space, are pullbacks of sections.
-/
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Reading

/-!
# Readings of sections over one space

A section of the coefficients along a space `K` gives sections of a family at the points which map
to `K`.  Read at the points of a space `Z` whose map to `K` does not depend on the operation, these
are the pullback of the section to `Z`.

## Main results

* `SatakeTheory.CoarseFunctor.reading_familyReading`: for tuples in one position over a category.
* `SatakeTheory.CoarseFunctor.ofSections_familyReading`: for one tuple.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {O D D' : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} D'] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {B E W Z K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {b : Z ⟶ B} {c : K ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

/-- A chain of tuples with one position which is kept is constant. -/
theorem eq_constChain {P : D ⥤ FinPtd.{w}} (h : HasOnePosition P) {n : ℕ}
    (σ : ComposableArrows D n) : σ ⋙ P = constChain (FinPtd.of 1) n := by
  refine CategoryTheory.Functor.hext (fun i => congrArg FinPtd.of (h.card _)) fun i j f => ?_
  have key : ∀ {c c' : ℕ} (_ : c = 1) (_ : c' = 1) (g : Fin c → Option (Fin c')),
      (∀ i, (g i).isSome) → HEq g (some : Fin 1 → Option (Fin 1)) := by
    rintro _ _ rfl rfl g hg
    exact heq_of_eq (funext fun i => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hg i)
      rw [hj, Subsingleton.elim j i])
  exact key (h.card _) (h.card _) _ fun s => h.isSome (σ.map f) s

/-- Sections over one space read at its points are tuples in one position. -/
theorem reading_constantFamily (G : D ⥤ FinPtd.{w}) (h : HasOnePosition (G ⋙ 𝟭 FinPtd.{w})) :
    reading (constantOperations Z) (snd _ _ ≫ b) p b h (pullback.snd _ _ ≫ snd _ _)
        (Category.assoc _ _ _) = fst _ _ ≫ constantFamily.ofSections b p := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  have e : (x.2 : ComposableArrows D m.unop.len) ⋙ G = constChain (FinPtd.of 1) m.unop.len :=
    eq_constChain h x.2
  refine CorrespondenceSimplex.ext (constantOperations Z) (snd _ _ ≫ b) p e ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ Z ◁ SSet.yonedaEquiv.symm x.1 ≫ sectionsEvaluation p b) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (lift_fst _ _).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ snd _ Z) ((pullback.lift_snd _ _ _).trans
      (eqToHom_partPoints_snd e).symm)).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).symm
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ Z)
      (pullback.lift_snd _ _ _))).symm
  · refine (lift_snd _ _).trans ((eqToHom_partPoints_fst e).symm.trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm

/-- **Sections given by points**, whose points over `Z` do not depend on the operation, are read as
their pullback to `Z`. -/
theorem reading_familyReading (G : D' ⥤ D) (h : HasOnePosition ((G ⋙ Ψ) ⋙ π))
    {ζ : imagePoints (G ⋙ Ψ) ω ⟶ K} (hζ : ζ ≫ c = pullback.snd _ _ ≫ β) {f : Z ⟶ K}
    (hf : f ≫ c = b) {z : nerve (Operation ((G ⋙ Ψ) ⋙ π)) ⊗ Z ⟶ imagePoints (G ⋙ Ψ) ω}
    (hz : z ≫ pullback.fst _ _ = fst _ _)
    (hza : z ≫ pullback.snd _ _ = nerveMap (Operation.along G (Ψ ⋙ π)) ▷ Z ≫ a)
    (hzf : z ≫ ζ = snd _ _ ≫ f) :
    pullback.lift (snd _ _ ≫ nerveMap G) (reading ω β p c h ζ hζ) (Category.assoc _ _ _) ≫
        familyReading p a hω hβ =
      fst _ _ ≫ underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) ≫
        constantFamily.ofSections b p := by
  have hι : imagePointsSpan G (allPositions (Ψ ⋙ π)) (familyReading.points a)
      (familyReading.points_operation a hω) ≫ ζ = (pullback.snd _ _ ≫ snd _ _) ≫ f := by
    have k₁ : imagePointsKept (ω₂ := constantOperations Z) G (allPositions (Ψ ⋙ π)) ≫
        pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (imageKept G (allPositions (Ψ ⋙ π))) :=
      pullback.lift_fst _ _ _
    have k₂ : imagePointsKept (ω₂ := constantOperations Z) G (allPositions (Ψ ⋙ π)) ≫
        pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have e : imagePointsSpan G (allPositions (Ψ ⋙ π)) (familyReading.points a)
        (familyReading.points_operation a hω) =
          lift (pullback.fst _ _ ≫ nerveMap (keepImage G (allPositions (Ψ ⋙ π))))
            (pullback.snd _ _ ≫ snd _ _) ≫ z := by
      refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans ?_)
        ((pullback.lift_snd _ _ _).trans ?_)
      · rw [Category.assoc, hz, lift_fst]
      · rw [Category.assoc, hza, lift_whiskerRight_assoc, familyReading.points, comp_lift_assoc,
          reassoc_of% k₁, reassoc_of% k₂, Category.assoc]
        rfl
    rw [e, Category.assoc, hzf, lift_snd_assoc]
  refine (reading_span (allPositions (Ψ ⋙ π)) (familyReading.points a)
    (familyReading.points_operation a hω) (familyReading.points_base a hβ) h h hζ).trans ?_
  simp only [hι]
  have hR : underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) ≫
      (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (b ▷ NFin.{w})).ι ≫ fst _ _ =
      (underlying (coCartesianSectionsProj p (c ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (c ▷ NFin.{w})).ι ≫ fst _ _ ≫ (MonoidalClosed.pre f).app E := by
    rw [underlyingMap_ι_assoc, reassoc_of% sectionsPullback_ι p f hf, whiskerRight_fst]
  refine (whiskerRight_reading (g := G ⋙ Ψ ⋙ π) (ω := constantOperations Z) (β := snd _ _ ≫ b) p h
    _ hR (pullback.snd _ _ ≫ snd _ _) (Category.assoc _ _ _) _).symm.trans ?_
  exact (congrArg (_ ≫ ·) (reading_constantFamily _ h)).trans (whiskerRight_fst_assoc _ _ _)

/-- **Sections over one position** are read as their pullback along the points of `Z`. -/
theorem ofSections_familyReading {d : D} {r : Fin (π.obj (Ψ.obj d)).card} (hr : ∀ s, s = r)
    {ζ : pullback (SSet.const (nerveEquiv.symm (Operation.identity (Ψ.obj d) r)) :
      Δ[0] ⟶ nerve (Operation π)) ω ⟶ K} (hζ : ζ ≫ c = pullback.snd _ _ ≫ β) {f : Z ⟶ K}
    (hf : f ≫ c = b) {z : Z ⟶ pullback (SSet.const (nerveEquiv.symm (Operation.identity
      (Ψ.obj d) r)) : Δ[0] ⟶ nerve (Operation π)) ω}
    (hza : z ≫ pullback.snd _ _ =
      lift (SSet.const (nerveEquiv.symm (Operation.identity (π := Ψ ⋙ π) d r))) (𝟙 Z) ≫ a)
    (hzf : z ≫ ζ = f) {s : (underlying (coCartesianSectionsProj p (c ▷ NFin.{w})) : SSet.{w}) ⟶
      pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p)}
    (hs : s ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm d))
    (hs' : s ≫ pullback.snd _ _ = correspondenceFamily.ofSections hr ω β p c ζ hζ) :
    s ≫ familyReading p a hω hβ =
      underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) ≫
        constantFamily.ofSections b p := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  have e : constChain d m.unop.len ⋙ Ψ = constChain (Ψ.obj d) m.unop.len :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Ψ.map_id d)
  have h₁ : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app m (s.app m x) =
      constChain d m.unop.len := ConcreteCategory.congr_hom (NatTrans.congr_app hs m) x
  have h₂ : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app m (s.app m x) =
      (correspondenceFamily.ofSections hr ω β p c ζ hζ).app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs' m) x
  refine (CorrespondenceSimplex.span_congr (allPositions (Ψ ⋙ π)) p (familyReading.points a)
    (familyReading.points_operation a hω) (familyReading.points_base a hβ) h₁ h₂
      (CorrespondenceSimplex.fst_comp p (s.app m x)) e).trans ?_
  have hc : (Ψ ⋙ π).obj d = FinPtd.of 1 := congrArg FinPtd.of ((Fintype.card_fin _).symm.trans
    (Fintype.card_eq_one_iff.2 ⟨r, hr⟩))
  have e' : constChain d m.unop.len ⋙ Ψ ⋙ π = constChain (FinPtd.of 1) m.unop.len := by
    rw [← hc]
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq ((Ψ ⋙ π).map_id d)
  refine CorrespondenceSimplex.ext (constantOperations Z) (snd _ _ ≫ b) p e' ?_
  have hR : underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) ≫
      (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (b ▷ NFin.{w})).ι ≫ fst _ _ =
      (underlying (coCartesianSectionsProj p (c ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (c ▷ NFin.{w})).ι ≫ fst _ _ ≫ (MonoidalClosed.pre f).app E := by
    rw [underlyingMap_ι_assoc, reassoc_of% sectionsPullback_ι p f hf, whiskerRight_fst]
  have key (Q : partPoints (constantOperations Z) (constChain d m.unop.len ⋙ Ψ ⋙ π) ⟶
      partPoints ω (constChain (Ψ.obj d) m.unop.len))
      (Q' : partPoints (constantOperations Z) (constChain d m.unop.len ⋙ Ψ ⋙ π) ⟶
        partPoints (constantOperations Z) (constChain (FinPtd.of 1) m.unop.len))
      (hQ : Q ≫ partPoints.toSpace hr ω ζ m.unop.len = Q' ≫ partPoints.toSpace (X := FinPtd.of 1)
        (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z)
          (pullback.snd _ _ ≫ snd _ _) m.unop.len ≫ f ▷ _) :
      Q ≫ sectionsToSimplex hr ω p c ζ x = Q' ≫ sectionsToSimplex (X := FinPtd.of 1)
        (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z) p b
          (pullback.snd _ _ ≫ snd _ _) ((underlyingMap (sectionsPullback p f hf)
            (sectionsPullback_proj p f hf)).app m x) := by
    rw [sectionsToSimplex, sectionsToSimplex, ← SSet.yonedaEquiv_symm_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, sectionsEvaluation_restrict p _ hR,
      MonoidalCategory.whisker_exchange_assoc, reassoc_of% hQ]
  refine (Category.assoc _ _ _).symm.trans (key _ (eqToHom (congrArg _ e')) ?_)
  have key' (S : partPoints (constantOperations Z) (constChain d m.unop.len ⋙ Ψ ⋙ π) ⟶
      partPoints ω (constChain d m.unop.len ⋙ Ψ))
      (T : partPoints ω (constChain d m.unop.len ⋙ Ψ) ⟶ partPoints ω (constChain (Ψ.obj d) _))
      (T' : partPoints (constantOperations Z) (constChain d m.unop.len ⋙ Ψ ⋙ π) ⟶
        partPoints (constantOperations Z) (constChain (FinPtd.of 1) m.unop.len))
      (hS₁ : S ≫ pullback.fst _ _ ≫ SubOperation.levelMap _ =
        pullback.fst _ _ ≫ SubOperation.levelMap _)
      (hS₂ : S ≫ pullback.snd _ _ = (pullback.snd _ _ ≫ snd _ _) ≫
        lift (SSet.const (nerveEquiv.symm (Operation.identity (π := Ψ ⋙ π) d r))) (𝟙 Z) ≫ a)
      (hT₁ : T ≫ pullback.fst _ _ ≫ SubOperation.levelMap _ =
        pullback.fst _ _ ≫ SubOperation.levelMap _)
      (hT₂ : T ≫ pullback.snd _ _ = pullback.snd _ _)
      (hT₁' : T' ≫ pullback.fst _ _ ≫ SubOperation.levelMap _ =
        pullback.fst _ _ ≫ SubOperation.levelMap _)
      (hT₂' : T' ≫ pullback.snd _ _ = pullback.snd _ _) :
      (S ≫ T) ≫ partPoints.toSpace hr ω ζ m.unop.len = T' ≫ partPoints.toSpace (X := FinPtd.of 1)
        (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z)
          (pullback.snd _ _ ≫ snd _ _) m.unop.len ≫ f ▷ _ := by
    have q : S ≫ T ≫ partPoints.toIdentity hr ω m.unop.len = (pullback.snd _ _ ≫ snd _ _) ≫ z := by
      refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, Category.assoc, partPoints.toIdentity, pullback.lift_snd, hT₂, hS₂,
        Category.assoc _ z, hza]
    rw [partPoints.toSpace, partPoints.toSpace, lift_whiskerRight, comp_lift, comp_lift]
    refine congrArg₂ lift ?_ ?_
    · rw [Category.assoc, reassoc_of% q, hzf, partPoints.toIdentity, pullback.lift_snd_assoc,
        Category.assoc, reassoc_of% hT₂']
    · rw [Category.assoc, hT₁, hS₁, hT₁']
  refine key' _ _ _ ?_ ?_ (eqToHom_partPoints_fst e) (eqToHom_partPoints_snd e)
    (eqToHom_partPoints_fst e') (eqToHom_partPoints_snd e')
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SubOperation.levelMap _)
      (partPoints.span_fst _ _ _ _)).trans (Category.assoc _ _ _))
  · refine (partPoints.span_snd _ _ _ _).trans ((toKept_points a _).trans ?_)
    have e₁ : SubOperation.toKeptOperation (allPositions (Ψ ⋙ π)) (constChain d m.unop.len) ⋙
        KeptOperation.toWhole (allPositions (Ψ ⋙ π)) =
          (Functor.const _).obj (Operation.identity (π := Ψ ⋙ π) d r) :=
      congrArg (SubOperation.keep (allPositions (Ψ ⋙ π)) (constChain d m.unop.len) ⋙ ·)
        (SubOperation.toOperation_constChain (π := Ψ ⋙ π) hr m.unop.len)
    rw [e₁, comp_lift_assoc, Category.comp_id]
    rfl

end SatakeTheory.CoarseFunctor

end
