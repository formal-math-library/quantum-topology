import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseExtension
import Canon.Lemmas.InfinityCat.LeftFibrationHom
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.PointedMorita.Proofs.LeftFibration

/-!
# Chains of composite algebras along left fibrations

A symmetric monoidal left fibration, such as the functor that forgets the points of pointed objects,
keeps and reflects chains of composite algebras.

## Main results

* `InfinityCat.range_algLevelIncl`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat

/-- A map between simplicial subsets is a base change if the source is a preimage. -/
theorem isPullback_of_eq_preimage {X Y : SSet.{u}} {f : X ⟶ Y} {A : X.Subcomplex}
    {B : Y.Subcomplex} (h : A = B.preimage f) {g : (A : SSet.{u}) ⟶ (B : SSet.{u})}
    (hg : g ≫ B.ι = A.ι ≫ f) : IsPullback A.ι g f B.ι := by
  subst h
  obtain rfl : g = B.fromPreimage f := (cancel_mono B.ι).1 hg
  exact isPullback_fromPreimage f B

/-- The image of a base change is the preimage of the image. -/
theorem range_eq_preimage_of_isPullback {A B X Y : SSet.{u}} {a : A ⟶ X} {b : A ⟶ B} {c : X ⟶ Y}
    {d : B ⟶ Y} (s : IsPullback a b c d) :
    Subcomplex.range a = (Subcomplex.range d).preimage c := by
  refine le_antisymm ?_ fun Δ x ⟨y, hy⟩ => ?_
  · rintro Δ _ ⟨x, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app s.w Δ) x).symm⟩
  · obtain ⟨w, hw, -⟩ := exists_app_of_isPullback s x y hy.symm
    exact ⟨w, hw⟩

/-- The core of the source of a left fibration is the preimage of the core of its target. -/
theorem core_eq_preimage_of_leftFibrations {X Y : SSet.{u}} [Quasicategory Y] {f : X ⟶ Y}
    (hf : leftFibrations f) : core X = (core Y).preimage f := by
  have := hf.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration f
  refine le_antisymm (fun Δ x hx => ((coreMap f).app Δ ⟨x, hx⟩).2) fun Δ x hx e =>
    (isInvertibleEdge_iff_edge _).2 (hf.isInvertibleEdge_of_map ?_)
  have h := (isInvertibleEdge_iff_edge _).1 (hx e)
  rwa [Edge.mk'_edge, ← NatTrans.naturality_apply] at h

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {r : W ⟶ NFin.{u}} {F : V ⟶ W}

/-- The powers of the source are the part over the powers of the target. -/
theorem deltaPower_eq_preimage (hF : F ≫ r = q)
    (hc : ∀ e, IsCoCartesianEdge q e ↔ IsCoCartesianEdge r (F.app _ e)) (n : ℕ) (k : SegalGamma) :
    deltaPower q n k = (deltaPower r n k).preimage
      ((ihom (gammaUnder.{u}.obj (op k))).map F ▷ NDelta.{u} n) := by
  subst hF
  refine le_antisymm ((Subcomplex.image_le_iff _ _ _).1 ?_) ?_
  · exact (Subcomplex.image_eq_range _ _).trans_le
      (range_deltaPower_ι_comp_ihom_map_le rfl (fun e => (hc e).1) n k)
  · rintro Δ x ⟨hx₁, hx₂⟩
    refine ⟨hx₁, fun v e => (hc _).2 ?_⟩
    have h : IsCoCartesianEdge r (((homVertexEquiv _ W).symm
        (((ihom (gammaUnder.{u}.obj (op k))).map F).app _
          (((ihom (gammaUnder.{u}.obj (op k))).obj V).map v.op x.1))).app _ e) := by
      rw [NatTrans.naturality_apply]
      exact hx₂ v e
    rwa [homVertexEquiv_symm_ihom_map] at h

/-- If a map over the base keeps and reflects composite algebras, then so it does for families of
them. -/
theorem compositeAlg_eq_preimage {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} n} {p' : C' ⟶ NDelta.{u} n}
    {f : C' ⟶ C} (hf : f ≫ p = p') (I : Fin n → SimplexCategory)
    (h : ∀ M : NDelta.over.{u} I ⟶ C',
      DeltaAlg.IsComposite p I (M ≫ f) ↔ DeltaAlg.IsComposite p' I M) :
    compositeAlg p' I = (compositeAlg p I).preimage ((ihom (NDelta.over.{u} I)).map f) := by
  subst hf
  rw [← Bridge.predAlg_isComposite, ← Bridge.predAlg_isComposite]
  refine Subfunctor.ext (funext fun Δ => Set.ext fun x => and_congr ?_ (forall_congr' fun v => ?_))
  · exact iff_of_eq (congrArg (· ∈ (Subcomplex.ofSimplex _).obj Δ)
      (Bridge.ihom_map_app_app (NDelta.over.{u} I) f p x).symm)
  · have e := homVertexEquiv_symm_ihom_map f (((ihom (NDelta.over.{u} I)).obj C').map v.op x)
    rw [NatTrans.naturality_apply] at e
    exact (h _).symm.trans (iff_of_eq (congrArg (DeltaAlg.IsComposite p I) e.symm))

/-- The square of a left fibration and its restriction to the cores of families of maps. -/
theorem isPullback_core_ihom {X Y : SSet.{u}} [Quasicategory Y] {f : X ⟶ Y} (hf : leftFibrations f)
    (D : SSet.{u}) : IsPullback (core ((ihom D).obj X)).ι (coreMap ((ihom D).map f))
      ((ihom D).map f) (core ((ihom D).obj Y)).ι :=
  isPullback_of_eq_preimage (core_eq_preimage_of_leftFibrations (leftFibrations_ihom_map hf D)) rfl

variable (hF : F ≫ r = q) (hl : leftFibrations F)
  (hc : ∀ e, IsCoCartesianEdge q e ↔ IsCoCartesianEdge r (F.app _ e))
  (hq : InfinityCat.IsSymmetricMonoidal q) (hr : InfinityCat.IsSymmetricMonoidal r)
  (hgq : ∀ (D : SSet.{u}) (s : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q s → HasGoodRelativeTensorProducts s)
  (hgr : ∀ (D : SSet.{u}) (s : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric r s → HasGoodRelativeTensorProducts s)

/-- The inclusion of the chains of composite algebras in the chains of maps to the power. -/
abbrev algLevelIncl (q : V ⟶ NFin.{u}) (n : ℕ) (k : SegalGamma) (I : Fin n → SimplexCategory)
    (D : SSet.{u}) :
    (core ((ihom D).obj (compositeAlg (deltaPower.proj q n k) I : SSet.{u})) : SSet.{u}) ⟶
      (ihom D).obj ((ihom (NDelta.over.{u} I)).obj
        ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n)) :=
  (core _).ι ≫ (ihom D).map ((compositeAlg _ I).ι ≫ (ihom _).map (deltaPower q n k).ι)

include hF hl hc hq hr hgq hgr in
/-- Chains of maps to a power are chains of composite algebras if their images are. -/
theorem range_algLevelIncl (hn : 1 ≤ n) (k : SegalGamma) (I : Fin n → SimplexCategory)
    (D : SSet.{u}) : Subcomplex.range (algLevelIncl q n k I D) =
      (Subcomplex.range (algLevelIncl r n k I D)).preimage ((ihom D).map
        ((ihom (NDelta.over.{u} I)).map ((ihom (gammaUnder.{u}.obj (op k))).map F ▷ _))) := by
  let push := deltaPowerPush hF (fun e => (hc e).1) n k
  have s₁ := isPullback_of_eq_preimage (deltaPower_eq_preimage hF hc n k)
    (deltaPowerPush_ι hF (fun e => (hc e).1) n k)
  have hA := compositeAlg_eq_preimage (deltaPowerPush_proj hF (fun e => (hc e).1) n k) I fun M =>
    DeltaAlg.isComposite_comp_deltaPowerPush_iff hF hl hc hq hr hgq hgr hn
  let g : (compositeAlg (deltaPower.proj q n k) I : SSet.{u}) ⟶
      (compositeAlg (deltaPower.proj r n k) I : SSet.{u}) :=
    Subcomplex.lift ((compositeAlg _ I).ι ≫ (ihom _).map push) (by
      rintro Δ _ ⟨x, rfl⟩
      exact hA.le _ x.2)
  have s₂ := isPullback_of_eq_preimage hA (g := g) (Subcomplex.lift_ι _ _)
  have hg : leftFibrations g :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) s₂ (leftFibrations_ihom_map
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) s₁
        (FoundationalLemmas.SigmaInfinity.leftFibrations_whiskerRight (leftFibrations_ihom_map hl _)
          _)) _)
  have : Quasicategory (compositeAlg (deltaPower.proj r n k) I : SSet.{u}) := by
    have := Bridge.innerFibration_deltaPower_proj hr (n := n) k
    rw [← Bridge.predAlg_isComposite]
    exact quasicategory_inf_fullSubcomplex _ _
  exact range_eq_preimage_of_isPullback ((isPullback_core_ihom hg D).paste_horiz
    ((s₂.paste_horiz (s₁.map (ihom (NDelta.over.{u} I)))).map (ihom D)))

end InfinityCat

end
