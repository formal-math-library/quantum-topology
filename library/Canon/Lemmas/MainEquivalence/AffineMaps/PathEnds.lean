import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Gluing
import Canon.Lemmas.InfinityCat.LeftClasses.Cells
import Canon.Lemmas.MainEquivalence.AffineMaps.ComponentDescent

/-!
# Properties on `π₀` of paths over their ends

Let `σ : A ⟶ Y` be a left fibration, over prestacks, such that every point of `Y` is one of `A` up
to a covering.  Over the pairs of points of `A` the paths of `Y` between them are the self
intersection of `A` over `Y`.  So when `A` is a point and its self intersection is affine, a
property of the functions of this affine holds for the base changes of all paths over their ends.

## Main results

* `MainEquivalence.exists_isStronglyInitial_pullback_ends`: paths between two points of `A`.
* `MainEquivalence.isAffineMorphismWith_piZeroMap_ends`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization

noncomputable section

namespace MainEquivalence

section

variable {A B Y : SSet.{u}} {q : Y ⟶ B} {σ : A ⟶ Y}

/-- Pairs of points of `A` as pairs of points of `Y`. -/
abbrev pairMap (q : Y ⟶ B) (σ : A ⟶ Y) : pullback (σ ≫ q) (σ ≫ q) ⟶ pullback q q :=
  pullback.map (σ ≫ q) (σ ≫ q) q q σ σ (𝟙 B) (Category.comp_id _) (Category.comp_id _)

/-- The first point of a pair of images. -/
theorem pairMap_fst (q : Y ⟶ B) (σ : A ⟶ Y) :
    pairMap q σ ≫ pullback.fst q q = pullback.fst _ _ ≫ σ :=
  pullback.lift_fst _ _ _

/-- The second point of a pair of images. -/
theorem pairMap_snd (q : Y ⟶ B) (σ : A ⟶ Y) :
    pairMap q σ ≫ pullback.snd q q = pullback.snd _ _ ≫ σ :=
  pullback.lift_snd _ _ _

/-- Pairs of points of `A` form a left fibration over the pairs of points of `Y`. -/
theorem leftFibrations_pairMap (hσ : leftFibrations σ) : leftFibrations (pairMap q σ) :=
  MorphismProperty.pullbackMap (P := leftHornInclusions.{u}.rlp) hσ hσ rfl rfl

/-- **Pairs of points of `A` with a path between their images** have a universal one if pairs with
one image do. -/
theorem exists_isStronglyInitial_pullback_ends [Quasicategory B] (hq : leftFibrations q)
    (hσ : leftFibrations σ) {c : (pullback σ σ : SSet.{u}) _⦋0⦌} (hc : IsStronglyInitial c) :
    ∃ w : (pullback (pairMap q σ) (VerticalPath.ends q) : SSet.{u}) _⦋0⦌, IsStronglyInitial w ∧
      (pullback.fst (σ ≫ q) (σ ≫ q)).app _
        ((pullback.fst (pairMap q σ) (VerticalPath.ends q)).app _ w) =
          (pullback.fst σ σ).app _ c := by
  have := quasicategory_of_leftFibrations hq
  have hΔ : VerticalPath.refl q ≫ VerticalPath.ends q = pullback.diagonal q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source, pullback.diagonal_fst]
    · rw [Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target, pullback.diagonal_snd]
  have h := isEquivalence_pullback_fst_of_section hq.rlp_monomorphisms_source
    (VerticalPath.refl_source q) (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp)
      (pairMap q σ) (VerticalPath.ends q) (leftFibrations_pairMap hσ))
  let i := pullbackLeftPullbackSndIso (pairMap q σ) (VerticalPath.ends q) (VerticalPath.refl q) ≪≫
    pullback.congrHom rfl hΔ ≪≫ pullbackSymmetry _ _ ≪≫ pullbackDiagonalMapIdIso σ σ q
  refine ⟨_, h.isStronglyInitial_app ((isStronglyInitial_app_iff_of_isIso i.inv c).2 hc), ?_⟩
  have hi : i.inv ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst σ σ := by
    rw [Iso.inv_comp_eq]
    simp only [i, Iso.trans_hom, Category.assoc, pullbackDiagonalMapIdIso_hom_fst,
      pullbackSymmetry_hom_comp_snd_assoc, pullback.congrHom_hom, pullback.map]
    rw [pullback.lift_fst_assoc, Category.comp_id]
    exact (pullbackLeftPullbackSndIso_hom_fst_assoc _ _ _ _).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) c

end

section

variable {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
  (hP : RingHom.RespectsIso P) (hc : RingHom.StableUnderComposition P)
  (hi : RingHom.ContainsIdentities P) (hb : RingHom.IsStableUnderBaseChange P)
  (hd : RingHom.CodescendsAlong P RingHom.FaithfullyFlat)
  {k : Type u} [CommRing k] {A Y : SSet.{u + 1}} {q : Y ⟶ animatedAlgebras k} {σ : A ⟶ Y}
  (hq : leftFibrations q) (hσ : leftFibrations σ) (hσ₀ : trivialFibrations (σ ≫ q))
  (hcov : ∀ y : Y _⦋0⦌, ∃ (a : A _⦋0⦌) (e : Edge y (σ.app _ a)),
    (animatedAlgebras.piZeroMap (q.app _ e.edge)).FaithfullyFlat)

include hP hc hi in
/-- A property on `π₀` of an edge out of a strongly initial vertex depends on its end only. -/
theorem piZeroMap_edge_of_isStronglyInitial {A : SSet.{u + 1}}
    (r : A ⟶ animatedAlgebras k) {a b : A _⦋0⦌} (ha : IsStronglyInitial a) {α : Edge a b}
    (hα : P (animatedAlgebras.piZeroMap (r.app _ α.edge))) (β : Edge a b) :
    P (animatedAlgebras.piZeroMap (r.app _ β.edge)) := by
  obtain ⟨τ⟩ := ha.nonempty_compStruct α (SSet.Edge.id _) β
  have hτ := τ.map r
  have h := piZeroMap_δ_one hP hc hτ.simplex (by rw [hτ.d₂]; exact hα) (by
    rw [hτ.d₀]
    exact piZeroMap_of_isInvertibleEdge hP hi _ ((isInvertibleEdge_id _).map r))
  rw [hτ.d₁] at h
  exact h

include hq hσ₀ hcov in
/-- Both points of a pair are images of points of `A` after a covering. -/
theorem exists_covering_pair (z : (pullback q q : SSet.{u + 1}) _⦋0⦌) :
    ∃ (t : (pullback (σ ≫ q) (σ ≫ q) : SSet.{u + 1}) _⦋0⦌) (e : Edge z ((pairMap q σ).app _ t)),
      (animatedAlgebras.piZeroMap ((pullback.fst q q ≫ q).app _ e.edge)).FaithfullyFlat := by
  have := animatedAlgebras.quasicategory k
  have hσq := leftFibrations_of_trivialFibrations hσ₀
  have := quasicategory_of_leftFibrations hq
  have hqq := leftFibrations_diagonalObj hq
  have := quasicategory_of_leftFibrations hqq
  have hz : q.app _ ((pullback.fst q q).app _ z) = q.app _ ((pullback.snd q q).app _ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := q) (g := q)) _) z
  -- cover the first point, then the second
  obtain ⟨a₁, e₁, he₁⟩ := hcov ((pullback.fst q q).app _ z)
  obtain ⟨y₂, d₁, hy₂, hd₁⟩ := leftFibrations.exists_edge_lift hq ((pullback.snd q q).app _ z)
    ((e₁.map q).ofEq hz rfl)
  obtain ⟨a₂, e₂, he₂⟩ := hcov y₂
  obtain ⟨a, d₂, ha, hd₂⟩ := leftFibrations.exists_edge_lift hσq a₁
    ((e₂.map q).ofEq hy₂ rfl)
  obtain ⟨z', hz₁, hz₂⟩ := LeftClass.exists_pullback_vertex (f := q) (g := q) (σ.app _ a₁) y₂
    hy₂.symm
  obtain ⟨t, ht₁, ht₂⟩ := LeftClass.exists_pullback_vertex (f := σ ≫ q) (g := σ ≫ q) a a₂ ha
  have hs := IsPullback.of_hasPullback q q
  have hp₁ : (pullback.fst q q).app _ ((pairMap q σ).app _ t) = σ.app _ a := by
    rw [← ht₁]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pairMap_fst q σ) (op ⦋0⦌)) t
  have hp₂ : (pullback.snd q q).app _ ((pairMap q σ).app _ t) = σ.app _ a₂ := by
    rw [← ht₂]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pairMap_snd q σ) (op ⦋0⦌)) t
  obtain ⟨E₁, hE₁, -⟩ := InfinityCat.exists_edge_of_isPullback hs (e₁.ofEq rfl hz₁.symm)
    (d₁.ofEq rfl hz₂.symm) hd₁.symm
  obtain ⟨E₂, hE₂, -⟩ := InfinityCat.exists_edge_of_isPullback hs
    ((d₂.map σ).ofEq hz₁.symm hp₁.symm) (e₂.ofEq hz₂.symm hp₂.symm) hd₂
  obtain ⟨E, ⟨τ⟩⟩ := exists_compStruct E₁ E₂
  refine ⟨t, E, ?_⟩
  have hτ := τ.map (pullback.fst q q ≫ q)
  have h₁ : (E₁.map (pullback.fst q q ≫ q)).edge = q.app _ e₁.edge := congrArg (q.app _) hE₁
  have h₂ : (E₂.map (pullback.fst q q ≫ q)).edge = q.app _ e₂.edge :=
    (congrArg (q.app _) hE₂).trans hd₂
  have h := piZeroMap_δ_one RingHom.FaithfullyFlat.respectsIso
    RingHom.FaithfullyFlat.stableUnderComposition hτ.simplex (by rwa [hτ.d₂, h₁])
    (by rwa [hτ.d₀, h₂])
  rwa [hτ.d₁] at h

include hP hc hi hb hd hq hσ hσ₀ hcov in
/-- **A property on `π₀` of paths over their ends** may be checked for the pairs of points of a
cover by a point. -/
theorem isAffineMorphismWith_piZeroMap_ends (hends : IsAffineMorphism (VerticalPath.ends q))
    {a : A _⦋0⦌} (ha : IsStronglyInitial a) {c : (pullback σ σ : SSet.{u + 1}) _⦋0⦌}
    (hc' : IsStronglyInitial c) (α : Edge a ((pullback.fst σ σ).app _ c))
    (hα : P (animatedAlgebras.piZeroMap ((σ ≫ q).app _ α.edge))) :
    IsAffineMorphismWith (pullback.fst q q ≫ q) {e | P (animatedAlgebras.piZeroMap e)}
      (VerticalPath.ends q) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations hσ
  have hqq := leftFibrations_diagonalObj hq
  have := quasicategory_of_leftFibrations hqq
  refine isAffineMorphismWith_piZeroMap_of_locally hP hc hi hqq hq.leftFibrations_ends hends hd
    fun z => ?_
  obtain ⟨t, e, he⟩ := exists_covering_pair hq hσ₀ hcov z
  have hm := leftFibrations_pairMap (q := q) hσ
  refine ⟨_, e, he, _, pairMap q σ, hm, ⟨t, rfl⟩, ?_⟩
  obtain ⟨w, hw, hwc⟩ := exists_isStronglyInitial_pullback_ends hq hσ hc'
  obtain ⟨y, hy₁, -⟩ := LeftClass.exists_pullback_vertex (f := σ ≫ q) (g := σ ≫ q) a a rfl
  have hy : IsStronglyInitial y := (isStronglyInitial_app_iff_of_trivialFibration
    (trivialFibrations_of_isPullback (IsPullback.of_hasPullback (σ ≫ q) (σ ≫ q)).flip hσ₀) y).1
      (hy₁.symm ▸ ha)
  obtain ⟨β⟩ := hy.nonempty_edge
    ((pullback.fst (pairMap q σ) (VerticalPath.ends q)).app _ w)
  have hmq := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hm hqq
  have := quasicategory_of_leftFibrations hmq
  refine isAffineMorphismWith_piZeroMap_of_isStronglyInitial hP hc hi hmq
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _
      hq.leftFibrations_ends)
    (hends.of_isPullback (IsPullback.of_hasPullback _ _).flip hm) hb hy hw β ?_
  have h := piZeroMap_edge_of_isStronglyInitial hP hc hi (σ ≫ q) ha hα
    ((β.map (pullback.fst (σ ≫ q) (σ ≫ q))).ofEq hy₁ hwc)
  have hpq : pairMap q σ ≫ pullback.fst q q ≫ q = pullback.fst (σ ≫ q) (σ ≫ q) ≫ σ ≫ q := by
    rw [← Category.assoc, pairMap_fst, Category.assoc]
  have hβ : (pairMap q σ ≫ pullback.fst q q ≫ q).app (op ⦋1⦌) β.edge =
      (σ ≫ q).app (op ⦋1⦌) ((pullback.fst (σ ≫ q) (σ ≫ q)).app (op ⦋1⦌) β.edge) := by
    rw [hpq]
    rfl
  rw [hβ]
  exact h

end

end MainEquivalence
