import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DisjointCover
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctAgreement

/-!
# The incidence over a tuple of distinct points is a disjoint union

Over the arrows out of a tuple of distinct points the incidence is covered by the images of the
sections of the entries, which are Zariski opens and meet only over zero algebras.  So maps from it
to a derived stack are families of values at the entries.

## Main results

* `SatakeTheory.Tori.isWeakEquivalence_precomp_entries`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.Tori

/-- A section of a discrete left fibration takes left anodyne points to left anodyne points of its
image. -/
theorem leftAnodyne_const_range {K Z : SSet.{u}} {z : Z ⟶ K} (hz : IsDiscreteLeftFibration z)
    {s : K ⟶ Z} (hs : s ≫ z = 𝟙 K) {x : K _⦋0⦌}
    (hx : SSet.leftAnodyne (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)) :
    SSet.leftAnodyne (SSet.const ⟨s.app _ x, (vertex_mem_fullSubcomplex_iff _).2 ⟨x, rfl⟩⟩ :
      (Δ[0] : SSet.{u}) ⟶
        (fullSubcomplex Z (Set.range (s.app (op ⦋0⦌))) : SSet.{u})) := by
  let F : SSet.{u} := fullSubcomplex Z (Set.range (s.app (op ⦋0⦌)))
  let s' : K ⟶ F := SSet.Subcomplex.lift s (range_le_fullSubcomplex _ fun y => ⟨y, rfl⟩)
  have h (y : K _⦋0⦌) : z.app _ (s.app _ y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) y
  have hz' : ((fullSubcomplex Z _).ι ≫ z) ≫ s = (fullSubcomplex Z (Set.range (s.app _))).ι := by
    refine hz.hom_ext ?_ fun v => ?_
    · rw [Category.assoc, hs, Category.comp_id]
    · obtain ⟨y, hy⟩ := (vertex_mem_fullSubcomplex_iff _).1 v.2
      exact (congrArg (fun a => s.app _ (z.app _ a)) hy.symm).trans ((congrArg _ (h y)).trans hy)
  have : IsIso s' := ⟨(fullSubcomplex Z _).ι ≫ z, by
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, hs], by
    rw [← cancel_mono (fullSubcomplex Z _).ι, Category.assoc, SSet.Subcomplex.lift_ι, hz',
      Category.id_comp]⟩
  change SSet.leftAnodyne (SSet.const (s'.app _ x))
  rw [← SSet.const_comp x s']
  exact MorphismProperty.comp_mem _ _ _ hx fun _ _ q _ => HasLiftingProperty.of_left_iso _ q

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {J : Type u}
  {K Z : SSet.{u + 1}} {l : K ⟶ (tuplesDeRham X J).points}
  {g : Z ⟶ (incidenceDeRham X J).left} {z : Z ⟶ K}

/-- The incidence at a point over tuples of distinct points has a tuple of distinct points. -/
theorem isDistinctTuple_of_incidence (w : g ≫ (incidenceDeRham X J).hom = z ≫ l)
    (hl : ∀ y, l.app _ y ∈ distinctPoints X J) {γ : Z _⦋0⦌} {a}
    (ha : g.app _ γ = elementsOverVertex (animatedAlgebras.reducedPiZero k)
      (incidenceFunctor X J) ((z ≫ l ≫ (tuplesDeRham X J).proj).app _ γ) a) :
    IsDistinctTuple ((incidenceTuple X J).app _ a) := by
  refine elementsOverVertex_mem_distinctPoints.1 ?_
  rw [← elementsOverVertex_incidence, ← ha]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) γ).symm ▸ hl (z.app _ γ)

/-- **The image of the section of an entry is a Zariski open** over tuples of distinct points. -/
theorem isZariskiOpen_range_section [Finite J] [IsSeparated X.hom]
    (sq : IsPullback g z (incidenceDeRham X J).hom l) (hl : ∀ y, l.app _ y ∈ distinctPoints X J)
    (i : J) {s : K ⟶ Z} (hsg : s ≫ g = l ≫ entrySection X i) (hsz : s ≫ z = 𝟙 K) :
    IsZariskiOpen (animatedAlgebras.piZero k) (z ≫ l ≫ (tuplesDeRham X J).proj)
      (Set.range (s.app (op ⦋0⦌))) := fun γ => by
  have hq : g ≫ (nerveElements (animatedAlgebras.reducedPiZero k) (incidenceFunctor X J)).hom =
      z ≫ l ≫ (tuplesDeRham X J).proj :=
    (congrArg (g ≫ ·) (Over.w (elementsOverMap _ (incidenceTuple X J))).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesDeRham X J).proj) sq.w).trans
        (Category.assoc _ _ _)))
  obtain ⟨a, ha⟩ := exists_eq_elementsOverVertex_incidence sq.w γ
  obtain ⟨U, hU⟩ := exists_opens_agrees_iff
    (R := pointRing (animatedAlgebras.piZero k) (z ≫ l ≫ (tuplesDeRham X J).proj) γ)
    (isDistinctTuple_of_incidence sq.w hl ha) i
  refine ⟨U, fun γ' E => ?_⟩
  obtain ⟨a', ha'⟩ := exists_eq_elementsOverVertex_incidence sq.w γ'
  rw [mem_range_sectionAt_iff sq i hsg hsz ha', ← map_baseHom_eq_of_edge hq ha ha' E,
    baseHom_reducedPiZero]
  exact hU _ _

/-- **Maps out of the incidence over a tuple of distinct points** to a derived stack are families
of values at the entries. -/
theorem isWeakEquivalence_precomp_entries [Algebra ℚ k] [Finite J] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {W : Over (animatedAlgebras k)}
    (hW : IsDerivedStack W) (sq : IsPullback g z (incidenceDeRham X J).hom l)
    (hl : SSet.leftFibrations l) (hd : ∀ y, l.app _ y ∈ distinctPoints X J) {x : K _⦋0⦌}
    (hx : SSet.leftAnodyne (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ K))
    (σ : (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} J) ⟶ Z)
    (hσg : ∀ i, g.app _ (σ.app (op ⦋0⦌) i) = (entrySection X i.down).app _ (l.app _ x))
    (hσz : ∀ i, z.app _ (σ.app (op ⦋0⦌) i) = x) {p : Z ⟶ animatedAlgebras k}
    (hp : z ≫ l ≫ (tuplesDeRham X J).proj = p) {f} (hf : σ ≫ p = f) :
    HigherCat.IsWeakEquivalence (mapOver.precomp σ hf W.hom) := by
  subst hp
  let s (i : J) : K ⟶ Z := sq.lift (l ≫ entrySection X i) (𝟙 K)
    ((comp_entrySection_hom X l i).trans (Category.id_comp l).symm)
  have hsg (i : J) : s i ≫ g = l ≫ entrySection X i := sq.lift_fst _ _ _
  have hsz (i : J) : s i ≫ z = 𝟙 K := sq.lift_snd _ _ _
  have hσ (i) : σ.app (op ⦋0⦌) i = (s i.down).app _ x := by
    have h₁ : g.app _ ((s i.down).app _ x) = (entrySection X i.down).app _ (l.app _ x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hsg i.down) _) x
    have h₂ : z.app _ ((s i.down).app _ x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hsz i.down) _) x
    exact (Types.isPullback_iff _ _ _ _).1 (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
      |>.2.1 _ _ ⟨(hσg i).trans h₁.symm, (hσz i).trans h₂.symm⟩
  have hz := (isDiscreteLeftFibration_incidenceDeRham X J).of_isPullback sq
  refine isWeakEquivalence_precomp_disjointCover hT hW ?_ σ
    (fun i => Set.range ((s i.down).app (op ⦋0⦌))) (fun i => ⟨x, (hσ i).symm⟩) (fun i => ?_)
    (fun i => isZariskiOpen_range_section sq hd i.down (hsg _) (hsz _)) (fun γ hγ => ?_)
    (fun i j hij γ hγ => ?_) hf
  · exact SSet.leftHornInclusions.rlp.comp_mem _ _ hz.leftFibrations
      (SSet.leftHornInclusions.rlp.comp_mem _ _ hl (tuplesDeRham X J).property)
  · refine (congrArg (fun v => SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))
      (Subtype.ext (hσ i))).mpr (leftAnodyne_const_range hz (hsz i.down) hx)
  · obtain ⟨a, ha⟩ := exists_eq_elementsOverVertex_incidence sq.w γ
    obtain ⟨i, -, hi⟩ := agreesAmong_univ a _ (isField_reduction hγ) (𝟙 _)
    exact ⟨⟨i⟩, (mem_range_sectionAt_iff sq i (hsg _) (hsz _) ha).2
      ((congrArg (fun b => Agrees b i) (Functor.map_id_apply (incidenceFunctor X J) _ a)).mp hi)⟩
  · obtain ⟨a, ha⟩ := exists_eq_elementsOverVertex_incidence sq.w γ
    have hi := (mem_range_sectionAt_iff sq i.down (hsg _) (hsz _) ha).1 hγ.1
    have hj := (mem_range_sectionAt_iff sq j.down (hsg _) (hsz _) ha).1 hγ.2
    obtain h | h := subsingleton_or_nontrivial (baseObject (B := CommAlgCat.{u} k)
      (animatedAlgebras.reducedPiZero k) ((z ≫ l ≫ (tuplesDeRham X J).proj).app _ γ))
    · obtain ⟨n, hn⟩ := (isNilpotent_reduceAt_iff (z ≫ l ≫ (tuplesDeRham X J).proj) γ 1).2
        ⟨1, h.elim _ _⟩
      exact subsingleton_of_zero_eq_one (hn.symm.trans (one_pow n))
    · exact absurd (congrArg ULift.up
        (eq_of_agrees (isDistinctTuple_of_incidence sq.w hd ha) hi hj)) hij

end SatakeTheory.Tori

end
