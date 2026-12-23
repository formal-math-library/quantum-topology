import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasSplitLocality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.Proofs.LoopsLifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.LocallySplit
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.Proofs.StepLocality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiDescent.Proofs.BasicCovers

/-!
# Quasi-compact derived schemes are Postnikov local

Affine opens are Postnikov local, being corepresented.  Along the Postnikov squares and towers and
the squares of split extensions all spectra are those of the algebra, so the points split into
finitely many opens are local, adding one open at a time along the cones of idempotents, and every
point is split on an étale covering.  So a quasi-compact derived scheme is Postnikov local.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.2.

## Main results

* `DerivedGeometry.isLocalAlong_member_of_cover`: locality along a family of cones.
* `DerivedGeometry.isPostnikovLocal_of_isQuasiCompactScheme`: the result.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Locality along a family of cones from finitely many local opens.** -/
theorem isLocalAlong_member_of_cover (hT : InfinityCat.IsEquivalence (toAnimated k)) {J : Type}
    [SmallCategory J] [CategoryTheory.IsPreconnected J] (c : J) {S₀ : StrictSemifree k}
    (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k))
    (η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star)
    (hconn : ∀ l (a : Under S₀), ∀ i < 0, ((C.flip.obj l).obj a).obj.deg i = ⊥)
    (hpush : ∀ l {a a' : Under S₀} (f : a ⟶ a'), IsFlatMap f.right.hom →
      IsPushout (zeroRingMap ((levelUnit η l).app a)) (zeroRingMap f.right.hom)
        (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((levelUnit η l).app a')))
    (hflat : ∀ l {a a' : Under S₀} (f : a ⟶ a'),
      IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))
    (hl : HasNilpotentRetractions C η)
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : IsDerivedStack W) {N : ℕ}
    {P : Fin (N + 1) → Set (W.left _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i))
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k) W.hom z) → ∃ i, z ∈ P i)
    (hloc : ∀ i S, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left (P i)).ι ≫ W.hom)))
    (S : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S))) W := by
  have hT₁ : partitionSet hP 1 = P 0 :=
    Set.Subset.antisymm (partitionSet_one_subset rfl) (subset_partitionSet Nat.zero_lt_one)
  have hsplit : ∀ m, m ≤ N → ∀ S, SSet.IsLocalAlong
      (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left (partitionSet hP (m + 1))).ι ≫ W.hom)) := by
    intro m hm
    induction m with
    | zero => rw [hT₁]; exact hloc 0
    | succ m ih =>
      exact isLocalAlong_partitionSet_succ hconn hpush hflat hl hT c hW.1 hW.2.1
        (Nat.succ_lt_succ hm) (ih (Nat.le_of_succ_le hm)) (hloc _)
  refine isLocalAlong_member_of_locally_mem C c hW.1 (partitionSet hP (N + 1))
    (fun x y d => partitionSet_forward hW.1 x y d) (hsplit N le_rfl)
    (fun T y hy => forall_mem_of_mem hl hconn (isDetectedBySpectra_partitionSet hW.1 _) y c hy)
    (fun T l _ x hx => exists_descentCone_trivialising hT C (fun l => levelUnit η l) hconn hpush
      hflat hW _ (fun x y d => partitionSet_forward hW.1 x y d) T l (hl T l) x hx
      (mem_locallyIn_partitionSet hT hW.1 hP hcov x)) S

/-- A derived stack without points with values in fields is corepresented. -/
theorem exists_isStronglyInitial_of_forall_not_isField
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : IsDerivedStack W)
    (h : ∀ z, ¬ IsField (pointRing (animatedAlgebras.piZero k) W.hom z)) :
    ∃ w : W.left _⦋0⦌, IsStronglyInitial w := by
  have := animatedAlgebras.quasicategory k
  refine exists_isStronglyInitial_of_subsingleton (hasLocalisations_piZero hT) hW.1
    (fun s m f hf => restricts_unitArrows_of_isDerivedStack hT hW s m f hf)
    (animatedAlgebras.exists_isStronglyInitial k) fun y => ?_
  by_contra hy
  rw [not_subsingleton_iff_nontrivial] at hy
  obtain ⟨q⟩ := (inferInstance :
    Nonempty (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom y)))
  obtain ⟨z, -, hz, -⟩ := exists_field_point hW.1 y q
  exact h z.pt (exists_prime_of_isField hz).choose_spec

/-- A part with a strongly initial point is Postnikov local. -/
theorem isPostnikovLocal_fullSubcomplex (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    {P : Set (W.left _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) W.hom P)
    (ha : IsAffineSubprestack P) :
    IsPostnikovLocal (Over.mk ((InfinityCat.fullSubcomplex W.left P).ι ≫ W.hom)) := by
  obtain ⟨w, hw⟩ := ha
  exact isPostnikovLocal_of_isStronglyInitial hT
    (W := Over.mk ((InfinityCat.fullSubcomplex W.left P).ι ≫ W.hom))
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ d => hP.mem_of_edge d) hW) hw

section Families

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : IsDerivedStack W) {N : ℕ}
  {P : Fin (N + 1) → Set (W.left _⦋0⦌)}
  (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i))
  (ha : ∀ i, IsAffineSubprestack (P i))
  (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k) W.hom z) → ∃ i, z ∈ P i)

include hT hW hP ha hcov

/-- Locality along the squares of the stages. -/
theorem isLocalAlong_squareCone_of_cover {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hs : IsSemifree A) (n : ℕ) :
    SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) W := by
  let S₀ : StrictSemifree k := ⟨A, hs⟩
  exact isLocalAlong_member_of_cover hT WalkingCospan.left (squareFamily S₀ n) (squareUnit S₀ n)
    (squareFamily_connective S₀ n) (fun l _ _ f _ => isPushout_squareUnit S₀ n l f)
    (fun l _ _ f hf => isFlatMap_squareCones S₀ n l f hf)
    (fun S l => exists_nilpotent_retraction_of_bijective (bijective_squareUnit S₀ n l S)) hW hP hcov
    (fun i S => ((isPostnikovLocal_fullSubcomplex hT hW.1 (hP i) (ha i)).tower _
      S.right.deg_eq_bot S.right.property).2 n) (Under.mk (𝟙 S₀))

/-- Locality along the Postnikov tower. -/
theorem isLocalAlong_tower_of_cover {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hs : IsSemifree A) :
    SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) W := by
  let S₀ : StrictSemifree k := ⟨A, hs⟩
  exact isLocalAlong_member_of_cover hT (op 0) (towerFamily S₀) (towerUnit S₀)
    (towerFamily_connective S₀) (fun l _ _ f _ => isPushout_towerUnit S₀ l f)
    (fun l _ _ f hf => isFlatMap_towerCones S₀ l f hf)
    (fun S l => exists_nilpotent_retraction_of_bijective (bijective_towerUnit S₀ l S)) hW hP hcov
    (fun i S => ((isPostnikovLocal_fullSubcomplex hT hW.1 (hP i) (ha i)).tower _
      S.right.deg_eq_bot S.right.property).1) (Under.mk (𝟙 S₀))

/-- Locality along the squares of split extensions. -/
theorem split_isLocalAlong_of_cover (T : Type u) [CommRing T] [Algebra k T] (N' : Type u)
    [AddCommGroup N'] [Module k N'] [Module T N'] [Module Tᵐᵒᵖ N'] [IsCentralScalar T N']
    [IsScalarTower k T N'] (m : ℕ) :
    SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N' (m : ℤ)).squareCone) W := by
  obtain ⟨S₀, e, α, hα⟩ := exists_splitFamily_comparison (k := k) T N' m
  have hT₀ := squareZeroShift_connective k T N' (Int.natCast_nonneg m)
  refine (isLocalAlong_resolvedDiagram_iff α (fun l => ?_)
    (fun l => splitFamily_connective e N' m l _) hα hW.1).2 ?_
  · match l with
    | WithInitial.star => exact hT₀
    | WithInitial.of WalkingCospan.left => exact cover_connective _ hT₀
    | WithInitial.of WalkingCospan.right => exact DerivedGeometry.commQuotient_connective _ hT₀
    | WithInitial.of WalkingCospan.one =>
      exact DerivedGeometry.commQuotient_connective _ (cover_connective _ hT₀)
  exact isLocalAlong_member_of_cover hT WalkingCospan.left (splitFamily e N' m) (splitUnit e N' m)
    (splitFamily_connective e N' m) (fun l _ _ f _ => isPushout_splitUnit e N' m l f)
    (fun l _ _ f hf => isFlatMap_splitFamily e N' m l f hf)
    (fun S l => match l with
      | WithInitial.star => exists_retraction_splitUnit_star e N' m S
      | WithInitial.of o =>
        exists_nilpotent_retraction_of_bijective (bijective_splitUnit e N' m o S)) hW hP hcov
    (fun i S => (isPostnikovLocal_fullSubcomplex hT hW.1 (hP i) (ha i)).split
      S.right.obj.zeroHomology (underModule e N' S) m) (Under.mk (𝟙 S₀))

end Families

/-- **A quasi-compact derived scheme is Postnikov local.** -/
theorem isPostnikovLocal_of_isQuasiCompactScheme (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X : Prestack k} (hX : Prestack.IsQuasiCompactScheme X) : IsPostnikovLocal X.obj := by
  obtain ⟨hW, n, P, hP, hcov⟩ := hX
  cases n with
  | zero =>
    obtain ⟨w, hw⟩ := exists_isStronglyInitial_of_forall_not_isField hT hW fun z hz =>
      (hcov z hz).choose.elim0
    exact isPostnikovLocal_of_isStronglyInitial hT hW.1 hw
  | succ N =>
    exact
    { tower := fun A hA hs =>
        ⟨isLocalAlong_tower_of_cover hT hW (fun i => (hP i).1) (fun i => (hP i).2) hcov hA hs,
          fun n => isLocalAlong_squareCone_of_cover hT hW (fun i => (hP i).1) (fun i => (hP i).2)
            hcov hA hs n⟩
      split := fun T _ _ N' _ _ _ _ _ _ m =>
        split_isLocalAlong_of_cover hT hW (fun i => (hP i).1) (fun i => (hP i).2) hcov T N' m }

end SatakeTheory.RankOne.DerivedGeometry

end
