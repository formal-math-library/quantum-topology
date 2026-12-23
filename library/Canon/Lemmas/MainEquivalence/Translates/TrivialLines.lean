import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalModel
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Integral
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines
import Canon.MainEquivalence.ContractingChart

/-!
# Bundles whose line along a character is trivial

In a family of lines on a curve the trivial ones are those over a closed set of parameters: a line
is trivial if it and its dual have sections.  So the bundles of a group whose line along a character
is not trivial at any point over a field form an open part of the stack of bundles.

## Main results

* `MainEquivalence.exists_ideal_forall_along_eq_one`: families of lines.
* `MainEquivalence.eq_one_of_along_fst_eq_one`: lines that are trivial over a larger field.
* `MainEquivalence.isOpenPart_lineClassAlong`: the open part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.Scheme.LineClass AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.Tori (lineClassAlong lineClassAlong_of_equivariant)
open scoped MonObj

namespace MainEquivalence

/-- The line of a bundle along a character pulls back. -/
theorem lineClassAlong_of_hom {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (χ : G ⟶ multiplicativeGroup k) [IsMonHom χ] {b b' : BunPoint X G} (f : b ⟶ b') :
    lineClassAlong χ b'.torsor = along (X ◁ testHom f.map) (lineClassAlong χ b.torsor) :=
  SatakeTheory.Tori.mk_characterLine_of_mapOver (inducedMapOver χ f.torsor)

/-- The line of an induced bundle along a character that is trivial on the smaller group. -/
theorem lineClassAlong_inducedAlong {k : Type u} [Field k]
    {G G' Y : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] {i : G ⟶ G'}
    [IsMonHom i] {χ : G' ⟶ multiplicativeGroup k} [IsMonHom χ] (h : i ≫ χ = 1)
    (E : SchemeTorsor G Y) : lineClassAlong χ (inducedAlong i E) = 1 := by
  have h₁ := SatakeTheory.Tori.lineClassAlong_mul (χ := i ≫ χ) (ψ := i ≫ χ) (ω := i ≫ χ)
    (by rw [h, one_mul]) E
  rw [← lineClassAlong_of_equivariant rfl (toInducedAlong_proj i E) (act_toInducedAlong i E)]
  exact mul_eq_left.1 h₁.symm

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

include C

/-- **The fibres at which a family of lines is trivial** are those over a closed set. -/
theorem exists_ideal_forall_along_eq_one {R : CommAlgCat.{u} k} [IsNoetherianRing R]
    (c : (X ⊗ testScheme R).left.LineClass) :
    ∃ I : Ideal R, ∀ (K : Type u) [Field K] [Algebra k K] (φ : R ⟶ CommAlgCat.of k K),
      I ≤ RingHom.ker φ.hom ↔ along (X ◁ testHom φ) c = 1 := by
  let f : (X ⊗ testScheme R).left ⟶ Spec (.of R) := (snd X (testScheme R)).left
  have H0 : IsPullback (fst X (testScheme R)).left f X.hom (testScheme R).hom :=
    IsPullback.of_hasPullback X.hom (testScheme R).hom
  have : IsNoetherianRing (CommRingCat.of R) := ‹_›
  have : IsProper f := MorphismProperty.of_isPullback H0 inferInstance
  have : Flat f := MorphismProperty.of_isPullback H0 inferInstance
  obtain ⟨M, hM, rfl⟩ := mk_surjective c
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_isClosed_forall_section_ne_zero f hM
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_isClosed_forall_section_ne_zero f hM.dual
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 (hC₁.inter hC₂)
  refine ⟨Ideal.span s, fun K _ _ φ => ?_⟩
  let T := testScheme (CommAlgCat.of k K)
  let g : (X ⊗ T).left ⟶ (X ⊗ testScheme R).left := (X ◁ testHom φ).left
  let f' : (X ⊗ T).left ⟶ Spec (.of K) := (snd X T).left
  let ψ : CommRingCat.of R ⟶ .of K := CommRingCat.ofHom φ.hom.toRingHom
  have H : IsPullback g f' f (Spec.map ψ) :=
    ((FourierMukai.isPullback_snd_whiskerLeft X (testHom φ)).flip).map (Over.forget _)
  have : IsIntegral (X ⊗ T).left := (C.model K).isIntegral
  have : IsProper f' := MorphismProperty.of_isPullback H inferInstance
  have hp : Ideal.span s ≤ RingHom.ker φ.hom ↔
      Spec.map ψ (IsLocalRing.closedPoint K) ∈ C₁ ∩ C₂ := by
    rw [hs, Ideal.span_le]
    have h : (Spec.map ψ (IsLocalRing.closedPoint K)).asIdeal = RingHom.ker φ.hom := by
      change Ideal.comap ψ.hom (IsLocalRing.maximalIdeal K) = _
      rw [IsLocalRing.maximalIdeal_eq_bot]
      rfl
    exact h ▸ Iff.rfl
  rw [hp, Set.mem_inter_iff, hC₁' K ψ f' g H, hC₂' K ψ f' g H]
  constructor
  · rintro ⟨⟨s₁, hs₁⟩, s₂, hs₂⟩
    obtain ⟨e⟩ : Nonempty (tensorObj ((Scheme.Modules.pullback g).obj M)
        ((Scheme.Modules.pullback g).obj (Scheme.Modules.dual M)) ≅
          SheafOfModules.unit (X ⊗ T).left.ringCatSheaf) :=
      mk_eq_one_iff.1 (((map_mul (LineClass.pullback g) (LineClass.mk M hM) _).symm.trans
        (congrArg _ (mk_mul_mk_dual hM))).trans (map_one _))
    exact mk_eq_one_iff.2
      (nonempty_iso_unit_of_tensorObj_iso_unit f' (hM.pullback g) (hM.dual.pullback g) e hs₁ hs₂)
  · intro h
    have h' : along (X ◁ testHom φ) (LineClass.mk _ hM.dual) = 1 := by
      rw [← inv_mk hM, ← inv_one, ← h]
      exact map_inv _ _
    exact ⟨exists_section_ne_zero_of_iso_unit (mk_eq_one_iff.1 h).some,
      exists_section_ne_zero_of_iso_unit (mk_eq_one_iff.1 h').some⟩

/-- **A line on a curve that is trivial over a larger field is trivial.** -/
theorem eq_one_of_along_fst_eq_one {K : Type u} [Field K] [Algebra k K] {c : X.left.LineClass}
    (h : along (fst X (testScheme (CommAlgCat.of k K))) c = 1) : c = 1 := by
  let R := CommAlgCat.of k k
  obtain ⟨I, hI⟩ := exists_ideal_forall_along_eq_one C (R := R) (along (fst X _) c)
  have h₁ := (hI K (CommAlgCat.ofHom (Algebra.ofId k K))).2
    (by rw [along_along, whiskerLeft_fst, h])
  have h₂ := (hI k (𝟙 R)).1 ((h₁.trans ((RingHom.injective_iff_ker_eq_bot _).1
    (algebraMap k K).injective).le).trans bot_le)
  let σ : X ⟶ testScheme R := Over.homMk X.hom (by
    change X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = X.hom
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])
  have h₃ := congrArg (along (lift (𝟙 X) σ)) h₂
  rw [along_along, along_along, along_one, Category.assoc, whiskerLeft_fst, lift_fst] at h₃
  exact (LineClass.pullback_id c).symm.trans h₃

/-- **The bundles whose line along a character is not trivial** at any point over a field form an
open part. -/
theorem isOpenPart_lineClassAlong {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (χ : G ⟶ multiplicativeGroup k) [IsMonHom χ] :
    (bunStack X G).IsOpenPart fun b : BunPoint X G => ∀ (K : Type u) [Field K] [Algebra k K]
      (φ : b.algebra ⟶ CommAlgCat.of k K),
        along (X ◁ testHom φ) (lineClassAlong χ b.torsor) ≠ 1 where
  of_hom {b b'} f hb K _ _ φ := by
    have h := hb K (BunPoint.Hom.map f ≫ φ)
    rwa [lineClassAlong_of_hom χ f, along_along, ← MonoidalCategory.whiskerLeft_comp, testHom,
      testHom, ← Functor.map_comp, ← op_comp]
  exists_ideal b hb := by
    have : Algebra.FiniteType k (BunPoint.algebra b) := hb
    have := Algebra.FiniteType.isNoetherianRing k (BunPoint.algebra b)
    obtain ⟨I, hI⟩ := exists_ideal_forall_along_eq_one C (lineClassAlong χ (BunPoint.torsor b))
    have e {b'} (f : b ⟶ b') (K : Type u) [Field K] [Algebra k K]
        (φ : BunPoint.algebra b' ⟶ CommAlgCat.of k K) :
        I.map (BunPoint.Hom.map f).hom ≤ RingHom.ker φ.hom ↔
          along (X ◁ testHom φ) (lineClassAlong χ (BunPoint.torsor b')) = 1 := by
      rw [lineClassAlong_of_hom χ f, along_along, ← MonoidalCategory.whiskerLeft_comp, testHom,
        testHom, ← Functor.map_comp, ← op_comp, ← hI, Ideal.map_le_iff_le_comap]
      rfl
    refine ⟨I, fun b' f => ⟨fun h => ?_, fun h K _ _ φ h₁ => ?_⟩⟩
    · by_contra hI'
      obtain ⟨m, hm, hIm⟩ : ∃ m : Ideal (BunPoint.algebra b'), m.IsMaximal ∧
          I.map (BunPoint.Hom.map f).hom ≤ m := Ideal.exists_le_maximal _ hI'
      refine h m.ResidueField (CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _)) ((e f _ _).1 ?_)
      exact hIm.trans (Ideal.ker_algebraMap_residueField m).ge
    · have h₂ := (e f K φ).2 h₁
      rw [show I.map (BunPoint.Hom.map f).hom = ⊤ from h] at h₂
      exact one_ne_zero ((map_one φ.hom).symm.trans (h₂ trivial))

end MainEquivalence

end
