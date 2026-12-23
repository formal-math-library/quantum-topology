import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AddedAutomorphisms
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.Lines.GerbeLoci
import Canon.Lemmas.MainEquivalence.Lines.GerbeSquares
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Half-twisted crystals on a stratum and on a slice

Let a locus of a prestack in groupoids be covered by a prestack with added automorphisms, and let a
second prestack with a morphism `p` to the first one contain the same locus without these
automorphisms.  Let a line be given on the first prestack.  If crystals on the gerbes of its square
roots do not see these automorphisms, then pullback along `p` is an equivalence between the crystals
on the gerbes that are supported on the two loci.

## Main results

* `SatakeTheory.MainEquivalence.bijective_and_exists_iso_squareRoot`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory (areNaturallyEquivalent_underlyingPullback_deRhamMap)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory (CoversLocus)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

/-- In a square of functors whose last side is an equivalence, the first side is an equivalence
between the objects of two classes if the second and third sides see these classes. -/
theorem bijective_and_exists_iso_of_square {C D E G : Type*} [Category* C] [Category* D]
    [Category* E] [Category* G] {P : C ⥤ D} {Z : D ⥤ E} {F : C ⥤ G} {T : G ⥤ E} [T.IsEquivalence]
    (e : P ⋙ Z ≅ F ⋙ T) {𝒪 : ObjectProperty C} {𝒪' : ObjectProperty D}
    (hP : ∀ M, 𝒪 M → 𝒪' (P.obj M))
    (hF : ∀ M M', 𝒪 M → Function.Bijective (F.map : (M ⟶ M') → _))
    (hF' : ∀ L, ∃ M, 𝒪 M ∧ Nonempty (F.obj M ≅ L))
    (hZ : ∀ K K', 𝒪' K → Function.Bijective (Z.map : (K ⟶ K') → _)) :
    (∀ M M', 𝒪 M → Function.Bijective (P.map : (M ⟶ M') → _)) ∧
      ∀ K, 𝒪' K → ∃ M, 𝒪 M ∧ Nonempty (P.obj M ≅ K) := by
  refine ⟨fun M M' hM => ?_, fun K hK => ?_⟩
  · refine (Function.Bijective.of_comp_iff' (hZ _ _ (hP M hM)) _).1 ?_
    have h := ((Functor.FullyFaithful.ofFullyFaithful T).map_bijective _ _).comp (hF M M' hM)
    exact (congrArg Function.Bijective (funext fun f => (NatIso.naturality_2 e f).symm)).mpr
      (((e.symm.app M).homCongr (e.symm.app M')).bijective.comp h)
  · obtain ⟨M, hM, ⟨i⟩⟩ := hF' (T.objPreimage (Z.obj K))
    let j : Z.obj (P.obj M) ≅ Z.obj K := e.app M ≪≫ T.mapIso i ≪≫ T.objObjPreimageIso (Z.obj K)
    obtain ⟨f, hf⟩ := (hZ _ K (hP M hM)).2 j.hom
    obtain ⟨g, hg⟩ := (hZ K (P.obj M) hK).2 j.inv
    exact ⟨M, hM, ⟨f, g, (hZ _ _ (hP M hM)).1 (by simp [hf, hg]), (hZ _ _ hK).1 (by simp [hf, hg])⟩⟩

variable {k : Type u} [Field k] [CharZero k] {B P M : ClassicalPrestack k}

/-- **Half-twisted crystals on a stratum and on a slice.**  Pullback along `p` is an equivalence
between crystals on gerbes of square roots that vanish off a stratum and off its inverse image, if
the two loci differ by automorphisms that these crystals do not see. -/
theorem bijective_and_exists_iso_squareRoot {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {z : M.toBasedCategory ⥤ᵇ P.toBasedCategory} {L : StackLine B} {K : StackLine P}
    (e : K.Iso (L.pullback p)) {N : M.obj ⥤ GrpCat.{u}}
    {Φ : (withAutomorphisms N).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (α : (toWithAutomorphisms N).comp Φ ≅ z.comp p)
    [(pullbackCrystals (squareRootGerbeMap (toWithAutomorphisms N)
      (.refl ((L.pullback Φ).pullback (toWithAutomorphisms N))))).IsEquivalence]
    {S O : Set B.obj} (hS : CutOut B S O) (hΦ : CoversLocus Φ S)
    (hff : ∀ a b : (withAutomorphisms N).obj, IsReduced ((withAutomorphisms N).p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → _))
    (hz : CoversLocus z (p.obj ⁻¹' S))
    (hff' : ∀ a b : M.obj, IsReduced (M.p.obj b) → Function.Bijective (z.map : (a ⟶ b) → _)) :
    (∀ {A A' : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)},
      ZeroOver {y | SquareRootPoint.point y ∈ O} A → ZeroOver {y | SquareRootPoint.point y ∈ O} A' →
        Function.Bijective ((pullbackCrystals (squareRootGerbeMap p e)).map : (A ⟶ A') → _)) ∧
    ∀ Z : StableHomotopy (isStableCategory_qcoh (squareRootGerbe K).deRham),
      ZeroOver {y | p.obj (SquareRootPoint.point y) ∈ O} Z →
        ∃ A, ZeroOver {y | SquareRootPoint.point y ∈ O} A ∧
          Nonempty ((pullbackCrystals (squareRootGerbeMap p e)).obj A ≅ Z) := by
  let s := toWithAutomorphisms N
  let e₀ := L.pullbackCompIso s Φ
  obtain ⟨i⟩ : Nonempty (pullbackCrystals (squareRootGerbeMap p e) ⋙
      pullbackCrystals (squareRootGerbeMap z (sideIso e₀ e α.hom)) ≅
        pullbackCrystals (squareRootGerbeMap Φ (.refl _)) ⋙
          pullbackCrystals (squareRootGerbeMap s (.refl _))) := by
    have h₁ := areNaturallyEquivalent_underlyingPullback_deRhamMap
      (gerbeSquare e₀ (.refl (L.pullback Φ)) (𝟙 (s.comp Φ)))
    have h₂ := areNaturallyEquivalent_underlyingPullback_deRhamMap (gerbeSquare e₀ e α.hom)
    rw [sideIso_id] at h₁
    have hC := isStableCategory_qcoh (squareRootGerbe ((L.pullback Φ).pullback s)).deRham
    have := hC.quasicategory
    rw [pullbackCrystals_comp rfl, pullbackCrystals_comp rfl]
    exact StableHomotopy.nonempty_iso (h₂.symm.trans h₁)
  have h := bijective_and_exists_iso_of_square i
    (𝒪 := ZeroOver {y | SquareRootPoint.point y ∈ O})
    (𝒪' := ZeroOver {y | p.obj (SquareRootPoint.point y) ∈ O})
    (fun A hA => (zeroOver_pullback_iff (G := squareRootGerbeMap p e)).2 fun y hy => hA y hy.1)
    (fun _ _ hA => (coversLocus_squareRootGerbeMap _ hΦ).bijective_hoPullback_map
      (fun a b hb => bijective_map_squareRootGerbeMap _ (hff _ _ hb))
      (hS.preimage (squareRootGerbeProj L)) (OneLabel.mem_zeroCrystals_iff.2 hA))
    (fun A => ((coversLocus_squareRootGerbeMap _ hΦ).exists_hoPullback_iso
      (fun a b hb => bijective_map_squareRootGerbeMap _ (hff _ _ hb))
      (hS.preimage (squareRootGerbeProj L)) A).imp
        fun _ h => h.imp_left OneLabel.mem_zeroCrystals_iff.1)
    fun _ _ hA => (coversLocus_squareRootGerbeMap _ hz).bijective_hoPullback_map
      (fun a b hb => bijective_map_squareRootGerbeMap _ (hff' _ _ hb))
      ((hS.preimage p).preimage (squareRootGerbeProj K)) (OneLabel.mem_zeroCrystals_iff.2 hA)
  exact ⟨fun hA _ => h.1 _ _ hA, h.2⟩

end SatakeTheory.MainEquivalence
