import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Extension
import Canon.Lemmas.MainEquivalence.Reducible.HomotopyEnds
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.CutOutEquivalence

/-!
# Sheaves that are constant away from a locus

Let a locus be cut out in a prestack, with affine complement, and let the prestack retract to it. A
sheaf that is pulled back from the locus away from it is glued from one that is pulled back
everywhere and from sheaves supported on the locus. So its morphisms to sheaves pulled back from the
locus are read on the locus, if these sheaves have no other morphisms between them.

## Main results

* `SatakeTheory.MainEquivalence.prop_of_iso_open`: properties of sheaves that agree away from a locus.
* `SatakeTheory.MainEquivalence.bijective_map_of_constant_open`: morphisms to constant sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open LanglandsTheory.LineStep (homBijectiveInto)
open Tori (AcyclicOver)

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k} {S O : Set V.obj}
  {Q Y : Prestack k} {t : Q ⟶ V.deRham} (h : CutOut V S O)
  (haff : IsAffineMorphism (dgPointsMap (subprestackMap Q
    (subprestack.preimage_closed h.deRhamSet_open_closed t))))

include haff

section Triangulated

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [iC : ∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [iE : ∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]

/-- **Triangulated properties of all sheaves supported on a locus** pass between sheaves that agree
away from it. -/
theorem prop_of_iso_open (hψ : ∀ T : Prestack k,
      letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    (B : ObjectProperty (qcohHo.obj (op Q))) [B.IsTriangulated] [B.IsClosedUnderIsomorphisms]
    (hB : ∀ N, AcyclicOver t O N → B N) {P P' : qcohHo.obj (op Q)}
    (hP : Nonempty ((restrictOver t h.deRhamSet_open_closed).obj P ≅
      (restrictOver t h.deRhamSet_open_closed).obj P')) (hP' : B P') : B P := by
  have hO := h.deRhamSet_open_closed
  obtain ⟨N, C, f, g, d, hd, hN, hC, -⟩ := exists_triangle_acyclicOver (t := t) h hψ P
  obtain ⟨N', C', f', g', d', hd', hN', hC', -⟩ := exists_triangle_acyclicOver (t := t) h hψ P'
  have hg : IsIso ((restrictOver t hO).map g) :=
    isIso_map_of_isZero _ hd ((isZero_restrictOver_iff _ N).2 hN)
  have hg' : IsIso ((restrictOver t hO).map g') :=
    isIso_map_of_isZero _ hd' ((isZero_restrictOver_iff _ N').2 hN')
  obtain ⟨a⟩ : Nonempty (C ≅ C') := nonempty_iso_of_bijective_map (j := restrictOver t hO)
    (fun A _ A' hA' => bijective_map_open h haff (by rcases hA' with rfl | rfl; exacts [hC, hC']) A)
    ⟨(asIso ((restrictOver t hO).map g)).symm ≪≫ hP.some ≪≫ asIso ((restrictOver t hO).map g')⟩
  exact B.ext_of_isTriangulatedClosed₂ _ hd (hB N hN) (B.prop_of_iso a.symm
    (B.ext_of_isTriangulatedClosed₃ _ hd' (hB N' hN') hP'))

end Triangulated

/-- **Morphisms to constant sheaves are read on a locus**, out of a sheaf that is constant away
from it. -/
theorem bijective_map_of_constant_open {i : Y ⟶ Q} {π : Q ⟶ Y} (hi : i ≫ π = 𝟙 Y)
    (e : Y ≅ subprestack Q (subprestack.preimage_closed h.deRhamSet_closed t))
    (he : e.hom ≫ subprestackMap Q _ = i) [(sheafPullback π).Full] [(sheafPullback π).Faithful]
    {P : qcohHo.obj (op Q)} {K : qcohHo.obj (op Y)}
    (hP : Nonempty ((restrictOver t h.deRhamSet_open_closed).obj P ≅
      (restrictOver t h.deRhamSet_open_closed).obj ((sheafPullback π).obj K)))
    (X : qcohHo.obj (op Y)) :
    Function.Bijective ((sheafPullback i).map : (P ⟶ (sheafPullback π).obj X) → _) := by
  obtain ⟨iH, iP, iZ, iA, iT, iC, -, iE, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  let R := restrictOver t h.deRhamSet_closed
  have hR : sheafPullback i = R ⋙ sheafPullback e.hom := by rw [← he, sheafPullback_comp]
  have := isEquivalence_sheafPullback_of_isIso e.hom
  have hid : sheafPullback π ⋙ sheafPullback i = 𝟭 _ := by
    rw [← sheafPullback_comp, hi, sheafPullback_id]
  let B := homBijectiveInto R (sheafPullback π).essImage
  have hiff {A A' : qcohHo.obj (op Q)} : Function.Bijective ((sheafPullback i).map : (A ⟶ A') → _) ↔
      Function.Bijective (R.map : (A ⟶ A') → _) := by
    rw [hR]
    exact Function.Bijective.of_comp_iff'
      (Functor.FullyFaithful.map_bijective (.ofFullyFaithful (sheafPullback e.hom)) _ _) _
  have hK : B ((sheafPullback π).obj K) := by
    rintro M ⟨X, ⟨a⟩⟩
    refine R.map_bijective_of_iso (Iso.refl _) a (hiff.1 ?_)
    refine (Function.Bijective.of_comp_iff _
      (Functor.FullyFaithful.map_bijective (.ofFullyFaithful (sheafPullback π)) K X)).1 ?_
    have h' : Function.Bijective ((sheafPullback π ⋙ sheafPullback i).map : (K ⟶ X) → _) :=
      hid ▸ Function.bijective_id
    exact h'
  exact hiff.2 (prop_of_iso_open h haff hψ B (fun N hN M _ => hN.bijective_map h M) hP hK _
    ⟨X, ⟨Iso.refl _⟩⟩)

end SatakeTheory.MainEquivalence

end
