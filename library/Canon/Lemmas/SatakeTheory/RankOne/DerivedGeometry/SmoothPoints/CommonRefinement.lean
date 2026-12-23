import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth

/-!
# Smooth points under equivalences and refinements of two smooth points

An equivalence of prestacks sends smooth points to smooth points. The fibre product of the
affines of two smooth points is the affine of a third one, smooth over both, and an edge between
the two is a section of its projection.

## Main results

* `DerivedGeometry.Prestack.IsSmoothPoint.app_of_isEquivalence`: smooth points go to smooth
  points.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial IsInvertibleEdge IsEquivalence altSlice)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {X Y : SSet.{u}} {F : X ⟶ Y}

/-- Every vertex of the target of an equivalence is reached by an invertible edge from an
image. -/
theorem IsEquivalence.exists_invertible_edge_to (hF : IsEquivalence F) (y : Y _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (j : Edge (F.app _ x) y), InfinityCat.IsInvertibleEdge j := by
  have := hF.2.1
  have := isEquivalence_hoFunctor_map hF
  let P := (hoFunctor.map F).toFunctor
  let i := P.objObjPreimageIso (SSet.hoObj y)
  let x : X _⦋0⦌ := (P.objPreimage (SSet.hoObj y)).as.as
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (E := Y) (x := F.app _ x) (y := y) i.hom
  refine ⟨x, j, (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_)⟩
  rw [hj]
  exact inferInstanceAs (IsIso i.hom)

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.SSet

/-- A vertex of a pullback from vertices with the same image. -/
theorem exists_pullback_vertex {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) (a : A _⦋0⦌)
    (b : B _⦋0⦌) (h : f.app _ a = g.app _ b) :
    ∃ v : (pullback f g : SSet.{u}) _⦋0⦌,
      (pullback.fst f g).app _ v = a ∧ (pullback.snd f g).app _ v = b := by
  let l : (Δ[0] : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h)
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

end SatakeTheory.RankOne.SSet

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **An equivalence of prestacks sends smooth points to smooth points.** -/
theorem IsSmoothPoint.app_of_isEquivalence {Y' Y : Prestack k} (F : Y'.obj ⟶ Y.obj)
    (hF : IsEquivalence F.left) {y : Y'.points _⦋0⦌} (h : IsSmoothPoint Y' y) :
    IsSmoothPoint Y (F.left.app _ y) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let b := F.left.app _ y
  let τ := altSlice.forget (const b : Δ[0] ⟶ Y.points)
  have hτ : leftFibrations τ := InfinityCat.altSlice.leftFibrations_forget _
  have hib := InfinityCat.HomInitial.isStronglyInitial_identity b
  have := hτ.innerFibration
  have : Quasicategory (altSlice (const b : Δ[0] ⟶ Y.points)) := quasicategory_of_innerFibration τ
  -- the Limits.pullback of a left fibration along the equivalence is equivalent to it
  have hpull : ∀ {T : SSet.{u + 1}} (π : T ⟶ Y.points), leftFibrations π →
      IsEquivalence (Limits.pullback.snd F.left π) := fun π hπ => by
    obtain ⟨-, -, g, -, hg⟩ := id hF
    exact (InfinityCat.IsCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
      (leftFibrations.isCoCartesianFibration hπ)
      (IsPullback.of_hasPullback F.left π).flip hF hg.symm).1
  have hl : leftFibrations (Limits.pullback.fst F.left τ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) F.left τ hτ
  have := hl.innerFibration
  have : Quasicategory Y'.points := hF.1
  have : Quasicategory (Limits.pullback F.left τ : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (Limits.pullback.fst F.left τ)
  obtain ⟨t, ht₁, ht₂⟩ := SSet.exists_pullback_vertex F.left τ y (sliceIdentity b)
    (SSet.yonedaEquiv_const b).symm
  have ht : IsStronglyInitial t :=
    (hpull τ hτ).isStronglyInitial_of_app (by rw [ht₂]; exact hib)
  have hT : IsAffineMorphismWith Y'.proj {e | animatedAlgebras.IsSmooth e}
      (Limits.pullback.fst F.left τ) :=
    IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge Y'.property h
      (InfinityCat.altSlice.leftFibrations_forget _) hl
      (InfinityCat.HomInitial.isStronglyInitial_identity y) ht
      (ht₁.trans (SSet.yonedaEquiv_const y).symm)
  change IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e} τ
  refine isAffineMorphismWith_of_forall isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq
    (MorphismProperty.comp_mem (leftHornInclusions.{u + 1}.rlp) τ Y.proj hτ hq) fun z => ?_
  let π := altSlice.forget (const z : Δ[0] ⟶ Y.points)
  have hπ : leftFibrations π := InfinityCat.altSlice.leftFibrations_forget _
  have hiz := InfinityCat.HomInitial.isStronglyInitial_identity z
  have := hπ.innerFibration
  have : Quasicategory (altSlice (const z : Δ[0] ⟶ Y.points)) := quasicategory_of_innerFibration π
  have hlπ : leftFibrations (Limits.pullback.fst F.left π) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) F.left π hπ
  have := hlπ.innerFibration
  have : Quasicategory (Limits.pullback F.left π : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (Limits.pullback.fst F.left π)
  -- a point of the preimage with a strongly initial image in the slice
  obtain ⟨z', j, hj⟩ := hF.exists_invertible_edge_to z
  obtain ⟨w₀, hw₀⟩ := hπ.exists_edge_to_of_invertible (sliceIdentity z) j.edge
    (j.tgt_eq.trans (SSet.yonedaEquiv_const z).symm)
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 hj)
  let w := (altSlice (const z : Δ[0] ⟶ Y.points)).δ 1 w₀
  have hwπ : π.app _ w = F.left.app _ z' := by
    rw [δ_naturality_apply π, hw₀.2, j.src_eq]
  let jl : Edge w (sliceIdentity z) := Edge.mk w₀ rfl hw₀.1
  obtain ⟨I⟩ := hπ.isInvertibleEdge_of_map (e := w₀) (by
    rw [hw₀.2]
    exact (InfinityCat.isInvertibleEdge_iff_edge _).1 hj)
  let I' : jl.InvStruct := I.ofEq rfl
  have hw : IsStronglyInitial w :=
    hiz.of_invStruct (⟨jl, I'.invHomId, I'.homInvId⟩ : I'.inv.InvStruct)
  obtain ⟨w', hw'₁, hw'₂⟩ := SSet.exists_pullback_vertex F.left π z' w hwπ.symm
  have hw' : IsStronglyInitial w' :=
    (hpull π hπ).isStronglyInitial_of_app (by rw [hw'₂]; exact hw)
  obtain ⟨v, e, hv, he⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y'.property hT hlπ hw'
  -- the fibre products before and after the equivalence are equivalent
  let Φ : Limits.pullback (Limits.pullback.fst F.left π) (Limits.pullback.fst F.left τ) ⟶
    Limits.pullback π τ :=
    Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.snd F.left π)
      (Limits.pullback.snd _ _ ≫ Limits.pullback.snd F.left τ) (by
        rw [Category.assoc, Category.assoc, ← Limits.pullback.condition,
          ← Limits.pullback.condition,
          Limits.pullback.condition_assoc])
  have hΦ : IsEquivalence Φ := by
    have hlast : leftFibrations (Limits.pullback.fst π τ) :=
      MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π τ hτ
    obtain ⟨-, -, g, -, hg⟩ := id (hpull π hπ)
    have hsq : IsPullback Φ (Limits.pullback.fst _ _) (Limits.pullback.fst π τ)
        (Limits.pullback.snd F.left π) := by
      refine IsPullback.of_right (h₁₂ := Limits.pullback.snd π τ) (h₂₂ := π) ?_
        (Limits.pullback.lift_fst _ _ _) (IsPullback.of_hasPullback π τ).flip
      rw [Limits.pullback.lift_snd, ← Limits.pullback.condition]
      exact (IsPullback.of_hasPullback _ _).flip.paste_horiz
        (IsPullback.of_hasPullback F.left τ).flip
    exact (InfinityCat.IsCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
      (leftFibrations.isCoCartesianFibration hlast) hsq (hpull π hπ) hg.symm).1
  have hΦv : (Limits.pullback.fst π τ).app _ (Φ.app _ v) =
      (Limits.pullback.snd F.left π).app _ ((Limits.pullback.fst (Limits.pullback.fst F.left π)
        (Limits.pullback.fst F.left τ)).app _ v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (show Φ ≫ Limits.pullback.fst π τ = Limits.pullback.fst _ _ ≫ Limits.pullback.snd F.left π
        from Limits.pullback.lift_fst _ _ _) (op ⦋0⦌)) v
  let e' : Edge w ((Limits.pullback.fst π τ).app _ (Φ.app _ v)) :=
    (e.map (Limits.pullback.snd F.left π)).ofEq hw'₂ hΦv.symm
  obtain ⟨r⟩ := hiz.nonempty_edge ((Limits.pullback.fst π τ).app _ (Φ.app _ v))
  obtain ⟨i⟩ := hiz.nonempty_edge w
  obtain ⟨s⟩ := hiz.nonempty_compStruct i e' r
  refine ⟨_, π, sliceIdentity z, Φ.app _ v, r, hπ, hiz, SSet.yonedaEquiv_const z,
    hΦ.isStronglyInitial_app hv, ?_⟩
  let s' := (s.map π).map Y.proj
  have h' := isSmooth_δ_one s'.simplex
    (by
      rw [s'.d₂]
      exact animatedAlgebras.isSmooth_of_isInvertibleEdge _
        (((hiz.isInvertibleEdge hw i).map π).map Y.proj))
    (by
      rw [s'.d₀]
      refine (congrArg animatedAlgebras.IsSmooth ?_).mp he
      change Y'.proj.app _ ((Limits.pullback.fst F.left π).app _ e.edge) =
        Y.proj.app _ (π.app _ ((Limits.pullback.snd F.left π).app _ e.edge))
      rw [← ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w F) (op ⦋1⦌)) _]
      exact congrArg (Y.proj.app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Limits.pullback.condition (f := F.left) (g := π)) (op ⦋1⦌)) e.edge))
  rw [s'.d₁] at h'
  exact h'

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
