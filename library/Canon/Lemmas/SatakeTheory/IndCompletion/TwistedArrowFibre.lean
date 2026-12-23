import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowSlice

/-!
# The fibres of the twisted diagonal

The twisted arrows of a quasicategory `A` with source `a` and target `b` are homotopy equivalent to
the mapping space from `a` to `b`.

## Main results

* `SatakeTheory.isHomotopyEquivalence_of_isPullback`: left fibrations with initial objects
  over the same object have homotopy equivalent fibres.
* `SatakeTheory.exists_isHomotopyEquivalence_mapSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace SatakeTheory

section Fibres

variable {S B X F G : SSet.{u}} {p : B ⟶ S} {q : X ⟶ S} {b : B _⦋0⦌} {x : X _⦋0⦌} {s : S _⦋0⦌}
  {i : F ⟶ B} {j : G ⟶ X} {t : F ⟶ Δ[0]} {t' : G ⟶ Δ[0]}

/-- A homotopy over the base between an endomorphism of a fibre and the identity. -/
theorem nonempty_homotopy_of_isPullback (hF : IsPullback i t p (SSet.const s)) {f : B ⟶ B}
    {g : F ⟶ F} (hg : g ≫ i = i ≫ f) (H : B ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = 𝟙 B)
    (hH : H ≫ p = fst B _ ≫ p) : Nonempty (SSet.Homotopy g (𝟙 F)) := by
  let K : F ⊗ Δ[1] ⟶ F := hF.lift (i ▷ Δ[1] ≫ H) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, hF.w, comp_const, comp_const, comp_const])
  have hK : K ≫ i = i ▷ Δ[1] ≫ H := hF.lift_fst _ _ _
  refine ⟨RelativeMorphism.Homotopy.mk K ?_ ?_ (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim))⟩
  · refine hF.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hK, ι₀_comp_assoc, h₀]
    exact hg.symm
  · refine hF.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hK, ι₁_comp_assoc, h₁, Category.comp_id]
    exact (Category.id_comp i).symm

/-- A map over the base of left fibrations that preserves initial objects is a homotopy equivalence
on the fibres. -/
theorem isHomotopyEquivalence_of_isPullback (hp : leftFibrations p) (hq : leftFibrations q)
    (hb : InfinityCat.IsStronglyInitial b) {f : B ⟶ X} (hf : f ≫ q = p)
    (hx : InfinityCat.IsStronglyInitial (f.app _ b))
    (hF : IsPullback i t p (SSet.const s)) (hG : IsPullback j t' q (SSet.const s)) {φ : F ⟶ G}
    (hφ : φ ≫ j = i ≫ f) : InfinityFoundations.IsHomotopyEquivalence φ := by
  obtain ⟨g, hg, hgx⟩ := leftFibrations.exists_map_of_isStronglyInitial hp q hx b
    (congrArg (fun φ => φ.app _ b) hf).symm
  obtain ⟨H, h₀, h₁, hH⟩ := leftFibrations.exists_homotopy_of_isStronglyInitial hp hb (f ≫ g)
    (𝟙 B) (by rw [Category.assoc, hg, hf, Category.id_comp]) hgx
  obtain ⟨K, k₀, k₁, hK⟩ := leftFibrations.exists_homotopy_of_isStronglyInitial hq hx (g ≫ f)
    (𝟙 X) (by rw [Category.assoc, hf, hg, Category.id_comp]) (congrArg (f.app _) hgx)
  let ψ : G ⟶ F := hF.lift (j ≫ g) t' (by rw [Category.assoc, hg, hG.w])
  have hψ : ψ ≫ i = j ≫ g := hF.lift_fst _ _ _
  refine ⟨ψ, nonempty_homotopy_of_isPullback hF ?_ H h₀ h₁ ?_,
    nonempty_homotopy_of_isPullback hG ?_ K k₀ k₁ ?_⟩
  · rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc]
  · rw [hH, Category.assoc, hg, hf]
  · rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc]
  · rw [hK, Category.assoc, hf, hg]

end Fibres

variable {A : SSet.{u}} {a b : A _⦋0⦌}

/-- The mapping space from `a` to `b` as a part of the objects under `a`. -/
noncomputable def mapSpaceToUnder (a b : A _⦋0⦌) :
    A.mapSpace a b ⟶ InfinityCat.underObjects (𝟙 A) a :=
  pullback.lift (pullback.fst _ _) (SSet.const b) (pullback.condition.trans (by
    rw [comp_lift, comp_lift, comp_const, comp_const, comp_const, Category.comp_id]
    rfl))

/-- The mapping space from `a` to `b` is the fibre over `b` of the objects under `a`. -/
theorem isPullback_mapSpaceToUnder (a b : A _⦋0⦌) :
    IsPullback (mapSpaceToUnder a b) (pullback.snd _ _) (InfinityCat.underObjects.base (𝟙 A) a)
      (SSet.const b) := by
  have h₁ : mapSpaceToUnder a b ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : SSet.const b ≫ lift (SSet.const a) (𝟙 A) =
      (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ A ⊗ A) := by
    rw [comp_lift, comp_const, Category.comp_id]
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := lift (SSet.const a) (𝟙 A)) ?_
    ((pullback.lift_snd _ _ _).trans (comp_const _ _).symm) (IsPullback.of_hasPullback _ _)
  rw [h₁, h₂]
  exact IsPullback.of_hasPullback _ _

/-- **The fibres of the twisted diagonal.**  In a quasicategory the twisted arrows with source `a`
and target `b` are homotopy equivalent to the mapping space from `a` to `b`. -/
theorem exists_isHomotopyEquivalence_mapSpace [Quasicategory A] {a b : A _⦋0⦌} {F : SSet.{u}}
    {j : F ⟶ edgewiseSubdivision.obj A} {t : F ⟶ Δ[0]} (h : IsPullback j t A.twistedDiagonal
      (lift (SSet.const (opObjEquiv.symm a)) (SSet.const b))) :
    ∃ φ : A.mapSpace a b ⟶ F, InfinityFoundations.IsHomotopyEquivalence φ := by
  have hZ := IsPullback.of_hasPullback A.twistedDiagonal
    (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A))
  have hb : SSet.const b ≫ lift (SSet.const (opObjEquiv.symm a)) (𝟙 A) =
      (lift (SSet.const (opObjEquiv.symm a)) (SSet.const b) : Δ[0] ⟶ A.op ⊗ A) := by
    rw [comp_lift, comp_const, Category.comp_id]
  have w : j ≫ A.twistedDiagonal =
      (t ≫ SSet.const b) ≫ lift (SSet.const (opObjEquiv.symm a)) (𝟙 A) := by
    rw [Category.assoc, hb, h.w]
  have hF : IsPullback (hZ.lift j (t ≫ SSet.const b) w) t (pullback.snd _ _) (SSet.const b) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _)
      (h₂₂ := lift (SSet.const (opObjEquiv.symm a)) (𝟙 A)) ?_ (hZ.lift_snd _ _ _) hZ
    rwa [hZ.lift_fst, hb]
  have ht : leftFibrations (pullback.snd A.twistedDiagonal
      (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A))) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hZ
      (leftFibrations_twistedDiagonal A)
  have hU := InfinityCat.underObjects.leftFibrations_base (𝟙 A) a
  obtain ⟨x, hx, hxa⟩ := InfinityCat.underObjects.isStronglyInitial_id a
  obtain ⟨f, hf, -, hfx⟩ := exists_isEquivalence_sourceFibre hZ hU hx hxa
  exact ⟨hF.lift (mapSpaceToUnder a b ≫ f) (pullback.snd _ _) (by
      rw [Category.assoc, hf, (isPullback_mapSpaceToUnder a b).w]),
    isHomotopyEquivalence_of_isPullback hU ht hx hf (isStronglyInitial_sourceFibre hZ hfx)
      (isPullback_mapSpaceToUnder a b) hF (hF.lift_fst _ _ _)⟩

end SatakeTheory
