import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeClasses
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedFrames
import Canon.MainEquivalence.LocalSystemType

/-!
# The degree of a bundle changed by a loop

A loop at a point of a curve changes a bundle with a frame on the disc there into another one. The
degrees of the two bundles differ by the class of the loop modulo coroots.

## Main results

* `ClassicalLanglands.RationalFrame.exists_act_eq`: rational frames differ by a rational point.
* `SatakeTheory.MainEquivalence.exists_loopDegree`: **a loop changes the degree by its class.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  ClassicalLanglands CurveField HopfAlgebra LanglandsStatement Opposite
open Multiplicative (ofAdd)

/-- Two rational frames differ by a rational point of the group. -/
theorem ClassicalLanglands.RationalFrame.exists_act_eq {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (s s' : RationalFrame X ⟨.of k k, T⟩) : ∃ c, s.act c = s' := by
  have := SatakeTheory.MainEquivalence.isIso_fst_genericToSpec X
  let ε := fst (genericOver X) ((algSpec (.of k)).obj (op (.of k k))) ≫ genericToSpec X
  obtain ⟨g, hg⟩ := T.exists_lift_comp_act_eq (s.hom_proj.trans s'.hom_proj.symm)
  have hc : fst _ _ ≫ genericToSpec X ≫ algHomEquivSpec (algHomEquivSpec.symm (inv ε ≫ g)) = g := by
    rw [Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id_assoc ε g)
  refine ⟨Points.ofAlgHom k H (algHomEquivSpec.symm (inv ε ≫ g)), ?_⟩
  obtain ⟨s', hs'⟩ := s'
  obtain rfl := (congrArg (fun z => lift s.hom z ≫ T.act) hc).trans hg
  rfl

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}

/-- **A loop changes the degree of a bundle by its class** modulo coroots. -/
theorem exists_loopDegree (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (hD : IsCellDatumOf P D b) :
    ∃ κ : LoopGroup k H k →* Multiplicative ((Λ →+ ℤ) ⧸
        AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)),
      (∀ c ∈ (ArcGroup.toLoopGroup k H k).range, κ c = 1) ∧
      (∀ l, κ (D.tpow (ofAdd l)) = ofAdd ↑l) ∧
      ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
        {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
        {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
        {r : DiscFrame ht ⟨.of k k, T⟩} {g : LoopGroup k H k}
        (F : Glueing ((OffPoint.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ r.hom r.hom_proj).move
          (loopSection k H (.of k k) g))) {d d' : Λ →+ ℤ},
        IsDegree b T d → IsDegree b F.torsor d' → κ g = ofAdd ↑(d - d') := by
  have := hD.isReduced
  have hsurj : Function.Surjective D.torus := hD.torus_eq ▸ P.torus_surjective
  obtain ⟨κ, h₁, h₂, h₃⟩ := D.exists_loopClass b hsurj
  have h₄ (l : Λ →+ ℤ) : (D.P.toLinearMap.flip l).toAddMonoidHom = l :=
    AddMonoidHom.ext fun x => hD.toLinearMap_apply x l
  refine ⟨κ, h₁, fun l => (h₃ l).trans (by rw [h₄]), ?_⟩
  rintro x t ht T r g F _ _ ⟨s, β, rfl, hβ⟩ ⟨s', β', rfl, hβ'⟩
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_rationalFrame_move s F
  obtain ⟨c, rfl⟩ := s₁.exists_act_eq s'
  have key {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {u : X.left.presheaf.stalk (ratPointImage y)} (hu : IsUniformizerAt y u)
      {r : DiscFrame hu ⟨.of k k, F.torsor⟩} {h : LoopGroup k H k} (hr : IsLoop s₁ r h) :
      h * pointsMap k H (FunctionField.expansion hu) (c * β'.point (FunctionField.place y)) ∈
        (ArcGroup.toLoopGroup k H k).range := by
    obtain ⟨r', hr'⟩ := hβ' hu
    obtain ⟨a, rfl⟩ := r.exists_act_eq r'
    have e := (existsUnique_isLoop _ r).unique (hr.act c) (isLoop_act_iff.1 hr')
    exact ⟨a, by rw [map_mul, ← mul_assoc, e, inv_mul_cancel_right]⟩
  obtain ⟨r₀, hr₀⟩ := hβ ht
  obtain ⟨a, rfl⟩ := r.exists_act_eq r₀
  have h := h₁ _ (key ht (hs₁ _ (isLoop_act_iff.1 hr₀)))
  have h' := CellDatum.BorelForm.loopClass_eq hsurj h₁ h₂ h₃ (β := β) (β' := β') (g := c)
    (x := FunctionField.place x) (e := FunctionField.expansion ht) ?_
    fun _ => FunctionField.order_expansion ht
  · rw [← h', ← inv_mul_eq_one, ← h]
    simp only [map_mul, map_inv, h₁ _ ⟨a, rfl⟩, one_mul, mul_assoc]
  · intro y hy
    obtain ⟨y, rfl⟩ := FunctionField.exists_place_eq y
    obtain ⟨u, hu⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer y
    obtain ⟨r₁, hr₁⟩ := hβ hu
    obtain ⟨r', hr'⟩ := hs₁' hu (by rintro rfl; exact hy rfl) r₁
    rw [mem_integralPoints_iff fun _ => FunctionField.order_expansion hu]
    simpa [mul_assoc] using key hu (hr' _ hr₁)

end SatakeTheory.MainEquivalence

end
