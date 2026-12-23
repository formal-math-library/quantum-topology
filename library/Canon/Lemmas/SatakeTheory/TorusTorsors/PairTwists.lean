import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.MapOrder
import Canon.Lemmas.ClassicalLanglands.CurveBridge.ThetaCount
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Dominant
import Canon.Lemmas.SatakeTheory.TorusTorsors.CharacterPairs
import Canon.Lemmas.SatakeTheory.TorusTorsors.SectionDivisor

/-!
# Twists of torus bundles with maps of the simple roots

## Main results

* `LanglandsStatement.CharacterPair.IsTwist.symm`, `LanglandsStatement.CharacterPair.IsTwist.trans`
* `LanglandsStatement.CharacterPair.IsTwist.zeroOrder_add`: the zeros of the maps change by the
  divisor.
* `LanglandsStatement.CharacterPair.IsTwist.isDominant`: twists of pairs without zeros.
-/

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.SplitTorus
open ClassicalLanglands.CurveBridge HopfAlgebra

/-- The frame of a translated section over a smaller open. -/
theorem AlgebraicGeometry.SplitTorus.sectionFrame_eq {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] {Y : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor (scheme k M) Y)
    {U V : Y.left.Opens} (h : V ≤ U) {σ : openOver U ⟶ F.tot}
    (hσ : σ ≫ F.proj = openι U) {σ' : openOver V ⟶ F.tot} (hσ' : σ' ≫ F.proj = openι V)
    {τ : openOver V ⟶ scheme k M} (hτ : lift (openRes h ≫ σ) τ ≫ F.act = σ') (χ : M) :
    sectionFrame F hσ' χ =
      charFun V τ (Multiplicative.ofAdd χ) • sectionRes _ h (sectionFrame F hσ χ) := by
  have h1 := congrArg (sectionRes _ (le_inf h le_rfl)) (sectionRes_sectionFrame F hσ hσ'
    (τ := openRes inf_le_right ≫ τ) (by
      rw [← hτ, comp_lift_assoc, ← Category.assoc]
      congr 3
      exact openι_cancel (by simp)) χ)
  rw [charFun_openRes, sectionRes_smul, sectionRes_sectionRes, sectionRes_sectionRes] at h1
  have h2 : sectionRes (F.associatedBundle (FDComod.character k χ)) (le_refl V)
    (sectionFrame F hσ' χ) = _ := ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) _
  have h3 : resRing (le_inf h le_rfl) (Y.left.presheaf.map (homOfLE inf_le_right).op
      (charFun V τ (Multiplicative.ofAdd χ))) = charFun V τ (Multiplicative.ofAdd χ) :=
    (resRing_resRing _ _ _).trans (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) _)
  rwa [h2, h3] at h1

namespace LanglandsStatement.CharacterPair

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {w w' w'' : CharacterPair P X} {D D' : (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ)}

/-- Pairs without zeros at a point have maps that are not zero. -/
theorem IsRegularAt.isGeneric {x : X.left} (h : w.IsRegularAt x) : w.IsGeneric := fun α h0 ↦ by
  have := StatementNotions.isIntegral_of_curve X.hom
  obtain ⟨U, hx, s, hs⟩ := h α
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  refine isTrivializingSection_ne_zero hs ?_
  rw [h0]
  rfl

/-- A pair is regular at a point if its maps have no zeros there. -/
theorem IsGeneric.isRegularAt_iff (hw : w.IsGeneric) (p : testScheme (.of k k) ⟶ X) :
    haveI := StatementNotions.isIntegral_of_curve X.hom
    haveI := StatementNotions.isLocallyNoetherian_of_curve X.hom
    w.IsRegularAt (p.left (IsLocalRing.closedPoint k)) ↔
      ∀ α, zeroOrder (w.map α) (p.left (IsLocalRing.closedPoint k)) = 0 := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  have hp := isDiscreteValuationRing_stalk X.hom (curvePointEquiv X p).2
  rw [coe_curvePointEquiv] at hp
  exact forall_congr' fun α ↦ (zeroOrder_eq_zero_iff (hasLineFrames_associatedBundle _ _)
    (hasLineFrames_canonicalBundle X.hom) (hw α) _).symm

namespace IsTwist

/-- A twist is undone by the opposite divisor. -/
theorem symm (h : w.IsTwist w' D) : w'.IsTwist w (-D) := by
  obtain ⟨U, hU, σ, hσ, σ', hσ', h1, h2⟩ := h
  exact ⟨U, hU, σ', hσ', σ, hσ, fun α ↦ (h1 α).symm, fun χ p ↦ by rw [h2]; simp⟩

/-- The divisors of successive twists add up. -/
theorem trans (h : w.IsTwist w' D) (h' : w'.IsTwist w'' D') : w.IsTwist w'' (D + D') := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨U, hU, σ, hσ, σ', hσ', h1, h2⟩ := h
  obtain ⟨U', hU', ρ, hρ, ρ', hρ', h3, h4⟩ := h'
  obtain ⟨τ, hτ, -⟩ := w'.torsor.existsUnique_translation
    (openRes (inf_le_left : U ⊓ U' ≤ U) ≫ σ') (openRes (inf_le_right : U ⊓ U' ≤ U') ≫ ρ)
    (by rw [Category.assoc, Category.assoc, hσ', hρ, openRes_openι, openRes_openι])
  have hV : Nonempty (U ⊓ U' : X.left.Opens) := ⟨⟨_, genericPoint_mem U, genericPoint_mem U'⟩⟩
  have hν : (lift (openRes (inf_le_left : U ⊓ U' ≤ U) ≫ σ) τ ≫ w.torsor.act) ≫ w.torsor.proj =
      openι (U ⊓ U') := by
    rw [Category.assoc, w.torsor.act_proj, lift_fst_assoc, Category.assoc, hσ, openRes_openι]
  have hν' : (openRes (inf_le_right : U ⊓ U' ≤ U') ≫ ρ') ≫ w''.torsor.proj = openι (U ⊓ U') := by
    rw [Category.assoc, hρ', openRes_openι]
  have e1 (χ) := sectionFrame_eq w.torsor inf_le_left hσ hν rfl χ
  have e2 (χ) := sectionRes_sectionFrame w'.torsor hσ' hρ hτ χ
  have e3 (χ) := sectionFrame_eq w''.torsor inf_le_right hρ' hν'
    (w''.torsor.action.act_one_point _) χ
  simp only [map_one, MonoidHom.one_apply, one_smul] at e3
  refine ⟨U ⊓ U', hV, _, hν, _, hν', fun α ↦ ?_, fun χ p ↦ ?_⟩
  · rw [e1, e3]
    refine (Hom.app_smul _ _ _).trans ?_
    rw [app_presheaf_map, h1, ← app_presheaf_map]
    refine (Hom.app_smul _ _ _).symm.trans ?_
    rw [← e2, app_presheaf_map, h3, app_presheaf_map]
  · have hL (F : SchemeTorsor P.toBorelTorus.torusGroup X) :
        (F.associatedBundle (FDComod.character k χ)).IsInvertible :=
      isInvertible_of_isGenerator fun x ↦
        let ⟨V, hV, t, ht⟩ := hasLineFrames_associatedBundle F χ x
        ⟨V, hV, t, ht.isTrivializingSection_single⟩
    have hs {F : SchemeTorsor P.toBorelTorus.torusGroup X} {V : X.left.Opens} [Nonempty V]
        {ν : openOver V ⟶ F.tot} (hν : ν ≫ F.proj = openι V) : sectionFrame F hν χ ≠ 0 :=
      isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame F hν χ)
    have hu : charFun (U ⊓ U') τ (Multiplicative.ofAdd χ) ≠ 0 :=
      ((Group.isUnit _).map (charFun _ τ)).ne_zero
    have h5 := congrArg (fun s ↦ (w'.torsor.associatedBundle _).orderAt s
      (p.left (IsLocalRing.closedPoint k))) (e2 χ)
    dsimp only at h5
    rw [(hL _).orderAt_map _ (hs hρ), (hL _).orderAt_smul hu ((hL _).map_ne_zero _ (hs hσ')),
      (hL _).orderAt_map _ (hs hσ'), h2] at h5
    rw [e3, e1, (hL _).orderAt_map _ (hs hρ'), h4, h5,
      (hL _).orderAt_smul hu ((hL _).map_ne_zero _ (hs hσ)), (hL _).orderAt_map _ (hs hσ),
      Finsupp.add_apply, AddMonoidHom.add_apply]
    ring

theorem isGeneric (h : w.IsTwist w' D) (hw : w.IsGeneric) : w'.IsGeneric := fun α h0 ↦ by
  have := StatementNotions.isIntegral_of_curve X.hom
  obtain ⟨U, hU, σ, hσ, σ', hσ', h1, -⟩ := h
  refine hw α (eq_zero_of_app_eq_zero (hasFrames_canonicalBundle X.hom)
    (isTrivializingSection_sectionFrame w.torsor hσ α.1) ((h1 α).trans ?_))
  rw [h0]
  rfl

/-- **The zeros of the maps change by the divisor.** -/
theorem zeroOrder_add (h : w.IsTwist w' D) (hw : w.IsGeneric) (α : P.simpleRoots)
    (p : testScheme (.of k k) ⟶ X) :
    haveI := StatementNotions.isIntegral_of_curve X.hom
    haveI := StatementNotions.isLocallyNoetherian_of_curve X.hom
    (zeroOrder (w'.map α) (p.left (IsLocalRing.closedPoint k)) : ℤ) + D p α.1 =
      zeroOrder (w.map α) (p.left (IsLocalRing.closedPoint k)) := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  have hw' := h.isGeneric hw
  obtain ⟨U, hU, σ, hσ, σ', hσ', h1, h2⟩ := h
  have h3 := orderAt_app (hasLineFrames_associatedBundle w.torsor α.1)
    (hasLineFrames_canonicalBundle X.hom) (hw α) (isTrivializingSection_ne_zero
      (isTrivializingSection_sectionFrame w.torsor hσ α.1)) (p.left (IsLocalRing.closedPoint k))
  have h4 := orderAt_app (hasLineFrames_associatedBundle w'.torsor α.1)
    (hasLineFrames_canonicalBundle X.hom) (hw' α) (isTrivializingSection_ne_zero
      (isTrivializingSection_sectionFrame w'.torsor hσ' α.1)) (p.left (IsLocalRing.closedPoint k))
  rw [← h1, h3, h2] at h4
  linarith

/-- Zeros change in the support of the divisor only. -/
theorem isRegularAt (h : w.IsTwist w' D) {p : testScheme (.of k k) ⟶ X} (hp : D p = 0)
    (hw : w.IsRegularAt (p.left (IsLocalRing.closedPoint k))) :
    w'.IsRegularAt (p.left (IsLocalRing.closedPoint k)) := by
  refine ((h.isGeneric hw.isGeneric).isRegularAt_iff p).2 fun α ↦ ?_
  have h1 := h.zeroOrder_add hw.isGeneric α p
  rw [(hw.isGeneric.isRegularAt_iff p).1 hw, hp, AddMonoidHom.zero_apply] at h1
  omega

/-- Twists of a pair without zeros are antidominant. -/
theorem isDominant [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (h : w.IsTwist w' D) (hH : IsReductive k H) (hw : ∀ x, w.IsRegularAt x)
    (p : testScheme (.of k k) ⟶ X) : P.IsDominant (-D p) :=
  BorelTorus.isDominant_of_simpleRoots hH fun α hα ↦ by
    have hw' := (hw (p.left (IsLocalRing.closedPoint k))).isGeneric
    have h1 := h.zeroOrder_add hw' ⟨α, hα⟩ p
    rw [(hw'.isRegularAt_iff p).1 (hw _)] at h1
    dsimp only at h1
    rw [AddMonoidHom.neg_apply]
    omega

end IsTwist

end LanglandsStatement.CharacterPair
