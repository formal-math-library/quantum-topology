import Canon.Lemmas.TensorCat.FiniteCoend.Completion
import Canon.Lemmas.TensorCat.LegHopf
import Canon.Lemmas.TensorCat.TwoModularStructure
import Canon.Lyubashenko.MappingClassGroup.Statements
import Canon.Lyubashenko.Proofs.MappingClass.LegIntegral
import Canon.Lyubashenko.Proofs.MappingClass.Lifts
import Canon.Lyubashenko.Proofs.MappingClass.NestedHandles
import Canon.Lyubashenko.Proofs.MappingClass.PairingTwists
import Canon.Lyubashenko.Proofs.MappingClass.SurfaceAction

/-!
# Proof of Lyubashenko's projective representations of mapping class groups

The coend of a finite tensor category and its quotient in a 2-modular category are treated alike: a
quotient of the coend with legs, whose pairing is non-degenerate, is acted on by the mapping class
groups.

## Main results

* `Lyubashenko.projective_mapping_class_group_rep_proved`: the theorem.
-/

open scoped Manifold ContDiff MatrixGroups
open CategoryTheory MonoidalCategory

universe v w u

namespace Lyubashenko

open MappingClass TensorCat

/-- **The mapping class groups act on a quotient of the coend with non-degenerate pairing.** -/
private theorem exists_action {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RigidCategory C] (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (H : HasStrandTwists θ i) {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y) (hnd : IsNondegeneratePairing w)
    {m : F ⊗ F ⟶ F} (hm : IsLegMul i m) {ε : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X)
    {Δ : F ⟶ F ⊗ F} (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {γ : F ⟶ F}
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C)) {N : F ≅ F}
    (hN : ∀ X : C, i X ≫ N.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) {Λ : 𝟙_ C ⟶ F}
    (hΛ0 : Λ ≠ 0) (hΛ : IsTwoSidedIntegral m ε Λ) :
    ∃ S : F ≅ F,
      S.hom = (λ_ F).inv ≫ ((Λ ≫ Δ) ▷ F) ≫ (α_ F F F).hom ≫ (F ◁ w) ≫ (ρ_ F).hom ∧
      ∀ (g : ℕ) (hg : 1 ≤ g),
        let V := BraidRep.tensorPow F g ⟶ 𝟙_ C
        let op (M : F ≅ F) (j : Fin g) : LinearEquiv.ProjGenLinGroup k V :=
          QuotientGroup.mk (Linear.homCongr k (BraidRep.atFactor M g j) (Iso.refl (𝟙_ C)))
        FiniteDimensional k V ∧
        ∀ (Sf : Type) [TopologicalSpace Sf] [T2Space Sf]
          [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf] [IsManifold (𝓡 2) ∞ Sf]
          (Sg : Surface.ClosedOriented Sf g),
          ∃ (ρ : Surface.Mod Sg.orientation (∅ : Set Sf) →* LinearEquiv.ProjGenLinGroup k V)
            (a b : Fin g → Set Sf),
            (∀ j, Surface.CrossOnce (a j) (b j)) ∧
            (∀ j j', j ≠ j' →
              Disjoint (a j) (a j') ∧ Disjoint (a j) (b j') ∧ Disjoint (b j) (b j')) ∧
            (∀ j, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t) ∧
              ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t → ρ t = op N j) ∧
            (∀ j, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t) ∧
              ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t →
                ρ t = op (S ≪≫ N ≪≫ S.symm) j) ∧
            (g = 1 → ∃ ψ : SL(2, ℤ) ≃* Surface.Mod Sg.orientation (∅ : Set Sf),
              ρ (ψ ModularGroup.T) = op N ⟨0, hg⟩ ∧ ρ (ψ ModularGroup.S) = op S ⟨0, hg⟩) := by
  have hi := H.toIsLegFamily
  have hN' (X : C) : i X ≫ N.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := by
    rw [Iso.comp_inv_eq, Category.assoc, hN, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
    simp
  have hend (f : End (𝟙_ C)) : ∃ c : k, f = c • 𝟙 (𝟙_ C) := by
    obtain ⟨c, rfl⟩ := h1.2 f
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  obtain ⟨dp, hdp⟩ := hend (Λ ≫ N.hom ≫ ε)
  obtain ⟨dm, hdm⟩ := hend (Λ ≫ N.inv ≫ ε)
  have hp : dp ≠ 0 := fun h => hi.integral_comp_twist_ne_zero hθ hw hnd hγ hm he hN hΛ.2 hΛ0
    (by rw [hdp, h, zero_smul])
  have hq : dm ≠ 0 := fun h => hi.integral_comp_inv_twist_ne_zero hθ hw hnd hm he hN' hΛ.2 hΛ0
    (by rw [hdm, h, zero_smul])
  have hΛ' : IsTwoSidedIntegral m ε (dm⁻¹ • Λ) :=
    ⟨by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hΛ.1,
        Linear.comp_smul],
      by rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hΛ.2,
        Linear.comp_smul]⟩
  have hd' : (dm⁻¹ • Λ) ≫ N.inv ≫ ε = 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdm, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have hdp' : (dm⁻¹ • Λ) ≫ N.hom ≫ ε = (dm⁻¹ * dp) • 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdp, smul_smul]
  obtain ⟨M, hM, hSM, hMs, hMN⟩ := exists_loopIso H hθ hw hm hN hN' he hΛ' hd' k hΔ hγ hnd
    (mul_ne_zero (inv_ne_zero hq) hp) hdp'
  have hS := leftContract_eq k hnd hSM hMs
  let J : F ≅ F := N.symm ≪≫ M.symm ≪≫ N.symm
  let SL : F ≅ F :=
    ⟨dp • J.hom, dp⁻¹ • J.inv, by simp [smul_smul, hp], by simp [smul_smul, hp]⟩
  have hconj : SL ≪≫ N ≪≫ SL.symm = M := Iso.ext <| by
    have h : J.hom ≫ N.hom ≫ J.inv = M.hom := by
      rw [← reassoc_of% (show M.hom ≫ J.hom = J.hom ≫ N.hom from hMN), Iso.hom_inv_id,
        Category.comp_id]
    show (dp • J.hom) ≫ N.hom ≫ (dp⁻¹ • J.inv) = M.hom
    rw [Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hp,
      one_smul, h]
  refine ⟨SL, ?_, fun g hg => ⟨hfin _ _, fun Sf _ _ _ _ Sg => ?_⟩⟩
  · show dp • J.hom = _
    rw [Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul] at hS
    have h := congrArg (dm • ·) hS
    simp only [smul_smul, mul_inv_cancel₀ hq, one_smul, ← mul_assoc, one_mul] at h
    exact h.symm
  obtain ⟨T, hT, hTd⟩ :=
    exists_nestedHandles H hθ hN hN' hm he hΛ' hd' hM k hw hnd hΔ hγ hdp' hg
  obtain ⟨ρ, a, b, hcross, hdisj, ha, hb, hone⟩ := exists_surfaceAction Sg hg hT
  refine ⟨ρ, a, b, hcross, hdisj, fun j => ⟨(ha j).1, fun t ht => ?_⟩,
    fun j => ⟨(hb j).1, fun t ht => ?_⟩, fun hg1 => ?_⟩
  · rw [(ha j).2 t ht, (hTd j).1]
  · rw [(hb j).2 t ht, (hTd j).2, hconj]
  subst hg1
  obtain ⟨ψ, hψT, hψS⟩ := hone rfl
  obtain ⟨hd1, hb1⟩ := hTd ⟨0, hg⟩
  refine ⟨ψ, hψT.trans hd1, hψS.trans ?_⟩
  beta_reduce
  rw [hd1, hb1, ← projAction_unitOfIso, ← projAction_unitOfIso, ← projAction_unitOfIso,
    ← map_mul, ← map_mul, ← map_inv]
  refine projAction_congr k (a := dp⁻¹) ?_
  have h : (BraidRep.atFactor SL 1 ⟨0, hg⟩).hom = dp • (J.hom ▷ 𝟙_ C) :=
    MonoidalLinear.smul_whiskerRight _ _ _
  rw [show (unitOfIso (BraidRep.atFactor SL 1 ⟨0, hg⟩)).1.asHom = _ from h]
  refine Eq.trans ?_ (inv_smul_smul₀ hp _).symm
  show ((N.inv ▷ 𝟙_ C) ≫ (M.inv ▷ 𝟙_ C)) ≫ (N.inv ▷ 𝟙_ C) = J.hom ▷ 𝟙_ C
  simp [J]

-- the further imports would change two instance paths in the statement
attribute [local instance 5000] CategoryStruct.toQuiver ChainCompletePartialOrder.toPartialOrder
  HeytingAlgebra.toOrderBot in
/-- **Lyubashenko's projective representations of mapping class groups**, proved.

Route: the coend exists by `FurtherNotions.exists_isLeftCoendPairing`, is a Hopf algebra by
`IsLegFamily.exists_hopfObj` and has its integral by `IsLegFamily.exists_integral`;
`MappingClass.exists_loopIso` inverts `S` and makes `S⁻¹ T S` the loop `M`. For a 2-modular category
`IsTwoModular.exists_legs` gives the legs of `f`, and by `IsLegFamily.exists_structure` the
morphisms of the coend descend to it. That the operators satisfy the relations of the generators,
quoted by the source from an earlier paper, is `MappingClass.projHandles_isClosedHandleTwists`, with
`MappingClass.torus_relation` for a torus with one hole. Lickorish's generators are those of
`Canon.StandardSurface.closure_twists_stdCurve_eq_top` and Wajnryb's relations are complete by
`Surface.Wajnryb.isComplete_outerTwist`: both enter by `MappingClass.exists_hom_of_hasRelations`,
and the presentation of the torus by `MappingClass.exists_torusTwists`.
`MappingClass.exists_surfaceAction` carries them to every surface. Departures: the closed surface is
treated directly, with Wajnryb's relations for its chain of twists derived in the group, in place of
the surface with one boundary circle and of ribbon graphs; the twists of strands descend to `f`
through its pairing (`MappingClass.hasStrandTwists`); in genus one the relations are those of
`SL(2, ℤ)`. -/
theorem projective_mapping_class_group_rep_proved {k : Type v} [Field k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) :
    let I := 𝟙_ C
    let Acts (f : C) (m : f ⊗ f ⟶ f) (ε : f ⟶ I) (Δ : f ⟶ f ⊗ f) (w : f ⊗ f ⟶ I) (T : f ≅ f) :=
      (∃ _ : HopfObj f, MonObj.mul = m ∧ ComonObj.counit = ε ∧ ComonObj.comul = Δ) ∧
      (∃ Λ : I ⟶ f, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
      (∀ Λ Λ' : I ⟶ f, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
        TensorCat.IsTwoSidedIntegral m ε Λ' → ∃ c : k, Λ' = c • Λ) ∧
      ∀ Λ : I ⟶ f, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
        ∃ S : f ≅ f,
          S.hom = (λ_ f).inv ≫ ((Λ ≫ Δ) ▷ f) ≫ (α_ f f f).hom ≫ (f ◁ w) ≫ (ρ_ f).hom ∧
          ∀ (g : ℕ) (hg : 1 ≤ g),
            let V := BraidRep.tensorPow f g ⟶ I
            let op (M : f ≅ f) (j : Fin g) : LinearEquiv.ProjGenLinGroup k V :=
              QuotientGroup.mk (Linear.homCongr k (BraidRep.atFactor M g j) (Iso.refl I))
            FiniteDimensional k V ∧
            ∀ (Sf : Type) [TopologicalSpace Sf] [T2Space Sf]
              [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf] [IsManifold (𝓡 2) ∞ Sf]
              (Sg : Surface.ClosedOriented Sf g),
              ∃ (ρ : Surface.Mod Sg.orientation (∅ : Set Sf) →* LinearEquiv.ProjGenLinGroup k V)
                (a b : Fin g → Set Sf),
                (∀ j, Surface.CrossOnce (a j) (b j)) ∧
                (∀ j j', j ≠ j' →
                  Disjoint (a j) (a j') ∧ Disjoint (a j) (b j') ∧ Disjoint (b j) (b j')) ∧
                (∀ j, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t) ∧
                  ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t → ρ t = op T j) ∧
                (∀ j, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t) ∧
                  ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t →
                    ρ t = op (S ≪≫ T ≪≫ S.symm) j) ∧
                (g = 1 → ∃ ψ : SL(2, ℤ) ≃* Surface.Mod Sg.orientation (∅ : Set Sf),
                  ρ (ψ ModularGroup.T) = op T ⟨0, hg⟩ ∧ ρ (ψ ModularGroup.S) = op S ⟨0, hg⟩)
    (TensorCat.IsFiniteTensorCategory k C →
      (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I),
        TensorCat.IsLeftCoendPairing F i w) ∧
      ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I)
        (hF : TensorCat.IsDualCoend (𝟭 C) F i),
        TensorCat.IsLeftCoendPairing F i w → TensorCat.IsNondegeneratePairing w →
        ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ I) (Δ : F ⟶ F ⊗ F) (T : F ≅ F),
          TensorCat.IsDualCoendMul (𝟭 C) hF m ∧ TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
          TensorCat.IsCoendComul (𝟭 C) F i Δ ∧
          (∀ X : C, i X ≫ T.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
          Acts F m ε Δ w T) ∧
    ∀ {D : Type u} [Category.{w} D] [Abelian D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal]
      (F : D) (i : ∀ X : C, ι.obj (X ⊗ (ᘁX : C)) ⟶ F) (wF : F ⊗ F ⟶ 𝟙_ D) (f : C)
      (π : F ⟶ ι.obj f), TensorCat.IsTwoModular k ι θ F i wF π →
      let π₂ : F ⊗ F ⟶ ι.obj (f ⊗ f) := (π ⊗ₘ π) ≫ Functor.LaxMonoidal.μ ι f f
      ∃ (hF : TensorCat.IsDualCoend ι F i) (mF : F ⊗ F ⟶ F) (εF : F ⟶ 𝟙_ D) (ΔF : F ⟶ F ⊗ F)
        (m : f ⊗ f ⟶ f) (ε : f ⟶ I) (Δ : f ⟶ f ⊗ f) (w : f ⊗ f ⟶ I) (T : f ≅ f),
        TensorCat.IsDualCoendMul ι hF mF ∧ π₂ ≫ ι.map m = mF ≫ π ∧
        TensorCat.IsCoendCounit ι F i εF ∧ π ≫ ι.map ε = εF ≫ Functor.LaxMonoidal.ε ι ∧
        TensorCat.IsCoendComul ι F i ΔF ∧ π ≫ ι.map Δ = ΔF ≫ π₂ ∧
        π₂ ≫ ι.map w = wF ≫ Functor.LaxMonoidal.ε ι ∧
        (∀ X : C, i X ≫ π ≫ ι.map T.hom = ι.map ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X ≫ π) ∧
        Acts f m ε Δ w T := by
  intro I Acts
  have hacts (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {f : C}
      {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ f} (H : HasStrandTwists θ i) {w : f ⊗ f ⟶ 𝟙_ C}
      (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
      (hnd : IsNondegeneratePairing w) {m : f ⊗ f ⟶ f} (hm : IsLegMul i m) {ε : f ⟶ 𝟙_ C}
      (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Δ : f ⟶ f ⊗ f}
      (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {γ : f ⟶ f}
      (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C)) {T : f ≅ f}
      (hT : ∀ X : C, i X ≫ T.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) :
      Acts f m ε Δ w T := by
    have h := H.toIsLegFamily.exists_integral k hθ h1 hw hnd hm he hT
    obtain ⟨A, h₁, h₂, h₃, -⟩ := H.toIsLegFamily.exists_hopfObj hm he hΔ hγ
    exact ⟨⟨A, h₁, h₂, h₃⟩, h.1, h.2,
      fun _ hΛ0 hΛ => exists_action h1 hfin hθ H hw hnd hm he hΔ hγ hT hΛ0 hΛ⟩
  refine ⟨fun hC => ⟨FurtherNotions.exists_isLeftCoendPairing hC, fun F i w hF hw hnd => ?_⟩,
    fun {D} _ _ _ ι _ F i wF f π h => ?_⟩
  · have hfin (X Y : C) : Module.Finite k (X ⟶ Y) := by
      obtain ⟨a, ha⟩ := hC.2.abelian
      subst ha
      exact hC.2.finite_hom X Y
    obtain ⟨m, hm⟩ := hF.exists_isDualCoendMul
    obtain ⟨ε, hε⟩ := hF.exists_isCoendCounit
    obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
    obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
    obtain ⟨N, hN, -⟩ := hF.exists_twistAuto θ
    exact ⟨m, ε, Δ, N, hm, hε, ⟨hF, fun X => by simp [hΔ X]⟩, hN,
      hacts hfin (hasStrandTwists_of_isDualCoend hF θ) hw.2 hnd hm.isLegMul
        (fun X => by simpa using hε.2 X) hΔ hγ.2 hN⟩
  · obtain ⟨j, T, hj, hi, hker, hT⟩ := h.exists_legs (Iso.refl (ι.obj f))
    have hj' (X : C) : ι.map (j X) = i X ≫ π := by simpa using hj X
    obtain ⟨-, ⟨a, ha⟩, -, -, -, hfin, hnoeth, -⟩ := h.1
    have := hnoeth f
    subst ha
    obtain ⟨w, m, ε, Δ, γ, hw, hnd, hm, he, hΔ, hγ⟩ := hi.exists_structure hker
    obtain ⟨hF, mF, εF, ΔF, hmF, hmπ, hεF, hεπ, hΔF, hΔπ, hwπ⟩ :=
      h.exists_coend_structure hj' hm he hΔ hw
    refine ⟨hF, mF, εF, ΔF, m, ε, Δ, w, T, hmF, hmπ, hεF, hεπ, hΔF, hΔπ, hwπ, fun X => ?_,
      hacts hfin (hasStrandTwists k hfin hθ hi hw hΔ hT) hw hnd hm he hΔ hγ hT⟩
    rw [← Category.assoc, ← hj', ← ι.map_comp, hT, ι.map_comp, hj']

end Lyubashenko
