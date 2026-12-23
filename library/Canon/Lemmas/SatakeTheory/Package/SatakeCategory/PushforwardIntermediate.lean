import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.IntermediateUniqueness
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.PushforwardGenerated

/-!
# Intermediate extensions push forward along closed immersions

For a closed immersion `g : X → W` of smooth schemes Kashiwara's equivalence carries the
intermediate extension of the structure sheaf of a subvariety `Y` of `X` to that of its image.

## Main results

* `ClassicalLanglands.IsIntermediateExtensionOfStructure.pushforwardDModule`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite SatakePackage.SatakeTheory
  TopologicalSpace

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X W : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth W.hom] (g : X ⟶ W) [IsClosedImmersion g.left] {Y : Set X.left}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **The pushforward of an intermediate extension along a closed immersion** is the intermediate
extension of the image. -/
theorem IsIntermediateExtensionOfStructure.pushforwardDModule (hY : IsLocallyClosed Y)
    (h : IsIntermediateExtensionOfStructure X Y M) :
    IsIntermediateExtensionOfStructure W (g.left '' Y)
      ((ClassicalLanglands.pushforwardDModule g).obj M) := by
  obtain ⟨hhol, hzero, hfree, hchart⟩ := isIntermediateExtensionOfStructure_iff.1 h
  have hqc : isQuasicoherentDModule X M := isQuasicoherent_of_isHolonomic hhol
  have hclosed := top_le_coborderRange_of_isClosedImmersion g
  have hemb := g.left.isClosedEmbedding
  let B := (pushforwardModules g).obj ((transferBimoduleLeft g).sheafTensorOnSheaves.obj M)
  have hBqc : isQuasicoherentDModule W B :=
    isQuasicoherentDModule_pushforwardModules (hasTransferCharts g) hqc
  have hcl : closure (g.left '' Y) = g.left '' closure Y := hemb.closure_image_eq _
  have hbd : closure (closure (g.left '' Y) \ g.left '' Y) =
      g.left '' closure (closure Y \ Y) := by
    rw [hcl, ← Set.image_sdiff hemb.injective, hemb.closure_image_eq]
  refine isIntermediateExtensionOfStructure_iff.2 ⟨?_, ?_, fun N hN hN0 => ?_, ?_⟩
  · exact (isHolonomicDModule_iff_of_isGeneratedAlong g hclosed hBqc hqc
      (fun U hU => subsingleton_pushforward_of_preimage_eq_bot g (operatorsToPushforward g) _ hU)
      fun U hU hV r d c hc => isGeneratedAlong_pushforwardModules g M hU hV
        (le_top.trans hclosed) c hc).2 hhol
  · exact (isZeroOn_pushforwardDModule_iff g M).2 fun V hV =>
      hzero V fun x hx hx' => hV hx (hcl.ge ⟨x, hx', rfl⟩)
  · have hran : IsZeroOn N ⟨(Set.range g.left)ᶜ, hemb.isClosed_range.isOpen_compl⟩ :=
      fun V hV => hN0 V fun y hy hy' => hV hy (Set.image_subset_range _ _ (hbd.le hy'))
    obtain ⟨N₀, hN₀, ⟨e⟩⟩ := exists_iso_pushforwardDModule_of_isZeroOn g hN hran
    have h0 : IsZeroOn ((ClassicalLanglands.pushforwardDModule g).obj N₀)
        ⟨(closure (closure (g.left '' Y) \ g.left '' Y))ᶜ, isClosed_closure.isOpen_compl⟩ :=
      fun V hV => subsingleton_of_forall_eq (0 : DSections _ V) fun s => by
        have hs : e.hom.val.app (op V) s = 0 := @Subsingleton.elim _ (hN0 V hV) _ _
        exact congr(($(e.hom_inv_id)).val.app (op V) s).symm.trans
          ((congrArg (e.inv.val.app (op V)) hs).trans (map_zero _))
    have hN₀0 : IsZeroOn N₀ ⟨(closure (closure Y \ Y))ᶜ, isClosed_closure.isOpen_compl⟩ :=
      fun V hV => (isZeroOn_pushforwardDModule_iff g N₀).1 h0 V fun x hx hx' => hV hx <| by
        obtain ⟨x', hx'', hxx⟩ := hbd.le hx'
        exact hemb.injective hxx ▸ hx''
    refine ⟨fun φ => ?_, fun φ => ?_⟩
    · obtain ⟨a, ha⟩ := (bijective_map_pushforwardDModule g N₀ M).2 (e.hom ≫ φ)
      rw [(hfree N₀ hN₀ hN₀0).1 a, Functor.map_zero] at ha
      exact (cancel_epi e.hom).1 (ha.symm.trans (Limits.comp_zero).symm)
    · obtain ⟨a, ha⟩ := (bijective_map_pushforwardDModule g M N₀).2 (φ ≫ e.inv)
      rw [(hfree N₀ hN₀ hN₀0).2 a, Functor.map_zero] at ha
      exact (cancel_mono e.inv).1 (ha.symm.trans (Limits.zero_comp).symm)
  obtain ⟨Z, f, hZ, hf, rfl⟩ := exists_smooth_immersion_of_charts hY fun x hx => by
    obtain ⟨V, hV, n, c, S, hxV, hS, -⟩ := hchart x hx
    exact ⟨V, hV, n, c, S, hxV, hS⟩
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  obtain ⟨V₀, hzV₀, hV₀, ⟨φ⟩⟩ :=
    exists_iso_over_pushforward f h (subset_coborder ⟨z, rfl⟩ : f.left z ∈ f.left.coborderRange)
  obtain ⟨O, hO, hOV⟩ := hemb.isInducing.isOpen_iff.1 V₀.isOpen
  have : IsImmersion (f ≫ g).left := inferInstanceAs (IsImmersion (f.left ≫ g.left))
  obtain ⟨U, hU, r, d, c, J, hxU, hUO, hUb, hker, hJ⟩ :=
    exists_flag_chart f g (O := ⟨O, hO⟩) z (show f.left z ∈ g.left ⁻¹' O from hOV.symm ▸ hzV₀)
  have hA := isAffineOpen_preimage_of_le_coborderRange g hU (le_top.trans hclosed)
  have hV := isAffineOpen_preimage_of_le_coborderRange (f ≫ g) hU hUb
  have hAV : g.left ⁻¹ᵁ U ≤ V₀ := fun x hx => hOV.le (hUO hx)
  let B₀ := (pushforwardModules f).obj
    ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))
  let e : sectionsModule X B₀ (g.left ⁻¹ᵁ U) ≃ₗ[differentialOperatorsOn X (g.left ⁻¹ᵁ U)]
      sectionsModule X M (g.left ⁻¹ᵁ U) :=
    { toFun := SheafOfModules.overApp φ.inv hAV
      map_add' := SheafOfModules.overApp_add φ.inv hAV
      map_smul' := SheafOfModules.overApp_smul φ.inv hAV
      invFun := SheafOfModules.overApp φ.hom hAV
      left_inv := fun x => congr(($(φ.inv_hom_id)).val.app (op (Over.mk (homOfLE hAV))) x)
      right_inv := fun x => congr(($(φ.hom_inv_id)).val.app (op (Over.mk (homOfLE hAV))) x) }
  have hgen := isGeneratedAlong_comp f g (B := B) (L := structureModule Z) hU hA hV c J hker hJ
    (fun r' d' c' hc' => isGeneratedAlong_pushforwardModules g M hU hA (le_top.trans hclosed)
      c' hc')
    fun r' d' c' hc' => (isGeneratedAlong_pushforwardModules f (structureModule Z) hA hV
      (hAV.trans hV₀) c' hc').of_linearEquiv e
  have hπ := surjective_preimageSections (f ≫ g) hU hUb
  refine ⟨U, hU, r + d, c.reindex finSumFinEquiv, Set.range (Fin.natAdd r), hxU, fun y hy => ?_,
    nonempty_deltaEquiv_of_isGeneratedAlong (f ≫ g) hU hV hπ c hker hgen⟩
  rw [← Set.range_comp, Set.forall_mem_range]
  refine (mem_range_iff_forall_notMem_basicOpen (f ≫ g) hU hV hπ c hker hy).trans ?_
  simp

end SatakePackage.ClassicalLanglands

end
