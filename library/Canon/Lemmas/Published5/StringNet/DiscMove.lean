import Canon.Lemmas.BordismPresentation.StringNet.Invariance.DiscIsotopy
import Canon.Lemmas.Published5.StringNet.Class

/-!
# Moves of a disc keep the class of a graph

A graph with a boundary value that is moved by an isotopy of a disc in the interior of the surface
keeps its class.

## Main results

* `Published5.StringNet.exists_inner_value`: a value in a disc just inside a given one.
* `Published5.StringNet.SpaceWithLegs.mk_eq_of_hasValue`: two graphs with one value in a disc.
* `Published5.StringNet.exists_mk_eq_of_discMap`: moves of a disc keep the class.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

/-- A square as an affine image of the unit square. -/
theorem exists_affineEquiv_box (c : ℂ) {r : ℝ} (hr : 0 < r) : ∃ B : ℂ ≃ᵃ[ℝ] ℂ,
    0 < LinearMap.det (B.linear : ℂ →ₗ[ℝ] ℂ) ∧ B '' unitSquare = centredBox c r := by
  let A : ℂ →ᵃ[ℝ] ℂ :=
    ((2 * r) • LinearMap.id).toAffineMap + AffineMap.const ℝ ℂ (c - (2 * r) • squareCentre)
  obtain ⟨B, hB, hdet⟩ := exists_affineEquiv A (by simp [A]; positivity)
  have hBA : ∀ z, B z = ⟨c.re + 2 * r * (z.re - 1 / 2), c.im + 2 * r * (z.im - 1 / 2)⟩ := fun z =>
    (DFunLike.congr_fun hB z).trans (Complex.ext (by simp [A]; ring) (by simp [A]; ring))
  refine ⟨B, hdet, Subset.antisymm ?_ fun z hz => ⟨B.symm z, ?_, B.apply_symm_apply z⟩⟩
  · rintro _ ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [hBA]
    exact ⟨⟨by simp only; nlinarith, by simp only; nlinarith⟩, by simp only; nlinarith,
      by simp only; nlinarith⟩
  · have e := hBA (B.symm z)
    rw [B.apply_symm_apply] at e
    rw [e] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    simp only at h1 h2 h3 h4
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- **A value in a disc just inside a given one.** -/
theorem exists_inner_value (hd : IsEmbeddedDisc σ U h) (G : ColouredGraph C σ U') {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ openUnitSquare) :
    ∃ B : ℂ ≃ᵃ[ℝ] ℂ, 0 < LinearMap.det (B.linear : ℂ →ₗ[ℝ] ℂ) ∧ B '' unitSquare ⊆ openUnitSquare ∧
      K ⊆ B '' openUnitSquare ∧ ∃ L y, HasValue G.toGraphData (h ∘ B) unitSquare L y := by
  have := σ.t2Space
  obtain ⟨η, hη, hKη⟩ := hK.exists_forall_le' (f := rimDist)
    isTameFun_rimDist.continuous.continuousOn
    (a := 0) fun x hx => rimDist_pos_iff.2 (hKU hx)
  set δ := min η (1 / 2) / 4 with hδ
  have h0 : 0 < δ := by positivity
  have h1 : δ ≤ 1 / 8 := by linarith [min_le_right η (1 / 2)]
  have h2 : 4 * δ ≤ η := by linarith [min_le_left η (1 / 2)]
  have hbox : centredBox squareCentre (1 / 2 - 2 * δ + δ) ⊆ openUnitSquare := fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    simp only at a1 a2 a3 a4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨c, hre, him, htr⟩ := exists_isTransverse_box (fun _ : Unit => G) hd (m := squareCentre)
    (s := 1 / 2 - 2 * δ) (δ := δ) (by linarith) h0 hbox
  have hc : centredBox c (1 / 2 - 2 * δ) ⊆ openUnitSquare :=
    (centredBox_subset (by linarith) (by linarith)).trans hbox
  obtain ⟨B, hB, hBc⟩ := exists_affineEquiv_box c (r := 1 / 2 - 2 * δ) (by linarith)
  obtain ⟨L, y, hy⟩ := exists_hasValue G hd (isPiece_centredBox (hc.trans openUnitSquare_subset))
    (htr ())
  rw [← hBc] at hy
  refine ⟨B, hB, hBc ▸ hc, fun z hz => ?_, _, _, hasValue_of_image_affine B hB hy⟩
  rw [← interior_unitSquare, ← (affineEquiv_frontier B unitSquare).2, hBc]
  obtain ⟨r1, r2, r3, r4⟩ := rimDist_le_of_pos (hKU hz)
  have r0 := hKη z hz
  refine centredBox_subset_interior (m := squareCentre) (r := 1 / 2 - 4 * δ) (by linarith)
    (by linarith) ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith

/-- A move of the plane in affine coordinates of a larger square. -/
theorem isSquareChange_conj {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) (B : ℂ ≃ᵃ[ℝ] ℂ)
    (hB : ∀ x ∉ B '' openUnitSquare, F x = x) : IsSquareChange (B.symm ∘ F ∘ B) := by
  have hi : Function.Injective (B.symm ∘ F ∘ B) :=
    B.symm.injective.comp (F.injective.comp B.injective)
  have hfix : ∀ z ∉ openUnitSquare, (B.symm ∘ F ∘ B) z = z := fun z hz => by
    rw [Function.comp_apply, Function.comp_apply, hB _ fun ⟨w, hw, e⟩ => hz (B.injective e ▸ hw),
      B.symm_apply_apply]
  have himage : ∀ Q : Set ℂ, openUnitSquare ⊆ Q → (B.symm ∘ F ∘ B) '' Q = Q := fun Q hQ => by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (mem_iff_of_fix hi hfix hQ z).2 hz)
      fun z hz => ⟨B.symm (F.symm (B z)), (mem_iff_of_fix hi hfix hQ _).1 ?_, ?_⟩ <;>
    simp [hz]
  refine ⟨(B.symm : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional.comp
    (F.continuous.comp (B : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional), hi, fun w => ?_,
    himage _ openUnitSquare_subset, himage _ Subset.rfl⟩
  classical
  obtain ⟨A, hA, hs⟩ := hF.selection
  refine ⟨univ, Filter.univ_mem, A.image fun a => (B.symm : ℂ →ᵃ[ℝ] ℂ).comp (a.comp B),
    fun b hb => ?_, fun z _ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simpa using (LinearMap.det_conj a.linear B.linear.symm).trans_gt (hA a ha)
  · obtain ⟨a, ha, e⟩ := hs (B z)
    exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg B.symm e⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {L : LegFamily C U}

/-- Two graphs that agree outside a disc and have one value in it have the same class. -/
theorem SpaceWithLegs.mk_eq_of_hasValue (hd : IsEmbeddedDisc σ U h) {G G' : GraphWithLegs σ U L}
    {M : List (Leg C)} {y : 𝟙_ C ⟶ legsObj M} (hy : HasValue G.toGraphData h unitSquare M y)
    (hy' : HasValue G'.toGraphData h unitSquare M y)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' := by
  have key := SpaceWithLegs.sum_smul_mk k (x := ![1, -1]) (G := ![G, G']) (y := ![y, y]) hd
    (fun i => by fin_cases i <;> assumption)
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [agreeOutside_self _ _, ha, ⟨ha.2, ha.1⟩, agreeOutside_self _ _])
    (by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using key

/-- **A move of a disc in the interior keeps the class.** -/
theorem exists_mk_eq_of_discMap (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ U h)
    {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ openUnitSquare)
    (hfix : ∀ x ∉ K, F x = x) (G : GraphWithLegs σ U L) :
    ∃ G' : GraphWithLegs σ U L, G'.toGraphData = mapData (discMap h F) G.toGraphData ∧
      SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' := by
  have := σ.t2Space
  obtain ⟨B, hB, hBU, hKB, M, y, hy⟩ := exists_inner_value hd G.toColouredGraph hK hKU
  have hdB := isEmbeddedDisc_comp_affineEquiv hd B hB hBU
  obtain ⟨φ, hφ, hφe⟩ := exists_surfaceAut_discMap (hd.mono (subset_univ _)) hF
  have hBfix : ∀ x ∉ B '' openUnitSquare, F x = x := fun x hx => hfix x fun h => hx (hKB h)
  have hside : ∀ z ∈ frontier unitSquare, (B.symm ∘ F ∘ B) z = z := fun z hz => by
    rw [Function.comp_apply, Function.comp_apply, hBfix _ fun ⟨w, hw, e⟩ =>
      (frontier_unitSquare_subset hz).2 (B.injective e ▸ hw), B.symm_apply_apply]
  have hout : ∀ x ∉ (h ∘ B) '' openUnitSquare, φ x = x := fun x hx => by
    rw [hφe]
    by_cases hxh : x ∈ h '' unitSquare
    · obtain ⟨z, hz, rfl⟩ := hxh
      rw [discMap_apply hd _ hz, hBfix z fun ⟨w, hw, e⟩ => hx ⟨w, hw, congrArg h e⟩]
    · exact discMap_of_notMem hxh
  have hsq : (h ∘ B) '' openUnitSquare ⊆ (h ∘ B) '' unitSquare := image_mono openUnitSquare_subset
  have hc := isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hdB)
  have hag : G.AgreeOutside (mapData φ G.toGraphData) ((h ∘ B) '' unitSquare) :=
    agreeOutside_mapData G.toColouredGraph hc.isClosed (fun x hx => hout x fun h => hx (hsq h))
      (mem_iff_of_fix φ.injective hout hsq)
  have hagree : ∃ K ⊆ U, IsCompact K ∧
      (mapData φ G.toGraphData).AgreeOutside (strands L.1) K := by
    obtain ⟨K', hK', hc', ha⟩ := G.agree
    exact ⟨(h ∘ B) '' unitSquare ∪ K', union_subset hdB.mapsTo.image_subset hK', hc.union hc',
      AgreeOutside.trans (agreeOutside_mono subset_union_left ⟨hag.2, hag.1⟩)
        (agreeOutside_mono subset_union_right ha)⟩
  let G' : GraphWithLegs σ U L :=
    { mapGraph hφ (mapsTo_univ _ _) G.toColouredGraph with agree := hagree }
  refine ⟨G', hφe ▸ rfl, SpaceWithLegs.mk_eq_of_hasValue hdB hy (hasValue_mapData_of_squareChange hC
    G.toColouredGraph (hdB.mono (subset_univ _)) (isSquareChange_conj hF B hBfix) hside φ.injective
    (fun z hz => ?_) G'.toColouredGraph rfl hy) hag⟩
  rw [hφe, Function.comp_apply, discMap_apply hd _ (openUnitSquare_subset (hBU ⟨z, hz, rfl⟩))]
  simp

end Published5.StringNet
