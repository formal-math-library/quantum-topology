/-
Data of analytic choices over surfaces with carried families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedRules
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CopiedTriangles

/-!
# Data for carried circles

A diffeomorphism carries the families of circles of one multi-diagram to those of another one, and
lies under a biholomorphism of marked surfaces.  Then data over the second surface give data over
the first one, for which the carried paths and families of almost complex structures are regular.

## Main results

* `RefinedNotions.SignedNaturality.exists_markedMultiData_of_carried`: the data.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {M M' : MultiDiagram N}
  {Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M'.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Data of the second multi-diagram are data of the first one, over the second surface. -/
theorem exists_data_self (h : IsCarriedMulti M M' id Φ)
    (hΦ : IsOrientationPreservingOn Φ univ) (Δ' : MultiAnalyticData M') :
    ∃ (Δ : MultiAnalyticData M) (u : M'.PathOn → MarkedPath (M := M) ⟨M'.Surface, Φ, hΦ⟩)
      (v : M'.FamilyOn → (markedMulti M ⟨M'.Surface, Φ, hΦ⟩).FamilyOn),
      (∀ P, IntertwinesPaths (id : M'.Surface → M'.Surface) (u P) P) ∧
      (∀ K z, IntertwinesPaths (id : M'.Surface → M'.Surface) (fun _ => v K z) fun _ => K z) ∧
      (∀ {i j hij P}, Δ'.IsRegularPath 3 i j hij P →
        (markedMultiData ⟨M'.Surface, Φ, hΦ⟩ Δ).IsRegularPath 3 i j hij (u P)) ∧
      ∀ {i j l J K}, Δ'.IsRegularFamily 3 J i j l K →
        (markedMultiData ⟨M'.Surface, Φ, hΦ⟩ Δ).IsRegularFamily 3 (fun a b => u (J a b)) i j l
          (v K) := by
  have hd := h.d_eq
  obtain ⟨two, g, k, d, hdk, hd', S₁, hS₁, curve, w, hemb, hdisj, htr, htri, hw, hw', hcomp⟩ := M'
  obtain rfl : d = M.d := hd
  obtain rfl : g = M.genus := h.genus
  obtain rfl : k = M.k := h.one'.trans h.one.symm
  change M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁ at Φ
  obtain rfl : w = Φ ∘ M.w := funext fun m => (h.w m m).symm
  let M' : MultiDiagram N := ⟨two, M.genus, M.k, M.d, hdk, hd', S₁, hS₁, curve, Φ ∘ M.w, hemb,
    hdisj, htr, htri, hw, hw', hcomp⟩
  let Z : MarkedSurface M.Surface := ⟨S₁, Φ, hΦ⟩
  have hc : AreFamilies (M'.pair _ _ (zero_ne_one_index M')) (markedMulti M Z).curve :=
    ⟨M.two_le, fun i => ⟨(markedMulti M Z).curve_isSmoothEmbedding i,
      (markedMulti M Z).curve_disjoint i, fun m => (markedMulti M Z).w_notMem m i,
      (markedMulti M Z).component i⟩, (markedMulti M Z).transverse,
      fun _ _ _ => circleSet_inter_eq_empty (markedMulti M Z)⟩
  have hperm : ∀ i, ∃ π : Equiv.Perm (Fin M.d), ∀ k,
      range ((markedMulti M Z).curve i k) = range (M'.curve i (π k)) := fun i =>
    IsConjugateDiagram.exists_equiv_of_range_eq (M'.curve_disjoint i)
      ((markedMulti M Z).curve_disjoint i) (fun _ => range_nonempty _) (fun _ => range_nonempty _)
      (h.curve i)
  choose π hπ using hperm
  obtain ⟨Δ, hΔ⟩ := exists_markedMultiData_eq Z (hc.reorderedData surjective_id hπ Δ')
  refine ⟨Δ, id, id, fun P => intertwinesPaths_castPath_self rfl P,
    fun K z => intertwinesPaths_castPath_self rfl fun _ => K z, fun {i j hij P} hP => ?_,
    fun {i j l J K} hK => ?_⟩
  · rw [hΔ]
    exact hc.isRegularPath_reorderedData surjective_id hπ hP
  · rw [hΔ]
    exact hc.isRegularFamily_reorderedData surjective_id hπ hK

variable {Z : MarkedSurface M.Surface} {Z' : MarkedSurface M'.Surface}
  {κ : Z.Carrier ≃ₜ Z'.Carrier}

/-- **Data over carried surfaces.**  Paths and families of paths over the first surface are regular
if a biholomorphism carries them to regular ones over the second surface. -/
theorem exists_markedMultiData_of_carried (h : IsCarriedMulti M M' id Φ)
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Z.map p) = Z'.map (Φ p)) (hΦ : IsOrientationPreservingOn Φ univ)
    (Δ' : MultiAnalyticData M') :
    ∃ Δ : MultiAnalyticData M,
      (∀ {i j hij} {P : MarkedPath Z} {P' : MarkedPath Z'}, IntertwinesPaths κ P P' →
        (markedMultiData Z' Δ').IsRegularPath 3 i j hij P' →
          (markedMultiData Z Δ).IsRegularPath 3 i j hij P) ∧
      ∀ {i j l} {J : Fin N → Fin N → MarkedPath Z} {J' : Fin N → Fin N → MarkedPath Z'} {K'},
        i ≠ j → j ≠ l → i ≠ l → IntertwinesPaths κ (J i j) (J' i j) →
        IntertwinesPaths κ (J j l) (J' j l) → IntertwinesPaths κ (J i l) (J' i l) →
        (markedMultiData Z' Δ').IsRegularFamily 3 J' i j l K' →
          ∃ K, (markedMultiData Z Δ).IsRegularFamily 3 J i j l K ∧
            ∀ z, IntertwinesPaths κ (fun _ => K z) fun _ => K' z := by
  let Y : MarkedSurface M.Surface := markedThrough ⟨M'.Surface, Φ, hΦ⟩ Z'
  obtain ⟨Δ, u, v, hu, hv, hP, hK⟩ := exists_data_self (h.marked Z')
    Y.isOrientationPreservingOn (markedMultiData Z' Δ')
  have e₁ := exists_diffeomorph_carries_of_mdifferentiable (h := Homeomorph.refl Z'.Carrier)
    mdifferentiable_id mdifferentiable_id h.d_eq
  have hcopy : ∀ {P : MarkedPath Z} {P' : MarkedPath Z'} {Q : MarkedPath Y},
      IntertwinesPaths κ P P' → IntertwinesPaths (S := Y.Carrier) (S' := Z'.Carrier) id Q P' →
        IsCopy Q P := fun {P P' Q} hPP hQ =>
    IsCopy.of_intertwinesPaths (Z := Y) (Z' := Z) (κ := κ.symm) ⟨hκ.2, hκ.1⟩
      (fun p => κ.symm_apply_eq.2 (hm p).symm) (IntertwinesPaths.comp (S := Y.Carrier)
        (S' := Z'.Carrier) (S'' := Z.Carrier) hQ (IntertwinesPaths.symm hPP
        (exists_diffeomorph_carries_of_mdifferentiable hκ.1 hκ.2 h.d_eq)) e₁
          (exists_diffeomorph_carries_of_mdifferentiable hκ.2 hκ.1 h.d_eq.symm))
  refine ⟨Δ, fun {i j hij P P'} hPP hP' => (hcopy hPP (hu P')).isRegularPath (hP hP'),
    fun {i j l J J' K'} hij hjl hil h₀ h₁ h₂ hK' => ?_⟩
  obtain ⟨K, hK, hKK, -⟩ := exists_isRegularFamily_of_isCopy (L := fun a b => u (J' a b))
    (L' := J) h.one hij hjl hil (hcopy h₀ (hu (J' i j))) (hcopy h₁ (hu (J' j l)))
    (hcopy h₂ (hu (J' i l))) (hK hK') ⟨0, h.one ▸ one_pos⟩
  refine ⟨K, hK, fun z => ?_⟩
  have e : ⇑κ = id ∘ (copyMap Y Z).symm := funext fun q => by
    obtain ⟨p, rfl⟩ := Z.map.surjective q
    exact (hm p).trans ((copyMap Y Z).symm_apply_eq.2 (copyMap_map p).symm).symm
  rw [e]
  have hz := (hKK z).holomorphic
  exact ((hKK z).intertwinesPaths.symm (exists_diffeomorph_carries_of_mdifferentiable hz.1 hz.2
    rfl)).comp (hv _ z) (exists_diffeomorph_carries_of_mdifferentiable hz.2 hz.1 rfl) e₁

end RefinedNotions.SignedNaturality
