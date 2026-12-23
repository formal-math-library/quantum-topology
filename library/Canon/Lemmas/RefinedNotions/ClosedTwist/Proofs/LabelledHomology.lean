/-
Maps of hat homology that are injective on one label.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact.Basic
import Canon.Lemmas.RefinedNotions.ClosedTwist.LabelledSequences
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SpinChains

/-!
# Exact sequences of hat complexes with labels

Two maps of hat complexes whose differentials keep labels are exact in the middle.  Then the second
map is injective on the homology of a label if the labels that the first map joins to it have no
homology.

## Main result

* `RefinedNotions.ClosedTwist.injective_of_exact_of_labels`: the statement.
-/

open Set Function HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.FlavourLevels FloerAnalysis.TwoHandle FurtherProofs.ContactClass
open scoped Polynomial

namespace RefinedNotions.ClosedTwist

variable {G G' G'' ι ι' ι'' : Type*} {σ : G → ι} {σ' : G' → ι'} {σ'' : G'' → ι''}
  {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {c'' : G'' → G'' → ℤ → ZMod 2}
  {d : (G →₀ ZMod 2) →ₗ[ZMod 2] G →₀ ZMod 2} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] G' →₀ ZMod 2}
  {d'' : (G'' →₀ ZMod 2) →ₗ[ZMod 2] G'' →₀ ZMod 2} {φ : (G →₀ ZMod 2) →ₗ[ZMod 2] G' →₀ ZMod 2}
  {ψ : (G' →₀ ZMod 2) →ₗ[ZMod 2] G'' →₀ ZMod 2}

/-- A chain on the generators of one label, on the level of the hat flavour. -/
theorem labelInclusion_hatLevelEquiv (i : ι) (v : (σ ⁻¹' {i} : Set G) →₀ ZMod 2) :
    labelInclusion σ i (hatLevelEquiv (ZMod 2) (Equiv.refl _) v) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val v := by
  refine (hatLevelEquiv (ZMod 2) (Equiv.refl G)).injective ?_
  rw [hatLevelEquiv_labelInclusion]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    simp only [hatLevelEquiv, Finsupp.domLCongr_single, ofBlock, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rfl

variable [Finite G] [Finite G'] [Finite G'']

/-- **Exact sequences of hat complexes** whose differentials keep labels: the second map is
injective on the homology of a label if the labels of the first complex that are joined to it have
no homology. -/
theorem injective_of_exact_of_labels (D : IsLabelledDifferential c σ d)
    (D' : IsLabelledDifferential c' σ' d') (D'' : IsLabelledDifferential c'' σ'' d'')
    (hφ : φ ∘ₗ d = d' ∘ₗ φ)
    (hex : ∀ u, d' u = 0 → (∃ v, d'' v = ψ u) → ∃ r w, d r = 0 ∧ u = φ r + d' w) {s : ι'}
    (h0 : ∀ x y, φ (Finsupp.single x 1) y ≠ 0 → σ' y = s → Subsingleton (blockHomology c σ (σ x)))
    {S : Set G'} (hS : σ' ⁻¹' {s} = S) {F : S → ↥(univ : Set G'') → ℤ → ZMod 2}
    (hF : ∀ x y n, n < 0 → F x y n = 0)
    (hF0 : ∀ x y, ψ (Finsupp.single x.1 1) y.1 = F x y 0)
    {μ : levelHomology (restrictCoeff c' S S) Flavour.hat.levels →ₗ[(ZMod 2)[X]]
      levelHomology (restrictCoeff c'' univ univ) Flavour.hat.levels}
    (hμ : InducesOnHomology (levelMap F Flavour.hat.levels) μ) : Injective μ := by
  classical
  subst hS
  refine (injective_iff_map_eq_zero μ).2 fun a ha ↦ ?_
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (D'.commute s) a
  obtain ⟨hw, e⟩ := hμ.2.2 v ((mem_stableCycles (D'.commute s)).2 hv)
  have hc := (commute_hat_plus (c := restrictCoeff c'' univ univ)
    fun x y ↦ D''.neg x.1 y.1).1
  obtain ⟨t, ht⟩ := (cycleClass_eq_zero hc (hv := (mem_stableCycles hc).1 hw)).1 (e.symm.trans ha)
  -- the value of the map at the chain on the label
  obtain ⟨u, rfl⟩ := (hatLevelEquiv (ZMod 2) (Equiv.refl _)).surjective v
  obtain ⟨t, rfl⟩ := (hatLevelEquiv (ZMod 2) (Equiv.Set.univ G'')).surjective t
  have h1 := levelMap_hatLevelEquiv hF (Equiv.refl _) (Equiv.Set.univ G'')
    (f := ψ ∘ₗ Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val) (fun x y ↦ by
      rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact hF0 x y) u
  have h2 := levelMap_hatLevelEquiv (c := restrictCoeff c'' univ univ)
    (fun x y ↦ D''.neg x.1 y.1) (Equiv.Set.univ G'') (Equiv.Set.univ G'') (f := d'')
    (fun x y ↦ D''.entries x.1 y.1) t
  have h3 : d'' t = ψ (Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val u) :=
    (hatLevelEquiv (ZMod 2) (Equiv.Set.univ G'')).injective (h2.symm.trans (ht.trans h1))
  -- the chain is a boundary of the label
  have hu := labelInclusion_hatLevelEquiv (σ := σ') s u
  rw [← hu] at h3
  obtain ⟨w, -, hw⟩ := exists_of_exact_of_labels hφ hex
    (fun x y h ↦ D.label x y 0 ((D.entries x y).symm.trans_ne h))
    (fun x y h ↦ D'.label x y 0 ((D'.entries x y).symm.trans_ne h))
    (fun x y h hy r hr hr' ↦ by
      obtain ⟨r', -, e⟩ := exists_eq_of_subsingleton_blockHomology D (h0 x y h hy)
        (fun z hz ↦ Finsupp.notMem_support_iff.1 fun hz' ↦ hz (hr' z hz')) hr
      exact ⟨r', e⟩) (s := s)
    (fun y hy ↦ by
      rw [hu] at hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
      exact x.2) ((D'.comm_inclusion s _).trans (by rw [hv, map_zero])) ⟨t, h3⟩
  exact (cycleClass_eq_zero _).2 ⟨labelProjection σ' s w, by
    rw [← D'.comm_projection, hw, labelProjection_labelInclusion]⟩

end RefinedNotions.ClosedTwist
