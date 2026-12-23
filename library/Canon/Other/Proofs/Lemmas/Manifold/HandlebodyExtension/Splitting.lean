import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap

/-!
# Spaces split with corresponding disc systems are homeomorphic

If two spaces are each covered by two closed sides, and the surfaces where the sides meet are
homeomorphic so that curves along which either side can be cut into a ball correspond, the
homeomorphism extends over both sides and gives a homeomorphism of the spaces.

## Main results

* `exists_homeomorph_of_cuttingMap`.
-/

noncomputable section

open Set Function

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism of splitting surfaces carrying cut curves to cut curves on both sides extends
to a homeomorphism of the spaces which keeps the sides. -/
theorem exists_homeomorph_of_cuttingMap [T2Space X] [T2Space Y] [CompactSpace Y]
    {U V : Set X} {U' V' : Set Y} (hUcl : IsClosed U) (hVcl : IsClosed V) (huniv : U ∪ V = univ)
    (hUcl' : IsClosed U') (hVcl' : IsClosed V') (huniv' : U' ∪ V' = univ)
    {k l : ℕ} {a : Fin k → Set X} {b : Fin l → Set X} {a' : Fin k → Set Y} {b' : Fin l → Set Y}
    (PU : CuttingMap U (U ∩ V) a) (PV : CuttingMap V (U ∩ V) b)
    (PU' : CuttingMap U' (U' ∩ V') a') (PV' : CuttingMap V' (U' ∩ V') b') {f : Y → X}
    (hf : ContinuousOn f (U' ∩ V')) (hbij : BijOn f (U' ∩ V') (U ∩ V))
    (ha : ∀ i, f '' a' i = a i) (hb : ∀ i, f '' b' i = b i) :
    ∃ Ψ : Y ≃ₜ X, EqOn Ψ f (U' ∩ V') ∧ Ψ '' U' = U ∧ Ψ '' V' = V := by
  classical
  have hF := hUcl.inter hVcl
  have hF' := hUcl'.inter hVcl'
  obtain ⟨ΨU, hUc, hUb, hUe⟩ := PU.exists_extend PU' hF hF' hf hbij ha
  obtain ⟨ΨV, hVc, hVb, hVe⟩ := PV.exists_extend PV' hF hF' hf hbij hb
  set Ψ : Y → X := fun y => if y ∈ U' then ΨU y else ΨV y
  have hU : EqOn Ψ ΨU U' := fun y hy => if_pos hy
  have hV : EqOn Ψ ΨV V' := fun y hy => by
    by_cases hyU : y ∈ U'
    · rw [hU hyU, hUe ⟨hyU, hy⟩, hVe ⟨hyU, hy⟩]
    · exact if_neg hyU
  have hUb' : BijOn Ψ U' U := hUb.congr hU.symm
  have hVb' : BijOn Ψ V' V := hVb.congr hV.symm
  have hcont : Continuous Ψ := by
    rw [← continuousOn_univ, ← huniv']
    exact (hUc.congr hU).union_of_isClosed (hVc.congr hV) hUcl' hVcl'
  have hmem : ∀ y ∈ U', Ψ y ∈ V → y ∈ U' ∩ V' := fun y hy hyV => by
    obtain ⟨y₀, hy₀, e⟩ := hbij.surjOn ⟨hUb'.mapsTo hy, hyV⟩
    exact hUb'.injOn hy₀.1 hy ((hU hy₀.1).trans ((hUe hy₀).trans e)) ▸ hy₀
  have hcross : ∀ y ∈ U', ∀ z ∈ V', Ψ y = Ψ z → y = z := fun y hy z hz e =>
    hVb'.injOn (hmem y hy (e ▸ hVb'.mapsTo hz)).2 hz e
  have hinj : Injective Ψ := fun y z e => by
    rcases huniv'.ge (mem_univ y) with hy | hy <;>
      rcases huniv'.ge (mem_univ z) with hz | hz
    exacts [hUb'.injOn hy hz e, hcross y hy z hz e, (hcross z hz y hy e.symm).symm,
      hVb'.injOn hy hz e]
  have hsurj : Surjective Ψ := fun x =>
    (huniv.ge (mem_univ x)).elim (fun hx => (hUb'.surjOn hx).imp fun _ => And.right)
      fun hx => (hVb'.surjOn hx).imp fun _ => And.right
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩) hcont,
    fun y hy => (hU hy.1).trans (hUe hy), hUb'.image_eq, hVb'.image_eq⟩

end Canon
