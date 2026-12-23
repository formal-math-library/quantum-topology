/-
Flat limits from kinds of flat parts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ChartLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BlockVanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumBlocks
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatParts

/-!
# Flat limits from the kinds of the flat parts

If near a configuration at the seam every factor tends to a sum of flat families, each of which
is a base part or an odd pair part at every point of the stratum, and every block has few loops,
the configuration has flat limits with zero integral over the relative coordinates: the products
of the parts are integrable for almost every point of the stratum, and block by block they vanish.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_flat_of_parts`
-/

open MeasureTheory Module Filter Set Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q : Type*} [Fintype V]
  {l : Coord (n + 2) →L[ℝ] ℝ} {e : Coord (n + 2)}

/-- **Flat limits from the kinds of the parts.** -/
theorem exists_flat_of_parts (he : l e = 1) (cls : V → Q) {z : (V → Coord (n + 2)) × E}
    (hz : (seamSet l z).Nonempty) {N' : ℕ} (b : Basis (Fin N') ℝ ((V → Coord (n + 2)) × E))
    {ι : Type} {L : List ι} (hL : L.Nodup) {q : ι → ℕ} (ends : ι → V × V)
    {η : ∀ i, ℝ → (V → Coord (n + 2)) × E →
      (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}
    {J K : Type} [Fintype J] [Fintype K] {H : J → (V → Coord (n + 2)) × E →L[ℝ] ℝ}
    {D : K → (V → Coord (n + 2)) × E →L[ℝ] Coord (n + 2)}
    {S : Set ((V → Coord (n + 2)) × E)} (hS : IsCompact S)
    (A : (V → Coord (n + 2)) × E → V → Coord (n + 2) →L[ℝ] Coord N)
    (M : (V → Coord (n + 2)) × E → V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N)
    (Sh : (V → Coord (n + 2)) × E → V →
      Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2))
    (hA : ∀ x ∈ S, stratumRel l e cls z x = 0 → ∀ v ∈ seamSet l z, A x v ∈ AngularForm.immersive)
    (hM : ∀ x v w, M x v (stratumRel l e cls z w) = 0) (hMl : ∀ x v w c, l (M x v w c) = 0)
    (hSh : ∀ x v d w, Sh x v d (stratumRel l e cls z w) = 0)
    (hShl : ∀ x v d w, l (Sh x v d w) = 0)
    (hhas : ∀ i ∈ L, HasFlatParts l e cls z H D S (A) (M) (Sh) (ends i) (η i))
    (hloops : ∀ v₀ ∈ seamSet l z, HasLowLoops L ends n (blockSet l cls z v₀)) :
    ∃ flat : ∀ i, ℝ → (V → Coord (n + 2)) × E →
        (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ,
      (∀ i ∈ L, IsFlatFamily (stratumRel l e cls z) H D S (flat i)) ∧
      (∀ i ∈ L, IsFlatLimit (stratumRel l e cls z) H D S (η i) (flat i)) ∧
      ∀ (μ₁ : Measure (LinearMap.ker (stratumRel l e cls z).toLinearMap)) [μ₁.IsAddHaarMeasure]
        (ν : Measure (LinearMap.range (stratumRel l e cls z).toLinearMap)) [ν.IsAddHaarMeasure],
        ∀ᵐ x ∂μ₁, x.1 ∈ S → ∫ y, factorValue L q flat b 1 (x.1 + y.1) ∂ν = 0 := by
  classical
  have hne : ∀ i, ∃ (m : ℕ) (_ : 0 < m) (part : Fin m → ℝ → (V → Coord (n + 2)) × E →
      (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ), i ∈ L → _ := fun i =>
    if hi : i ∈ L then
      let ⟨m, hm, part, h⟩ := hhas i hi
      ⟨m, hm, part, fun _ => h⟩
    else ⟨1, one_pos, 0, fun h => (hi h).elim⟩
  choose parts hparts part hspec using hne
  have hfam : ∀ i ∈ L, ∀ p, IsFlatFamily (stratumRel l e cls z) H D S (part i p) :=
    fun i hi => (hspec i hi).1
  have hlim : ∀ i ∈ L, IsFlatLimit (stratumRel l e cls z) H D S (η i) (∑ p, part i p) :=
    fun i hi => (hspec i hi).2.1
  have hkind := fun i hi => (hspec i hi).2.2
  have hR := stratumRel_stratumRel (z := z) (cls := cls) he
  refine ⟨fun i => ∑ p, part i p,
    fun i hi => IsFlatFamily.sum _ _ fun p _ => hfam i hi p, hlim, fun μ₁ _ ν _ => ?_⟩
  set L₀ : List (Σ i, Fin (parts i)) :=
    L.flatMap fun i => (List.finRange (parts i)).map (Sigma.mk i)
  have hL₀ : ∀ a ∈ L₀, a.1 ∈ L := fun a ha => by
    obtain ⟨i, hi, p, -, rfl⟩ := by simpa [L₀] using ha
    exact hi
  have hfam₀ : ∀ a ∈ L₀, IsFlatFamily (stratumRel l e cls z) H D S (part a.1 a.2) :=
    fun a ha => hfam _ (hL₀ a ha) _
  have hmem : ∀ (p : ∀ i, Fin (parts i)) (L' : List ι), (∀ i ∈ L', i ∈ L) →
      ∀ a ∈ L'.map (fun i => (⟨i, p i⟩ : Σ i, Fin (parts i))), a ∈ L₀ := fun p L' hsub a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact List.mem_flatMap.2 ⟨i, hsub i hi, List.mem_map.2 ⟨p i, List.mem_finRange _, rfl⟩⟩
  filter_upwards [ae_integrable_flatBasis hR μ₁ hS L₀ hfam₀, ae_all_iff.2 fun v₀ : V =>
    ae_integrable_flatFrame (P := blockRel l e cls z v₀) (stratumRel_blockRel he) μ₁ hS L₀ hfam₀]
    with x hterm hblock hxS
  have hx : stratumRel l e cls z x.1 = 0 := x.2
  refine integral_factorValue_eq_zero_of_parts he cls z hz ν b x.1 (A x.1) (hA _ hxS hx) (M x.1)
    (hM _) (hMl _) (Sh x.1) (hSh _) (hShl _) hL q ends _ parts hparts part
    (fun i _ w => by simp [Finset.sum_apply]) (fun i hi p => hkind i hi _ hxS hx p)
    hloops (fun p => ?_)
    fun p v₀ d ν₁ _ b₁ L' hsub k c _ => ?_
  · have h := hterm hxS ν N' b _ (hmem p L fun i hi => hi)
    simpa only [factorValue, List.map_map, Function.comp_def] using h
  · have h := hblock v₀ hxS ν₁ d b₁ _ (hmem p L' fun i hi => hsub.subset hi) k c
    simpa only [factorValue, List.map_map, Function.comp_def] using h

end QuantisationTheory.BVBFV.ClusterLimit

end
