import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# The Euler characteristic of a competitor

A competitor is a compact surface bounded by the sutures. Its components off the sutures are
closed and not spheres, so their Euler characteristics are not positive: with one suture that of
the competitor is at most that of the component there.

## Main results

* `Canon.Sutured.Piece.IsCompetitor.eulerCharacteristic_le_of_component`
* `Canon.Sutured.Piece.IsCompetitor.eulerCharacteristic_iUnion`: competitors of disjoint pieces.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.IsCompetitor

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {g : N → ℝ}

/-- A competitor meets the edge in the sutures. -/
theorem inter_edge (hg : P.IsCompetitor g) : P.side ∩ g ⁻¹' {0} ∩ P.edge = P.sutures :=
  Set.ext fun x => ⟨fun h => ⟨h.2, (hg.zero_iff x h.2).1 h.1.2⟩,
    fun h => ⟨⟨h.1.ge, (hg.zero_iff x h.1).2 h.2⟩, h.1⟩⟩

theorem sutures_subset (hg : P.IsCompetitor g) : P.sutures ⊆ P.side ∩ g ⁻¹' {0} :=
  hg.inter_edge ▸ inter_subset_left

/-- A competitor is compact. -/
theorem isCompact (hg : P.IsCompetitor g) : IsCompact (P.side ∩ g ⁻¹' {0}) :=
  P.isCompact_side.inter_right (isClosed_singleton.preimage hg.contMDiff.continuous)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A competitor has an Euler characteristic, bounded by the sum over its components of any
bounds which are not negative on those off the edge. -/
private theorem exists_hasEulerChar_le (hN : IsOrientableManifold 3 N) (hg : P.IsCompetitor g)
    (w : Set ↥(P.side ∩ g ⁻¹' {0}) → ℤ)
    (hoff : ∀ x : ↥(P.side ∩ g ⁻¹' {0}), (∀ y ∈ connectedComponent x, P.height (y : N) ≠ 0) →
      0 ≤ w (connectedComponent x))
    (hon : ∀ x : ↥(P.side ∩ g ⁻¹' {0}), (∃ y ∈ connectedComponent x, P.height (y : N) = 0) →
      ∀ χ, HasEulerChar (connectedComponent x) χ → χ ≤ w (connectedComponent x)) :
    ∃ hfin : (range (connectedComponent : ↥(P.side ∩ g ⁻¹' {0}) → Set _)).Finite,
      eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) ≤ ∑ C ∈ hfin.toFinset, w C := by
  have hL : P.side ∩ g ⁻¹' {0} = {x | x ∈ univ ∧ 0 ≤ P.height x ∧ g x = 0} :=
    Set.ext fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  have hreg : ∀ x ∈ P.side ∩ g ⁻¹' {0}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx =>
    hg.regular x hx.1 hx.2
  have htr : ∀ x ∈ P.side ∩ g ⁻¹' {0}, P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, P.height y)) x) := fun x hx h0 =>
    surjective_mfderiv_swap_pair (hg.contMDiff.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse x h0 hx.2)
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hg.contMDiff isOpen_univ hL
    hg.isCompact hreg htr
  obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hfin w fun x => by
    obtain ⟨a, ha, -, -, h0⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
      hg.contMDiff isOpen_univ hL hg.isCompact hreg htr x
    refine ⟨a, ha, ?_⟩
    by_cases hy : ∃ y ∈ connectedComponent x, P.height (y : N) = 0
    · exact hon x hy a ha
    push Not at hy
    refine (h0 hy ⟨fun e => (hg.not_sphere x x.2).false ?_⟩).trans (hoff x hy)
    exact ((Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
      (Topology.IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).symm).trans e
  exact ⟨hfin, hχ.eulerCharacteristic_eq.symm ▸ hle⟩

/-- With connected sutures the Euler characteristic of a competitor is at most that of its
component at the sutures. -/
theorem eulerCharacteristic_le_of_component (hN : IsOrientableManifold 3 N)
    (hg : P.IsCompetitor g) (hs : IsPreconnected P.sutures) {s : N} (hsm : s ∈ P.sutures) {e : ℤ}
    (he : eulerCharacteristic (connectedComponentIn (P.side ∩ g ⁻¹' {0}) s) ≤ e) :
    eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) ≤ e := by
  classical
  set L := P.side ∩ g ⁻¹' {0}
  let s₀ : L := ⟨s, hg.sutures_subset hsm⟩
  have hsame : ∀ x : L, (∃ y ∈ connectedComponent x, P.height (y : N) = 0) →
      connectedComponent x = connectedComponent s₀ := fun x ⟨y, hy, hy0⟩ => by
    rw [connectedComponent_eq hy]
    refine connectedComponent_eq ?_
    have hys : (y : N) ∈ connectedComponentIn L s :=
      hs.subset_connectedComponentIn hsm hg.sutures_subset (hg.inter_edge.le ⟨y.2, hy0⟩)
    rw [connectedComponentIn_eq_image s₀.2] at hys
    obtain ⟨y', hy', he'⟩ := hys
    obtain rfl : y' = y := Subtype.ext he'
    rw [← connectedComponent_eq hy']
    exact mem_connectedComponent
  obtain ⟨hfin, h⟩ := hg.exists_hasEulerChar_le hN
    (fun C => if C = connectedComponent s₀ then e else 0)
    (fun x hx => by
      rw [if_neg fun hC => hx s₀ (hC.ge mem_connectedComponent) hsm.1])
    fun x hx χ hχ => by
      rw [if_pos (hsame x hx)]
      have hhom : HasEulerChar (connectedComponentIn L s) χ :=
        hχ.of_homeomorph ((Homeomorph.setCongr (hsame x hx)).trans
          ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
            (Homeomorph.setCongr (connectedComponentIn_eq_image s₀.2).symm)))
      exact hhom.eulerCharacteristic_eq ▸ he
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_eq_single (connectedComponent s₀) (fun C _ hC => if_neg hC)
    (fun hC => absurd (hfin.mem_toFinset.2 (mem_range_self s₀)) hC), if_pos rfl]

/-- A competitor has an Euler characteristic. -/
theorem exists_hasEulerChar (hN : IsOrientableManifold 3 N) (hg : P.IsCompetitor g) :
    ∃ χ, HasEulerChar ↥(P.side ∩ g ⁻¹' {0}) χ :=
  let ⟨_, χ, hχ, _⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hg.contMDiff isOpen_univ
    (show P.side ∩ g ⁻¹' {0} = {x | x ∈ univ ∧ 0 ≤ P.height x ∧ g x = 0} from
      Set.ext fun x => ⟨fun h => ⟨mem_univ x, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩)
    hg.isCompact (fun x hx => hg.regular x hx.1 hx.2)
    fun x hx h0 => surjective_mfderiv_swap_pair ((hg.contMDiff x).mdifferentiableAt (by simp))
      ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) (hg.transverse x h0 hx.2)
  ⟨χ, hχ⟩

/-- The Euler characteristics of competitors of disjoint pieces add up. -/
theorem eulerCharacteristic_iUnion (hN : IsOrientableManifold 3 N) {m : ℕ}
    {Q : Fin m → Piece N} (hd : Pairwise (Disjoint on fun i => (Q i).side))
    {g : Fin m → N → ℝ} (hg : ∀ i, (Q i).IsCompetitor (g i)) :
    eulerCharacteristic ↥(⋃ i, (Q i).side ∩ g i ⁻¹' {0}) =
      ∑ i, eulerCharacteristic ↥((Q i).side ∩ g i ⁻¹' {0}) := by
  classical
  set T : Fin m → Set N := fun i => (Q i).side ∩ g i ⁻¹' {0}
  set U := ⋃ i, T i
  choose χ hχ using fun i => (hg i).exists_hasEulerChar hN
  have hdT : Pairwise (Disjoint on T) := fun i j hij =>
    (hd hij).mono inter_subset_left inter_subset_left
  let A : Fin m → Set U := fun i => Subtype.val ⁻¹' T i
  have hA : ∀ i, IsOpen (A i) := fun i => by
    rw [← isClosed_compl_iff, show (A i)ᶜ = ⋃ j ∈ {j | j ≠ i}, A j from ?_]
    · exact (toFinite _).isClosed_biUnion fun j _ =>
        (hg j).isCompact.isClosed.preimage continuous_subtype_val
    ext ⟨y, hy⟩
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    refine ⟨fun hyi => ?_, fun ⟨j, hj, hyj⟩ hyi => (hdT hj).le_bot ⟨hyj, hyi⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact ⟨j, fun e => hyi (e ▸ hj), hj⟩
  have e : ∀ i, T i ≃ₜ A i := fun i =>
    { toFun := fun x => ⟨⟨x.1, mem_iUnion.2 ⟨i, x.2⟩⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := HasEulerChar.iUnion_sum A hA Finset.univ
    (fun i _ j _ hij => (hdT hij).preimage _) χ fun i _ => (hχ i).of_homeomorph (e i)
  have hU := h.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall fun x : U => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    exact mem_iUnion₂.2 ⟨i, Finset.mem_univ _, hi⟩)).trans (Homeomorph.Set.univ U))
  rw [hU.eulerCharacteristic_eq]
  exact Finset.sum_congr rfl fun i _ => ((hχ i).eulerCharacteristic_eq).symm

end Canon.Sutured.Piece.IsCompetitor

end
