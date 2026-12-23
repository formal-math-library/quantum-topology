/-
Fields of the plug of a generic diagram for longer and longer orbits.
-/
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FoldedFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.GenericDiagram

/-!
# Fields of the plug of a generic diagram

The plug of a generic diagram is put into ellipsoids with longer and longer orbits. All data for the
monopole equations have the same direction, and they belong to a given spin-c structure.

## Main result

* `SeibergWitten.HeegaardPlug.exists_plugSequence`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

omit [CompactSpace Y] in
/-- The action of a generator. -/
private theorem PlugField.action_eq {c : OpenPartialHomeomorph E.Surface ℂ}
    {thin : Set (E.Surface × ℝ)}
    {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {l : E.Surface → ℝ}
    (hl : ∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, F.lineLength p = l p)
    (x : E.Generator) : F.action x.1 = ((points x.1).map l).sum := by
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => hl p ⟨?_, ?_⟩)
  · exact mem_iUnion.2 (BP.mem_iUnion_of_mem_points x.2.2 hp)
  · exact mem_iUnion.2 (BP.mem_iUnion_of_mem_points x.2.1 hp)

/-- Fields of the plug for longer and longer orbits, with one direction for all data. -/
theorem exists_plugSequence [ConnectedSpace Y] (hE : IsGenericDiagram E)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (hc : ∀ T : ℝ, 6 < T → Irrational T →
      IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint) :
    ∃ (κ : ℝ) (T : ℕ → ℝ) (thin : ℕ → ℕ → Set (E.Surface × ℝ)) (A : ∀ k n,
      PlugField (-o) E.inclusion E.upper E.lower c (thin k n) (T k) (T k / 2 - 2))
      (l : E.Surface → ℝ) (m : Y → Fin 3 → ℝ),
      (κ < 1 ∧ (∀ k, 8 < T k ∧ Irrational (T k)) ∧ Tendsto T atTop atTop ∧
        (∀ k, 0 ≤ κ * Real.log (T (k + 1) / T k)) ∧
        Tendsto (fun k => T (k + 1) / T k) atTop (𝓝 1)) ∧
      (∀ k, IsThinning (A k) ∧ (A k 0).HasTime ∧
        (∀ n, (A k n).HasClasses E.upperBody E.lowerBody) ∧
        (∀ t, (A k 0).density ((A k 0).short (t, 0)) = 1) ∧
        (∀ᶠ n in atTop, (A k n).IsVariant (A k n).handles (A k n).toExactField (T k / 2 - 2) 0) ∧
        ∀ n x, (A k 0).field x = 0 → ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ j,
          (A k n).frame j y = r • (A k 0).frame j y) ∧
      (∀ k n n', ∃ F v, IsGrowing F v ∧ F 0 = (A k n).toExactField ∧
        F 1 = (A (k + 1) n').toExactField ∧
        ∫ s in 0..1, v s = κ * Real.log (T (k + 1) / T k)) ∧
      ((∀ k n (x : E.Generator), (A k n).action x.1 = ((points x.1).map l).sum) ∧
        ∀ k (x : E.Generator), ((points x.1).map l).sum ≤ T k / 2 - 4) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m ∧ (∀ y, m y ⬝ᵥ m y = 1) ∧
      ∀ k n Q, IsFieldPath Q (A k n).toExactField → Q.direction = m →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) := by
  have hfin := AnalyticBridge.finite_generator E
  obtain ⟨q, hq, hq6, -⟩ := exists_irrational_btwn (show (6 : ℝ) < 7 by norm_num)
  have hadm : Manifold3.IsAdmissibleDiagram (E.upperBody ∩ E.lowerBody)
      (fun i => E.inclusion ∘ E.upper i) (fun i => E.inclusion ∘ E.lower i)
      {E.inclusion E.basepoint} := fun φ hφ hpos y hy => by
    rw [inter_comm] at hφ hpos hy
    exact hE.isAdmissible φ (isPeriodicDomain_swap hφ)
      (fun x hx => hpos x (by rwa [union_comm])) y (by rwa [union_comm])
  obtain ⟨κ, T, thin, A, hκ, hT, hlim, hrate, hratio, hA, hcl, hshort, hvar, ⟨l, hl⟩, hgrow⟩ :=
    exists_plugFields E.isDiagram.exchange hadm
      (hc q hq6 hq).mem_maximalAtlas hz (hc q hq6 hq).closedBall_subset
      (hc q hq6 hq).disjoint_lower (hc q hq6 hq).disjoint_upper
  obtain ⟨P, hP, hm, hs⟩ := exists_isOver (A 0 0).toExactField s
  have hs (k n : ℕ) {Q : DataPath Y} (hQ : IsFieldPath Q (A (k + 1) n).toExactField)
      (hd : Q.direction = P.direction) : (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) := by
    induction k generalizing n Q with
    | zero =>
      obtain ⟨F, v, hF, h0, h1, -⟩ := hgrow 0 0 n
      exact hF.isOver (h0 ▸ hP) (h1 ▸ hQ) hd hs
    | succ k ih =>
      obtain ⟨F, v, hF, h0, h1, -⟩ := hgrow (k + 1) 0 n
      obtain ⟨P', hP', hd'⟩ := exists_isFieldPath (A (k + 1) 0).toExactField
        P.contMDiff_direction P.direction_ne_zero
      exact hF.isOver (h0 ▸ hP') (h1 ▸ hQ) (hd.trans hd'.symm) (ih 0 hP' hd')
  obtain ⟨B, hB⟩ := (finite_range fun x : E.Generator => ((points x.1).map l).sum).bddAbove
  obtain ⟨k₀, hk₀⟩ := (hlim.eventually_ge_atTop (max 9 (2 * (B + 4)))).exists_forall_of_atTop
  have hk : Tendsto (fun k => k₀ + k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_add_left k k₀).trans (Nat.le_succ _)) tendsto_id
  have hk' (k : ℕ) : k₀ ≤ k₀ + k + 1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  refine ⟨κ, fun k => T (k₀ + k + 1), fun k => thin (k₀ + k + 1), fun k => A (k₀ + k + 1), l,
    P.direction, ⟨hκ, fun k => ⟨by linarith [(le_max_left _ _).trans (hk₀ _ (hk' k))], (hT _).2⟩,
      hlim.comp hk, fun k => hrate _, hratio.comp hk⟩, fun k => ⟨hA _, (hcl _ 0).1,
      fun n => (hcl _ n).2, hshort _ 0, hvar _, fun n x hx => ?_⟩, fun k => hgrow _,
    ⟨fun k n x => PlugField.action_eq (hl _ n) x, fun k x => by
      linarith [hB (mem_range_self x), (le_max_right _ _).trans (hk₀ _ (hk' k))]⟩,
    P.contMDiff_direction, hm, fun k n Q => hs _ n⟩
  obtain ⟨F, v, hF, h0, h1, -⟩ := hgrow (k₀ + k + 1) 0 0
  obtain ⟨G, w, hG, h0', h1', -⟩ := hgrow (k₀ + k + 1) n 0
  obtain ⟨r, hr, h⟩ := hF.exists_frame_eq_smul hG (h1.trans h1'.symm) (x := x) (by rwa [h0])
  rw [h0, h0'] at h
  exact ⟨r, hr, h⟩

end SeibergWitten.HeegaardPlug
