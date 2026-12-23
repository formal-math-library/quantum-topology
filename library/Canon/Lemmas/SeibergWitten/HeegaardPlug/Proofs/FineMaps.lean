/-
Maps between the complexes of a fine field and of its static fields.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.MonopoleFloer.Lines.OfficialMaps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentMaps

/-!
# Maps between fine fields

A segment of fields leads from the field of the plug to each static field.  All these fields have
complexes with the same labels, and official equivalences join them.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForLabels_isOfficial`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The actions are discrete.**  There is a gap below `a` and above each action. -/
theorem exists_gap {J : Type*} [Finite J] (A : J → ℝ) {a : ℝ} (ha : ∀ x (i : ℕ), A x + i ≠ a) :
    ∃ γ > 0, ∀ l : J × ℕ, A l.1 + l.2 ≤ a → A l.1 + l.2 + γ ≤ a ∧
      ∀ l' : J × ℕ, A l'.1 + l'.2 < A l.1 + l.2 + γ → A l'.1 + l'.2 ≤ A l.1 + l.2 := by
  have hfin : {l : J × ℕ | A l.1 + l.2 ≤ a + 1}.Finite := by
    obtain ⟨b, hb⟩ := (finite_range A).bddBelow
    obtain ⟨n, hn⟩ := exists_nat_ge (a + 1 - b)
    refine (finite_univ.prod (finite_Iic n)).subset fun l hl => ⟨trivial, ?_⟩
    have h1 := hb ⟨l.1, rfl⟩
    have hl : A l.1 + l.2 ≤ a + 1 := hl
    exact Nat.cast_le.1 ((by linarith : (l.2 : ℝ) ≤ a + 1 - b).trans hn)
  have key {u v : ℝ} : ∀ᶠ γ in 𝓝[>] 0, u < v → u + γ ≤ v := by
    by_cases h : u < v
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with γ hγ _
      linarith [hγ.2]
    · exact .of_forall fun γ h' => (h h').elim
  obtain ⟨γ, h1, hγ, hγ1⟩ := (((eventually_all_finite hfin).2 fun l _ =>
    (key (u := A l.1 + l.2) (v := a)).and ((eventually_all_finite hfin).2 fun l' _ =>
      key (u := A l.1 + l.2) (v := A l'.1 + l'.2))).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨γ, hγ, fun l hl => ?_⟩
  obtain ⟨h2, h3⟩ := h1 l (by simp only [mem_ofPred_eq]; linarith)
  refine ⟨h2 (hl.lt_of_ne (ha _ _)), fun l' hl' => ?_⟩
  by_contra! h4
  linarith [h3 l' (by simp only [mem_ofPred_eq]; linarith) h4]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

variable (hD : IsPlugDiagram E.upper E.lower c T) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) {a : ℝ}
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {m : Y → Fin 3 → ℝ}
  (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hD hF ht hv hw hA ha hx' hm1

/-- **The maps between the fields** that lead the lines of the generators to the handles. -/
theorem holdsForLabels_isOfficial [Nonempty (E.spinGenerators s)] :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r G₀ G _ _ lab =>
      let D := Q.opposite.datum r
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      (∀ c : D.Change, ∃ l deg, c.datum.HasClusters lab a l deg) ∧
      ∃ (ξ ξ' : E.spinGenerators s → Y → Fin 3 → ℝ)
        (hξ : ∀ x, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (ξ x))
        (hξ' : ∀ x, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (ξ' x)), ∀ x,
        let v (t : ℝ) := r • (G₀.field + t • ((G x).field - G₀.field))
        (∀ t, (Q.opposite.exactLine r (hξ x) (hξ' x)).form t = v t) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ q, D.TendsToForm q (v u) →
          (∀ᶠ i in atTop, ∀ hq : IsTame D.isLocalFrameOn D.field (q i),
            IsAdmissiblePerturbation D.isLocalFrameOn D.field (q i) →
            ((D.perturb hq).upTo ⌊r⌋).IsRegular ∧ ∀ {x l},
              IsStationary D.isLocalFrameOn D.field (q i) x → x ∈ lab l → act l.label ≤ a →
                x ∈ ((D.perturb hq).upTo ⌊r⌋).allowed) ∧
          (∀ᶠ i in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q i →
            IsClusterMap act a X.label X.degree X.label X.degree (-1) X.counted.differential ∧
              IsFilteredMap act a X.label X.label X.action) ∧
          ∀ ρ : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t) → ∀ u' ∈ Icc (0 : ℝ) 1, ∀ q',
            D.TendsToForm q' (v u') → ∀ᶠ i in atTop, ∀ X X' : D.LabelledDatum lab a,
              X.perturbation = q i → X'.perturbation = q' i →
                ∃ F, Q.opposite.IsOfficial r (hξ x) (hξ' x) ρ X X' F := by
  have := AnalyticBridge.finite_generator E
  have : Nonempty E.Surface := ⟨E.basepoint⟩
  have : CompactSpace E.Surface := by
    have h := E.isDiagram.complexStructure
    refine ⟨h.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, h.range_eq]
    exact (h.isHeegaardSplitting.isClosed_fst.inter h.isHeegaardSplitting.isClosed_snd).isCompact
  obtain ⟨γ, hγ, hgap⟩ := exists_gap (fun x : E.spinGenerators s => (F 0).action x.1.1) ha
  refine ⟨1, one_pos, fun ε₁ _ _ K _ _ _ _ => ⟨min (γ / 10) (1 / 2), by positivity,
    5 * Real.pi * (|a| + 4) + 1, (HoldsForFineFields.finite_forall fun x : E.spinGenerators s =>
      hA.holds_exists_isMildSegment hF hD ht hv hw (x := x.1.1) ⟨x.1.2.2, x.1.2.1⟩ (hx' x)
        one_pos).mono ?_⟩⟩
  rintro n _ _ _ _ _ N - h G G₀ Q hG rfl _ _ b _ N₀ _ d b' _ _
  simp only [← hF.action_eq n] at hgap
  choose G' hmild hG' _ _ using fun x =>
    h x (G x) G₀ (hG.isStill x) hG.frame_eq hG.form_eq
  have hQ (x) : IsFieldPath Q (G' x 0) := by
    refine ⟨fun t => (hG.isFieldPath.frame_eq t).trans (hG.frame_eq.trans (hG' x 0).1.symm),
      fun t y => ?_⟩
    rw [hG.isFieldPath.form_eq, (hG' x 0).2, zero_smul, add_zero]
  have hfield (x) (r t : ℝ) :
      r • (G' x t).field = r • (G₀.field + t • ((G x).field - G₀.field)) := by rw [(hG' x t).2]
  by_cases hcont : ∀ x, ContinuousOn (b' x) (Icc 0 1)
  swap
  · refine .of_forall fun r => ?_
    intro D _ lab _ hlab
    exact (hcont fun x => (hlab x).continuousOn).elim
  choose B₀ hB₀ using fun x => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcont x)
  obtain ⟨B, hB⟩ := Finite.exists_le B₀
  replace hB (x) (t) (ht : t ∈ Icc (0 : ℝ) 1) : |b' x t| ≤ B := (hB₀ x t ht).trans (hB x)
  obtain ⟨x₀⟩ := ‹Nonempty (E.spinGenerators s)›
  have h₀ : ∃ l : E.spinGenerators s × ℕ, a < (F n).action l.1.1.1 + l.2 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (a - (F n).action x₀.1.1)
    exact ⟨(x₀, k), by linarith⟩
  filter_upwards [eventually_all.2 fun x => (hmild x).eventually_isRegular_upTo (hQ x) hm1
      (A := fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) (a := a) B
        (min (γ / 10) (1 / 2)) 0,
    eventually_all.2 fun x => (hmild x).eventually_isOfficial (hQ x) hm1 hγ hgap
      (η := min (γ / 10) (1 / 2)) (by linarith [min_le_left (γ / 10) (1 / 2)])
      (by linarith [min_le_right (γ / 10) (1 / 2)]) le_rfl h₀ B, eventually_ge_atTop 0]
    with r h1 h2 hr D hD lab hdeg hlab
  obtain ⟨l₀, hl₀⟩ := h₀
  choose ξ ξ' hξ hξ' hform h2 using h2
  simp only [hfield] at h1 h2 hform
  have hlab0 (x) := (hlab x).mono le_rfl le_rfl (E' := 0) (by positivity)
  refine ⟨fun c => (hlab x₀).exists_hasClusters hl₀ c, ξ, ξ', hξ, hξ', fun x => ⟨hform x, ?_⟩⟩
  intro u hu q hq
  obtain ⟨h3, h4⟩ := h2 x lab (b' x) (hB x) (hlab x)
  exact ⟨h1 x lab (b' x) (hB x) (hlab0 x) u hu q hq, h3 u hu q hq, fun ρ hρ u' hu' q' hq' =>
    h4 ρ hρ u hu u' hu' q q' hq hq'⟩

end SeibergWitten.HeegaardPlug
