import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Realises
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport

/-!
# Changing the chart of a disk-leaf outside its box

The chart of a disk-leaf may be precomposed with a positive embedding of space that fixes the box:
this changes neither the region of a clasper, nor its link, nor the links that it is for. If the
chart is a product map near the box, a small squeeze thus makes it a product map everywhere.

## Main definitions

* `Canon.GraphClasper.rechart`

## Main results

* `Canon.GraphClasper.isTamingMap_rechart_iff`, `Canon.GraphClasper.isFor_rechart_iff`
* `Canon.Clasper.exists_boxSqueeze_productMap`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (G : GraphClasper o) {v : Fin G.numConstituents}
  {φ : V → V} (hv : G.kind v = .diskLeaf)
  (hφ : IsPositiveEmbeddingOn (standardOrientation 3) univ φ) (hfix : EqOn φ id slab)

/-- The charts of the constituents, that of `v` after `φ`. -/
def rechartChart (v : Fin G.numConstituents) (φ : V → V) : Fin G.numConstituents → V → M :=
  update G.constituentChart v (G.constituentChart v ∘ φ)

include hv hfix in
theorem rechartChart_apply (w : Fin G.numConstituents) {p : V} (hp : p ∈ (G.kind w).region) :
    G.rechartChart v φ w p = G.constituentChart w p := by
  by_cases hw : w = v
  · subst hw
    rw [hv] at hp
    rw [rechartChart, update_self, comp_apply, hfix hp, id]
  · rw [rechartChart, update_of_ne hw]

include hv hfix in
theorem image_rechartChart (w : Fin G.numConstituents) {S : Set V} (hS : S ⊆ (G.kind w).region) :
    G.rechartChart v φ w '' S = G.constituentChart w '' S :=
  image_congr fun _ hp => G.rechartChart_apply hv hfix w (hS hp)

/-- The clasper with the chart of the disk-leaf `v` precomposed with `φ`, which fixes the box. -/
def rechart : GraphClasper o where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.kind
  endEquiv := G.endEquiv
  constituentChart := G.rechartChart v φ
  edgeChart := G.edgeChart
  constituentChart_isPositiveEmbeddingOn w := by
    by_cases hw : w = v
    · subst hw
      have hg : IsPositiveEmbeddingOn o univ (G.constituentChart w) := by
        simpa [hv, Constituent.domain] using G.constituentChart_isPositiveEmbeddingOn w
      rw [rechartChart, update_self, hv]
      exact hφ.comp_on isOpen_univ isOpen_univ (fun _ _ => mem_univ _) hg
    · rw [rechartChart, update_of_ne hw]
      exact G.constituentChart_isPositiveEmbeddingOn w
  edgeChart_isPositiveEmbeddingOn := G.edgeChart_isPositiveEmbeddingOn
  constituents_disjoint w w' hne := by
    show Disjoint _ _
    rw [G.image_rechartChart hv hfix w subset_rfl, G.image_rechartChart hv hfix w' subset_rfl]
    exact G.constituents_disjoint hne
  edges_disjoint := G.edges_disjoint
  joined x := by
    obtain ⟨s, hs⟩ := G.joined x
    exact ⟨s, fun p hp => (G.rechartChart_apply hv hfix x.1
      (G.turn_model_mem x.1 x.2 (.inr hp))).trans (hs p hp)⟩
  inter_subset w e := by
    rw [G.image_rechartChart hv hfix w subset_rfl]
    refine (G.inter_subset w e).trans (iUnion_mono fun j => iUnion_mono fun _ => ?_)
    rw [G.image_rechartChart hv hfix w]
    rintro _ ⟨p, hp, rfl⟩
    exact G.turn_model_mem w j (.inr hp)

/-- The chart of `v` is the old one after `φ`. -/
theorem rechart_constituentChart_self :
    (G.rechart hv hφ hfix).constituentChart v = G.constituentChart v ∘ φ :=
  update_self ..

/-- The other charts are the old ones. -/
theorem rechart_constituentChart_of_ne {w : Fin G.numConstituents} (hw : w ≠ v) :
    (G.rechart hv hφ hfix).constituentChart w = G.constituentChart w :=
  update_of_ne hw ..

/-- The region stays. -/
theorem rechart_region : (G.rechart hv hφ hfix).region = G.region := by
  show (⋃ w, G.rechartChart v φ w '' (G.kind w).region) ∪ _ = _
  simp only [fun w => G.image_rechartChart hv hfix w subset_rfl]
  rfl

/-- The halves of edges stay. -/
theorem rechart_halfEdgeImage {S : Set V} (hS : S ⊆ slab) (i : Fin G.numEdges × Bool) :
    (G.rechart hv hφ hfix).halfEdgeImage i S = G.halfEdgeImage i S := by
  show G.rechartChart v φ (G.endEquiv.symm i).1 '' _ ∪ _ = _
  refine congrArg (· ∪ _) (image_congr fun p hp => ?_)
  by_cases hw : (G.endEquiv.symm i).1 = v
  · refine G.rechartChart_apply hv hfix _ ?_
    obtain ⟨q, hq, rfl⟩ := hp
    have hne : G.kind (G.endEquiv.symm i).1 ≠ .node := by rw [hw, hv]; decide
    show (G.kind (G.endEquiv.symm i).1).turn (G.endEquiv.symm i).2 q ∈ _
    rw [ClasperModels.turn_eq_self hne, hw, hv]
    exact hS hq
  · rw [rechartChart, update_of_ne hw]

/-- Being a tree stays. -/
theorem isTree_rechart (h : G.IsTree) : (G.rechart hv hφ hfix).IsTree := h

/-- Being strict stays. -/
theorem isStrict_rechart (h : G.IsStrict) : (G.rechart hv hφ hfix).IsStrict := h

/-- A disk-leaf is crossed in the same points. -/
theorem diskLeafMeets_rechart_iff {γ : Set M} {w : Fin G.numConstituents}
    (hw : G.kind w = .diskLeaf) {P : Finset (ℝ × ℝ)} :
    (G.rechart hv hφ hfix).DiskLeafMeets γ w P ↔ G.DiskLeafMeets γ w P := by
  refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
  show (G.rechartChart v φ w p ∈ γ ↔ _) ↔ _
  rw [G.rechartChart_apply hv hfix w (by rw [hw]; exact hp)]

/-- The clasper is for the same links. -/
theorem isFor_rechart_iff {γ : Set M} : (G.rechart hv hφ hfix).IsFor γ ↔ G.IsFor γ := by
  refine and_congr Iff.rfl (forall_congr' fun (w : Fin G.numConstituents) => and_congr ?_ ?_)
  · exact forall_congr' fun hw => exists_congr fun P => G.diskLeafMeets_rechart_iff hv hφ hfix hw
  · show (_ → Disjoint (G.rechartChart v φ w '' (G.kind w).region) γ) ↔ _
    rw [G.image_rechartChart hv hfix w subset_rfl]
    rfl

/-- The clasper is simple for the same links. -/
theorem isSimpleFor_rechart_iff {γ : Set M} :
    (G.rechart hv hφ hfix).IsSimpleFor γ ↔ G.IsSimpleFor γ :=
  and_congr (G.isFor_rechart_iff hv hφ hfix) <| forall₂_congr fun _ hw => exists_congr fun _ =>
    and_congr_left fun _ => G.diskLeafMeets_rechart_iff hv hφ hfix hw

/-- The links of the surgery are the same. -/
theorem isSurgeryLink_rechart_iff {τ : Fin G.numEdges × Bool → Circle × ℂ → M} :
    (G.rechart hv hφ hfix).IsSurgeryLink τ ↔ G.IsSurgeryLink τ := by
  refine and_congr Iff.rfl (forall_congr' fun (i : Fin G.numEdges × Bool) => ?_)
  rw [G.rechart_region hv hφ hfix,
    G.rechart_halfEdgeImage hv hφ hfix (S := hairpin)
      (fun p hp => hairpinBox_subset_slab (hairpin_bounds hp).1),
    G.rechart_halfEdgeImage hv hφ hfix (S := framingPlane) fun p hp => hp.1]

/-- The taming maps are the same. -/
theorem isTamingMap_rechart_iff {ψ : M → M} :
    (G.rechart hv hφ hfix).IsTamingMap ψ ↔ G.IsTamingMap ψ :=
  exists_congr fun _ => exists_congr fun _ => and_congr (G.isSurgeryLink_rechart_iff hv hφ hfix) <|
    and_congr_right fun _ => by rw [G.rechart_region hv hφ hfix]

end GraphClasper

namespace Clasper

open ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)

/-- A map which is a product of maps with positive derivatives near the box becomes, after a small
squeeze, a product of increasing maps everywhere, the same on the box. -/
theorem exists_boxSqueeze_productMap {c : V → V} {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {W : Set V} (hW : IsOpen W) (hsub : slab ⊆ W)
    (hc : EqOn c (productMap f) W) (hd : ∀ p ∈ slab, ∀ i, 0 < deriv (f i) (p i)) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ f' : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f' i)) ∧
      (∀ i, StrictMono (f' i)) ∧ (∀ i x, 0 < deriv (f' i) x) ∧
      c ∘ boxSqueeze η = productMap f' ∧ (∀ p ∈ slab, ∀ i, f' i (p i) = f i (p i)) ∧
      ∀ p i, f' i (p i) = f i (boxSqueeze η p i) := by
  let W' : Set V := W ∩ {q | ∀ i, 0 < deriv (f i) (q i)}
  have hW' : IsOpen W' := by
    refine hW.inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (((hf i).continuous_deriv (by simp)).comp (UnknotTube.contDiff_coord i).continuous)
  -- the box enlarged by `η` stays in `W'`
  let Φ : ℝ → V → V := fun η p =>
    !₂[3 / 2 + (p 0 - 3 / 2) * (1 + 2 * η / 9), p 1 * (1 + η / 2), p 2 * (1 + η / 2)]
  have hΦ0 : ∀ p, Φ 0 p = p := fun p => by ext i; fin_cases i <;> simp [Φ]
  have hcont : Continuous (uncurry Φ) := by
    simp only [Φ, uncurry_def]
    fun_prop
  obtain ⟨η₀, hη₀, hin⟩ := Metric.eventually_nhds_iff.1 <|
    isCompact_slab.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun η p => Φ η p ∈ W') fun p hp =>
        hcont.continuousAt.eventually_mem (hW'.mem_nhds (by
          show Φ 0 p ∈ W'
          rw [hΦ0]
          exact ⟨hsub hp, fun i => hd p hp i⟩))
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  have hW'q : ∀ p, boxSqueeze η p ∈ W' := fun p => by
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, e, e'⟩ := ((boxSqueeze_props hη.1).2.1 p).2
    set q := boxSqueeze η p
    have hA : (0 : ℝ) < 1 + 2 * η / 9 := by linarith [hη.1]
    have hB : (0 : ℝ) < 1 + η / 2 := by linarith [hη.1]
    let r : V := !₂[3 / 2 + (q 0 - 3 / 2) / (1 + 2 * η / 9), q 1 / (1 + η / 2), q 2 / (1 + η / 2)]
    have h0 : (q 0 - 3 / 2) / (1 + 2 * η / 9) ∈ Icc (-(9 / 2) : ℝ) (9 / 2) :=
      ⟨by rw [le_div_iff₀ hA]; linarith, by rw [div_le_iff₀ hA]; linarith⟩
    have h12 : ∀ {x : ℝ}, -2 - η ≤ x → x ≤ 2 + η → x / (1 + η / 2) ∈ Icc (-2 : ℝ) 2 :=
      fun hx hx' => ⟨by rw [le_div_iff₀ hB]; linarith, by rw [div_le_iff₀ hB]; linarith⟩
    have hr : r ∈ slab := by
      obtain ⟨u, u'⟩ := h0
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · simp [r]; linarith
      · simp [r]; linarith
      · simpa [r] using h12 b b'
      · simpa [r] using h12 e e'
    have he : Φ η r = q := by
      ext i
      fin_cases i <;> simp [Φ, r, div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne']
    exact he ▸ hin (by simpa [abs_of_pos hη.1] using hη.2) r hr
  let σ : Fin 3 → ℝ → ℝ := ![fun x => clamp (9 / 2) (9 / 2 + η) (x - 3 / 2) + 3 / 2,
    clamp 2 (2 + η), clamp 2 (2 + η)]
  have hσ : ∀ p i, boxSqueeze η p i = σ i (p i) := fun p i => by
    fin_cases i <;> simp [boxSqueeze, σ]
  have hb : (0 : ℝ) ≤ 9 / 2 ∧ (9 / 2 : ℝ) < 9 / 2 + η ∧ (0 : ℝ) ≤ 2 ∧ (2 : ℝ) < 2 + η :=
    ⟨by norm_num, by linarith [hη.1], by norm_num, by linarith [hη.1]⟩
  have hσd : ∀ i x, ∃ d, 0 < d ∧ HasDerivAt (σ i) d x := fun i x => by
    fin_cases i
    · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_clamp hb.1 hb.2.1 (x - 3 / 2)
      exact ⟨d, hd, (hd'.comp_sub_const x (3 / 2)).add_const _⟩
    all_goals exact exists_hasDerivAt_clamp hb.2.2.1 hb.2.2.2 x
  have hσs : ∀ i, ContDiff ℝ ∞ (σ i) := fun i => by
    fin_cases i
    · exact (contDiff_clamp.comp (contDiff_id.sub contDiff_const)).add contDiff_const
    all_goals exact contDiff_clamp
  have hpos : ∀ i x, 0 < deriv (fun x => f i (σ i x)) x := fun i x => by
    obtain ⟨d, hd, hd'⟩ := hσd i x
    have h := (hW'q (EuclideanSpace.single i x)).2 i
    rw [hσ, PiLp.single_apply, if_pos rfl] at h
    exact ((((hf i).differentiable (by simp)) _).hasDerivAt.comp x hd').deriv.symm ▸ mul_pos h hd
  refine ⟨fun i x => f i (σ i x), fun i => (hf i).comp (hσs i),
    fun i => strictMono_of_deriv_pos (hpos i), hpos, funext fun p => ?_, fun p hp i => ?_,
    fun p i => by simp only [hσ]⟩
  · rw [comp_apply, hc (hW'q p).1]
    ext i
    fin_cases i <;> simp [productMap, hσ]
  · show f i (σ i (p i)) = _
    rw [← hσ, ((boxSqueeze_props hη.1).2.1 p).1 hp]

end Clasper

end Canon
