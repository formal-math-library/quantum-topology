import Canon.Lemmas.FurtherTheory.HandleCycles.Pattern
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.Surface.LeafExchange
import Canon.Lemmas.Surface.Proofs.HandleSides
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Surface.Wajnryb.Proofs.ChainsCarry

/-!
# Handle curves are unique up to homeomorphism

The crossings of handle curves and the pieces that they cut off determine them: any two systems of
handle curves, on two closed surfaces, are carried to each other by a homeomorphism. So a system
of handle curves is the figure of the standard surface, up to homeomorphism.

A homeomorphism carries the chain of the first system to that of the second. It can be chosen so
that the other meridians cross the chain in the right points. As the complement of the chain is a
plane, they are then exchanged by a homeomorphism that fixes the chain.

## Main result

* `Surface.IsHandleCurves.exists_homeomorph`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Surface

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A later meridian meets the chain of the handle curves only in its loop, and crosses it once. -/
theorem IsHandleCurves.crossOnce_chain [T2Space X] {a b e : Fin (n + 1) → Set X}
    {c : Fin n → Set X} {d : ℕ → Set X} (h : IsHandleCurves a b c e) (hda : d 1 = a 0)
    (hdb : ∀ j : Fin (n + 1), d (2 * j + 2) = b j) (hdc : ∀ j : Fin n, d (2 * j + 3) = c j)
    (j : Fin (n + 1)) (hj : j ≠ 0) :
    CrossOnce (a j) (⋃ i ∈ Finset.Icc 1 (2 * (n + 1)), d i) ∧
      a j ∩ (⋃ i ∈ Finset.Icc 1 (2 * (n + 1)), d i) = a j ∩ b j := by
  have hcases : ∀ i ∈ Finset.Icc 1 (2 * (n + 1)), i ≠ 2 * j + 2 →
      IsClosed (d i) ∧ Disjoint (a j) (d i) := fun i hi hij => by
    have hcl : ∀ C : Set X, IsSimpleClosedCurve C → IsClosed C := by
      rintro _ ⟨γ, hγ, rfl⟩
      exact (isCompact_range hγ.continuous).isClosed
    rcases handleChain_cases (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 with
      rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hda]
      exact ⟨hcl _ (h.isSimpleClosedCurve_ab 0).1, (h.disjoint_handles j 0 hj).1⟩
    · rw [hdb]
      exact ⟨hcl _ (h.isSimpleClosedCurve_ab k).2,
        (h.disjoint_handles j k fun h1 => hij (by rw [h1])).2.1⟩
    · rw [hdc]
      exact ⟨hcl _ (h.isSimpleClosedCurve_c k), ((h.disjoint_c k).1 j).1.symm⟩
  set s := (Finset.Icc 1 (2 * (n + 1))).erase (2 * j + 2)
  have hG : ⋃ i ∈ Finset.Icc 1 (2 * (n + 1)), d i = b j ∪ ⋃ i ∈ s, d i := by
    rw [← Finset.insert_erase (show 2 * (j : ℕ) + 2 ∈ Finset.Icc 1 (2 * (n + 1)) from
      Finset.mem_Icc.2 ⟨by omega, by omega⟩), Finset.set_biUnion_insert, hdb]
  have hs : ∀ i ∈ s, IsClosed (d i) ∧ Disjoint (a j) (d i) := fun i hi =>
    hcases i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have hd : Disjoint (a j) (⋃ i ∈ s, d i) := disjoint_iUnion₂_right.2 fun i hi => (hs i hi).2
  rw [hG]
  refine ⟨(h.crossOnce_ab j).union_right
    (s.finite_toSet.isClosed_biUnion fun i hi => (hs i hi).1) hd, ?_⟩
  rw [inter_union_distrib_left, hd.inter_eq, union_empty]

/-- The meridians of the later handles are disjoint. -/
theorem IsHandleCurves.pairwise_disjoint {a b e : Fin (n + 1) → Set X} {c : Fin n → Set X}
    (h : IsHandleCurves a b c e) : Pairwise fun i j : Fin n ⊕ Fin n =>
      Disjoint (Sum.elim (fun k => a k.succ) (fun k => e k.succ) i)
        (Sum.elim (fun k => a k.succ) (fun k => e k.succ) j) := by
  have hae : ∀ i j : Fin n, Disjoint (a i.succ) (e j.succ) := fun i j => by
    by_cases hij : i = j
    · exact hij ▸ h.disjoint_ae _ (Fin.succ_ne_zero i)
    · exact (h.disjoint_handles _ _ ((Fin.succ_injective n).ne (Ne.symm hij))).2.2.2.1.symm
  rintro (i | i) (j | j) hij
  · exact (h.disjoint_handles _ _ ((Fin.succ_injective n).ne fun h => hij (congrArg _ h))).1
  · exact hae i j
  · exact (hae j i).symm
  · exact (h.disjoint_handles _ _
      ((Fin.succ_injective n).ne fun h => hij (congrArg _ h))).2.2.2.2.2

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S']

/-- Handle curves of smooth oriented surfaces are exchanged by homeomorphisms. -/
theorem ClosedOriented.exists_homeomorph_handleCurves (Sg : ClosedOriented S (n + 1))
    (Sg' : ClosedOriented S' (n + 1)) {a b e : Fin (n + 1) → Set S} {c : Fin n → Set S}
    {a' b' e' : Fin (n + 1) → Set S'} {c' : Fin n → Set S'} (h : IsHandleCurves a b c e)
    (h' : IsHandleCurves a' b' c' e') :
    ∃ f : S ≃ₜ S', (∀ j, f '' a j = a' j ∧ f '' b j = b' j ∧ f '' e j = e' j) ∧
      ∀ j, f '' c j = c' j := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  have := Sg'.isOfType.compactSpace
  have := Sg'.isOfType.connectedSpace
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S'
  have hX : Canon.HasPlaneCharts S := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  have hX' : Canon.HasPlaneCharts S' := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  have hdb := handleChain_loop (a := a) (b := b) (c := c)
  have hdc := handleChain_joint (a := a) (b := b) (c := c)
  have hdb' := handleChain_loop (a := a') (b := b') (c := c')
  have hdc' := handleChain_joint (a := a') (b := b') (c := c')
  have hd := h.isCurveChain
  have hd' := h'.isCurveChain
  set d := handleChain a b c with hd_def
  set d' := handleChain a' b' c' with hd'_def
  obtain ⟨P₀⟩ := hd.exists_chainPlumbing Sg.orientation (by omega)
  obtain ⟨P₀'⟩ := hd'.exists_chainPlumbing Sg'.orientation (by omega)
  obtain ⟨P, hP⟩ := h.exists_quarters hX hdb hdc P₀
  obtain ⟨P', hP'⟩ := h'.exists_quarters hX' hdb' hdc' P₀'
  obtain ⟨g, -, hcore⟩ := P.exists_homeomorph P' (by omega) hX
    (hd.nonempty_homeomorph_compl Sg (by omega)) (hd'.nonempty_homeomorph_compl Sg' (by omega))
  have hgd : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → g '' d i = d' i := fun i h1 h2 => by
    rw [← P.range_core i h1 h2, ← P'.range_core i h1 h2, ← range_comp]
    exact congrArg range (funext fun x => hcore i h1 h2 x)
  have hga : g '' a 0 = a' 0 := hgd 1 le_rfl (by omega)
  have hgb : ∀ j, g '' b j = b' j := fun j => by
    rw [← hdb, ← hdb', hgd _ (by omega) (by omega)]
  have hgc : ∀ j, g '' c j = c' j := fun j => by
    rw [← hdc, ← hdc', hgd _ (by omega) (by omega)]
  -- the images of the first curves
  have h₁ := FurtherTheory.HandleCycles.isHandleCurves_image h g
  simp only [hgb, hgc] at h₁
  set G := ⋃ i ∈ Finset.Icc 1 (2 * (n + 1)), d' i
  have hda' : d' 1 = g '' a 0 := hga.symm
  have hsub : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → d' i ⊆ G := fun i h1 h2 =>
    subset_biUnion_of_mem (u := d') (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩))
  have hG : IsClosed G := (Finset.finite_toSet _).isClosed_biUnion fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    have h3 := hd'.isSimpleClosedCurve ⟨i - 1, by omega⟩
    simp only [Nat.sub_add_cancel h1] at h3
    obtain ⟨γ, hγ, h4⟩ := h3
    exact h4 ▸ (isCompact_range hγ.continuous).isClosed
  have hF : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ) := fun x hx => by
    obtain ⟨E⟩ := hd'.nonempty_homeomorph_compl Sg' (by omega)
    have h1 : IsPreconnected Gᶜ := by
      have h2 := isPreconnected_range (continuous_subtype_val.comp E.continuous)
      rwa [E.surjective.range_comp, Subtype.range_val] at h2
    rw [h1.connectedComponentIn hx]
    exact ⟨E.symm.trans Complex.equivRealProdCLM.toHomeomorph⟩
  -- the crossings
  have hga₁ : ∀ j ≠ 0, g '' a j ∩ b' j = a' j ∩ b' j ∧ g '' e j ∩ b' j = e' j ∩ b' j := by
    intro j hj
    obtain ⟨h1, h2⟩ := hP j hj
    obtain ⟨h3, h4⟩ := hP' j hj
    rw [← hgb, ← image_inter g.injective, ← image_inter g.injective, h1, h2, hgb, h3, h4,
      image_singleton, image_singleton, hcore _ (by omega) (by omega),
      hcore _ (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  have hxa := h₁.crossOnce_chain hda' hdb' hdc'
  have hxe := h₁.swap.crossOnce_chain (hda'.trans (congrArg _ h.e_zero.symm)) hdb' hdc'
  have hxa' := h'.crossOnce_chain (d := d') rfl hdb' hdc'
  have hxe' := h'.swap.crossOnce_chain (d := d') h'.e_zero.symm hdb' hdc'
  obtain ⟨k, hkG, hk⟩ := exists_homeomorph_leaves hG hF
    (α := Sum.elim (fun j : Fin n => g '' a j.succ) fun j : Fin n => g '' e j.succ)
    (α' := Sum.elim (fun j : Fin n => a' j.succ) fun j : Fin n => e' j.succ)
    (by
      rintro (j | j)
      exacts [(h₁.isSimpleClosedCurve_ab _).1, h₁.isSimpleClosedCurve_e _])
    (by
      rintro (j | j)
      exacts [(h'.isSimpleClosedCurve_ab _).1, h'.isSimpleClosedCurve_e _])
    h₁.pairwise_disjoint h'.pairwise_disjoint
    (by
      rintro (j | j)
      exacts [(hxa _ (Fin.succ_ne_zero j)).1, (hxe _ (Fin.succ_ne_zero j)).1])
    (by
      rintro (j | j)
      exacts [(hxa' _ (Fin.succ_ne_zero j)).1, (hxe' _ (Fin.succ_ne_zero j)).1])
    (by
      rintro (j | j)
      · exact (hxa _ (Fin.succ_ne_zero j)).2.trans ((hga₁ _ (Fin.succ_ne_zero j)).1.trans
          (hxa' _ (Fin.succ_ne_zero j)).2.symm)
      · exact (hxe _ (Fin.succ_ne_zero j)).2.trans ((hga₁ _ (Fin.succ_ne_zero j)).2.trans
          (hxe' _ (Fin.succ_ne_zero j)).2.symm))
  have hfix : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → k '' d' i = d' i := fun i h1 h2 =>
    (image_congr fun x hx => hkG x (hsub i h1 h2 hx)).trans (image_id' _)
  have hka : k '' (g '' a 0) = a' 0 := by
    rw [hga]
    exact hfix 1 le_rfl (by omega)
  have hcomp : ∀ A : Set S, g.trans k '' A = k '' (g '' A) := fun A => image_comp k g A
  refine ⟨g.trans k, fun j => ⟨?_, ?_, ?_⟩, fun j => ?_⟩
  · rw [hcomp]
    induction j using Fin.cases with
    | zero => exact hka
    | succ j => exact hk (Sum.inl j)
  · rw [hcomp, hgb, ← hdb', hfix _ (by omega) (by omega)]
  · rw [hcomp]
    induction j using Fin.cases with
    | zero => rw [h.e_zero, h'.e_zero, hka]
    | succ j => exact hk (Sum.inr j)
  · rw [hcomp, hgc, ← hdc', hfix _ (by omega) (by omega)]

/-- **Handle curves are unique up to homeomorphism.** -/
theorem IsHandleCurves.exists_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b e : Fin (n + 1) → Set X} {c : Fin n → Set X}
    {a' b' e' : Fin (n + 1) → Set Y} {c' : Fin n → Set Y} (h : IsHandleCurves a b c e)
    (h' : IsHandleCurves a' b' c' e') :
    ∃ f : X ≃ₜ Y, (∀ j, f '' a j = a' j ∧ f '' b j = b' j ∧ f '' e j = e' j) ∧
      ∀ j, f '' c j = c' j := by
  obtain ⟨u⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard h.isOfType
  obtain ⟨v⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard h'.isOfType
  let T : ClosedOriented (standard (n + 1)) (n + 1) :=
    ⟨standardOrientation _, isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩
  obtain ⟨f, hf, hfc⟩ := T.exists_homeomorph_handleCurves T
    (FurtherTheory.HandleCycles.isHandleCurves_image h u)
    (FurtherTheory.HandleCycles.isHandleCurves_image h' v)
  have key : ∀ (A : Set X) (B : Set Y), f '' (u '' A) = v '' B →
      u.trans (f.trans v.symm) '' A = B := fun A B hAB => by
    rw [show ⇑(u.trans (f.trans v.symm)) = v.symm ∘ f ∘ u from rfl, image_comp, image_comp, hAB,
      ← image_comp, v.symm_comp_self, image_id]
  exact ⟨u.trans (f.trans v.symm), fun j => ⟨key _ _ (hf j).1, key _ _ (hf j).2.1,
    key _ _ (hf j).2.2⟩, fun j => key _ _ (hfc j)⟩

end Surface
