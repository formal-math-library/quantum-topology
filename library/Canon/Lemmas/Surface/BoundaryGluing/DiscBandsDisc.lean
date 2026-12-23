/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.StandardGroup

/-!
# A disc with bands closed by a disc: the fundamental group

Let a Hausdorff space `Y` be the union of a compact simply connected set `C`, finitely many
bands attached to `C` along two opposite sides, and one open disc, so that the complement of the
open disc is the disc with bands.  The fundamental group of the disc with bands is free on the
bands (`FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands`), and filling the disc divides
it by the normal closure of the class of the boundary circle of the disc
(`Surface.existsUnique_monoidHom_of_compl_disc`).  If the boundary circle is cut into arcs each
of which stays in `C` or runs once through a band, forwards or backwards, then its class is the
product of the corresponding letters, and the fundamental group of `Y` is the group with the
bands as generators and this one word as relator.

This is the proof of `Surface.nonempty_fundamentalGroup_standard_mulEquiv_of_pos` without the
model.

## Main results

* `Surface.nonempty_fundamentalGroup_mulEquiv_presentedGroup_of_disc_bands`: the fundamental
  group of a disc with bands closed by a disc.
-/

open Set Function Metric MulOpposite Topology

noncomputable section

namespace Surface

/-- **A disc with bands closed by a disc.**  Let `C` be a compact simply connected subset of a
Hausdorff space `Y` and `q i` finitely many embedded squares, pairwise disjoint, each meeting
`C` exactly in its bottom side `t = 0` and its top side `t = 1`, and let `D` be an open embedding
of the plane such that the complement of the image of the open unit disc is the union of `C` and
the squares.  Let the unit circle of `D` run through the arcs of the list `l`, the arc number
`i` on the `i`-th of the `l.length` equal parts of the circle, where every arc comes with a
letter: the arc lies in `C` and the letter is `1`, or the arc is a line `t ↦ q i (u, t)` of a
band and the letter is the generator `i`, or the arc is such a line run backwards and the letter
is the inverse of the generator.  Then the fundamental group of `Y` is the group presented by
the bands with one relator, the product of the letters in the reverse order. -/
theorem nonempty_fundamentalGroup_mulEquiv_presentedGroup_of_disc_bands {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {ι : Type*} [Finite ι] {C : Set Y} (hC : IsCompact C)
    (hCsc : IsSimplyConnected C) (q : ι → C(unitInterval × unitInterval, Y))
    (hq : ∀ i, Injective (q i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (q i)) (range (q j)))
    (hqC : ∀ i, range (q i) ∩ C = q i '' {p | p.2 = 0 ∨ p.2 = 1})
    {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsOpenEmbedding D)
    (hcover : C ∪ ⋃ i, range (q i) = (D '' ball 0 1)ᶜ)
    (l : List (C(unitInterval, Y) × FreeGroup ι)) (hl : l ≠ [])
    (hlD : ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval),
      l[i].1 s = D (circlePlane (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length))))
    (hletter : ∀ cw ∈ l, (range cw.1 ⊆ C ∧ cw.2 = 1) ∨
      (∃ i u, (∀ t, cw.1 t = q i (u, t)) ∧ cw.2 = FreeGroup.of i) ∨
      (∃ i u, (∀ t, cw.1 t = q i (u, unitInterval.symm t)) ∧ cw.2 = (FreeGroup.of i)⁻¹))
    (hbase : (l[0]'(List.length_pos_iff.2 hl)).1 0 ∈ C) (y : Y) :
    Nonempty (FundamentalGroup Y y ≃* PresentedGroup {((l.map Prod.snd).reverse).prod}) := by
  classical
  have hlen : 0 < l.length := List.length_pos_iff.2 hl
  have hmem : ∀ z : Circle, D (circlePlane z) ∈ C ∪ ⋃ i, range (q i) := by
    intro z
    rw [hcover]
    rintro ⟨v, hv, hvz⟩
    rw [hD.injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  -- the inclusion of the disc with bands and its boundary circle
  let inc : C(↥(C ∪ ⋃ i, range (q i)), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hinc : IsEmbedding inc := IsEmbedding.subtypeVal
  have hrange : range inc = (D '' ball 0 1)ᶜ := by
    rw [← hcover]
    exact Subtype.range_coe
  let c : C(Circle, ↥(C ∪ ⋃ i, range (q i))) :=
    ⟨fun z => ⟨D (circlePlane z), hmem z⟩,
      (hD.continuous.comp continuous_circlePlane).subtype_mk _⟩
  have hc : ∀ z, inc (c z) = D (circlePlane z) := fun z => rfl
  -- the loop once around the boundary circle runs through the chain
  let lp : Path (c 1) (c 1) := FundamentalGroup.circleLoop c
  have hγ : ∀ (i : ℕ) (hi : i < (l.map Prod.fst).length) (s t : unitInterval),
      (t : ℝ) = (i + s) / (l.map Prod.fst).length →
        ((lp t : ↥(C ∪ ⋃ i, range (q i))) : Y) = (l.map Prod.fst)[i] s := by
    intro i hi s t ht
    rw [List.length_map] at hi ht
    rw [List.getElem_map, hlD i hi s]
    show D (circlePlane (Circle.exp (2 * Real.pi * t))) = _
    rw [ht, mul_div_assoc]
  -- the base point lies in `C`
  have hbase' : D (circlePlane 1) ∈ C := by
    have h1 := hlD 0 hlen 0
    rw [h1] at hbase
    simpa using hbase
  -- the arcs lie in the disc with bands
  have hsub : ∀ cw ∈ l, range cw.1 ⊆ C ∪ ⋃ i, range (q i) := by
    intro cw hcw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcw
    rintro _ ⟨s, rfl⟩
    rw [hlD i hi s]
    exact hmem _
  -- the fundamental group of the disc with bands is free
  obtain ⟨ψ, Ψ, hmul, hhom, hΨC, hΨq, hψ⟩ :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands hC hCsc q hq hdisj hqC hbase'
  -- the values on the arcs of the chain
  let val : C(unitInterval, Y) → (FreeGroup ι)ᵐᵒᵖ := fun a =>
    if h : range a ⊆ C ∪ ⋃ i, range (q i) then Ψ _ _ (arcPath a h) else 1
  have hval : ∀ a ∈ l.map Prod.fst, ∀ {x x' : ↥(C ∪ ⋃ i, range (q i))} (p : Path x x'),
      (∀ t, (p t : Y) = a t) → Ψ _ _ p = val a := by
    intro a ha x x' p hp
    obtain ⟨cw, hcw, rfl⟩ := List.mem_map.1 ha
    have h : range cw.1 ⊆ C ∪ ⋃ i, range (q i) := hsub cw hcw
    simp only [val, dif_pos h]
    exact VanKampen.congr_of_forall_eq Ψ p (arcPath cw.1 h) fun t => Subtype.ext (hp t)
  have hprod := map_loop_eq_prod_of_chain Ψ hmul hhom (l.map Prod.fst)
    (fun h => hl (List.map_eq_nil_iff.1 h)) val hval lp hγ
  have hletterval : ∀ cw ∈ l, val cw.1 = op cw.2 := by
    intro cw hcw
    have h : range cw.1 ⊆ C ∪ ⋃ i, range (q i) := hsub cw hcw
    simp only [val, dif_pos h]
    rcases hletter cw hcw with ⟨h1, h2⟩ | ⟨i, u, h1, h2⟩ | ⟨i, u, h1, h2⟩
    · rw [h2, op_one]
      exact hΨC _ fun t => h1 ⟨t, rfl⟩
    · rw [h2]
      exact hΨq i u _ fun t => h1 t
    · rw [h2, op_inv]
      have h3 := hΨq i u (arcPath _ h).symm fun t => by
        show cw.1 (unitInterval.symm t) = _
        rw [h1, unitInterval.symm_symm]
      have h4 : Ψ _ _ (arcPath _ h).symm = (Ψ _ _ (arcPath _ h))⁻¹ :=
        VanKampen.map_symm_of_mul hmul hhom _
      exact inv_eq_iff_eq_inv.1 (h4.symm.trans h3)
  have hψlp : ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) =
      ((l.map Prod.snd).reverse).prod := by
    have h3 : ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) =
        unop (Ψ (c 1) (c 1) lp) := hψ lp
    have h4 : ((l.map Prod.fst).map val) = l.map fun cw => op cw.2 := by
      rw [List.map_map]
      exact List.map_congr_left fun cw hcw => hletterval cw hcw
    rw [h3, hprod, h4, MulOpposite.unop_list_prod, List.map_map]
    rfl
  -- the disc with bands and the whole space are path connected
  have hCpc : IsPathConnected C := hCsc.isPathConnected
  have hI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hSpc : IsPathConnected (C ∪ ⋃ i, range (q i)) := by
    refine ⟨D (circlePlane 1), Or.inl hbase', ?_⟩
    rintro x (hx | hx)
    · exact (hCpc.joinedIn _ hbase' x hx).mono subset_union_left
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have h1 : IsPathConnected (C ∪ range (q i)) :=
        hCpc.union (isPathConnected_range (q i).continuous) ⟨q i (0, 0),
          ((hqC i).symm ▸ mem_image_of_mem _ (Or.inl rfl) : q i (0, 0) ∈ range (q i) ∩ C).2,
          mem_range_self _⟩
      exact (h1.joinedIn _ (Or.inl hbase') x (Or.inr hi)).mono
        (union_subset_union_right C (subset_iUnion (fun i => range (q i)) i))
  have : PathConnectedSpace ↥(C ∪ ⋃ i, range (q i)) :=
    isPathConnected_iff_pathConnectedSpace.1 hSpc
  have : PathConnectedSpace Y := by
    rw [pathConnectedSpace_iff_univ]
    have h1 : IsPathConnected (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        ⟨0, mem_closedBall_self zero_le_one⟩).image hD.continuous
    have h2 := hSpc.union h1 ⟨D (circlePlane 1), hmem 1, circlePlane 1,
      by rw [mem_closedBall_zero_iff, norm_circlePlane], rfl⟩
    convert h2
    refine (eq_univ_of_forall fun x => ?_).symm
    by_cases hx : x ∈ D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · exact Or.inr (image_mono ball_subset_closedBall hx)
    · exact Or.inl (hcover ▸ hx)
  -- filling the disc
  have hkill : FundamentalGroup.map inc (c 1)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) = 1 :=
    (existsUnique_monoidHom_of_compl_disc.{_, _, 0} D hD inc hinc hrange c hc lp
      fun _ => rfl).1
  have key := nonempty_mulEquiv_presentedGroup_of_existsUnique ψ
    (FundamentalGroup.map inc (c 1)) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp))
    hkill (fun f hf => ((existsUnique_monoidHom_of_compl_disc D hD inc hinc hrange c hc lp
      fun _ => rfl).2 f hf).exists) (fun Ψ₁ Ψ₂ h =>
      ((existsUnique_monoidHom_of_compl_disc D hD inc hinc hrange c hc lp fun _ => rfl).2
        (Ψ₂.comp (FundamentalGroup.map inc (c 1)))
        (by rw [MonoidHom.comp_apply, hkill]; exact map_one Ψ₂)).unique h rfl)
  rw [hψlp] at key
  obtain ⟨e⟩ := key
  obtain ⟨pth⟩ := PathConnectedSpace.joined y (inc (c 1))
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath pth).trans e⟩

end Surface
