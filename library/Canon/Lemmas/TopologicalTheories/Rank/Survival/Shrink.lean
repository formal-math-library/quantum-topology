/-
A piece pushed a little into its interior.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.TopologicalTheories.Rank.Cut.Piece
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.Squeeze
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Seam
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.Basic

/-!
# A piece pushed into its interior

A piece of a closed space whose boundary is collared on one side becomes one with a two-sided
collar when it is pushed along its collar into itself.  The push can avoid any finite number of
compact sets of the interior, and the part of the space outside receives the trace of the push,
so a cycle that agreed with the piece is cut along the new boundary.

## Main results

* `FarTopology.Rank.exists_shrink`: the push.
* `FarTopology.Rank.exists_shrunk_piece`: the cut along the pushed boundary.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology
open TopologicalFour.InfiniteRank TopManifold
open scoped unitInterval

noncomputable section

namespace FarTopology.Rank

/-- **The push.** Along a collar of the boundary a manifold is pushed onto the complement of the
points of height less than `δ`. -/
theorem exists_shrink {P : Type} [TopologicalSpace P] {k : C(boundary 4 P × I, P)}
    (hk : IsClosedEmbedding k) (hk0 : ∀ q, k (q, 0) = q)
    (hkY : ∀ q t, k (q, t) ∈ boundary 4 P → t = 0) (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1}))
    (δ : I) (hδ : (δ : ℝ) < 1) :
    ∃ G : C(I × P, P), (∀ x, G (0, x) = x) ∧ (∀ q : boundary 4 P, G (1, q) = k (q, δ)) ∧
      Function.Injective (fun x => G (1, x)) ∧
      range (fun x => G (1, x)) = (k '' {p | p.2 < δ})ᶜ ∧
      (fun x => G (1, x)) '' (boundary 4 P)ᶜ = (k '' {p | p.2 ≤ δ})ᶜ ∧
      ∀ x ∈ boundary 4 P, ∀ t, G (t, x) ∈ k '' {p | p.2 ≤ δ} := by
  have hmem : ∀ p : I × I, (p.1 : ℝ) + p.2 * (δ * (1 - p.1)) ∈ Icc (0 : ℝ) 1 := fun p => by
    constructor <;> nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2, δ.2.1, δ.2.2,
      mul_nonneg δ.2.1 (sub_nonneg.2 p.1.2.2)]
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop ⟨fun p => ⟨_, hmem p⟩, by fun_prop⟩
    fun s => Subtype.ext (by simp)
  have hbd : ∀ x, x ∈ boundary 4 P → x ∈ range k := fun x hx => ⟨(⟨x, hx⟩, 0), hk0 _⟩
  have hsurj : ∀ ρ : I, δ ≤ ρ → ∃ τ : I, (τ : ℝ) + 1 * (δ * (1 - τ)) = ρ ∧
      (δ < ρ → τ ≠ 0) := by
    intro ρ hρ
    have h1 : (0 : ℝ) < 1 - δ := sub_pos.2 hδ
    refine ⟨⟨((ρ : ℝ) - δ) / (1 - δ), div_nonneg (sub_nonneg.2 hρ) h1.le,
      (div_le_one h1).2 (by linarith [ρ.2.2])⟩, by field_simp; ring, fun h h0 => ?_⟩
    have := congrArg Subtype.val h0
    simp only [Icc.coe_zero, div_eq_zero_iff, h1.ne', or_false, sub_eq_zero] at this
    exact h.ne (Subtype.ext this.symm)
  refine ⟨G.comp ⟨fun p => (p.2, p.1), by fun_prop⟩, fun x => ?_, fun q => ?_, ?_, ?_, ?_,
    fun x hx t => ?_⟩
  · show G (x, 0) = x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      rw [hGk]
      exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp))
    · exact hGout x hx 0
  · show G (q, 1) = _
    conv_lhs => rw [← hk0 q, hGk]
    exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp))
  · intro x x' h
    change G (x, 1) = G (x', 1) at h
    by_cases hx : x ∈ range k <;> by_cases hx' : x' ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      obtain ⟨⟨q', τ'⟩, rfl⟩ := hx'
      rw [hGk, hGk] at h
      obtain ⟨rfl, h2⟩ := Prod.mk.injEq _ _ _ _ |>.mp (hk.injective h)
      have h3 := congrArg Subtype.val h2
      simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul] at h3
      have : (τ : ℝ) = τ' := by nlinarith
      rw [Subtype.ext this]
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      rw [hGk, hGout x' hx'] at h
      exact absurd (h ▸ mem_range_self _) hx'
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx'
      rw [hGk, hGout x hx] at h
      exact absurd (h ▸ mem_range_self _) hx
    · rwa [hGout x hx, hGout x' hx'] at h
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩ ⟨⟨q, τ⟩, hτ, h⟩
      change k (q, τ) = G (x, 1) at h
      by_cases hx : x ∈ range k
      · obtain ⟨⟨q', τ'⟩, rfl⟩ := hx
        rw [hGk] at h
        have h3 := congrArg (fun p : _ × I => (p.2 : ℝ)) (hk.injective h)
        simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul] at h3
        have hτ' : (τ : ℝ) < δ := hτ
        nlinarith [τ'.2.1, δ.2.1, δ.2.2]
      · rw [hGout x hx] at h
        exact hx ⟨_, h⟩
    · by_cases hy' : y ∈ range k
      · obtain ⟨⟨q, ρ⟩, rfl⟩ := hy'
        obtain ⟨τ, hτ, -⟩ := hsurj ρ (not_lt.1 fun h => hy ⟨(q, ρ), h, rfl⟩)
        exact ⟨k (q, τ), (hGk q τ 1).trans
          (congrArg (fun r => k (q, r)) (Subtype.ext (by simpa using hτ)))⟩
      · exact ⟨y, hGout y hy' 1⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx0, rfl⟩ ⟨⟨q, τ⟩, hτ, h⟩
      change k (q, τ) = G (x, 1) at h
      by_cases hx : x ∈ range k
      · obtain ⟨⟨q', τ'⟩, rfl⟩ := hx
        rw [hGk] at h
        have h3 := congrArg (fun p : _ × I => (p.2 : ℝ)) (hk.injective h)
        simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul] at h3
        have hτ' : (τ : ℝ) ≤ δ := hτ
        have h0 : (τ' : ℝ) = 0 := by nlinarith [τ'.2.1, δ.2.1]
        exact hx0 (by rw [show τ' = 0 from Subtype.ext h0, hk0]; exact q'.2)
      · rw [hGout x hx] at h
        exact hx ⟨_, h⟩
    · by_cases hy' : y ∈ range k
      · obtain ⟨⟨q, ρ⟩, rfl⟩ := hy'
        have hρ : δ < ρ := not_le.1 fun h => hy ⟨(q, ρ), h, rfl⟩
        obtain ⟨τ, hτ, hτ0⟩ := hsurj ρ hρ.le
        exact ⟨k (q, τ), fun h => hτ0 hρ (hkY q τ h), (hGk q τ 1).trans
          (congrArg (fun r => k (q, r)) (Subtype.ext (by simpa using hτ)))⟩
      · exact ⟨y, fun h => hy' (hbd y h), hGout y hy' 1⟩
  · refine ⟨(⟨x, hx⟩, ⟨_, hmem (0, t)⟩), ?_, ?_⟩
    · show (0 : ℝ) + (t : ℝ) * (δ * (1 - 0)) ≤ δ
      nlinarith [t.2.2, δ.2.1]
    · show _ = G (x, t)
      conv_rhs => rw [show x = k (⟨x, hx⟩, 0) from (hk0 ⟨x, hx⟩).symm, hGk]
      rfl

variable {M P Y : Type} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Y]

/-- **The cut along a pushed boundary.** A piece is freely homotopic to one with a two-sided
collar that still holds or misses finitely many compact sets, and a cycle agreeing with the piece
is, up to a boundary, the pushed piece and a chain off its interior. -/
theorem exists_shrunk_piece [CompactSpace P] [T2Space Y] (hP : IsTopologicalManifold 4 P)
    {i : C(M, P)} (hi : IsEmbedding i) (hrange : range i = boundary 4 P) {e : C(P, Y)}
    (he : IsPiece e) {s : ℤ} {zP : singularChain P 4}
    (hzP : singularChainBoundary P 4 zP ∈ singularChainsIn P (boundary 4 P) 3)
    {z : singularChain Y 4} (hag : Agrees e s zP z) {ι : Type*} [Finite ι] (K : ι → Set Y)
    (hK : ∀ j, IsCompact (K j) ∧ (Disjoint (K j) (range e) ∨ K j ⊆ e '' (boundary 4 P)ᶜ)) :
    ∃ (e' : C(P, Y)) (zB : singularChain Y 4), IsClosedEmbedding e' ∧ e.Homotopic e' ∧
      Nonempty (Collapse (range e') (e' '' (boundary 4 P)ᶜ)ᶜ) ∧
      Nonempty (Collapse (e' '' (boundary 4 P)ᶜ)ᶜ (range e')) ∧
      (∀ j, K j ⊆ (range e')ᶜ ∨ K j ⊆ e' '' (boundary 4 P)ᶜ) ∧
      zB ∈ singularChainsIn Y (e' '' (boundary 4 P)ᶜ)ᶜ 4 ∧
      ∃ w, z = s • singularChainPush 4 e' zP + zB + singularChainBoundary Y 5 w := by
  classical
  have := Fintype.ofFinite ι
  have := hP.2.1
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hP
  have hei := he.1.injective
  -- the height of the push
  obtain ⟨δ, hδ0, hδ1, hδK⟩ : ∃ δ : I, (0 : ℝ) < δ ∧ (δ : ℝ) < 1 ∧
      ∀ j, K j ⊆ e '' (boundary 4 P)ᶜ → ∀ q τ, e (k (q, τ)) ∈ K j → δ < τ := by
    set L : Set (boundary 4 P × I) :=
      ⋃ j ∈ {j | K j ⊆ e '' (boundary 4 P)ᶜ}, (e.comp k) ⁻¹' K j with hL
    have : CompactSpace (boundary 4 P) := isCompact_iff_compactSpace.1
      ((isClosed_boundary_of_forall_exists_chart fun x => hP.exists_halfSpace_chart x).isCompact)
    have hLc : IsCompact L := ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (hK j).1.isClosed.preimage (e.comp k).continuous).isCompact
    have hpos : ∀ p ∈ L, (0 : ℝ) < p.2 := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp
      obtain ⟨x, hx, hxe⟩ := hj hpj
      refine lt_of_le_of_ne p.2.2.1 fun h => hx ?_
      rw [hei hxe, show k p = k (p.1, 0) from
        congrArg k (Prod.ext rfl (Subtype.ext h.symm)), hk0]
      exact p.1.2
    rcases L.eq_empty_or_nonempty with hLe | hLn
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num, fun j hj q τ h => ?_⟩
      exact absurd (hLe ▸ mem_iUnion₂.2 ⟨j, hj, h⟩ : (q, τ) ∈ (∅ : Set _)) (notMem_empty _)
    · obtain ⟨p, hp, hmin⟩ := hLc.exists_isMinOn hLn (continuous_subtype_val.comp
        continuous_snd).continuousOn
      refine ⟨⟨(p.2 : ℝ) / 2, by linarith [hpos p hp], by linarith [p.2.2.2, hpos p hp]⟩,
        by simpa using half_pos (hpos p hp), ?_, fun j hj q τ h => ?_⟩
      · show (p.2 : ℝ) / 2 < 1
        linarith [p.2.2.2]
      · have h2 : (p.2 : ℝ) ≤ τ := hmin (mem_iUnion₂.2 ⟨j, hj, h⟩)
        show (p.2 : ℝ) / 2 < τ
        linarith [hpos p hp]
  obtain ⟨G, hG0, hG1, hGinj, hGrange, hGint, hGbd⟩ := exists_shrink hk hk0 hkY hop δ hδ1
  set h₁ : C(P, P) := homotopySlice G 1 with hh₁
  set e' : C(P, Y) := e.comp h₁ with he'
  have he'i : IsClosedEmbedding e' :=
    he.1.comp (h₁.continuous.isClosedEmbedding hGinj)
  have hA : range e' = e '' (k '' {p | p.2 < δ})ᶜ := by
    rw [he', ContinuousMap.coe_comp, range_comp, ← hGrange]
    rfl
  have hBc : e' '' (boundary 4 P)ᶜ = e '' (k '' {p | p.2 ≤ δ})ᶜ := by
    rw [he', ContinuousMap.coe_comp, image_comp, ← hGint]
    rfl
  have hsub : e' '' (boundary 4 P)ᶜ ⊆ e '' (boundary 4 P)ᶜ := by
    rw [hBc]
    refine image_mono (compl_subset_compl.2 fun x hx => ?_)
    exact ⟨(⟨x, hx⟩, 0), δ.2.1, hk0 _⟩
  have hBo : IsOpen (e' '' (boundary 4 P)ᶜ) := by
    have h : IsOpen (k '' {p | p.2 ≤ δ})ᶜ :=
      (hk.isClosedMap _ (isClosed_le continuous_snd continuous_const)).isOpen_compl
    have h' := he.2.2.isOpenMap _ (h.preimage (continuous_subtype_val (p := (· ∈ (boundary 4 P)ᶜ))))
    convert h' using 1
    rw [hBc]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, fun hb => hx ⟨(⟨x, hb⟩, 0), δ.2.1, hk0 _⟩⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
  -- the two-sided collar
  let f : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  set r : ℝ := min (δ : ℝ) (1 - δ) / 2 with hr
  have hr0 : 0 < r := by
    have := lt_min hδ0 (sub_pos.2 hδ1)
    positivity
  set g : ℝ → ℝ := fun ρ => (δ : ℝ) + r * ((f ρ : ℝ) - f 0) with hg
  have hgI : ∀ ρ, 0 < g ρ ∧ g ρ < 1 := fun ρ => by
    have h1 := (f ρ).2
    have h2 := (f 0).2
    have h3 := min_le_left (δ : ℝ) (1 - δ)
    have h4 := min_le_right (δ : ℝ) (1 - δ)
    simp only [hg]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hgemb : IsOpenEmbedding g :=
    ((Homeomorph.addLeft (δ : ℝ)).isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ r hr0.ne').isOpenEmbedding.comp
        ((Homeomorph.addRight (-(f 0 : ℝ))).isOpenEmbedding.comp
          (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp f.toHomeomorph.isOpenEmbedding))))
  let gI : C(ℝ, I) := ⟨fun ρ => ⟨g ρ, (hgI ρ).1.le, (hgI ρ).2.le⟩,
    hgemb.continuous.subtype_mk _⟩
  have hgIemb : IsOpenEmbedding gI := by
    refine .of_isEmbedding_isOpenMap
      (hgemb.isEmbedding.codRestrict I fun ρ => ⟨(hgI ρ).1.le, (hgI ρ).2.le⟩) fun U hU => ?_
    exact isOpen_induced_iff.2 ⟨g '' U, hgemb.isOpenMap U hU, by
      ext x
      exact ⟨fun ⟨ρ, hρ, h⟩ => ⟨ρ, hρ, Subtype.ext h⟩,
        fun ⟨ρ, hρ, h⟩ => ⟨ρ, hρ, congrArg Subtype.val h⟩⟩⟩
  have hg0 : ∀ ρ, (δ ≤ gI ρ ↔ 0 ≤ ρ) ∧ (gI ρ ≤ δ ↔ ρ ≤ 0) := fun ρ => by
    have h1 : ((f 0 : ℝ) ≤ f ρ ↔ 0 ≤ ρ) := f.le_iff_le
    have h2 : ((f ρ : ℝ) ≤ f 0 ↔ ρ ≤ 0) := f.le_iff_le
    refine ⟨?_, ?_⟩
    · rw [← h1]
      show (δ : ℝ) ≤ g ρ ↔ _
      simp only [hg]
      constructor <;> intro h <;> nlinarith
    · rw [← h2]
      show g ρ ≤ (δ : ℝ) ↔ _
      simp only [hg]
      constructor <;> intro h <;> nlinarith
  let hM : M ≃ₜ boundary 4 P := hi.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let col : C(ℝ × M, Y) := ⟨fun p => e (k (hM p.2, gI p.1)), by fun_prop⟩
  have hkint : ∀ p : ℝ × M, k (hM p.2, gI p.1) ∉ boundary 4 P := fun p h =>
    (hgI p.1).1.ne' (congrArg Subtype.val (hkY _ _ h))
  have hsymm : IsOpenEmbedding (fun p : ℝ × M => (hM p.2, gI p.1)) :=
    ((hM.isOpenEmbedding.prodMap hgIemb).comp (Homeomorph.prodComm ℝ M).isOpenEmbedding)
  have hcol : IsOpenEmbedding col := by
    refine .of_isEmbedding_isOpenMap
      (he.1.isEmbedding.comp (hk.isEmbedding.comp hsymm.isEmbedding)) fun U hU => ?_
    have hO := isOpen_image_collar hk hop (hsymm.isOpenMap U hU)
      (by rintro _ ⟨p, -, rfl⟩; exact (hgI p.1).2)
    have h' := he.2.2.isOpenMap _
      (hO.preimage (continuous_subtype_val (p := (· ∈ (boundary 4 P)ᶜ))))
    convert h' using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨_, hkint p⟩, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨_, ⟨p, hp, rfl⟩, hx⟩, rfl⟩
      exact ⟨p, hp, congrArg e hx⟩
  have hcolA : ∀ ρ y, col (ρ, y) ∈ range e' ↔ 0 ≤ ρ := fun ρ y => by
    rw [← (hg0 ρ).1, hA, show col (ρ, y) = e (k (hM y, gI ρ)) from rfl, hei.mem_set_image,
      mem_compl_iff, hk.injective.mem_set_image, mem_ofPred_eq, not_lt]
  have hcolB : ∀ ρ y, col (ρ, y) ∈ (e' '' (boundary 4 P)ᶜ)ᶜ ↔ ρ ≤ 0 := fun ρ y => by
    rw [← (hg0 ρ).2, hBc, mem_compl_iff, show col (ρ, y) = e (k (hM y, gI ρ)) from rfl,
      hei.mem_set_image, mem_compl_iff, hk.injective.mem_set_image, mem_ofPred_eq, not_not]
  have : CompactSpace M := by
    have hc : IsClosedEmbedding i := ⟨hi, hrange ▸
      isClosed_boundary_of_forall_exists_chart fun x => hP.exists_halfSpace_chart x⟩
    exact hc.compactSpace
  let S : Rho.Seam Y M :=
    { A := range e'
      B := (e' '' (boundary 4 P)ᶜ)ᶜ
      collar := col
      isOpenEmbedding := hcol
      isClosed_A := he'i.isClosed_range
      isClosed_B := hBo.isClosed_compl
      union := eq_univ_of_forall fun y => (em (y ∈ e' '' (boundary 4 P)ᶜ)).imp
        (fun h => image_subset_range _ _ h) id
      inter := by
        rintro _ ⟨⟨x, rfl⟩, hx⟩
        have hxb : x ∈ boundary 4 P := not_not.1 fun h => hx ⟨x, h, rfl⟩
        refine ⟨hM.symm ⟨x, hxb⟩, ?_⟩
        show e (k (hM (hM.symm ⟨x, hxb⟩), gI 0)) = e (G (1, x))
        rw [hM.apply_symm_apply, hG1 ⟨x, hxb⟩]
        exact congrArg e (congrArg (fun r => k (_, r))
          (le_antisymm ((hg0 0).2.2 le_rfl) ((hg0 0).1.2 le_rfl)))
      mem_A := hcolA
      mem_B := hcolB }
  refine ⟨e', ?_⟩
  obtain ⟨u, w, hu, hzw⟩ := hag
  set T := prismOperator G 3 (singularChainBoundary P 4 zP) with hT
  refine ⟨u - s • singularChainPush 4 e T, he'i, ⟨{
      toContinuousMap := e.comp G
      map_zero_left := fun x => congrArg e (hG0 x)
      map_one_left := fun x => rfl }⟩, ⟨S.collapseA⟩, ⟨S.collapseB⟩, fun j => ?_, ?_,
    w - s • singularChainPush 5 e (prismOperator G 4 zP), ?_⟩
  · rcases (hK j).2 with h | h
    · exact Or.inl fun y hy hy' => Set.disjoint_left.1 h hy
        (range_comp_subset_range h₁ e hy')
    · refine Or.inr fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := h hy
      rw [hBc, hei.mem_set_image]
      rintro ⟨⟨q, τ⟩, hτ, rfl⟩
      exact absurd hτ (not_le.2 (hδK j h q τ hy))
  · refine Submodule.sub_mem _ (singularChainsIn_mono (compl_subset_compl.2 hsub) _ hu)
      (Submodule.smul_mem _ _ ?_)
    refine singularChainPush_mem_singularChainsIn 4 e (fun x hx => ?_)
      (prismOperator_mem_singularChainsIn G 3 (fun x hx t => hGbd x hx t) hzP)
    rw [hBc, mem_compl_iff, hei.mem_set_image]
    exact not_not.2 hx
  · have hs0 : homotopySlice G 0 = ContinuousMap.id P := ContinuousMap.ext hG0
    have hid : singularChainPush 4 (ContinuousMap.id P) zP = zP := Finsupp.mapDomain_id
    have hd : singularChainBoundary Y 5 (singularChainPush 5 e (prismOperator G 4 zP)) =
        singularChainPush 4 e' zP - singularChainPush 4 e zP - singularChainPush 4 e T := by
      rw [singularChainBoundary_singularChainPush, singularChainBoundary_prismOperator_succ, hs0,
        hid, map_sub, map_sub, ← singularChainPush_comp]
    rw [hzw, map_sub, map_zsmul, hd]
    show s • singularChainPush 4 e zP + u + _ = _
    simp only [smul_sub]
    abel

end FarTopology.Rank

end
