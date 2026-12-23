/-
Limits of coverings with a bounded number of sheets along an ultrafilter.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Homotopy.Lifting

/-!
# Limits of coverings along an ultrafilter

Coverings with `d` sheets of larger and larger compact parts of an open subset `V` of the plane
vary along an ultrafilter.  Over countably many discs they are trivial, and the permutations of
the sheets on the overlaps are eventually constant, so they glue one covering `Y` of `V`, and
over a neighbourhood of every compact subset of `V` the coverings are eventually isomorphic to
it by maps that commute with the projections.

## Main results

* `StableMappingClass.Moduli.exists_sections_of_isCoveringMapOn`: the sheets over a disc.
* `StableMappingClass.Moduli.exists_sheetLimit`: the limit covering, with the isomorphisms.
-/

open Filter Function Metric Set Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- A point of a covering with `d` sheets glued over `V`: a point of `V` and a sheet. -/
structure SheetPoint (V : Set ℂ) (d : ℕ) where
  /-- The point of the base. -/
  base : V
  /-- The number of the sheet. -/
  sheet : Fin d

variable {E : Type*} [TopologicalSpace E]

/-- A continuous section of a local homeomorphism over an open set maps open sets onto open
sets. -/
theorem isOpen_image_of_section {X : Type*} [TopologicalSpace X] {p : E → X} {W : Set X}
    (hW : IsOpen W) (hp : IsLocalHomeomorphOn p (p ⁻¹' W)) {σ : X → E} (hσ : ContinuousOn σ W)
    (hpσ : ∀ x ∈ W, p (σ x) = x) : IsOpen (σ '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨φ, hφ, rfl⟩ := hp (σ x) (mem_preimage.2 ((hpσ x hx).symm ▸ hx))
  have hW' : IsOpen (W ∩ σ ⁻¹' φ.source) := hσ.isOpen_inter_preimage hW φ.open_source
  refine mem_of_superset ((φ.isOpen_inter_preimage hW').mem_nhds
    ⟨hφ, by rw [mem_preimage, hpσ x hx]; exact ⟨hx, hφ⟩⟩) ?_
  rintro z ⟨hz, hzW, hzσ⟩
  exact ⟨φ z, hzW, φ.injOn hzσ hz (hpσ _ hzW)⟩

/-- Two continuous sections over a convex open set that agree at one point agree. -/
theorem eqOn_sections_of_convex {p : E → ℂ} {B : Set ℂ} (hB : IsOpen B) (hc : Convex ℝ B)
    (hp : IsCoveringMapOn p B) {σ τ : ℂ → E} (hσ : ContinuousOn σ B) (hτ : ContinuousOn τ B)
    (hpσ : ∀ x ∈ B, p (σ x) = x) (hpτ : ∀ x ∈ B, p (τ x) = x) {x₀ : ℂ} (hx₀ : x₀ ∈ B)
    (h : σ x₀ = τ x₀) : EqOn σ τ B := by
  have : ContractibleSpace B := hc.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace B := hB.locallyPathConnectedSpace
  intro x hx
  let f : C(B, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have := (hp.existsUnique_continuousMap_lifts f (a₀ := ⟨x₀, hx₀⟩) (e₀ := σ x₀) (hpσ x₀ hx₀)
    fun a => a.2).unique
    (y₁ := ⟨B.domRestrict σ, continuousOn_iff_continuous_domRestrict.1 hσ⟩)
    (y₂ := ⟨B.domRestrict τ, continuousOn_iff_continuous_domRestrict.1 hτ⟩)
    ⟨rfl, funext fun a => hpσ a a.2⟩ ⟨h.symm, funext fun a => hpτ a a.2⟩
  exact congrFun (congrArg DFunLike.coe this) ⟨x, hx⟩

/-- The sheets over a convex open set of a covering with `d` sheets: `d` continuous sections
with disjoint open images, whose values fill the fibres. -/
theorem exists_sections_of_isCoveringMapOn [Nonempty E] {p : E → ℂ} {B : Set ℂ} (hB : IsOpen B)
    (hc : Convex ℝ B) (hp : IsCoveringMapOn p B) {d : ℕ}
    (hd : ∀ x ∈ B, (p ⁻¹' {x}).encard = d) :
    ∃ σ : Fin d → ℂ → E, (∀ a, ContinuousOn (σ a) B) ∧ (∀ a, ∀ x ∈ B, p (σ a x) = x) ∧
      (∀ x ∈ B, Injective fun a => σ a x) ∧
      (∀ x ∈ B, ∀ e, p e = x → ∃ a, σ a x = e) ∧
      ∀ a, ∀ W ⊆ B, IsOpen W → IsOpen (σ a '' W) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨fun _ _ => Classical.arbitrary E, fun _ => continuousOn_empty _, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ hx => absurd hx (notMem_empty _)
    · exact fun _ hx => absurd hx (notMem_empty _)
    · exact fun _ hx => absurd hx (notMem_empty _)
    · intro a W hW _
      simp [subset_empty_iff.1 hW]
  have : ContractibleSpace B := hc.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace B := hB.locallyPathConnectedSpace
  let f : C(B, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hfin : (p ⁻¹' {x₀}).Finite := finite_of_encard_eq_coe (hd x₀ hx₀)
  have := hfin.fintype
  have hcard : Fintype.card (p ⁻¹' {x₀}) = d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_def, hd x₀ hx₀, ENat.toNat_natCast]
  let en : Fin d ≃ p ⁻¹' {x₀} := (Fintype.equivFinOfCardEq hcard).symm
  choose L hL using fun a => (hp.existsUnique_continuousMap_lifts f (a₀ := ⟨x₀, hx₀⟩)
    (e₀ := (en a : E)) (en a).2 fun b => b.2).exists
  let σ : Fin d → ℂ → E := fun a x => if h : x ∈ B then L a ⟨x, h⟩ else Classical.arbitrary E
  have hσ : ∀ a, ∀ x (h : x ∈ B), σ a x = L a ⟨x, h⟩ := fun a x h => dif_pos h
  have hcont : ∀ a, ContinuousOn (σ a) B := fun a => by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (L a).continuous using 1
    exact funext fun x => hσ a x x.2
  have hpσ : ∀ a, ∀ x ∈ B, p (σ a x) = x := fun a x hx => by
    rw [hσ a x hx]
    exact congrFun (hL a).2 ⟨x, hx⟩
  have hinj : ∀ x ∈ B, Injective fun a => σ a x := by
    intro x hx a b h
    have := eqOn_sections_of_convex hB hc hp (hcont a) (hcont b) (hpσ a) (hpσ b) hx h hx₀
    rw [hσ a x₀ hx₀, hσ b x₀ hx₀, (hL a).1, (hL b).1] at this
    exact en.injective (Subtype.ext this)
  refine ⟨σ, hcont, hpσ, hinj, fun x hx e he => ?_, fun a W hW hWo => ?_⟩
  · have hfinx : (p ⁻¹' {x}).Finite := finite_of_encard_eq_coe (hd x hx)
    have := hfinx.fintype
    have hcx : Fintype.card (p ⁻¹' {x}) = Fintype.card (Fin d) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_def, hd x hx,
        ENat.toNat_natCast]
    let g : Fin d → p ⁻¹' {x} := fun a => ⟨σ a x, hpσ a x hx⟩
    have hg : Injective g := fun a b h => hinj x hx (congrArg Subtype.val h)
    obtain ⟨a, ha⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcx.symm⟩).2 ⟨e, he⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · exact isOpen_image_of_section hWo (hp.isLocalHomeomorphOn.mono (preimage_mono hW))
      ((hcont a).mono hW) fun y hy => hpσ a y (hW hy)

/-- An open subset of the plane is covered by a sequence of discs with closures inside it. -/
theorem exists_seq_ball {V : Set ℂ} (hV : IsOpen V) :
    ∃ (c : ℕ → ℂ) (r : ℕ → ℝ), (∀ j, closedBall (c j) (r j) ⊆ V) ∧
      ∀ x ∈ V, ∃ j, x ∈ ball (c j) (r j) := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun _ => -1, fun _ => by simp, fun x hx => absurd hx (notMem_empty x)⟩
  choose ρ hρ hρV using fun x : V => nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds x.2)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : V => ball (x : ℂ) (ρ x)) fun _ => isOpen_ball
  have hmem : ∀ x : V, (x : ℂ) ∈ ⋃ i ∈ T, ball (i : ℂ) (ρ i) := fun x => by
    rw [hTU]
    exact mem_iUnion.2 ⟨x, mem_ball_self (hρ x)⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hmem ⟨x, hx⟩)
    exact ⟨i, hi⟩
  obtain ⟨g, hg⟩ := hT.exists_eq_range hTne
  refine ⟨fun j => g j, fun j => ρ (g j), fun j => hρV (g j), fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hmem ⟨x, hx⟩)
  obtain ⟨j, rfl⟩ : ∃ j, g j = i := by rwa [hg] at hi
  exact ⟨j, hxi⟩

/-- **The limit covering.**  Suppose that over every compact subset `K` of the open set `V` the
maps `p D` are eventually coverings with `d` sheets.  Then there is a covering `q : Y → V` with
`d` sheets and there are maps `e D : Y → E D` such that every compact `K ⊆ V` has a neighbourhood
`U` over which, eventually, `e D` is a homeomorphism onto the preimage of `U` commuting with the
projections. -/
theorem exists_sheetLimit {α : Type*} (l : Ultrafilter α) {V : Set ℂ} (hV : IsOpen V) (d : ℕ)
    {E : α → Type*} [∀ D, TopologicalSpace (E D)] [∀ D, Nonempty (E D)] (p : ∀ D, E D → ℂ)
    (hp : ∀ K ⊆ V, IsCompact K → ∀ᶠ D in l, IsCoveringMapOn (p D) K ∧
      ∀ x ∈ K, (p D ⁻¹' {x}).encard = d) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : Y → ℂ) (e : ∀ D, Y → E D),
      T2Space Y ∧ IsLocalHomeomorph q ∧ IsCoveringMapOn q V ∧ range q ⊆ V ∧
      (∀ x ∈ V, (q ⁻¹' {x}).encard = d) ∧
      ∀ K ⊆ V, IsCompact K → ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧ ∀ᶠ D in l,
        ContinuousOn (e D) (q ⁻¹' U) ∧ InjOn (e D) (q ⁻¹' U) ∧
        e D '' (q ⁻¹' U) = p D ⁻¹' U ∧ (∀ y ∈ q ⁻¹' U, p D (e D y) = q y) ∧
        ∀ W ⊆ q ⁻¹' U, IsOpen W → IsOpen (e D '' W) := by
  classical
  obtain ⟨c, r, hcr, hcov⟩ := exists_seq_ball hV
  let B : ℕ → Set ℂ := fun j => ball (c j) (r j)
  have hBV : ∀ j, B j ⊆ V := fun j => ball_subset_closedBall.trans (hcr j)
  -- the sheets of `p D` over each disc
  let IsLabel : ∀ D, ℕ → (Fin d → ℂ → E D) → Prop := fun D j σ =>
    IsCoveringMapOn (p D) (B j) ∧ (∀ a, ContinuousOn (σ a) (B j)) ∧
      (∀ a, ∀ x ∈ B j, p D (σ a x) = x) ∧ (∀ x ∈ B j, Injective fun a => σ a x) ∧
      (∀ x ∈ B j, ∀ z, p D z = x → ∃ a, σ a x = z) ∧
      ∀ a, ∀ W ⊆ B j, IsOpen W → IsOpen (σ a '' W)
  let lab : ∀ D, ℕ → Fin d → ℂ → E D := fun D j =>
    if h : ∃ σ, IsLabel D j σ then h.choose else fun _ _ => Classical.arbitrary _
  have hlab : ∀ j, ∀ᶠ D in l, IsLabel D j (lab D j) := fun j => by
    filter_upwards [hp _ (hcr j) (isCompact_closedBall _ _)] with D ⟨hcov', hd⟩
    have hB := hcov'.mono (ball_subset_closedBall (x := c j) (ε := r j))
    obtain ⟨σ, hσ⟩ := exists_sections_of_isCoveringMapOn isOpen_ball (convex_ball _ _) hB
      fun x hx => hd x (ball_subset_closedBall hx)
    have h : ∃ σ, IsLabel D j σ := ⟨σ, hB, hσ⟩
    simp only [lab, dif_pos h]
    exact h.choose_spec
  -- the limiting changes of sheet
  have htrans : ∀ j k, ∃ t : Fin d → Fin d, ∀ᶠ D in l,
      ∀ x ∈ B j ∩ B k, ∀ a, lab D j a x = lab D k (t a) x := by
    intro j k
    rcases (B j ∩ B k).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · exact ⟨id, Eventually.of_forall fun D x hx => by simp [h0] at hx⟩
    have hex : ∀ᶠ D in l, ∃ t : Fin d → Fin d,
        ∀ x ∈ B j ∩ B k, ∀ a, lab D j a x = lab D k (t a) x := by
      filter_upwards [hlab j, hlab k] with D hj hk
      choose t ht using fun a => hk.2.2.2.2.1 x₀ hx₀.2 (lab D j a x₀) (hj.2.2.1 a x₀ hx₀.1)
      refine ⟨t, fun x hx a => ?_⟩
      exact eqOn_sections_of_convex (isOpen_ball.inter isOpen_ball)
        ((convex_ball _ _).inter (convex_ball _ _)) (hj.1.mono inter_subset_left)
        ((hj.2.1 a).mono inter_subset_left) ((hk.2.1 (t a)).mono inter_subset_right)
        (fun y hy => hj.2.2.1 a y hy.1) (fun y hy => hk.2.2.1 (t a) y hy.2) hx₀ (ht a).symm hx
    obtain ⟨t, ht⟩ := Ultrafilter.eventually_exists_iff.1 hex
    exact ⟨t, ht⟩
  choose s hs using htrans
  have hid : ∀ j, ∀ x ∈ B j, ∀ a, s j j a = a := fun j x hx a => by
    obtain ⟨D, hD, hl⟩ := ((hs j j).and (hlab j)).exists
    exact (hl.2.2.2.1 x hx (hD x ⟨hx, hx⟩ a)).symm
  have hcc : ∀ i j k, ∀ x ∈ B i, x ∈ B j → x ∈ B k → ∀ a, s j k (s i j a) = s i k a := by
    intro i j k x hi hj hk a
    obtain ⟨D, h1, h2, h3, hl⟩ :=
      ((hs i j).and ((hs j k).and ((hs i k).and (hlab k)))).exists
    refine hl.2.2.2.1 x hk ?_
    simp only
    rw [← h3 x ⟨hi, hk⟩, h1 x ⟨hi, hj⟩, h2 x ⟨hj, hk⟩]
  -- the glued covering
  let idx : V → ℕ := fun x => Nat.find (hcov x x.2)
  have hidx : ∀ x : V, (x : ℂ) ∈ B (idx x) := fun x => Nat.find_spec (hcov x x.2)
  let q : SheetPoint V d → ℂ := fun y => y.base
  let φ : ℕ → Fin d → V → SheetPoint V d := fun j a x => ⟨x, s j (idx x) a⟩
  have hφ : ∀ j k, ∀ x : V, (x : ℂ) ∈ B j → (x : ℂ) ∈ B k → ∀ a,
      φ k (s j k a) x = φ j a x := fun j k x hj hk a => by
    simp only [φ, hcc j k (idx x) x hj hk (hidx x)]
  have hφinj : ∀ j, ∀ x : V, (x : ℂ) ∈ B j → ∀ a b, φ j a x = φ j b x → a = b := by
    intro j x hx a b h
    have h' : s j (idx x) a = s j (idx x) b := congrArg SheetPoint.sheet h
    rw [← hid j x hx a, ← hid j x hx b, ← hcc j (idx x) j x hx (hidx x) hx a,
      ← hcc j (idx x) j x hx (hidx x) hx b, h']
  have hφsurj : ∀ j, ∀ y : SheetPoint V d, (y.base : ℂ) ∈ B j → ∃ a, φ j a y.base = y := by
    intro j ⟨x, b⟩ hx
    exact ⟨s (idx x) j b, by
      simp only [φ]; rw [hcc (idx x) j (idx x) x (hidx x) hx (hidx x), hid _ x (hidx x)]⟩
  -- its topology
  let tY : TopologicalSpace (SheetPoint V d) :=
    ⨆ j, ⨆ a, TopologicalSpace.coinduced
      (fun x : {x : V // (x : ℂ) ∈ B j} => φ j a x) inferInstance
  let := tY
  have hcφ : ∀ j a, ContinuousOn (φ j a) {x | (x : ℂ) ∈ B j} := fun j a => by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_coinduced_le]
    exact le_iSup₂_of_le (f := fun j a => TopologicalSpace.coinduced
      (fun x : {x : V // (x : ℂ) ∈ B j} => φ j a x) inferInstance) j a le_rfl
  have hopen : ∀ U : Set (SheetPoint V d),
      IsOpen U ↔ ∀ j a, IsOpen {x : V | (x : ℂ) ∈ B j ∧ φ j a x ∈ U} := by
    intro U
    simp only [tY, isOpen_iSup_iff, isOpen_coinduced]
    refine forall₂_congr fun j a => ?_
    have hBo : IsOpen {x : V | (x : ℂ) ∈ B j} := isOpen_ball.preimage continuous_subtype_val
    refine hBo.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.trans ?_
    refine Iff.of_eq (congrArg IsOpen ?_)
    ext x
    simp [and_comm]
  have hqc : Continuous q := ⟨fun W hW => (hopen _).2 fun j a =>
    (isOpen_ball.preimage continuous_subtype_val).inter (hW.preimage continuous_subtype_val)⟩
  have hφo : ∀ j a (W : Set V), IsOpen W → (∀ x ∈ W, (x : ℂ) ∈ B j) →
      IsOpen (φ j a '' W) := by
    intro j a W hW hWj
    refine (hopen _).2 fun k b => ?_
    have he : {x : V | (x : ℂ) ∈ B k ∧ φ k b x ∈ φ j a '' W} =
        {x : V | (x : ℂ) ∈ B k} ∩ (W ∩ {_x | s j k a = b}) := by
      ext x
      refine and_congr_right fun hk => ⟨?_, ?_⟩
      · rintro ⟨w, hw, h⟩
        obtain rfl : w = x := congrArg SheetPoint.base h
        exact ⟨hw, hφinj k w hk _ _ ((hφ j k w (hWj w hw) hk a).trans h)⟩
      · rintro ⟨hx, hb⟩
        exact ⟨x, hx, by rw [← hb, hφ j k x (hWj x hx) hk a]⟩
    rw [he]
    exact (isOpen_ball.preimage continuous_subtype_val).inter (hW.inter isOpen_const)
  have hpre : ∀ j, IsOpen (q ⁻¹' B j) := fun j => isOpen_ball.preimage hqc
  have hev : ∀ j, ∀ x ∈ B j, IsEvenlyCovered q x (Fin d) := by
    intro j x hx
    refine ⟨inferInstance, B j, hx, isOpen_ball, hpre j, ?_⟩
    let F : B j × Fin d → q ⁻¹' B j := fun z => ⟨φ j z.2 ⟨z.1, hBV j z.1.2⟩, z.1.2⟩
    have hFc : Continuous F := by
      refine Continuous.subtype_mk (continuous_prod_of_discrete_right.2 fun a => ?_) _
      exact (hcφ j a).comp_continuous
        ((continuous_subtype_val).subtype_mk fun z : B j => hBV j z.2) fun z => z.2
    have hFo : IsOpenMap F := by
      intro O hO
      have he : F '' O = Subtype.val ⁻¹'
          ⋃ a, φ j a '' {v : V | ∃ h : (v : ℂ) ∈ B j, (⟨v, h⟩, a) ∈ O} := by
        ext y
        simp only [mem_image, mem_preimage, mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨z, a⟩, hz, rfl⟩
          exact ⟨a, ⟨z, hBV j z.2⟩, ⟨z.2, hz⟩, rfl⟩
        · rintro ⟨a, v, ⟨h, hv⟩, hy⟩
          exact ⟨(⟨v, h⟩, a), hv, Subtype.ext hy⟩
      rw [he]
      refine (isOpen_iUnion fun a => hφo j a _ ?_ fun v hv => hv.1).preimage continuous_subtype_val
      have hBo : IsOpen {v : V | (v : ℂ) ∈ B j} := isOpen_ball.preimage continuous_subtype_val
      have : {v : V | ∃ h : (v : ℂ) ∈ B j, ((⟨v, h⟩ : B j), a) ∈ O} = Subtype.val ''
          {v : {v : V // (v : ℂ) ∈ B j} | ((⟨v.1, v.2⟩ : B j), a) ∈ O} := by
        ext v
        simp
      rw [this]
      exact hBo.isOpenEmbedding_subtypeVal.isOpenMap _ (hO.preimage
        (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun v => v.2).prodMk
          continuous_const))
    have hFb : Bijective F := by
      refine ⟨fun z z' h => ?_, fun y => ?_⟩
      · have h' := congrArg Subtype.val h
        obtain ⟨z, a⟩ := z
        obtain ⟨z', a'⟩ := z'
        obtain rfl : z = z' :=
          Subtype.ext (congrArg (fun y : SheetPoint V d => (y.base : ℂ)) h')
        rw [hφinj j ⟨z, hBV j z.2⟩ z.2 a a' h']
      · obtain ⟨a, ha⟩ := hφsurj j y.1 y.2
        exact ⟨(⟨y.1.base, y.2⟩, a), Subtype.ext ha⟩
    let H := (Equiv.ofBijective F hFb).toHomeomorphOfContinuousOpen hFc hFo
    refine ⟨H.symm, fun y => ?_⟩
    conv_rhs => rw [← H.apply_symm_apply y]
    rfl
  have hcovq : IsCoveringMapOn q V := fun x hx =>
    (hev _ x (hidx ⟨x, hx⟩)).to_isEvenlyCovered_preimage
  have hloc : IsLocalHomeomorph q := fun y =>
    hcovq.isLocalHomeomorphOn y (mem_preimage.2 y.base.2)
  have hT2 : T2Space (SheetPoint V d) := by
    refine ⟨fun y y' hne => ?_⟩
    by_cases h : y.base = y'.base
    · obtain ⟨a, ha⟩ := hφsurj _ y (hidx y.base)
      obtain ⟨a', ha'⟩ := hφsurj (idx y.base) y' (h ▸ hidx y.base)
      rw [← h] at ha'
      have hBo : IsOpen {v : V | (v : ℂ) ∈ B (idx y.base)} :=
        isOpen_ball.preimage continuous_subtype_val
      refine ⟨_, _, hφo (idx y.base) a _ hBo fun v hv => hv,
        hφo (idx y.base) a' _ hBo fun v hv => hv, ⟨_, hidx _, ha⟩, ⟨_, hidx _, ha'⟩, ?_⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
      obtain rfl : w = v := congrArg SheetPoint.base hvw
      refine hne ?_
      rw [← ha, ← ha', hφinj _ w hw _ _ hvw]
    · obtain ⟨u, v, hu, hv, h1, h2, huv⟩ := t2_separation (Subtype.coe_injective.ne h)
      exact ⟨q ⁻¹' u, q ⁻¹' v, hu.preimage hqc, hv.preimage hqc, h1, h2, huv.preimage q⟩
  let e : ∀ D, SheetPoint V d → E D := fun D y => lab D (idx y.base) y.sheet y.base
  refine ⟨SheetPoint V d, tY, q, e, hT2, hloc, hcovq, ?_, fun x hx => ?_, fun K hK hKc => ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact y.base.2
  · have hset : q ⁻¹' {x} = range fun b => (⟨⟨x, hx⟩, b⟩ : SheetPoint V d) := by
      ext ⟨v, b⟩
      simp [q, Subtype.ext_iff, eq_comm]
    rw [hset, ← image_univ, InjOn.encard_image fun a _ b _ h => congrArg SheetPoint.sheet h,
      encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  -- over the discs with a bounded index the maps are eventually isomorphisms
  obtain ⟨N, hN⟩ : ∃ N, K ⊆ ⋃ j ∈ Finset.range N, B j := by
    obtain ⟨J, hJ⟩ := hKc.elim_finite_subcover B (fun _ => isOpen_ball) fun x hx =>
      mem_iUnion.2 (hcov x (hK hx))
    refine ⟨J.sup id + 1, hJ.trans (biUnion_subset_biUnion_left fun j hj => ?_)⟩
    simpa using Nat.lt_succ_of_le (J.le_sup (f := id) hj)
  refine ⟨⋃ j ∈ Finset.range N, B j, isOpen_biUnion fun _ _ => isOpen_ball, hN,
    iUnion₂_subset fun j _ => hBV j, ?_⟩
  filter_upwards [(Finset.range N).eventually_all.2 fun j _ => hlab j,
    (Finset.range N ×ˢ Finset.range N).eventually_all.2 fun jk _ => hs jk.1 jk.2]
    with D hl ht
  have hmem : ∀ y : SheetPoint V d, q y ∈ (⋃ j ∈ Finset.range N, B j) →
      idx y.base ∈ Finset.range N := fun y hy => by
    simp only [mem_iUnion, Finset.mem_range] at hy ⊢
    obtain ⟨j, hj, hyj⟩ := hy
    exact lt_of_le_of_lt (Nat.find_le hyj) hj
  have heφ : ∀ j ∈ Finset.range N, ∀ x : V, (x : ℂ) ∈ B j → ∀ a,
      e D (φ j a x) = lab D j a x := fun j hj x hx a => by
    have hi := hmem (φ j a x) (mem_biUnion (x := j) hj hx)
    exact (ht (j, idx x) (Finset.mem_product.2 ⟨hj, hi⟩) x ⟨hx, hidx x⟩ a).symm
  have hpe : ∀ y ∈ q ⁻¹' (⋃ j ∈ Finset.range N, B j), p D (e D y) = q y := fun y hy =>
    (hl _ (hmem y hy)).2.2.1 _ _ (hidx y.base)
  have hopenimg : ∀ W ⊆ q ⁻¹' (⋃ j ∈ Finset.range N, B j), IsOpen W → IsOpen (e D '' W) := by
    intro W hW hWo
    have he : e D '' W = ⋃ j ∈ Finset.range N, ⋃ a, lab D j a ''
        (Subtype.val '' {x : V | (x : ℂ) ∈ B j ∧ φ j a x ∈ W}) := by
      ext z
      simp only [mem_image, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha⟩ := hφsurj _ y (hidx y.base)
        refine ⟨idx y.base, hmem y (hW hy), a, y.base, ⟨y.base, ⟨hidx _, by rwa [ha]⟩, rfl⟩, ?_⟩
        rw [← heφ _ (hmem y (hW hy)) _ (hidx _), ha]
      · rintro ⟨j, hj, a, _, ⟨x, ⟨hx, hxW⟩, rfl⟩, rfl⟩
        exact ⟨_, hxW, heφ j hj x hx a⟩
    rw [he]
    refine isOpen_biUnion fun j hj => isOpen_iUnion fun a => (hl j hj).2.2.2.2.2 a _ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    · exact hV.isOpenEmbedding_subtypeVal.isOpenMap _ ((hopen W).1 hWo j a)
  refine ⟨?_, ?_, ?_, hpe, hopenimg⟩
  · intro y hy
    obtain ⟨a, ha⟩ := hφsurj _ y (hidx y.base)
    set j := idx y.base
    have hj := hmem y hy
    refine ContinuousAt.continuousWithinAt ?_
    have hn : φ j a '' {x | (x : ℂ) ∈ B j} ∈ 𝓝 y :=
      (hφo j a _ (isOpen_ball.preimage continuous_subtype_val) fun x hx => hx).mem_nhds
        ⟨_, hidx y.base, ha⟩
    have heq : e D =ᶠ[𝓝 y] fun y' => lab D j a (q y') := by
      filter_upwards [hn] with y' hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      exact heφ j hj x hx a
    exact (((hl j hj).2.1 a).continuousAt (isOpen_ball.mem_nhds (hidx y.base))
      |>.comp_of_eq hqc.continuousAt rfl).congr heq.symm
  · intro y hy y' hy' h
    have hb : y.base = y'.base := Subtype.ext (by
      have := hpe y hy
      rw [h, hpe y' hy'] at this
      exact this.symm)
    obtain ⟨x, b⟩ := y
    obtain ⟨x', b'⟩ := y'
    obtain rfl : x = x' := hb
    exact congrArg (SheetPoint.mk x) ((hl _ (hmem ⟨x, b⟩ hy)).2.2.2.1 x (hidx x) h)
  · refine subset_antisymm (image_subset_iff.2 fun y hy => ?_) fun z hz => ?_
    · rw [mem_preimage, mem_preimage, hpe y hy]
      exact hy
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (mem_preimage.1 hz)
      obtain ⟨a, ha⟩ := (hl j hj).2.2.2.2.1 (p D z) hzj z rfl
      exact ⟨φ j a ⟨p D z, hBV j hzj⟩, mem_biUnion (x := j) hj hzj,
        (heφ j hj ⟨p D z, hBV j hzj⟩ hzj a).trans ha⟩

end StableMappingClass.Moduli
