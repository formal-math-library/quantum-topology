import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complete simplicial fans

Finitely many simplicial cones of full dimension in a finite-dimensional space, spanned by vectors
`a i`, whose interiors are disjoint and in which every ridge of a cone lies in a second cone, form a
complete fan: the map `z ↦ ∑ i, z i • a i` is a bijection from the non-negative coefficient vectors
supported in one of the cones onto the space.  The cones around a face fill the space, since their
frontier would have codimension at least two; so the map is open, and an open map that is injective
over a dense set is injective.

## Main results

* `LinearMap.nonempty_open_not_subset_biUnion`: finitely many proper subspaces contain no non-empty
  open set.
* `Fan.injOn_and_surjOn_of_ridges`: the theorem on complete fans.
-/

open Set Topology Module Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A non-empty open set is not covered by finitely many proper subspaces. -/
theorem LinearMap.nonempty_open_not_subset_biUnion {ι : Type*} (P : Finset ι)
    (V : ι → Submodule ℝ E) (hV : ∀ i ∈ P, V i ≠ ⊤) {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, ∀ i ∈ P, x ∉ V i := by
  classical
  by_contra! hcon
  have hint : interior (⋃ i ∈ P, (V i : Set E)) = ∅ := by
    clear hcon
    induction P using Finset.induction_on with
    | empty => simp
    | insert i P _ ih =>
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
        (V i).closed_of_finiteDimensional (ih fun j hj => hV j (Finset.mem_insert_of_mem hj))]
      by_contra h
      exact hV i (Finset.mem_insert_self i P)
        ((V i).eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.2 h))
  obtain ⟨x, hx⟩ := hne
  exact eq_empty_iff_forall_notMem.1 hint x
    (interior_maximal (fun y hy => by
      obtain ⟨i, hi, hyi⟩ := hcon y hy
      exact mem_biUnion hi hyi) hU hx)

namespace Fan

variable {W : Type*} [Fintype W] {a : W → E} {σ : Finset W}

/-- Coordinates on a cone of full dimension: a linear right inverse of `z ↦ ∑ i, z i • a i` with
values in the vectors supported in the cone, which is unique there. -/
theorem exists_coordinates (hcard : σ.card = finrank ℝ E)
    (hind : ∀ z : W → ℝ, (∀ i ∉ σ, z i = 0) → ∑ i, z i • a i = 0 → z = 0) :
    ∃ R : E →L[ℝ] W → ℝ, (∀ w, ∑ i, R w i • a i = w) ∧ (∀ w, ∀ i ∉ σ, R w i = 0) ∧
      ∀ z : W → ℝ, (∀ i ∉ σ, z i = 0) → R (∑ i, z i • a i) = z := by
  classical
  let j : (σ → ℝ) →ₗ[ℝ] W → ℝ :=
    { toFun := fun u i => if h : i ∈ σ then u ⟨i, h⟩ else 0
      map_add' := fun u v => by ext i; by_cases h : i ∈ σ <;> simp [h]
      map_smul' := fun c u => by ext i; by_cases h : i ∈ σ <;> simp [h] }
  have hj : ∀ u, ∀ i ∉ σ, j u i = 0 := fun u i hi => dif_neg hi
  have hinj : Function.Injective ((Fintype.linearCombination ℝ a).comp j) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => funext fun i => ?_
    have h := congrFun (hind (j u) (hj u) (by simpa [Fintype.linearCombination_apply] using hu)) i
    simpa [j] using h
  let e := LinearEquiv.ofInjectiveOfFinrankEq ((Fintype.linearCombination ℝ a).comp j) hinj
    (by simp [hcard])
  have he : ∀ u, e u = ∑ i, j u i • a i := fun u =>
    Fintype.linearCombination_apply ℝ a (j u)
  refine ⟨(j.comp e.symm.toLinearMap).toContinuousLinearMap, fun w => ?_,
    fun w => hj _, fun z hz => ?_⟩
  · exact (he _).symm.trans (e.apply_symm_apply w)
  · have hz' : j (fun i : σ => z i) = z := funext fun i => by
      by_cases h : i ∈ σ <;> simp [j, h, hz i]
    change j (e.symm _) = z
    conv_lhs => rw [← hz', ← he, e.symm_apply_apply]
    exact hz'

/-- **Complete fans.** Cones of full dimension with independent generators and disjoint interiors,
in which every ridge is shared, cover the space, and no point lies in two of them with different
coefficients. -/
theorem injOn_and_surjOn_of_ridges [DecidableEq W] (a : W → E) (S : Finset (Finset W))
    (hne : S.Nonempty) (hcard : ∀ σ ∈ S, σ.card = finrank ℝ E)
    (hind : ∀ σ ∈ S, ∀ z : W → ℝ, (∀ i ∉ σ, z i = 0) → ∑ i, z i • a i = 0 → z = 0)
    (hdisj : ∀ σ ∈ S, ∀ τ ∈ S, ∀ y z : W → ℝ, (∀ i ∈ σ, 0 < y i) → (∀ i ∉ σ, y i = 0) →
      (∀ i ∈ τ, 0 < z i) → (∀ i ∉ τ, z i = 0) → ∑ i, y i • a i = ∑ i, z i • a i → σ = τ)
    (hridge : ∀ σ ∈ S, ∀ i ∈ σ, ∃ τ ∈ S, τ ≠ σ ∧ σ.erase i ⊆ τ) :
    InjOn (fun z : W → ℝ => ∑ i, z i • a i)
        {z | (∀ i, 0 ≤ z i) ∧ ∃ σ ∈ S, ∀ i ∉ σ, z i = 0} ∧
      SurjOn (fun z : W → ℝ => ∑ i, z i • a i)
        {z | (∀ i, 0 ≤ z i) ∧ ∃ σ ∈ S, ∀ i ∉ σ, z i = 0} univ := by
  classical
  choose R hR hR0 hRu using fun σ : S => exists_coordinates (hcard σ σ.2) (hind σ σ.2)
  -- the second cone at a ridge is on the other side
  have opposite : ∀ (σ τ : S), ∀ i ∈ σ.1, τ ≠ σ → σ.1.erase i ⊆ τ.1 →
      ∃ b ∉ σ.1, τ.1 = insert b (σ.1.erase i) ∧ R σ (a b) i < 0 := by
    intro σ τ i hi hne' hsub
    obtain ⟨b, hb, hτ⟩ : ∃ b ∉ σ.1.erase i, insert b (σ.1.erase i) = τ.1 :=
      Finset.exists_eq_insert_iff.2 ⟨hsub, by
        rw [Finset.card_erase_add_one hi, hcard σ σ.2, hcard τ τ.2]⟩
    have hbσ : b ∉ σ.1 := fun h => by
      obtain rfl : b = i := by_contra fun hbi => hb (Finset.mem_erase.2 ⟨hbi, h⟩)
      exact hne' (Subtype.ext (by rw [← hτ, Finset.insert_erase hi]))
    refine ⟨b, hbσ, hτ.symm, ?_⟩
    set c := R σ (a b) with hc
    have hib : i ≠ b := fun h => hbσ (h ▸ hi)
    rcases lt_trichotomy (c i) 0 with h | h | h
    · exact h
    · -- the generators of the second cone would be dependent
      have h0 := hind τ τ.2 (c - Pi.single b 1) (fun l hl => ?_) ?_
      · have := congrFun h0 b
        simp [hc, hR0 σ _ b hbσ] at this
      · rw [← hτ] at hl
        have hlb : l ≠ b := fun e => hl (e ▸ Finset.mem_insert_self _ _)
        by_cases hlσ : l ∈ σ.1
        · obtain rfl : l = i := by_contra fun e =>
            hl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e, hlσ⟩))
          simp [h, hlb]
        · simp [hc, hR0 σ _ l hlσ, hlb]
      · simp [sub_smul, Finset.sum_sub_distrib, hc, hR, Pi.single_apply, ite_smul]
    · -- the two cones would overlap
      obtain ⟨ε, hε, hεp⟩ : ∃ ε > (0 : ℝ), ∀ l : W, 0 < 1 + ε * c l := by
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l : W, 0 < 1 + ε * c l :=
          eventually_all.2 fun l => eventually_nhdsWithin_of_eventually_nhds
            ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
              |>.eventually_const_lt (by simp))
        exact ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists.imp fun e he => he
      let r : W → ℝ := fun l => if l ∈ σ.1.erase i then 1 else 0
      refine (hne' (Subtype.ext (hdisj σ σ.2 τ τ.2 (r + ε • c) (r + ε • Pi.single b 1)
        (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_) ?_)).symm).elim
      · rcases eq_or_ne l i with rfl | hli
        · simpa [r] using mul_pos hε h
        · simpa [r, hl, hli] using hεp l
      · simp [r, hl, hc, hR0 σ _ l hl]
      · rw [← hτ] at hl
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rw [if_neg hb, Pi.single_eq_same]
          simpa using hε
        · rw [if_pos hl, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hb)]
          simp
      · rw [← hτ] at hl
        simp only [Finset.mem_insert, not_or] at hl
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [if_neg hl.2, Pi.single_eq_of_ne hl.1]
        simp
      · simp [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hc, hR,
          Pi.single_apply, ite_smul]
  -- the cones around a face fill the space
  have fill : ∀ F : Finset W, (∃ σ ∈ S, F ⊆ σ) → ∀ w : E,
      ∃ σ : S, F ⊆ σ.1 ∧ ∀ i ∉ F, 0 ≤ R σ w i := by
    intro F hF
    set C := ⋃ σ : {σ : S // F ⊆ σ.1}, {w : E | ∀ i ∉ F, 0 ≤ R σ.1 w i} with hCdef
    have hCc : IsClosed C := isClosed_iUnion_of_finite fun σ => by
      simp only [ofPred_forall]
      exact isClosed_biInter fun i _ => isClosed_le continuous_const
        ((continuous_apply i).comp (R σ.1).continuous)
    have hnear : ∀ (σ : S), F ⊆ σ.1 → ∀ p : E, (∀ i ∈ σ.1, i ∉ F → 0 < R σ p i) →
        C ∈ 𝓝 p := fun σ hσ p hp => by
      have : ∀ᶠ w in 𝓝 p, ∀ i ∉ F, 0 ≤ R σ w i := eventually_all.2 fun i => by
        by_cases hi : i ∈ σ.1 ∧ i ∉ F
        · exact ((((continuous_apply i).comp (R σ).continuous).tendsto p).eventually_const_lt
            (hp i hi.1 hi.2)).mono fun w hw _ => hw.le
        · exact Eventually.of_forall fun w hiF => (hR0 σ w i fun h => hi ⟨h, hiF⟩).ge
      exact this.mono fun w hw => mem_iUnion.2 ⟨⟨σ, hσ⟩, hw⟩
    obtain ⟨σ₀, hσ₀, hFσ₀⟩ := hF
    obtain ⟨p₀, hp₀⟩ : (interior C).Nonempty := by
      let p := ∑ i, (if i ∈ σ₀ then (1 : ℝ) else 0) • a i
      refine ⟨p, mem_interior_iff_mem_nhds.2 (hnear ⟨σ₀, hσ₀⟩ hFσ₀ p fun i hi _ => ?_)⟩
      rw [hRu ⟨σ₀, hσ₀⟩ (fun i => if i ∈ σ₀ then (1 : ℝ) else 0) fun i hi => if_neg hi]
      simp [hi]
    suffices hC : C = univ by
      intro w
      obtain ⟨σ, hσ⟩ := mem_iUnion.1 (hC.symm ▸ mem_univ w : w ∈ C)
      exact ⟨σ.1, σ.2, hσ⟩
    -- the frontier has codimension two
    let P : Finset (Finset W) :=
      (S.biUnion Finset.powerset).filter fun q => q.card + 2 ≤ finrank ℝ E
    have hfr : ∀ p ∈ C, p ∉ interior C → ∃ q ∈ P, p ∈ Submodule.span ℝ (a '' (q : Set W)) := by
      intro p hpC hp
      obtain ⟨⟨σ, hFσ⟩, hpσ⟩ := mem_iUnion.1 hpC
      let Z := σ.1.filter fun i => i ∉ F ∧ R σ p i = 0
      have hpos : ∀ i ∈ σ.1, i ∉ F → i ∉ Z → 0 < R σ p i := fun i hi hiF hiZ =>
        lt_of_le_of_ne (hpσ i hiF) fun h => hiZ (Finset.mem_filter.2 ⟨hi, hiF, h.symm⟩)
      rcases Nat.lt_or_ge 1 Z.card with h2 | h2
      · refine ⟨σ.1 \ Z, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
          ⟨σ.1, σ.2, Finset.mem_powerset.2 Finset.sdiff_subset⟩, ?_⟩, ?_⟩
        · have hZσ : Z ⊆ σ.1 := Finset.filter_subset _ _
          have := Finset.card_le_card hZσ
          have := Finset.card_sdiff_of_subset hZσ
          rw [hcard σ σ.2] at *
          change (σ.1 \ Z).card + 2 ≤ _
          omega
        · rw [← hR σ p]
          refine Submodule.sum_mem _ fun i _ => ?_
          by_cases hi : i ∈ σ.1 \ Z
          · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem a hi))
          · have : R σ p i = 0 := by
              by_cases hiσ : i ∈ σ.1
              · exact (Finset.mem_filter.1 (not_not.1 fun h => hi (Finset.mem_sdiff.2
                    ⟨hiσ, h⟩))).2.2
              · exact hR0 σ p i hiσ
            simp [this]
      exfalso
      refine hp (mem_interior_iff_mem_nhds.2 ?_)
      rcases Finset.card_le_one.1 h2 |> fun h => (Z.eq_empty_or_nonempty).imp id
        (fun ⟨i, hi⟩ => (⟨i, hi, fun l hl => h l hl i hi⟩ : ∃ i ∈ Z, ∀ l ∈ Z, l = i)) with
        hZ0 | ⟨i, hiZ, hZ1⟩
      · exact hnear σ hFσ p fun i hi hiF => hpos i hi hiF (by simp [hZ0])
      obtain ⟨hi, hiF, hi0⟩ := Finset.mem_filter.1 hiZ
      obtain ⟨τ, hτS, hne', hsub⟩ := hridge σ σ.2 i hi
      set τ' : S := ⟨τ, hτS⟩
      obtain ⟨b, hb, hτ, hc⟩ := opposite σ τ' i hi (fun e => hne' (congrArg Subtype.val e)) hsub
      have hFτ : F ⊆ τ'.1 := fun l hl =>
        hsub (Finset.mem_erase.2 ⟨fun e => hiF (e ▸ hl), hFσ hl⟩)
      have hsupp : ∀ l ∉ τ'.1, R σ p l = 0 := fun l hl => by
        rcases eq_or_ne l i with rfl | hli
        · exact hi0
        · exact hR0 σ p l fun h => hl (hsub (Finset.mem_erase.2 ⟨hli, h⟩))
      have hτp : R τ' p = R σ p := by
        conv_lhs => rw [← hR σ p, hRu τ' _ hsupp]
      have hσw : ∀ w, R σ w i = R τ' w b * R σ (a b) i := fun w => by
        let z : W → ℝ := R τ' w - R τ' w b • Pi.single b 1 + R τ' w b • R σ (a b)
        have hz : ∑ l, z l • a l = w := by
          simp [z, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul,
            ← Finset.smul_sum, hR, Pi.single_apply, ite_smul]
        have hzσ : ∀ l ∉ σ.1, z l = 0 := fun l hl => by
          rcases eq_or_ne l b with rfl | hlb
          · simp [z, hR0 σ _ l hl]
          · have : R τ' w l = 0 := hR0 τ' w l fun h => by
              rw [hτ, Finset.mem_insert] at h
              exact hl (Finset.mem_of_mem_erase (h.resolve_left hlb))
            simp [z, hlb, this, hR0 σ _ l hl]
        rw [← hz, hRu σ z hzσ]
        have hτi : R τ' w i = 0 := hR0 τ' w i fun h => by
          rw [hτ, Finset.mem_insert] at h
          exact h.elim (fun e => hb (e ▸ hi)) fun e => Finset.notMem_erase i _ e
        have hib : i ≠ b := fun e => hb (e ▸ hi)
        rw [hz]
        simp [z, hτi, hib]
      have hev : ∀ᶠ w in 𝓝 p, ∀ l ∉ F,
          (l ≠ i → 0 ≤ R σ w l) ∧ (l ≠ b → 0 ≤ R τ' w l) := eventually_all.2 fun l => by
        by_cases hl : l ∈ σ.1 ∧ l ∉ F ∧ l ≠ i
        · have hpl := hpos l hl.1 hl.2.1 fun h => hl.2.2 (hZ1 l h)
          filter_upwards [(((continuous_apply l).comp (R σ).continuous).tendsto p)
              |>.eventually_const_lt
            hpl, (((continuous_apply l).comp (R τ').continuous).tendsto p).eventually_const_lt
            (show 0 < R τ' p l by rwa [hτp])] with w h₁ h₂ _
          exact ⟨fun _ => h₁.le, fun _ => h₂.le⟩
        · refine Eventually.of_forall fun w hlF => ⟨fun hli => (hR0 σ w l fun h =>
            hl ⟨h, hlF, hli⟩).ge, fun hlb => (hR0 τ' w l fun h => ?_).ge⟩
          rw [hτ, Finset.mem_insert] at h
          obtain ⟨hli, hlσ⟩ := Finset.mem_erase.1 (h.resolve_left hlb)
          exact hl ⟨hlσ, hlF, hli⟩
      filter_upwards [hev] with w hw
      rcases le_or_gt 0 (R σ w i) with h | h
      · refine mem_iUnion.2 ⟨⟨σ, hFσ⟩, fun l hl => ?_⟩
        rcases eq_or_ne l i with rfl | hli
        exacts [h, (hw l hl).1 hli]
      · refine mem_iUnion.2 ⟨⟨τ', hFτ⟩, fun l hl => ?_⟩
        rcases eq_or_ne l b with rfl | hlb
        · rw [hσw] at h
          exact (pos_of_mul_neg_left h hc.le).le
        · exact (hw l hl).2 hlb
    by_contra hC
    obtain ⟨z, hz, hzP⟩ := LinearMap.nonempty_open_not_subset_biUnion P
      (fun q => Submodule.span ℝ (a '' (q : Set W)) ⊔ Submodule.span ℝ {p₀})
      (fun q hq hbot => by
        have h1 := Submodule.finrank_add_le_finrank_add_finrank
          (Submodule.span ℝ (a '' (q : Set W))) (Submodule.span ℝ {p₀})
        rw [hbot, finrank_top] at h1
        have h2 : finrank ℝ (Submodule.span ℝ (a '' (q : Set W))) ≤ q.card := by
          rw [← Finset.coe_image]
          exact (finrank_span_finset_le_card _).trans Finset.card_image_le
        have h3 : finrank ℝ (Submodule.span ℝ ({p₀} : Set E)) ≤ 1 :=
          (finrank_span_le_card _).trans (by simp)
        have := (Finset.mem_filter.1 hq).2
        omega)
      hCc.isOpen_compl (nonempty_compl.2 hC)
    obtain ⟨x, hxseg, hxC, hxi⟩ : ∃ x ∈ segment ℝ p₀ z, x ∈ C ∧ x ∉ interior C := by
      by_contra! h
      obtain ⟨x, -, hxi, hxC⟩ := (convex_segment p₀ z).isPreconnected (interior C) Cᶜ
        isOpen_interior hCc.isOpen_compl
        (fun x hx => (em (x ∈ C)).imp (h x hx) id)
        ⟨p₀, left_mem_segment ℝ p₀ z, hp₀⟩ ⟨z, right_mem_segment ℝ p₀ z, hz⟩
      exact hxC (interior_subset hxi)
    obtain ⟨q, hq, hxq⟩ := hfr x hxC hxi
    obtain ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩ := hxseg
    rcases ht₂.eq_or_lt with rfl | ht₂
    · exact hxi (by simpa [show t₁ = 1 by linarith] using hp₀)
    refine hzP q hq ?_
    have hp₀V : p₀ ∈ Submodule.span ℝ (a '' (q : Set W)) ⊔ Submodule.span ℝ {p₀} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self p₀)
    rw [← inv_smul_smul₀ ht₂.ne' z, ← add_sub_cancel_left (t₁ • p₀) (t₂ • z)]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hxq)
      (Submodule.smul_mem _ _ hp₀V))
  refine ⟨?_, fun w _ => ?_⟩
  swap
  · obtain ⟨σ, -, hσ⟩ := fill ∅ ⟨_, hne.choose_spec, Finset.empty_subset _⟩ w
    exact ⟨R σ w, ⟨fun i => hσ i (Finset.notMem_empty i), σ.1, σ.2, hR0 σ w⟩, hR σ w⟩
  -- injectivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (σ : S) (v : E), ‖R σ v‖ ≤ c * ‖v‖ :=
    ⟨∑ σ, ‖R σ‖, fun σ v => ((R σ).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun τ _ => norm_nonneg (R τ)) (Finset.mem_univ σ)) (norm_nonneg v))⟩
  rintro y ⟨hy0, σy, hσy, hyσ⟩ z ⟨hz0, σz, hσz, hzσ⟩ (hyz : ∑ i, y i • a i = ∑ i, z i • a i)
  -- near a point with non-negative coefficients, every displacement stays in the cones
  have lift : ∀ y : W → ℝ, (∀ i, 0 ≤ y i) → (∃ σ ∈ S, ∀ i ∉ σ, y i = 0) → ∀ᶠ v in 𝓝 (0 : E),
      ∃ σ : S, (∀ i, 0 ≤ y i + R σ v i) ∧ (∀ i ∉ σ.1, y i = 0) := by
    intro y hy ⟨σ', hσ', hyσ'⟩
    have hev : ∀ᶠ v in 𝓝 (0 : E), ∀ (σ : S) (i : W), 0 < y i → 0 ≤ y i + R σ v i :=
      eventually_all.2 fun σ => eventually_all.2 fun i => by
        by_cases hi : 0 < y i
        · exact ((((continuous_const.add ((continuous_apply i).comp (R σ).continuous))).tendsto
            (0 : E)).eventually_const_lt (by simpa using hi)).mono fun v hv _ => hv.le
        · exact Eventually.of_forall fun v h => absurd h hi
    filter_upwards [hev] with v hv
    obtain ⟨σ, hsub, hσ⟩ := fill (Finset.univ.filter fun i => 0 < y i) ⟨σ', hσ', fun i hi =>
      by_contra fun h => (Finset.mem_filter.1 hi).2.ne' (hyσ' i h)⟩ v
    refine ⟨σ, fun i => ?_, fun i hi => le_antisymm (not_lt.1 fun h =>
        hi (hsub (by simp [h]))) (hy i)⟩
    by_cases hi : 0 < y i
    · exact hv σ i hi
    · exact add_nonneg (hy i) (hσ i (by simp [hi]))
  by_contra hne'
  let Q : Finset (Finset W) :=
    (S.biUnion Finset.powerset).filter fun q => q.card < finrank ℝ E
  have hd : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
  obtain ⟨V, hV, hVo, h0V⟩ := mem_nhds_iff.1 <| ((lift y hy0 ⟨σy, hσy, hyσ⟩).and
    ((lift z hz0 ⟨σz, hσz, hzσ⟩).and (show ∀ᶠ v in 𝓝 (0 : E), 2 * |c| * ‖v‖ < ‖y - z‖ from
      ((continuous_const.mul continuous_norm).tendsto (0 : E)).eventually_lt_const
        (by simpa using hd))))
  set p := ∑ i, y i • a i
  obtain ⟨_, ⟨v, hv, rfl⟩, hgen⟩ := LinearMap.nonempty_open_not_subset_biUnion Q
    (fun q => Submodule.span ℝ (a '' (q : Set W)))
    (fun q hq htop => by
      have h2 : finrank ℝ (Submodule.span ℝ (a '' (q : Set W))) ≤ q.card := by
        rw [← Finset.coe_image]
        exact (finrank_span_finset_le_card _).trans Finset.card_image_le
      rw [htop, finrank_top] at h2
      exact absurd (Finset.mem_filter.1 hq).2 (not_lt.2 h2))
    ((Homeomorph.addLeft p).isOpenMap V hVo) ⟨p + 0, mem_image_of_mem _ h0V⟩
  obtain ⟨⟨σ, hσ, hyσ'⟩, ⟨τ, hτ, hzτ⟩, hsmall⟩ := hV hv
  have hval : ∀ (u : W → ℝ) (ρ : S), ∑ i, (u + R ρ v) i • a i = (∑ i, u i • a i) + v :=
    fun u ρ => by simp [add_smul, Finset.sum_add_distrib, hR]
  have hgen' : ∀ (u : W → ℝ) (ρ : S), (∀ i ∉ ρ.1, u i = 0) → (∀ i, 0 ≤ u i + R ρ v i) →
      ∑ i, u i • a i = p → ∀ i ∈ ρ.1, 0 < u i + R ρ v i := by
    intro u ρ hu hpos hup i hi
    refine lt_of_le_of_ne (hpos i) fun h0 => hgen (ρ.1.erase i) (Finset.mem_filter.2
      ⟨Finset.mem_biUnion.2 ⟨ρ.1, ρ.2, Finset.mem_powerset.2 (Finset.erase_subset _ _)⟩,
        (Finset.card_erase_lt_of_mem hi).trans_eq (hcard ρ ρ.2)⟩) ?_
    change p + v ∈ _
    rw [← hup, ← hval u ρ]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hl : l ∈ ρ.1.erase i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem a hl))
    · have : (u + R ρ v) l = 0 := by
        by_cases hlρ : l ∈ ρ.1
        · obtain rfl : l = i := by_contra fun e => hl (Finset.mem_erase.2 ⟨e, hlρ⟩)
          exact h0.symm
        · simp [hu l hlρ, hR0 ρ v l hlρ]
      simp [this]
  have h1 : ∀ i ∉ σ.1, (y + R σ v) i = 0 := fun i hi => by simp [hyσ' i hi, hR0 σ v i hi]
  have h2 : ∀ i ∉ τ.1, (z + R τ v) i = 0 := fun i hi => by simp [hzτ i hi, hR0 τ v i hi]
  have heq : ∑ i, (y + R σ v) i • a i = ∑ i, (z + R τ v) i • a i := by
    rw [hval, hval]; exact congrArg (· + v) hyz
  obtain rfl : σ = τ := Subtype.ext (hdisj σ σ.2 τ τ.2 _ _ (hgen' y σ hyσ' hσ rfl) h1
    (hgen' z τ hzτ hτ hyz.symm) h2 heq)
  have := hRu σ _ h1
  rw [heq, hRu σ _ h2] at this
  exact hne' (add_right_cancel this).symm

end Fan
