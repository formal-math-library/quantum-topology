/-
The complement of the middle of a collar retracts to the piece off the collar.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# The complement of the middle of a collar

A compact space is the union of a closed annulus and a compact piece which meet in the two ends
of the annulus.  The open collar of a height function is an open embedding, and the complement of
its middle retracts onto the piece by sliding along the annulus to the nearer end, by a homotopy
fixing the piece; the two sides of the collar go to the two ends.

## Main results

* `StableMappingClass.isOpenEmbedding_collar`: the collar;
* `StableMappingClass.exists_retraction`: the retraction.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace StableMappingClass

variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  {L : C(Circle × Icc (0 : ℝ) 1, S)} {j : C(W, S)} {ψ : ℝ → Icc (0 : ℝ) 1}

/-- The open collar of an increasing height between the ends is an open embedding. -/
theorem isOpenEmbedding_collar [T2Space S] [CompactSpace W] (hL : Injective L)
    (hcov : range L ∪ range j = univ)
    (hmem : ∀ p, L p ∈ range j ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1)
    (hψ : Continuous ψ) (hψm : StrictMono ψ) (hψI : ∀ s, (ψ s : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsOpenEmbedding fun z : Circle × ℝ => L (z.1, ψ z.2) := by
  have hLe : IsClosedEmbedding L := L.continuous.isClosedEmbedding hL
  let t : ℝ → ℝ := fun s => (ψ s : ℝ)
  have ht : IsOpenEmbedding t := by
    have hc : Continuous t := continuous_subtype_val.comp hψ
    have hr : IsOpen (range t) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨s, rfl⟩
      refine Filter.mem_of_superset (Ioo_mem_nhds (a := t (s - 1)) (b := t (s + 1))
        (hψm (sub_one_lt s)) (hψm (lt_add_one s))) fun y hy => ?_
      obtain ⟨x, -, hx⟩ := intermediate_value_Ioo (by linarith) hc.continuousOn hy
      exact ⟨x, hx⟩
    refine ⟨?_, hr⟩
    refine StrictMono.isEmbedding_of_ordConnected (fun a b hab => hψm hab) ?_
    exact (isPreconnected_range hc).ordConnected
  have hψe : IsOpenEmbedding ψ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hψ hψm.injective fun A hA => ?_
    have : ψ '' A = Subtype.val ⁻¹' (t '' A) := Set.ext fun x =>
      ⟨fun ⟨s, hs, hx⟩ => ⟨s, hs, congrArg Subtype.val hx⟩,
        fun ⟨s, hs, hx⟩ => ⟨s, hs, Subtype.ext hx⟩⟩
    rw [this]
    exact (ht.isOpenMap A hA).preimage continuous_subtype_val
  have hP : IsOpenEmbedding (Prod.map id ψ : Circle × ℝ → Circle × Icc (0 : ℝ) 1) :=
    IsOpenEmbedding.id.prodMap hψe
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (L.continuous.comp hP.continuous)
    (hL.comp hP.injective) fun A hA => ?_
  set V := (Prod.map id ψ : Circle × ℝ → Circle × Icc (0 : ℝ) 1) '' A with hV
  have h : (fun z : Circle × ℝ => L (z.1, ψ z.2)) '' A = (range j ∪ L '' Vᶜ)ᶜ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩ (hx | ⟨p, hp, hx⟩)
      · exact ((hmem _).1 hx).elim (hψI z.2).1.ne' (hψI z.2).2.ne
      · exact hp (hL hx ▸ ⟨z, hz, rfl⟩)
    · intro hx
      simp only [mem_compl_iff, mem_union, not_or] at hx
      obtain ⟨p, rfl⟩ := ((hcov.symm ▸ mem_univ x : x ∈ range L ∪ range j).resolve_right hx.1)
      by_cases hp : p ∈ V
      · obtain ⟨z, hz, rfl⟩ := hp
        exact ⟨z, hz, rfl⟩
      · exact (hx.2 ⟨p, hp, rfl⟩).elim
  show IsOpen ((fun z : Circle × ℝ => L (z.1, ψ z.2)) '' A)
  rw [h]
  exact ((isCompact_range j.continuous).isClosed.union
    (hLe.isClosedMap _ (hP.isOpenMap A hA).isClosed_compl)).isOpen_compl

/-- **The retraction.**  The complement of the middle of the collar is path connected and retracts
onto the piece by a homotopy fixing the piece, the sides of the collar going to the ends; the
paths it gives from the piece to the sides stay outside the inner collar. -/
theorem exists_retraction [T2Space S] [CompactSpace W] [PathConnectedSpace W] (hL : Injective L)
    (hj : Injective j) (hcov : range L ∪ range j = univ)
    (hmem : ∀ p, L p ∈ range j ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1)
    {i₁ i₀ : C(Circle, W)} (hi : ∀ z, j (i₁ z) = L (z, ⊤) ∧ j (i₀ z) = L (z, ⊥))
    (hψm : StrictMono ψ) (hψI : ∀ s, (ψ s : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hψ₀ : (ψ 0 : ℝ) = 1 / 2) (U : Set S)
    (hcut : Uᶜ = (fun z : Circle × ℝ => L (z.1, ψ z.2)) '' {z : Circle × ℝ | z.2 = 0}) :
    IsOpen U ∧ IsPathConnected U ∧ ∃ (ip im : C(Circle, U)) (jU : C(W, U)) (r : C(U, W)),
      (∀ z, (ip z : S) = L (z, ψ 1)) ∧ (∀ z, (im z : S) = L (z, ψ (-1))) ∧
      (∀ w, (jU w : S) = j w) ∧ r.comp jU = ContinuousMap.id W ∧
      r.comp ip = i₁ ∧ r.comp im = i₀ ∧
      (∀ w, (jU.comp r).HomotopicRel (ContinuousMap.id U) {jU w}) ∧
      ∀ w, ∃ (δp : Path (jU w) (ip 1)) (δm : Path (jU w) (im 1)),
        ∀ t, ((δp t : S) ∈ range j ∪ L '' {p | p.2 ≤ ψ (-1) ∨ ψ 1 ≤ p.2}) ∧
          ((δm t : S) ∈ range j ∪ L '' {p | p.2 ≤ ψ (-1) ∨ ψ 1 ≤ p.2}) := by
  classical
  have hLe : IsClosedEmbedding L := L.continuous.isClosedEmbedding hL
  have hje : IsClosedEmbedding j := j.continuous.isClosedEmbedding hj
  have hmid : ∀ x, x ∈ U ↔ ∀ z : Circle, x ≠ L (z, ψ 0) := by
    intro x
    rw [← notMem_compl_iff, hcut]
    refine ⟨fun h z hx => h ⟨(z, 0), rfl, hx.symm⟩, fun h => ?_⟩
    rintro ⟨⟨z, s⟩, (rfl : s = 0), hx⟩
    exact h z hx.symm
  have hUo : IsOpen U := by
    rw [← isClosed_compl_iff, hcut,
      show (fun z : Circle × ℝ => L (z.1, ψ z.2)) '' {z : Circle × ℝ | z.2 = 0} =
        range fun z : Circle => L (z, ψ 0) from Set.ext fun x =>
          ⟨fun ⟨⟨z, s⟩, (hs : s = 0), hx⟩ => ⟨z, hs ▸ hx⟩, fun ⟨z, hz⟩ => ⟨(z, 0), rfl, hz⟩⟩]
    exact (isCompact_range (L.continuous.comp (Continuous.prodMk_left _))).isClosed
  have hLU : ∀ p : Circle × Icc (0 : ℝ) 1, L p ∈ U ↔ (p.2 : ℝ) ≠ 1 / 2 := fun p => by
    rw [hmid]
    refine ⟨fun h hp => h p.1 (congrArg L (Prod.ext rfl (Subtype.ext (hp.trans hψ₀.symm)))),
      fun h z hx => h ?_⟩
    rw [hL hx, hψ₀]
  have hjU : ∀ w, j w ∈ U := fun w => (hmid _).2 fun z hz => by
    rcases (hmem _).1 ⟨w, hz⟩ with h | h
    · exact (hψI 0).1.ne' h
    · exact (hψI 0).2.ne h
  obtain ⟨w₀⟩ : Nonempty W := ⟨i₁ 1⟩
  have : Nonempty W := ⟨w₀⟩
  -- the homotopy
  let P : U → Circle × Icc (0 : ℝ) 1 := fun x => invFun L (x : S)
  have hP : ∀ {x : U}, (x : S) ∈ range L → L (P x) = x := fun h => invFun_eq h
  have hPu : ∀ {x : U} {p}, L p = x → P x = p := fun h => by
    show invFun L _ = _
    rw [← h, leftInverse_invFun hL]
  let up : ℝ → Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun τ p =>
    (p.1, projIcc 0 1 zero_le_one (1 - τ * (1 - p.2)))
  let down : ℝ → Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun τ p =>
    (p.1, projIcc 0 1 zero_le_one (τ * p.2))
  have hup : ∀ (τ : I) (p : Circle × Icc (0 : ℝ) 1),
      ((up τ p).2 : ℝ) = 1 - τ * (1 - p.2) := fun τ p => by
    refine congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨?_, ?_⟩)
    · nlinarith [τ.2.1, τ.2.2, p.2.2.1, p.2.2.2]
    · nlinarith [τ.2.1, p.2.2.2]
  have hdown : ∀ (τ : I) (p : Circle × Icc (0 : ℝ) 1), ((down τ p).2 : ℝ) = τ * p.2 := fun τ p =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨mul_nonneg τ.2.1 p.2.2.1, mul_le_one₀ τ.2.2 p.2.2.1 p.2.2.2⟩)
  let h : I × U → S := fun q =>
    if (q.2 : S) ∈ range j then q.2
    else if 1 / 2 < ((P q.2).2 : ℝ) then L (up q.1 (P q.2)) else L (down q.1 (P q.2))
  have hnot : ∀ {x : U}, (x : S) ∉ range j → ∃ p, L p = x ∧ P x = p := fun {x} hx =>
    let ⟨p, hp⟩ := (hcov.symm ▸ mem_univ (x : S) : (x : S) ∈ range L ∪ range j).resolve_right hx
    ⟨p, hp, hPu hp⟩
  have hhU : ∀ q, h q ∈ U := by
    rintro ⟨τ, x⟩
    simp only [h]
    split_ifs with h₁ h₂
    · exact x.2
    · rw [hLU, hup]
      nlinarith [τ.2.1, τ.2.2, (P x).2.2.2]
    · obtain ⟨p, hp, hPp⟩ := hnot h₁
      have hne : (p.2 : ℝ) ≠ 1 / 2 := (hLU p).1 (hp ▸ x.2)
      rw [hPp] at h₂ ⊢
      rw [hLU, hdown]
      nlinarith [τ.2.2, p.2.2.1, lt_of_le_of_ne (not_lt.1 h₂) hne]
  have hjeq : ∀ q : I × U, (q.2 : S) ∈ range j → h q = q.2 := fun q hq => if_pos hq
  have hupeq : ∀ q : I × U, ∀ p, L p = q.2 → 1 / 2 ≤ (p.2 : ℝ) → h q = L (up q.1 p) := by
    rintro ⟨τ, x⟩ p hp hge
    have hgt : 1 / 2 < (p.2 : ℝ) := lt_of_le_of_ne hge fun he => (hLU p).1 (hp ▸ x.2) he.symm
    by_cases hxj : (x : S) ∈ range j
    · rw [hjeq _ hxj]
      rcases (hmem p).1 (hp ▸ hxj) with h0 | h0
      · linarith
      · show (x : S) = L (up τ p)
        rw [← hp]
        refine congrArg L (Prod.ext rfl (Subtype.ext ?_))
        rw [hup, h0]
        ring
    · simp only [h, if_neg hxj, hPu hp, if_pos hgt]
  have hdowneq : ∀ q : I × U, ∀ p, L p = q.2 → (p.2 : ℝ) ≤ 1 / 2 → h q = L (down q.1 p) := by
    rintro ⟨τ, x⟩ p hp hle
    by_cases hxj : (x : S) ∈ range j
    · rw [hjeq _ hxj]
      rcases (hmem p).1 (hp ▸ hxj) with h0 | h0
      · show (x : S) = L (down τ p)
        rw [← hp]
        refine congrArg L (Prod.ext rfl (Subtype.ext ?_))
        rw [hdown, h0]
        ring
      · linarith
    · simp only [h, if_neg hxj, hPu hp, if_neg (not_lt.2 hle)]
  have hhc : Continuous h := by
    let A : Set (I × U) := (fun q => (q.2 : S)) ⁻¹' range j
    let B : Set (I × U) := (fun q => (q.2 : S)) ⁻¹' (L '' {p | 1 / 2 ≤ (p.2 : ℝ)})
    let C : Set (I × U) := (fun q => (q.2 : S)) ⁻¹' (L '' {p | (p.2 : ℝ) ≤ 1 / 2})
    have hq : Continuous fun q : I × U => (q.2 : S) := continuous_subtype_val.comp continuous_snd
    have hPc : ∀ T : Set (I × U), (∀ q ∈ T, (q.2 : S) ∈ range L) →
        ContinuousOn (fun q : I × U => P q.2) T := fun T hT => by
      rw [hLe.isInducing.continuousOn_iff]
      exact hq.continuousOn.congr fun q hqT => hP (hT q hqT)
    have hA : ContinuousOn h A := hq.continuousOn.congr fun q hqA => hjeq q hqA
    have hB : ContinuousOn h B := by
      have hc : Continuous fun q : ℝ × (Circle × Icc (0 : ℝ) 1) => L (up q.1 q.2) := by
        dsimp only [up]
        fun_prop
      refine (hc.comp_continuousOn
        ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (hPc B fun q hqB => image_subset_range _ _ hqB))).congr fun q hqB => ?_
      obtain ⟨p, hp, hpq⟩ := hqB
      show h q = L (up q.1 (P q.2))
      rw [hPu hpq]
      exact hupeq q p hpq hp
    have hC : ContinuousOn h C := by
      have hc : Continuous fun q : ℝ × (Circle × Icc (0 : ℝ) 1) => L (down q.1 q.2) := by
        dsimp only [down]
        fun_prop
      refine (hc.comp_continuousOn
        ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (hPc C fun q hqC => image_subset_range _ _ hqC))).congr fun q hqC => ?_
      obtain ⟨p, hp, hpq⟩ := hqC
      show h q = L (down q.1 (P q.2))
      rw [hPu hpq]
      exact hdowneq q p hpq hp
    have hAB : A ∪ (B ∪ C) = univ := eq_univ_of_forall fun q => by
      rcases (hcov.symm ▸ mem_univ (q.2 : S) : (q.2 : S) ∈ range L ∪ range j) with ⟨p, hp⟩ | hp
      · exact Or.inr ((le_total (1 / 2 : ℝ) p.2).imp (fun hle => ⟨p, hle, hp⟩)
          fun hle => ⟨p, hle, hp⟩)
      · exact Or.inl hp
    have hA' : IsClosed A := hje.isClosed_range.preimage hq
    have hB' : IsClosed B := (hLe.isClosedMap _ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).preimage hq
    have hC' : IsClosed C := (hLe.isClosedMap _ (isClosed_le
      (continuous_subtype_val.comp continuous_snd) continuous_const)).preimage hq
    rw [← continuousOn_univ, ← hAB]
    exact hA.union_of_isClosed (hB.union_of_isClosed hC hB' hC') hA' (hB'.union hC')
  let H : C(I × U, U) := ⟨fun q => ⟨h q, hhU q⟩, hhc.subtype_mk _⟩
  have hzero : ∀ x : U, h (0, x) ∈ range j := fun x => by
    by_cases hxj : (x : S) ∈ range j
    · rwa [hjeq (0, x) hxj]
    obtain ⟨p, hp, -⟩ := hnot hxj
    rcases le_total (1 / 2 : ℝ) p.2 with hle | hle
    · rw [hupeq (0, x) p hp hle, hmem, hup]; simp
    · rw [hdowneq (0, x) p hp hle, hmem, hdown]; simp
  have hone : ∀ x : U, h (1, x) = x := fun x => by
    by_cases hxj : (x : S) ∈ range j
    · exact hjeq (1, x) hxj
    obtain ⟨p, hp, -⟩ := hnot hxj
    rcases le_total (1 / 2 : ℝ) p.2 with hle | hle
    · rw [hupeq (1, x) p hp hle, ← hp]
      exact congrArg L (Prod.ext rfl (Subtype.ext (by rw [hup]; simp)))
    · rw [hdowneq (1, x) p hp hle, ← hp]
      exact congrArg L (Prod.ext rfl (Subtype.ext (by rw [hdown]; simp)))
  let r : C(U, W) := ⟨fun x => invFun j (h (0, x)), by
    rw [hje.isInducing.continuous_iff]
    exact (hhc.comp (Continuous.prodMk_right 0)).congr fun x => (invFun_eq (hzero x)).symm⟩
  have hr : ∀ x, j (r x) = h (0, x) := fun x => invFun_eq (hzero x)
  let jU : C(W, U) := ⟨fun w => ⟨j w, hjU w⟩, j.continuous.subtype_mk _⟩
  have hrj : r.comp jU = ContinuousMap.id W :=
    ContinuousMap.ext fun w => hj ((hr _).trans (hjeq (0, jU w) ⟨w, rfl⟩))
  have hs : ∀ s : ℝ, s ≠ 0 → ∀ z, L (z, ψ s) ∈ U := fun s hs z => (hLU _).2 fun he =>
    hs (hψm.injective (Subtype.ext (he.trans hψ₀.symm)))
  let ip : C(Circle, U) :=
    ⟨fun z => ⟨L (z, ψ 1), hs 1 one_ne_zero z⟩, by fun_prop⟩
  let im : C(Circle, U) :=
    ⟨fun z => ⟨L (z, ψ (-1)), hs (-1) (by norm_num) z⟩, by fun_prop⟩
  have h1 : (1 / 2 : ℝ) ≤ ψ 1 := hψ₀.symm.le.trans (hψm zero_lt_one).le
  have h2 : (ψ (-1) : ℝ) ≤ 1 / 2 :=
    le_trans (hψm (show (-1 : ℝ) < 0 by norm_num)).le hψ₀.le
  have hrp : r.comp ip = i₁ := ContinuousMap.ext fun z => hj <| by
    rw [ContinuousMap.comp_apply, hr, hupeq (0, ip z) (z, ψ 1) rfl h1, (hi z).1]
    exact congrArg L (Prod.ext rfl (Subtype.ext (by rw [hup]; simp)))
  have hrm : r.comp im = i₀ := ContinuousMap.ext fun z => hj <| by
    rw [ContinuousMap.comp_apply, hr, hdowneq (0, im z) (z, ψ (-1)) rfl h2, (hi z).2]
    exact congrArg L (Prod.ext rfl (Subtype.ext (by rw [hdown]; simp)))
  let γ : ∀ x : U, Path (jU (r x)) x := fun x =>
    { toFun := fun τ => H (τ, x)
      continuous_toFun := H.continuous.comp (Continuous.prodMk_left x)
      source' := Subtype.ext (hr x).symm
      target' := Subtype.ext (hone x) }
  refine ⟨hUo, isPathConnected_iff_pathConnectedSpace.2 ⟨⟨jU w₀⟩, fun x y => ?_⟩, ip, im, jU, r,
    fun z => rfl, fun z => rfl, fun w => rfl, hrj, hrp, hrm, fun w => ?_, fun w => ?_⟩
  · exact (Joined.symm ⟨γ x⟩).trans (((PathConnectedSpace.joined (r x) (r y)).map
      jU.continuous).trans ⟨γ y⟩)
  · refine ⟨{ toFun := H
              continuous_toFun := H.continuous
              map_zero_left := fun x => Subtype.ext (hr x).symm
              map_one_left := fun x => Subtype.ext (hone x)
              prop' := fun τ x hx => ?_ }⟩
    rw [mem_singleton_iff] at hx
    subst hx
    refine Subtype.ext ((hjeq (τ, jU w) ⟨w, rfl⟩).trans ?_)
    exact ((hr _).trans (hjeq (0, jU w) ⟨w, rfl⟩)).symm
  · have hge : ∀ τ : I, (ψ 1 : ℝ) ≤ ((up τ (1, ψ 1)).2 : ℝ) := fun τ => by
      rw [hup]
      nlinarith [τ.2.1, τ.2.2, (ψ 1).2.2]
    have hle : ∀ τ : I, ((down τ (1, ψ (-1))).2 : ℝ) ≤ (ψ (-1) : ℝ) := fun τ => by
      rw [hdown]
      exact mul_le_of_le_one_left (ψ (-1)).2.1 τ.2.2
    let q₁ := ((PathConnectedSpace.somePath w (r (ip 1))).map jU.continuous).trans (γ (ip 1))
    let q₀ := ((PathConnectedSpace.somePath w (r (im 1))).map jU.continuous).trans (γ (im 1))
    refine ⟨q₁, q₀, fun t => ⟨?_, ?_⟩⟩
    · rw [Path.trans_apply]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · refine Or.inr ⟨_, Or.inr ?_, (hupeq (_, ip 1) (1, ψ 1) rfl h1).symm⟩
        exact hge _
    · rw [Path.trans_apply]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · refine Or.inr ⟨_, Or.inl ?_, (hdowneq (_, im 1) (1, ψ (-1)) rfl h2).symm⟩
        exact hle _

end StableMappingClass
