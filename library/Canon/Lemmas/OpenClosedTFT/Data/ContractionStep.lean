/-
Contractions of surface data: uniqueness, existence and one pair at a time.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Contraction
import Canon.Lemmas.OpenClosedTFT.Data.FirstReturn

/-!
# Contractions one pair at a time

A contraction of a datum is determined up to isomorphism by the pieces which remain.  Nothing
to glue is a renaming; gluing one pair and contracting the result is a contraction; so
contractions exist.

## Main results

* `OpenClosedTFT.SurfaceDatum.IsContraction.nonempty_iso`.
* `OpenClosedTFT.SurfaceDatum.isContraction_relabel`.
* `OpenClosedTFT.SurfaceDatum.IsContraction.of_glueCircles`,
  `OpenClosedTFT.SurfaceDatum.IsContraction.of_glueIntervals`.
* `OpenClosedTFT.SurfaceDatum.exists_isContraction`.
-/

open Equiv Equiv.Perm Set Function

namespace OpenClosedTFT.SurfaceDatum

variable {γ γ' α α' : Type} {d : SurfaceDatum.{0, 0, 0} γ α}
  {e e' : SurfaceDatum.{0, 0, 0} γ' α'} {gc : Perm γ} {ga : Perm α} {ic : γ' → γ} {ia : α' → α}

/-- Two contractions along the same pairs are isomorphic. -/
theorem IsContraction.nonempty_iso (h : d.IsContraction e gc ga ic ia)
    (h' : d.IsContraction e' gc ga ic ia) : Nonempty (Iso e e') := by
  obtain ⟨q, hq, hc, ha, hker, hp⟩ := h.exists_merge
  obtain ⟨q', hq', hc', ha', hker', hp'⟩ := h'.exists_merge
  let φ : e.Comp → e'.Comp := fun p => q' (surjInv hq p)
  have hφ : ∀ x, φ (q x) = q' x := fun x =>
    (hker' _ _).2 ((hker _ _).1 (surjInv_eq hq _))
  have hbij : Bijective φ := by
    refine ⟨fun p r hpr => ?_, fun p => ?_⟩
    · rw [← surjInv_eq hq p, ← surjInv_eq hq r]
      exact (hker _ _).2 ((hker' _ _).1 hpr)
    · obtain ⟨x, rfl⟩ := hq' p
      exact ⟨q x, hφ x⟩
  have hfib : ∀ x p, q x = p ↔ q' x = φ p := fun x p =>
    ⟨fun e => e ▸ (hφ x).symm, fun e => hbij.1 ((hφ x).trans e)⟩
  have hsucc : e.succ = e'.succ := Equiv.ext fun a => h.injective_intervals
    (ReturnsTo.unique (mem_range_self _) (mem_range_self _) (h.isFirstReturn a)
      (h'.isFirstReturn a))
  have hci : ∀ p, e'.circ ⁻¹' {φ p} = e.circ ⁻¹' {p} := fun p => ext fun c => by
    simp only [mem_preimage, mem_singleton_iff, ← hc, ← hc']
    exact (hfib _ _).symm
  have hai : ∀ p, e'.intv ⁻¹' {φ p} = e.intv ⁻¹' {p} := fun p => ext fun c => by
    simp only [mem_preimage, mem_singleton_iff, ← ha, ← ha']
    exact (hfib _ _).symm
  have hpre : ∀ p, q' ⁻¹' {φ p} = q ⁻¹' {p} := fun p => ext fun x => (hfib x p).symm
  refine ⟨⟨Equiv.ofBijective φ hbij, fun c => ?_, fun a => ?_, hsucc, fun p => ?_, fun p => ?_⟩⟩
  · rw [Equiv.ofBijective_apply, ← hc, hφ, hc']
  · rw [Equiv.ofBijective_apply, ← ha, hφ, ha']
  all_goals
    rw [Equiv.ofBijective_apply]
    obtain ⟨h₁, h₂⟩ := hp p
    obtain ⟨h₁', h₂'⟩ := hp' (φ p)
    rw [hpre] at h₁' h₂'
    simp only [← hfib] at h₁' h₂'
  · rw [h₁', h₁]
  · have hB : e'.boundaryCount (φ p) = e.boundaryCount p := by
      rw [boundaryCount, boundaryCount, hci, hai, hsucc, h₁', ← h₁]
    unfold eulerChar at h₂ h₂'
    omega

/-- Renaming the pieces keeps the Euler characteristics. -/
theorem eulerChar_relabel [Finite α] (ec : γ' ≃ γ) (ea : α' ≃ α)
    (p : (d.relabel ec.symm ea.symm).Comp) :
    (d.relabel ec.symm ea.symm).eulerChar p = d.eulerChar p := by
  have h₁ : ((d.relabel ec.symm ea.symm).circ ⁻¹' {p}).ncard = (d.circ ⁻¹' {p}).ncard := by
    change ((d.circ ∘ ec.symm.symm) ⁻¹' {p}).ncard = _
    rw [symm_symm, preimage_comp, ncard_preimage_of_injective_subset_range ec.injective (by simp)]
  have h₂ : cycleCount (d.relabel ec.symm ea.symm).succ
      ((d.relabel ec.symm ea.symm).intv ⁻¹' {p}) = cycleCount d.succ (d.intv ⁻¹' {p}) := by
    rw [← cycleCount_image_of_returnsTo (g := d.succ) (f := (d.relabel ec.symm ea.symm).succ) ea.injective
      fun a => .of_apply (by simp [relabel])]
    congr 1
    change ea '' ((d.intv ∘ ea.symm.symm) ⁻¹' {p}) = _
    rw [symm_symm, preimage_comp, image_preimage_eq _ ea.surjective]
  simp only [eulerChar, boundaryCount, h₁, h₂]
  rfl

/-- With nothing to glue, renaming is a contraction. -/
theorem isContraction_relabel [Finite α] (ec : γ' ≃ γ) (ea : α' ≃ α) :
    d.IsContraction (d.relabel ec.symm ea.symm) 1 1 ec ea where
  involutive_circles _ := rfl
  involutive_intervals _ := rfl
  injective_circles := ec.injective
  injective_intervals := ea.injective
  range_circles := by simp
  range_intervals := by simp
  isFirstReturn a := ReturnsTo.of_apply (s := range ea) (by simp [relabel])
  exists_merge := by
    refine ⟨id, surjective_id, fun c => by simp [relabel], fun a => by simp [relabel],
      fun x y => ⟨fun h => (show x = y from h) ▸ Relation.EqvGen.refl _, fun hxy => ?_⟩,
      fun (p : d.Comp) => ⟨?_, ?_⟩⟩
    · induction hxy with
      | rel x y h => rcases h with ⟨c, rfl, h⟩ | ⟨a, rfl, h⟩ <;> exact h
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    · have hS : {a | id (d.intv a) = p ∧ ∀ b, (d.succ * 1).SameCycle a b → (1 : Perm α) b ≠ b} =
          ∅ := eq_empty_of_forall_notMem fun a ha => ha.2 a (SameCycle.refl _ _) rfl
      change d.windows p = (∑ᶠ x ∈ id ⁻¹' {p}, d.windows x) + cycleCount (d.succ * 1)
        {a | id (d.intv a) = p ∧ ∀ b, (d.succ * 1).SameCycle a b → (1 : Perm α) b ≠ b}
      rw [hS, cycleCount, image_empty, ncard_empty, Nat.add_zero, preimage_id, finsum_mem_singleton]
    · have hS : {a | id (d.intv a) = p ∧ (1 : Perm α) a ≠ a} = ∅ :=
        eq_empty_of_forall_notMem fun a ha => ha.2 rfl
      refine (congrArg (fun t : ℤ => 2 * t + _) (eulerChar_relabel ec ea p)).trans ?_
      change 2 * d.eulerChar p + (({a | id (d.intv a) = p ∧ (1 : Perm α) a ≠ a}.ncard : ℕ) : ℤ) =
        2 * ∑ᶠ x ∈ id ⁻¹' {p}, d.eulerChar x
      rw [hS, ncard_empty, preimage_id, finsum_mem_singleton]
      simp

section Merge

variable {p₀ q₀ : d.Comp}

/-- Merging reaches every merged component. -/
theorem merge_coe (r : d.Merged p₀ q₀) : d.merge p₀ q₀ r = r := by
  rcases r with ⟨r, rfl | hr⟩
  · exact Subtype.ext (d.merge_left _ _)
  · exact Subtype.ext (d.merge_of_ne _ _ hr)

open Classical in
/-- A sum over merged components is the sum over the components. -/
theorem finsum_merged {M E : Type*} [AddCommMonoid M] (q' : d.Merged p₀ q₀ → E) (f : d.Comp → M)
    (p : E) :
    (∑ᶠ r ∈ q' ⁻¹' {p}, (f r + if (r : d.Comp) = p₀ ∧ p₀ ≠ q₀ then f q₀ else 0)) =
      ∑ᶠ z ∈ (q' ∘ d.merge p₀ q₀) ⁻¹' {p}, f z := by
  let := Fintype.ofFinite d.Comp
  rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum, Finset.sum_add_distrib]
  have hpre : ∀ z : d.Comp, z ∈ ((q' ∘ d.merge p₀ q₀) ⁻¹' {p}).toFinset ↔
      q' (d.merge p₀ q₀ z) = p := by simp
  have hval : ((q' ⁻¹' {p}).toFinset).map (Function.Embedding.subtype _) =
      ((q' ∘ d.merge p₀ q₀) ⁻¹' {p}).toFinset.filter fun z => z = p₀ ∨ z ≠ q₀ := by
    ext z
    simp only [Finset.mem_map, mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_filter,
      hpre, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨by simpa [merge_coe] using hr, r.2⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨⟨z, hz'⟩, by rwa [← merge_coe ⟨z, hz'⟩], rfl⟩
  have h₁ := Finset.sum_map (q' ⁻¹' {p}).toFinset (Function.Embedding.subtype _) f
  rw [hval] at h₁
  simp only [Function.Embedding.coe_subtype] at h₁
  rw [← h₁, ← Finset.sum_filter_add_sum_filter_not ((q' ∘ d.merge p₀ q₀) ⁻¹' {p}).toFinset
    (fun z => z = p₀ ∨ z ≠ q₀) f]
  congr 1
  by_cases h : p₀ = q₀
  · rw [Finset.filter_eq_empty_iff.2 (fun z _ => by subst h; tauto)]
    simp [h]
  · have hmq : d.merge p₀ q₀ q₀ = ⟨p₀, Or.inl rfl⟩ := d.merge_right _ _
    by_cases hq : q' ⟨p₀, Or.inl rfl⟩ = p
    · rw [show (((q' ∘ d.merge p₀ q₀) ⁻¹' {p}).toFinset.filter fun z => ¬(z = p₀ ∨ z ≠ q₀)) =
        {q₀} by ext z; simp only [Finset.mem_filter, hpre, Finset.mem_singleton]; grind,
        Finset.sum_singleton,
        Finset.sum_eq_single_of_mem (⟨p₀, Or.inl rfl⟩ : d.Merged p₀ q₀) (by simpa using hq)
          fun r _ hr => if_neg fun e => hr (Subtype.ext e.1), if_pos ⟨rfl, h⟩]
    · rw [Finset.sum_eq_zero fun r hr => if_neg fun e => hq ?_, Finset.filter_eq_empty_iff.2 ?_,
        Finset.sum_empty]
      · intro z hz
        simp only [hpre] at hz
        grind
      · rw [show (⟨p₀, Or.inl rfl⟩ : d.Merged p₀ q₀) = r from Subtype.ext e.1.symm]
        simpa using hr

open Classical in
/-- The sum of a number carried by the first merged component alone. -/
theorem finsum_merged_single {M E : Type*} [AddCommMonoid M] (q' : d.Merged p₀ q₀ → E) (n : M)
    (p : E) :
    (∑ᶠ r ∈ q' ⁻¹' {p}, if (r : d.Comp) = p₀ then n else 0) =
      if q' (d.merge p₀ q₀ p₀) = p then n else 0 := by
  let := Fintype.ofFinite d.Comp
  have hm : d.merge p₀ q₀ p₀ = ⟨p₀, Or.inl rfl⟩ := Subtype.ext (d.merge_left _ _)
  rw [hm, finsum_mem_eq_toFinset_sum]
  split_ifs with hq
  · rw [Finset.sum_eq_single_of_mem (⟨p₀, Or.inl rfl⟩ : d.Merged p₀ q₀) (by simpa using hq)
      fun r _ hr => if_neg fun e => hr (Subtype.ext e), if_pos rfl]
  · refine Finset.sum_eq_zero fun r hr => if_neg fun e => hq ?_
    rw [show (⟨p₀, Or.inl rfl⟩ : d.Merged p₀ q₀) = r from Subtype.ext e.symm]
    simpa using hr

/-- Pairs of merged components are the old pairs. -/
theorem merge_eq_iff_eqvGen {E : Type*} {R : d.Comp → d.Comp → Prop}
    {R' : d.Merged p₀ q₀ → d.Merged p₀ q₀ → Prop} {q' : d.Merged p₀ q₀ → E}
    (hq' : ∀ r s, q' r = q' s ↔ Relation.EqvGen R' r s) (hpq : Relation.EqvGen R p₀ q₀)
    (hR : ∀ x y, R x y → d.merge p₀ q₀ x = d.merge p₀ q₀ y ∨
      R' (d.merge p₀ q₀ x) (d.merge p₀ q₀ y))
    (hR' : ∀ r s, R' r s → ∃ x y, d.merge p₀ q₀ x = r ∧ d.merge p₀ q₀ y = s ∧
      Relation.EqvGen R x y) (x y : d.Comp) :
    q' (d.merge p₀ q₀ x) = q' (d.merge p₀ q₀ y) ↔ Relation.EqvGen R x y := by
  have hm : ∀ z, Relation.EqvGen R (d.merge p₀ q₀ z : d.Comp) z := fun z => by
    by_cases hz : z = q₀
    · rw [hz, merge_right]; exact hpq
    · rw [d.merge_of_ne _ _ hz]; exact .refl _
  rw [hq']
  constructor
  · have key : ∀ r s : d.Merged p₀ q₀, Relation.EqvGen R' r s →
        Relation.EqvGen R (r : d.Comp) s := fun r s hrs => by
      induction hrs with
      | rel r s h =>
        obtain ⟨x, y, rfl, rfl, h'⟩ := hR' r s h
        exact ((hm x).trans _ _ _ h').trans _ _ _ ((hm y).symm _ _)
      | refl r => exact .refl _
      | symm r s _ ih => exact ih.symm _ _
      | trans r s t _ _ ih ih' => exact ih.trans _ _ _ ih'
    exact fun h => (((hm x).symm _ _).trans _ _ _ (key _ _ h)).trans _ _ _ (hm y)
  · intro h
    induction h with
    | rel x y h => exact (hR x y h).elim (fun e => e ▸ .refl _) (.rel _ _)
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm _ _
    | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

end Merge

variable [Finite γ] [Finite α]

/-- Gluing two circles and contracting the result is a contraction. -/
theorem IsContraction.of_glueCircles {c c' : γ} (hne : c ≠ c') (hc : gc c = c')
    (hc' : gc c' = c) {gc' : Perm {x : γ // x ≠ c ∧ x ≠ c'}} (hg : ∀ x, (gc' x : γ) = gc x)
    {ic : γ' → {x : γ // x ≠ c ∧ x ≠ c'}}
    (h : (d.glueCircles c c').IsContraction e gc' ga ic ia) :
    d.IsContraction e gc ga (Subtype.val ∘ ic) ia where
  involutive_circles x := by
    by_cases hx : x = c
    · subst hx; rw [hc, hc']
    by_cases hx' : x = c'
    · subst hx'; rw [hc', hc]
    have := congrArg Subtype.val (h.involutive_circles ⟨x, hx, hx'⟩)
    simpa [hg] using this
  involutive_intervals := h.involutive_intervals
  injective_circles := Subtype.val_injective.comp h.injective_circles
  injective_intervals := h.injective_intervals
  range_circles := by
    rw [range_comp, h.range_circles]
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.ext_iff, hg]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy,
      fun hx => ⟨⟨x, fun e => hne (e ▸ hx.symm.trans (e ▸ hc)),
        fun e => hne ((e ▸ hx.symm.trans (e ▸ hc')).symm)⟩, hx, rfl⟩⟩
  range_intervals := h.range_intervals
  isFirstReturn := h.isFirstReturn
  exists_merge := by
    classical
    obtain ⟨q', hq', hqc, hqa, hker, hp⟩ := h.exists_merge
    have hsurj : Surjective (d.merge (d.circ c) (d.circ c')) := fun r => ⟨r, merge_coe r⟩
    refine ⟨q' ∘ d.merge (d.circ c) (d.circ c'), hq'.comp hsurj, fun z => hqc z, fun a => hqa a,
      ?_, fun p => ⟨?_, ?_⟩⟩
    · refine merge_eq_iff_eqvGen hker (.rel _ _ (Or.inl ⟨c, rfl, by rw [hc]⟩)) ?_ ?_
      · rintro x y (⟨z, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · have key : d.merge (d.circ c) (d.circ c') (d.circ c) =
              d.merge (d.circ c) (d.circ c') (d.circ c') :=
            Subtype.ext (by rw [d.merge_left, d.merge_right])
          by_cases hz : z = c
          · subst hz; rw [hc]; exact Or.inl key
          by_cases hz' : z = c'
          · subst hz'; rw [hc']; exact Or.inl key.symm
          exact Or.inr (Or.inl ⟨⟨z, hz, hz'⟩, rfl, congrArg (fun w => d.merge _ _ (d.circ w))
            (hg _)⟩)
        · exact Or.inr (Or.inr ⟨a, rfl, rfl⟩)
      · rintro r s (⟨z, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact ⟨_, _, rfl, rfl, .rel _ _ (Or.inl ⟨z.1, rfl, by rw [hg]⟩)⟩
        · exact ⟨_, _, rfl, rfl, .rel _ _ (Or.inr ⟨a, rfl, rfl⟩)⟩
    · exact (hp p).1.trans
        (congrArg (· + cycleCount _ _) (finsum_merged q' d.windows p))
    · have hsum : (∑ᶠ r ∈ q' ⁻¹' {p}, (d.glueCircles c c').eulerChar r) =
          ∑ᶠ z ∈ (q' ∘ d.merge (d.circ c) (d.circ c')) ⁻¹' {p}, d.eulerChar z := by
        refine (finsum_mem_congr rfl fun r _ => ?_).trans (finsum_merged q' d.eulerChar p)
        rw [eulerChar_glueCircles d hne]
      exact (hp p).2.trans (congrArg (2 * ·) hsum)

/-- Gluing two intervals and contracting the result is a contraction. -/
theorem IsContraction.of_glueIntervals {a b : α} (hne : a ≠ b) (ha : ga a = b) (hb : ga b = a)
    {ga' : Perm {x : α // x ≠ a ∧ x ≠ b}} (hg : ∀ x, (ga' x : α) = ga x)
    {ia : α' → {x : α // x ≠ a ∧ x ≠ b}}
    (h : (d.glueIntervals a b).IsContraction e gc ga' ic ia) :
    d.IsContraction e gc ga ic (Subtype.val ∘ ia) := by
  classical
  set σ' := (d.glueIntervals a b).succ with hσ'
  have hW : d.succ * ga = jump d.succ a b * (swap a b * ga) := by
    rw [jump, mul_assoc, ← mul_assoc (swap a b), swap_mul_self, one_mul]
  have hret : ∀ x : {x : α // x ≠ a ∧ x ≠ b},
      ReturnsTo (d.succ * ga) (range (Subtype.val : {x : α // x ≠ a ∧ x ≠ b} → α)) (x : α)
        ((σ' * ga') x : α) := by
    rw [hW]
    refine returnsTo_mul (ι := Subtype.val) (fun x => ?_) (fun x hx => ?_) fun x => ?_
    · have h₁ : ((σ' x : {x : α // x ≠ a ∧ x ≠ b}) : α) = gluedSucc d.succ a b x := by
        rw [hσ']; unfold glueIntervals; congr!
      rw [h₁]
      convert! returnsTo_gluedSucc d.succ hne x
    · simp only [Subtype.range_coe_subtype, mem_ofPred_eq, not_and_or, not_not] at hx
      rcases hx with rfl | rfl
      · simp [ha]
      · simp [hb]
    · have := (ga' x).2
      rw [hg] at this
      simp [hg, swap_apply_of_ne_of_ne this.1 this.2]
  refine ⟨h.involutive_circles, fun x => ?_, h.injective_circles,
    Subtype.val_injective.comp h.injective_intervals, h.range_circles, ?_, fun x => ?_, ?_⟩
  · by_cases hx : x = a
    · subst hx; rw [ha, hb]
    by_cases hx' : x = b
    · subst hx'; rw [hb, ha]
    have := congrArg Subtype.val (h.involutive_intervals ⟨x, hx, hx'⟩)
    simpa [hg] using this
  · rw [range_comp, h.range_intervals]
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.ext_iff, hg]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy,
      fun hx => ⟨⟨x, fun e => hne (e ▸ hx.symm.trans (e ▸ ha)),
        fun e => hne ((e ▸ hx.symm.trans (e ▸ hb)).symm)⟩, hx, rfl⟩⟩
  · show ReturnsTo _ (range (Subtype.val ∘ ia)) _ _
    rw [range_comp]
    exact ReturnsTo.trans Subtype.val_injective hret (h.isFirstReturn x)
  obtain ⟨q', hq', hqc, hqa, hker, hp⟩ := h.exists_merge
  set m := d.merge (d.intv a) (d.intv b) with hm
  have hkey : m (d.intv a) = m (d.intv b) := Subtype.ext (by
    simp only [hm]; rw [d.merge_left, d.merge_right])
  have hiff : ∀ x y, q' (m x) = q' (m y) ↔ Relation.EqvGen (d.glueRel gc ga) x y := by
    refine merge_eq_iff_eqvGen hker (.rel _ _ (Or.inr ⟨a, rfl, by rw [ha]⟩)) ?_ ?_
    · rintro x y (⟨c, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨c, rfl, rfl⟩)
      · by_cases hz : z = a
        · subst hz; rw [ha]; exact Or.inl hkey
        by_cases hz' : z = b
        · subst hz'; rw [hb]; exact Or.inl hkey.symm
        exact Or.inr (Or.inr ⟨⟨z, hz, hz'⟩, rfl, congrArg (fun w => d.merge _ _ (d.intv w))
          (hg _)⟩)
    · rintro r s (⟨c, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
      · exact ⟨_, _, rfl, rfl, .rel _ _ (Or.inl ⟨c, rfl, rfl⟩)⟩
      · exact ⟨_, _, rfl, rfl, .rel _ _ (Or.inr ⟨z.1, rfl, by rw [hg]⟩)⟩
  refine ⟨q' ∘ m, hq'.comp (fun r : d.Merged (d.intv a) (d.intv b) => ⟨r, merge_coe r⟩), fun c => hqc c, fun x => hqa x, hiff,
    fun p => ?_⟩
  -- a component is constant along the arcs
  have hcyc : ∀ x y, (d.succ * ga).SameCycle x y → q' (m (d.intv x)) = q' (m (d.intv y)) := by
    refine fun x y hxy => SameCycle.rel_of_forall_rel_apply
      (r := fun x y => q' (m (d.intv x)) = q' (m (d.intv y)))
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun z => ?_) hxy
    rw [mul_apply, d.intv_succ, hiff]
    exact .rel _ _ (Or.inr ⟨z, rfl, rfl⟩)
  have hmoved : ∀ z : {x : α // x ≠ a ∧ x ≠ b}, ga' z ≠ z ↔ ga z ≠ (z : α) := fun z => by
    rw [Ne, Subtype.ext_iff, hg]
  obtain ⟨hwin, heul⟩ := hp p
  constructor
  · -- windows
    set T := {x | ∀ y, (d.succ * ga).SameCycle x y → y = a ∨ y = b} with hT
    set S := {x | (q' ∘ m) (d.intv x) = p ∧ ∀ y, (d.succ * ga).SameCycle x y → ga y ≠ y} with hS
    set S' := {x : {x : α // x ≠ a ∧ x ≠ b} | q' ((d.glueIntervals a b).intv x) = p ∧
      ∀ y, (σ' * ga').SameCycle x y → ga' y ≠ y} with hS'
    have hTmoved : ∀ x ∈ T, ∀ y, (d.succ * ga).SameCycle x y → ga y ≠ y := by
      intro x hx y hy
      rcases hx y hy with rfl | rfl
      · rw [ha]; exact hne.symm
      · rw [hb]; exact hne
    have hTp : ∀ x ∈ T, q' (m (d.intv x)) = q' (m (d.intv a)) := by
      intro x hx
      rcases hx x (SameCycle.refl _ _) with rfl | rfl
      · rfl
      · rw [hkey]
    have hsame := sameCycle_iff_of_returnsTo Subtype.val_injective hret
    have hS'S : ∀ x ∈ S', (x : α) ∈ S := by
      refine fun x hx => ⟨hx.1, fun y hy => ?_⟩
      by_cases hya : y = a
      · subst hya; rw [ha]; exact hne.symm
      by_cases hyb : y = b
      · subst hyb; rw [hb]; exact hne
      exact (hmoved ⟨y, hya, hyb⟩).1 (hx.2 _ ((hsame x ⟨y, hya, hyb⟩).1 hy))
    let mk := Quotient.mk (SameCycle.setoid (d.succ * ga))
    have himage : mk '' S = mk '' (Subtype.val '' S') ∪
        if q' (m (d.intv a)) = p then mk '' T else ∅ := by
      refine subset_antisymm ?_ (union_subset (image_mono (image_subset_iff.2 hS'S)) ?_)
      · rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        by_cases hxT : x ∈ T
        · right
          rw [if_pos ((hTp x hxT).symm.trans hx₁)]
          exact mem_image_of_mem mk hxT
        · simp only [hT, mem_ofPred_eq, not_forall, not_or] at hxT
          obtain ⟨y, hy, hya, hyb⟩ := hxT
          refine Or.inl ⟨y, ⟨⟨y, hya, hyb⟩, ⟨(hcyc x y hy).symm.trans hx₁, fun z hz => ?_⟩,
            rfl⟩, Quotient.sound (s := SameCycle.setoid _) hy.symm⟩
          exact (hmoved z).2 (hx₂ z (hy.trans ((hsame ⟨y, hya, hyb⟩ z).2 hz)))
      · split_ifs with hpa
        · exact image_mono fun x hx => ⟨(hTp x hx).trans hpa, hTmoved x hx⟩
        · exact empty_subset _
    have hcount : cycleCount (d.succ * ga) S = cycleCount (σ' * ga') S' +
        if q' (m (d.intv a)) = p then newWindows d.succ a b else 0 := by
      rw [← cycleCount_image_of_returnsTo Subtype.val_injective hret, cycleCount, himage,
        ncard_union_eq ?_ (toFinite _) (toFinite _)]
      · congr 1
        split_ifs
        · exact cycleCount_inside_pair d.succ _ hne (by simp [jump, ha]) (by simp [jump, hb])
        · exact ncard_empty _
      · refine disjoint_left.2 ?_
        rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩ hx
        split_ifs at hx
        · obtain ⟨y, hy, e⟩ := hx
          exact (hy x.1 (Quotient.exact e)).elim x.2.1 x.2.2
        · exact hx
    have hsum : (∑ᶠ r ∈ q' ⁻¹' {p}, (d.glueIntervals a b).windows r) =
        (∑ᶠ z ∈ (q' ∘ m) ⁻¹' {p}, d.windows z) +
          if q' (m (d.intv a)) = p then newWindows d.succ a b else 0 := by
      refine (finsum_mem_congr rfl fun r _ => ?_).trans ((finsum_mem_add_distrib (toFinite _)).trans
        (congrArg₂ (· + ·) (finsum_merged q' d.windows p) (finsum_merged_single q' _ p)))
      simp only [glueIntervals, mergeCount]
    have hwin' : e.windows p = (∑ᶠ r ∈ q' ⁻¹' {p}, (d.glueIntervals a b).windows r) +
        cycleCount (σ' * ga') S' := hwin
    change _ = _ + cycleCount _ S
    rw [hwin', hcount]
    omega
  · -- Euler characteristics
    have hsum : (∑ᶠ r ∈ q' ⁻¹' {p}, (d.glueIntervals a b).eulerChar r) +
        (if q' (m (d.intv a)) = p then (1 : ℤ) else 0) =
        ∑ᶠ z ∈ (q' ∘ m) ⁻¹' {p}, d.eulerChar z := by
      refine (congrArg (_ + ·) (finsum_merged_single q' (1 : ℤ) p).symm).trans
        ((finsum_mem_add_distrib (toFinite _)).symm.trans
          ((finsum_mem_congr rfl fun r _ => ?_).trans (finsum_merged q' d.eulerChar p)))
      rw [eulerChar_glueIntervals d hne]
      exact (congrArg (· + _) (by congr!)).trans (Int.sub_add_cancel _ _)
    have hcard : {x | (q' ∘ m) (d.intv x) = p ∧ ga x ≠ x}.ncard =
        {x | q' ((d.glueIntervals a b).intv x) = p ∧ ga' x ≠ x}.ncard +
          if q' (m (d.intv a)) = p then 2 else 0 := by
      rw [← ncard_image_of_injective {x | q' ((d.glueIntervals a b).intv x) = p ∧ ga' x ≠ x}
        Subtype.val_injective]
      have hsplit : {x | (q' ∘ m) (d.intv x) = p ∧ ga x ≠ x} = Subtype.val ''
          {x | q' ((d.glueIntervals a b).intv x) = p ∧ ga' x ≠ x} ∪
            if q' (m (d.intv a)) = p then {a, b} else ∅ := by
        refine ext fun x => ⟨fun hx => ?_, ?_⟩
        · by_cases hxab : x = a ∨ x = b
          · right
            have : q' (m (d.intv a)) = p := by
              rcases hxab with rfl | rfl
              · exact hx.1
              · exact (congrArg q' hkey).trans hx.1
            rw [if_pos this]
            exact hxab
          · rw [not_or] at hxab
            exact Or.inl ⟨⟨x, hxab⟩, ⟨hx.1, (hmoved _).2 hx.2⟩, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | hx)
          · exact ⟨hx.1, (hmoved x).1 hx.2⟩
          · split_ifs at hx with hpa
            · rcases hx with rfl | (rfl : x = b)
              · exact ⟨hpa, by rw [ha]; exact hne.symm⟩
              · exact ⟨(congrArg q' hkey.symm).trans hpa, by rw [hb]; exact hne⟩
            · exact hx.elim
      rw [hsplit, ncard_union_eq ?_ (toFinite _) (toFinite _)]
      · split_ifs
        · rw [ncard_pair hne]
        · rw [ncard_empty]
      · refine disjoint_left.2 ?_
        rintro _ ⟨x, -, rfl⟩ hx
        split_ifs at hx
        · exact hx.elim x.2.1 x.2.2
        · exact hx
    rw [← hsum, hcard]
    split_ifs <;> push_cast <;> linarith [heul]

variable (d) in
/-- Contractions exist. -/
theorem exists_isContraction (hgc : Involutive gc) (hga : Involutive ga) (hic : Injective ic)
    (hia : Injective ia) (hcr : range ic = {c | gc c = c}) (har : range ia = {a | ga a = a}) :
    ∃ e : SurfaceDatum.{0, 0, 0} γ' α', d.IsContraction e gc ga ic ia := by
  induction hn : {c | gc c ≠ c}.ncard + {a | ga a ≠ a}.ncard using Nat.strong_induction_on
    generalizing γ α with
  | _ n ih =>
    by_cases h₁ : ∃ c, gc c ≠ c
    · obtain ⟨c, hc⟩ := h₁
      have hc' : gc (gc c) = c := hgc c
      have hmem : ∀ x, gc x ≠ c ∧ gc x ≠ gc c ↔ x ≠ c ∧ x ≠ gc c := fun x => by
        rw [and_comm]
        exact and_congr gc.injective.ne_iff (gc.injective.ne_iff' hc')
      have hi : ∀ x, ic x ≠ c ∧ ic x ≠ gc c := fun x => by
        have : gc (ic x) = ic x := (Set.ext_iff.1 hcr _).1 ⟨x, rfl⟩
        exact ⟨fun e => hc (e ▸ this), fun e => hc (by rw [e, hc'] at this; exact this.symm)⟩
      obtain ⟨e, he⟩ := ih ({x | gc.subtypePerm hmem x ≠ x}.ncard + {a | ga a ≠ a}.ncard)
        (hn ▸ Nat.add_lt_add_right (by
          rw [← ncard_image_of_injective _ Subtype.val_injective]
          refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2 ⟨c, hc, ?_⟩) (toFinite _)
          · rintro _ ⟨x, hx, rfl⟩ h
            exact hx (Subtype.ext h)
          · rintro ⟨x, -, hx⟩
            exact x.2.1 hx) _)
        (d.glueCircles c (gc c)) (gc := gc.subtypePerm hmem)
        (fun x => Subtype.ext (hgc x)) hga (ic := fun x => ⟨ic x, hi x⟩)
        (fun x y e => hic (congrArg Subtype.val e)) hia
        (Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ Subtype.ext ((Set.ext_iff.1 hcr _).1 ⟨y, rfl⟩),
          fun hx => ((Set.ext_iff.1 hcr _).2 (congrArg Subtype.val hx)).imp
            fun y hy => Subtype.ext hy⟩) har rfl
      exact ⟨e, he.of_glueCircles hc.symm rfl hc' fun _ => rfl⟩
    push Not at h₁
    by_cases h₂ : ∃ a, ga a ≠ a
    · obtain ⟨a, ha⟩ := h₂
      have ha' : ga (ga a) = a := hga a
      have hmem : ∀ x, ga x ≠ a ∧ ga x ≠ ga a ↔ x ≠ a ∧ x ≠ ga a := fun x => by
        rw [and_comm]
        exact and_congr ga.injective.ne_iff (ga.injective.ne_iff' ha')
      have hi : ∀ x, ia x ≠ a ∧ ia x ≠ ga a := fun x => by
        have : ga (ia x) = ia x := (Set.ext_iff.1 har _).1 ⟨x, rfl⟩
        exact ⟨fun e => ha (e ▸ this), fun e => ha (by rw [e, ha'] at this; exact this.symm)⟩
      obtain ⟨e, he⟩ := ih ({c | gc c ≠ c}.ncard + {x | ga.subtypePerm hmem x ≠ x}.ncard)
        (hn ▸ Nat.add_lt_add_left (by
          rw [← ncard_image_of_injective _ Subtype.val_injective]
          refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2 ⟨a, ha, ?_⟩) (toFinite _)
          · rintro _ ⟨x, hx, rfl⟩ h
            exact hx (Subtype.ext h)
          · rintro ⟨x, -, hx⟩
            exact x.2.1 hx) _)
        (d.glueIntervals a (ga a)) hgc (ga := ga.subtypePerm hmem)
        (fun x => Subtype.ext (hga x)) hic (ia := fun x => ⟨ia x, hi x⟩)
        (fun x y e => hia (congrArg Subtype.val e)) hcr
        (Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ Subtype.ext ((Set.ext_iff.1 har _).1 ⟨y, rfl⟩),
          fun hx => ((Set.ext_iff.1 har _).2 (congrArg Subtype.val hx)).imp
            fun y hy => Subtype.ext hy⟩) rfl
      exact ⟨e, he.of_glueIntervals ha.symm rfl ha' fun _ => rfl⟩
    push Not at h₂
    obtain rfl : gc = 1 := Equiv.ext h₁
    obtain rfl : ga = 1 := Equiv.ext h₂
    exact ⟨_, isContraction_relabel (d := d)
      (Equiv.ofBijective ic ⟨hic, range_eq_univ.1 (hcr.trans (eq_univ_of_forall fun _ => rfl))⟩)
      (Equiv.ofBijective ia ⟨hia, range_eq_univ.1 (har.trans (eq_univ_of_forall fun _ => rfl))⟩)⟩

end OpenClosedTFT.SurfaceDatum
