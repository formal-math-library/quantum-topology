import Canon.Lemmas.LanglandsStatement.ExtDegeneration

/-!
# Classes out of stratified objects whose strata have extensions of one parity

Let an object be stratified and let the extensions of its strata by `Y` live in degrees of one
parity. Then so do those of its closed unions, and restriction to a smaller closed union is
injective on them. If moreover compatible classes from the closed unions and strata of another
stratified object give surjections on the strata, they give surjections on the closed unions: the
connecting maps vanish, so classes on a stratum lift.

## Main results

* `LanglandsStatement.ExtStratification.subsingleton_closedObj_of_parity`
* `LanglandsStatement.ExtStratification.injective_restr_of_parity`
* `LanglandsStatement.ExtStratification.surjective_comp_of_parity`
-/

noncomputable section

universe s v u w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace LanglandsStatement.ExtStratification

variable {Λ : Type s} [PartialOrder Λ] {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞]
  (T : ExtStratification Λ 𝒞) (Y : 𝒞) (e : ℕ)

/-- A class on a closed union that vanishes on the open stratum comes from the rest. -/
theorem exists_restr_comp_eq {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) {q : ℕ}
    (x : Ext (T.closedObj C) Y q) (hx : (Ext.mk₀ (T.incl h)).comp x (zero_add q) = 0) :
    ∃ y, (Ext.mk₀ (T.restr (LowerSet.erase_le (s := C) (a := a)))).comp y (zero_add q) = x :=
  Ext.contravariant_sequence_exact₂ (T.shortExact h) Y x hx

variable [Finite Λ]

/-- The extensions of a closed union live in the parity of those of its strata. -/
theorem subsingleton_closedObj_of_parity (C : LowerSet Λ)
    (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) → Subsingleton (Ext (T.stratumObj a) Y q)) (q : ℕ)
    (hq : Odd (q + e)) : Subsingleton (Ext (T.closedObj C) Y q) := by
  have : Finite (LowerSet Λ) := Finite.of_injective _ SetLike.coe_injective
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    refine subsingleton_of_forall_eq 0 fun x => ?_
    rcases (C : Set Λ).eq_empty_or_nonempty with he | hne
    · obtain rfl : C = ⊥ := SetLike.coe_injective (by simpa using he)
      rw [← Ext.mk₀_id_comp x, T.isZero_bot.eq_of_src (𝟙 (T.closedObj ⊥)) 0, Ext.mk₀_zero,
        Ext.zero_comp]
    obtain ⟨a, ha⟩ := (Set.toFinite (C : Set Λ)).exists_maximal hne
    have := hpar a ha.1 q hq
    obtain ⟨y, rfl⟩ := T.exists_restr_comp_eq Y ha x (Subsingleton.elim _ _)
    have := ih (C.erase a) (LowerSet.erase_lt.2 ha.1) fun b hb => hpar b hb.1
    rw [Subsingleton.elim y 0, Ext.comp_zero]

/-- Restriction to a smaller closed union is injective on extensions. -/
theorem injective_restr_of_parity (C : LowerSet Λ)
    (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) → Subsingleton (Ext (T.stratumObj a) Y q))
    {D : LowerSet Λ} (hlt : D < C) (q : ℕ) :
    Function.Injective fun y : Ext (T.closedObj D) Y q =>
      (Ext.mk₀ (T.restr hlt.le)).comp y (zero_add q) := by
  have : Finite (LowerSet Λ) := Finite.of_injective _ SetLike.coe_injective
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    obtain ⟨x, hxC, hxD⟩ := Set.exists_of_ssubset (s := (D : Set Λ)) (t := C)
      (Set.ssubset_iff_subset_ne.2 ⟨hlt.le, fun h => hlt.ne (SetLike.coe_injective h)⟩)
    obtain ⟨a, ha⟩ := ((Set.toFinite (C : Set Λ)).subset Set.sdiff_subset).exists_maximal
      (⟨x, hxC, hxD⟩ : ((C : Set Λ) \ D).Nonempty)
    have hmax : Maximal (· ∈ C) a :=
      ⟨ha.1.1, fun b hb hab => ha.2 ⟨hb, fun hbD => ha.1.2 (D.lower hab hbD)⟩ hab⟩
    have hDE : D ≤ C.erase a := fun b hb => ⟨hlt.le hb, fun hab => ha.1.2 (D.lower hab hb)⟩
    have hstep : ∀ z : Ext (T.closedObj (C.erase a)) Y q,
        (Ext.mk₀ (T.restr (LowerSet.erase_le (s := C) (a := a)))).comp z (zero_add q) = 0 →
          z = 0 := by
      intro z hz
      by_cases hq : Odd (q + e)
      · exact (T.subsingleton_closedObj_of_parity Y e _ (fun b (hb : b ∈ C.erase a) => hpar b hb.1) q hq).elim _ _
      cases q with
      | zero =>
        have := (T.shortExact hmax).epi_g
        exact Ext.precomp_mk₀_injective_of_epi Y _
          (hz.trans (Ext.comp_zero _ _ _ _ (zero_add 0)).symm)
      | succ q =>
        obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ (T.shortExact hmax) Y z hz
          (add_comm 1 q)
        have hodd : Odd (q + e) := by
          rcases Nat.even_or_odd (q + e) with h | h
          · exact absurd (by simpa [add_right_comm] using h.add_one) hq
          · exact h
        have := hpar a hmax.1 q hodd
        exact hw.symm.trans (by rw [Subsingleton.elim w 0, Ext.comp_zero])
    intro y y' h
    rw [← sub_eq_zero]
    replace h : (Ext.mk₀ (T.restr hlt.le)).comp (y - y') (zero_add q) = 0 := by
      simpa [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, add_neg_eq_zero] using h
    generalize y - y' = z at h ⊢
    rcases hDE.eq_or_lt with heq | hlt'
    · subst heq
      exact hstep z h
    · have h' := hstep ((Ext.mk₀ (T.restr hlt'.le)).comp z (zero_add q)) (by
        rw [Ext.mk₀_comp_mk₀_assoc, T.restr_restr]
        exact h)
      exact ih (C.erase a) (LowerSet.erase_lt.2 hmax.1) (fun b (hb : b ∈ C.erase a) => hpar b hb.1) hlt'
        (h'.trans (Ext.comp_zero _ _ _ _ _).symm)

variable (S : ExtStratification Λ 𝒞) {p : ℕ}
  (v : ∀ C, Ext (S.closedObj C) (T.closedObj C) p)
  (w : ∀ a, Ext (S.stratumObj a) (T.stratumObj a) p)
  (hrestr : ∀ {C D : LowerSet Λ} (h : D ≤ C),
    (v C).comp (Ext.mk₀ (T.restr h)) (add_zero p) = (Ext.mk₀ (S.restr h)).comp (v D) (zero_add p))
  (hincl : ∀ {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a),
    (Ext.mk₀ (S.incl h)).comp (v C) (zero_add p) =
      (w a).comp (Ext.mk₀ (T.incl h)) (add_zero p))

include hrestr hincl in
/-- **Compatible classes that give surjections on strata give surjections on closed unions**,
when the extensions of the strata of the target live in one parity. -/
theorem surjective_comp_of_parity (C : LowerSet Λ)
    (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) → Subsingleton (Ext (T.stratumObj a) Y q))
    (hsurj : ∀ a ∈ C, ∀ q r (hqr : p + q = r),
      Function.Surjective fun b : Ext (T.stratumObj a) Y q => (w a).comp b hqr)
    {q r : ℕ} (hqr : p + q = r) :
    Function.Surjective fun b : Ext (T.closedObj C) Y q => (v C).comp b hqr := by
  have : Finite (LowerSet Λ) := Finite.of_injective _ SetLike.coe_injective
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    intro x
    rcases (C : Set Λ).eq_empty_or_nonempty with he | hne
    · obtain rfl : C = ⊥ := SetLike.coe_injective (by simpa using he)
      refine ⟨0, ?_⟩
      change (v ⊥).comp (0 : Ext (T.closedObj ⊥) Y q) hqr = x
      rw [Ext.comp_zero, ← Ext.mk₀_id_comp x, S.isZero_bot.eq_of_src (𝟙 (S.closedObj ⊥)) 0,
        Ext.mk₀_zero, Ext.zero_comp]
    obtain ⟨a, ha⟩ := (Set.toFinite (C : Set Λ)).exists_maximal hne
    have hE := LowerSet.erase_lt.2 ha.1
    obtain ⟨m, hm⟩ := hsurj a ha.1 q r hqr ((Ext.mk₀ (S.incl ha)).comp x (zero_add r))
    have hδ : (T.shortExact ha).extClass.comp m (add_comm 1 q) = 0 := by
      by_cases hq : Odd (q + e)
      · have := hpar a ha.1 q hq
        rw [Subsingleton.elim m 0, Ext.comp_zero]
      · exact (T.subsingleton_closedObj_of_parity Y e _ (fun b (hb : b ∈ C.erase a) => hpar b hb.1) (q + 1)
          (by simpa [add_right_comm] using (Nat.not_odd_iff_even.1 hq).add_one)).elim _ _
    obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₁ (T.shortExact ha) Y m _ hδ
    obtain ⟨x', hx'⟩ := S.exists_restr_comp_eq Y ha (x - (v C).comp b hqr) (by
      rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, ← Ext.comp_assoc _ _ _ (zero_add p) hqr (by omega), hincl ha,
        Ext.comp_assoc_of_second_deg_zero, add_neg_eq_zero]
      exact hm.symm)
    obtain ⟨b', hb'⟩ := ih (C.erase a) hE (fun c hc => hpar c hc.1) (fun c hc => hsurj c hc.1) x'
    refine ⟨b + (Ext.mk₀ (T.restr LowerSet.erase_le)).comp b' (zero_add q), ?_⟩
    change (v C).comp _ hqr = x
    rw [Ext.comp_add, ← Ext.comp_assoc_of_second_deg_zero, hrestr,
      Ext.comp_assoc _ _ _ (zero_add p) hqr (by omega)]
    change (v C).comp b hqr + (Ext.mk₀ _).comp ((v _).comp b' hqr) _ = x
    rw [show (v _).comp b' hqr = x' from hb', hx', add_sub_cancel]

end LanglandsStatement.ExtStratification

end
