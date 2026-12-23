import Canon.Lemmas.Supergeometry.FiniteCovering

/-!
# Functions on finite coverings

The functions on a finite covering of the parameter space have local bases: the functions that are
one on a section of the covering and zero elsewhere.

## Main definitions

* `Supermanifold.FiniteCovering.delta σ`: the function that is one on the section `σ`.
* `Supermanifold.FiniteCovering.unit M`: the constant function one.

## Main results

* `Supermanifold.FiniteCovering.eq_sum_delta`: the functions are combinations of these.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

open ModuleSheaf

variable {S : Supermanifold.{0}}

open Classical in
/-- The constant function with the value one if `p` holds and zero otherwise. -/
def truthValue (S : Supermanifold.{0}) (U : Opens S.space) (p : Prop) :
    (functionsSheaf S).sections U :=
  if p then (1 : S.functions U) else (0 : S.functions U)

theorem truthValue_of {U : Opens S.space} {p : Prop} (hp : p) :
    truthValue S U p = (1 : S.functions U) :=
  if_pos hp

theorem truthValue_of_not {U : Opens S.space} {p : Prop} (hp : ¬p) : truthValue S U p = 0 :=
  if_neg hp

theorem restrict_truthValue {U V : Opens S.space} (h : U ≤ V) (p : Prop) :
    (functionsSheaf S).restrict h (truthValue S V p) = truthValue S U p := by
  by_cases hp : p
  · rw [truthValue_of hp, truthValue_of hp]
    exact map_one (S.restrict h).toAlgHom
  · rw [truthValue_of_not hp, truthValue_of_not hp, map_zero]

theorem parity_truthValue (U : Opens S.space) (p : Prop) :
    (functionsSheaf S).parity U (truthValue S U p) = truthValue S U p := by
  by_cases hp : p
  · rw [truthValue_of hp]
    exact map_one (S.functions U).parity
  · rw [truthValue_of_not hp, map_zero]

namespace FiniteCovering

variable {M : FiniteCovering S}

/-- Sections of the covering that differ at a point differ near it. -/
theorem ne_near {U : Opens S.space} (σ τ : M.Section U) (s : U) (h : σ.1 s ≠ τ.1 s) :
    ∃ W : Opens S.space, s.1 ∈ W ∧ ∀ t : U, t.1 ∈ W → σ.1 t ≠ τ.1 t := by
  obtain ⟨V, hs, n, e, he, hb⟩ := M.exists_frame s.1
  obtain ⟨i, hi⟩ := (hb ⟨s.1, hs⟩).2 (σ.1 s)
  obtain ⟨j, hj⟩ := (hb ⟨s.1, hs⟩).2 (τ.1 s)
  obtain ⟨W, hW, h₁⟩ := M.eq_near (M.isSection_restrict (inf_le_left : U ⊓ V ≤ U) σ.2)
    (M.isSection_restrict inf_le_right (he i)) ⟨s.1, s.2, hs⟩ hi.symm
  obtain ⟨W', hW', h₂⟩ := M.eq_near (M.isSection_restrict (inf_le_left : U ⊓ V ≤ U) τ.2)
    (M.isSection_restrict inf_le_right (he j)) ⟨s.1, s.2, hs⟩ hj.symm
  refine ⟨V ⊓ (W ⊓ W'), ⟨hs, hW, hW'⟩, fun t ht e' => h ?_⟩
  obtain rfl : i = j := (hb ⟨t.1, ht.1⟩).1 ((h₁ ⟨t.1, t.2, ht.1⟩ ht.2.1).symm.trans
    (e'.trans (h₂ ⟨t.1, t.2, ht.1⟩ ht.2.2)))
  exact hi.symm.trans hj

/-- Near every point two sections of the covering agree everywhere or nowhere. -/
theorem agree_near {U : Opens S.space} (σ τ : M.Section U) {s : S.space} (hs : s ∈ U) :
    ∃ (W : Opens S.space) (hW : W ≤ U) (p : Prop), s ∈ W ∧
      ∀ t : W, σ.1 ⟨t, hW t.2⟩ = τ.1 ⟨t, hW t.2⟩ ↔ p := by
  by_cases h : σ.1 ⟨s, hs⟩ = τ.1 ⟨s, hs⟩
  · obtain ⟨W, hW, e⟩ := M.eq_near σ.2 τ.2 _ h
    exact ⟨U ⊓ W, inf_le_left, True, ⟨hs, hW⟩, fun t => iff_true_intro (e ⟨t, t.2.1⟩ t.2.2)⟩
  · obtain ⟨W, hW, e⟩ := ne_near σ τ _ h
    exact ⟨U ⊓ W, inf_le_left, False, ⟨hs, hW⟩, fun t => iff_false_intro (e ⟨t, t.2.1⟩ t.2.2)⟩

/-- The characteristic function of the set where two sections of the covering agree. -/
theorem existsUnique_agree {U : Opens S.space} (σ τ : M.Section U) :
    ∃! a : (functionsSheaf S).sections U, ∀ (W : Opens S.space) (h : W ≤ U) (p : Prop),
      (∀ t : W, σ.1 ⟨t, h t.2⟩ = τ.1 ⟨t, h t.2⟩ ↔ p) →
        (functionsSheaf S).restrict h a = truthValue S W p := by
  refine (functionsSheaf S).existsUnique_of_near (P := fun W hW a => ∀ (W' : Opens S.space)
    (h : W' ≤ W) (p : Prop), (∀ t : W', σ.1 ⟨t, hW (h t.2)⟩ = τ.1 ⟨t, hW (h t.2)⟩ ↔ p) →
      (functionsSheaf S).restrict h a = truthValue S W' p) (fun h hW a ha W' h' p hp => ?_)
    (fun a ha W hW p hp => (functionsSheaf S).ext_near fun s hs => ?_) fun s hs => ?_
  · rw [(functionsSheaf S).restrict_restrict]
    exact ha W' _ p hp
  · obtain ⟨W', h', hs', ha'⟩ := ha s (hW hs)
    refine ⟨W ⊓ W', inf_le_left, ⟨hs, hs'⟩, ?_⟩
    have h₁ := ha' (W ⊓ W') inf_le_right p fun t => hp ⟨t, t.2.1⟩
    rw [(functionsSheaf S).restrict_restrict] at h₁ ⊢
    exact h₁.trans (restrict_truthValue _ p).symm
  · obtain ⟨W, hW, p, hs', e⟩ := agree_near σ τ hs
    refine ⟨W, hW, hs', ⟨truthValue S W p, fun W' h q hq =>
      (functionsSheaf S).ext_near fun t ht => ⟨W', le_rfl, ht, ?_⟩⟩, fun W' h a b ha hb => ?_⟩
    · rw [restrict_truthValue, (hq ⟨t, ht⟩).symm.trans (e ⟨t, h ht⟩)]
    · have h₁ := ha W' le_rfl p fun t => e ⟨t, h t.2⟩
      have h₂ := hb W' le_rfl p fun t => e ⟨t, h t.2⟩
      rw [(functionsSheaf S).restrict_refl] at h₁ h₂
      exact h₁.trans h₂.symm

/-- The function on the covering that is one on a section and zero elsewhere. -/
def delta {V : Opens S.space} (σ : M.Section V) : (M.sheaf (functionsSheaf S)).sections V :=
  ⟨fun j => (existsUnique_agree j.2 (σ.restrict j.1.2)).choose, fun U U' h τ =>
    (existsUnique_agree (τ.restrict h) (σ.restrict U'.2)).choose_spec.2 _ fun W h' p hp => by
      rw [(functionsSheaf S).restrict_restrict]
      exact (existsUnique_agree τ (σ.restrict U.2)).choose_spec.1 W (h'.trans h) p hp⟩

theorem restrict_delta {V U : Opens S.space} (σ : M.Section V) (h : U ≤ V) :
    (M.sheaf (functionsSheaf S)).restrict h (delta σ) = delta (σ.restrict h) :=
  rfl

theorem value_delta {V U : Opens S.space} (σ : M.Section V) (h : U ≤ V) (τ : M.Section U) {p : Prop}
    (hp : ∀ t : U, τ.1 t = σ.1 ⟨t, h t.2⟩ ↔ p) : value h τ (delta σ) = truthValue S U p :=
  ((functionsSheaf S).restrict_refl U _).symm.trans
    ((existsUnique_agree τ (σ.restrict h)).choose_spec.1 U le_rfl p hp)

theorem parity_delta {V : Opens S.space} (σ : M.Section V) :
    (M.sheaf (functionsSheaf S)).parity V (delta σ) = delta σ := by
  refine ext_value fun U h τ => ?_
  refine (existsUnique_agree τ (σ.restrict h)).choose_spec.2 _ fun W h' p hp => ?_
  rw [restrict_value, value_parity, value_delta σ (h'.trans h) (τ.restrict h') hp]
  exact parity_truthValue W p

/-- Near every point a section of the covering agrees with exactly one member of a frame. -/
theorem exists_eq_frame {V U : Opens S.space} {n : ℕ} {e : Fin n → M.Section V}
    (he : ∀ t, Function.Bijective fun i => (e i).1 t) (h : U ≤ V) (τ : M.Section U) {s : S.space}
    (hs : s ∈ U) : ∃ (i : Fin n) (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧
      τ.restrict hW = (e i).restrict (hW.trans h) := by
  obtain ⟨i, hi⟩ := (he ⟨s, h hs⟩).2 (τ.1 ⟨s, hs⟩)
  obtain ⟨W, hW, hτ⟩ := M.eq_near τ.2 (M.isSection_restrict h (e i).2) ⟨s, hs⟩ hi.symm
  exact ⟨i, U ⊓ W, inf_le_left, ⟨hs, hW⟩, Subtype.ext (funext fun t => hτ ⟨t, t.2.1⟩ t.2.2)⟩

theorem value_delta_frame {V U : Opens S.space} {n : ℕ} {e : Fin n → M.Section V}
    (he : ∀ t, Function.Injective fun i => (e i).1 t) (h : U ≤ V) (i k : Fin n) :
    value h ((e i).restrict h) (delta (e k)) = truthValue S U (i = k) :=
  value_delta (e k) h ((e i).restrict h) fun t => (he ⟨t, h t.2⟩).eq_iff

/-- The functions on the covering are combinations of the characteristic functions of a frame. -/
theorem eq_sum_delta {V U : Opens S.space} {n : ℕ} {e : Fin n → M.Section V}
    (he : ∀ t, Function.Bijective fun i => (e i).1 t) (h : U ≤ V)
    (x : (M.sheaf (functionsSheaf S)).sections U) :
    x = ∑ i, (show S.functions U from value le_rfl ((e i).restrict h) x) •
      (M.sheaf (functionsSheaf S)).restrict h (delta (e i)) := by
  refine ext_value fun U' h' τ => (functionsSheaf S).ext_near fun s hs => ?_
  obtain ⟨i, W, hW, hs', hi⟩ := exists_eq_frame he (h'.trans h) τ hs
  refine ⟨W, hW, hs', ?_⟩
  have hWV : W ≤ V := hW.trans (h'.trans h)
  have key : ∀ k, value hWV ((e i).restrict hWV) (delta (e k)) = truthValue S W (i = k) :=
    value_delta_frame (fun t => (he t).1) hWV i
  rw [restrict_value, restrict_value, hi, map_sum, Finset.sum_eq_single i]
  · rw [value_smul, value_restrict, key, truthValue_of rfl]
    exact (restrict_value le_rfl (hW.trans h') ((e i).restrict h) x).symm.trans
      (mul_one (M := S.functions W) _).symm
  · intro k _ hk
    rw [value_smul, value_restrict, key, truthValue_of_not hk.symm, smul_zero]
  · simp

variable (M) in
/-- The constant function one. -/
def unit : (M.sheaf (functionsSheaf S)).sections ⊤ :=
  ⟨fun j => (1 : S.functions j.1.1), fun _ _ h _ => map_one (S.restrict h).toAlgHom⟩

end FiniteCovering

end Supermanifold

end
