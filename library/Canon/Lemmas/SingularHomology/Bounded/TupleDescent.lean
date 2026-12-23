/-
Descent of bounded invariant cocycles on tuples along amenable sheets of small multiplicity.
-/
import Canon.Lemmas.SingularHomology.Bounded.TuplePrimitive
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Descent of bounded invariant cocycles on tuples

Let `𝒮 a` be finitely many systems of amenable sheets in a set `P` with a group action, no point
lying in sheets of four of them and no point of `Z` in sheets of three of them.  A bounded
invariant function on 4-tuples which is a cocycle and vanishes on the tuples with two related
entries is, on the tuples in one sheet, the coboundary of an invariant function that vanishes on
the pairwise related tuples of points of `Z`.

Route: the zigzag of the double complex of the sheets, each tuple labelled by the least system
with a sheet containing it, so that no signs have to be chosen; the primitives are averaged cones,
so the sheets need only amenable stabilisers.

## Main results

* `SingularSubdivision.exists_tupleCoboundary_eq_of_isInSheet`: the primitive.
-/

noncomputable section

open groupCohomology Set

namespace SingularSubdivision

variable {Γ P : Type*} [Group Γ] [MulAction Γ P] {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem tupleCoboundary_congr {n : ℕ} {F F' : (Fin (n + 1) → P) → ℝ} {z : Fin (n + 2) → P}
    (h : ∀ j : Fin (n + 2), F (z ∘ j.succAbove) = F' (z ∘ j.succAbove)) :
    tupleCoboundary F z = tupleCoboundary F' z :=
  Finset.sum_congr rfl fun j _ => congrArg _ (h j)

theorem tupleCoboundary_add {n : ℕ} (F F' : (Fin (n + 1) → P) → ℝ) (z : Fin (n + 2) → P) :
    tupleCoboundary (fun w => F w + F' w) z = tupleCoboundary F z + tupleCoboundary F' z := by
  simp only [tupleCoboundary, smul_add, Finset.sum_add_distrib]

theorem tupleCoboundary_sub {n : ℕ} (F F' : (Fin (n + 1) → P) → ℝ) (z : Fin (n + 2) → P) :
    tupleCoboundary (fun w => F w - F' w) z = tupleCoboundary F z - tupleCoboundary F' z := by
  simp only [tupleCoboundary, smul_sub, Finset.sum_sub_distrib]

theorem tupleCoboundary_eq_zero_of_forall {n : ℕ} {F : (Fin (n + 1) → P) → ℝ}
    {z : Fin (n + 2) → P} (h : ∀ j : Fin (n + 2), F (z ∘ j.succAbove) = 0) :
    tupleCoboundary F z = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [h j, smul_zero]

theorem IsInSheet.comp {𝒮 : Set (Set P)} {n m : ℕ} {x : Fin n → P} (h : IsInSheet 𝒮 x)
    (f : Fin m → Fin n) : IsInSheet 𝒮 (x ∘ f) :=
  ⟨h.choose, h.choose_spec.1, fun i => h.choose_spec.2 (f i)⟩

theorem IsInSheet.inter {𝒮 𝒯 : Set (Set P)} {n : ℕ} {x : Fin n → P} (h : IsInSheet 𝒮 x)
    (h' : IsInSheet 𝒯 x) : IsInSheet (image2 (· ∩ ·) 𝒮 𝒯) x :=
  ⟨_, mem_image2_of_mem h.choose_spec.1 h'.choose_spec.1,
    fun i => ⟨h.choose_spec.2 i, h'.choose_spec.2 i⟩⟩

theorem IsInSheet.left {𝒮 𝒯 : Set (Set P)} {n : ℕ} {x : Fin n → P}
    (h : IsInSheet (image2 (· ∩ ·) 𝒮 𝒯) x) : IsInSheet 𝒮 x := by
  obtain ⟨_, ⟨s, hs, t, -, rfl⟩, hx⟩ := h
  exact ⟨s, hs, fun i => (hx i).1⟩

theorem IsInSheet.right {𝒮 𝒯 : Set (Set P)} {n : ℕ} {x : Fin n → P}
    (h : IsInSheet (image2 (· ∩ ·) 𝒮 𝒯) x) : IsInSheet 𝒯 x := by
  obtain ⟨_, ⟨s, -, t, ht, rfl⟩, hx⟩ := h
  exact ⟨t, ht, fun i => (hx i).2⟩

theorem IsInSheet.mem_sUnion {𝒮 : Set (Set P)} {n : ℕ} {x : Fin n → P} (h : IsInSheet 𝒮 x)
    (i : Fin n) : x i ∈ ⋃₀ 𝒮 :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2 i⟩

open Classical in
/-- The least index of a system with a sheet containing a tuple, or a default. -/
def tupleLabel [Inhabited ι] (𝒮 : ι → Set (Set P)) {n : ℕ} (x : Fin n → P) : ι :=
  if h : (Finset.univ.filter fun a => IsInSheet (𝒮 a) x).Nonempty then
    (Finset.univ.filter fun a => IsInSheet (𝒮 a) x).min' h
  else default

theorem tupleLabel_spec [Inhabited ι] {𝒮 : ι → Set (Set P)} {n : ℕ} {x : Fin n → P} {a : ι}
    (h : IsInSheet (𝒮 a) x) : IsInSheet (𝒮 (tupleLabel 𝒮 x)) x ∧ tupleLabel 𝒮 x ≤ a := by
  classical
  have ha : a ∈ Finset.univ.filter fun a => IsInSheet (𝒮 a) x := by simpa using h
  rw [tupleLabel, dif_pos ⟨a, ha⟩]
  refine ⟨?_, Finset.min'_le _ _ ha⟩
  have h' := Finset.min'_mem (Finset.univ.filter fun a => IsInSheet (𝒮 a) x) ⟨a, ha⟩
  exact (Finset.mem_filter.1 h').2

theorem tupleLabel_smul [Inhabited ι] {𝒮 : ι → Set (Set P)}
    (hS : ∀ a, IsAmenableSheets Γ (𝒮 a)) {n : ℕ} (g : Γ) (x : Fin n → P) :
    tupleLabel 𝒮 (g • x) = tupleLabel 𝒮 x := by
  classical
  have h : (Finset.univ.filter fun a => IsInSheet (𝒮 a) (g • x)) =
      Finset.univ.filter fun a => IsInSheet (𝒮 a) x :=
    Finset.filter_congr fun a _ => IsInSheet.smul_iff (hS a) g
  simp only [tupleLabel, h]

/-- **Descent along amenable sheets.**  A bounded invariant 3-cocycle on tuples is the coboundary,
on the tuples in one sheet, of an invariant function that vanishes on pairwise related tuples of
points of `Z`, if no point is in sheets of four systems and no point of `Z` in sheets of three. -/
theorem exists_tupleCoboundary_eq_of_isInSheet {R : P → P → Prop} {Z : Set P}
    (𝒮 : ι → Set (Set P)) (hS : ∀ a, IsAmenableSheets Γ (𝒮 a))
    (h₄ : ∀ a b c d, b < a → c < b → d < c →
      ∀ v, v ∈ ⋃₀ 𝒮 a → v ∈ ⋃₀ 𝒮 b → v ∈ ⋃₀ 𝒮 c → v ∉ ⋃₀ 𝒮 d)
    (hZ : ∀ a b c, b < a → c < b → ∀ v ∈ Z, v ∈ ⋃₀ 𝒮 a → v ∈ ⋃₀ 𝒮 b → v ∉ ⋃₀ 𝒮 c)
    (F : (Fin 4 → P) → ℝ) (hF : IsBoundedInvariant Γ R F)
    (hcyc : ∀ x, tupleCoboundary F x = 0) :
    ∃ G : (Fin 3 → P) → ℝ, (∀ (g : Γ) x, G (g • x) = G x) ∧
      (∀ x, (∀ i, x i ∈ Z) → (∀ i j, R (x i) (x j)) → G x = 0) ∧
      ∀ x, (∃ a, IsInSheet (𝒮 a) x) → tupleCoboundary G x = F x := by
  classical
  by_cases hι : Nonempty ι
  swap
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun _ _ _ => rfl, fun x ⟨a, _⟩ => (hι ⟨a⟩).elim⟩
  have : Inhabited ι := Classical.inhabited_of_nonempty hι
  -- the primitives in the sheets
  choose u hu _ huf using fun a => (hS a).exists_primitive hF fun x _ => hcyc x
  -- the primitives in the sheets of two systems
  let S₂ : ι → ι → Set (Set P) := fun a b => image2 (· ∩ ·) (𝒮 a) (𝒮 b)
  have hpair : ∀ a b : ι, ∃ h : (Fin 2 → P) → ℝ, IsBoundedInvariant Γ R h ∧
      (a = b → ∀ e, h e = 0) ∧
      (b < a → ∀ τ : Fin 3 → P, IsInSheet (S₂ a b) τ → tupleCoboundary h τ = u b τ - u a τ) := by
    intro a b
    by_cases hab : b < a
    · obtain ⟨h, hh, -, hhf⟩ := ((hS a).inter (hS b)).exists_primitive ((hu b).sub (hu a))
        fun x hx => by rw [tupleCoboundary_sub, huf b x hx.right, huf a x hx.left, sub_self]
      exact ⟨h, hh, fun he => absurd he hab.ne', fun _ => hhf⟩
    · exact ⟨fun _ => 0, .zero R, fun _ _ => rfl, fun h => absurd h hab⟩
  choose h hh hdiag hhf using hpair
  -- the primitives in the sheets of three systems
  let S₃ : ι → ι → ι → Set (Set P) := fun a b c => image2 (· ∩ ·) (S₂ a b) (𝒮 c)
  have htriple : ∀ a b c : ι, ∃ s : (Fin 1 → P) → ℝ, IsBoundedInvariant Γ R s ∧
      (a = b ∨ b = c → ∀ v, s v = 0) ∧ (∀ v : Fin 1 → P, v 0 ∈ Z → s v = 0) ∧
      (b < a → c < b → ∀ e : Fin 2 → P, IsInSheet (S₃ a b c) e →
        tupleCoboundary s e = h b c e - h a c e + h a b e) := by
    intro a b c
    by_cases habc : b < a ∧ c < b
    · obtain ⟨hba, hcb⟩ := habc
      obtain ⟨s, hs, hs0, hsf⟩ := (((hS a).inter (hS b)).inter (hS c)).exists_primitive
        (((hh b c).sub (hh a c)).add (hh a b)) fun x hx => by
          rw [tupleCoboundary_add, tupleCoboundary_sub,
            hhf b c hcb x (hx.left.right.inter hx.right),
            hhf a c (hcb.trans hba) x (hx.left.left.inter hx.right), hhf a b hba x hx.left]
          ring
      exact ⟨s, hs, fun he => he.elim (fun e => absurd e hba.ne') fun e => absurd e hcb.ne',
        fun v hv => hs0 v fun hv' => hZ a b c hba hcb _ hv (hv'.left.left.mem_sUnion 0)
          (hv'.left.right.mem_sUnion 0) (hv'.right.mem_sUnion 0), fun _ _ => hsf⟩
    · exact ⟨fun _ => 0, .zero R, fun _ _ => rfl, fun _ _ => rfl,
        fun h1 h2 => absurd ⟨h1, h2⟩ habc⟩
  choose s hs hsdiag hsZ hsf using htriple
  let Ψ : ι → ι → (Fin 1 → P) → ℝ := fun b c v => s b c (tupleLabel 𝒮 v) v
  let Φ : ι → (Fin 2 → P) → ℝ := fun b e =>
    h b (tupleLabel 𝒮 e) e - tupleCoboundary (Ψ b (tupleLabel 𝒮 e)) e
  let G : (Fin 3 → P) → ℝ := fun τ =>
    u (tupleLabel 𝒮 τ) τ + tupleCoboundary (Φ (tupleLabel 𝒮 τ)) τ
  have hΨ : ∀ b c (g : Γ) (v : Fin 1 → P), Ψ b c (g • v) = Ψ b c v := fun b c g v => by
    simp only [Ψ, tupleLabel_smul hS, (hs b c _).map_smul]
  have hΦ : ∀ b (g : Γ) (e : Fin 2 → P), Φ b (g • e) = Φ b e := fun b g e => by
    simp only [Φ, tupleLabel_smul hS, (hh b _).map_smul, tupleCoboundary_smul (hΨ b _)]
  refine ⟨G, fun g x => ?_, fun x hxZ hxR => ?_, ?_⟩
  · simp only [G, tupleLabel_smul hS, (hu _).map_smul, tupleCoboundary_smul (hΦ _)]
  · change _ + _ = _
    rw [(hu _).eq_zero x ⟨0, 1, by decide, hxR 0 1⟩,
      tupleCoboundary_eq_zero_of_forall (F := Φ (tupleLabel 𝒮 x)) fun i => ?_, add_zero]
    change _ - _ = _
    rw [(hh _ _).eq_zero _ ⟨0, 1, by decide, hxR _ _⟩,
      tupleCoboundary_eq_zero_of_forall (F := Ψ (tupleLabel 𝒮 x) (tupleLabel 𝒮 (x ∘ i.succAbove)))
        fun j => hsZ _ _ _ ((x ∘ i.succAbove) ∘ j.succAbove) (hxZ (i.succAbove (j.succAbove 0))),
      sub_zero]
  rintro x ⟨a₀, ha₀⟩
  obtain ⟨hxa, -⟩ := tupleLabel_spec ha₀
  set a := tupleLabel 𝒮 x
  -- the correction on each face of the tuple
  have key : ∀ i : Fin 4, G (x ∘ i.succAbove) =
      u a (x ∘ i.succAbove) + tupleCoboundary (Φ a) (x ∘ i.succAbove) := by
    intro i
    set τ := x ∘ i.succAbove
    have hτa : IsInSheet (𝒮 a) τ := hxa.comp _
    obtain ⟨hτb, hba⟩ := tupleLabel_spec hτa
    change u (tupleLabel 𝒮 τ) τ + tupleCoboundary (Φ (tupleLabel 𝒮 τ)) τ = _
    set b := tupleLabel 𝒮 τ
    rcases hba.eq_or_lt with hba | hba
    · rw [hba]
    have hu' : u b τ = u a τ + tupleCoboundary (h a b) τ := by
      rw [hhf a b hba τ (hτa.inter hτb)]
      ring
    -- on an edge the corrections differ by a coboundary of one function
    have hedge : ∀ j : Fin 3, h a b (τ ∘ j.succAbove) + Φ b (τ ∘ j.succAbove) =
        Φ a (τ ∘ j.succAbove) + tupleCoboundary (Ψ a b) (τ ∘ j.succAbove) := by
      intro j
      set e := τ ∘ j.succAbove
      have hea : IsInSheet (𝒮 a) e := hτa.comp _
      have heb : IsInSheet (𝒮 b) e := hτb.comp _
      obtain ⟨hec, hcb⟩ := tupleLabel_spec heb
      change h a b e + (h b _ e - tupleCoboundary (Ψ b _) e) =
        h a _ e - tupleCoboundary (Ψ a _) e + _
      set c := tupleLabel 𝒮 e
      rcases hcb.eq_or_lt with hcb | hcb
      · rw [hcb, hdiag b b rfl e,
          tupleCoboundary_eq_zero_of_forall (F := Ψ b b) fun k => hsdiag _ _ _ (Or.inl rfl) _]
        ring
      -- at a point the four functions satisfy the cocycle identity
      have hvertex : tupleCoboundary (fun v => s a b c v - Ψ b c v) e =
          tupleCoboundary (fun v => Ψ a b v - Ψ a c v) e := by
        refine tupleCoboundary_congr fun k => ?_
        set v := e ∘ k.succAbove
        obtain ⟨hvd, hdc⟩ := tupleLabel_spec (hec.comp k.succAbove)
        change s a b c v - s b c (tupleLabel 𝒮 v) v =
          s a b (tupleLabel 𝒮 v) v - s a c (tupleLabel 𝒮 v) v
        set d := tupleLabel 𝒮 v
        rcases hdc.eq_or_lt with hdc | hdc
        · rw [hdc, hsdiag b c c (Or.inr rfl), hsdiag a c c (Or.inr rfl)]
        exact absurd (hvd.mem_sUnion 0) (h₄ a b c d hba hcb hdc (v 0)
          ((hea.comp k.succAbove).mem_sUnion 0) ((heb.comp k.succAbove).mem_sUnion 0)
          ((hec.comp k.succAbove).mem_sUnion 0))
      rw [tupleCoboundary_sub, tupleCoboundary_sub] at hvertex
      have hs' := hsf a b c hba hcb e ((hea.inter heb).inter hec)
      linear_combination hvertex - hs'
    rw [hu', add_assoc, ← tupleCoboundary_add,
      tupleCoboundary_congr (F' := fun e => Φ a e + tupleCoboundary (Ψ a b) e) hedge,
      tupleCoboundary_add, tupleCoboundary_tupleCoboundary, add_zero]
  rw [tupleCoboundary_congr (F' := fun τ => u a τ + tupleCoboundary (Φ a) τ) key,
    tupleCoboundary_add, tupleCoboundary_tupleCoboundary, add_zero]
  exact huf a x hxa

end SingularSubdivision
