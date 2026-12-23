/-
Pure braids passed through a morphism of framed tangles, and a strand replaced by several.
-/
import Canon.Lemmas.Braid.PureFirstStrand
import Canon.Lemmas.Tangle.DrawnBraid

/-!
# Pure braids passed through a morphism

Let `c : v ⟶ w` and `d : w ⟶ v` be framed tangles. A pure braid drawn on `v` *passes* through `c`
and `d` if it can be moved from below `c` to above `c`, and from above `d` to below `d`, becoming
one and the same braid drawn on `w`. When `c` and `d` begin and end with one letter, beside
vertical strands, every pure braid passes: the first strand is replaced by parallel strands.

## Main definitions and results

* `TangleB.FT.Passes`, `TangleB.FT.Lifts`: one braid passes, and every pure braid passes.
* `TangleB.FT.lifts_of_draws`: every pure braid passes through a drawn braid and its inverse.
* `TangleB.FT.lifts_whiskerRight_letter`: a letter is replaced by a word.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

variable {n N M : ℕ}

/-- The braid `x` drawn on `v` passes through `c` and through `d` as the braid `y` drawn on `w`. -/
def Passes {v w : FT} (c : v ⟶ w) (d : w ⟶ v) (x : Braid.BraidGroup n)
    (y : Braid.BraidGroup N) : Prop :=
  ∃ (f : v ⟶ v) (g : w ⟶ w), Draws x f ∧ Draws y g ∧ c ≫ g = f ≫ c ∧ g ≫ d = d ≫ f

/-- Every pure braid drawn on `v` passes through `c` and through `d` as a pure braid drawn on
`w`. -/
def Lifts {v w : FT} (c : v ⟶ w) (d : w ⟶ v) : Prop :=
  ∀ n N : ℕ, len v = n → len w = N → ∀ x ∈ Braid.PureBraidGroup n,
    ∃ y ∈ Braid.PureBraidGroup N, Passes c d x y

variable {v w z : FT} {c : v ⟶ w} {d : w ⟶ v} {c' : w ⟶ z} {d' : z ⟶ w}
  {x x' : Braid.BraidGroup n} {y y' : Braid.BraidGroup N}

/-- The trivial braid passes through all morphisms. -/
theorem Passes.one (c : v ⟶ w) (d : w ⟶ v) (hv : len v = n) (hw : len w = N) :
    Passes c d (1 : Braid.BraidGroup n) (1 : Braid.BraidGroup N) :=
  ⟨𝟙 v, 𝟙 w, draws_one v hv, draws_one w hw, by simp, by simp⟩

/-- Products of braids pass factor by factor. -/
theorem Passes.mul (h : Passes c d x y) (h' : Passes c d x' y') :
    Passes c d (x * x') (y * y') := by
  obtain ⟨f, g, hf, hg, hc, hd⟩ := h
  obtain ⟨f', g', hf', hg', hc', hd'⟩ := h'
  refine ⟨f' ≫ f, g' ≫ g, hf'.comp hf, hg'.comp hg, ?_, ?_⟩
  · rw [reassoc_of% hc', hc, Category.assoc]
  · rw [Category.assoc, hd, reassoc_of% hd']

/-- With a braid its inverse passes. -/
theorem Passes.inv (h : Passes c d x y) : Passes c d x⁻¹ y⁻¹ := by
  obtain ⟨f, g, hf, hg, hc, hd⟩ := h
  obtain ⟨f', e₁, e₂, hf'⟩ := hf.symm
  obtain ⟨g', e₃, e₄, hg'⟩ := hg.symm
  refine ⟨f', g', hf', hg', ?_, ?_⟩
  · rw [← Category.id_comp (c ≫ g'), ← e₂, Category.assoc, ← reassoc_of% hc, e₃, Category.comp_id]
  · rw [← Category.comp_id (g' ≫ d), ← e₁, Category.assoc, ← reassoc_of% hd, reassoc_of% e₄]

/-- A braid passes through compositions step by step. -/
theorem Passes.comp {t : Braid.BraidGroup M} (h : Passes c d x y) (h' : Passes c' d' y t) :
    Passes (c ≫ c') (d' ≫ d) x t := by
  obtain ⟨f, g, hf, hg, hc, hd⟩ := h
  obtain ⟨g', k, hg', hk, hc', hd'⟩ := h'
  obtain rfl := hg.unique hg'
  refine ⟨f, k, hf, hk, ?_, ?_⟩
  · rw [Category.assoc, hc', reassoc_of% hc]
  · rw [reassoc_of% hd', hd, Category.assoc]

/-- Pure braids pass through compositions step by step. -/
theorem Lifts.comp (h : Lifts c d) (h' : Lifts c' d') : Lifts (c ≫ c') (d' ≫ d) :=
  fun n N hn hN x hx => by
    obtain ⟨y, hy, h1⟩ := h n _ hn rfl x hx
    obtain ⟨t, ht, h2⟩ := h' _ N rfl hN y hy
    exact ⟨t, ht, h1.comp h2⟩

/-- A pure braid draws the endomorphism of its word. -/
theorem draws_colouredBraid (v : FT) (hv : len v = n) (x : ↥(Braid.PureBraidGroup n)) :
    Draws x.1 (colouredBraid v hv x) :=
  ⟨hv, hv, braidAction_id v hv x⟩

/-- Every pure braid passes through a drawn braid and its inverse, as a conjugate. -/
theorem lifts_of_draws {β : Braid.BraidGroup n} {φ : v ⟶ w} {ψ : w ⟶ v} (h : Draws β φ)
    (e : φ ≫ ψ = 𝟙 v) : Lifts φ ψ := fun m N hn hN x hx => by
  obtain ⟨hv, hw, _⟩ := id h
  obtain rfl := hv.symm.trans hn
  obtain rfl := hw.symm.trans hN
  have hf := draws_colouredBraid v hv ⟨x, hx⟩
  refine ⟨β * (x * β⁻¹), by
    rw [← mul_assoc]
    exact (Braid.PureBraidGroup.instNormal n).conj_mem x hx β, _, _, hf,
    ((h.symm_of_comp e).comp hf).comp h, ?_, ?_⟩
  · simp [reassoc_of% e]
  · simp [e]

/-- The full twist of the words `A` and `B`, beside the vertical strands on `w`. -/
noncomputable def fullTwistRight (A B w : FT) : A ⊗ B ⊗ w ⟶ A ⊗ B ⊗ w :=
  (α_ A B w).inv ≫ ((β_ A B).hom ≫ (β_ B A).hom) ▷ w ≫ (α_ A B w).hom

/-- A morphism on the first word can be moved past the full twist. -/
theorem fullTwistRight_naturality {A A' : FT} (c : A ⟶ A') (B w : FT) :
    c ▷ (B ⊗ w) ≫ fullTwistRight A' B w = fullTwistRight A B w ≫ c ▷ (B ⊗ w) := by
  have h : c ▷ B ≫ (β_ A' B).hom ≫ (β_ B A').hom =
      ((β_ A B).hom ≫ (β_ B A).hom) ≫ c ▷ B := by
    rw [BraidedCategory.braiding_naturality_left_assoc, Category.assoc,
      BraidedCategory.braiding_naturality_right]
  rw [fullTwistRight, fullTwistRight, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, Category.assoc, Category.assoc,
    associator_naturality_left]

/-- The full twist beside vertical strands is drawn by the braid of the full twist. -/
theorem draws_fullTwistRight {A B : FT} {δ : Braid.BraidGroup n}
    (h : Draws δ ((β_ A B).hom ≫ (β_ B A).hom)) (w : FT) (hN : 0 + n ≤ N) (hN' : n + len w = N) :
    Draws (Braid.BraidGroup.shiftHom 0 hN δ) (fullTwistRight A B w) := by
  have h0 : len (A ⊗ B) = n := h.1
  have h1 := ((draws_associator_inv A B w (n := N) ?_).comp
    ((h.whiskerRight w hN hN').comp (draws_associator_hom A B w ?_)))
  · rwa [one_mul, mul_one] at h1
  all_goals
    simp only [len_tensor] at h0 ⊢
    omega

/-- A letter in front of a word may be replaced by any word: a pure braid passes through the
morphisms between the letter and the word, as the braid in which the first strand is replaced by
parallel strands. -/
theorem lifts_whiskerRight_letter (a : Bool) (T w : FT) (c : of [a] ⟶ T) (d : T ⟶ of [a]) :
    Lifts (c ▷ w) (d ▷ w) := by
  have hv : len (of [a] ⊗ w) = 1 + len w := len_tensor _ _
  have hw : len (T ⊗ w) = len T + len w := len_tensor _ _
  intro n N hn hN
  obtain rfl := hv.symm.trans hn
  obtain rfl := hw.symm.trans hN
  let H : Subgroup (Braid.BraidGroup (1 + len w)) :=
    { carrier := {x | ∃ y ∈ Braid.PureBraidGroup (len T + len w), Passes (c ▷ w) (d ▷ w) x y}
      one_mem' := ⟨1, one_mem _, Passes.one _ _ hv hw⟩
      mul_mem' := fun ⟨y, hy, h⟩ ⟨y', hy', h'⟩ => ⟨y * y', mul_mem hy hy', h.mul h'⟩
      inv_mem' := fun ⟨y, hy, h⟩ => ⟨y⁻¹, inv_mem hy, h.inv⟩ }
  refine fun x hx => (Braid.pureBraidGroup_one_add_le (H := H) ?_ ?_) hx
  · -- a braid on the other strands
    intro y hy
    have hf := draws_colouredBraid w rfl ⟨y, hy⟩
    exact ⟨Braid.BraidGroup.shiftHom (len T) le_rfl y,
      Braid.shiftHom_mem_pureBraidGroup _ _ hy, _, _, hf.whiskerLeft (of [a]) le_rfl rfl,
      hf.whiskerLeft T le_rfl rfl, (whisker_exchange _ _).symm, whisker_exchange _ _⟩
  · -- a full twist of the first strand with one of the others, brought next to it by `p`
    intro h u
    obtain ⟨w', p, hp⟩ := exists_draws u⁻¹ w rfl
    obtain ⟨p', -, -, hp'⟩ := hp.symm
    rw [inv_inv] at hp'
    obtain ⟨b, w'', rfl, hl⟩ := exists_eq_letter_tensor (y := w') (q := len w - 1)
      (hp.2.1.trans (by omega))
    obtain ⟨δ, hδ, hδ'⟩ := exists_draws_braiding_comp_braiding (len T) 1
    have h2 := (draws_braiding_letters a b).comp (draws_braiding_letters b a)
    have h3 := draws_fullTwistRight (N := 1 + len w) h2 w'' (by omega) (by omega)
    have h4 := draws_fullTwistRight (N := len T + len w) (hδ' T (of [b]) rfl rfl) w''
      (by omega) (by omega)
    have e : ∀ {A A' : FT} (c : A ⟶ A'), c ▷ w ≫ A' ◁ p ≫ fullTwistRight A' (of [b]) w'' ≫ A' ◁ p' =
        (A ◁ p ≫ fullTwistRight A (of [b]) w'' ≫ A ◁ p') ≫ c ▷ w := fun c => by
      rw [← whisker_exchange_assoc, reassoc_of% fullTwistRight_naturality, ← whisker_exchange,
        Category.assoc, Category.assoc]
    have h5 := ((hp.whiskerLeft (of [a]) (N := 1 + len w) le_rfl rfl).comp
      (h3.comp (hp'.whiskerLeft (of [a]) (N := 1 + len w) le_rfl rfl)))
    have h6 := ((hp.whiskerLeft T (N := len T + len w) le_rfl rfl).comp
      (h4.comp (hp'.whiskerLeft T (N := len T + len w) le_rfl rfl)))
    refine ⟨_, ?_, of [a] ◁ p ≫ fullTwistRight (of [a]) (of [b]) w'' ≫ of [a] ◁ p', _, ?_, h6,
      e c, (e d).symm⟩
    · rw [map_inv]
      exact (Braid.PureBraidGroup.instNormal _).conj_mem _
        (Braid.shiftHom_mem_pureBraidGroup _ _ hδ) _
    · rwa [map_inv, map_mul, Braid.BraidGroup.shiftHom_σ, ← pow_two] at h5

end TangleB.FT
