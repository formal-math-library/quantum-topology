/-
Sliding cabled end points past a block, under the gluing of strands of chord diagrams.
-/
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.Sliding

/-!
# Sliding under the gluing of strands

Under the gluing `ChordAlgebra.glue` of strands end to end, a product of two elements `T` and
`Y` becomes a product again when the end points of `T` form a block on the glued strands that
sits directly above, or directly below, end points of `Y` that can be moved through it.

* `ChordAlgebra.glue_mem_supportedOn`, `ChordAlgebra.glue_congr_of_mem_supportedOn`,
  `ChordAlgebra.glue_eq_self_of_mem_supportedOn`: gluing and supports.
* `ChordAlgebra.commute_pull_of_mem_supportedOn`: an element cabled along a map of strands
  commutes with every element supported on the strands over one strand.
* `ChordAlgebra.glue_mul_of_block_above`, `ChordAlgebra.glue_mul_of_block_below`: sliding when
  the two factors live on different strands outside the cable.  The block is first glued into
  the strands of the cable, which the gluing absorbs (`ChordAlgebra.glue_glue`); there the
  second factor commutes with it.
* `ChordAlgebra.glue_mul_eq_glue_glueDouble`: the gluing of a product, as a gluing of two copies
  of every strand, one for each factor.
* `ChordAlgebra.glue_mul_of_cable_first`, `ChordAlgebra.glue_mul_of_cable_last`: sliding for two
  factors on the same strands; a strand outside the cable that carries end points of both is
  turned.
* `CompletedChordAlgebra.CommutesOn`: a formal sum each of whose terms commutes with every
  element supported on a set of strands; it holds for cabled formal sums
  (`CompletedChordAlgebra.commutesOn_pull`) and for products
  (`CompletedChordAlgebra.CommutesOn.mul`).  `CompletedChordAlgebra.glue_mul_of_cable_first` and
  `CompletedChordAlgebra.glue_mul_of_cable_last` are the two sliding rules for formal sums.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The gluing of a diagram has no end point on a glued strand none of whose pieces carries an
end point of the diagram. -/
theorem count_glue_eq_zero {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {D : Diagram ι} {k : κ} (h : ∀ a, D.count a ≠ 0 → (p a).1 ≠ k) :
    (D.glue p r).count k = 0 := by
  unfold glue
  refine count_ofRaw_eq_zero (isValid_image_gluePt hp r D) fun z hz => ?_
  rw [Raw.points_image] at hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  refine h x.1 ?_
  have := (D.mem_points_iff x.1 x.2).mp hx
  omega

/-- A gluing that sends every strand carrying an end point of a diagram to a piece of itself,
not turned, does not change the diagram. -/
theorem glue_eq_self {p : ι → ι × ℕ} {r : ι → Bool} {D : Diagram ι}
    (h : ∀ a, D.count a ≠ 0 → (p a).1 = a ∧ r a = false) : D.glue p r = D := by
  have hc : ∀ x ∈ Raw.points D.chords, D.count x.1 ≠ 0 := fun x hx => by
    have := (D.mem_points_iff x.1 x.2).mp hx
    omega
  conv_rhs => rw [← ofRaw_chords D]
  unfold glue
  refine ofRaw_image D.isValid_chords (fun x hx => (h x.1 (hc x hx)).1) ?_
  intro x hx y hy hxy hlt
  have hrx : ¬ r x.1 = true := by rw [(h x.1 (hc x hx)).2]; exact Bool.false_ne_true
  have hry : ¬ r y.1 = true := by rw [(h y.1 (hc y hy)).2]; exact Bool.false_ne_true
  show (p x.1).2 * (2 * D.degree) + (if r x.1 = true then 2 * D.degree - 1 - x.2 else x.2) <
    (p y.1).2 * (2 * D.degree) + (if r y.1 = true then 2 * D.degree - 1 - y.2 else y.2)
  rw [if_neg hrx, if_neg hry, hxy]
  omega

/-- The sign under gluing of a diagram without end points on turned strands is `1`. -/
theorem glueSign_eq_one {r : ι → Bool} {D : Diagram ι} (h : ∀ a, D.count a ≠ 0 → r a = false) :
    glueSign r D = 1 := by
  unfold glueSign
  rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty, pow_zero]
  intro x hx
  have := (D.mem_points_iff x.1 x.2).mp hx
  rw [h x.1 (by omega)]
  exact Bool.false_ne_true

/-- The sign of a diagram under gluing depends only on which of the strands that carry its end
points are turned. -/
theorem glueSign_congr {r r' : ι → Bool} {D : Diagram ι} (h : ∀ a, D.count a ≠ 0 → r' a = r a) :
    glueSign r' D = glueSign r D := by
  unfold glueSign
  congr 2
  refine Finset.filter_congr fun x hx => ?_
  have := (D.mem_points_iff x.1 x.2).mp hx
  rw [h x.1 (by omega)]

end Diagram

namespace ChordAlgebra

open Diagram

variable {R : Type*} [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ]

/-- The gluing of an element supported on a set of strands is supported on the glued strands of
these strands. -/
theorem glue_mem_supportedOn {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {S : Set ι} {x : ChordAlgebra R ι} (hx : x ∈ supportedOn R S) :
    glue R p r x ∈ supportedOn R ((fun a => (p a).1) '' S) := by
  unfold supportedOn at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [glue_of R hp]
    refine zsmul_mem (of_mem_supportedOn fun k hk => ?_) _
    by_contra hk'
    exact hk (count_glue_eq_zero hp r fun a ha hak => hk' ⟨a, hD a ha, hak⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- A gluing that sends every strand of a set to a piece of itself, not turned, does not change
the elements supported on the set. -/
theorem glue_eq_self_of_mem_supportedOn {p : ι → ι × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {S : Set ι} (hS : ∀ a ∈ S, (p a).1 = a ∧ r a = false)
    {x : ChordAlgebra R ι} (hx : x ∈ supportedOn R S) : glue R p r x = x := by
  unfold supportedOn at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [glue_of R hp, Diagram.glue_eq_self fun a ha => hS a (hD a ha),
      Diagram.glueSign_eq_one fun a ha => (hS a (hD a ha)).2, one_smul]
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha]

/-- On the elements supported on a set `S` of strands, a gluing depends only on the glued
strands of the strands of `S`, on the order of their pieces on each glued strand and on which of
them are turned. -/
theorem glue_congr_of_mem_supportedOn {p q : ι → κ × ℕ} (hp : Function.Injective p)
    (hq : Function.Injective q) {r r' : ι → Bool} {S : Set ι}
    (h1 : ∀ a ∈ S, (q a).1 = (p a).1)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, (p a).1 = (p b).1 → (p a).2 < (p b).2 → (q a).2 < (q b).2)
    (h3 : ∀ a ∈ S, r' a = r a) {x : ChordAlgebra R ι} (hx : x ∈ supportedOn R S) :
    glue R q r' x = glue R p r x := by
  unfold supportedOn at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [glue_of R hp, glue_of R hq, Diagram.glueSign_congr fun a ha => h3 a (hD a ha),
      Diagram.glue_congr hp hq (fun a ha => h1 a (hD a ha))
        (fun a b ha hb => h2 a (hD a ha) b (hD b hb)) (fun a ha => h3 a (hD a ha))]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]

/-- An element cabled along `f` commutes with every element supported on the strands over one
strand `j`. -/
theorem commute_pull_of_mem_supportedOn [Fintype μ] (f : μ → Option ι) (j : ι)
    (y : ChordAlgebra R ι) {B : ChordAlgebra R μ} (hB : B ∈ supportedOn R {a | f a = some j}) :
    Commute (pull R f y) B := by
  have hy : y ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  unfold supportedOn at hB
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨E, hE, rfl⟩ := hB
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hy
      rw [pull_of, sum_map_lifts]
      refine sum_of_ofRaw_mul_of_comm R f j D E fun z hz => hE z.1 ?_
      have := (E.mem_points_iff z.1 z.2).mp hz
      omega
    | zero => rw [map_zero]; exact Commute.zero_left _
    | add y₁ y₂ _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
    | smul c y _ h => rw [map_smul]; exact h.smul_left c
  | zero => exact Commute.zero_right _
  | add a b _ _ ha hb => exact ha.add_right hb
  | smul c a _ ha => exact ha.smul_right c

/-- Sliding past a block above a cable.  Let the strands of `C` be first pieces, not turned, of
their glued strands, let `T` be supported on strands `S` that are glued into the glued strands
of `C` before every strand of `U`, and let `Y` be supported on `C` and `U` and commute with
every element supported on `C`.  Then the gluing of `T` stacked on `Y` is the gluing of `Y`
stacked on the gluing of `T`: the end points of `Y` on `C` move above the block formed by
`T`. -/
theorem glue_mul_of_block_above {q : ι → κ × ℕ} (hq : Function.Injective q) {t : ι → Bool}
    {C S U : Set ι}
    (hC : ∀ c ∈ C, t c = false ∧ ∀ a, a ≠ c → (q a).1 = (q c).1 → (q c).2 < (q a).2)
    (hS : ∀ s ∈ S, ∃ c ∈ C, (q s).1 = (q c).1)
    (hSU : ∀ s ∈ S, ∀ a ∈ U, (q a).1 = (q s).1 → (q s).2 < (q a).2)
    {T Y : ChordAlgebra R ι} (hT : T ∈ supportedOn R S) (hY : Y ∈ supportedOn R (C ∪ U))
    (hYC : ∀ B ∈ supportedOn R C, Commute Y B) :
    glue R q t (T * Y) = glue R q t Y * glue R q t T := by
  classical
  have hCuniq : ∀ c ∈ C, ∀ c' ∈ C, (q c).1 = (q c').1 → c = c' := by
    intro c hc c' hc' h
    by_contra hne
    have h1 := (hC c hc).2 c' (Ne.symm hne) h.symm
    have h2 := (hC c' hc').2 c hne h
    omega
  let Z : Set ι := {x | ∃ s ∈ S ∪ C, (q s).1 = (q x).1 ∧ (q x).2 ≤ (q s).2}
  have hCZ : C ⊆ Z := fun c hc => ⟨c, Or.inr hc, rfl, le_rfl⟩
  have hSZ : S ⊆ Z := fun s hs => ⟨s, Or.inl hs, rfl, le_rfl⟩
  have hZcab : ∀ x ∈ Z, ∃ c ∈ C, (q c).1 = (q x).1 := by
    rintro x ⟨s, hs | hs, h1, -⟩
    · obtain ⟨c, hc, h⟩ := hS s hs
      exact ⟨c, hc, h.symm.trans h1⟩
    · exact ⟨s, hs, h1⟩
  let cab : ι → ι := fun x => if h : ∃ c ∈ C, (q c).1 = (q x).1 then h.choose else x
  have hcab : ∀ x ∈ Z, cab x ∈ C ∧ (q (cab x)).1 = (q x).1 := by
    intro x hx
    have h := hZcab x hx
    simp only [cab, dif_pos h]
    exact h.choose_spec
  have hcabC : ∀ c ∈ C, cab c = c := fun c hc =>
    hCuniq _ (hcab c (hCZ hc)).1 c hc (hcab c (hCZ hc)).2
  let m : ι → ι × ℕ := fun x => if x ∈ Z then (cab x, (q x).2) else (x, 0)
  let tm : ι → Bool := fun x => if x ∈ Z then t x else false
  have hmZ : ∀ x ∈ Z, m x = (cab x, (q x).2) := fun x hx => if_pos hx
  have hmN : ∀ x, x ∉ Z → m x = (x, 0) := fun x hx => if_neg hx
  have htZ : ∀ x ∈ Z, tm x = t x := fun x hx => if_pos hx
  have htN : ∀ x, x ∉ Z → tm x = false := fun x hx => if_neg hx
  have hm : Function.Injective m := by
    intro x y hxy
    by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z
    · rw [hmZ x hx, hmZ y hy] at hxy
      have h1 : cab x = cab y := (Prod.mk.inj hxy).1
      have h2 : (q x).2 = (q y).2 := (Prod.mk.inj hxy).2
      have h3 : (q x).1 = (q y).1 := by
        rw [← (hcab x hx).2, h1, (hcab y hy).2]
      exact hq (Prod.ext h3 h2)
    · rw [hmZ x hx, hmN y hy] at hxy
      have h1 : cab x = y := (Prod.mk.inj hxy).1
      exact absurd (hCZ (h1 ▸ (hcab x hx).1)) hy
    · rw [hmN x hx, hmZ y hy] at hxy
      have h1 : x = cab y := (Prod.mk.inj hxy).1
      exact absurd (hCZ (h1 ▸ (hcab y hy).1)) hx
    · rw [hmN x hx, hmN y hy] at hxy
      exact (Prod.mk.inj hxy).1
  have key : ∀ x : ChordAlgebra R ι, glue R q t (glue R m tm x) = glue R q t x := by
    refine glue_glue R hm hq tm t hq ?_ ?_ ?_
    · intro a
      by_cases ha : a ∈ Z
      · rw [hmZ a ha]
        exact (hcab a ha).2.symm
      · rw [hmN a ha]
    · intro a b hab hlt
      by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
      · right
        have e : cab a = cab b := hCuniq _ (hcab a ha).1 _ (hcab b hb).1
          ((hcab a ha).2.trans (hab.trans (hcab b hb).2.symm))
        rw [hmZ a ha, hmZ b hb]
        refine ⟨e, ?_⟩
        have hf : ¬ t (cab a) = true := by
          rw [(hC _ (hcab a ha).1).1]
          exact Bool.false_ne_true
        show if t (cab a) = true then (q b).2 < (q a).2 else (q a).2 < (q b).2
        rw [if_neg hf]
        exact hlt
      · left
        rw [hmZ a ha, hmN b hb]
        refine (hC _ (hcab a ha).1).2 b ?_ ?_
        · rintro rfl
          exact hb (hCZ (hcab a ha).1)
        · exact hab.symm.trans (hcab a ha).2.symm
      · exfalso
        obtain ⟨s, hs, h1, h2⟩ := hb
        exact ha ⟨s, hs, h1.trans hab.symm, by omega⟩
      · left
        rw [hmN a ha, hmN b hb]
        exact hlt
    · intro a
      by_cases ha : a ∈ Z
      · rw [htZ a ha, hmZ a ha]
        show t a = xor (t a) (t (cab a))
        rw [(hC _ (hcab a ha).1).1, Bool.xor_false]
      · rw [htN a ha, hmN a ha, Bool.false_xor]
  have hYm : ∀ b ∈ C ∪ U, (m b).1 = b ∧ tm b = false ∧
      ∀ a, a ≠ b → (m a).1 = (m b).1 → (m b).2 < (m a).2 := by
    intro b hb
    by_cases hbC : b ∈ C
    · have hbZ := hCZ hbC
      have e : m b = (b, (q b).2) := by rw [hmZ b hbZ, hcabC b hbC]
      refine ⟨by rw [e], by rw [htZ b hbZ]; exact (hC b hbC).1, ?_⟩
      intro a hab h
      rw [e] at h ⊢
      by_cases ha : a ∈ Z
      · rw [hmZ a ha] at h ⊢
        have h' : cab a = b := h
        refine (hC b hbC).2 a hab ?_
        rw [← (hcab a ha).2, h']
      · rw [hmN a ha] at h
        exact absurd h hab
    · have hbU : b ∈ U := hb.resolve_left hbC
      have hbZ : b ∉ Z := by
        rintro ⟨s, hs | hs, h1, h2⟩
        · have := hSU s hs b hbU h1.symm
          omega
        · by_cases e : b = s
          · exact hbC (e ▸ hs)
          · have := (hC s hs).2 b e h1.symm
            omega
      refine ⟨by rw [hmN b hbZ], htN b hbZ, ?_⟩
      intro a hab h
      rw [hmN b hbZ] at h
      by_cases ha : a ∈ Z
      · rw [hmZ a ha] at h
        have h' : cab a = b := h
        exact absurd (h' ▸ (hcab a ha).1) hbC
      · rw [hmN a ha] at h
        exact absurd h hab
  have h1 : glue R m tm (T * Y) = glue R m tm T * Y := by
    rw [glue_mul_of_first hm (fun b hb => ⟨(hYm b hb).2.1, (hYm b hb).2.2⟩) T hY,
      glue_eq_self_of_mem_supportedOn hm (fun b hb => ⟨(hYm b hb).1, (hYm b hb).2.1⟩) hY]
  have hB : glue R m tm T ∈ supportedOn R C := by
    refine supportedOn_mono ?_ (glue_mem_supportedOn hm tm hT)
    rintro _ ⟨s, hs, rfl⟩
    show (m s).1 ∈ C
    rw [hmZ s (hSZ hs)]
    exact (hcab s (hSZ hs)).1
  rw [← key (T * Y), h1, ← (hYC _ hB).eq, glue_mul_of_first hq hC Y hB, key T]

/-- Sliding past a block below a cable.  Let the strands of `C` be last pieces, not turned, of
their glued strands, let `T` be supported on strands `S` that are glued into the glued strands
of `C` after every strand of `U`, and let `Y` be supported on `C` and `U` and commute with
every element supported on `C`.  Then the gluing of `Y` stacked on `T` is the gluing of `T`
stacked on the gluing of `Y`: the end points of `Y` on `C` move below the block formed by
`T`. -/
theorem glue_mul_of_block_below {q : ι → κ × ℕ} (hq : Function.Injective q) {t : ι → Bool}
    {C S U : Set ι}
    (hC : ∀ c ∈ C, t c = false ∧ ∀ a, a ≠ c → (q a).1 = (q c).1 → (q a).2 < (q c).2)
    (hS : ∀ s ∈ S, ∃ c ∈ C, (q s).1 = (q c).1)
    (hSU : ∀ s ∈ S, ∀ a ∈ U, (q a).1 = (q s).1 → (q a).2 < (q s).2)
    {T Y : ChordAlgebra R ι} (hT : T ∈ supportedOn R S) (hY : Y ∈ supportedOn R (C ∪ U))
    (hYC : ∀ B ∈ supportedOn R C, Commute Y B) :
    glue R q t (Y * T) = glue R q t T * glue R q t Y := by
  classical
  have hCuniq : ∀ c ∈ C, ∀ c' ∈ C, (q c).1 = (q c').1 → c = c' := by
    intro c hc c' hc' h
    by_contra hne
    have h1 := (hC c hc).2 c' (Ne.symm hne) h.symm
    have h2 := (hC c' hc').2 c hne h
    omega
  let Z : Set ι := {x | ∃ s ∈ S ∪ C, (q s).1 = (q x).1 ∧ (q s).2 ≤ (q x).2}
  have hCZ : C ⊆ Z := fun c hc => ⟨c, Or.inr hc, rfl, le_rfl⟩
  have hSZ : S ⊆ Z := fun s hs => ⟨s, Or.inl hs, rfl, le_rfl⟩
  have hZcab : ∀ x ∈ Z, ∃ c ∈ C, (q c).1 = (q x).1 := by
    rintro x ⟨s, hs | hs, h1, -⟩
    · obtain ⟨c, hc, h⟩ := hS s hs
      exact ⟨c, hc, h.symm.trans h1⟩
    · exact ⟨s, hs, h1⟩
  let cab : ι → ι := fun x => if h : ∃ c ∈ C, (q c).1 = (q x).1 then h.choose else x
  have hcab : ∀ x ∈ Z, cab x ∈ C ∧ (q (cab x)).1 = (q x).1 := by
    intro x hx
    have h := hZcab x hx
    simp only [cab, dif_pos h]
    exact h.choose_spec
  have hcabC : ∀ c ∈ C, cab c = c := fun c hc =>
    hCuniq _ (hcab c (hCZ hc)).1 c hc (hcab c (hCZ hc)).2
  let m : ι → ι × ℕ := fun x => if x ∈ Z then (cab x, (q x).2) else (x, 0)
  let tm : ι → Bool := fun x => if x ∈ Z then t x else false
  have hmZ : ∀ x ∈ Z, m x = (cab x, (q x).2) := fun x hx => if_pos hx
  have hmN : ∀ x, x ∉ Z → m x = (x, 0) := fun x hx => if_neg hx
  have htZ : ∀ x ∈ Z, tm x = t x := fun x hx => if_pos hx
  have htN : ∀ x, x ∉ Z → tm x = false := fun x hx => if_neg hx
  have hm : Function.Injective m := by
    intro x y hxy
    by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z
    · rw [hmZ x hx, hmZ y hy] at hxy
      have h1 : cab x = cab y := (Prod.mk.inj hxy).1
      have h2 : (q x).2 = (q y).2 := (Prod.mk.inj hxy).2
      have h3 : (q x).1 = (q y).1 := by
        rw [← (hcab x hx).2, h1, (hcab y hy).2]
      exact hq (Prod.ext h3 h2)
    · rw [hmZ x hx, hmN y hy] at hxy
      have h1 : cab x = y := (Prod.mk.inj hxy).1
      exact absurd (hCZ (h1 ▸ (hcab x hx).1)) hy
    · rw [hmN x hx, hmZ y hy] at hxy
      have h1 : x = cab y := (Prod.mk.inj hxy).1
      exact absurd (hCZ (h1 ▸ (hcab y hy).1)) hx
    · rw [hmN x hx, hmN y hy] at hxy
      exact (Prod.mk.inj hxy).1
  have key : ∀ x : ChordAlgebra R ι, glue R q t (glue R m tm x) = glue R q t x := by
    refine glue_glue R hm hq tm t hq ?_ ?_ ?_
    · intro a
      by_cases ha : a ∈ Z
      · rw [hmZ a ha]
        exact (hcab a ha).2.symm
      · rw [hmN a ha]
    · intro a b hab hlt
      by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
      · right
        have e : cab a = cab b := hCuniq _ (hcab a ha).1 _ (hcab b hb).1
          ((hcab a ha).2.trans (hab.trans (hcab b hb).2.symm))
        rw [hmZ a ha, hmZ b hb]
        refine ⟨e, ?_⟩
        have hf : ¬ t (cab a) = true := by
          rw [(hC _ (hcab a ha).1).1]
          exact Bool.false_ne_true
        show if t (cab a) = true then (q b).2 < (q a).2 else (q a).2 < (q b).2
        rw [if_neg hf]
        exact hlt
      · exfalso
        obtain ⟨s, hs, h1, h2⟩ := ha
        exact hb ⟨s, hs, h1.trans hab, by omega⟩
      · left
        rw [hmN a ha, hmZ b hb]
        refine (hC _ (hcab b hb).1).2 a ?_ ?_
        · rintro rfl
          exact ha (hCZ (hcab b hb).1)
        · exact hab.trans (hcab b hb).2.symm
      · left
        rw [hmN a ha, hmN b hb]
        exact hlt
    · intro a
      by_cases ha : a ∈ Z
      · rw [htZ a ha, hmZ a ha]
        show t a = xor (t a) (t (cab a))
        rw [(hC _ (hcab a ha).1).1, Bool.xor_false]
      · rw [htN a ha, hmN a ha, Bool.false_xor]
  have hYm : ∀ b ∈ C ∪ U, (m b).1 = b ∧ tm b = false ∧
      ∀ a, a ≠ b → (m a).1 = (m b).1 → (m a).2 < (m b).2 := by
    intro b hb
    by_cases hbC : b ∈ C
    · have hbZ := hCZ hbC
      have e : m b = (b, (q b).2) := by rw [hmZ b hbZ, hcabC b hbC]
      refine ⟨by rw [e], by rw [htZ b hbZ]; exact (hC b hbC).1, ?_⟩
      intro a hab h
      rw [e] at h ⊢
      by_cases ha : a ∈ Z
      · rw [hmZ a ha] at h ⊢
        have h' : cab a = b := h
        refine (hC b hbC).2 a hab ?_
        rw [← (hcab a ha).2, h']
      · rw [hmN a ha] at h
        exact absurd h hab
    · have hbU : b ∈ U := hb.resolve_left hbC
      have hbZ : b ∉ Z := by
        rintro ⟨s, hs | hs, h1, h2⟩
        · have := hSU s hs b hbU h1.symm
          omega
        · by_cases e : b = s
          · exact hbC (e ▸ hs)
          · have := (hC s hs).2 b e h1.symm
            omega
      refine ⟨by rw [hmN b hbZ], htN b hbZ, ?_⟩
      intro a hab h
      rw [hmN b hbZ] at h
      by_cases ha : a ∈ Z
      · rw [hmZ a ha] at h
        have h' : cab a = b := h
        exact absurd (h' ▸ (hcab a ha).1) hbC
      · rw [hmN a ha] at h
        exact absurd h hab
  have h1 : glue R m tm (Y * T) = Y * glue R m tm T := by
    rw [glue_mul_of_last hm (fun b hb => ⟨(hYm b hb).2.1, (hYm b hb).2.2⟩) hY T,
      glue_eq_self_of_mem_supportedOn hm (fun b hb => ⟨(hYm b hb).1, (hYm b hb).2.1⟩) hY]
  have hB : glue R m tm T ∈ supportedOn R C := by
    refine supportedOn_mono ?_ (glue_mem_supportedOn hm tm hT)
    rintro _ ⟨s, hs, rfl⟩
    show (m s).1 ∈ C
    rw [hmZ s (hSZ hs)]
    exact (hcab s (hSZ hs)).1
  rw [← key (Y * T), h1, (hYC _ hB).eq, glue_mul_of_last hq hC hB Y, key T]

/-- Moving the strands along a one-to-one map of strands is multiplicative. -/
theorem glue_relabel_mul {e : ι → κ} (he : Function.Injective e) (x y : ChordAlgebra R ι) :
    glue R (fun s => (e s, 0)) (fun _ => false) (x * y) =
      glue R (fun s => (e s, 0)) (fun _ => false) x *
        glue R (fun s => (e s, 0)) (fun _ => false) y := by
  have he' : Function.Injective (fun s => (e s, 0)) := fun a b h => he (Prod.mk.inj h).1
  refine glue_mul_of_first he' (S := Set.univ) (fun b _ => ⟨rfl, fun a hab h => ?_⟩) x
    (mem_supportedOn_univ y)
  exact absurd (he h) hab

/-- If `Y` commutes with every element supported on the strands `C`, then `Y` with its strands
moved along a one-to-one map `e` commutes with every element supported on the images of the
strands of `C`; here `e` is assumed to have a one-to-one gluing `g` with `g (e s) = (s, 0)`. -/
theorem commute_glue_relabel {e : ι → κ} (he : Function.Injective e) {g : κ → ι × ℕ}
    (hg : Function.Injective g) (hge : ∀ s, g (e s) = (s, 0)) {C : Set ι} {Y : ChordAlgebra R ι}
    (hY : ∀ B ∈ supportedOn R C, Commute Y B) {B : ChordAlgebra R κ}
    (hB : B ∈ supportedOn R (e '' C)) :
    Commute (glue R (fun s => (e s, 0)) (fun _ => false) Y) B := by
  have he' : Function.Injective (fun s => (e s, 0)) := fun a b h => he (Prod.mk.inj h).1
  have hw : Function.Injective (fun a => (e (g a).1, (g a).2)) := fun a b h =>
    hg (Prod.ext (he (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have hB₀ : glue R g (fun _ => false) B ∈ supportedOn R C := by
    refine supportedOn_mono ?_ (glue_mem_supportedOn hg _ hB)
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    show (g (e c)).1 ∈ C
    rw [hge]
    exact hc
  have hBB : glue R (fun s => (e s, 0)) (fun _ => false) (glue R g (fun _ => false) B) = B := by
    rw [glue_glue R hg he' (fun _ => false) (fun _ => false) hw (t := fun _ => false)
      (fun a => rfl) (fun a b hab hlt => Or.inr ⟨he hab, hlt⟩) (fun a => rfl)]
    refine glue_eq_self_of_mem_supportedOn hw ?_ hB
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨?_, rfl⟩
    show e (g (e c)).1 = e c
    rw [hge]
  have h := (hY _ hB₀).eq
  rw [← hBB]
  show _ * _ = _ * _
  rw [← glue_relabel_mul he, ← glue_relabel_mul he, h]

end ChordAlgebra

namespace Diagram

variable {ι κ : Type*}

/-- The gluing of two copies of every strand: the two copies of the strand `s` become two
neighbouring pieces where `p` has the piece `s`, the first copy above the second one when the
piece is not turned and below it when it is turned. -/
def glueDouble (p : ι → κ × ℕ) (r : ι → Bool) : ι ⊕ ι → κ × ℕ :=
  Sum.elim (fun s => ((p s).1, 2 * (p s).2 + if r s then 0 else 1))
    (fun s => ((p s).1, 2 * (p s).2 + if r s then 1 else 0))

/-- Different copies of strands become different pieces under `Diagram.glueDouble`. -/
theorem glueDouble_injective {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) :
    Function.Injective (glueDouble p r) := by
  rintro (a | a) (b | b) h
  · have h1 : (p a).1 = (p b).1 := (Prod.mk.inj h).1
    have h2 : 2 * (p a).2 + (if r a then 0 else 1) = 2 * (p b).2 + (if r b then 0 else 1) :=
      (Prod.mk.inj h).2
    have h3 : a = b := hp (Prod.ext h1 (by split_ifs at h2 <;> omega))
    rw [h3]
  · have h1 : (p a).1 = (p b).1 := (Prod.mk.inj h).1
    have h2 : 2 * (p a).2 + (if r a then 0 else 1) = 2 * (p b).2 + (if r b then 1 else 0) :=
      (Prod.mk.inj h).2
    have h3 : a = b := hp (Prod.ext h1 (by split_ifs at h2 <;> omega))
    subst h3
    split_ifs at h2 <;> omega
  · have h1 : (p a).1 = (p b).1 := (Prod.mk.inj h).1
    have h2 : 2 * (p a).2 + (if r a then 1 else 0) = 2 * (p b).2 + (if r b then 0 else 1) :=
      (Prod.mk.inj h).2
    have h3 : a = b := hp (Prod.ext h1 (by split_ifs at h2 <;> omega))
    subst h3
    split_ifs at h2 <;> omega
  · have h1 : (p a).1 = (p b).1 := (Prod.mk.inj h).1
    have h2 : 2 * (p a).2 + (if r a then 1 else 0) = 2 * (p b).2 + (if r b then 1 else 0) :=
      (Prod.mk.inj h).2
    have h3 : a = b := hp (Prod.ext h1 (by split_ifs at h2 <;> omega))
    rw [h3]

end Diagram

namespace ChordAlgebra

open Diagram

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Gluing the first copy of the doubled strands is gluing the strands. -/
theorem glue_glueDouble_inl {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (x : ChordAlgebra R ι) :
    glue R (glueDouble p r) (Sum.elim r r)
      (glue R (fun s => ((Sum.inl s : ι ⊕ ι), 0)) (fun _ => false) x) = glue R p r x := by
  have hinl : Function.Injective (fun s : ι => ((Sum.inl s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inl_injective (Prod.mk.inj h).1
  refine glue_glue R hinl (glueDouble_injective hp r) (fun _ => false) (Sum.elim r r) hp
    (fun a => rfl) (fun a b hab hlt => Or.inl ?_) (fun a => (Bool.false_xor _).symm) x
  show 2 * (p a).2 + (if r a then 0 else 1) < 2 * (p b).2 + (if r b then 0 else 1)
  split_ifs <;> omega

/-- Gluing the second copy of the doubled strands is gluing the strands. -/
theorem glue_glueDouble_inr {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (x : ChordAlgebra R ι) :
    glue R (glueDouble p r) (Sum.elim r r)
      (glue R (fun s => ((Sum.inr s : ι ⊕ ι), 0)) (fun _ => false) x) = glue R p r x := by
  have hinr : Function.Injective (fun s : ι => ((Sum.inr s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inr_injective (Prod.mk.inj h).1
  refine glue_glue R hinr (glueDouble_injective hp r) (fun _ => false) (Sum.elim r r) hp
    (fun a => rfl) (fun a b hab hlt => Or.inl ?_) (fun a => (Bool.false_xor _).symm) x
  show 2 * (p a).2 + (if r a then 1 else 0) < 2 * (p b).2 + (if r b then 1 else 0)
  split_ifs <;> omega

/-- The gluing of a product is the gluing of the doubled strands applied to the two factors
placed on the two copies of the strands. -/
theorem glue_mul_eq_glue_glueDouble {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (x y : ChordAlgebra R ι) :
    glue R p r (x * y) = glue R (glueDouble p r) (Sum.elim r r)
      (glue R (fun s => ((Sum.inl s : ι ⊕ ι), 0)) (fun _ => false) x *
        glue R (fun s => ((Sum.inr s : ι ⊕ ι), 0)) (fun _ => false) y) := by
  have hinl : Function.Injective (fun s : ι => ((Sum.inl s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inl_injective (Prod.mk.inj h).1
  have hinr : Function.Injective (fun s : ι => ((Sum.inr s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inr_injective (Prod.mk.inj h).1
  let stk : ι ⊕ ι → ι × ℕ := Sum.elim (fun s => (s, 1)) (fun s => (s, 0))
  have hstk : Function.Injective stk := by
    rintro (a | a) (b | b) h
    · rw [(Prod.mk.inj h).1]
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · rw [(Prod.mk.inj h).1]
  have h1 : Function.Injective (fun s : ι => (s, 1)) := fun a b h => (Prod.mk.inj h).1
  have h0 : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  have ex : glue R stk (fun _ => false)
      (glue R (fun s => ((Sum.inl s : ι ⊕ ι), 0)) (fun _ => false) x) = x := by
    rw [glue_glue R hinl hstk (fun _ => false) (fun _ => false) h1 (t := fun _ => false)
      (fun a => rfl) (fun a b hab hlt => absurd hlt (lt_irrefl _)) (fun a => rfl)]
    exact glue_eq_self_of_mem_supportedOn h1 (fun a _ => ⟨rfl, rfl⟩) (mem_supportedOn_univ x)
  have ey : glue R stk (fun _ => false)
      (glue R (fun s => ((Sum.inr s : ι ⊕ ι), 0)) (fun _ => false) y) = y := by
    rw [glue_glue R hinr hstk (fun _ => false) (fun _ => false) h0 (t := fun _ => false)
      (fun a => rfl) (fun a b hab hlt => absurd hlt (lt_irrefl _)) (fun a => rfl)]
    exact glue_eq_self_of_mem_supportedOn h0 (fun a _ => ⟨rfl, rfl⟩) (mem_supportedOn_univ y)
  have hy : glue R (fun s => ((Sum.inr s : ι ⊕ ι), 0)) (fun _ => false) y ∈
      supportedOn R (Set.range (Sum.inr : ι → ι ⊕ ι)) := by
    refine supportedOn_mono ?_ (glue_mem_supportedOn hinr _ (mem_supportedOn_univ y))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have e : glue R stk (fun _ => false)
      (glue R (fun s => ((Sum.inl s : ι ⊕ ι), 0)) (fun _ => false) x *
        glue R (fun s => ((Sum.inr s : ι ⊕ ι), 0)) (fun _ => false) y) = x * y := by
    rw [glue_mul_of_first hstk (S := Set.range (Sum.inr : ι → ι ⊕ ι)) ?_ _ hy, ex, ey]
    rintro _ ⟨b, rfl⟩
    refine ⟨rfl, ?_⟩
    rintro (a | a) hab h
    · exact Nat.zero_lt_one
    · have h' : a = b := h
      exact absurd (congrArg Sum.inr h') hab
  rw [← e]
  refine glue_glue R hstk hp (fun _ => false) r (glueDouble_injective hp r) ?_ ?_ ?_ _
  · rintro (a | a) <;> rfl
  · rintro (a | a) (b | b) hab hlt
    · have hab' : (p a).1 = (p b).1 := hab
      have hlt' : 2 * (p a).2 + (if r a then 0 else 1) < 2 * (p b).2 + (if r b then 0 else 1) :=
        hlt
      left
      show (p a).2 < (p b).2
      by_contra hcon
      have hab2 : (p a).2 = (p b).2 ∨ (p b).2 < (p a).2 := by omega
      rcases hab2 with h2 | h2
      · have := hp (Prod.ext hab' h2)
        subst this
        exact lt_irrefl _ hlt'
      · split_ifs at hlt' <;> omega
    · have hab' : (p a).1 = (p b).1 := hab
      have hlt' : 2 * (p a).2 + (if r a then 0 else 1) < 2 * (p b).2 + (if r b then 1 else 0) :=
        hlt
      by_cases h2 : (p a).2 = (p b).2
      · have := hp (Prod.ext hab' h2)
        subst this
        right
        refine ⟨rfl, ?_⟩
        show if r a = true then (0 : ℕ) < 1 else (1 : ℕ) < 0
        split_ifs at hlt' ⊢ with hr
        · exact Nat.zero_lt_one
        · omega
      · left
        show (p a).2 < (p b).2
        split_ifs at hlt' <;> omega
    · have hab' : (p a).1 = (p b).1 := hab
      have hlt' : 2 * (p a).2 + (if r a then 1 else 0) < 2 * (p b).2 + (if r b then 0 else 1) :=
        hlt
      by_cases h2 : (p a).2 = (p b).2
      · have := hp (Prod.ext hab' h2)
        subst this
        right
        refine ⟨rfl, ?_⟩
        show if r a = true then (1 : ℕ) < 0 else (0 : ℕ) < 1
        split_ifs at hlt' ⊢ with hr
        · omega
        · exact Nat.zero_lt_one
      · left
        show (p a).2 < (p b).2
        split_ifs at hlt' <;> omega
    · have hab' : (p a).1 = (p b).1 := hab
      have hlt' : 2 * (p a).2 + (if r a then 1 else 0) < 2 * (p b).2 + (if r b then 1 else 0) :=
        hlt
      left
      show (p a).2 < (p b).2
      by_contra hcon
      have hab2 : (p a).2 = (p b).2 ∨ (p b).2 < (p a).2 := by omega
      rcases hab2 with h2 | h2
      · have := hp (Prod.ext hab' h2)
        subst this
        exact lt_irrefl _ hlt'
      · split_ifs at hlt' <;> omega
  · rintro (a | a) <;> exact (Bool.false_xor _).symm

/-- Sliding, cable at the bottom.  Let the strands of `C` be first pieces, not turned, of their
glued strands.  Let `Y` be supported on `C` and `U` and commute with every element supported on
`C`, and let `T` be supported on strands `S` that are glued into the glued strands of `C`,
those outside `C` before every other strand of `U` outside `C`, a strand of both `S` and `U`
outside `C` being turned.  Then in the gluing of `T` stacked on `Y` the end points of `T` form a
block directly above the end points of `Y` on `C`, and these move above the block: the result
is the gluing of `Y` stacked on the gluing of `T`. -/
theorem glue_mul_of_cable_first {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {C S U : Set ι}
    (hC : ∀ c ∈ C, r c = false ∧ ∀ a, a ≠ c → (p a).1 = (p c).1 → (p c).2 < (p a).2)
    (hS : ∀ s ∈ S, ∃ c ∈ C, (p s).1 = (p c).1)
    (hSU : ∀ s ∈ S, s ∉ C → ∀ a ∈ U, a ∉ C → a ≠ s → (p a).1 = (p s).1 → (p s).2 < (p a).2)
    (hr : ∀ s ∈ S, s ∉ C → s ∈ U → r s = true)
    {T Y : ChordAlgebra R ι} (hT : T ∈ supportedOn R S) (hY : Y ∈ supportedOn R (C ∪ U))
    (hYC : ∀ B ∈ supportedOn R C, Commute Y B) :
    glue R p r (T * Y) = glue R p r Y * glue R p r T := by
  have hinl : Function.Injective (fun s : ι => ((Sum.inl s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inl_injective (Prod.mk.inj h).1
  have hinr : Function.Injective (fun s : ι => ((Sum.inr s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inr_injective (Prod.mk.inj h).1
  have hg : Function.Injective
      (Sum.elim (fun s => (s, 1)) (fun s => (s, 0)) : ι ⊕ ι → ι × ℕ) := by
    rintro (a | a) (b | b) h
    · rw [(Prod.mk.inj h).1]
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · rw [(Prod.mk.inj h).1]
  rw [glue_mul_eq_glue_glueDouble hp r T Y,
    glue_mul_of_block_above (glueDouble_injective hp r) (C := Sum.inr '' C) (S := Sum.inl '' S)
      (U := Sum.inr '' (U \ C)) ?_ ?_ ?_
      (supportedOn_mono (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
        (glue_mem_supportedOn hinl _ hT))
      (supportedOn_mono ?_ (glue_mem_supportedOn hinr _ hY))
      (fun B hB => commute_glue_relabel Sum.inr_injective hg (fun _ => rfl) hYC hB),
    glue_glueDouble_inr hp, glue_glueDouble_inl hp]
  · rintro _ ⟨c, hc, rfl⟩
    have hrc : ¬ r c = true := by rw [(hC c hc).1]; exact Bool.false_ne_true
    refine ⟨(hC c hc).1, ?_⟩
    rintro (a | a) hac h
    · have h' : (p a).1 = (p c).1 := h
      show 2 * (p c).2 + (if r c then 1 else 0) < 2 * (p a).2 + (if r a then 0 else 1)
      rw [if_neg hrc]
      by_cases e : a = c
      · subst e
        rw [if_neg hrc]
        omega
      · have := (hC c hc).2 a e h'
        split_ifs <;> omega
    · have h' : (p a).1 = (p c).1 := h
      have e : a ≠ c := fun e => hac (congrArg Sum.inr e)
      show 2 * (p c).2 + (if r c then 1 else 0) < 2 * (p a).2 + (if r a then 1 else 0)
      rw [if_neg hrc]
      have := (hC c hc).2 a e h'
      split_ifs <;> omega
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, hc, h⟩ := hS s hs
    exact ⟨Sum.inr c, ⟨c, hc, rfl⟩, h⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨a, ⟨haU, haC⟩, rfl⟩ h
    have h' : (p a).1 = (p s).1 := h
    show 2 * (p s).2 + (if r s then 0 else 1) < 2 * (p a).2 + (if r a then 1 else 0)
    by_cases e : a = s
    · subst e
      rw [if_pos (hr a hs haC haU), if_pos (hr a hs haC haU)]
      omega
    · have hlt : (p s).2 < (p a).2 := by
        by_cases hsC : s ∈ C
        · exact (hC s hsC).2 a e h'
        · exact hSU s hs hsC a haU haC e h'
      split_ifs <;> omega
  · rintro _ ⟨a, ha, rfl⟩
    by_cases haC : a ∈ C
    · exact Or.inl ⟨a, haC, rfl⟩
    · exact Or.inr ⟨a, ⟨ha.resolve_left haC, haC⟩, rfl⟩

/-- Sliding, cable at the top.  Let the strands of `C` be last pieces, not turned, of their
glued strands.  Let `Y` be supported on `C` and `U` and commute with every element supported on
`C`, and let `T` be supported on strands `S` that are glued into the glued strands of `C`,
those outside `C` after every other strand of `U` outside `C`, a strand of both `S` and `U`
outside `C` being turned.  Then in the gluing of `Y` stacked on `T` the end points of `T` form a
block directly below the end points of `Y` on `C`, and these move below the block: the result
is the gluing of `T` stacked on the gluing of `Y`. -/
theorem glue_mul_of_cable_last {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {C S U : Set ι}
    (hC : ∀ c ∈ C, r c = false ∧ ∀ a, a ≠ c → (p a).1 = (p c).1 → (p a).2 < (p c).2)
    (hS : ∀ s ∈ S, ∃ c ∈ C, (p s).1 = (p c).1)
    (hSU : ∀ s ∈ S, s ∉ C → ∀ a ∈ U, a ∉ C → a ≠ s → (p a).1 = (p s).1 → (p a).2 < (p s).2)
    (hr : ∀ s ∈ S, s ∉ C → s ∈ U → r s = true)
    {T Y : ChordAlgebra R ι} (hT : T ∈ supportedOn R S) (hY : Y ∈ supportedOn R (C ∪ U))
    (hYC : ∀ B ∈ supportedOn R C, Commute Y B) :
    glue R p r (Y * T) = glue R p r T * glue R p r Y := by
  have hinl : Function.Injective (fun s : ι => ((Sum.inl s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inl_injective (Prod.mk.inj h).1
  have hinr : Function.Injective (fun s : ι => ((Sum.inr s : ι ⊕ ι), 0)) := fun a b h =>
    Sum.inr_injective (Prod.mk.inj h).1
  have hg : Function.Injective
      (Sum.elim (fun s => (s, 0)) (fun s => (s, 1)) : ι ⊕ ι → ι × ℕ) := by
    rintro (a | a) (b | b) h
    · rw [(Prod.mk.inj h).1]
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · rw [(Prod.mk.inj h).1]
  rw [glue_mul_eq_glue_glueDouble hp r Y T,
    glue_mul_of_block_below (glueDouble_injective hp r) (C := Sum.inl '' C) (S := Sum.inr '' S)
      (U := Sum.inl '' (U \ C)) ?_ ?_ ?_
      (supportedOn_mono (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
        (glue_mem_supportedOn hinr _ hT))
      (supportedOn_mono ?_ (glue_mem_supportedOn hinl _ hY))
      (fun B hB => commute_glue_relabel Sum.inl_injective hg (fun _ => rfl) hYC hB),
    glue_glueDouble_inr hp, glue_glueDouble_inl hp]
  · rintro _ ⟨c, hc, rfl⟩
    have hrc : ¬ r c = true := by rw [(hC c hc).1]; exact Bool.false_ne_true
    refine ⟨(hC c hc).1, ?_⟩
    rintro (a | a) hac h
    · have h' : (p a).1 = (p c).1 := h
      have e : a ≠ c := fun e => hac (congrArg Sum.inl e)
      show 2 * (p a).2 + (if r a then 0 else 1) < 2 * (p c).2 + (if r c then 0 else 1)
      rw [if_neg hrc]
      have := (hC c hc).2 a e h'
      split_ifs <;> omega
    · have h' : (p a).1 = (p c).1 := h
      show 2 * (p a).2 + (if r a then 1 else 0) < 2 * (p c).2 + (if r c then 0 else 1)
      rw [if_neg hrc]
      by_cases e : a = c
      · subst e
        rw [if_neg hrc]
        omega
      · have := (hC c hc).2 a e h'
        split_ifs <;> omega
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, hc, h⟩ := hS s hs
    exact ⟨Sum.inl c, ⟨c, hc, rfl⟩, h⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨a, ⟨haU, haC⟩, rfl⟩ h
    have h' : (p a).1 = (p s).1 := h
    show 2 * (p a).2 + (if r a then 0 else 1) < 2 * (p s).2 + (if r s then 1 else 0)
    by_cases e : a = s
    · subst e
      rw [if_pos (hr a hs haC haU), if_pos (hr a hs haC haU)]
      omega
    · have hlt : (p a).2 < (p s).2 := by
        by_cases hsC : s ∈ C
        · exact (hC s hsC).2 a e h'
        · exact hSU s hs hsC a haU haC e h'
      split_ifs <;> omega
  · rintro _ ⟨a, ha, rfl⟩
    by_cases haC : a ∈ C
    · exact Or.inl ⟨a, haC, rfl⟩
    · exact Or.inr ⟨a, ⟨ha.resolve_left haC, haC⟩, rfl⟩

end ChordAlgebra

namespace CompletedChordAlgebra

open GradedCompletion

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ]

/-- A formal sum of chord diagrams commutes with the strands of a set `C` when each of its terms
commutes with every element supported on `C`: its end points on `C` can be moved through any
block on these strands. -/
def CommutesOn (C : Set ι) (y : CompletedChordAlgebra R ι) : Prop :=
  ∀ d, ∀ B ∈ ChordAlgebra.supportedOn R C,
    Commute (component (ChordAlgebra.degreePart R ι) d y) B

variable {R}

/-- A formal sum cabled along `f` commutes with the strands over one strand `j`. -/
theorem commutesOn_pull [Fintype μ] (f : μ → Option ι) (j : ι)
    (y : CompletedChordAlgebra R ι) : CommutesOn R {a | f a = some j} (pull R f y) :=
  fun d B hB => by
    rw [component_pull]
    exact ChordAlgebra.commute_pull_of_mem_supportedOn f j _ hB

/-- A product of formal sums that commute with the strands of `C` commutes with them. -/
theorem CommutesOn.mul {C : Set ι} {x y : CompletedChordAlgebra R ι} (hx : CommutesOn R C x)
    (hy : CommutesOn R C y) : CommutesOn R C (x * y) := fun d B hB => by
  rw [component_mul]
  exact Commute.sum_left _ _ _ fun q _ => (hx q.1 B hB).mul_left (hy q.2 B hB)

/-- On the formal sums supported on a set `S` of strands, a gluing depends only on the glued
strands of the strands of `S`, on the order of their pieces on each glued strand and on which of
them are turned. -/
theorem glue_congr_of_supportedOn {p q : ι → κ × ℕ} (hp : Function.Injective p)
    (hq : Function.Injective q) {r r' : ι → Bool} {S : Set ι}
    (h1 : ∀ a ∈ S, (q a).1 = (p a).1)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, (p a).1 = (p b).1 → (p a).2 < (p b).2 → (q a).2 < (q b).2)
    (h3 : ∀ a ∈ S, r' a = r a) {x : CompletedChordAlgebra R ι} (hx : SupportedOn R S x) :
    glue R q r' x = glue R p r x := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_glue,
    ChordAlgebra.glue_congr_of_mem_supportedOn hp hq h1 h2 h3 (hx d)]

/-- Sliding on the completed algebras, cable at the bottom: see
`ChordAlgebra.glue_mul_of_cable_first`. -/
theorem glue_mul_of_cable_first {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {C S U : Set ι}
    (hC : ∀ c ∈ C, r c = false ∧ ∀ a, a ≠ c → (p a).1 = (p c).1 → (p c).2 < (p a).2)
    (hS : ∀ s ∈ S, ∃ c ∈ C, (p s).1 = (p c).1)
    (hSU : ∀ s ∈ S, s ∉ C → ∀ a ∈ U, a ∉ C → a ≠ s → (p a).1 = (p s).1 → (p s).2 < (p a).2)
    (hr : ∀ s ∈ S, s ∉ C → s ∈ U → r s = true)
    {T Y : CompletedChordAlgebra R ι} (hT : SupportedOn R S T)
    (hY : SupportedOn R (C ∪ U) Y) (hYC : CommutesOn R C Y) :
    glue R p r (T * Y) = glue R p r Y * glue R p r T := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_mul, component_mul, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_glue, component_glue, Prod.fst_swap, Prod.snd_swap]
  exact ChordAlgebra.glue_mul_of_cable_first hp hC hS hSU hr (hT q.2) (hY q.1) (hYC q.1)

/-- Sliding on the completed algebras, cable at the top: see
`ChordAlgebra.glue_mul_of_cable_last`. -/
theorem glue_mul_of_cable_last {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {C S U : Set ι}
    (hC : ∀ c ∈ C, r c = false ∧ ∀ a, a ≠ c → (p a).1 = (p c).1 → (p a).2 < (p c).2)
    (hS : ∀ s ∈ S, ∃ c ∈ C, (p s).1 = (p c).1)
    (hSU : ∀ s ∈ S, s ∉ C → ∀ a ∈ U, a ∉ C → a ≠ s → (p a).1 = (p s).1 → (p a).2 < (p s).2)
    (hr : ∀ s ∈ S, s ∉ C → s ∈ U → r s = true)
    {T Y : CompletedChordAlgebra R ι} (hT : SupportedOn R S T)
    (hY : SupportedOn R (C ∪ U) Y) (hYC : CommutesOn R C Y) :
    glue R p r (Y * T) = glue R p r T * glue R p r Y := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_mul, component_mul, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_glue, component_glue, Prod.fst_swap, Prod.snd_swap]
  exact ChordAlgebra.glue_mul_of_cable_last hp hC hS hSU hr (hT q.1) (hY q.2) (hYC q.2)

end CompletedChordAlgebra

end StrandChord
