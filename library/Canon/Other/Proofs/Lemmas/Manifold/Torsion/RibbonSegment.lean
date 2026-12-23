import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSigns
import Mathlib.Data.List.Chain

/-!
# Passing a tetrahedron along one side

The corners of a ribbon are triples of a simplex of the core, a middle simplex above it and one on
a chosen side above that. In a tetrahedron the polygon of middle triangles is a single cycle, so
from the edge of one triangle on a given side a chain of such corners leads round to any other
triangle, each two consecutive ones spanning a full flag.

## Main definitions

* `Canon.IsRibbonCorner`, `Canon.IsRibbonStep`.

## Main results

* `Canon.IsCoreComplex.exists_segment`.
-/

noncomputable section

open Finset

namespace Canon

variable {V : Type} [Fintype V] [LinearOrder V]

/-- A simplex of the core, a middle simplex and one on the side. -/
abbrev RibbonCorner (V : Type) := Finset V × Finset V × Finset V

/-- The simplices of two corners. -/
def cornerFlag (p p' : RibbonCorner V) : Finset (Finset V) :=
  {p.1, p.2.1, p.2.2, p'.1, p'.2.1, p'.2.2}

/-- A simplex of the core below a middle one below one on the side `G`. -/
structure IsRibbonCorner (K : Set (Finset V)) (C : Finset V) (G : Set (Finset V))
    (p : RibbonCorner V) : Prop where
  core_subset : p.1 ⊆ C
  core_nonempty : p.1.Nonempty
  core_le : p.1 ⊆ p.2.1
  middle : IsMiddleFace K C p.2.1
  le_side : p.2.1 ⊆ p.2.2
  middle_notMem : p.2.1 ∉ G
  side_mem : p.2.2 ∈ G

/-- Two corners that differ span a flag of four simplices and share one of their last two. -/
structure IsRibbonStep (p p' : RibbonCorner V) : Prop where
  ne : p ≠ p'
  eq_or_eq : p.2.1 = p'.2.1 ∨ p.2.2 = p'.2.2
  card_flag : (cornerFlag p p').card = 4
  chain : ∀ A ∈ cornerFlag p p', ∀ B ∈ cornerFlag p p', A ⊆ B ∨ B ⊆ A

omit [Fintype V] in
/-- Corners spanning four simplices, each properly in the next, form a step. -/
theorem IsRibbonStep.of_flag {p p' : RibbonCorner V} (hne : p ≠ p')
    (heq : p.2.1 = p'.2.1 ∨ p.2.2 = p'.2.2) {A B D E : Finset V}
    (hf : cornerFlag p p' = {A, B, D, E}) (hAB : A ⊂ B) (hBD : B ⊂ D) (hDE : D ⊂ E) :
    IsRibbonStep p p' := by
  have hAD := hAB.trans hBD
  have hAE := hAD.trans hDE
  have hBE := hBD.trans hDE
  refine ⟨hne, heq, ?_, ?_⟩
  · simp [hf, hAB.ne, hAD.ne, hAE.ne, hBD.ne, hBE.ne, hDE.ne]
  · simp only [hf, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    simp [hAB.subset, hAD.subset, hAE.subset, hBD.subset, hBE.subset, hDE.subset]

variable {K : Set (Finset V)} {C : Finset V} {o : Finset V → ℤ}

omit [Fintype V] in
theorem IsMiddleFace.inter_ssubset {s : Finset V} (h : IsMiddleFace K C s) : s ∩ C ⊂ s :=
  inter_subset_left.ssubset_of_ne fun e => h.not_subset (inter_eq_left.1 e)

namespace IsCoreComplex

variable (h : IsCoreComplex K C o)
include h

omit [Fintype V] in
/-- The corners round a triangle from one of its middle edges to the other. -/
theorem exists_crossing {t b a a' : Finset V} (hb : IsMiddleFace K C b) (hb3 : b.card = 3)
    (ht4 : t.card = 4) (hbt : b ⊆ t) (ha : IsMiddleFace K C a) (ha2 : a.card = 2)
    (ha' : IsMiddleFace K C a') (ha2' : a'.card = 2) (hab : a ∪ a' = b) :
    ∃ l : List (RibbonCorner V), l.Nodup ∧
      (∀ p ∈ l, p.1 ⊆ b ∩ C ∧ p.1.Nonempty ∧ p.2 = (b, t)) ∧
        List.IsChain IsRibbonStep ((a ∩ C, a, t) :: l ++ [(a' ∩ C, a', t)]) := by
  obtain ⟨c, u, hc, -, -, hca⟩ := ha.exists_eq_pair ha2
  obtain ⟨c', u', hc', -, -, hca'⟩ := ha'.exists_eq_pair ha2'
  have hbt' : b ⊂ t := hbt.ssubset_of_ne fun e => by rw [e] at hb3; omega
  have hab₁ : a ⊂ b := (hab ▸ subset_union_left).ssubset_of_ne fun e => by rw [e] at ha2; omega
  have hab₂ : a' ⊂ b := (hab ▸ subset_union_right).ssubset_of_ne fun e => by rw [e] at ha2'; omega
  have h₁ := ha.inter_ssubset
  have h₂ := ha'.inter_ssubset
  have hne₁ : a ≠ b := hab₁.ne
  have hne₂ : b ≠ a' := hab₂.ne.symm
  have hcc : ∀ d, d ∈ ({c, c'} : Finset V) → d ∈ b ∩ C := fun d hd => by
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact inter_subset_inter_right hab₁.subset (hca.ge (mem_singleton_self d))
    · exact inter_subset_inter_right hab₂.subset (hca'.ge (mem_singleton_self d))
  by_cases hcc' : c = c'
  · subst hcc'
    have e : a' ∩ C = a ∩ C := hca'.trans hca.symm
    refine ⟨[(a ∩ C, b, t)], by simp, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨inter_subset_inter_right hab₁.subset, ha.inter_nonempty, trivial⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      refine ⟨.of_flag (by simp [hne₁]) (.inr rfl) ?_ h₁ hab₁ hbt',
        .of_flag (by simp [hne₂]) (.inr rfl) ?_ h₂ hab₂ hbt'⟩
      · ext; simp only [cornerFlag, mem_insert, mem_singleton]; tauto
      · ext; simp only [cornerFlag, mem_insert, mem_singleton, e]; tauto
  · have hbC : b ∩ C = {c, c'} := (eq_of_subset_of_card_le hcc (by
      rw [card_pair hcc']
      exact h.card_core_le _ (h.mem_core hb) inter_subset_right)).symm
    have hlt : ∀ d, d ∈ ({c, c'} : Finset V) → ({d} : Finset V) ⊂ b ∩ C := fun d hd => by
      refine (singleton_subset_iff.2 (hcc d hd)).ssubset_of_ne fun e => ?_
      have := congrArg Finset.card e
      simp [hbC, hcc'] at this
    have hl₁ := hca ▸ hlt c (by simp)
    have hl₂ := hca' ▸ hlt c' (by simp)
    refine ⟨[(a ∩ C, b, t), (b ∩ C, b, t), (a' ∩ C, b, t)], ?_, ?_, ?_⟩
    · have : a ∩ C ≠ a' ∩ C := by
        rw [hca, hca']; exact fun e => hcc' (singleton_inj.1 e)
      simp [(hca ▸ hlt c (by simp)).ne, hl₂.ne.symm, this]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨inter_subset_inter_right hab₁.subset, ha.inter_nonempty, trivial⟩,
        ⟨subset_rfl, hb.inter_nonempty, trivial⟩,
        inter_subset_inter_right hab₂.subset, ha'.inter_nonempty, trivial⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      refine ⟨.of_flag (by simp [hne₁]) (.inr rfl) ?_ h₁ hab₁ hbt',
        .of_flag (by simp [hl₁.ne]) (.inr rfl) ?_ hl₁ hb.inter_ssubset hbt',
        .of_flag (by simp [hl₂.ne.symm]) (.inr rfl) ?_ hl₂ hb.inter_ssubset hbt',
        .of_flag (by simp [hne₂]) (.inr rfl) ?_ h₂ hab₂ hbt'⟩ <;>
      · ext; simp only [cornerFlag, mem_insert, mem_singleton]; tauto

/-- From the edge on a given side of one middle triangle of a tetrahedron a chain of corners leads
to the edge on the other side of another one. -/
theorem exists_segment {t e e' : Finset V} (ht : t ∈ K) (ht4 : t.card = 4)
    (he : IsMiddleFace K C e) (he3 : e.card = 3) (het : e ⊆ t) (he' : IsMiddleFace K C e')
    (he3' : e'.card = 3) (het' : e' ⊆ t) (hne : e ≠ e') {s : ℤ} (hs : IsUnit s) :
    ∃ (a a' : Finset V) (l : List (RibbonCorner V)),
      IsMiddleFace K C a ∧ a.card = 2 ∧ a ⊆ e ∧ sideSign C o t e a = s ∧
      IsMiddleFace K C a' ∧ a'.card = 2 ∧ a' ⊆ e' ∧ sideSign C o t e' a' = -s ∧
      l.head? = some (a ∩ C, a, t) ∧ l.getLast? = some (a' ∩ C, a', t) ∧ l.Nodup ∧
      List.IsChain IsRibbonStep l ∧
      ∀ p ∈ l, p.1 ⊆ C ∧ p.1.Nonempty ∧ p.1 ⊆ p.2.1 ∧ IsMiddleFace K C p.2.1 ∧ p.2.1.card ≤ 3 ∧
        p.2.1 ⊆ t ∧ p.2.1 ≠ e ∧ p.2.1 ≠ e' ∧ p.2.2 = t := by
  -- the middle triangles of the tetrahedron
  let P := {b : Finset V // IsMiddleFace K C b ∧ b.card = 3 ∧ b ⊆ t}
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hedge : ∀ b : P, ∀ r, IsUnit r → ∃ a, (IsMiddleFace K C a ∧ a.card = 2 ∧ a ⊆ b.1 ∧
      sideSign C o t b.1 a = r) ∧ ∀ a₁, IsMiddleFace K C a₁ → a₁.card = 2 → a₁ ⊆ b.1 →
        sideSign C o t b.1 a₁ = r → a₁ = a := by
    rintro ⟨b, hb, hb3, hbt⟩ r hr
    obtain ⟨a₁, a₂, -, -, hiff, hsum⟩ := h.exists_middle_edges hb hb3
    have h₁ := (hiff a₁).2 (.inl rfl)
    have h₂ := (hiff a₂).2 (.inr rfl)
    have u₁ := Int.isUnit_iff.1 (h.isUnit_sideSign ht ht4 hb3 hbt h₁.1 h₁.2.1 h₁.2.2)
    have u₂ := Int.isUnit_iff.1 (h.isUnit_sideSign ht ht4 hb3 hbt h₂.1 h₂.2.1 h₂.2.2)
    have hr' := Int.isUnit_iff.1 hr
    have hop : sideSign C o t b a₁ + sideSign C o t b a₂ = 0 := by
      simp only [sideSign]
      linear_combination (o t * simplexIncidence b t) * hsum
    rcases (show sideSign C o t b a₁ = r ∧ sideSign C o t b a₂ ≠ r ∨
        sideSign C o t b a₂ = r ∧ sideSign C o t b a₁ ≠ r by omega) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨a₁, ⟨h₁.1, h₁.2.1, h₁.2.2, e₁⟩, fun x hx hx2 hxb hxs =>
        ((hiff x).1 ⟨hx, hx2, hxb⟩).resolve_right fun e => e₂ (e ▸ hxs)⟩
    · exact ⟨a₂, ⟨h₂.1, h₂.2.1, h₂.2.2, e₁⟩, fun x hx hx2 hxb hxs =>
        ((hiff x).1 ⟨hx, hx2, hxb⟩).resolve_left fun e => e₂ (e ▸ hxs)⟩
  choose edge hedge₁ hedge₂ using fun b : P => hedge b s hs
  choose back hback₁ hback₂ using fun b : P => hedge b (-s) hs.neg
  have hsucc : ∀ b : P, ∃ b' : P, b' ≠ b ∧ back b' = edge b ∧ b.1 ∩ b'.1 = edge b ∧
      ∀ x : P, back x = edge b → x = b' := by
    intro b
    obtain ⟨ha, ha2, hab, has⟩ := hedge₁ b
    obtain ⟨x, y, hxy, hcap, hiff, hsum⟩ :=
      h.exists_middle_triangles ht ht4 ha ha2 (hab.trans b.2.2.2)
    have hx := (hiff x).2 (.inl rfl)
    have hy := (hiff y).2 (.inr rfl)
    have main : ∀ x y : Finset V, b.1 = x → x ≠ y → x ∩ y = edge b →
        IsMiddleFace K C y ∧ y.card = 3 ∧ y ⊆ t ∧ edge b ⊆ y →
        sideSign C o t x (edge b) + sideSign C o t y (edge b) = 0 →
        (∀ z, IsMiddleFace K C z ∧ z.card = 3 ∧ z ⊆ t ∧ edge b ⊆ z → z = x ∨ z = y) →
        ∃ b' : P, b' ≠ b ∧ back b' = edge b ∧ b.1 ∩ b'.1 = edge b ∧
          ∀ z : P, back z = edge b → z = b' := by
      intro x y hbx hxy hcap hy hsum hall
      subst hbx
      refine ⟨⟨y, hy.1, hy.2.1, hy.2.2.1⟩, fun e => hxy (congrArg Subtype.val e).symm,
        (hback₂ _ _ ha ha2 hy.2.2.2 (by linarith)).symm, hcap, fun z hz => Subtype.ext ?_⟩
      obtain ⟨-, -, hzb, hzs⟩ := hback₁ z
      rcases hall z ⟨z.2.1, z.2.2.1, z.2.2.2, hz ▸ hzb⟩ with e | e
      · rw [hz, e, has] at hzs
        rcases Int.isUnit_iff.1 hs with hs' | hs' <;> omega
      · exact e
    rcases (hiff b.1).1 ⟨b.2.1, b.2.2.1, b.2.2.2, hab⟩ with e | e
    · exact main x y e hxy hcap hy hsum fun z hz => (hiff z).1 hz
    · exact main y x e hxy.symm ((inter_comm y x).trans hcap) hx (by linarith)
        fun z hz => ((hiff z).1 hz).symm
  choose next hnext₁ hnext₂ hnext₃ hnext₄ using hsucc
  have hneq : ∀ b : P, edge b ≠ back b := fun b e => by
    have h₁ := (hedge₁ b).2.2.2
    have h₂ := (hback₁ b).2.2.2
    rw [e] at h₁
    rcases Int.isUnit_iff.1 hs with hs' | hs' <;> omega
  have hinj : Function.Injective next := fun b c e => by
    refine by_contra fun hbc => ?_
    have he : edge b = edge c := by rw [← hnext₂ b, ← hnext₂ c, e]
    obtain ⟨hc, hc2, hcc, hcs⟩ := hedge₁ c
    obtain ⟨x, y, -, -, hiff, hsum⟩ :=
      h.exists_middle_triangles ht ht4 hc hc2 (hcc.trans c.2.2.2)
    obtain ⟨-, -, hbb, hbs⟩ := hedge₁ b
    rw [he] at hbb hbs
    have hb' := (hiff b.1).1 ⟨b.2.1, b.2.2.1, b.2.2.2, hbb⟩
    have hc' := (hiff c.1).1 ⟨c.2.1, c.2.2.1, c.2.2.2, hcc⟩
    have hne : b.1 ≠ c.1 := fun e => hbc (Subtype.ext e)
    rcases hb' with e₁ | e₁ <;> rcases hc' with e₂ | e₂
    all_goals first
      | exact hne (e₁.trans e₂.symm)
      | (rw [e₁] at hbs; rw [e₂] at hcs; rcases Int.isUnit_iff.1 hs with hs' | hs' <;> omega)
  have hnext2 : ∀ b : P, next (next b) ≠ b := fun b e => by
    refine hneq b ?_
    rw [← hnext₃ b, ← e, hnext₂ (next b), ← hnext₃ (next b), e, inter_comm]
  -- the orbit of the first triangle reaches the second
  let b₀ : P := ⟨e, he, he3, het⟩
  let b' : P := ⟨e', he', he3', het'⟩
  let orb : ℕ → P := fun i => next^[i] b₀
  have hreach : ∃ r, orb r = b' := by
    by_contra hno
    simp only [not_exists] at hno
    have hsub : (univ : Finset P).image Subtype.val ⊆ t.powersetCard 3 := fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact mem_powersetCard.2 ⟨y.2.2.2, y.2.2.1⟩
    have h4 : (univ : Finset P).card ≤ 4 := by
      rw [← card_image_of_injective _ Subtype.val_injective]
      exact (card_le_card hsub).trans_eq (by rw [card_powersetCard, ht4]; rfl)
    set c := next b'
    have hc : c ≠ b' := hnext₁ b'
    have hc2 : next c ≠ b' := hnext2 b'
    have hd : next c ≠ c := hnext₁ c
    have e₁ : next b₀ ≠ b₀ := hnext₁ b₀
    have e₂ : next (next b₀) ≠ b₀ := hnext2 b₀
    have e₃ : next (next b₀) ≠ next b₀ := hnext₁ _
    have n₀ : b₀ ≠ b' := hno 0
    have n₁ : next b₀ ≠ b' := hno 1
    have n₂ : next (next b₀) ≠ b' := hno 2
    have n₃ : next (next (next b₀)) ≠ b' := hno 3
    have hall : ∀ x : P, x = b' ∨ x = b₀ ∨ x = next b₀ ∨ x = next (next b₀) := fun x => by
      have hcard : ({b', b₀, next b₀, next (next b₀)} : Finset P).card = 4 := by
        simp [n₀.symm, n₁.symm, n₂.symm, e₁.symm, e₂.symm, e₃.symm]
      have := (eq_of_subset_of_card_le (subset_univ _) (hcard ▸ h4)).ge (mem_univ x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    rcases hall c with e | e | e | e
    · exact hc e
    · rcases hall (next (next (next b₀))) with f | f | f | f
      · exact n₃ f
      · exact n₂ (hinj (f.trans e.symm))
      · exact e₂ (hinj f)
      · exact hnext₁ _ f
    · exact n₀ (hinj e.symm)
    · exact n₁ (hinj e.symm)
  have hr := Nat.find_spec hreach
  set r := Nat.find hreach with hrdef
  have hlt : ∀ i < r, orb i ≠ b' := fun i hi => Nat.find_min hreach hi
  have hne0 : b₀ ≠ b' := fun e => hne (congrArg Subtype.val e)
  have hinjorb : ∀ i ≤ r, ∀ j ≤ r, i < j → orb i ≠ orb j := fun i _ j hj hij e => by
    have hcyc : next^[j - i] b₀ = b₀ := by
      refine hinj.iterate i ?_
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
      exact e.symm
    have : orb (r - (j - i)) = b' := by
      show next^[r - (j - i)] b₀ = b'
      rw [← hr]
      show _ = next^[r] b₀
      conv_rhs => rw [show r = r - (j - i) + (j - i) by omega, Function.iterate_add_apply, hcyc]
    exact hlt _ (by omega) this
  have hr1 : 0 < r := Nat.pos_of_ne_zero fun e => hne0 (by rw [e] at hr; exact hr)
  have horb : ∀ i, orb (i + 1) = next (orb i) := fun i => Function.iterate_succ_apply' next i b₀
  -- the chain up to a triangle of the orbit
  have hchain : ∀ n, n < r → ∃ l : List (RibbonCorner V),
      l.head? = some (edge b₀ ∩ C, edge b₀, t) ∧
      l.getLast? = some (edge (orb n) ∩ C, edge (orb n), t) ∧ l.Nodup ∧
      List.IsChain IsRibbonStep l ∧
      ∀ p ∈ l, p.1 ⊆ C ∧ p.1.Nonempty ∧ p.1 ⊆ p.2.1 ∧ p.2.2 = t ∧
        ((∃ i ≤ n, p.2.1 = edge (orb i)) ∨ ∃ i ≤ n, 0 < i ∧ p.2.1 = (orb i).1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[(edge b₀ ∩ C, edge b₀, t)], rfl, rfl, by simp, List.isChain_singleton _, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      exact ⟨inter_subset_right, (hedge₁ b₀).1.inter_nonempty, inter_subset_left, trivial,
        .inl ⟨0, le_rfl, rfl⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨l, hh, hl, hnd, hc, hp⟩ := ih (by omega)
      set b := orb (n + 1)
      obtain ⟨ha, ha2, hab, -⟩ := hedge₁ (orb n)
      obtain ⟨ha', ha2', hab', -⟩ := hedge₁ b
      have hba : back b = edge (orb n) := by rw [show b = next (orb n) from horb n, hnext₂]
      have hunion : edge (orb n) ∪ edge b = b.1 := by
        obtain ⟨x, y, -, hxy, hiff, -⟩ := h.exists_middle_edges b.2.1 b.2.2.1
        obtain ⟨hz, hz2, hzb, -⟩ := hback₁ b
        have hd := hneq b
        rw [← hba]
        rcases (hiff _).1 ⟨hz, hz2, hzb⟩ with e₁ | e₁ <;>
          rcases (hiff _).1 ⟨ha', ha2', hab'⟩ with e₂ | e₂
        exacts [absurd (e₂.trans e₁.symm) hd, by rw [e₁, e₂]; exact hxy,
          by rw [e₁, e₂, union_comm]; exact hxy, absurd (e₂.trans e₁.symm) hd]
      obtain ⟨m, hmnd, hm, hmc⟩ :=
        h.exists_crossing b.2.1 b.2.2.1 ht4 b.2.2.2 ha ha2 ha' ha2' hunion
      have hnew : ∀ p ∈ m ++ [(edge b ∩ C, edge b, t)], p ∉ l := by
        intro p hpm hpl
        obtain ⟨-, -, -, -, hpx⟩ := hp p hpl
        have hcard : ∀ i, (edge (orb i)).card = 2 ∧ (orb i).1.card = 3 :=
          fun i => ⟨(hedge₁ _).2.1, (orb i).2.2.1⟩
        rcases List.mem_append.1 hpm with hpm | hpm
        · have hx : p.2.1 = b.1 := by rw [(hm p hpm).2.2]
          rcases hpx with ⟨i, hi, e⟩ | ⟨i, hi, -, e⟩
          · have := hcard i
            rw [← e, hx, b.2.2.1] at this
            omega
          · exact hinjorb i (by omega) (n + 1) (by omega) (by omega)
              (Subtype.ext (e.symm.trans hx))
        · obtain rfl := List.mem_singleton.1 hpm
          rcases hpx with ⟨i, hi, e⟩ | ⟨i, hi, -, e⟩
          · refine hinjorb i (by omega) (n + 1) (by omega) (by omega) (hinj ?_)
            exact hnext₄ b (next (orb i)) ((hnext₂ _).trans e.symm)
          · have := hcard i
            rw [← e] at this
            simp [ha2'] at this
      refine ⟨l ++ (m ++ [(edge b ∩ C, edge b, t)]), ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.head?_append, hh]; rfl
      · rw [List.getLast?_append, List.getLast?_append]; rfl
      · refine List.nodup_append.2 ⟨hnd, List.nodup_append.2 ⟨hmnd, List.nodup_singleton _,
          fun p hpm q hq e => ?_⟩, fun p hpl q hq e => hnew q hq (e ▸ hpl)⟩
        obtain rfl := List.mem_singleton.1 hq
        have := congrArg (fun q : RibbonCorner V => q.2.1.card) e
        simp [(hm p hpm).2.2, ha2', b.2.2.1] at this
      · rw [List.cons_append] at hmc
        exact List.isChain_append.2 ⟨hc, hmc.tail, fun x hx y hy => by
          rw [hl] at hx
          obtain rfl := Option.some.inj hx
          exact (List.isChain_cons.1 hmc).1 y hy⟩
      · intro p hpl
        rcases List.mem_append.1 hpl with hpl | hpl
        · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hp p hpl
          exact ⟨h₁, h₂, h₃, h₄, h₅.imp (fun ⟨i, hi, e⟩ => ⟨i, by omega, e⟩)
            fun ⟨i, hi, h0, e⟩ => ⟨i, by omega, h0, e⟩⟩
        rcases List.mem_append.1 hpl with hpl | hpl
        · obtain ⟨h₁, h₂, h₃⟩ := hm p hpl
          refine ⟨h₁.trans inter_subset_right, h₂, ?_, by rw [h₃],
            .inr ⟨n + 1, le_rfl, by omega, by rw [h₃]⟩⟩
          rw [h₃]; exact h₁.trans inter_subset_left
        · obtain rfl := List.mem_singleton.1 hpl
          exact ⟨inter_subset_right, ha'.inter_nonempty, inter_subset_left, rfl,
            .inl ⟨n + 1, le_rfl, rfl⟩⟩
  obtain ⟨l, hh, hl, hnd, hc, hp⟩ := hchain (r - 1) (by omega)
  obtain ⟨ha, ha2, hab, has⟩ := hedge₁ b₀
  obtain ⟨hz, hz2, hzb, hzs⟩ := hback₁ b'
  have hlast : edge (orb (r - 1)) = back b' := by
    rw [← hnext₂ (orb (r - 1)), ← horb, show r - 1 + 1 = r by omega]
    exact congrArg back hr
  rw [hlast] at hl
  refine ⟨edge b₀, back b', l, ha, ha2, hab, has, hz, hz2, hzb, hzs, hh, hl, hnd, hc,
    fun p hpl => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hp p hpl
  rcases h₅ with ⟨i, hi, e⟩ | ⟨i, hi, hi0, e⟩ <;> rw [e]
  · obtain ⟨hx, hx2, hxb, -⟩ := hedge₁ (orb i)
    refine ⟨h₁, h₂, e ▸ h₃, hx, by omega, hxb.trans (orb i).2.2.2, fun f => ?_, fun f => ?_, h₄⟩ <;>
    · rw [f] at hx2
      omega
  · refine ⟨h₁, h₂, e ▸ h₃, (orb i).2.1, (orb i).2.2.1.le, (orb i).2.2.2, fun f => ?_,
      fun f => hlt i (by omega) (Subtype.ext f), h₄⟩
    exact hinjorb 0 (by omega) i (by omega) hi0 (Subtype.ext f.symm)

end IsCoreComplex

end Canon

end
