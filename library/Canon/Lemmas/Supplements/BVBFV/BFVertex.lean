/-
The vertex of BF theory at the boundary.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.HalfEdges
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseValue

/-!
# The vertex of BF theory at the boundary

The interaction of BF theory of a Lie algebra is the sum of the terms `½ f^a_{jk} B_a A^j A^k`.  A
single vertex collapses to a point of `∂₁M` with both fields `A` joined to boundary fields, and to a
point of `∂₂M` with the field `B` joined to one.

## Main definitions

* `Supplements.BVBFV.vertexA`, `Supplements.BVBFV.vertexB`: these subgraphs.

## Main results

* `Supplements.BVBFV.card_add_leaves_le`: on `∂₁M` vertices and leaves are at most as many as the
  letters of the boundary fields.
* `Supplements.BVBFV.exists_eq_vertexA`, `Supplements.BVBFV.exists_eq_vertexB`: there are no
  other subgraphs of one vertex with these boundary fields.
* `Supplements.BVBFV.collapseForm_vertexA`, `Supplements.BVBFV.collapseForm_vertexB`: their
  forms on the boundary are half the structure constants, up to sign.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV BFLikeTheory

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  (b : Module.Basis ι ℝ 𝔤)

/-- On the part where `A` is given every field `A` is joined to a letter or to the field `B` of
another vertex, so the vertices and leaves are at most as many as the letters. -/
theorem card_add_leaves_le {k m : ℕ} {I : Fin m → List ι}
    (Γ : CollapsingGraph (bf n M b) true k I) :
    k + 1 + Fintype.card {h // Γ.partner h = none} ≤ Fintype.card (Σ c, Fin (I c).length) := by
  have hA : ∀ (v : Fin (k + 1)) (p : Fin 2), ∃ h,
      Γ.partner (Sum.inl ⟨v, (p.succ : Fin 3)⟩) = some h := fun v p =>
    Option.ne_none_iff_exists'.1 fun h => by
      have h₁ := Γ.field_leaf _ h
      fin_cases p <;> exact Bool.false_ne_true h₁
  choose g hg using hA
  have hfield : ∀ v p, (g v p).field.isRight = true := fun v p => by
    rw [Γ.field_partner (hg v p)]
    fin_cases p <;> rfl
  -- the place of a field `B`
  let place : FeynmanGraph.HalfEdge (bf n M b) Γ.monomial (fun c => (true, I c)) →
    Fin (k + 1) ⊕ (Σ c, Fin (I c).length) := Sum.map Sigma.fst id
  have hplace : ∀ h h', h.field.isRight = true → h'.field.isRight = true → place h = place h' →
      h = h' := by
    rintro (⟨v, p⟩ | x) (⟨v', p'⟩ | x') h h' e
    · obtain rfl : v = v' := Sum.inl.inj e
      have h₀ : ∀ p : Fin 3, (FeynmanGraph.HalfEdge.field (Sum.inl ⟨v, p⟩ :
          FeynmanGraph.HalfEdge (bf n M b) Γ.monomial fun c => (true, I c))).isRight = true →
            p = 0 := fun p hp => by
        fin_cases p
        exacts [rfl, absurd hp Bool.false_ne_true, absurd hp Bool.false_ne_true]
      rw [h₀ p h, h₀ p' h']
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr.inj e)
  have hinj : Function.Injective (Sum.elim (fun x : Fin (k + 1) × Fin 2 => place (g x.1 x.2))
      fun h : {h // Γ.partner h = none} => place h.1) := by
    rintro (⟨v, p⟩ | ⟨h, hh⟩) (⟨v', p'⟩ | ⟨h', hh'⟩) e
    · have h₁ := hplace _ _ (hfield v p) (hfield v' p') e
      have h₂ := (Γ.partner_partner (hg v p)).symm.trans
        ((congrArg Γ.partner h₁).trans (Γ.partner_partner (hg v' p')))
      obtain ⟨rfl, h₃⟩ := Sigma.mk.inj (Sum.inl.inj (Option.some.inj h₂))
      rw [Fin.succ_injective _ (eq_of_heq h₃)]
    · have h₁ := hplace _ _ (hfield v p) (Γ.field_leaf h' hh') e
      have h₂ := Γ.partner_partner (hg v p)
      rw [h₁, hh'] at h₂
      exact absurd h₂.symm (Option.some_ne_none _)
    · have h₁ := hplace _ _ (Γ.field_leaf h hh) (hfield v' p') e
      have h₂ := Γ.partner_partner (hg v' p')
      rw [← h₁, hh] at h₂
      exact absurd h₂.symm (Option.some_ne_none _)
    · exact congrArg Sum.inr (Subtype.ext (hplace _ _ (Γ.field_leaf h hh) (Γ.field_leaf h' hh') e))
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  omega

/-- There the field `B` of a single vertex is a leaf. -/
theorem partner_eq_none {m : ℕ} {I : Fin m → List ι} (Γ : CollapsingGraph (bf n M b) true 0 I) :
    Γ.partner (Sum.inl ⟨0, (0 : Fin 3)⟩) = none := by
  cases h : Γ.partner (Sum.inl ⟨0, (0 : Fin 3)⟩) with
  | none => rfl
  | some h' =>
    rcases h' with ⟨v, q⟩ | x
    · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)) (Γ.vertex_partner h)
    · exact absurd (Γ.field_partner h) Sum.inr_ne_inl

/-- So a subgraph needs two letters there. -/
theorem isEmpty_of_subsingleton {k m : ℕ} {I : Fin m → List ι}
    (h : Subsingleton (Σ c, Fin (I c).length)) : IsEmpty (CollapsingGraph (bf n M b) true k I) :=
  ⟨fun Γ => by
    have h₁ := card_add_leaves_le b Γ
    have h₂ := Fintype.card_le_one_iff_subsingleton.2 h
    obtain rfl : k = 0 := by omega
    have h₃ := Fintype.card_pos_iff.2 ⟨(⟨_, partner_eq_none b Γ⟩ : {h // Γ.partner h = none})⟩
    omega⟩

/-- On the other part the field `B` of every vertex is joined to a letter or to a field `A`, so
there are leaves. -/
theorem word_ne_nil {k m : ℕ} {I : Fin m → List ι} (Γ : CollapsingGraph (bf n M b) false k I) :
    Γ.word ≠ [] := fun hw => by
  have hl : ∀ h, Γ.partner h ≠ none := fun h h₁ => by
    have h₂ := List.map_eq_nil_iff.1 hw
    exact List.not_mem_nil (h₂ ▸ List.mem_filter.2 ⟨FeynmanGraph.mem_halfEdges Γ.toFeynmanGraph h,
      Option.isNone_iff_eq_none.2 h₁⟩ : h ∈ ([] : List _))
  have hA : ∀ (v : Fin (k + 1)) (p : Fin 2), ∃ v', Γ.partner (Sum.inl ⟨v, (p.succ : Fin 3)⟩) =
      some (Sum.inl ⟨v', (0 : Fin 3)⟩) := fun v p => by
    obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 (hl (Sum.inl ⟨v, (p.succ : Fin 3)⟩))
    have hf : h.field.isRight = true := by
      rw [Γ.field_partner hh]
      fin_cases p <;> rfl
    rcases h with ⟨v', q⟩ | x
    · change Fin 3 at q
      fin_cases q
      exacts [⟨v', hh⟩, absurd hf Bool.false_ne_true, absurd hf Bool.false_ne_true]
    · exact absurd hf Bool.false_ne_true
  choose g hg using hA
  have h := Fintype.card_le_of_injective (fun x : Fin (k + 1) × Fin 2 => g x.1 x.2) (by
    rintro ⟨v, p⟩ ⟨v', p'⟩ e
    have h₂ := (Γ.partner_partner (hg v p)).symm.trans ((congrArg (fun v => Γ.partner
      (Sum.inl ⟨v, (0 : Fin 3)⟩)) e).trans (Γ.partner_partner (hg v' p')))
    obtain ⟨rfl, h₃⟩ := Sigma.mk.inj (Sum.inl.inj (Option.some.inj h₂))
    rw [Fin.succ_injective _ (eq_of_heq h₃)])
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  omega

instance {inA : Bool} (I : Fin 0 → List ι) : IsEmpty (CollapsingGraph (bf n M b) inA 0 I) := by
  cases inA
  · refine ⟨fun Γ => ?_⟩
    cases h : Γ.partner (Sum.inl ⟨0, (0 : Fin 3)⟩) with
    | none => exact absurd (Γ.field_leaf _ h) Bool.false_ne_true.symm
    | some h' =>
      rcases h' with ⟨v, q⟩ | x
      · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)) (Γ.vertex_partner h)
      · exact x.1.elim0
  · exact isEmpty_of_subsingleton b ⟨fun x => x.1.elim0⟩

section TwoFields

/-- The two letters in the given or in the opposite order. -/
def turn (s : Bool) (q : Fin 2) : Fin 2 :=
  bif s then q.rev else q

variable (n M) in
/-- The vertex `B_a A^j A^k` joined to the fields `𝔸^{w 0}` and `𝔸^{w 1}`, in this order or in the
opposite one. -/
def vertexA (w : Fin 2 → ι) (a : ι) (s : Bool) :
    CollapsingGraph (bf n M b) true 0 fun c : Fin 2 => [w c] where
  monomial _ := (a, w (turn s 0), w (turn s 1))
  word_ne_nil _ := List.cons_ne_nil _ _
  partner := Sum.elim (fun h => (![none, some (Sum.inr ⟨turn s 0, (0 : Fin 1)⟩),
      some (Sum.inr ⟨turn s 1, (0 : Fin 1)⟩)] : Fin 3 → Option (FeynmanGraph.HalfEdge (bf n M b)
        (fun _ : Fin (0 + 1) => (a, w (turn s 0), w (turn s 1)))
          fun c : Fin 2 => (true, [w c]))) h.2)
    fun h => some (Sum.inl ⟨0, ((turn s h.1).succ : Fin 3)⟩)
  partner_partner := by
    rintro (⟨v, p⟩ | ⟨c, q⟩) h' h
    · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      all_goals
        obtain rfl := Option.some.inj h
        cases s <;> rfl
    · obtain rfl := Option.some.inj h
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      fin_cases c <;> cases s <;> rfl
  field_partner := by
    rintro (⟨v, p⟩ | ⟨c, q⟩) h' h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      all_goals
        obtain rfl := Option.some.inj h
        rfl
    · obtain rfl := Option.some.inj h
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      fin_cases c <;> cases s <;> rfl
  vertex_partner := by
    rintro (⟨v, p⟩ | x) h' h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      all_goals
        obtain rfl := Option.some.inj h
        exact Sum.inr_ne_inl
    · obtain rfl := Option.some.inj h
      exact Sum.inl_ne_inr
  field_leaf := by
    rintro (⟨v, p⟩ | x) h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h (Option.some_ne_none _) | rfl
    · exact absurd h (Option.some_ne_none _)

/-- These are all the subgraphs with these fields. -/
theorem exists_eq_vertexA {w : Fin 2 → ι}
    (Γ : CollapsingGraph (bf n M b) true 0 fun c : Fin 2 => [w c]) :
    ∃ a s, Γ = vertexA n M b w a s := by
  have hletter : ∀ p : Fin 3, p ≠ 0 → ∃ c : Fin 2,
      Γ.partner (Sum.inl ⟨0, p⟩) = some (Sum.inr ⟨c, (0 : Fin 1)⟩) := fun p hp => by
    cases h : Γ.partner (Sum.inl ⟨0, p⟩) with
    | none =>
      have h1 := Γ.field_leaf _ h
      fin_cases p
      exacts [absurd rfl hp, absurd h1 Bool.false_ne_true, absurd h1 Bool.false_ne_true]
    | some h' =>
      rcases h' with ⟨v, q⟩ | ⟨c, q⟩
      · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)) (Γ.vertex_partner h)
      · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨c, rfl⟩
  obtain ⟨c₁, h₁⟩ := hletter 1 (by decide)
  obtain ⟨c₂, h₂⟩ := hletter 2 (by decide)
  have hne : c₁ ≠ c₂ := fun h => by
    subst h
    have h := (Γ.partner_partner h₁).symm.trans (Γ.partner_partner h₂)
    exact absurd (congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Option.some.inj h))).2))
      (by decide)
  obtain ⟨s, rfl, rfl⟩ : ∃ s, c₁ = turn s 0 ∧ c₂ = turn s 1 := by
    revert hne
    exact (by decide : ∀ c₁ c₂ : Fin 2, c₁ ≠ c₂ → ∃ s, c₁ = turn s 0 ∧ c₂ = turn s 1) c₁ c₂
  have h₀ := partner_eq_none b Γ
  obtain ⟨a, ha⟩ : ∃ a, Γ.monomial = fun _ => (a, w (turn s 0), w (turn s 1)) :=
    ⟨(Γ.monomial 0).1, funext fun v => by
      obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Prod.ext rfl (Prod.ext (Sum.inr.inj (Γ.field_partner h₁)).symm
        (Sum.inr.inj (Γ.field_partner h₂)).symm)⟩
  have h₃ : ∀ c : Fin 2, Γ.partner (Sum.inr ⟨c, (0 : Fin 1)⟩) =
      some (Sum.inl ⟨0, ((turn s c).succ : Fin 3)⟩) := fun c => by
    have h : c = turn s 0 ∨ c = turn s 1 := by revert c; cases s <;> decide
    rcases h with rfl | rfl
    · exact (Γ.partner_partner h₁).trans (by cases s <;> rfl)
    · exact (Γ.partner_partner h₂).trans (by cases s <;> rfl)
  refine ⟨a, s, ?_⟩
  obtain ⟨⟨⟨τ, _, f, _, _⟩, _⟩, _⟩ := Γ
  obtain rfl : τ = fun _ => (a, w (turn s 0), w (turn s 1)) := ha
  obtain rfl : f = (vertexA n M b w a s).partner := by
    funext h
    rcases h with ⟨v, p⟩ | ⟨c, q⟩
    · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change Fin 3 at p
      fin_cases p
      exacts [h₀, h₁, h₂]
    · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h₃ c
  rfl

/-- A sum over the subgraphs with these fields. -/
theorem sum_vertexA {R : Type} [AddCommMonoid R] {w : Fin 2 → ι} {I : Fin 2 → List ι}
    (hI : I = fun c => [w c]) (f : ∀ I : Fin 2 → List ι, CollapsingGraph (bf n M b) true 0 I → R) :
    ∑ Γ, f I Γ = ∑ a, ∑ s, f _ (vertexA n M b w a s) := by
  subst hI
  have h : Function.Bijective fun x : ι × Bool => vertexA n M b w x.1 x.2 := by
    refine ⟨fun x y h => Prod.ext ?_ ?_, fun Γ => ?_⟩
    · exact congrArg (fun Γ : CollapsingGraph (bf n M b) true 0 fun c : Fin 2 => [w c] =>
        (Γ.monomial 0).1) h
    · have h1 := congrArg (fun Γ : CollapsingGraph (bf n M b) true 0 fun c : Fin 2 => [w c] =>
        (Γ.partner (Sum.inl ⟨0, (1 : Fin 3)⟩)).elim (0 : Fin 2) (Sum.elim (fun _ => 0) Sigma.fst)) h
      exact (by decide : ∀ s s' : Bool, turn s 0 = turn s' 0 → s = s') _ _ h1
    · obtain ⟨a, s, rfl⟩ := exists_eq_vertexA b Γ
      exact ⟨(a, s), rfl⟩
  rw [← Fintype.sum_prod_type', ← (Equiv.ofBijective _ h).sum_comp]
  rfl

variable (w : Fin 2 → ι) (a : ι) (s : Bool)

theorem edges_vertexA : (vertexA n M b w a s).edges =
    [(Sum.inl ⟨0, (1 : Fin 3)⟩, Sum.inr ⟨turn s 0, (0 : Fin 1)⟩),
      (Sum.inl ⟨0, (2 : Fin 3)⟩, Sum.inr ⟨turn s 1, (0 : Fin 1)⟩)] := rfl

theorem leaves_vertexA : (vertexA n M b w a s).leaves = [Sum.inl ⟨0, (0 : Fin 3)⟩] := rfl

theorem formDegree_vertexA : (vertexA n M b w a s).formDegree = 0 := by
  show (∑ _ : Fin (0 + 1), 0) + 2 * n - (0 * (n + 1) + 2 * n) = 0
  simp

variable {b w a s} in
/-- The places of the factors in the Feynman rules. -/
def keyA : (vertexA n M b w a s).ActionFactor → ℕ
  | some (Sum.inl (Sum.inl _)) => 0
  | some (Sum.inr (Sum.inl h)) => if (h.2 : ℕ) = 0 then 8 else 2 * h.2 - 1
  | some (Sum.inr (Sum.inr h)) => 2 + 2 * turn s h.1
  | none => 5
  | some (Sum.inl (Sum.inr c)) => 6 + c

theorem sign_vertexA : (vertexA n M b w a s).sign = (bif s then (n - 1 : ℤ) else 0).negOnePow := by
  rw [CollapsingGraph.sign, reorderingSign_eq_sortingSign _ (key := keyA)]
  · have h : sortingSign (keyed (vertexA n M b w a s).factorDegree keyA
        ((((List.finRange (0 + 1)).map Sum.inl ++ (List.finRange 2).map Sum.inr).flatMap fun x =>
          some (Sum.inl x) :: (FeynmanGraph.halfEdgesAt (bf n M b) (vertexA n M b w a s).monomial
            (fun c : Fin 2 => (true, [w c])) x).map (some ∘ Sum.inr)) ++ [none])) =
        sortingSign [(((0 : ℕ) : ℤ), 0), ((n : ℤ) - 1, 8), (1, 1), (1, 3),
          (compositeDegree n true 1, 6), ((n : ℤ) - 1, 2 + 2 * (turn s 0 : ℕ)),
          (compositeDegree n true 1, 7), ((n : ℤ) - 1, 2 + 2 * (turn s 1 : ℕ)),
          (-((0 * (n + 1) + 2 * n : ℕ) : ℤ), 5)] := rfl
    rw [h, show (vertexA n M b w a s).edges.length = 2 from rfl,
      show (vertexA n M b w a s).derivatives = 1 from rfl,
      show (vertexA n M b w a s).word.length = 1 from rfl, Fin.prod_univ_two]
    cases s
    · simp only [sortingSign, sortingParity, wordSign, ← Int.negOnePow_add]
      simp [compositeDegree, turn]
      exact Int.negOnePow_even _ ⟨3 * n - 3, by ring⟩
    · simp only [sortingSign, sortingParity, wordSign, ← Int.negOnePow_add]
      simp [compositeDegree, turn]
      obtain ⟨c, hc⟩ := Int.even_mul_succ_self ((n : ℤ) - 2)
      exact (Int.negOnePow_eq_iff _ _).2 ⟨c + 3 * n - 3, by linear_combination hc⟩
  · show ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)),
      some (Sum.inr (Sum.inr ⟨turn s 0, (0 : Fin 1)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)),
      some (Sum.inr (Sum.inr ⟨turn s 1, (0 : Fin 1)⟩)), none, some (Sum.inl (Sum.inr 0)),
      some (Sum.inl (Sum.inr 1)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩))] :
        List (vertexA n M b w a s).ActionFactor).Pairwise fun x y => keyA x < keyA y
    cases s <;> simp [keyA, turn]
  · show ∀ x ∈ ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)),
      some (Sum.inl (Sum.inr 0)), some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)),
      some (Sum.inl (Sum.inr 1)), some (Sum.inr (Sum.inr ⟨1, (0 : Fin 1)⟩)), none] :
        List (vertexA n M b w a s).ActionFactor), x ∈ ([some (Sum.inl (Sum.inl 0)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)),
      some (Sum.inr (Sum.inr ⟨turn s 0, (0 : Fin 1)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)),
      some (Sum.inr (Sum.inr ⟨turn s 1, (0 : Fin 1)⟩)), none, some (Sum.inl (Sum.inr 0)),
      some (Sum.inl (Sum.inr 1)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩))] :
        List (vertexA n M b w a s).ActionFactor)
    cases s <;> simp [turn]

/-- The coefficient of the vertex on the boundary. -/
theorem wedgeValue_vertexA {P : PolarisedManifold n} (y : P.N)
    (v : Fin (vertexA n P.M b w a s).formDegree → EuclideanSpace ℝ (Fin n)) :
    wedgeValue ((vertexA n P.M b w a s).boundaryCoefficients y) v =
      2⁻¹ * b.repr ⁅b (w (turn s 0)), b (w (turn s 1))⁆ a := by
  rw [wedgeValue_congr_cast _ (formDegree_vertexA b w a s).symm]
  exact wedgeValue_singleton_apply _ _

/-- **The form of the vertex** is half the structure constant. -/
theorem collapseForm_vertexA {P : PolarisedManifold n} (W : ResidualSpace P) (hn : n ≠ 0) {y : P.N}
    (hy : y ∈ P.aPart) (v : Fin (vertexA n P.M b w a s).formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm (vertexA n P.M b w a s) y v = 2⁻¹ * b.repr ⁅b (w 0), b (w 1)⁆ a := by
  rw [collapseForm_of_length W _ rfl hy, wedgeValue_vertexA, sign_vertexA]
  have h : relativeSign P.boundaryOrientation y 2 * ∫ u in relativeDomain (n := n) (k' := 0) 2,
      wedgeValue ((vertexA n P.M b w a s).edges.map fun e =>
        (⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩ : HomForm (CollapseSpace n 0 2)))
          (fun i => (0, relativeFrame i)) = bif s then (-1) ^ n else 1 := by
    have h₁ := W.integral_star_of_mem_aPart (m := 2) (Or.inl hn) hy
    rw [mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow] at h₁
    cases s
    · exact h₁
    · have h₂ : ∀ u, wedgeValue ((vertexA n P.M b w a true).edges.map fun e =>
          (⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩ : HomForm (CollapseSpace n 0 2)))
            (fun i => (0, relativeFrame (n := n) (k' := 0) (m := 2) i)) =
          (-1) ^ n * wedgeValue ((List.finRange 2).map fun c =>
            (⟨n, W.limitingPropagator y (Sum.inl 0) (Sum.inr c) u⟩ : HomForm (CollapseSpace n 0 2)))
              (fun i => (0, relativeFrame i)) := fun u =>
        (wedgeValue_swap _ _ [] _).trans (congrArg (· * _)
          (neg_one_pow_congr (Nat.even_mul.trans (or_self_iff))))
      simp_rw [h₂, MeasureTheory.integral_const_mul]
      rw [mul_left_comm, h₁, mul_one]
      rfl
  rw [h]
  cases s
  · simp [turn]
  · have h₃ : (((((n : ℤ) - 1).negOnePow : ℤˣ) : ℤ) : ℝ) * (-1) ^ n = -1 := by
      rw [Int.negOnePow_sub, Int.negOnePow_one]
      simp [← mul_pow]
    refine (congrArg (· * _) h₃).trans ?_
    show -1 * (2⁻¹ * b.repr ⁅b (w 1), b (w 0)⁆ a) = _
    rw [← lie_skew, map_neg]
    simp

end TwoFields

section OneField

variable (n M) in
/-- The vertex `B_a A^j A^k` joined to the field `𝔹_a`. -/
def vertexB (a j k : ι) : CollapsingGraph (bf n M b) false 0 fun _ : Fin 1 => [a] where
  monomial _ := (a, j, k)
  word_ne_nil _ := List.cons_ne_nil _ _
  partner := Sum.elim (fun h => (![some (Sum.inr ⟨0, (0 : Fin 1)⟩), none, none] :
      Fin 3 → Option (FeynmanGraph.HalfEdge (bf n M b) (fun _ : Fin (0 + 1) => (a, j, k))
        fun _ : Fin 1 => (false, [a]))) h.2)
    fun _ => some (Sum.inl ⟨0, (0 : Fin 3)⟩)
  partner_partner := by
    rintro (⟨v, p⟩ | ⟨c, q⟩) h' h
    · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      obtain rfl := Option.some.inj h
      rfl
    · obtain rfl := Option.some.inj h
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  field_partner := by
    rintro (⟨v, p⟩ | ⟨c, q⟩) h' h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      obtain rfl := Option.some.inj h
      rfl
    · obtain rfl := Option.some.inj h
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  vertex_partner := by
    rintro (⟨v, p⟩ | x) h' h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      obtain rfl := Option.some.inj h
      exact Sum.inr_ne_inl
    · obtain rfl := Option.some.inj h
      exact Sum.inl_ne_inr
  field_leaf := by
    rintro (⟨v, p⟩ | x) h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h (Option.some_ne_none _) | rfl
    · exact absurd h (Option.some_ne_none _)

/-- These are all the subgraphs with this field. -/
theorem exists_eq_vertexB {a : ι} (Γ : CollapsingGraph (bf n M b) false 0 fun _ : Fin 1 => [a]) :
    ∃ j k, Γ = vertexB n M b a j k := by
  have h₀ : Γ.partner (Sum.inl ⟨0, (0 : Fin 3)⟩) = some (Sum.inr ⟨0, (0 : Fin 1)⟩) := by
    cases h : Γ.partner (Sum.inl ⟨0, (0 : Fin 3)⟩) with
    | none => exact absurd (Γ.field_leaf _ h) Bool.false_ne_true.symm
    | some h' =>
      rcases h' with ⟨v, q⟩ | ⟨c, q⟩
      · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)) (Γ.vertex_partner h)
      · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
  have h₁ : ∀ p : Fin 3, p ≠ 0 → Γ.partner (Sum.inl ⟨0, p⟩) = none := fun p hp => by
    cases h : Γ.partner (Sum.inl ⟨0, p⟩) with
    | none => rfl
    | some h' =>
      rcases h' with ⟨v, q⟩ | ⟨c, q⟩
      · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)) (Γ.vertex_partner h)
      · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        have h₃ := (Γ.partner_partner h).symm.trans (Γ.partner_partner h₀)
        exact absurd (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Option.some.inj h₃))).2) hp
  obtain ⟨j, k, ha⟩ : ∃ j k, Γ.monomial = fun _ => (a, j, k) :=
    ⟨(Γ.monomial 0).2.1, (Γ.monomial 0).2.2, funext fun v => by
      obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Prod.ext (Sum.inl.inj (Γ.field_partner h₀)).symm rfl⟩
  have h₂ := Γ.partner_partner h₀
  refine ⟨j, k, ?_⟩
  obtain ⟨⟨⟨τ, _, f, _, _⟩, _⟩, _⟩ := Γ
  obtain rfl : τ = fun _ => (a, j, k) := ha
  obtain rfl : f = (vertexB n M b a j k).partner := by
    funext h
    rcases h with ⟨v, p⟩ | ⟨c, q⟩
    · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change Fin 3 at p
      fin_cases p
      exacts [h₀, h₁ 1 (by decide), h₁ 2 (by decide)]
    · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h₂
  rfl

/-- A sum over the subgraphs with this field. -/
theorem sum_vertexB {R : Type} [AddCommMonoid R] {a : ι} {I : Fin 1 → List ι}
    (hI : I = fun _ => [a]) (f : ∀ I : Fin 1 → List ι, CollapsingGraph (bf n M b) false 0 I → R) :
    ∑ Γ, f I Γ = ∑ j, ∑ k, f _ (vertexB n M b a j k) := by
  subst hI
  have h : Function.Bijective fun x : ι × ι => vertexB n M b a x.1 x.2 := by
    refine ⟨fun x y h => ?_, fun Γ => ?_⟩
    · exact congrArg (fun Γ : CollapsingGraph (bf n M b) false 0 fun _ : Fin 1 => [a] =>
        (Γ.monomial 0).2) h
    · obtain ⟨j, k, rfl⟩ := exists_eq_vertexB b Γ
      exact ⟨(j, k), rfl⟩
  rw [← Fintype.sum_prod_type', ← (Equiv.ofBijective _ h).sum_comp]
  rfl

variable (a j k : ι)

theorem formDegree_vertexB : (vertexB n M b a j k).formDegree = 0 := by
  show (∑ _ : Fin (0 + 1), 0) + 1 * n - (0 * (n + 1) + 1 * n) = 0
  simp

variable {b a j k} in
/-- The places of the factors in the Feynman rules. -/
def keyB : (vertexB n M b a j k).ActionFactor → ℕ
  | some (Sum.inl (Sum.inl _)) => 0
  | some (Sum.inr (Sum.inr _)) => 1
  | some (Sum.inr (Sum.inl h)) => if (h.2 : ℕ) = 0 then 2 else 5 + h.2
  | none => 3
  | some (Sum.inl (Sum.inr _)) => 4

theorem sign_vertexB : (vertexB n M b a j k).sign = -1 := by
  rw [CollapsingGraph.sign, reorderingSign_eq_sortingSign _ (key := keyB)]
  · have h : sortingSign (keyed (vertexB n M b a j k).factorDegree keyB
        ((((List.finRange (0 + 1)).map Sum.inl ++ (List.finRange 1).map Sum.inr).flatMap fun x =>
          some (Sum.inl x) :: (FeynmanGraph.halfEdgesAt (bf n M b) (vertexB n M b a j k).monomial
            (fun _ : Fin 1 => (false, [a])) x).map (some ∘ Sum.inr)) ++ [none])) =
        sortingSign [(((0 : ℕ) : ℤ), 0), ((n : ℤ) - 1, 2), (1, 6), (1, 7),
          (compositeDegree n false 1, 4), (1, 1), (-((0 * (n + 1) + 1 * n : ℕ) : ℤ), 3)] := rfl
    rw [h, show (vertexB n M b a j k).edges.length = 1 from rfl,
      show (vertexB n M b a j k).derivatives = 2 from rfl,
      show (vertexB n M b a j k).word.length = 2 from rfl, Fin.prod_univ_one]
    simp only [sortingSign, sortingParity, wordSign, ← Int.negOnePow_add]
    simp [compositeDegree]
    obtain ⟨c, hc⟩ := Int.even_mul_succ_self ((n : ℤ) - 2)
    exact Int.negOnePow_odd _ ⟨-c + 4 * n, by linear_combination -hc⟩
  · show ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)), none, some (Sum.inl (Sum.inr 0)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩))] :
        List (vertexB n M b a j k).ActionFactor).Pairwise fun x y => keyB x < keyB y
    simp [keyB]
  · show ∀ x ∈ ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)),
      some (Sum.inl (Sum.inr 0)), some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)), none] :
        List (vertexB n M b a j k).ActionFactor), x ∈ ([some (Sum.inl (Sum.inl 0)),
      some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)), none,
      some (Sum.inl (Sum.inr 0)), some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩))] : List (vertexB n M b a j k).ActionFactor)
    simp

/-- **The form of the vertex** is minus half the structure constant. -/
theorem collapseForm_vertexB {P : PolarisedManifold n} (W : ResidualSpace P) {y : P.N}
    (hy : y ∈ P.aPartᶜ) (v : Fin (vertexB n P.M b a j k).formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm (vertexB n P.M b a j k) y v = -(2⁻¹ * b.repr ⁅b j, b k⁆ a) := by
  have h : wedgeValue ((vertexB n P.M b a j k).boundaryCoefficients y) v =
      2⁻¹ * b.repr ⁅b j, b k⁆ a := by
    rw [wedgeValue_congr_cast _ (formDegree_vertexB b a j k).symm]
    exact wedgeValue_singleton_apply _ _
  rw [W.collapseForm_star (vertexB n P.M b a j k) (Or.inr le_rfl) rfl hy, sign_vertexB, h]
  simp

end OneField

end Supplements.BVBFV
