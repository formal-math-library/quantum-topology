/-
Morphisms between equal sequences of intervals.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Between

/-!
# Morphisms that agree up to equality of sequences

Composites of operations on blocks of intervals have sources and targets that are equal lists, but
not by definition. Two morphisms agree if their ends are equal and the strips identify them.

## Main definitions

* `StatementNotions.OpenModuli.Universal.Agree`: the relation.

## Main results

* `StatementNotions.OpenModuli.Universal.between_between`: operations inside a block.
* `StatementNotions.OpenModuli.Universal.between_exchange`: operations on disjoint blocks commute by
  the Koszul rule.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {a a' a'' b b' b'' c c' e e' x x' w w' : List (L × L)}

/-- Two morphisms between equal sequences that the strips identify. -/
def Agree (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (g : (sequence a' : ChainCategory S K d) ⟶ sequence b') : Prop :=
  ∃ (ha : a = a') (hb : b' = b), f = same ha ≫ g ≫ same hb

theorem Agree.refl (f : (sequence a : ChainCategory S K d) ⟶ sequence b) : Agree f f :=
  ⟨rfl, rfl, by simp only [same_rfl, Category.id_comp, Category.comp_id]⟩

theorem Agree.of_eq {f g : (sequence a : ChainCategory S K d) ⟶ sequence b} (h : f = g) :
    Agree f g := h ▸ Agree.refl f

theorem Agree.eq {f g : (sequence a : ChainCategory S K d) ⟶ sequence b} (h : Agree f g) :
    f = g := by
  obtain ⟨_, _, rfl⟩ := h
  simp only [same_rfl, Category.id_comp, Category.comp_id]

theorem Agree.symm {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (h : Agree f g) : Agree g f := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact (Agree.eq ⟨rfl, rfl, h⟩) ▸ Agree.refl _

theorem Agree.trans {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'}
    {h : (sequence a'' : ChainCategory S K d) ⟶ sequence b''} (H : Agree f g) (H' : Agree g h) :
    Agree f h := by
  obtain ⟨rfl, rfl, H⟩ := H
  exact (Agree.eq ⟨rfl, rfl, H⟩) ▸ H'

theorem Agree.comp {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {f' : (sequence a' : ChainCategory S K d) ⟶ sequence b'}
    {g : (sequence b : ChainCategory S K d) ⟶ sequence c}
    {g' : (sequence b' : ChainCategory S K d) ⟶ sequence c'} (h : Agree f f') (h' : Agree g g') :
    Agree (f ≫ g) (f' ≫ g') := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨_, rfl, h'⟩ := h'
  rw [Agree.eq ⟨rfl, rfl, h⟩, Agree.eq ⟨rfl, rfl, h'⟩]
  exact Agree.refl _

theorem agree_same_comp (h : a = b) (f : (sequence b : ChainCategory S K d) ⟶ sequence c) :
    Agree (same h ≫ f) f := by
  subst h
  rw [same_rfl, Category.id_comp]
  exact Agree.refl f

theorem agree_comp_same (f : (sequence a : ChainCategory S K d) ⟶ sequence b) (h : b = c) :
    Agree (f ≫ same h) f := by
  subst h
  rw [same_rfl, Category.comp_id]
  exact Agree.refl f

theorem Agree.between {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {f' : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (hc : c = c') (h : Agree f f')
    (he : e = e') : Agree (between c f e) (between c' f' e') := by
  obtain ⟨rfl, rfl, h⟩ := h
  subst hc he
  rw [Agree.eq ⟨rfl, rfl, h⟩]
  exact Agree.refl _

theorem Agree.smul {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {f' : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (h : Agree f f') (r : ℤˣ) :
    Agree (r • f) (r • f') := by
  obtain ⟨rfl, rfl, h⟩ := h
  rw [Agree.eq ⟨rfl, rfl, h⟩]
  exact Agree.refl _

/-- A morphism beside further intervals does not depend on their order. -/
theorem perm_beside_perm (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (ρ : IntervalPerm x x') (σ : IntervalPerm w (x ++ a)) (τ : IntervalPerm (x ++ b) w')
    (σ' : IntervalPerm w (x' ++ a)) (τ' : IntervalPerm (x' ++ b) w')
    (h : ∀ i, (σ.trans (ρ.append (IntervalPerm.refl a))).pos i = σ'.pos i)
    (h' : ∀ i, τ.pos i = ((ρ.append (IntervalPerm.refl b)).trans τ').pos i) :
    perm σ ≫ beside x f ≫ perm τ = perm σ' ≫ beside x' f ≫ perm τ' := by
  rw [← IntervalPerm.ext_pos h, IntervalPerm.ext_pos h', ← perm_comp, ← perm_comp,
    ← Category.assoc (beside x f), perm_beside]
  simp only [Category.assoc]

theorem between_comp (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (g : (sequence b : ChainCategory S K d) ⟶ sequence b') :
    between c (f ≫ g) e = between c f e ≫ between c g e := by
  simp only [between, beside_comp, Category.assoc, perm_comp_assoc]
  rw [show (IntervalPerm.swapLast c e b).trans (IntervalPerm.swapLast c b e) = IntervalPerm.refl _
    from IntervalPerm.ext_pos fun i => by
      have := i.2
      simp only [List.length_append] at this
      simp only [IntervalPerm.pos_trans, IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
      grind, perm_refl, Category.id_comp]

theorem agree_beside_between (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    Agree (beside c' (between c f e)) (between (c' ++ c) f e) := by
  rw [beside_between]
  exact (agree_same_comp _ _).trans (agree_comp_same _ _)

/-- An operation inside a block is an operation between more intervals. -/
theorem between_between (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    Agree (between c (between c' f e') e) (between (c ++ c') f (e' ++ e)) := by
  refine ⟨by simp only [List.append_assoc], by simp only [List.append_assoc], ?_⟩
  rw [between_eq_swap (c := c), beside_between, between_eq_swap (c := c ++ c'),
    between_eq_swap (c := c ++ c')]
  simp only [beside_comp, beside_perm, beside_beside (c := e), same, Category.assoc,
    perm_comp, perm_comp_assoc]
  refine perm_beside_perm (beside (c ++ c') f) (IntervalPerm.swap e e') _ _ _ _ (fun i => ?_)
    fun i => ?_
  · have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swap]
    grind
  · have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swap]
    grind

theorem between_mem {p : ℤ} {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    (hf : f ∈ homDeg _ _ p) : between c f e ∈ homDeg _ _ p := by
  have h := comp_mem (perm_mem (IntervalPerm.swapLast c a e))
    (comp_mem (beside_mem (c := c ++ e) hf) (perm_mem (IntervalPerm.swapLast c e b)))
  rw [between]
  simpa using h

/-- Operations on disjoint blocks commute by the Koszul rule. -/
theorem between_exchange {p q : ℤ} {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (hf : f ∈ homDeg _ _ p)
    (hg : g ∈ homDeg _ _ q) (h : (c ++ b) ++ ((e ++ a') ++ e') = (((c ++ b) ++ e) ++ a') ++ e')
    (h' : (((c ++ a) ++ e) ++ b') ++ e' = (c ++ a) ++ ((e ++ b') ++ e')) :
    Agree (between c f ((e ++ a') ++ e') ≫ same h ≫ between ((c ++ b) ++ e) g e')
      ((p * q).negOnePow • (between ((c ++ a) ++ e) g e' ≫ same h' ≫
        between c f ((e ++ b') ++ e'))) := by
  have key := between_beside (c := c) hf (between_mem (c := e) (e := e') hg)
  refine ((Agree.refl _).comp ((agree_same_comp _ _).trans (agree_beside_between g).symm)).trans ?_
  rw [key]
  exact ((agree_beside_between g).comp (agree_same_comp h' _).symm).smul _

theorem Agree.comp_same {a₁ a₂ : List (L × L)}
    {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {f' : (sequence a' : ChainCategory S K d) ⟶ sequence b'}
    {g : (sequence c : ChainCategory S K d) ⟶ sequence a₁}
    {g' : (sequence e : ChainCategory S K d) ⟶ sequence a₂} (h : Agree f f') (h' : Agree g g')
    (i : b = c) (i' : b' = e) : Agree (f ≫ same i ≫ g) (f' ≫ same i' ≫ g') :=
  h.comp ((agree_same_comp _ _).trans (h'.trans (agree_same_comp _ _).symm))

theorem Agree.eq_zero {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (h : Agree f g) (hg : g = 0) :
    f = 0 := by
  obtain ⟨rfl, rfl, h⟩ := h
  rw [h, hg, Limits.zero_comp, Limits.comp_zero]

theorem Agree.eq_same {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b} (h : Agree f g) (ha : a = a') :
    f = same ha ≫ g := by
  subst ha
  rw [h.eq, same_rfl, Category.id_comp]

theorem tensorHom_empty {O : OpenBoundary L} (hO : O = OpenBoundary.empty L)
    {X Y : ChainCategory S K d} (f : X ⟶ Y) (e : BoundaryIso (O.union X.boundary).1 X.boundary.1)
    (e' : BoundaryIso (O.union Y.boundary).1 Y.boundary.1)
    (h : ∀ o, (e.intervals o : ℕ) = o) (h' : ∀ o, (e'.intervals o : ℕ) = o) :
    tensorHom (𝟙 (⟨O⟩ : ChainCategory S K d)) f ≫
      strips (X := tensorObj (⟨O⟩ : ChainCategory S K d) Y) (Y := Y) e' =
        strips (X := tensorObj (⟨O⟩ : ChainCategory S K d) X) (Y := X) e ≫ f := by
  subst hO
  have hc : ∀ {α : OpenBoundary L} (i j : BoundaryIso ((OpenBoundary.empty L).union α).1 α.1) (c),
    (i.closed c).val = (j.closed c).val := fun {α} i j c => (α.2 ▸ i.closed c).elim0
  rw [show e = X.boundary.emptyUnion from BoundaryIso.ext_apply (hc _ _) h,
    show e' = Y.boundary.emptyUnion from BoundaryIso.ext_apply (hc _ _) h']
  exact S.comp_union_empty f

theorem beside_nil (f : (sequence a : ChainCategory S K d) ⟶ sequence b) : beside [] f = f := by
  have h := tensorHom_empty (O := (sequence (S := S) (K := K) (d := d) []).boundary)
    (Subtype.ext (by
      show (⟨_, _, _, _⟩ : OpenClosedBoundary L) = ⟨_, _, _, _⟩
      congr 1 <;> exact funext fun i => i.elim0)) f (appendIso [] a) (appendIso [] b)
        (fun o => ?_) fun o => ?_
  · refine (congrArg (unjoin [] a ≫ ·) h).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (unjoin_join (a := []))).trans
      (Category.id_comp f))
  · rfl
  · rfl

theorem agree_beside (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    Agree (beside c f) (between c f []) := by
  refine ⟨(List.append_nil _).symm, List.append_nil _, ?_⟩
  have h := perm_beside_perm f (IntervalPerm.ofEq (List.append_nil c).symm) (IntervalPerm.refl _)
    (IntervalPerm.refl _) ((IntervalPerm.ofEq (List.append_nil (c ++ a)).symm).trans
      (IntervalPerm.swapLast c a [])) ((IntervalPerm.swapLast c [] b).trans
        (IntervalPerm.ofEq (List.append_nil (c ++ b)))) (fun i => ?_) fun i => ?_
  · rw [perm_refl, perm_refl, Category.id_comp, Category.comp_id] at h
    rw [h, between]
    simp only [same, perm_comp, perm_comp_assoc, Category.assoc]
  · have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    grind
  · have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    grind

theorem between_nil (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    Agree (between [] f []) f :=
  (agree_beside f).symm.trans (Agree.of_eq (beside_nil f))

theorem between_id : between c (𝟙 (sequence a : ChainCategory S K d)) e = 𝟙 _ := by
  rw [between, beside_id, Category.id_comp, perm_comp, ← perm_refl]
  refine congrArg perm (IntervalPerm.ext_pos fun i => ?_)
  have := i.2
  simp only [List.length_append] at this
  simp only [IntervalPerm.pos_trans, IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
  grind

theorem between_add (f g : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    between c (f + g) e = between c f e + between c g e := by
  simp only [between, beside_add, Preadditive.add_comp, Preadditive.comp_add]

theorem between_zero : between c (0 : (sequence a : ChainCategory S K d) ⟶ sequence b) e = 0 := by
  rw [between, beside_zero, Limits.zero_comp, Limits.comp_zero]

theorem Agree.one_comp {x : List (L × L)} {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    (h : Agree f (𝟙 (sequence x))) (g : (sequence b : ChainCategory S K d) ⟶ sequence c) :
    Agree (f ≫ g) g := by
  obtain ⟨rfl, rfl, h⟩ := h
  rw [Agree.eq ⟨rfl, rfl, h⟩, Category.id_comp]
  exact Agree.refl g

theorem Agree.comp_one {x : List (L × L)} {f : (sequence b : ChainCategory S K d) ⟶ sequence c}
    (h : Agree f (𝟙 (sequence x))) (g : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    Agree (g ≫ f) g := by
  obtain ⟨rfl, rfl, h⟩ := h
  rw [Agree.eq ⟨rfl, rfl, h⟩, Category.comp_id]
  exact Agree.refl g

end StatementNotions.OpenModuli.Universal

end
