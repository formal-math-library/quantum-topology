/-
Discs that feed a pairing.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Agree
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.DiscSystem

/-!
# Discs that feed a pairing

## Main definitions

* `StatementNotions.OpenModuli.Universal.right`: a morphism before the strips of further intervals.
* `StatementNotions.OpenModuli.Universal.closingHom`: feeding a pairing.

## Main results

* `StatementNotions.OpenModuli.Universal.beside_closing`: two discs that feed the same pairing can be
  exchanged.
* `StatementNotions.OpenModuli.Universal.Agree.rotate`: an operation moved past a block.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {a a' b b' c e e' x y : List (L × L)}

/-- A morphism before the strips of further intervals. -/
def right (f : (sequence a : ChainCategory S K d) ⟶ sequence b) (e : List (L × L)) :
    (sequence (a ++ e) : ChainCategory S K d) ⟶ sequence (b ++ e) :=
  between [] f e

theorem right_comp (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (g : (sequence b : ChainCategory S K d) ⟶ sequence c) (e : List (L × L)) :
    right (f ≫ g) e = right f e ≫ right g e :=
  between_comp f g

theorem beside_swap (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside e f ≫ perm (IntervalPerm.swap e b) = perm (IntervalPerm.swap e a) ≫ right f e := by
  have h : ∀ a : List (L × L), IntervalPerm.swapLast [] e a = IntervalPerm.swap e a := fun a =>
    IntervalPerm.ext_pos fun i => by
      have := i.2
      simp only [List.length_append, List.length_nil] at this
      simp only [IntervalPerm.pos_swap, IntervalPerm.pos_swapLast, List.length_nil]
      grind
  have h' : (IntervalPerm.swap e a).trans (IntervalPerm.swapLast [] a e) = IntervalPerm.refl _ :=
    IntervalPerm.ext_pos fun i => by
      have hi := i.2
      have h₁ := IntervalPerm.pos_swap e a i
      simp only [List.length_append] at hi
      refine (IntervalPerm.pos_swapLast [] a e ((IntervalPerm.swap e a).equiv i)).trans
        (Eq.trans ?_ (IntervalPerm.pos_refl i).symm)
      simp only [IntervalPerm.pos, List.length_nil, Nat.not_lt_zero, if_false, zero_add] at h₁ ⊢
      split_ifs at h₁ ⊢ <;> omega
  refine Eq.trans ?_ (perm_comp_assoc (IntervalPerm.swap e a) (IntervalPerm.swapLast [] a e) _).symm
  rw [h', perm_refl, Category.id_comp]
  exact congrArg (fun σ => beside e f ≫ perm σ) (h b).symm

theorem swap_swap : (perm (IntervalPerm.swap a b) : (sequence (a ++ b) : ChainCategory S K d) ⟶ _) ≫
    perm (IntervalPerm.swap b a) = 𝟙 _ := by
  rw [perm_comp, ← perm_refl]
  refine congrArg perm (IntervalPerm.ext_pos fun i => ?_)
  have hi := i.2
  simp only [List.length_append] at hi
  simp only [IntervalPerm.pos_trans, IntervalPerm.pos_swap, IntervalPerm.pos_refl]
  grind

theorem right_swap (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    right f e ≫ perm (IntervalPerm.swap b e) = perm (IntervalPerm.swap a e) ≫ beside e f := by
  have h := congrArg (fun g => perm (IntervalPerm.swap a e) ≫ g ≫ perm (IntervalPerm.swap b e))
    (beside_swap (e := e) f)
  simp only [Category.assoc] at h
  rw [swap_swap, Category.comp_id, ← Category.assoc (perm _) (perm _), swap_swap,
    Category.id_comp] at h
  exact h.symm

theorem right_beside {i j : ℤ} {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (hf : f ∈ homDeg _ _ i)
    (hg : g ∈ homDeg _ _ j) :
    right f a' ≫ beside b g = (i * j).negOnePow • (beside a g ≫ right f b') :=
  between_beside (c := []) hf hg

variable {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target}

variable (disc) in
/-- The disc that pairs two opposite intervals. -/
def pairing (p q : L) :
    (sequence ([(p, q)] ++ [(q, p)]) : ChainCategory S K d) ⟶ sequence [] :=
  disc (.pairing p q)

theorem closing_eq {p q : L} (f : (sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]) :
    closing disc f = right f [(q, p)] ≫ pairing disc p q := by
  refine (Category.id_comp _).trans (congrArg (right f [(q, p)] ≫ ·) ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem closing_comp {p q : L} (g : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (f : (sequence b : ChainCategory S K d) ⟶ sequence [(p, q)]) :
    closing disc (g ≫ f) = right g [(q, p)] ≫ closing disc f := by
  rw [closing_eq, closing_eq, right_comp, Category.assoc]

/-- Closing two discs that feed opposite intervals is symmetric. -/
theorem beside_closing (hswap : ∀ p q, pairing disc p q =
      perm (IntervalPerm.swap [(p, q)] [(q, p)]) ≫ pairing disc q p)
    {p q : L} {i j : ℤ} {f : (sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]}
    {g : (sequence b : ChainCategory S K d) ⟶ sequence [(q, p)]} (hf : f ∈ homDeg _ _ i)
    (hg : g ∈ homDeg _ _ j) : beside a g ≫ closing disc f =
      (i * j).negOnePow • (perm (IntervalPerm.swap a b) ≫ beside b f ≫ closing disc g) := by
  have key : beside a g ≫ right f [(q, p)] =
      (i * j).negOnePow • (right f b ≫ beside [(p, q)] g) := by
    rw [right_beside hf hg, smul_smul, Int.units_mul_self, one_smul]
  rw [closing_eq, closing_eq, ← Category.assoc, key, hswap p q, Linear.units_smul_comp]
  congr 1
  rw [Category.assoc, ← Category.assoc (beside _ g), beside_swap, Category.assoc,
    ← Category.assoc (right f b), right_swap, Category.assoc]

theorem Agree.right {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {f' : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (h : Agree f f') (he : e = e') :
    Agree (right f e) (right f' e') :=
  h.between rfl he

theorem right_between (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    Agree (right (between c f e) e') (between c f (e ++ e')) :=
  between_between f

theorem Agree.closing {p q p' q' : L} {f : (sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]}
    {f' : (sequence a' : ChainCategory S K d) ⟶ sequence [(p', q')]} (hp : p = p') (hq : q = q')
    (h : Agree f f') : Agree (closing disc f) (closing disc f') := by
  subst hp hq
  obtain ⟨rfl, _, h⟩ := h
  rw [Agree.eq ⟨rfl, rfl, h⟩]
  exact Agree.refl _

/-- An operation that is moved past a block before a closed disc is read from its next corner. -/
theorem Agree.rotate {m m' n n' f : List (L × L)} {σ : ℤˣ}
    {Y : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {M : (sequence m : ChainCategory S K d) ⟶ sequence m'}
    {D : (sequence n : ChainCategory S K d) ⟶ sequence []}
    {D' : (sequence n' : ChainCategory S K d) ⟶ sequence []}
    {F : (sequence f : ChainCategory S K d) ⟶ sequence []} {i : b' ++ a' = n'}
    (hM : Agree M (beside e Y))
    (hD : Agree D (σ • (perm (IntervalPerm.swap a' b') ≫ same i ≫ D'))) (ha : a' = e) (hb : b' = b)
    (hF : Agree F (Universal.right Y e ≫ same ((congrArg₂ (· ++ ·) hb ha).symm.trans i) ≫ D'))
    (hc : c = a) (k : m' = n) (l : c ++ e = f) :
    Agree (M ≫ same k ≫ D) (σ • (perm (IntervalPerm.swap e c) ≫ same l ≫ F)) := by
  subst ha hb hc
  have h : beside a' Y ≫ (σ • (perm (IntervalPerm.swap a' b') ≫ same i ≫ D')) =
      σ • (perm (IntervalPerm.swap a' c) ≫ Universal.right Y a' ≫ same i ≫ D') := by
    rw [Linear.comp_units_smul, ← Category.assoc, beside_swap, Category.assoc]
  refine (hM.comp ((agree_same_comp k D).trans hD)).trans ((Agree.of_eq h).trans (Agree.smul ?_ σ))
  exact (Agree.refl _).comp (hF.symm.trans (agree_same_comp _ _).symm)

/-- A disc beside the disc that it feeds through a pairing. -/
theorem exchange_closing (hswap : ∀ p q, pairing disc p q =
      perm (IntervalPerm.swap [(p, q)] [(q, p)]) ≫ pairing disc q p)
    {p q p' q' : L} {i j : ℤ} {σ : ℤˣ} {f : (sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]}
    {g : (sequence b : ChainCategory S K d) ⟶ sequence [(p', q')]} (hf : f ∈ homDeg _ _ i)
    (hg : g ∈ homDeg _ _ j) (hp : p = q') (hq : q = p') {x y z : List (L × L)}
    {D : (sequence z : ChainCategory S K d) ⟶ sequence []} (hx : x = [(p', q')]) (hy : y = a)
    (k : y ++ x = a ++ [(q, p)]) (k₁ : [(p', q')] ++ a = z) (k₂ : b ++ [(p, q)] = b ++ [(q', p')])
    (hD : Agree D (σ • (perm (IntervalPerm.swap x y) ≫ same k ≫ closing disc f))) :
    Agree (right g a ≫ same k₁ ≫ D)
      ((σ * (i * j).negOnePow) • (beside b f ≫ same k₂ ≫ closing disc g)) := by
  subst hx hy hp hq
  refine ((Agree.refl _).comp ((agree_same_comp _ _).trans hD)).trans (Agree.of_eq ?_)
  rw [same_rfl, same_rfl, Category.id_comp, Category.id_comp, Linear.comp_units_smul,
    ← Category.assoc, right_swap, Category.assoc, beside_closing hswap hf hg,
    Linear.comp_units_smul,
    ← Category.assoc (perm _) (perm _), swap_swap, Category.id_comp, smul_smul]

variable (disc) in
/-- Closing a disc is additive. -/
def closingHom (a : List (L × L)) (p q : L) :
    ((sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]) →+
      ((sequence (a ++ [(q, p)]) : ChainCategory S K d) ⟶ sequence []) :=
  AddMonoidHom.mk' (closing disc) fun f g => by
    rw [closing_eq, closing_eq, closing_eq, right, between_add, Preadditive.add_comp]
    rfl

end StatementNotions.OpenModuli.Universal

end
