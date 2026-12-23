/-
Discs from contractions of chains of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Rotation
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Units
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Values

/-!
# Discs from a contraction

The chains of discs of a fixed type contract to one vertex. Suppose that the contraction respects
relabellings, the filling of an interval by a unit and the closing of the outgoing interval, and
that the small discs satisfy their relations strictly. Then the A∞ relation is solved by recursion
on the length of the path: the disc of a path is the contraction of its relation, up to sign. The
solution is strictly unital and cyclic, because the contraction is so and vanishes on its own
values.

## Main definitions

* `StatementNotions.OpenModuli.Universal.Contraction`: chains of discs with a contraction.
* `StatementNotions.OpenModuli.Universal.Contraction.disc`: the discs of all paths.
* `StatementNotions.OpenModuli.Universal.Contraction.discSystem`: they form a system of discs.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}

/-- The discs with at most three intervals. -/
def IsSmall : Disc L → Prop
  | .mult P _ => P.length = 3
  | _ => True

variable (S K d) in
/-- Chains of discs that contract to the least disc of their type, and small discs, for which the
relations hold strictly. -/
structure Contraction where
  /-- The chains of discs. -/
  chains : ∀ a b : List (L × L), Submodule K ((sequence a : ChainCategory S K d) ⟶ sequence b)
  /-- The contraction. -/
  cone : ∀ a b : List (L × L), ((sequence a : ChainCategory S K d) ⟶ sequence b) →ₗ[K]
    ((sequence a : ChainCategory S K d) ⟶ sequence b)
  /-- The small discs. -/
  small : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target
  /-- The sign of the pairings. -/
  sign : ℤˣ
  cone_mem_homDeg : ∀ {a b p f}, f ∈ homDeg _ _ p → cone a b f ∈ homDeg _ _ (p + 1)
  cone_mem : ∀ {a b f}, f ∈ chains a b → cone a b f ∈ chains a b
  cone_cone : ∀ {a b f}, f ∈ chains a b → cone a b (cone a b f) = 0
  between_comp_mem : ∀ {a c e x y f g}, a ≠ [] → f ∈ chains a [x] →
    g ∈ chains ((c ++ [x]) ++ e) [y] → between c f e ≫ g ∈ chains ((c ++ a) ++ e) [y]
  d_cone : ∀ {a x p f}, f ∈ chains a [x] → f ∈ homDeg _ _ p → 1 ≤ p →
    ChainDGCategory.d _ _ (cone a [x] f) + cone a [x] (ChainDGCategory.d _ _ f) = f
  closing_mem : ∀ {a p q f}, a ≠ [] → f ∈ chains a [(p, q)] →
    closing small f ∈ chains (a ++ [(q, p)]) []
  closing_cone : ∀ {a p q f}, f ∈ chains a [(p, q)] →
    closing small (cone _ _ f) = sign • cone _ _ (closing small f)
  perm_cone : ∀ {a b} (σ : IntervalPerm a b) {f}, f ∈ chains b [] →
    perm σ ≫ cone _ _ f = cone _ _ (perm σ ≫ f)
  unit_cone : ∀ {a c e x f}, f ∈ chains ((c ++ [(a, a)]) ++ e) [x] →
    between c (small (.unit a)) e ≫ cone _ _ f = cone _ _ (between c (small (.unit a)) e ≫ f)
  small_mem_homDeg : ∀ g, IsSmall g → small g ∈ homDeg _ _ (g.deg d)
  d_small : ∀ g, IsSmall g → ChainDGCategory.d _ _ (small g) = 0
  small_mem : ∀ (P : List L) (hP : P.length = 3), small (.mult P hP.ge) ∈ chains _ _
  cone_small : ∀ (P : List L) (hP : P.length = 3), cone _ _ (small (.mult P hP.ge)) = 0
  assoc : ∀ (P : List L) (hP : P.length = 4), ChainDGCategory.d _ _
    (cone _ _ (relationSum small P (by omega))) = relationSum small P (by omega)
  unit_right : ∀ a b, unitDisc small [a, b, b] (by simp) 1 (by simp) rfl =
    same (show arcs [a, b] ++ arcs [b] = (Disc.mult [a, b, b] (by simp)).target from rfl)
  unit_left : ∀ a b, unitDisc small [a, a, b] (by simp) 0 (by simp) rfl =
    same (show arcs [a] ++ arcs [a, b] = (Disc.mult [a, a, b] (by simp)).target from rfl)
  pairing_swap : ∀ a b, small (.pairing a b) =
    same (show (Disc.pairing a b).source = [(a, b)] ++ [(b, a)] from rfl) ≫
      perm (IntervalPerm.swap [(a, b)] [(b, a)]) ≫
        same (show [(b, a)] ++ [(a, b)] = (Disc.pairing b a).source from rfl) ≫
          small (.pairing b a) ≫
            same (show (Disc.pairing b a).target = (Disc.pairing a b).target from rfl)
  zigzag : ∀ a b, same (show [(a, b)] = [(a, b)] ++ (Disc.copairing b a).source from rfl) ≫
    beside [(a, b)] (small (.copairing b a)) ≫
      same (show [(a, b)] ++ (Disc.copairing b a).target =
        ([] ++ (Disc.pairing a b).source) ++ [(a, b)] from rfl) ≫
        between [] (small (.pairing a b)) [(a, b)] ≫
          same (show ([] ++ (Disc.pairing a b).target) ++ [(a, b)] = [(a, b)] from rfl) = 𝟙 _
  cyclic : ∀ (a c b : L) (h : 3 ≤ [a, c, b].length) (h' : 3 ≤ ([c, b] ++ [a]).length),
    closedDisc small [a, c, b] h (List.cons_ne_nil _ _) =
      same (show arcs [a, c, b] ++ [(b, a)] = ([] ++ arcs [a, c, b]) ++ [(b, a)] from rfl) ≫
        perm (IntervalFunctor.rotateFirst a c [b] []) ≫
          same (show ([] ++ arcs ([c, b] ++ [a])) ++ [(a, c)] =
            arcs ([c, b] ++ [a]) ++ [(a, c)] from rfl) ≫
            closedDisc small ([c, b] ++ [a]) h' (List.cons_ne_nil _ _)

namespace Contraction

variable (C : Contraction S K d)

/-- The disc of a path. -/
def mult (P : List L) (hP : 3 ≤ P.length) : (sequence (Disc.mult P hP).source :
    ChainCategory S K d) ⟶ sequence (Disc.mult P hP).target :=
  if P.length = 3 then C.small (.mult P hP) else
    -C.cone _ _ (relationSum (fun
      | .mult Q hQ => if _ : Q.length < P.length then mult Q hQ else 0
      | .unit a => C.small (.unit a)
      | .pairing a b => C.small (.pairing a b)
      | .copairing a b => C.small (.copairing a b)) P hP)
termination_by P.length

/-- The discs of the system. -/
def disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target
  | .mult P hP => C.mult P hP
  | .unit a => C.small (.unit a)
  | .pairing a b => C.small (.pairing a b)
  | .copairing a b => C.small (.copairing a b)

theorem relationSum_congr {disc disc' : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶
    sequence g.target} (P : List L) (hP : 3 ≤ P.length) (h : ∀ (Q : List L) (hQ : 3 ≤ Q.length),
      Q.length < P.length → disc (.mult Q hQ) = disc' (.mult Q hQ)) :
    relationSum disc P hP = relationSum disc' P hP := by
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h'
  · have h₁ := length_outer_eq P h'.1 (by omega)
    have h₂ := length_block_eq P h'.1
    rw [relationTerm, relationTerm, h _ _ (by omega), h _ _ (by omega)]
  · rfl

theorem mult_of_length_eq {P : List L} (hP : P.length = 3) :
    C.mult P hP.ge = C.small (.mult P hP.ge) := by
  rw [mult, if_pos hP]

theorem mult_eq {P : List L} (hP : 4 ≤ P.length) : C.mult P (by omega) =
    -C.cone _ _ (relationSum C.disc P (by omega)) := by
  rw [mult, if_neg (by omega)]
  refine congrArg (fun x => -C.cone _ _ x) (relationSum_congr P _ fun Q hQ h => ?_)
  exact dif_pos h

variable {a b a' b' : List (L × L)}

theorem mem_of_agree {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (h : Agree f g)
    (hg : g ∈ C.chains a' b') : f ∈ C.chains a b := by
  obtain ⟨rfl, rfl, h⟩ := h
  rwa [Agree.eq ⟨rfl, rfl, h⟩]

theorem agree_cone {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (h : Agree f g) :
    Agree (C.cone a b f) (C.cone a' b' g) := by
  obtain ⟨rfl, rfl, h⟩ := h
  rw [Agree.eq ⟨rfl, rfl, h⟩]
  exact Agree.refl _

theorem arcs_ne_nil {P : List L} (hP : 3 ≤ P.length) : arcs P ≠ [] :=
  List.ne_nil_of_length_pos (by
    rw [length_arcs]
    omega)

theorem relationTerm_mem {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶
    sequence g.target} (P : List L) (hP : 3 ≤ P.length) {r s : ℕ} (h : r + s < P.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length)
    (h₁ : disc (.mult (block P r s) (length_block P r s h hs)) ∈ C.chains _ _)
    (h₂ : disc (.mult (outer P r s) (length_outer P r s h hs')) ∈ C.chains _ _) :
    relationTerm disc P hP r s h hs hs' ∈ C.chains _ _ := by
  have H : Agree (relationTerm disc P hP r s h hs hs') (between (arcs (P.take (r + 1)))
      (disc (.mult (block P r s) (length_block P r s h hs))) (arcs (P.drop (r + s))) ≫
        same (arcs_outer P r s h) ≫ disc (.mult (outer P r s) (length_outer P r s h hs'))) :=
    (agree_same_comp _ _).trans ((Agree.refl _).comp ((Agree.refl _).comp (agree_comp_same _ _)))
  exact C.mem_of_agree H (C.between_comp_mem (arcs_ne_nil (length_block P r s h hs)) h₁
    (C.mem_of_agree (agree_same_comp _ _) h₂))

theorem relationSum_mem {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶
    sequence g.target} (P : List L) (hP : 3 ≤ P.length) (h : ∀ (Q : List L) (hQ : 3 ≤ Q.length),
      Q.length < P.length → disc (.mult Q hQ) ∈ C.chains _ _) :
    relationSum disc P hP ∈ C.chains _ _ := by
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  split_ifs with h'
  · have h₁ := length_outer_eq P h'.1 (by omega)
    have h₂ := length_block_eq P h'.1
    exact zsmul_mem (C.relationTerm_mem P hP h'.1 h'.2.1 h'.2.2 (h _ _ (by omega))
      (h _ _ (by omega))) _
  · exact Submodule.zero_mem _

theorem mult_mem (P : List L) (hP : 3 ≤ P.length) : C.mult P hP ∈ C.chains _ _ := by
  induction h : P.length using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    subst h
    rcases hP.eq_or_lt with h | h
    · rw [C.mult_of_length_eq h.symm]
      exact C.small_mem P h.symm
    · rw [C.mult_eq h]
      exact neg_mem (C.cone_mem (C.relationSum_mem P hP fun Q hQ hQP => ih _ hQP Q hQ rfl))

theorem relationTerm_mem_homDeg {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶
    sequence g.target} (P : List L) (hP : 3 ≤ P.length) {r s : ℕ} (h : r + s < P.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length)
    (h₁ : disc (.mult (block P r s) (length_block P r s h hs)) ∈
      homDeg _ _ ((s : ℤ) - 2)) (h₂ : disc (.mult (outer P r s) (length_outer P r s h hs')) ∈
        homDeg _ _ ((P.length : ℤ) - s - 2)) :
    relationTerm disc P hP r s h hs hs' ∈ homDeg _ _ ((P.length : ℤ) - 4) := by
  have := comp_mem (same_mem (arcs_eq_block P r s h)) (comp_mem (between_mem
    (c := arcs (P.take (r + 1))) (e := arcs (P.drop (r + s))) h₁) (comp_mem
      (same_mem (arcs_outer P r s h)) (comp_mem h₂ (same_mem (span_outer P r s h
        (List.ne_nil_of_length_pos (by have := length_outer P r s h hs'; omega))
          (List.ne_nil_of_length_pos (by omega)))))))
  rwa [show (0 : ℤ) + (s - 2 + (0 + (P.length - s - 2 + 0))) = P.length - 4 by ring] at this

theorem relationSum_mem_homDeg {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶
    sequence g.target} (P : List L) (hP : 3 ≤ P.length) (h : ∀ (Q : List L) (hQ : 3 ≤ Q.length),
      Q.length < P.length → disc (.mult Q hQ) ∈ homDeg _ _ ((Q.length : ℤ) - 3)) :
    relationSum disc P hP ∈ homDeg _ _ ((P.length : ℤ) - 4) := by
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  split_ifs with h'
  · have h₁ := length_outer_eq P h'.1 (by omega)
    have h₂ := length_block_eq P h'.1
    have h₃ := h (block P r s) (by omega) (by omega)
    have h₄ := h (outer P r s) (by omega) (by omega)
    rw [show ((block P r s).length : ℤ) - 3 = s - 2 by omega] at h₃
    rw [show ((outer P r s).length : ℤ) - 3 = P.length - s - 2 by omega] at h₄
    exact zsmul_mem (relationTerm_mem_homDeg P hP h'.1 h'.2.1 h'.2.2 h₃ h₄) _
  · exact Submodule.zero_mem _

theorem mult_mem_homDeg (P : List L) (hP : 3 ≤ P.length) :
    C.mult P hP ∈ homDeg _ _ ((P.length : ℤ) - 3) := by
  induction h : P.length using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    subst h
    rcases hP.eq_or_lt with h | h
    · rw [C.mult_of_length_eq h.symm]
      exact C.small_mem_homDeg (.mult P hP) h.symm
    · rw [C.mult_eq h]
      have := C.cone_mem_homDeg (relationSum_mem_homDeg (disc := C.disc) P hP
        fun Q hQ hQP => ih _ hQP Q hQ rfl)
      rw [show (P.length : ℤ) - 4 + 1 = P.length - 3 by ring] at this
      exact neg_mem this

theorem disc_mem_homDeg : ∀ g, C.disc g ∈ homDeg _ _ (g.deg d)
  | .mult P hP => C.mult_mem_homDeg P hP
  | .unit a => C.small_mem_homDeg (.unit a) trivial
  | .pairing a b => C.small_mem_homDeg (.pairing a b) trivial
  | .copairing a b => C.small_mem_homDeg (.copairing a b) trivial

theorem cone_mult (P : List L) (hP : 3 ≤ P.length) : C.cone _ _ (C.mult P hP) = 0 := by
  rcases hP.eq_or_lt with h | h
  · rw [C.mult_of_length_eq h.symm]
    exact C.cone_small P h.symm
  · rw [C.mult_eq h, map_neg, C.cone_cone (C.relationSum_mem P hP fun Q hQ _ => C.mult_mem Q hQ),
      neg_zero]

theorem relationSum_eq_zero {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶
    sequence g.target} {P : List L} (hP : P.length = 3) : relationSum disc P hP.ge = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => dif_neg (by omega)

theorem d_mult (P : List L) (hP : 3 ≤ P.length) :
    ChainDGCategory.d _ _ (C.mult P hP) = -relationSum C.disc P hP := by
  induction h : P.length using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    subst h
    rcases hP.eq_or_lt with h | h
    · rw [C.mult_of_length_eq h.symm, relationSum_eq_zero h.symm, neg_zero]
      exact C.d_small (.mult P hP) h.symm
    · rw [C.mult_eq h, map_neg]
      refine congrArg Neg.neg ?_
      rcases (show 4 ≤ P.length from h).eq_or_lt with h' | h'
      · have : relationSum C.disc P hP = relationSum C.small P hP :=
          relationSum_congr P hP fun Q hQ hQP => C.mult_of_length_eq (by omega)
        rw [this]
        exact C.assoc P h'.symm
      · have h₁ := C.d_cone (C.relationSum_mem P hP fun Q hQ _ => C.mult_mem Q hQ)
          (relationSum_mem_homDeg (disc := C.disc) P hP fun Q hQ _ => C.mult_mem_homDeg Q hQ)
          (by omega)
        have h₂ := d_relationSum C.disc_mem_homDeg P hP fun Q hQ hQP => ih _ hQP Q hQ rfl
        exact ((add_zero _).symm.trans (congrArg (_ + ·) ((congrArg (C.cone _ _) h₂).trans
          (map_zero _)).symm)).trans h₁

theorem same_comp_same_cone {c : List (L × L)} (h : a' = a) (h' : b = b')
    {u : (sequence a : ChainCategory S K d) ⟶ sequence b}
    (hu : ∀ f ∈ C.chains b c, u ≫ C.cone _ _ f = C.cone _ _ (u ≫ f))
    {f : (sequence b' : ChainCategory S K d) ⟶ sequence c} (hf : f ∈ C.chains _ _) :
    (same h ≫ u ≫ same h') ≫ C.cone _ _ f = C.cone _ _ ((same h ≫ u ≫ same h') ≫ f) := by
  subst h h'
  rw [same_rfl, same_rfl, Category.id_comp, Category.comp_id]
  exact hu f hf

theorem unitMap_cone (P : List L) (i : ℕ) (hi : i + 1 < P.length) (e : P[i] = P[i + 1]) {x : L × L}
    {f : (sequence (arcs P) : ChainCategory S K d) ⟶ sequence [x]} (hf : f ∈ C.chains _ _) :
    unitMap C.disc P i hi e ≫ C.cone _ _ f = C.cone _ _ (unitMap C.disc P i hi e ≫ f) :=
  C.same_comp_same_cone _ _ (fun _ hf => C.unit_cone hf) hf

theorem unitDisc_of_length_eq {P : List L} (hP : P.length = 3) (i : ℕ) (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]) : Agree (unitDisc C.disc P hP.ge i hi e)
      (𝟙 (sequence [span P (List.ne_nil_of_length_pos (by omega))])) := by
  have h : unitDisc C.disc P hP.ge i hi e = unitDisc C.small P hP.ge i hi e := by
    rw [unitDisc_eq, unitDisc_eq]
    exact congrArg (unitMap C.small P i hi e ≫ ·) (C.mult_of_length_eq hP)
  rw [h]
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hP
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rw [hP] at hi
    omega
  · obtain rfl : x = y := e
    exact Agree.of_eq (C.unit_left x z)
  · obtain rfl : y = z := e
    exact Agree.of_eq (C.unit_right x y)

theorem unitDisc_eq_zero (n : ℕ) : ∀ (P : List L) (hP : 3 ≤ P.length) (i : ℕ)
    (hi : i + 1 < P.length) (e : P[i] = P[i + 1]), 4 ≤ P.length → P.length < n →
      unitDisc C.disc P hP i hi e = 0 := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro P hP i hi e hP' hn
    rw [unitDisc_eq]
    have h₁ := C.unitMap_cone P i hi e (C.relationSum_mem (disc := C.disc) P hP
      fun Q hQ _ => C.mult_mem Q hQ)
    have h₂ : unitMap C.disc P i hi e ≫ C.mult P hP =
        -C.cone _ _ (unitMap C.disc P i hi e ≫ relationSum C.disc P hP) :=
      (congrArg (_ ≫ ·) (C.mult_eq hP')).trans ((Preadditive.comp_neg _ _).trans
        (congrArg Neg.neg h₁))
    refine h₂.trans (neg_eq_zero.2 ?_)
    refine (map_relationSum C.disc P hP ((C.cone _ _).toAddMonoidHom.comp
      (Preadditive.leftComp _ (unitMap C.disc P i hi e))) le_rfl).trans
        (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_)
    split_ifs with h
    · have h₃ : C.cone _ _ (unitMap C.disc P i hi e ≫
          relationTerm C.disc P hP r s h.1 h.2.1 h.2.2) = 0 := by
        have h₄ : 3 ≤ (P.eraseIdx (i + 1)).length := by
          rw [List.length_eraseIdx_of_lt hi]
          omega
        obtain h₅ | h₅ := unitMap_relationTerm C.disc_mem_homDeg P hP
          ⟨fun _ _ _ j hj e h => C.unitDisc_of_length_eq h j hj e,
            fun Q hQ j hj e h h' => ih Q hQ j hj e h (by omega)⟩ hi e h.1 h.2.1 h.2.2 h₄
        · rw [h₅, map_zero]
        · exact (C.agree_cone h₅).eq_zero (C.cone_mult _ h₄)
      exact (congrArg (_ • ·) h₃).trans (smul_zero _)
    · rfl

theorem comp_congr₃ {X Y Y' Z Z' W V : ChainCategory S K d} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ W} (H : f ≫ g ≫ h = f' ≫ g' ≫ h') (k : W ⟶ V) :
    f ≫ g ≫ h ≫ k = f' ≫ g' ≫ h' ≫ k := by
  have H' := congrArg (· ≫ k) H
  simpa only [Category.assoc] using H'

theorem perm_rotateFirst_eq (a c : L) (P : List L) {x y : List (L × L)}
    (h : x = ([] ++ arcs (a :: c :: P)) ++ [((a :: c :: P).getLast (List.cons_ne_nil _ _), a)])
    (h' : ([] ++ arcs ((c :: P) ++ [a])) ++ [(((c :: P) ++ [a]).getLast (by simp), c)] = y)
    (h₁ : x = [(a, c)] ++ arcs ((c :: P) ++ [a])) (h₂ : arcs ((c :: P) ++ [a]) ++ [(a, c)] = y) :
    (same h ≫ perm (IntervalFunctor.rotateFirst a c P []) ≫ same h' :
      (sequence x : ChainCategory S K d) ⟶ sequence y) =
        same h₁ ≫ perm (IntervalPerm.swap [(a, c)] (arcs ((c :: P) ++ [a]))) ≫ same h₂ := by
  simp only [same, perm_comp]
  refine congrArg perm (IntervalPerm.ext_pos fun i => ?_)
  have hi := i.isLt
  have h₃ := congrArg List.length h₁
  simp only [List.length_append, length_arcs, List.length_cons, List.length_nil] at h₃
  simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_swap]
  refine (TheoryCalabiYau.pos_rotateFirst a c P [] _).trans ?_
  simp only [IntervalPerm.pos_ofEq, List.length_append, length_arcs, List.length_cons,
    List.length_nil] at hi ⊢
  grind

theorem rotates_small {P : List L} (hP : P.length = 3) (h h₁ h₂ h₃) :
    Rotates C.small P h h₁ h₂ h₃ := by
  obtain ⟨a, c, b, rfl⟩ := List.length_eq_three.1 hP
  intro e
  have h₄ : (((([a, c, b] : List L).length : ℕ) : ℤ) - 1).negOnePow = 1 :=
    Int.negOnePow_even _ ⟨1, rfl⟩
  rw [h₄, one_smul]
  refine (Agree.of_eq ((C.cyclic a c b h h₂).trans (comp_congr₃ (perm_rotateFirst_eq a c [b] _ _ rfl
    rfl) _))).trans (agree_same_comp _ _)

theorem pairing_eq_swap (p q : L) : pairing C.disc p q =
    perm (IntervalPerm.swap [(p, q)] [(q, p)]) ≫ pairing C.disc q p :=
  (C.pairing_swap p q).trans ((Category.id_comp _).trans (congrArg (_ ≫ ·)
    ((Category.id_comp _).trans (Category.comp_id _))))

theorem closing_mult {P : List L} (hP : 4 ≤ P.length) (hP' : P ≠ []) :
    closedDisc C.disc P (by omega) hP' = -(C.sign • C.cone _ _ (closing C.disc
      (p := P.head hP') (q := P.getLast hP') (relationSum C.disc P (by omega)))) := by
  have h₁ := (closingHom C.disc (arcs P) (P.head hP') (P.getLast hP')).map_neg
    (C.cone _ _ (relationSum C.disc P (by omega)))
  have h₂ := C.closing_cone (C.relationSum_mem (disc := C.disc) P (by omega)
    fun Q hQ _ => C.mult_mem Q hQ)
  exact (congrArg (closing C.disc (p := P.head hP') (q := P.getLast hP')) (C.mult_eq hP)).trans
    (h₁.trans (congrArg Neg.neg h₂))

theorem cone_swap {x y c c' : List (L × L)} (ε : ℤˣ) (h : c' = x ++ y) (h' : y ++ x = c)
    {f : (sequence c : ChainCategory S K d) ⟶ sequence []} (hf : f ∈ C.chains _ _) :
    C.cone _ _ (ε • (same h ≫ perm (IntervalPerm.swap x y) ≫ same h' ≫ f)) =
      ε • (same h ≫ perm (IntervalPerm.swap x y) ≫ same h' ≫ C.cone _ _ f) := by
  subst h h'
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  simp only [same_rfl, Category.id_comp]
  rw [C.perm_cone _ hf]

theorem neg_smul_comp {X Y Z W V : ChainCategory S K d} (τ ε : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) (k : W ⟶ V) :
    -(τ • ε • (f ≫ g ≫ h ≫ k)) = f ≫ (ε • (g ≫ h ≫ (-(τ • k)))) := by
  rw [Preadditive.comp_neg, Preadditive.comp_neg, smul_neg, Preadditive.comp_neg,
    Linear.comp_units_smul, Linear.comp_units_smul, Linear.comp_units_smul, Linear.comp_units_smul,
    smul_comm]

theorem rotates (n : ℕ) : ∀ (P : List L) (h h₁ h₂ h₃), P.length < n →
    Rotates C.disc P h h₁ h₂ h₃ := by
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro P hP hP' hQ hQ' hn e
    have e' := length_rotated hP'
    rcases hP.eq_or_lt with h | h
    · have H : ∀ (Q : List L) (hQ : 3 ≤ Q.length) (hQ' : Q ≠ []), Q.length = 3 →
          closedDisc C.disc Q hQ hQ' = closedDisc C.small Q hQ hQ' := fun Q hQ hQ' h =>
        congrArg (closing C.small (p := Q.head hQ') (q := Q.getLast hQ')) (C.mult_of_length_eq h)
      rw [H P hP hP' h.symm, H (rotated P) hQ hQ' (by omega)]
      exact C.rotates_small h.symm hP hP' hQ hQ' e
    · have H := closing_relationSum C.disc C.pairing_eq_swap C.disc_mem_homDeg P hP hP' hQ hQ'
        fun Q h₃ h₄ h₅ h₆ hQP => ih Q h₃ h₄ h₅ h₆ (by omega)
      have h₇ := C.closing_mem (p := (rotated P).head hQ') (q := (rotated P).getLast hQ')
        (arcs_ne_nil hQ)
        (C.relationSum_mem (disc := C.disc) (rotated P) hQ fun Q hQ _ => C.mult_mem Q hQ)
      rw [C.closing_mult h, C.closing_mult (show 4 ≤ (rotated P).length by omega), H]
      refine (Agree.of_eq ((congrArg (fun x => -(C.sign • x)) (C.cone_swap _ _ _ h₇)).trans
        (neg_smul_comp _ _ _ _ _ _))).trans (agree_same_comp _ _)

/-- The system of discs. -/
def discSystem : DiscSystem S K d where
  disc := C.disc
  disc_mem := C.disc_mem_homDeg
  d_mult := C.d_mult
  d_unit a := C.d_small (.unit a) trivial
  d_pairing a b := C.d_small (.pairing a b) trivial
  d_copairing a b := C.d_small (.copairing a b) trivial
  unit_right a b := (C.unitDisc_of_length_eq (P := [a, b, b]) rfl 1 (by simp) rfl).eq
  unit_left a b := (C.unitDisc_of_length_eq (P := [a, a, b]) rfl 0 (by simp) rfl).eq
  unit_higher P hP i hi e := C.unitDisc_eq_zero _ P _ i hi e hP (Nat.lt_succ_self _)
  pairing_swap := C.pairing_swap
  zigzag := C.zigzag
  cyclic a c P h h' := by
    have e : [(a, c)] = [(((c :: P) ++ [a]).getLast (by simp), c)] := by simp
    have H := (C.rotates _ (a :: c :: P) h (List.cons_ne_nil _ _) h' (by simp [rotated])
      (Nat.lt_succ_self _) (congrArg (arcs ((c :: P) ++ [a]) ++ ·) e)).eq_same
        (arcs_take_two_append (P := a :: c :: P) (List.cons_ne_nil _ _) (by simp)).symm
    have h₁ : (((a :: c :: P).length : ℕ) : ℤ) - 1 = P.length + 1 := by
      simp only [List.length_cons]
      push_cast
      ring
    rw [h₁] at H
    refine H.trans ((Linear.comp_units_smul _ _ _).trans (congrArg (_ • ·) ?_))
    exact comp_congr₃ (perm_rotateFirst_eq a c P _ _ _ _).symm _

end Contraction

end StatementNotions.OpenModuli.Universal

end
