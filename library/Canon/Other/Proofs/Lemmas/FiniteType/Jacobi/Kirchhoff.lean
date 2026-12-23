import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class

/-!
# Kirchhoff's law for Jacobi diagrams

A vertex of the skeleton is torn off and the loose edge is attached next to one end of the rest of
the diagram. Summed over all ends at the boundary the results cancel: this is the generalised IHX
relation, from which it follows that closing an interval into a circle loses nothing.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {X : Skeleton} {C : Type*} (D : JacobiDiagram X C) (c : X.Component)

/-- The place of each end of `D` once the first vertex of the component `c` has become the end `0`
of a new internal vertex, the last one. -/
def tornEnd (hc : 0 < D.numPoints c) :
    D.Ends → End (D.numVertices + 1)
      (fun y => if y = c then D.numPoints y - 1 else D.numPoints y) D.numLegs
  | .inl (w, i) => vertexEnd w.castSucc i
  | .inr (.inl ⟨y, j⟩) =>
    if h : y = c ∧ (j : ℕ) = 0 then vertexEnd (Fin.last _) 0
    else pointEnd y ⟨if y = c then j - 1 else j, by
      rcases eq_or_ne y c with rfl | hy
      · simp only [true_and, if_true] at h ⊢
        omega
      · simp [hy]⟩
  | .inr (.inr b) => legEnd b

set_option backward.isDefEq.respectTransparency false in
theorem tornEnd_injective (hc : 0 < D.numPoints c) : Function.Injective (D.tornEnd c hc) := by
  intro a b h
  have key : ∀ q q' : Σ y, Fin (D.numPoints y), q.1 = q'.1 → (q.2 : ℕ) = q'.2 → q = q' := by
    rintro ⟨y, j⟩ ⟨y', j'⟩ (e : y = y') h
    subst e
    exact congrArg (Sigma.mk y) (Fin.ext h)
  rcases a with ⟨w, i⟩ | ⟨y, j⟩ | j <;> rcases b with ⟨w', i'⟩ | ⟨y', j'⟩ | j'
  all_goals simp only [tornEnd] at h
  all_goals repeat' split at h
  all_goals replace h := congrArg endVal h
  all_goals simp only [endVal_vertexEnd, endVal_pointEnd, endVal_legEnd, Sum.inl.injEq,
    Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, Fin.val_castSucc, Fin.val_last] at h
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
  all_goals first | grind | (apply key <;> grind)

theorem tornEnd_ne (hc : 0 < D.numPoints c) (e : D.Ends) (i : Fin 3) (hi : i ≠ 0) :
    D.tornEnd c hc e ≠ vertexEnd (Fin.last _) i := by
  intro h
  rcases e with ⟨w, k⟩ | ⟨y, j⟩ | j <;> simp only [tornEnd] at h
  · simp [Fin.ext_iff] at h; omega
  · split at h
    · simp [Ne.symm hi] at h
    · simp at h
  · simp at h

/-- The ends after attaching the loose edge next to the end `h`. -/
def pointGraftEnd (hc : 0 < D.numPoints c) (h : D.Ends) :
    D.Ends ⊕ Fin 2 → End (D.numVertices + 1)
      (fun y => if y = c then D.numPoints y - 1 else D.numPoints y) D.numLegs
  | .inl e => if e = h then vertexEnd (Fin.last _) 2 else D.tornEnd c hc e
  | .inr i => if i = 0 then vertexEnd (Fin.last _) 1 else D.tornEnd c hc h

theorem pointGraftEnd_bijective (hc : 0 < D.numPoints c) (h : D.Ends) :
    Function.Bijective (D.pointGraftEnd c hc h) := by
  have h2 := fun e => D.tornEnd_ne c hc e 2 (by decide)
  have h1 := fun e => D.tornEnd_ne c hc e 1 (by decide)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (a | a) (b | b) hab <;> simp only [pointGraftEnd] at hab
    · split_ifs at hab with ha hb
      · rw [ha, hb]
      · exact absurd hab.symm (h2 _)
      · exact absurd hab (h2 _)
      · rw [D.tornEnd_injective c hc hab]
    · exfalso
      split_ifs at hab <;> first
        | exact absurd hab (h2 _) | exact absurd hab.symm (h2 _)
        | exact absurd hab (h1 _) | exact absurd hab.symm (h1 _)
        | exact absurd (D.tornEnd_injective c hc hab) ‹_›
        | exact absurd (D.tornEnd_injective c hc hab).symm ‹_›
        | simp at hab
    · exfalso
      split_ifs at hab <;> first
        | exact absurd hab (h2 _) | exact absurd hab.symm (h2 _)
        | exact absurd hab (h1 _) | exact absurd hab.symm (h1 _)
        | exact absurd (D.tornEnd_injective c hc hab) ‹_›
        | exact absurd (D.tornEnd_injective c hc hab).symm ‹_›
        | simp at hab
    · congr 1
      split_ifs at hab with ha hb
      · exact ha.trans hb.symm
      · exact absurd hab.symm (h1 _)
      · exact absurd hab (h1 _)
      · omega
  · have hsum : ∑ y, ((if y = c then D.numPoints y - 1 else D.numPoints y) +
        if y = c then 1 else 0) = ∑ y, D.numPoints y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases eq_or_ne y c with rfl | hy
      · simp only [if_true]; omega
      · simp [hy]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    omega

/-- The diagram with the edge at the first vertex of the component `c` torn off the skeleton and
attached to a new internal vertex on the edge at `h`, next to `h`: the new vertex has the ends `0`,
`1`, `2` leading to the loose edge, to `h` and to the rest of the edge at `h`. -/
def pointGraft (hc : 0 < D.numPoints c) (h : D.Ends) : JacobiDiagram X C :=
  ofBijection D.colour (Sum.map D.mate Fin.rev) (fun e => by rcases e with e | e <;> simp)
    (fun e => by
      rcases e with e | e
      · simp [D.mate_ne e]
      · fin_cases e <;> simp)
    (D.pointGraftEnd c hc h) (D.pointGraftEnd_bijective c hc h)

theorem mate_pointGraft (hc : 0 < D.numPoints c) (h : D.Ends) (e : D.Ends ⊕ Fin 2) :
    (D.pointGraft c hc h).mate (D.pointGraftEnd c hc h e) =
      D.pointGraftEnd c hc h (Sum.map D.mate Fin.rev e) :=
  mate_ofBijection ..

/-- Two diagrams given by one literal shape are equal if one parametrisation fits both. -/
theorem rewire_eq_of_param {v l : ℕ} {k : X.Component → ℕ} {colour : Fin l → C}
    {mate mate' : End v k l → End v k l} {hi hn hi' hn'} (g : Equiv.Perm (End v k l)) {E : Type}
    (m : E → E) (f : E → End v k l) (f' : E → End v k l) (hf : Function.Surjective f)
    (h : ∀ e, mate (f e) = f (m e)) (h' : ∀ e, mate' (f' e) = f' (m e))
    (hff : ∀ e, g (f e) = f' e) :
    (⟨v, k, l, colour, mate, hi, hn⟩ : JacobiDiagram X C).rewire g =
      ⟨v, k, l, colour, mate', hi', hn'⟩ := by
  refine ext_of_mate rfl (funext fun a => ?_)
  obtain ⟨b, rfl⟩ := g.surjective a
  obtain ⟨e, rfl⟩ := hf b
  show g (mate (g.symm (g (f e)))) = mate' (g (f e))
  rw [g.symm_apply_apply, h, hff, hff, h']

/-- The vertex at which the loose edge is attached. -/
abbrev newVertex (hc : 0 < D.numPoints c) (h : D.Ends) :
    Fin (D.pointGraft c hc h).numVertices :=
  Fin.last _

set_option backward.isDefEq.respectTransparency false in
/-- Attaching at the other end of an edge reverses the new vertex. -/
theorem pointGraft_mate (hc : 0 < D.numPoints c) (h : D.Ends) (h₁ : h ≠ pointEnd c ⟨0, hc⟩)
    (h₂ : D.mate h ≠ pointEnd c ⟨0, hc⟩) :
    (D.pointGraft c hc h).flipVertex (D.newVertex c hc h) = D.pointGraft c hc (D.mate h) := by
  have hne : D.mate h ≠ h := D.mate_ne h
  refine rewire_eq_of_param _ (Sum.map D.mate Fin.rev) (D.pointGraftEnd c hc h)
    (fun e => D.pointGraftEnd c hc (D.mate h)
      (match e with
        | .inl a => if a = h then .inr 0 else if a = D.mate h then .inr 1 else .inl a
        | .inr i => if i = 0 then .inl (D.mate h) else .inl h))
    (D.pointGraftEnd_bijective c hc h).2 (D.mate_pointGraft c hc h) (fun e => ?_) (fun e => ?_)
  · refine (D.mate_pointGraft c hc (D.mate h) _).trans (congrArg _ ?_)
    rcases e with a | i
    · by_cases ha : a = h
      · subst ha; simp [hne]
      by_cases hb : a = D.mate h
      · subst hb; simp [hne]
      have : D.mate a ≠ h := fun e => hb (by rw [← e, mate_mate])
      have : D.mate a ≠ D.mate h := fun e => ha (D.mate_involutive.injective e)
      simp [*]
    · fin_cases i <;> simp
  · have t1 := fun a => D.tornEnd_ne c hc a 1 (by decide)
    have t2 := fun a => D.tornEnd_ne c hc a 2 (by decide)
    rcases e with a | i
    · by_cases ha : a = h
      · subst ha
        simp [pointGraftEnd]
      by_cases hb : a = D.mate h
      · subst hb
        simp [pointGraftEnd, hne, Equiv.swap_apply_of_ne_of_ne (t1 _) (t2 _)]
      simp [pointGraftEnd, ha, hb, Equiv.swap_apply_of_ne_of_ne (t1 _) (t2 _)]
    · fin_cases i <;>
        simp [pointGraftEnd, Ne.symm hne, Equiv.swap_apply_of_ne_of_ne (t1 _) (t2 _)]

set_option backward.isDefEq.respectTransparency false in
/-- Attaching next to another end of the same internal vertex turns three ends. -/
theorem pointGraft_vertex (hc : 0 < D.numPoints c) (u : Fin D.numVertices) {i k : Fin 3}
    (hik : i ≠ k) :
    (D.pointGraft c hc (vertexEnd u i)).rewire
      (Equiv.swap (vertexEnd (D.newVertex c hc (vertexEnd u i)) 2 :
          (D.pointGraft c hc (vertexEnd u i)).Ends) (vertexEnd u.castSucc i) *
        Equiv.swap (vertexEnd u.castSucc i : (D.pointGraft c hc (vertexEnd u i)).Ends)
          (vertexEnd u.castSucc k)) =
      D.pointGraft c hc (vertexEnd u k) := by
  refine rewire_eq_of_param _ (Sum.map D.mate Fin.rev) (D.pointGraftEnd c hc (vertexEnd u i))
    (D.pointGraftEnd c hc (vertexEnd u k)) (D.pointGraftEnd_bijective c hc _).2
    (D.mate_pointGraft c hc _) (D.mate_pointGraft c hc _) (fun e => ?_)
  rw [Equiv.Perm.mul_apply]
  have hu : u.castSucc ≠ Fin.last D.numVertices := (Fin.castSucc_lt_last u).ne
  rcases e with a | e
  · by_cases hi : a = vertexEnd u i
    · subst hi
      simp [pointGraftEnd, tornEnd, hik, Ne.symm hu, Equiv.swap_apply_of_ne_of_ne]
    by_cases hk : a = vertexEnd u k
    · subst hk
      simp [pointGraftEnd, tornEnd, Ne.symm hik]
    have hne : ∀ l, a ≠ vertexEnd u l →
        D.tornEnd c hc a ≠ vertexEnd u.castSucc l := fun l ha h => ha (D.tornEnd_injective c hc h)
    simp [pointGraftEnd, hi, hk, Equiv.swap_apply_of_ne_of_ne (hne i hi) (hne k hk),
      Equiv.swap_apply_of_ne_of_ne (D.tornEnd_ne c hc a 2 (by decide)) (hne i hi)]
  · fin_cases e
    · simp [pointGraftEnd, Equiv.swap_apply_of_ne_of_ne, Ne.symm hu]
    · simp [pointGraftEnd, tornEnd, Equiv.swap_apply_of_ne_of_ne, hu, Ne.symm hik]

/-- The permutation that moves the first vertex of the component `c` to the place `p`, the vertices
in between going down by one. -/
def movePerm (D : JacobiDiagram X C) (c : X.Component) : ℕ → Equiv.Perm D.Ends
  | 0 => 1
  | p + 1 =>
    if h : p + 1 < D.numPoints c then
      Equiv.swap (pointEnd c ⟨p, by omega⟩) (pointEnd c ⟨p + 1, h⟩) * movePerm D c p
    else movePerm D c p

theorem movePerm_inl (p : ℕ) (a : Fin D.numVertices × Fin 3) :
    D.movePerm c p (.inl a) = .inl a := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [movePerm]
    split
    · rw [Equiv.Perm.mul_apply, ih, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    · exact ih

theorem movePerm_legEnd (p : ℕ) (b : Fin D.numLegs) :
    D.movePerm c p (legEnd b) = legEnd b := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [movePerm]
    split
    · rw [Equiv.Perm.mul_apply, ih, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    · exact ih

theorem movePerm_pointEnd_of_ne (p : ℕ) {y : X.Component} (hy : y ≠ c)
    (j : Fin (D.numPoints y)) : D.movePerm c p (pointEnd y j) = pointEnd y j := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [movePerm]
    split
    · rw [Equiv.Perm.mul_apply, ih, Equiv.swap_apply_of_ne_of_ne] <;>
        exact fun h => hy (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h)))
    · exact ih

theorem movePerm_pointEnd (p : ℕ) (hp : p < D.numPoints c) (j : Fin (D.numPoints c)) :
    D.movePerm c p (pointEnd c j) = pointEnd c ⟨if (j : ℕ) = 0 then p
      else if (j : ℕ) ≤ p then j - 1 else j, by split_ifs <;> omega⟩ := by
  induction p with
  | zero =>
    refine congrArg (pointEnd c) (Fin.ext ?_)
    show (j : ℕ) = _
    simp only
    split_ifs <;> omega
  | succ p ih =>
    rw [movePerm, dif_pos hp, Equiv.Perm.mul_apply, ih (by omega)]
    have hinj : Function.Injective fun q : Fin (D.numPoints c) => (pointEnd c q : D.Ends) :=
      fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (Sum.inr.inj h))).2
    refine (hinj.swap_apply _ _ _).trans (congrArg (pointEnd c) (Fin.ext ?_))
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    grind

theorem swapPoints_movePerm (p : ℕ) (hp : p + 1 < D.numPoints c) :
    (D.rewire (D.movePerm c p)).swapPoints c p hp = D.rewire (D.movePerm c (p + 1)) := by
  rw [movePerm, dif_pos hp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Merging the moved vertex with its successor is attaching next to that successor. -/
theorem mergePoints_movePerm (p : ℕ) (hp : p + 1 < D.numPoints c) :
    Nonempty ((D.pointGraft c (by omega) (pointEnd c ⟨p + 1, hp⟩)).Iso
      ((D.rewire (D.movePerm c p)).mergePoints c p hp)) := by
  have hc : 0 < D.numPoints c := by omega
  refine ⟨Iso.ofParamRotate (Equiv.refl (Fin (D.numVertices + 1)))
    (fun w : Fin (D.numVertices + 1) => if (w : ℕ) = D.numVertices then 2 else 0) rfl
    (Equiv.refl (Fin D.numLegs)) (fun _ => rfl) (Sum.map D.mate Fin.rev)
    (D.pointGraftEnd c hc (pointEnd c ⟨p + 1, hp⟩))
    (D.pointGraftEnd_bijective c hc _).2
    (fun e => (D.rewire (D.movePerm c p)).mergeEnd c p hp (Sum.map (D.movePerm c p) id e))
    (D.mate_pointGraft c hc _) (fun e => ?_) (fun e => ?_)⟩
  · refine ((D.rewire (D.movePerm c p)).mate_mergePoints c p hp _).trans (congrArg _ ?_)
    rcases e with a | i
    · exact congrArg Sum.inl (rewire_mate D _ a)
    · rfl
  · apply endVal_injective
    rcases e with (⟨w, k⟩ | ⟨y, j⟩ | b) | i
    · simp [pointGraftEnd, tornEnd, mergeEnd, movePerm_inl, relabelEnd, endVal, w.2.ne]
      rfl
    · rcases eq_or_ne y c with rfl | hy
      · rw [Sum.map_inl, D.movePerm_pointEnd y p (by omega) j]
        rcases eq_or_ne (j : ℕ) 0 with h0 | h0
        · have : j = (⟨0, hc⟩ : Fin _) := Fin.ext h0
          subst this
          simp [pointGraftEnd, tornEnd, mergeEnd, relabelEnd, endVal]
          rfl
        rcases lt_trichotomy (j : ℕ) (p + 1) with h | h | h
        · simp [pointGraftEnd, tornEnd, mergeEnd, relabelEnd, endVal, h0, h.ne,
            show (j : ℕ) ≤ p by omega, show ¬ (j : ℕ) - 1 = p by omega,
            show ¬ p + 1 < (j : ℕ) - 1 by omega, show ¬ (j : ℕ) - 1 = p + 1 by omega, Fin.ext_iff]
        · simp [pointGraftEnd, mergeEnd, relabelEnd, endVal, h, Fin.ext_iff]
          rfl
        · simp [pointGraftEnd, tornEnd, mergeEnd, relabelEnd, endVal, h0, h.ne', Fin.ext_iff,
            show ¬ (j : ℕ) ≤ p by omega, show ¬ (j : ℕ) = p by omega,
            show p + 1 < (j : ℕ) by omega]
      · simp [pointGraftEnd, tornEnd, mergeEnd, D.movePerm_pointEnd_of_ne c p hy, relabelEnd,
          endVal, hy]
    · simp [pointGraftEnd, tornEnd, mergeEnd, movePerm_legEnd, relabelEnd, endVal]
      rfl
    · fin_cases i
      all_goals simp [pointGraftEnd, tornEnd, mergeEnd, relabelEnd, endVal]
      all_goals rfl

end Canon.FiniteType.JacobiDiagram

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*}

namespace JacobiSpace

open Classical in
/-- The class after attaching the loose edge next to `h`, zero at the loose edge itself. -/
noncomputable def graftClass (R : Type*) [CommRing R] (D : JacobiDiagram X C) (c : X.Component)
    (hc : 0 < D.numPoints c) (h : D.Ends) : StarredSpace R X C :=
  if h = pointEnd c ⟨0, hc⟩ then 0 else cls R (D.pointGraft c hc h)

variable (D : JacobiDiagram X C) (c : X.Component) (hc : 0 < D.numPoints c)

theorem graftClass_of_ne {h : D.Ends} (hh : h ≠ pointEnd c ⟨0, hc⟩) :
    graftClass R D c hc h = cls R (D.pointGraft c hc h) :=
  if_neg hh

/-- Attaching on the loose edge itself gives zero when `2` is invertible. -/
theorem graftClass_mate_self [Invertible (2 : R)] :
    graftClass R D c hc (D.mate (pointEnd c ⟨0, hc⟩)) = 0 := by
  set a : D.Ends := pointEnd c ⟨0, hc⟩ with ha
  rw [graftClass_of_ne D c hc (D.mate_ne a)]
  set G := D.pointGraft c hc (D.mate a) with hG
  let n : Fin G.numVertices := D.newVertex c hc (D.mate a)
  have h02 : G.mate (vertexEnd n 0) = vertexEnd n 2 := by
    have e1 : D.pointGraftEnd c hc (D.mate a) (.inl a) = vertexEnd n 0 := by
      simp only [pointGraftEnd, Ne.symm (D.mate_ne a), if_false]
      simp [ha, tornEnd, n]
      rfl
    have e2 : D.pointGraftEnd c hc (D.mate a) (.inl (D.mate a)) = vertexEnd n 2 := by
      simp [pointGraftEnd, n]
      rfl
    have := D.mate_pointGraft c hc (D.mate a) (.inl a)
    rw [Sum.map_inl, e1, e2] at this
    exact this
  have h20 : G.mate (vertexEnd n 2) = vertexEnd n 0 := by rw [← h02, mate_mate]
  have hswap : G.rewire (Equiv.swap (vertexEnd n 0) (vertexEnd n 2)) = G := by
    refine rewire_eq_self fun b => ?_
    rw [← G.mate_involutive.injective.swap_apply _ _ b, h02, h20, Equiv.swap_comm]
  have h2 : cls R G + cls R G = 0 := by
    refine (congrArg (· + cls R G) (congrArg (cls R) hswap).symm).trans ?_
    rw [cls_rewire_swap G n (by decide), neg_add_cancel]
  rw [← two_smul R] at h2
  simpa [smul_smul] using congrArg ((⅟(2 : R)) • ·) h2

theorem graftClass_mate [Invertible (2 : R)] (h : D.Ends) :
    graftClass R D c hc (D.mate h) = -graftClass R D c hc h := by
  by_cases h₁ : h = pointEnd c ⟨0, hc⟩
  · subst h₁
    rw [graftClass_mate_self]
    simp [graftClass]
  by_cases h₂ : D.mate h = pointEnd c ⟨0, hc⟩
  · have : h = D.mate (pointEnd c ⟨0, hc⟩) := by rw [← h₂, mate_mate]
    rw [h₂, this, graftClass_mate_self]
    simp [graftClass]
  rw [graftClass_of_ne D c hc h₁, graftClass_of_ne D c hc h₂, ← pointGraft_mate D c hc h h₁ h₂,
    cls_flipVertex]

/-- The signed sum over all ends vanishes in pairs. -/
theorem sum_graftClass [Invertible (2 : R)] : ∑ h, graftClass R D c hc h = 0 := by
  have key : ∑ h, graftClass R D c hc h = -∑ h, graftClass R D c hc h := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm _ D.mate_involutive)]
    exact Finset.sum_congr rfl fun h _ => graftClass_mate D c hc h
  have h2 : (2 : R) • ∑ h, graftClass R D c hc h = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 key
  simpa [smul_smul] using congrArg ((⅟(2 : R)) • ·) h2

end JacobiSpace

end Canon.FiniteType
