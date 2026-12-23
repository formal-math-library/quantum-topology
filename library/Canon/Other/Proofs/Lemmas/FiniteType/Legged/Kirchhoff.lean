import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Glue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# The Kirchhoff law for legged graphs

For a diagram with legs `L` and one of its legs `l`, `attachAt l` puts a new vertex on the edge of
`l`, carrying a new leg. The sum over all legs vanishes modulo AS and IHX.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V W W' L L' M : Type}

/-- The ports of a disjoint union. -/
def unionPorts : LeggedPort V L ⊕ LeggedPort W M ≃ LeggedPort (V ⊕ W) (L ⊕ M) :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumProdDistrib V W (Fin 3)).symm.sumCongr (Equiv.refl _))

/-- Disjoint union. -/
def union (A : LeggedGraph V L) (B : LeggedGraph W M) : LeggedGraph (V ⊕ W) (L ⊕ M) where
  mate := unionPorts.permCongr (A.mate.sumCongr B.mate)
  mate_mate p := by
    obtain ⟨p | p, rfl⟩ := unionPorts.surjective p <;>
      simp [Equiv.permCongr_apply, A.mate_mate, B.mate_mate]
  mate_ne p := by
    obtain ⟨p | p, rfl⟩ := unionPorts.surjective p <;>
      simp [Equiv.permCongr_apply, A.mate_ne, B.mate_ne]

/-- The edges of a disjoint union on the first part. -/
lemma union_mate_inl (A : LeggedGraph V L) (B : LeggedGraph W M) (p : LeggedPort V L) :
    (A.union B).mate (unionPorts (.inl p)) = unionPorts (.inl (A.mate p)) := by
  simp [union, Equiv.permCongr_apply]

/-- The edges of a disjoint union on the second part. -/
lemma union_mate_inr (A : LeggedGraph V L) (B : LeggedGraph W M) (p : LeggedPort W M) :
    (A.union B).mate (unionPorts (.inr p)) = unionPorts (.inr (B.mate p)) := by
  simp [union, Equiv.permCongr_apply]

/-- One vertex, its ends `0` and `1` joined by a loop and its end `2` to the only leg. -/
def lollipop : LeggedGraph (Fin 1) (Fin 1) where
  mate := Equiv.swap (.inl (0, 0)) (.inl (0, 1)) * Equiv.swap (.inl (0, 2)) (.inr 0)
  mate_mate := by decide
  mate_ne := by decide

/-- An end of `P` in the union with a lollipop. -/
def oldEnd (h : LeggedPort W L) : LeggedPort (W ⊕ Fin 1) (L ⊕ Fin 1) :=
  unionPorts (.inl h)

/-- The end `i` of the new vertex. -/
def newEnd (i : Fin 3) : LeggedPort (W ⊕ Fin 1) (L ⊕ Fin 1) :=
  .inl (.inr 0, i)

/-- `P` with a new vertex on the edge at the end `h`: its ends `0`, `1`, `2` lead to the other end
of that edge, to `h`, and to a new leg. -/
def attach [DecidableEq W] [DecidableEq L] (P : LeggedGraph W L) (h : LeggedPort W L) :
    LeggedGraph (W ⊕ Fin 1) (L ⊕ Fin 1) :=
  (P.union lollipop).map (Equiv.swap (oldEnd h) (newEnd 0))

variable [DecidableEq W] [DecidableEq L] (P : LeggedGraph W L)

omit [DecidableEq W] [DecidableEq L] in
/-- The edges at the vertex of the added lollipop. -/
lemma union_lollipop_newEnd :
    (P.union lollipop).mate (newEnd 0) = newEnd 1 ∧
      (P.union lollipop).mate (newEnd 1) = newEnd 0 ∧
      (P.union lollipop).mate (newEnd 2) = .inr (.inr 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (union_mate_inr P lollipop (.inl ((0 : Fin 1), _))).trans rfl

/-- Attaching at the other end of an edge exchanges two ends of the new vertex. -/
lemma attach_mate_other (h : LeggedPort W L) :
    attach P (P.mate h) =
      (attach P h).rewire (atVertex (.inr 0) (Equiv.swap (0 : Fin 3) 1)) := by
  have key : ∀ {α : Type} [DecidableEq α] (m : α → α) (a b c d : α), Function.Involutive m →
      m a = b → m c = d → a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → ∀ x,
        Equiv.swap b c (m (Equiv.swap b c x)) =
          Equiv.swap c d (Equiv.swap a c (m (Equiv.swap a c (Equiv.swap c d x)))) := by
    intro α _ m a b c d hm hab hcd h₁ h₂ h₃ h₄ h₅ h₆ x
    have hba : m b = a := by rw [← hab, hm]
    have hdc : m d = c := by rw [← hcd, hm]
    have hi := fun y ↦ hm y
    simp only [Equiv.swap_apply_def]
    grind
  have hs : Equiv.sumCongr (atVertex (.inr 0) (Equiv.swap (0 : Fin 3) 1))
      (Equiv.refl (L ⊕ Fin 1)) = Equiv.swap (newEnd (W := W) 0) (newEnd 1) := by
    refine Equiv.ext fun p ↦ ?_
    rcases p with ⟨x | x, i⟩ | l
    · simp [atVertex, newEnd, Equiv.swap_apply_of_ne_of_ne]
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      have hsw := Function.Injective.swap_apply
        (f := fun i ↦ (newEnd i : LeggedPort (W ⊕ Fin 1) (L ⊕ Fin 1)))
        (fun a b h ↦ (Prod.mk.inj (Sum.inl.inj h)).2) 0 1 i
      simpa [atVertex, newEnd] using hsw.symm
    · simp [newEnd, Equiv.swap_apply_of_ne_of_ne]
  refine eq_of_mate fun x ↦ ?_
  rw [attach, attach, rewire, map_map, hs, map_mate_apply, map_mate_apply, Equiv.symm_trans_apply,
    Equiv.symm_swap, Equiv.symm_swap, Equiv.symm_swap, Equiv.trans_apply]
  have hne : ∀ h i, oldEnd (W := W) (L := L) h ≠ newEnd i := by
    rintro (⟨x, i⟩ | l) j e <;> simp [oldEnd, newEnd, unionPorts] at e
  exact key _ (oldEnd h) (oldEnd (P.mate h)) (newEnd 0) (newEnd 1) (P.union lollipop).mate_mate
    (union_mate_inl P lollipop h) (union_lollipop_newEnd P).1
    (fun e ↦ P.mate_ne h (Sum.inl_injective (unionPorts.injective e)).symm)
    (by simp [newEnd]) (hne _ _) (hne _ _) (hne _ _) (hne _ _) x

section Relations

variable {R : Type*} [CommRing R] [Fintype W] [Fintype L]

/-- The class of the diagram with a new leg on the edge at `h`. -/
noncomputable def attachValue (P : LeggedGraph W L) (h : LeggedPort W L) :
    LeggedSpace R (L ⊕ Fin 1) :=
  cls R (attach P h)

/-- Attachments at the two ends of an edge are opposite. -/
lemma attachValue_mate (h : LeggedPort W L) :
    attachValue (R := R) P (P.mate h) = -attachValue P h := by
  rw [attachValue, attachValue, attach_mate_other, cls_atVertex,
    show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide]
  simp

/-- The attachments at the three ends of a vertex add up to zero, by IHX. -/
lemma attachValue_vertex (x : W) :
    attachValue (R := R) P (.inl (x, 0)) + attachValue P (.inl (x, 1)) +
      attachValue P (.inl (x, 2)) = 0 := by
  set K := P.union lollipop with hK
  set n : W ⊕ Fin 1 := .inr 0
  set v : W ⊕ Fin 1 := .inl x
  have hvn : v ≠ n := Sum.inl_ne_inr
  set p : Fin 3 → (W ⊕ Fin 1) × Fin 3 := fun i ↦ (v, i)
  set q : Fin 3 → (W ⊕ Fin 1) × Fin 3 := fun i ↦ (n, i)
  set s : Equiv.Perm ((W ⊕ Fin 1) × Fin 3) := Equiv.swap (q 0) (q 1)
  set ρ : Equiv.Perm ((W ⊕ Fin 1) × Fin 3) := atVertex n (Equiv.addRight (2 : Fin 3))
  set c := ihxPerm v n
  have hsK : K.rewire s = K := by
    obtain ⟨h0, h1, -⟩ := union_lollipop_newEnd P
    have hs : Equiv.sumCongr s (Equiv.refl (L ⊕ Fin 1)) = Equiv.swap (newEnd (W := W) 0)
        (newEnd 1) := by
      refine Equiv.ext fun y ↦ ?_
      rcases y with y | y
      · exact (Sum.inl_injective.swap_apply _ _ y).symm
      · simp [newEnd, Equiv.swap_apply_of_ne_of_ne]
    refine eq_of_mate fun y ↦ ?_
    rw [rewire, hs, map_mate_apply, Equiv.symm_swap]
    have hKi := fun z ↦ K.mate_mate z
    simp only [Equiv.swap_apply_def]
    rw [← hK] at h0 h1
    grind
  have hatt : ∀ i, attach P (.inl (x, i)) = K.rewire (Equiv.swap (p i) (q 0)) := by
    intro i
    rw [attach, rewire]
    congr 1
    refine Equiv.ext fun y ↦ ?_
    rcases y with y | y
    · exact Sum.inl_injective.swap_apply (p i) (q 0) y
    · simp [oldEnd, newEnd, unionPorts, Equiv.swap_apply_of_ne_of_ne]
  -- the base of the relation
  set G := (K.rewire (Equiv.swap (p 2) (q 0))).rewire ρ with hG
  have e₀ : cls R G = attachValue P (.inl (x, 2)) := by
    rw [hG, cls_atVertex, attachValue, hatt, sign_addRight]
    simp
  -- its first transform
  have e₁ : cls R (G.rewire c) = attachValue P (.inl (x, 0)) := by
    have hperm : (s.trans ((Equiv.swap (p 2) (q 0)).trans (ρ.trans c))) =
        (Equiv.swap (p 0) (q 0)).trans
          (rotateVertices (Equiv.swap v n) fun y ↦ if y = n then 1 else 0) := by
      refine Equiv.ext fun ⟨y, i⟩ ↦ ?_
      by_cases hy : y = v
      · subst hy
        fin_cases i <;>
          simp [s, ρ, c, p, q, ihxPerm, atVertex, Equiv.swap_apply_def, hvn, hvn.symm]
      · by_cases hy' : y = n
        · subst hy'
          fin_cases i <;>
            simp [s, ρ, c, p, q, ihxPerm, atVertex, Equiv.swap_apply_def, hvn, hvn.symm]
        · simp [s, ρ, c, p, q, ihxPerm, atVertex, Equiv.swap_apply_def, hy, hy']
    rw [attachValue, hatt, hG, rewire_rewire, rewire_rewire]
    conv_lhs => rw [← hsK, rewire_rewire]
    rw [hperm, ← rewire_rewire, cls_rotateVertices]
  -- its second transform
  have e₂ : cls R ((G.rewire c).rewire c) = attachValue P (.inl (x, 1)) := by
    have hperm : (s.trans ((Equiv.swap (p 2) (q 0)).trans (ρ.trans (c.trans c)))) =
        (((Equiv.swap (p 1) (q 0)).trans (atVertex v (Equiv.swap (0 : Fin 3) 1))).trans
          (atVertex n (Equiv.swap (1 : Fin 3) 2))).trans
            ((Equiv.swap v n).prodCongr (Equiv.refl _)) := by
      refine Equiv.ext fun ⟨y, i⟩ ↦ ?_
      by_cases hy : y = v
      · subst hy
        fin_cases i <;>
          simp [s, ρ, c, p, q, ihxPerm, atVertex, Equiv.swap_apply_def, hvn, hvn.symm]
      · by_cases hy' : y = n
        · subst hy'
          fin_cases i <;>
            simp [s, ρ, c, p, q, ihxPerm, atVertex, Equiv.swap_apply_def, hvn, hvn.symm]
        · simp [s, ρ, c, p, q, ihxPerm, atVertex, Equiv.swap_apply_def, hy, hy']
    rw [attachValue, hatt, hG, rewire_rewire, rewire_rewire, rewire_rewire]
    conv_lhs => rw [← hsK, rewire_rewire]
    rw [hperm, ← rewire_rewire, ← rewire_rewire, ← rewire_rewire]
    refine (cls_mapVertices _ (Equiv.swap v n)).trans ?_
    rw [cls_atVertex, cls_atVertex, show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide,
      show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 by decide]
    simp
  have := cls_ihx (R := R) G v n hvn ?_
  · rw [e₀, e₁, e₂] at this
    rw [← this]
    abel
  · have h := map_mate (((Equiv.swap (p 2) (q 0)).trans ρ).sumCongr (Equiv.refl (L ⊕ Fin 1))) K
      (.inl (q 0))
    have h0 : K.mate (.inl (q 0)) = .inl (q 1) := (union_lollipop_newEnd P).1
    rw [h0] at h
    rw [hG, rewire_rewire, rewire]
    simpa [p, q, ρ, atVertex, Equiv.swap_apply_def, hvn, hvn.symm] using h

/-- The sum of all attachments at legs vanishes. -/
theorem sum_attachValue_legs : ∑ l : L, attachValue (R := R) P (.inr l) = 0 := by
  have hall : ∑ h : LeggedPort W L, attachValue (R := R) P h = 0 :=
    Finset.sum_involution (fun h _ ↦ P.mate h)
      (fun h _ ↦ by rw [attachValue_mate, add_neg_cancel])
      (fun h _ _ ↦ P.mate_ne h) (fun h _ ↦ Finset.mem_univ _) (fun h _ ↦ P.mate_mate h)
  rw [Fintype.sum_sum_type] at hall
  have hv : ∑ p : W × Fin 3, attachValue (R := R) P (.inl p) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Fin.sum_univ_three]
    exact attachValue_vertex P x
  rwa [hv, zero_add] at hall

end Relations

end Canon.FiniteType.LeggedGraph
