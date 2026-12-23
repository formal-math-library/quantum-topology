import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Ends
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.NoncommProd

/-!
# Two arcs cannot exchange their tails

Going on to the next mark, and from the last mark of an edge back to its first, permutes the marks
with one cycle for each edge and circle. So the sign of this permutation depends only on the number
of marks, and two markings with the same marks, slots and arcs but two cannot have the tails of
these two exchanged.

## Main definitions

* `LinkMarking.nextMark`: the permutation.

## Main results

* `LinkMarking.sign_nextMark`: its sign;
* `LinkMarking.false_of_exchanged`.
-/

noncomputable section

open MvPolynomial Equiv

namespace Canon.LinkHomology.KhovanovRozansky

/-- The sign of permutations of the fibres is the product of their signs. -/
lemma sign_sigmaCongrRightHom {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)] (σ : ∀ a, Perm (β a)) :
    Perm.sign (Perm.sigmaCongrRightHom β σ) = ∏ a, Perm.sign (σ a) := by
  have key : ∀ (a : α) (τ : Perm (β a)),
      Perm.sign (Perm.sigmaCongrRightHom β (Pi.mulSingle a τ)) = Perm.sign τ := by
    intro a τ
    induction τ using Perm.swap_induction_on with
    | one => simp
    | swap_mul τ x y hxy ih =>
      rw [Pi.mulSingle_mul, map_mul, map_mul, map_mul, ih, Perm.sign_swap hxy]
      congr 1
      have e : Perm.sigmaCongrRightHom β (Pi.mulSingle a (swap x y)) =
          swap ⟨a, x⟩ ⟨a, y⟩ := by
        refine Equiv.ext ?_
        rintro ⟨b, z⟩
        by_cases h : b = a
        · subst h
          simp only [Perm.sigmaCongrRightHom_apply, Perm.sigmaCongrRight,
            Equiv.sigmaCongrRight_apply, Pi.mulSingle_eq_same]
          by_cases h₁ : z = x
          · subst h₁; simp
          by_cases h₂ : z = y
          · subst h₂; simp
          rw [swap_apply_of_ne_of_ne h₁ h₂, swap_apply_of_ne_of_ne] <;> simp [h₁, h₂]
        · rw [swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])]
          simp [Perm.sigmaCongrRight, h]
      rw [e, Perm.sign_swap (by simp [hxy])]
  refine (congrArg (Perm.sign.comp (Perm.sigmaCongrRightHom β))
    (Finset.noncommProd_mulSingle σ)).symm.trans ?_
  refine (Finset.map_noncommProd _ _ _ (Perm.sign.comp (Perm.sigmaCongrRightHom β))).trans ?_
  exact (Finset.noncommProd_eq_prod _ _).trans (Finset.prod_congr rfl fun a _ => key a (σ a))

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- Go on to the next mark, from the last of an edge back to the first. -/
def nextMark : Perm μ.InternalMark :=
  Equiv.sumCongr
    (Perm.sigmaCongrRightHom (fun x => Fin (μ.edgeMarks x)) fun x => finRotate (μ.edgeMarks x))
    (Perm.sigmaCongrRightHom (fun f => Fin (μ.circleMarks f)) fun f =>
      finRotate (μ.circleMarks f))

lemma finRotate_val {n : ℕ} (k : Fin n) : (finRotate n k : ℕ) = ((k : ℕ) + 1) % n := by
  rcases n with _ | n
  · exact k.elim0
  · simp [finRotate_apply, Fin.val_add]

/-- An arc runs from a mark to the next. -/
lemma nextMark_of_arc {j : Fin μ.arcs.length} {a b : μ.InternalMark}
    (h : μ.arcs.get j = (X b, X a)) : μ.nextMark a = b := by
  obtain ⟨l, hl, e⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
  rcases l with ⟨x, k⟩ | ⟨f, k⟩
  · obtain rfl : b = .inl ⟨x, k⟩ := X_injective (congrArg Prod.fst (h.symm.trans e))
    obtain rfl : a = μ.neighbour (.inl ⟨x, k⟩) :=
      X_injective (congrArg Prod.snd (h.symm.trans e))
    refine congrArg (fun i => Sum.inl (Sigma.mk x i)) (Fin.ext ((finRotate_val _).trans ?_))
    have hk : (k : ℕ) ≠ 0 := hl
    have := k.2
    simp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain rfl : b = μ.neighbour (.inr ⟨f, k⟩) :=
      X_injective (congrArg Prod.fst (h.symm.trans e))
    obtain rfl : a = .inr ⟨f, k⟩ := X_injective (congrArg Prod.snd (h.symm.trans e))
    exact congrArg (fun i => Sum.inr (Sigma.mk f i)) (Fin.ext (finRotate_val k))

/-- From the mark at a slot into which a strand runs to that at the other slot of the edge. -/
lemma nextMark_of_slot {y : Fin D.numCrossings × Fin 4}
    (hy : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) {a : μ.InternalMark}
    (h : μ.slotVariable y = X a) : μ.slotVariable (D.edge y) = X (μ.nextMark a) := by
  obtain ⟨hy', -⟩ := μ.exists_slotVariable_of_not_isSource hy
  obtain rfl := (X_injective ((μ.slotVariable_of_not_isSource hy ⟨_, hy'⟩ rfl).symm.trans h))
  refine (μ.slotVariable_of_isSource hy').trans (congrArg X ?_)
  refine congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext (Eq.trans ?_ (finRotate_val _).symm))
  have := μ.edgeMarks_pos_of_link ⟨.inl (D.edge y), hy'⟩
  show 0 = (μ.edgeMarks _ - 1 + 1) % μ.edgeMarks _
  rw [Nat.sub_add_cancel this, Nat.mod_self]

/-- The sign of the successor times that of the number of edges and circles is that of the number
of marks. -/
theorem sign_nextMark (hμ : ∀ k, 0 < μ.circleMarks k) :
    Perm.sign μ.nextMark *
        (-1) ^ (Fintype.card (DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D))
          + D.numFreeCircles) = (-1) ^ Fintype.card μ.InternalMark := by
  have key : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ), (∀ i, 0 < n i) →
      Perm.sign (Perm.sigmaCongrRightHom (fun i => Fin (n i)) fun i => finRotate (n i)) *
        (-1) ^ Fintype.card ι = (-1) ^ Fintype.card (Σ i, Fin (n i)) := by
    intro ι _ _ n hn
    rw [sign_sigmaCongrRightHom, ← Finset.card_univ (α := ι), ← Finset.prod_const,
      ← Finset.prod_mul_distrib, Fintype.card_sigma, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sign_finRotate, ← pow_succ, Nat.sub_add_cancel (hn i), Fintype.card_fin]
  have h₁ := key μ.edgeMarks μ.edgeMarks_pos_of_link
  have h₂ := key μ.circleMarks hμ
  have hc : Fintype.card (Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles) =
      D.numFreeCircles := Fintype.card_fin _
  rw [hc] at h₂
  rw [nextMark, Perm.sign_sumCongr, pow_add, mul_mul_mul_comm, h₁, h₂, ← pow_add,
    Fintype.card_sum]

variable {μ} {ν : LinkMarking D}

/-- Two arcs cannot exchange their tails when everything else stays. -/
theorem false_of_exchanged (hμ : ∀ k, 0 < μ.circleMarks k) (hν : ∀ k, 0 < ν.circleMarks k)
    (σ : μ.InternalMark ≃ ν.InternalMark)
    (hslot : ∀ y, ν.slotVariable y = rename σ (μ.slotVariable y))
    {j₁ j₂ : Fin μ.arcs.length} {a₁ b₁ a₂ b₂ : μ.InternalMark}
    (h₁ : μ.arcs.get j₁ = (X b₁, X a₁)) (h₂ : μ.arcs.get j₂ = (X b₂, X a₂))
    (hne : a₁ ≠ a₂)
    (hrest : ∀ j, j ≠ j₁ → j ≠ j₂ →
      Prod.map (rename σ) (rename σ) (μ.arcs.get j) ∈ ν.arcs)
    (hc₁ : (X (σ b₂), X (σ a₁)) ∈ ν.arcs) (hc₂ : (X (σ b₁), X (σ a₂)) ∈ ν.arcs) :
    False := by
  classical
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.1 hc₁
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.1 hc₂
  have e : ν.nextMark = σ.permCongr μ.nextMark * swap (σ a₁) (σ a₂) := by
    refine Equiv.ext fun x => ?_
    obtain ⟨a, rfl⟩ := σ.surjective x
    simp only [Perm.mul_apply, permCongr_apply]
    by_cases ha₁ : a = a₁
    · subst ha₁
      rw [swap_apply_left, symm_apply_apply, μ.nextMark_of_arc h₂, ν.nextMark_of_arc hi₁]
    by_cases ha₂ : a = a₂
    · subst ha₂
      rw [swap_apply_right, symm_apply_apply, μ.nextMark_of_arc h₁, ν.nextMark_of_arc hi₂]
    rw [swap_apply_of_ne_of_ne (σ.injective.ne ha₁) (σ.injective.ne ha₂), symm_apply_apply]
    obtain ⟨end₀, ⟨hv, hin⟩, -⟩ := μ.existsUnique_end hμ a false
    rcases end₀ with y | ⟨j, q⟩
    · have hy : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true :=
        Bool.eq_false_iff.1 hin
      have hy' : ν.slotVariable y = X (σ a) :=
        (hslot y).trans ((congrArg (rename σ) hv).trans (rename_X _ _))
      refine X_injective ((ν.nextMark_of_slot hy hy').symm.trans ?_)
      exact (hslot _).trans ((congrArg (rename σ) (μ.nextMark_of_slot hy hv)).trans
        (rename_X _ _))
    · obtain rfl : q = false := hin
      have hj₁ : j ≠ j₁ := fun h => ha₁ (by
        subst h; exact X_injective (hv.symm.trans (congrArg Prod.snd h₁)))
      have hj₂ : j ≠ j₂ := fun h => ha₂ (by
        subst h; exact X_injective (hv.symm.trans (congrArg Prod.snd h₂)))
      obtain ⟨b, a', hj, -⟩ := μ.exists_arc_eq j
      obtain rfl : a' = a := X_injective ((congrArg Prod.snd hj).symm.trans hv)
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hrest j hj₁ hj₂)
      rw [hj, Prod.map_apply, rename_X, rename_X] at hi
      rw [ν.nextMark_of_arc hi, μ.nextMark_of_arc hj]
  have hμs := μ.sign_nextMark hμ
  have hνs := ν.sign_nextMark hν
  rw [e, map_mul, Perm.sign_permCongr, Perm.sign_swap (σ.injective.ne hne),
    ← Fintype.card_congr σ, ← hμs, mul_assoc, neg_one_mul, mul_neg] at hνs
  exact units_ne_neg_self _ hνs.symm

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky

end
