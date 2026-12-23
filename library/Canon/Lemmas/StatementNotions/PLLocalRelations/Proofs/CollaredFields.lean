import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.CollarMaps
import Canon.Lemmas.StatementNotions.PLLocalRelations.Proofs.LensChanges

/-!
# Pushing fields off the boundary

Fields on a manifold with one boundary value are squeezed along finitely many lenses, until a collar
of the whole boundary carries the product field of the boundary value.  If the squeezed fields can
be glued to another field, then the results differ by a relation.

## Main results

* `PLBlob.IsLocalRelation.exists_isCollared`
-/

open Set Function PLTopology

universe w

namespace PLBlob

/-- Squeezing along lenses that cover the boundary, one after the other, adds a collar.  A relation
that holds for each step holds for the whole. -/
theorem SystemOfFields.exists_isCollared {n k : ℕ} {S : SystemOfFields n} {V : Manifold (k + 1)}
    {b : S.Field V.boundary} {P : S.Field V → S.Field V → Prop} (hr : ∀ x, S.bd x = b → P x x)
    (ht : ∀ x y z, S.bd x = b → S.bd y = b → S.bd z = b → P x y → P y z → P x z)
    (hP : ∀ C : BoundaryChart V, ∃ c₀ > 0, ∃ T : Set ℝ, IsMeagre T ∧ ∀ c ∉ T, ∀ (hc : 0 < c)
      (hc1 : c < 1), c < c₀ → ∀ x, S.bd x = b →
        ∃ x', (C.lens hc hc1).IsSqueezed S x x' ∧ S.bd x' = b ∧ P x x') :
    ∃ o : CollarEmbedding V V, o.IsFull ∧ (∀ b, o.top b = b) ∧
      ∀ x, S.bd x = b → ∃ x', S.IsCollared o x x' ∧ S.bd x' = b ∧ P x x' := by
  choose c₀ hc₀ T hT H using hP
  obtain ⟨l, hl, hfull⟩ := exists_isFull_stack_lens V (fun C => T C ∪ Ici (c₀ C)) fun C => by
    obtain ⟨c, hc, hcT⟩ := (hT C).exists_mem_Ioo (lt_min (hc₀ C) one_pos)
    exact ⟨c, fun h => h.elim hcT fun h => h.not_gt (hc.2.trans_le (min_le_left _ _)), hc.1,
      hc.2.trans_le (min_le_right _ _)⟩
  replace hl : ∀ H ∈ l, ∀ x, S.bd x = b → ∃ x', H.IsSqueezed S x x' ∧ S.bd x' = b ∧ P x x' := by
    intro H' hH'
    obtain ⟨C, c, hcT, hc, hc1, rfl⟩ := hl H' hH'
    exact H C c (fun h => hcT (.inl h)) hc hc1 (not_le.1 fun h => hcT (.inr h))
  refine ⟨_, hfull, HalfBicollar.stack_top l, ?_⟩
  clear hfull
  induction l with
  | nil => exact fun x hx => ⟨x, isCollared_refl x, hx, hr x hx⟩
  | cons H l ih =>
    intro x hx
    obtain ⟨y, hy, hyb, hxy⟩ := ih (fun H' hH' => hl H' (List.mem_cons_of_mem _ hH')) x hx
    obtain ⟨z, hz, hzb, hyz⟩ := hl H List.mem_cons_self y hyb
    exact ⟨z, hy.trans (HalfBicollar.stack_top l) (hyb.trans hx.symm) hz, hzb,
      ht x y z hx hyb hzb hxy hyz⟩

namespace IsLocalRelation

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]
  {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary → Submodule K (S.Field B →₀ K)}
  {B' B'' Z B : Manifold (n + 1)} {i : B' → Z} {j : B'' → Z}

/-- **Pushing the fields on a part off its boundary.**  Let `B` be glued in several steps from `B'`
and `B''`.  Fields on `B'` with boundary value `b'` are squeezed off the boundary.  If the field
`r` on `B''` is glued to a field before and after, then the two results differ by a relation. -/
theorem exists_isCollared (hU : IsLocalRelation S U) (hij : Manifold.IsSum i j)
    (h : GluingSequence Z B) (hB : B.IsBall) (b' : S.Field B'.boundary) :
    ∃ o : CollarEmbedding B' B', o.IsFull ∧ (∀ b, o.top b = b) ∧ ∀ x, S.bd x = b' →
      ∃ x', S.IsCollared o x x' ∧ S.bd x' = b' ∧ ExtendedIsotopic S x x' ∧
        ∀ z z' y y' r, S.Restricts i z x → S.Restricts j z r → S.Restricts i z' x' →
          S.Restricts j z' r → S.Splits h y z → S.Splits h y' z' →
            S.bd y = S.bd y' ∧ Finsupp.single y 1 - Finsupp.single y' 1 ∈ U B hB (S.bd y) := by
  refine SystemOfFields.exists_isCollared (fun x _ => ⟨.refl x, ?_⟩) (fun x₁ x₂ x₃ h₁ h₂ h₃ H H' =>
    ⟨H.1.trans _ _ _ H'.1, ?_⟩) fun C => ?_
  · intro z z' y y' r hz hr hz' hr' hy hy'
    obtain rfl := S.eq_of_restricts_summands hij hz hr hz' hr'
    obtain rfl := hy.eq hy'
    exact ⟨rfl, sub_self (Finsupp.single y (1 : K)) ▸ zero_mem _⟩
  · intro z z' y y' r hz hr hz' hr' hy hy'
    obtain ⟨z₂, hz₂, hr₂⟩ := S.exists_sum hij x₂ r
    obtain ⟨y₂, hy₂, hb⟩ := S.exists_splits h hy
      (S.bd_eq_of_summands hij hz hz₂ hr hr₂ (h₁.trans h₂.symm) rfl)
    have H₁ := H.2 z z₂ y y₂ r hz hr hz₂ hr₂ hy hy₂
    have H₂ := H'.2 z₂ z' y₂ y' r hz₂ hr₂ hz' hr' hy₂ hy'
    rw [← hb] at H₂
    exact ⟨H₂.1, sub_add_sub_cancel (Finsupp.single y (1 : K)) (Finsupp.single y₂ 1) _ ▸
      add_mem H₁.2 H₂.2⟩
  · obtain ⟨c₀, hc₀, T, hT, H⟩ := hU.exists_isMeagre_lens hij h hB C b'
    refine ⟨c₀, hc₀, T, hT, fun c hc h0 h1 hlt x hx => ?_⟩
    obtain ⟨x', hx', hb, H⟩ := H c hc h0 h1 hlt x hx
    exact ⟨x', hx', hb, hx'.extendedIsotopic, H⟩

end IsLocalRelation

end PLBlob
