/-
Separating against separating, summed over the splits.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Product
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Transport

/-!
# Separating against separating

The pull-back along a separating gluing of the push-forward of one split is a sum over the
refinements of either block whose further node is of the type of the split or of its exchange,
with the self-intersection where the split is that of the blocks.  Summed over the splits every
refinement and the self-intersection occur twice.

## Main definitions

* `StableMappingClass.Recon.LegSplit.extendLeft`, `LegSplit.extendRight`: the split at the further
  node of a refinement of the first or of the second block.
* `StableMappingClass.Recon.HasSepSepPieces`, `SepSepPieces`: the pull-back for one split, and
  for every split.

## Main results

* `glueSep_labelPush_of_pieces`: the field `GluingCalculus.glueSep_labelPush` from the pieces.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- The split at the further node of a refinement of the first block. -/
def LegSplit.extendLeft {g₁ n₁ g₂ n₂ : ℕ} (t : LegSplit g₁ n₁ 0 1)
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) : Split (g₁ + g₂) (n₁ + n₂) :=
  Split.ofLabel (show t.genusFst + (t.genusSnd + g₂) = g₁ + g₂ by rw [← Nat.add_assoc, t.genus_eq])
    (blockLeft t.label n₂) t.stable_fst (by have := t.stable_snd; omega)

/-- The split at the further node of a refinement of the second block. -/
def LegSplit.extendRight {g₁ n₁ g₂ n₂ : ℕ} (t : LegSplit g₂ n₂ 0 1)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) : Split (g₁ + g₂) (n₁ + n₂) :=
  Split.ofLabel (show t.genusFst + (g₁ + t.genusSnd) = g₁ + g₂ by
      rw [Nat.add_left_comm, t.genus_eq])
    (blockRight n₁ t.label) t.stable_fst (by have := t.stable_snd; omega)

variable {M : ModuliIntersectionData.{1}}

open scoped Classical in
/-- The pull-back along a separating gluing of the push-forward of the split `s`: the refinements
of the blocks at whose further node it is that split or its exchange, and the self-intersection
where it is the split of the blocks. -/
def HasSepSepPieces (M : ModuliIntersectionData.{1}) {g₁ n₁ g₂ n₂ : ℕ}
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (s : Split (g₁ + g₂) (n₁ + n₂)) : Prop :=
  ∀ Y, IsPairFamily M (g := g₁ + g₂) (n := n₁ + n₂) Y →
  ∀ (γ₁ : LegSplit g₁ n₁ 0 1 →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)))
    (γ₂ : LegSplit g₂ n₂ 0 1 →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))),
  (∀ t : LegSplit g₁ n₁ 0 1, IsPushforward
    ((labelGlue M t.genus_eq (addPoint t.label)).prodMap (ContinuousMap.id _))
    (leftTripleIntegral M t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)
      g₂ (n₂ + 1))
    (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
    (ComplexCohomology.pullback
      (((ContinuousMap.id _).prodMap
          (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂)
            (rfl : t.genusSnd + g₂ = t.genusSnd + g₂) rfl)).comp
        ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
      (Y t.genusFst t.legs.card (t.genusSnd + g₂) (t.legsᶜ.card + n₂)
        (by rw [← Nat.add_assoc, t.genus_eq]) (blockLeft t.label n₂))) (γ₁ t)) →
  (∀ t : LegSplit g₂ n₂ 0 1, IsPushforward
    ((ContinuousMap.id _).prodMap (labelGlue M t.genus_eq (addPoint t.label)))
    (rightTripleIntegral M g₁ (n₁ + 1) t.genusFst (t.legs.card + 1) t.genusSnd
      (t.legsᶜ.card + 1 + 1))
    (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
    (ComplexCohomology.pullback
      ((((ContinuousMap.id _).prodMap
          (glueSepRight M (n₁ := n₁) (n₂ := t.legsᶜ.card)
            (rfl : g₁ + t.genusSnd = g₁ + t.genusSnd) rfl))).comp
        ⟨fun x : M.space g₁ (n₁ + 1) ×
            (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 2)) =>
            (x.2.1, x.1, x.2.2),
          (continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
      (Y t.genusFst t.legs.card (g₁ + t.genusSnd) (n₁ + t.legsᶜ.card)
        (by rw [Nat.add_left_comm, t.genus_eq]) (blockRight n₁ t.label))) (γ₂ t)) →
  ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
      (rfl : n₁ + n₂ = n₁ + n₂)).hom
      (splitPush M s
        (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))) =
    -(((if s = Split.ofLabel rfl (blockLabel rfl) h₁ h₂ then 1 else 0) +
        (if s.swap = Split.ofLabel rfl (blockLabel rfl) h₁ h₂ then 1 else 0) : ℂ)) •
      ((ComplexCohomology.pullback
          (ContinuousMap.fst :
            C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (M.psiClass (Fin.last n₁)) +
        ComplexCohomology.pullback
          (ContinuousMap.snd :
            C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (M.psiClass (Fin.last n₂))) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) +
    (∑ t, ((if t.extendLeft h₂ = s then 1 else 0) +
      (if t.extendLeft h₂ = s.swap then 1 else 0) : ℂ) • γ₁ t) +
    ∑ t, ((if t.extendRight h₁ = s then 1 else 0) +
      (if t.extendRight h₁ = s.swap then 1 else 0) : ℂ) • γ₂ t

/-- Separating against separating: every split has its pieces. -/
def SepSepPieces (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ g₁ n₁ g₂ n₂ (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (s : Split (g₁ + g₂) (n₁ + n₂)), HasSepSepPieces M h₁ h₂ s

open scoped Classical in
/-- **Separating against separating, for sums of products**: the field
`GluingCalculus.glueSep_labelPush`, from the pull-back of the push-forward of each split. -/
theorem glueSep_labelPush_of_pieces (hM : M.IsDeligneMumford)
    (hpieces : SepSepPieces M) :
    ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ Y, IsPairFamily M (g := g₁ + g₂) (n := n₁ + n₂) Y →
    ∀ (ι : Type) (s₁ : LegSplit g₁ n₁ 0 1 → Finset ι)
      (a₁ : ∀ t : LegSplit g₁ n₁ 0 1, ι → ComplexCohomology
        (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)))
      (b₁ : LegSplit g₁ n₁ 0 1 → ι → ComplexCohomology (M.space g₂ (n₂ + 1)))
      (s₂ : LegSplit g₂ n₂ 0 1 → Finset ι)
      (a₂ : LegSplit g₂ n₂ 0 1 → ι → ComplexCohomology (M.space g₁ (n₁ + 1)))
      (b₂ : ∀ t : LegSplit g₂ n₂ 0 1, ι → ComplexCohomology
        (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1))),
    (∀ t : LegSplit g₁ n₁ 0 1, ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂)
              (rfl : t.genusSnd + g₂ = t.genusSnd + g₂) rfl)).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (Y t.genusFst t.legs.card (t.genusSnd + g₂) (t.legsᶜ.card + n₂)
          (by rw [← Nat.add_assoc, t.genus_eq]) (blockLeft t.label n₂)) =
      ∑ i ∈ s₁ t, pullFst (a₁ t i) *
        pullSnd (b₁ t i)) →
    (∀ t : LegSplit g₂ n₂ 0 1, ComplexCohomology.pullback
        ((((ContinuousMap.id _).prodMap
            (glueSepRight M (n₁ := n₁) (n₂ := t.legsᶜ.card)
              (rfl : g₁ + t.genusSnd = g₁ + t.genusSnd) rfl))).comp
          ⟨fun x : M.space g₁ (n₁ + 1) ×
              (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 2)) =>
              (x.2.1, x.1, x.2.2),
            (continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
        (Y t.genusFst t.legs.card (g₁ + t.genusSnd) (n₁ + t.legsᶜ.card)
          (by rw [Nat.add_left_comm, t.genus_eq]) (blockRight n₁ t.label)) =
      ∑ i ∈ s₂ t, pullFst (a₂ t i) *
        pullSnd (b₂ t i)) →
    ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
        (rfl : n₁ + n₂ = n₁ + n₂)).hom
        (∑ s : Split (g₁ + g₂) (n₁ + n₂), splitPush M s
          (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))) =
      -(2 : ℂ) • ((ComplexCohomology.pullback
            (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
            (M.psiClass (Fin.last n₁)) +
          ComplexCohomology.pullback
            (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
            (M.psiClass (Fin.last n₂))) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) +
      (2 : ℂ) • (∑ t, ∑ i ∈ s₁ t, pullFst
          (labelPush M t.genus_eq (addPoint t.label) (a₁ t i)) *
        pullSnd (b₁ t i)) +
      (2 : ℂ) • ∑ t, ∑ i ∈ s₂ t, pullFst (a₂ t i) *
        pullSnd
          (labelPush M t.genus_eq (addPoint t.label) (b₂ t i)) := by
  intro g₁ n₁ g₂ n₂ h₁ h₂ Y hY ι s₁ a₁ b₁ s₂ a₂ b₂ e₁ e₂
  have hγ₁ : ∀ t : LegSplit g₁ n₁ 0 1, IsPushforward
      ((labelGlue M t.genus_eq (addPoint t.label)).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)
        g₂ (n₂ + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (∑ i ∈ s₁ t, pullFst (a₁ t i) * pullSnd (b₁ t i))
      (∑ i ∈ s₁ t, pullFst (labelPush M t.genus_eq (addPoint t.label) (a₁ t i)) *
        pullSnd (b₁ t i)) := fun t =>
    IsPushforward.sum fun i _ => isPushforward_labelPush_prod hM t.genus_eq (addPoint t.label)
      t.stable_fst t.stable_snd h₂ _ _
  have hγ₂ : ∀ t : LegSplit g₂ n₂ 0 1, IsPushforward
      ((ContinuousMap.id _).prodMap (labelGlue M t.genus_eq (addPoint t.label)))
      (rightTripleIntegral M g₁ (n₁ + 1) t.genusFst (t.legs.card + 1) t.genusSnd
        (t.legsᶜ.card + 1 + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (∑ i ∈ s₂ t, pullFst (a₂ t i) * pullSnd (b₂ t i))
      (∑ i ∈ s₂ t, pullFst (a₂ t i) *
        pullSnd (labelPush M t.genus_eq (addPoint t.label) (b₂ t i))) := fun t =>
    IsPushforward.sum fun i _ => isPushforward_prod_labelPush hM t.genus_eq (addPoint t.label)
      t.stable_fst t.stable_snd h₁ _ _
  have twice : ∀ x : Split (g₁ + g₂) (n₁ + n₂),
      ∑ s : Split (g₁ + g₂) (n₁ + n₂),
        ((if x = s then 1 else 0) + (if x = s.swap then 1 else 0) : ℂ) = 2 := fun x => by
    have hswap : ∀ s : Split (g₁ + g₂) (n₁ + n₂), x = s.swap ↔ x.swap = s := fun s =>
      ⟨fun h => by rw [h, Split.swap_swap], fun h => by rw [← h, Split.swap_swap]⟩
    simp only [hswap, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    norm_num
  rw [map_sum]
  rw [sum_congr rfl fun s _ => hpieces g₁ n₁ g₂ n₂ h₁ h₂ s Y hY _ _
    (fun t => e₁ t ▸ hγ₁ t) fun t => e₂ t ▸ hγ₂ t]
  rw [sum_add_distrib, sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [← Finset.sum_smul, sum_neg_distrib, ← twice (Split.ofLabel rfl (blockLabel rfl) h₁ h₂)]
    refine congrArg (fun c : ℂ => -c • _) (sum_congr rfl fun s _ => ?_)
    simp only [eq_comm (a := s), eq_comm (a := s.swap)]
  · rw [sum_comm, smul_sum]
    exact sum_congr rfl fun t _ => by rw [← Finset.sum_smul, twice]
  · rw [sum_comm, smul_sum]
    exact sum_congr rfl fun t _ => by rw [← Finset.sum_smul, twice]

end StableMappingClass.Recon
