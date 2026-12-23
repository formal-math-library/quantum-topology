/-
Gluing with chosen labels.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaGluing
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Basic

/-!
# Gluing with chosen labels

A separating gluing whose two factors carry the labels given by an equivalence
`Fin n₁ ⊕ Fin n₂ ≃ Fin n`, and the labellings that arise when a second node is added: one more
point or pair of points on a side, or a third block of labels.

## Main definitions

* `StableMappingClass.Recon.labelGlue M hg e`: the gluing; `labelPush` pushes forward along it.
* `StableMappingClass.Recon.addPoint`, `addPairLeft`, `addPairRight`,
  `splitPair`, `blockLeft`, `blockRight`: the labellings.
* `StableMappingClass.Recon.LegSplit g n i j`: splits of `n` labels with `i`, `j` further points.

## Main results

* `relabel_comp_labelGlue`, `labelGlue_sumCongr`, `labelGlue_swap`: the symmetries.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) {g n g₁ n₁ g₂ n₂ : ℕ}

/-- The numbers of labels of the sides add up. -/
theorem card_labels (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) : n₁ + n₂ = n := by
  simpa using Fintype.card_congr e

/-- The permutation putting the labels of the blocks in their places. -/
def labelPerm (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) : Equiv.Perm (Fin n) :=
  ((finSumFinEquiv.trans (finCongr (card_labels e))).symm).trans e

/-- Separating gluing with the labels `e`. -/
def labelGlue (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g n) :=
  (M.relabel (g := g) (labelPerm e)).hom.comp (M.glueSep hg (card_labels e)).hom

/-- The push-forward along such a gluing. -/
def labelPush (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) →ₗ[ℂ]
      ComplexCohomology (M.space g n) :=
  pushMap (labelGlue M hg e) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1)) (M.integral g n)

/-- The labels in their order. -/
def blockLabel (h : n₁ + n₂ = n) : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- Gluing with the labels in their order. -/
theorem labelGlue_blockLabel (hg : g₁ + g₂ = g) (h : n₁ + n₂ = n) :
    labelGlue M hg (blockLabel h) = (M.glueSep hg h).hom := by
  rw [labelGlue, show labelPerm (blockLabel h) = (1 : Equiv.Perm (Fin n)) from
    Equiv.symm_trans_self _, M.relabel_one]
  rfl

/-- Relabelling the glued curve. -/
theorem relabel_comp_labelGlue (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (σ : Equiv.Perm (Fin n)) :
    (M.relabel (g := g) σ).hom.comp (labelGlue M hg e) = labelGlue M hg (e.trans σ) := by
  have h : labelPerm (e.trans σ) = σ * labelPerm e := Equiv.ext fun i => rfl
  rw [labelGlue, labelGlue, h, M.relabel_mul]
  rfl

/-- Relabelling the two factors. -/
theorem labelGlue_sumCongr (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    labelGlue M hg ((σ₁.sumCongr σ₂).trans e) = (labelGlue M hg e).comp
      ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap (M.relabel (g := g₂) (extendPerm σ₂)).hom) := by
  have h := congrArg (fun f => TopCat.Hom.hom f) (M.relabel_glueSep hg (card_labels e) σ₁ σ₂)
  have hp : labelPerm ((σ₁.sumCongr σ₂).trans e) = labelPerm e *
      (finSumFinEquiv.trans (finCongr (card_labels e))).permCongr (σ₁.sumCongr σ₂) :=
    Equiv.ext fun i => by simp [labelPerm, Equiv.permCongr_apply]
  rw [labelGlue, labelGlue, ContinuousMap.comp_assoc, hp, M.relabel_mul]
  exact congrArg (fun f => (M.relabel (g := g) (labelPerm e)).hom.comp f) h.symm

/-- Exchanging the sides. -/
theorem labelGlue_swap (hg : g₁ + g₂ = g) (hg' : g₂ + g₁ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    labelGlue M hg' ((Equiv.sumComm _ _).trans e) =
      (labelGlue M hg e).comp ContinuousMap.prodSwap := by
  have h := congrArg (fun f => TopCat.Hom.hom f)
    (M.glueSep_comm hg' (card_labels ((Equiv.sumComm _ _).trans e)) hg (card_labels e))
  have hp : labelPerm ((Equiv.sumComm _ _).trans e) *
      ((finSumFinEquiv.trans (finCongr (card_labels e))).symm.trans ((Equiv.sumComm _ _).trans
        (finSumFinEquiv.trans (finCongr (card_labels ((Equiv.sumComm _ _).trans e)))))) =
      labelPerm e :=
    Equiv.ext fun i => by simp [labelPerm]
  rw [labelGlue, labelGlue, h, ← hp, M.relabel_mul]
  rfl

/-- One more point on the second side, labelled last. -/
def addPoint (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) : Fin n₁ ⊕ Fin (n₂ + 1) ≃ Fin (n + 1) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv))

/-- A pair of points on the first side, labelled last. -/
def addPairLeft (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) : Fin (n₁ + 2) ⊕ Fin n₂ ≃ Fin (n + 2) :=
  (finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans ((Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans ((Equiv.sumAssoc _ _ _).symm.trans
      ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv))))

/-- A pair of points on the second side, labelled last. -/
def addPairRight (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) : Fin n₁ ⊕ Fin (n₂ + 2) ≃ Fin (n + 2) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv))

/-- A pair of points, the first on the first side. -/
def splitPair (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) : Fin (n₁ + 1) ⊕ Fin (n₂ + 1) ≃ Fin (n + 2) :=
  (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((e.sumCongr finSumFinEquiv).trans finSumFinEquiv))

/-- A third block of labels after those of a split of the first ones. -/
def blockLeft {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n₁) (n₂ : ℕ) :
    Fin a ⊕ Fin (b + n₂) ≃ Fin (n₁ + n₂) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv))

/-- A third block of labels before those of a split of the last ones. -/
def blockRight (n₁ : ℕ) {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n₂) :
    Fin a ⊕ Fin (n₁ + b) ≃ Fin (n₁ + n₂) :=
  ((Equiv.refl _).sumCongr (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((e.sumCongr (Equiv.refl _)).trans ((Equiv.sumComm _ _).trans finSumFinEquiv)))

/-- A split of `n` labels between two sides which have `i` and `j` further points besides the
node. -/
@[ext] structure LegSplit (g n i j : ℕ) where
  /-- The genus of the first side. -/
  genusFst : ℕ
  /-- The genus of the second side. -/
  genusSnd : ℕ
  /-- The labels on the first side. -/
  legs : Finset (Fin n)
  /-- The genera add up. -/
  genus_eq : genusFst + genusSnd = g
  /-- The first side is stable. -/
  stable_fst : 2 < 2 * genusFst + (legs.card + i + 1)
  /-- The second side is stable. -/
  stable_snd : 2 < 2 * genusSnd + (legsᶜ.card + j + 1)

namespace LegSplit

variable {i j : ℕ}

/-- There are finitely many. -/
instance finite : Finite (LegSplit g n i j) := by
  refine Finite.of_injective
    (fun s => ((⟨s.genusFst, by have := s.genus_eq; omega⟩ : Fin (g + 1)), s.legs)) ?_
  intro s t h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  have := s.genus_eq
  have := t.genus_eq
  exact LegSplit.ext h.1 (by omega) h.2

/-- The finite type of these splits. -/
instance fintype : Fintype (LegSplit g n i j) :=
  Fintype.ofFinite _

/-- The labels of the two sides. -/
def label (s : LegSplit g n i j) : Fin s.legs.card ⊕ Fin s.legsᶜ.card ≃ Fin n :=
  finSumEquivOfFinset rfl rfl

end LegSplit

/-- The labels of a split. -/
def splitLabel (s : Split g n) : Fin s.legs.card ⊕ Fin s.legsᶜ.card ≃ Fin n :=
  Equiv.ofBijective s.label s.bijective_label

/-- The gluing map of a split is the gluing with its labels. -/
theorem splitPush_eq_labelPush (s : Split g n) :
    splitPush M s = labelPush M s.genus_eq (splitLabel s) := rfl

end StableMappingClass.Recon
