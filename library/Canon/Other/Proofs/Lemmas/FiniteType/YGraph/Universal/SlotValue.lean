import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxValue
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Boxes on rings with meridians

In a slot configuration `n` boxes sit on `3 n` rings, single unframed strands that link only their
meridians, each `-1` times. What is left is a symmetric matrix `Λ`: the linking numbers and framings
of the other components and of the meridians. Two braids realising one matrix differ by Markov
moves away from the rings and by commutators of pure braids, so they have one value.

## Main definitions

* `Canon.BraidGroup.slotExtension`: the linking matrix with the rings included.
* `Canon.BraidGroup.IsSlotRealisation`: a labelled braid with rings realises the matrix.
* `Canon.BraidGroup.slotBracket`, `Canon.BraidGroup.slotValue`: a chosen realisation, as a formal
  sum and in the quotient.

## Main results

* `Canon.BraidGroup.IsSlotRealisation.boxValue_eq`: every realisation has the value of the matrix.
* `Canon.BraidGroup.slotValue_reindex`: renaming the other components keeps the value.
-/

noncomputable section

namespace Canon.BraidGroup

open MonoidAlgebra

variable {m : Type} [Fintype m] [DecidableEq m] {N n : ℕ}

/-- The labels of a slot configuration: other components and meridians, then rings. -/
abbrev SlotLabel (n : ℕ) (m : Type) : Type :=
  (m ⊕ (Fin n × Fin 3)) ⊕ (Fin n × Fin 3)

/-- The linking matrix of a slot configuration: each ring links its meridian `-1` times and
nothing else, with framing `0`. -/
def slotExtension (Λ : Matrix (m ⊕ (Fin n × Fin 3)) (m ⊕ (Fin n × Fin 3)) ℤ) :
    Matrix (SlotLabel n m) (SlotLabel n m) ℤ :=
  Matrix.fromBlocks Λ (Matrix.fromRows 0 (-1)) (Matrix.fromRows 0 (-1)).transpose 0

omit [Fintype m] [DecidableEq m] in
theorem isSymm_slotExtension {Λ : Matrix (m ⊕ (Fin n × Fin 3)) (m ⊕ (Fin n × Fin 3)) ℤ}
    (hΛ : Λ.IsSymm) : (slotExtension Λ).IsSymm :=
  hΛ.fromBlocks rfl Matrix.isSymm_zero

/-- The braid with labels `f` at its strands realises the matrix, the ring `s` being the single
strand at `pos s`. -/
structure IsSlotRealisation (Λ : Matrix (m ⊕ (Fin n × Fin 3)) (m ⊕ (Fin n × Fin 3)) ℤ)
    (β : BraidGroup N) (f : Fin N → SlotLabel n m) (pos : Fin n × Fin 3 → Fin N) : Prop where
  /-- The labels are the components. -/
  labelling : IsComponentLabelling β f
  /-- Every label occurs. -/
  surjective : Function.Surjective f
  /-- The strand of a ring. -/
  apply_pos : ∀ s, f (pos s) = Sum.inr s
  /-- A ring is a single strand. -/
  eq_pos : ∀ s a, f a = Sum.inr s → a = pos s
  /-- The crossings give the linking numbers. -/
  count : ∀ j k, j ≠ k → crossingCount β f s(j, k) = 2 * slotExtension Λ j k

section Value

variable (hF : RespectsWeight) {κ : Type*} (d : κ → ℤ) (r : Fin n × Fin 3 → κ)

/-- The possible values of a labelled braid with boxes on the strands labelled `r`, these being
single. -/
def labelledValues (x : LabelledBraid κ) : Set (YGraphQuotient n) :=
  {v | (∀ a b, x.2.2 a ∈ Set.range r → x.2.2 a = x.2.2 b → a = b) ∧
    ∃ pos : Fin n × Fin 3 → Fin x.1, (∀ s, x.2.2 (pos s) = r s) ∧
      v = boxValue (d ∘ x.2.2) x.2.1 fun i k => pos (i, k)}

include hF in
/-- The moves away from the rings keep the values. -/
theorem labelledValues_eq_of_linkingEquiv (hr : Function.Injective r) {x y : LabelledBraid κ}
    (h : LinkingEquiv (fun j => j ∈ Set.range r) x y) :
    labelledValues d r x = labelledValues d r y := by
  have hdist : ∀ {N : ℕ} {f : Fin N → κ} {pos : Fin n × Fin 3 → Fin N},
      (∀ s, f (pos s) = r s) → ∀ i, pos (i, 0) ≠ pos (i, 1) ∧ pos (i, 1) ≠ pos (i, 2) :=
    fun hpos i => ⟨fun e => absurd
        (congrArg Prod.snd (hr ((hpos (i, 0)).symm.trans (e ▸ hpos (i, 1))))) (by simp),
      fun e => absurd
        (congrArg Prod.snd (hr ((hpos (i, 1)).symm.trans (e ▸ hpos (i, 2))))) (by simp)⟩
  induction h with
  | rel x y h =>
    cases h with
    | @conj N β g f =>
      ext v
      constructor
      · rintro ⟨hs, pos, hpos, rfl⟩
        exact ⟨fun a b ha hab => (toPerm g).injective (hs _ _ ha hab),
          fun s => (toPerm g).symm (pos s), fun s => by simpa using hpos s,
          (boxValue_conj hF _ β g _ (hdist hpos)).symm⟩
      · rintro ⟨hs, pos, hpos, rfl⟩
        refine ⟨fun a b ha hab => (toPerm g).symm.injective (hs _ _ (by simpa using ha)
          (by simpa using hab)), fun s => toPerm g (pos s), hpos, ?_⟩
        rw [← boxValue_conj hF _ β g (fun i k => toPerm g (pos (i, k)))
          (hdist (f := f) (pos := fun s => toPerm g (pos s)) hpos)]
        simp [Function.comp_assoc]
    | @stab N β o f hlast =>
      have hφ : d ∘ (Fin.snoc f (f (Fin.last N)) : Fin (N + 2) → κ) =
          Fin.snoc (d ∘ f) ((d ∘ f) (Fin.last N)) := Fin.comp_snoc d f _
      ext v
      constructor
      · rintro ⟨hs, pos, hpos, rfl⟩
        have hne : ∀ s, pos s ≠ Fin.last N := fun s e => hlast ⟨s, by rw [← hpos, e]⟩
        refine ⟨fun a b ha hab => ?_, fun s => (pos s).castSucc, fun s => by simpa using hpos s, ?_⟩
        · induction a using Fin.lastCases with
          | last => exact absurd (by simpa using ha) hlast
          | cast a =>
            induction b using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha hab
              exact absurd (hab ▸ ha) hlast
            | cast b =>
              simp only [Fin.snoc_castSucc] at ha hab
              rw [hs a b ha hab]
        · show _ = boxValue (d ∘ Fin.snoc f (f (Fin.last N))) _ _
          rw [hφ, boxValue_stabilization hF _ β o _ (hdist hpos) fun i k => hne (i, k)]
      · rintro ⟨hs, pos, hpos, rfl⟩
        have hne : ∀ s, pos s ≠ Fin.last (N + 1) := fun s e => hlast ⟨s, by
          have := hpos s
          rw [e] at this
          simpa using this.symm⟩
        choose p hp using fun s => Fin.exists_castSucc_eq.2 (hne s)
        have hp' : ∀ s, f (p s) = r s := fun s => by simpa [← hp s] using hpos s
        refine ⟨fun a b ha hab => Fin.castSucc_injective _ (hs _ _ (by simpa using ha)
          (by simpa using hab)), p, hp', ?_⟩
        show boxValue (d ∘ Fin.snoc f (f (Fin.last N))) _ _ = _
        rw [hφ, ← boxValue_stabilization hF _ β o (fun i k => p (i, k)) (hdist hp')
          fun i k e => hlast ⟨(i, k), by rw [← hp', e]⟩]
        simp only [hp]
    | @mul_commutator N β c f hc =>
      ext v
      exact and_congr Iff.rfl (exists_congr fun pos => and_congr Iff.rfl (by
        show v = boxValue (d ∘ f) β _ ↔ v = boxValue (d ∘ f) (β * c) _
        rw [boxValue_mul hF _ β _ (commutator_eq_pureSeries N ▸ hc)]))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Value

omit [Fintype m] [DecidableEq m] in
/-- Counts prescribed on ordered pairs by a symmetric matrix, read with the labels of the
strands. -/
theorem crossingCount_of_out {κ : Type*} {f : Fin N → κ} (hf : Function.Injective f)
    {A : Matrix κ κ ℤ} (hA : A.IsSymm) {q : BraidGroup N}
    (hq : ∀ z : Sym2 (Fin N), ¬z.IsDiag → crossingCount q id z = 2 * A (f z.out.1) (f z.out.2))
    {a b : Fin N} (hab : a ≠ b) : crossingCount q f s(f a, f b) = 2 * A (f a) (f b) := by
  refine ((crossingCount_comp q id hf s(a, b)).trans
    (hq _ (by simpa using hab))).trans (congrArg _ ?_)
  have hout : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq _
  rcases Sym2.eq_iff.1 hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, hA.apply]

variable (Λ : Matrix (m ⊕ (Fin n × Fin 3)) (m ⊕ (Fin n × Fin 3)) ℤ)

/-- A pure braid with one strand for each label and the linking numbers of the configuration. -/
def slotBraid : pureBraidGroup (Fintype.card (SlotLabel n m)) :=
  (exists_crossingCount_eq fun z : Sym2 (Fin (Fintype.card (SlotLabel n m))) =>
    slotExtension Λ ((Fintype.equivFin _).symm z.out.1) ((Fintype.equivFin _).symm z.out.2)).choose

/-- The boxes on the rings of the chosen realisation, as a formal sum of homology spheres. -/
def slotBracket : HomologySphereClass →₀ ℚ :=
  classMap _ (fun p => slotExtension Λ ((Fintype.equivFin _).symm p) ((Fintype.equivFin _).symm p))
    (of ℚ _ (slotBraid Λ : BraidGroup _) * augmentationProd ℚ (List.ofFn fun i : Fin n =>
      tripleBox (Fintype.equivFin (SlotLabel n m) (Sum.inr (i, 0)))
        (Fintype.equivFin _ (Sum.inr (i, 1))) (Fintype.equivFin _ (Sum.inr (i, 2)))))

/-- The value of the configuration modulo the step `n + 1`. -/
def slotValue : YGraphQuotient n :=
  Submodule.Quotient.mk (slotBracket Λ)

variable {Λ}

/-- A pure braid with different labels at its strands has them as components. -/
theorem isComponentLabelling_of_injective {κ : Type*} (q : pureBraidGroup N) {f : Fin N → κ}
    (hf : Function.Injective f) : IsComponentLabelling (q : BraidGroup N) f where
  apply_toPerm p := by rw [show toPerm (q : BraidGroup N) = 1 from q.2, Equiv.Perm.one_apply]
  mem_iff S _ a b hab := by rw [hf hab]

omit [DecidableEq m] in
theorem crossingCount_slotBraid (hΛ : Λ.IsSymm) {j k : SlotLabel n m} (hjk : j ≠ k) :
    crossingCount (slotBraid Λ : BraidGroup _) (Fintype.equivFin _).symm s(j, k) =
      2 * slotExtension Λ j k := by
  obtain ⟨a, rfl⟩ := (Fintype.equivFin (SlotLabel n m)).symm.surjective j
  obtain ⟨b, rfl⟩ := (Fintype.equivFin (SlotLabel n m)).symm.surjective k
  exact crossingCount_of_out (Equiv.injective _) (isSymm_slotExtension hΛ)
    (exists_crossingCount_eq fun z : Sym2 (Fin (Fintype.card (SlotLabel n m))) =>
      slotExtension Λ _ _).choose_spec fun h => hjk (by rw [h])

theorem isSlotRealisation_slotBraid (hΛ : Λ.IsSymm) :
    IsSlotRealisation Λ (slotBraid Λ : BraidGroup _) (Fintype.equivFin _).symm
      fun s => Fintype.equivFin _ (Sum.inr s) where
  labelling := isComponentLabelling_of_injective _ (Equiv.injective _)
  surjective := Equiv.surjective _
  apply_pos _ := Equiv.symm_apply_apply _ _
  eq_pos _ _ ha := (Equiv.symm_apply_eq _).1 ha
  count _ _ := crossingCount_slotBraid hΛ

/-- The value of every realisation is the value of the matrix. -/
theorem IsSlotRealisation.boxValue_eq (hF : RespectsWeight) (hΛ : Λ.IsSymm) {β : BraidGroup N}
    {f : Fin N → SlotLabel n m} {pos : Fin n × Fin 3 → Fin N}
    (h : IsSlotRealisation Λ β f pos) :
    boxValue (fun p => slotExtension Λ (f p) (f p)) β (fun i k => pos (i, k)) = slotValue Λ := by
  have hsingle : ∀ {M : ℕ} {γ : BraidGroup M} {g : Fin M → SlotLabel n m} {q},
      IsSlotRealisation Λ γ g q → ∀ a b, g a ∈ Set.range Sum.inr → g a = g b → a = b :=
    fun hγ a b ⟨s, hs⟩ hab => (hγ.eq_pos s a hs.symm).trans (hγ.eq_pos s b (hab ▸ hs.symm)).symm
  have h₀ := isSlotRealisation_slotBraid hΛ
  have heq : LinkingEquiv (fun j => j ∈ Set.range (Sum.inr : Fin n × Fin 3 → SlotLabel n m))
      ⟨N, β, f⟩ ⟨_, (slotBraid Λ : BraidGroup _), (Fintype.equivFin _).symm⟩ := by
    refine linkingEquiv_of_crossingCount_eq h.labelling h₀.labelling (hsingle h) (hsingle h₀)
      (by rw [h.surjective.range_eq, h₀.surjective.range_eq]) fun z hz => ?_
    induction z using Sym2.ind with
    | _ j k => rw [h.count j k (by simpa using hz), h₀.count j k (by simpa using hz)]
  obtain ⟨-, pos', hpos', e⟩ := ((Set.ext_iff.1 (labelledValues_eq_of_linkingEquiv hF
    (fun j => slotExtension Λ j j) Sum.inr Sum.inr_injective heq)) _).1
      ⟨hsingle h, pos, h.apply_pos, rfl⟩
  rw [show (fun p => slotExtension Λ (f p) (f p)) = (fun j => slotExtension Λ j j) ∘ f from rfl]
  refine e.trans ?_
  obtain rfl : pos' = fun s => Fintype.equivFin _ (Sum.inr s) :=
    funext fun s => (Equiv.symm_apply_eq _).1 (hpos' s)
  rfl

/-- Renaming the other components keeps the value. -/
theorem slotValue_reindex (hF : RespectsWeight) (hΛ : Λ.IsSymm) {m' : Type} [Fintype m']
    [DecidableEq m'] (e : m ≃ m') :
    slotValue (Matrix.reindex (e.sumCongr (Equiv.refl _)) (e.sumCongr (Equiv.refl _)) Λ) =
      slotValue Λ := by
  set Λ' := Matrix.reindex (e.sumCongr (Equiv.refl _)) (e.sumCongr (Equiv.refl _)) Λ with hΛ'
  let E : SlotLabel n m ≃ SlotLabel n m' := (e.sumCongr (Equiv.refl _)).sumCongr (Equiv.refl _)
  have hext : ∀ j k, slotExtension Λ' (E j) (E k) = slotExtension Λ j k := by
    rintro ((j | j) | j) ((k | k) | k) <;>
      simp [hΛ', E, slotExtension, Matrix.one_apply]
  have h := isSlotRealisation_slotBraid hΛ
  have h' : IsSlotRealisation Λ' (slotBraid Λ : BraidGroup _) (E ∘ (Fintype.equivFin _).symm)
      (fun s => Fintype.equivFin _ (Sum.inr s)) := by
    refine ⟨isComponentLabelling_of_injective _ (E.injective.comp (Equiv.injective _)),
      E.surjective.comp (Equiv.surjective _), fun s => by simp [E],
      fun s a ha => h.eq_pos s a (E.injective (by simpa [E] using ha)), fun j k hjk => ?_⟩
    obtain ⟨j, rfl⟩ := E.surjective j
    obtain ⟨k, rfl⟩ := E.surjective k
    rw [← Sym2.map_mk, crossingCount_comp _ _ E.injective, h.count j k (by simpa using hjk), hext]
  have hsymm : Λ'.IsSymm := by
    simpa [hΛ', Matrix.reindex_apply] using hΛ.submatrix _
  rw [← h'.boxValue_eq hF hsymm, ← h.boxValue_eq hF hΛ]
  simp only [Function.comp_apply, hext]

end Canon.BraidGroup

end
