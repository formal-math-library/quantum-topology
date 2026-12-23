/-
The sides of cells carried to the complex of chains of their faces.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ChainPattern

/-!
# Sides of cells in the complex of chains of faces

Some of the forms that cut out the cells are marked by their numbers.  A point of the union lies
on a marked side when a marked form of a cell at it vanishes there, and this holds exactly when
all members of its chain have their keys on one marked side of one listed cell.  With the faces
of a pattern this gives the part of the marked sides in the pattern as a list of chains.

## Main definitions and results

* `NormalSurfaces.Retriangulate.onSide`, `NormalSurfaces.Retriangulate.sidePattern`, with
  `primrec_sidePattern`.
* `NormalSurfaces.Retriangulate.IsCellListing.mem_sidePattern_iff`.
-/

open Set Function NormalSurface

namespace NormalSurfaces.Retriangulate

/-- The keys are those of corners of the cell on its side `i`. -/
def onSide (cell : List (List ℕ × List ℕ)) (i : ℕ) (C : List (List ℕ)) : Bool :=
  C.all fun key => cell.any fun c => decide (c.1 = key) && decide (c.2.idxOf i < c.2.length)

/-- The labels of each listed chain whose faces lie on one marked side of a cell and use only the
labels of one face of `Γ`. -/
def sidePattern (N : ℕ) (cells : List (List (List ℕ × List ℕ))) (mark : ℕ → Bool)
    (Γ : List (List ℕ)) : List (List ℕ) :=
  (chainList cells).2.flatMap fun l => cells.flatMap fun cell =>
    ((cell.flatMap Prod.snd).filter mark).flatMap fun i => Γ.map fun e =>
      l.filter fun a => (((allFaces cells).getD (a - 1) []).all fun key => keyIn N key e) &&
        onSide cell i ((allFaces cells).getD (a - 1) [])

section Computability

open Primrec

/-- Lying on a side is primitive recursive. -/
theorem primrec_onSide {α : Type*} [Primcodable α] {cell : α → List (List ℕ × List ℕ)}
    {i : α → ℕ} {C : α → List (List ℕ)} (hcell : Primrec cell) (hi : Primrec i)
    (hC : Primrec C) : Primrec fun x => onSide (cell x) (i x) (C x) :=
  primrec_list_all hC (primrec_list_any (hcell.comp fst)
    (Primrec.and.comp (Primrec.eq.comp (fst.comp snd) (snd.comp fst)).decide
      (nat_lt.comp (list_idxOf.comp (hi.comp (fst.comp fst)) (snd.comp snd))
        (list_length.comp (snd.comp snd))).decide).to₂).to₂

/-- The carried sides are primitive recursive, for a primitive recursive mark. -/
theorem primrec_sidePattern {mark : ℕ → Bool} (hmark : Primrec mark) :
    Primrec fun x : (ℕ × List (List (List ℕ × List ℕ))) × List (List ℕ) =>
      sidePattern x.1.1 x.1.2 mark x.2 := by
  let β := ((((ℕ × List (List (List ℕ × List ℕ))) × List (List ℕ)) × List ℕ) ×
    List (List ℕ × List ℕ)) × ℕ
  have hcells : Primrec fun z : (β × List ℕ) × ℕ => z.1.1.1.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
  have hC : Primrec fun z : (β × List ℕ) × ℕ => (allFaces z.1.1.1.1.1.1.2).getD (z.2 - 1) [] :=
    (list_getD []).comp (primrec_allFaces.comp hcells) (nat_sub.comp snd (const 1))
  have hfilter : Primrec₂ fun (z : β) (e : List ℕ) => z.1.1.2.filter fun a =>
      (((allFaces z.1.1.1.1.2).getD (a - 1) []).all fun key => keyIn z.1.1.1.1.1 key e) &&
        onSide z.1.2 z.2 ((allFaces z.1.1.1.1.2).getD (a - 1) []) :=
    (primrec_list_filter (snd.comp (fst.comp (fst.comp fst))) (Primrec.and.comp
      (primrec_list_all hC (primrec_keyIn
        (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))))
        snd (snd.comp (fst.comp fst))).to₂)
      (primrec_onSide (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) hC)).to₂).to₂
  exact list_flatMap (snd.comp (primrec_chainList.comp (snd.comp fst)))
    (list_flatMap (snd.comp (fst.comp fst))
      (list_flatMap
        (primrec_list_filter (list_flatMap snd (snd.comp snd).to₂) (hmark.comp snd).to₂)
        (list_map (snd.comp (fst.comp (fst.comp fst))) hfilter).to₂).to₂).to₂

end Computability

variable {P V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {J I : P → Type*} [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] [∀ p, Fintype (I p)]
  {n : ℕ} {T : ∀ p, J p → Finset (I p)} {H : ∀ p, I p → V → ℝ} {W : P → Set V}
  {v : ∀ p, J p → V} {e : P → V →ₗ[ℝ] Fin (n + 1) → ℝ} {K : Set (Fin (n + 1) → ℝ)}

section Forms

variable {A : Type*} [Fintype A] {f : A → Finset (Fin (n + 1) → ℝ)}

/-- A cell at a point of nested faces has all of them. -/
theorem IsCellFamily.isFaceOf_of_chainPoint_mem (h : IsCellFamily T H W v e K) {x : A → ℝ}
    (hx : x ∈ chainSpace T v e f) {q : P} (hq : chainPoint f x ∈ cell H W e q) {a : A}
    (ha : x a ≠ 0) : IsFaceOf T v e q (f a) := by
  classical
  obtain ⟨p, hp⟩ := h.exists_cell_of_mem_chainSpace hx
  obtain ⟨hl, hle⟩ := h.cellWeights_spec hx hp
  have hmp := h.model p
  have hzp : chainPoint f x ∈ cell H W e p :=
    ⟨_, ⟨hmp.flagPoint_mem hl, hmp.form_flagPoint_nonneg hl⟩, hle⟩
  obtain ⟨S₁, hS₁⟩ := h.meet p q ⟨_, hzp, hq⟩
  have hz : chainPoint f x ∈ cell H W e p ∩ cell H W e q := ⟨hzp, hq⟩
  rw [hS₁] at hz
  obtain ⟨y', hy', hye⟩ := hz
  obtain rfl : y' = flagPoint (T p) (v p) (h.cellWeights f p x) :=
    h.map_injective p (hye.trans hle.symm)
  obtain ⟨S, hS, hSa⟩ := hp a ha
  refine h.isFaceOf_of_subset (hp a ha) fun w hw => ?_
  have hwS : h.cellWeights f p x S ≠ 0 := by
    refine (lt_of_lt_of_le ((hx.1.1 a).lt_of_ne' ha) ?_).ne'
    exact Finset.single_le_sum (f := x) (fun b _ => hx.1.1 b)
      (Finset.mem_filter.2 ⟨Finset.mem_univ a, hS, hSa.symm⟩)
  rw [← hSa] at hw
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have : e p (v p j) ∈ cell H W e p ∩ cell H W e q := by
    rw [hS₁]
    exact ⟨v p j, ⟨⟨hmp.corner_mem j, hmp.form_corner_nonneg j⟩, fun i hi =>
      hmp.corner_zero j i (hj ((hmp.form_flagPoint_eq_zero hl).1 (hy'.2 i hi) S hwS))⟩, rfl⟩
  exact this.2

/-- **A form of a cell vanishes at a point of nested faces exactly when all of them are on its
side.** -/
theorem IsCellFamily.exists_form_eq_zero_iff (h : IsCellFamily T H W v e K) {x : A → ℝ}
    (hx : x ∈ chainSpace T v e f) (p : P) (i : I p) :
    (∃ y, (y ∈ W p ∧ ∀ k, 0 ≤ H p k y) ∧ e p y = chainPoint f x ∧ H p i y = 0) ↔
      ∀ a, x a ≠ 0 → ∀ w ∈ f a, ∃ j, e p (v p j) = w ∧ i ∈ T p j := by
  classical
  constructor
  · rintro ⟨y, hy, he, hzero⟩ a ha w hw
    have hface : ∀ b, x b ≠ 0 → IsFaceOf T v e p (f b) := fun b hb =>
      h.isFaceOf_of_chainPoint_mem hx ⟨y, hy, he⟩ hb
    obtain ⟨hl, hle⟩ := h.cellWeights_spec hx hface
    obtain rfl : y = flagPoint (T p) (v p) (h.cellWeights f p x) :=
      h.map_injective p (he.trans hle.symm)
    obtain ⟨S, hS, hSa⟩ := hface a ha
    have hwS : h.cellWeights f p x S ≠ 0 := by
      refine (lt_of_lt_of_le ((hx.1.1 a).lt_of_ne' ha) ?_).ne'
      exact Finset.single_le_sum (f := x) (fun b _ => hx.1.1 b)
        (Finset.mem_filter.2 ⟨Finset.mem_univ a, hS, hSa.symm⟩)
    rw [← hSa] at hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, rfl, hj (((h.model p).form_flagPoint_eq_zero hl).1 hzero S hwS)⟩
  · intro hall
    have hface : ∀ a, x a ≠ 0 → IsFaceOf T v e p (f a) := by
      intro a ha
      obtain ⟨q, hq⟩ := hx.2.1 a ha
      refine h.isFaceOf_of_subset hq fun w hw => ?_
      obtain ⟨j, rfl, -⟩ := hall a ha w hw
      exact ⟨_, ⟨(h.model p).corner_mem j, (h.model p).form_corner_nonneg j⟩, rfl⟩
    obtain ⟨hl, hle⟩ := h.cellWeights_spec hx hface
    refine ⟨_, ⟨(h.model p).flagPoint_mem hl, (h.model p).form_flagPoint_nonneg hl⟩, hle,
      ((h.model p).form_flagPoint_eq_zero hl).2 fun S hS => ?_⟩
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨-, hSj, hSa⟩ := Finset.mem_filter.1 ha
    refine (h.mem_iff_forall_corner hSj).2 fun j hj => ?_
    obtain ⟨j', hj', hi⟩ := hall a hne (e p (v p j)) (hSa ▸ Finset.mem_image_of_mem _ hj)
    obtain rfl : j' = j := h.corner_injective p (h.map_injective p hj')
    exact (h.model p).corner_zero j' i hi

end Forms

variable {cells : List (List (List ℕ × List ℕ))} {code : ∀ p, I p → ℕ}

/-- The keys of a listed face are keys of corners. -/
theorem mem_allKeys_of_mem_allFaces {C : List (List ℕ)} (hC : C ∈ allFaces cells) {key : List ℕ}
    (hkey : key ∈ C) : key ∈ allKeys cells := by
  obtain ⟨F, hF, hCF⟩ := mem_allFaces.1 hC
  obtain ⟨cell, -, c, -, π, -, rfl⟩ := mem_allFlags.1 hF
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hCF
  exact (List.mem_filter.1 hkey).1

/-- **The carried sides are the marked sides in the pattern.** -/
theorem IsCellListing.mem_sidePattern_iff
    (hl : IsCellListing T v e cells (keyPoint (n + 1)) code) (h : IsCellFamily T H W v e K)
    (hsub : ∀ p, cell H W e p ⊆ stdSimplex ℝ (Fin (n + 1))) (mark : ℕ → Bool) (Γ : List (List ℕ))
    {x : Fin ((chainList cells).1 + 1) → ℝ}
    (hx : x ∈ Manifold3.tetrahedraSpace (chainList cells))
    (hφ : chainPoint (labelFace cells (keyPoint (n + 1))) x ∈ stdSimplex ℝ (Fin (n + 1))) :
    (chainPoint (labelFace cells (keyPoint (n + 1))) x ∈ Manifold3.tetrahedraSpace (n, Γ) ∧
      ∃ p i, mark (code p i) = true ∧ ∃ y, (y ∈ W p ∧ ∀ k, 0 ≤ H p k y) ∧
        e p y = chainPoint (labelFace cells (keyPoint (n + 1))) x ∧ H p i y = 0) ↔
      x ∈ Manifold3.tetrahedraSpace ((chainList cells).1, sidePattern (n + 1) cells mark Γ) := by
  classical
  obtain ⟨hxs, l, hl', hsupp⟩ := (Haken.mem_tetrahedraSpace_list (L := (chainList cells).2)).1 hx
  have hne : ∀ a, x a ≠ 0 → (a : ℕ) ≠ 0 := fun a ha =>
    Nat.one_le_iff_ne_zero.1 ((hl.isTetrahedronList_chainList h l hl').2.2 a (hsupp a ha)).1
  have hxc : x ∈ chainSpace T v e (labelFace cells (keyPoint (n + 1))) :=
    hl.tetrahedraSpace_chainList h ▸ hx
  set f := labelFace cells (keyPoint (n + 1))
  have hlab : ∀ a : Fin ((chainList cells).1 + 1), (a : ℕ) ≠ 0 →
      f a = ((allFaces cells).getD ((a : ℕ) - 1) []).toFinset.image (keyPoint (n + 1)) :=
    fun a ha => if_neg ha
  have hkeys : ∀ a, x a ≠ 0 → ∀ key ∈ (allFaces cells).getD ((a : ℕ) - 1) [],
      key ∈ allKeys cells := fun a ha key hkey => by
    have hlt : (a : ℕ) - 1 < (allFaces cells).length :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero (hne a ha)) one_pos) (Nat.lt_succ_iff.1 a.isLt)
    rw [List.getD_eq_getElem _ _ hlt] at hkey
    exact mem_allKeys_of_mem_allFaces (List.getElem_mem hlt) hkey
  -- the corners on a side of a listed cell
  have hside : ∀ {p : P} {cell : List (List ℕ × List ℕ)}, cell ∈ cells →
      IsListedCell T v e (keyPoint (n + 1)) code p cell → ∀ (i : I p) (a), x a ≠ 0 →
        (onSide cell (code p i) ((allFaces cells).getD ((a : ℕ) - 1) []) = true ↔
          ∀ w ∈ f a, ∃ j, e p (v p j) = w ∧ i ∈ T p j) := by
    intro p cell hcell hp i a ha
    have hcode : ∀ {j c}, IsCornerEntry T v e (keyPoint (n + 1)) code p j c →
        (code p i ∈ c.2 ↔ i ∈ T p j) := fun {j c} hc => by
      rw [← List.mem_toFinset, hc.2.2.2]
      exact (hl.code_injective p).mem_finset_image
    simp only [hlab a (hne a ha), Finset.forall_mem_image, List.mem_toFinset, onSide,
      List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_iff,
      List.idxOf_lt_length_iff]
    refine forall₂_congr fun key hkey => ⟨?_, ?_⟩
    · rintro ⟨c, hc, rfl, hi⟩
      obtain ⟨j, hj⟩ := hp.1 c hc
      exact ⟨j, hj.1.symm, (hcode hj).1 hi⟩
    · rintro ⟨j, hj, hi⟩
      obtain ⟨c, hc, hjc⟩ := hp.2 j
      exact ⟨c, hc, hl.key_injective (List.mem_flatMap.2 ⟨cell, hcell, List.mem_map_of_mem hc⟩)
        (hkeys a ha key hkey) (hjc.1.trans hj), (hcode hjc).2 hi⟩
  simp only [Haken.mem_tetrahedraSpace_list, hφ, true_and, sidePattern, List.mem_flatMap,
    List.mem_map, List.mem_filter]
  refine Iff.trans ?_ (and_iff_right hxs).symm
  constructor
  · rintro ⟨⟨e', he', hfe⟩, p, i, hi, hy⟩
    obtain ⟨cell, hcell, hp⟩ := hl.exists_listed p
    have hall := (h.exists_form_eq_zero_iff hxc p i).1 hy
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxs.2.trans_ne one_ne_zero)
    obtain ⟨w, hw⟩ := (hl.labelFace_spec.2 a (hne a ha)).choose_spec.nonempty
    obtain ⟨j, -, hij⟩ := hall a ha w hw
    obtain ⟨c, hc, hjc⟩ := hp.2 j
    refine ⟨_, ⟨l, hl', cell, hcell, code p i, ⟨⟨c, hc, ?_⟩, hi⟩, e', he', rfl⟩, fun b hb => ?_⟩
    · rw [← List.mem_toFinset, hjc.2.2.2]
      exact Finset.mem_image_of_mem _ hij
    · simp only [List.mem_filter, Bool.and_eq_true]
      exact ⟨hsupp b hb, (hl.forall_mem_face_iff h hsub e' hx).1 hfe b hb,
        (hside hcell hp i b hb).2 (hall b hb)⟩
  · rintro ⟨_, ⟨l', -, cell, hcell, _, ⟨⟨c, hc, hci⟩, hmark⟩, e', he', rfl⟩, hall⟩
    simp only [List.mem_filter, Bool.and_eq_true] at hall
    obtain ⟨p, hp⟩ := hl.exists_cell cell hcell
    obtain ⟨j, hj⟩ := hp.1 c hc
    rw [← List.mem_toFinset, hj.2.2.2] at hci
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hci
    exact ⟨⟨e', he', (hl.forall_mem_face_iff h hsub e' hx).2 fun a ha => (hall a ha).2.1⟩,
      p, i, hmark, (h.exists_form_eq_zero_iff hxc p i).2 fun a ha =>
        (hside hcell hp i a ha).1 (hall a ha).2.2⟩

end NormalSurfaces.Retriangulate
