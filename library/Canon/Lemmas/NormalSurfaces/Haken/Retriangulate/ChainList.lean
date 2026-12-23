/-
The chains of faces of listed cells, as a list of tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CellFamily
import Canon.Manifold3.SphereRecognition

/-!
# The chains of faces, listed

Cells are listed by their corners, each corner by a key of its point and the three numbers of the
sides at it.  A face is the list of the keys of its corners, in one order for all cells.  At each
corner every order of the three sides gives four nested faces: the cell, a side, an edge and the
corner.  These are the tetrahedra of a complex on the distinct faces, and when the cells are
listed from a family of cells its space is the union of the cells.

## Main definitions and results

* `NormalSurfaces.Retriangulate.chainList`, with `primrec_chainList`.
* `NormalSurfaces.Retriangulate.IsCellListing.isTetrahedronList_chainList`.
* `NormalSurfaces.Retriangulate.IsCellListing.exists_homeomorph`, `nonempty_homeomorph`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function NormalSurface

namespace NormalSurfaces.Retriangulate

/-- The orders of three sides. -/
def sideOrders : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- The corners of all cells. -/
def allKeys (cells : List (List (List ℕ × List ℕ))) : List (List ℕ) :=
  cells.flatMap fun cell => cell.map Prod.fst

/-- The corners of a cell on given sides, in the order of all corners. -/
def faceKeys (cells : List (List (List ℕ × List ℕ))) (cell : List (List ℕ × List ℕ))
    (S : List ℕ) : List (List ℕ) :=
  (allKeys cells).filter fun key =>
    cell.any fun c => decide (c.1 = key) &&
      S.all fun i => decide (c.2.idxOf i < c.2.length)

/-- The nested faces at a corner, for an order of its sides. -/
def flagFaces (cells : List (List (List ℕ × List ℕ))) (cell : List (List ℕ × List ℕ))
    (c : List ℕ × List ℕ) (π : List ℕ) : List (List (List ℕ)) :=
  (List.range 4).map fun i =>
    faceKeys cells cell (((List.range i).map fun k => π.getD k 0).map fun k => c.2.getD k 0)

/-- The flags of all cells. -/
def allFlags (cells : List (List (List ℕ × List ℕ))) : List (List (List (List ℕ))) :=
  cells.flatMap fun cell => cell.flatMap fun c => sideOrders.map (flagFaces cells cell c)

/-- A new face in front, an old one dropped. -/
def addFace (C : List (List ℕ)) (acc : List (List (List ℕ))) : List (List (List ℕ)) :=
  bif decide (acc.idxOf C < acc.length) then acc else C :: acc

/-- The different faces. -/
def allFaces (cells : List (List (List ℕ × List ℕ))) : List (List (List ℕ)) :=
  (allFlags cells).flatten.foldr addFace []

/-- The complex of the chains of faces, labelled from one. -/
def chainList (cells : List (List (List ℕ × List ℕ))) : ℕ × List (List ℕ) :=
  ((allFaces cells).length,
    (allFlags cells).map fun F => F.map fun C => (allFaces cells).idxOf C + 1)

section Computability

open Primrec

/-- The corners of all cells are primitive recursive. -/
theorem primrec_allKeys : Primrec allKeys :=
  list_flatMap Primrec.id (list_map snd (fst.comp snd).to₂).to₂

/-- The corners on given sides are primitive recursive. -/
theorem primrec_faceKeys {α : Type*} [Primcodable α] {cells : α → List (List (List ℕ × List ℕ))}
    {cell : α → List (List ℕ × List ℕ)} {S : α → List ℕ} (hcs : Primrec cells)
    (hc : Primrec cell) (hS : Primrec S) :
    Primrec fun x => faceKeys (cells x) (cell x) (S x) :=
  primrec_list_filter (primrec_allKeys.comp hcs) (primrec_list_any (hc.comp fst)
    (Primrec.and.comp (Primrec.eq.comp (fst.comp snd) (snd.comp fst)).decide
      (primrec_list_all (hS.comp (fst.comp fst))
        (nat_lt.comp (list_idxOf.comp snd (snd.comp (snd.comp fst)))
          (list_length.comp (snd.comp (snd.comp fst)))).decide.to₂)).to₂).to₂

/-- The flags are primitive recursive. -/
theorem primrec_allFlags : Primrec allFlags := by
  let α := ((List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
    List ℕ
  have hS : Primrec fun x : α × ℕ =>
      ((List.range x.2).map fun k => x.1.2.getD k 0).map fun k => x.1.1.2.2.getD k 0 :=
    list_map (list_map (list_range.comp snd)
      ((list_getD 0).comp (snd.comp (fst.comp fst)) snd).to₂)
      ((list_getD 0).comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))) snd).to₂
  exact list_flatMap Primrec.id (list_flatMap snd (list_map (const sideOrders)
    (list_map (const (List.range 4))
      (primrec_faceKeys (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp (fst.comp fst)))
        hS).to₂).to₂).to₂).to₂

/-- The faces are primitive recursive. -/
theorem primrec_allFaces : Primrec allFaces :=
  list_foldr (list_flatten.comp primrec_allFlags) (const [])
    (Primrec.cond (nat_lt.comp (list_idxOf.comp (fst.comp snd) (snd.comp snd))
      (list_length.comp (snd.comp snd))).decide (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂ |>.of_eq fun cells => by
    simp only [allFaces, List.idxOf_lt_length_iff]
    congr 1
    funext C acc
    simp [addFace, List.idxOf_lt_length_iff]

/-- The complex of chains is primitive recursive. -/
theorem primrec_chainList : Primrec chainList :=
  Primrec.pair (list_length.comp primrec_allFaces)
    (list_map primrec_allFlags (list_map snd
      (succ.comp (list_findIdx (primrec_allFaces.comp (fst.comp fst))
        (Primrec.eq.comp snd (snd.comp fst)).decide.to₂)).to₂).to₂) |>.of_eq fun cells => by
    simp only [chainList, List.idxOf, beq_eq_decide]

end Computability

section Lists

variable {cells : List (List (List ℕ × List ℕ))}

/-- A face is kept once. -/
theorem mem_foldr_addFace {L : List (List (List ℕ))} {C : List (List ℕ)} :
    C ∈ L.foldr addFace [] ↔ C ∈ L := by
  induction L with
  | nil => simp
  | cons D L ih =>
    simp only [List.foldr_cons, addFace, List.idxOf_lt_length_iff, List.mem_cons]
    by_cases h : D ∈ L.foldr addFace [] <;> simp [h, ← ih]
    rintro rfl
    exact h

/-- No face is kept twice. -/
theorem nodup_foldr_addFace (L : List (List (List ℕ))) : (L.foldr addFace []).Nodup := by
  induction L with
  | nil => simp
  | cons D L ih =>
    simp only [List.foldr_cons, addFace, List.idxOf_lt_length_iff]
    by_cases h : D ∈ L.foldr addFace [] <;> simp [h, ih]

/-- The faces of the flags are the listed faces. -/
theorem mem_allFaces {C : List (List ℕ)} :
    C ∈ allFaces cells ↔ ∃ F ∈ allFlags cells, C ∈ F := by
  simp [allFaces, mem_foldr_addFace]

/-- The members of the flags. -/
theorem mem_allFlags {F : List (List (List ℕ))} :
    F ∈ allFlags cells ↔
      ∃ cell ∈ cells, ∃ c ∈ cell, ∃ π ∈ sideOrders, flagFaces cells cell c π = F := by
  simp [allFlags]

/-- Any chain of subsets of three elements consists of beginnings of one order. -/
theorem exists_order_of_chain : ∀ 𝒮 : Finset (Finset (Fin 3)),
    (∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ⊆ S' ∨ S' ⊆ S) → ∃ π ∈ sideOrders, ∀ S ∈ 𝒮, ∃ i < 4,
      S = Finset.univ.filter fun a : Fin 3 => (a : ℕ) ∈ (List.range i).map fun k => π.getD k 0 := by
  decide +kernel

end Lists

variable {P V E : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [AddCommGroup E]
  [Module ℝ E] {J I : P → Type*} [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] [DecidableEq E]
  {T : ∀ p, J p → Finset (I p)} {H : ∀ p, I p → V → ℝ} {W : P → Set V} {v : ∀ p, J p → V}
  {e : P → V →ₗ[ℝ] E} {K : Set E}

variable (T v e) in
/-- The entry lists the corner: the key gives its point, the numbers give its sides. -/
def IsCornerEntry (point : List ℕ → E) (code : ∀ p, I p → ℕ) (p : P) (j : J p)
    (c : List ℕ × List ℕ) : Prop :=
  point c.1 = e p (v p j) ∧ c.2.length = 3 ∧ c.2.Nodup ∧ c.2.toFinset = (T p j).image (code p)

variable (T v e) in
/-- The cell is listed by its corners. -/
def IsListedCell (point : List ℕ → E) (code : ∀ p, I p → ℕ) (p : P)
    (cell : List (List ℕ × List ℕ)) : Prop :=
  (∀ c ∈ cell, ∃ j, IsCornerEntry T v e point code p j c) ∧
    ∀ j, ∃ c ∈ cell, IsCornerEntry T v e point code p j c

variable (T v e) in
/-- The cells are listed: each one, nothing else, with one key to a point. -/
structure IsCellListing (cells : List (List (List ℕ × List ℕ))) (point : List ℕ → E)
    (code : ∀ p, I p → ℕ) : Prop where
  /-- The sides of a cell have different numbers. -/
  code_injective : ∀ p, Injective (code p)
  /-- Each listed cell is a cell. -/
  exists_cell : ∀ cell ∈ cells, ∃ p, IsListedCell T v e point code p cell
  /-- Each cell is listed. -/
  exists_listed : ∀ p, ∃ cell ∈ cells, IsListedCell T v e point code p cell
  /-- A point has one key. -/
  key_injective : InjOn point {key | key ∈ allKeys cells}

namespace IsCellListing

variable {cells : List (List (List ℕ × List ℕ))} {point : List ℕ → E} {code : ∀ p, I p → ℕ}
  (hl : IsCellListing T v e cells point code)
include hl

omit [TopologicalSpace V] in
/-- The listed face is the face. -/
theorem image_faceKeys {p : P} {cell : List (List ℕ × List ℕ)} (hcell : cell ∈ cells)
    (hp : IsListedCell T v e point code p cell) {S : Finset (I p)} {L : List ℕ}
    (hL : L.toFinset = S.image (code p)) :
    (faceKeys cells cell L).toFinset.image point = faceSet T v e p S := by
  have hsub : ∀ {j c}, IsCornerEntry T v e point code p j c →
      ((∀ i ∈ L, i ∈ c.2) ↔ S ⊆ T p j) := by
    intro j c hc
    rw [← Finset.image_subset_image_iff (hl.code_injective p), ← hL, ← hc.2.2.2]
    simp [Finset.subset_iff]
  ext z
  simp only [faceKeys, faceSet, faceCorners, Finset.mem_image, List.mem_toFinset,
    List.mem_filter, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    List.idxOf_lt_length_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨key, ⟨-, c, hc, rfl, hall⟩, rfl⟩
    obtain ⟨j, hj⟩ := hp.1 c hc
    exact ⟨j, (hsub hj).1 hall, hj.1.symm⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨c, hc, hjc⟩ := hp.2 j
    exact ⟨c.1, ⟨List.mem_flatMap.2 ⟨cell, hcell, List.mem_map_of_mem hc⟩, c, hc, rfl,
      (hsub hjc).2 hj⟩, hjc.1⟩

omit [TopologicalSpace V] [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] [DecidableEq E] in
/-- The beginnings of an order of the sides at a corner. -/
theorem exists_prefix {p : P} {j : J p} {c : List ℕ × List ℕ}
    (hc : IsCornerEntry T v e point code p j c) {π : List ℕ} (hπ : π ∈ sideOrders) {i : ℕ}
    (hi : i < 4) :
    ∃ S ⊆ T p j, S.card = i ∧
      (((List.range i).map fun k => π.getD k 0).map fun k => c.2.getD k 0).toFinset =
        S.image (code p) := by
  have hperm : ∀ π ∈ sideOrders, ∀ i < 4, ((List.range i).map fun k => π.getD k 0).Nodup ∧
      ∀ k ∈ (List.range i).map fun k => π.getD k 0, k < 3 := by decide
  obtain ⟨hnd, hlt⟩ := hperm π hπ i hi
  obtain ⟨-, hlen, hcnd, himg⟩ := hc
  set L := (((List.range i).map fun k => π.getD k 0).map fun k => c.2.getD k 0) with hL
  have hsub : L.toFinset ⊆ (T p j).image (code p) := by
    rw [← himg]
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt k hk)]
    exact List.mem_toFinset.2 (List.getElem_mem _)
  obtain ⟨S, hS, hSL⟩ := Finset.subset_image_iff.1 hsub
  refine ⟨S, hS, ?_, hSL.symm⟩
  rw [← Finset.card_image_of_injective S (hl.code_injective p), hSL,
    List.toFinset_card_of_nodup, hL]
  · simp
  · rw [hL]
    refine hnd.map_on fun a ha b hb hab => ?_
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt a ha),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt b hb)] at hab
    exact hcnd.getElem_inj_iff.1 hab

omit hl in
/-- The faces named by the labels, zero naming none. -/
noncomputable def labelFace (cells : List (List (List ℕ × List ℕ))) (point : List ℕ → E)
    (a : Fin ((chainList cells).1 + 1)) : Finset E :=
  if (a : ℕ) = 0 then ∅ else ((allFaces cells).getD (a - 1) []).toFinset.image point

omit hl [AddCommGroup E] [Module ℝ E] in
/-- The label of a listed face names it. -/
theorem labelFace_idxOf {C : List (List ℕ)} (hC : C ∈ allFaces cells)
    (h : (allFaces cells).idxOf C + 1 < (chainList cells).1 + 1) :
    labelFace cells point ⟨(allFaces cells).idxOf C + 1, h⟩ = C.toFinset.image point := by
  simp [labelFace, List.getElem_idxOf, List.idxOf_lt_length_iff.2 hC]

omit [TopologicalSpace V] in
/-- A listed flag consists of nested faces. -/
theorem exists_flag {F : List (List (List ℕ))} (hF : F ∈ allFlags cells) :
    ∃ p j, ∃ S : Fin 4 → Finset (I p), (∀ i, S i ⊆ T p j ∧ (S i).card = i) ∧
      (∀ i i', i ≤ i' → S i ⊆ S i') ∧ F.length = 4 ∧
        ∀ i : Fin 4, (F.getD i []).toFinset.image point = faceSet T v e p (S i) := by
  obtain ⟨cell, hcell, c, hc, π, hπ, rfl⟩ := mem_allFlags.1 hF
  obtain ⟨p, hp⟩ := hl.exists_cell cell hcell
  obtain ⟨j, hj⟩ := hp.1 c hc
  choose S hS hcard himg using fun i : Fin 4 => hl.exists_prefix hj hπ i.isLt
  refine ⟨p, j, S, fun i => ⟨hS i, hcard i⟩, fun i i' hii' => ?_, by simp [flagFaces],
    fun i => ?_⟩
  · rw [← Finset.image_subset_image_iff (hl.code_injective p), ← himg i, ← himg i']
    intro z hz
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, exists_exists_and_eq_and] at hz ⊢
    obtain ⟨k, hk, rfl⟩ := hz
    exact ⟨k, hk.trans_le hii', rfl⟩
  · rw [flagFaces, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    exact hl.image_faceKeys hcell hp (himg i)

omit [TopologicalSpace V] in
/-- Different labels name different faces, and listed ones are faces of cells. -/
theorem labelFace_spec :
    Injective (labelFace cells point) ∧
      ∀ a : Fin ((chainList cells).1 + 1), (a : ℕ) ≠ 0 →
        ∃ p, IsFaceOf T v e p (labelFace cells point a) := by
  have hget : ∀ a : Fin ((chainList cells).1 + 1), (a : ℕ) ≠ 0 →
      ∃ h : (a : ℕ) - 1 < (allFaces cells).length,
        labelFace cells point a = ((allFaces cells)[(a : ℕ) - 1]).toFinset.image point := by
    intro a ha
    have h : (a : ℕ) - 1 < (allFaces cells).length := by
      have := a.isLt
      simp only [chainList] at this ⊢
      omega
    exact ⟨h, by rw [labelFace, if_neg ha, List.getD_eq_getElem _ _ h]⟩
  have hface : ∀ a : Fin ((chainList cells).1 + 1), (a : ℕ) ≠ 0 →
      ∃ p, IsFaceOf T v e p (labelFace cells point a) := by
    intro a ha
    obtain ⟨h, e'⟩ := hget a ha
    obtain ⟨F, hF, hC⟩ := mem_allFaces.1 (List.getElem_mem h)
    obtain ⟨p, j, S, hS, -, hlen, himg⟩ := hl.exists_flag hF
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hC
    refine ⟨p, S ⟨i, hlen ▸ hi⟩, ⟨j, (hS _).1⟩, ?_⟩
    rw [e', ← himg, List.getD_eq_getElem _ _ hi, hie]
  have hkeys : ∀ C ∈ allFaces cells, ∃ q : List ℕ → Bool, C = (allKeys cells).filter q := by
    intro C hC
    obtain ⟨F, hF, hCF⟩ := mem_allFaces.1 hC
    obtain ⟨cell, -, c, -, π, -, rfl⟩ := mem_allFlags.1 hF
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hCF
    exact ⟨_, rfl⟩
  refine ⟨fun a b hab => ?_, hface⟩
  by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0
  · exact Fin.ext (ha.trans hb.symm)
  · obtain ⟨p, hp⟩ := hface b hb
    exact absurd (hab.symm.trans (if_pos ha)) hp.nonempty.ne_empty
  · obtain ⟨p, hp⟩ := hface a ha
    exact absurd (hab.trans (if_pos hb)) hp.nonempty.ne_empty
  · obtain ⟨h, e₁⟩ := hget a ha
    obtain ⟨h', e₂⟩ := hget b hb
    rw [e₁, e₂] at hab
    obtain ⟨q, hq⟩ := hkeys _ (List.getElem_mem h)
    obtain ⟨q', hq'⟩ := hkeys _ (List.getElem_mem h')
    rw [hq, hq'] at hab
    have hqq : ∀ key ∈ allKeys cells, q key = q' key := by
      intro key hkey
      have := Finset.ext_iff.1 hab (point key)
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter] at this
      rw [Bool.eq_iff_iff]
      constructor
      · intro hk
        obtain ⟨k, ⟨hk', hk''⟩, e'⟩ := this.1 ⟨key, ⟨hkey, hk⟩, rfl⟩
        rwa [← hl.key_injective hk' hkey e']
      · intro hk
        obtain ⟨k, ⟨hk', hk''⟩, e'⟩ := this.2 ⟨key, ⟨hkey, hk⟩, rfl⟩
        rwa [← hl.key_injective hk' hkey e']
    have heq : (allFaces cells)[(a : ℕ) - 1] = (allFaces cells)[(b : ℕ) - 1] := by
      rw [hq, hq']
      exact List.filter_congr hqq
    have := (nodup_foldr_addFace _).getElem_inj_iff.1 heq
    exact Fin.ext (by omega)

omit [TopologicalSpace V] in
/-- Nested sets of sides at a corner begin one listed flag. -/
theorem exists_flag_of_chain {p : P} {j : J p} {𝒮 : Finset (Finset (I p))}
    (h𝒮 : ∀ S ∈ 𝒮, S ⊆ T p j) (hchain : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ⊆ S' ∨ S' ⊆ S) :
    ∃ F ∈ allFlags cells, ∀ S ∈ 𝒮,
      ∃ C ∈ F, C.toFinset.image point = faceSet T v e p S := by
  classical
  obtain ⟨cell, hcell, hlisted⟩ := hl.exists_listed p
  obtain ⟨c, hc, hjc⟩ := hlisted.2 j
  obtain ⟨-, hlen, -, himg⟩ := hjc
  let place : Finset (I p) → Finset (Fin 3) := fun S =>
    Finset.univ.filter fun k => c.2.getD k 0 ∈ S.image (code p)
  obtain ⟨π, hπ, hord⟩ := exists_order_of_chain (𝒮.image place) (by
    simp only [Finset.forall_mem_image]
    intro S hS S' hS'
    have hmono : ∀ {X Y : Finset (I p)}, X ⊆ Y → place X ⊆ place Y := fun hXY k hk => by
      simp only [place, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact Finset.image_subset_image hXY hk
    exact (hchain S hS S' hS').imp hmono hmono)
  refine ⟨_, mem_allFlags.2 ⟨cell, hcell, c, hc, π, hπ, rfl⟩, fun S hS => ?_⟩
  obtain ⟨i, hi, hie⟩ := hord _ (Finset.mem_image_of_mem place hS)
  refine ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hl.image_faceKeys hcell hlisted ?_⟩
  ext z
  have hlt : ∀ π ∈ sideOrders, ∀ i < 4, ∀ k ∈ (List.range i).map fun k => π.getD k 0, k < 3 := by
    decide
  constructor
  · intro hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    have := (Finset.ext_iff.1 hie ⟨k, hlt π hπ i hi k hk⟩).2 (by simpa using hk)
    simpa [place] using this
  · intro hz
    have hz' : z ∈ c.2.toFinset := himg ▸ Finset.image_subset_image (h𝒮 S hS) hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hz')
    have := (Finset.ext_iff.1 hie ⟨k, hlen ▸ hk⟩).1
      (by simpa [place, List.getElem?_eq_getElem hk] using hz)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨k, this, List.getD_eq_getElem _ _ hk⟩)

omit [TopologicalSpace V] in
/-- The label of a face of a flag is in its member. -/
theorem mem_of_labelFace_eq {F : List (List (List ℕ))} (hF : F ∈ allFlags cells)
    {C : List (List ℕ)} (hC : C ∈ F) {a : Fin ((chainList cells).1 + 1)}
    (ha : labelFace cells point a = C.toFinset.image point) :
    (a : ℕ) ∈ F.map fun C => (allFaces cells).idxOf C + 1 := by
  have hCmem : C ∈ allFaces cells := mem_allFaces.2 ⟨F, hF, hC⟩
  have hlt : (allFaces cells).idxOf C + 1 < (chainList cells).1 + 1 :=
    Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 hCmem)
  obtain rfl : a = ⟨_, hlt⟩ := hl.labelFace_spec.1 (by rw [labelFace_idxOf hCmem, ha])
  exact List.mem_map.2 ⟨C, hC, rfl⟩

variable (h : IsCellFamily T H W v e K)
include h

/-- **The listed complex is a list of tetrahedra.** -/
theorem isTetrahedronList_chainList : Manifold3.IsTetrahedronList (chainList cells) := by
  intro l hl'
  simp only [chainList, List.mem_map] at hl'
  obtain ⟨F, hF, rfl⟩ := hl'
  obtain ⟨p, j, S, hS, -, hlen, himg⟩ := hl.exists_flag hF
  have hnd : F.Nodup := by
    refine List.nodup_iff_injective_getElem.2 fun a b hab => Fin.ext ?_
    have e' : faceSet T v e p (S ⟨a, hlen ▸ a.isLt⟩) = faceSet T v e p (S ⟨b, hlen ▸ b.isLt⟩) := by
      rw [← himg, ← himg, List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
      exact congrArg (fun C => C.toFinset.image point) hab
    have := congrArg Finset.card (h.eq_of_faceSet_eq ⟨j, (hS _).1⟩ ⟨j, (hS _).1⟩ e')
    rwa [(hS _).2, (hS _).2] at this
  have hmem : ∀ C ∈ F, C ∈ allFaces cells := fun C hC => mem_allFaces.2 ⟨F, hF, hC⟩
  refine ⟨by simpa using hlen, hnd.map_on fun C hC D hD hCD =>
    (List.idxOf_inj (hmem C hC)).1 (Nat.succ_injective hCD), fun a ha => ?_⟩
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 ha
  exact ⟨Nat.succ_pos _, List.idxOf_lt_length_iff.2 (hmem C hC)⟩

/-- Nested labels lie in one listed tetrahedron. -/
theorem exists_member [∀ p, Fintype (I p)] {s : Finset (Fin ((chainList cells).1 + 1))}
    (hne : s.Nonempty)
    (hs : IsNestedFaces (T := T) (v := v) (e := e) (labelFace cells point) s) :
    ∃ l ∈ (chainList cells).2, ∀ a ∈ s, (a : ℕ) ∈ l := by
  classical
  obtain ⟨a₁, ha₁, hmax⟩ := s.exists_max_image (fun a => (labelFace cells point a).card) hne
  obtain ⟨p, hp₁⟩ := hs.1 a₁ ha₁
  have hp : ∀ a ∈ s, IsFaceOf T v e p (labelFace cells point a) := by
    intro a ha
    obtain ⟨q, hq⟩ := hs.1 a ha
    refine h.isFaceOf_of_subset hq fun w hw => ?_
    obtain ⟨S, -, hS⟩ := hp₁
    refine (h.mem_of_mem_faceSet (S := S) ?_).2
    rw [hS]
    rcases hs.2 a ha a₁ ha₁ with hsub | hsub
    · exact hsub hw
    · rwa [Finset.eq_of_subset_of_card_le hsub (hmax a ha)]
  choose S hSj hSe using hp
  obtain ⟨a₀, ha₀, hmin⟩ := s.exists_min_image (fun a => (labelFace cells point a).card) hne
  obtain ⟨j, hj⟩ := hSj a₀ ha₀
  obtain ⟨F, hF, hmem⟩ := hl.exists_flag_of_chain (j := j)
    (𝒮 := s.attach.image fun a : {a // a ∈ s} => S a.1 a.2) (by
      simp only [Finset.forall_mem_image, Finset.mem_attach, true_implies, Subtype.forall]
      intro a ha
      refine (h.subset_of_faceSet_subset (hSj a₀ ha₀) (hSj a ha) ?_).trans hj
      rw [hSe, hSe]
      rcases hs.2 a₀ ha₀ a ha with hsub | hsub
      · exact hsub
      · rw [Finset.eq_of_subset_of_card_le hsub (hmin a ha)]) (by
      simp only [Finset.forall_mem_image, Finset.mem_attach, true_implies, Subtype.forall]
      intro a ha b hb
      rcases hs.2 a ha b hb with hab | hab
      · exact Or.inr (h.subset_of_faceSet_subset (hSj a ha) (hSj b hb) (by rwa [hSe, hSe]))
      · exact Or.inl (h.subset_of_faceSet_subset (hSj b hb) (hSj a ha) (by rwa [hSe, hSe])))
  refine ⟨_, List.mem_map.2 ⟨F, hF, rfl⟩, fun a ha => ?_⟩
  obtain ⟨C, hC, hCe⟩ :=
    hmem _ (Finset.mem_image.2 ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
  exact hl.mem_of_labelFace_eq hF hC ((hSe a ha).symm.trans hCe.symm)

/-- The space of the list is that of the nested labels. -/
theorem tetrahedraSpace_chainList [∀ p, Fintype (I p)] :
    Manifold3.tetrahedraSpace (chainList cells) =
      chainSpace T v e (labelFace cells point) := by
  classical
  rw [chainSpace_eq]
  refine Subset.antisymm (iUnion₂_subset fun l hl' => ?_) (iUnion₂_subset fun s hs => ?_)
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (show l ∈ (allFlags cells).map _ from hl')
    refine subset_iUnion₂_of_subset _ ?_ subset_rfl
    obtain ⟨p, j, S, hS, hmono, hlen, himg⟩ := hl.exists_flag hF
    have hlab : ∀ a : Fin ((chainList cells).1 + 1),
        (a : ℕ) ∈ F.map (fun C => (allFaces cells).idxOf C + 1) →
          ∃ i : Fin 4, labelFace cells point a = faceSet T v e p (S i) := by
      intro a ha
      obtain ⟨C, hC, hCa⟩ := List.mem_map.1 ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
      refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
      rw [← himg, List.getD_eq_getElem _ _ hi]
      convert labelFace_idxOf (mem_allFaces.2 ⟨F, hF, List.getElem_mem hi⟩) (hCa ▸ a.isLt)
      exact hCa.symm
    refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨i, hi⟩ := hlab a (Finset.mem_filter.1 ha).2
      exact ⟨p, S i, ⟨j, (hS i).1⟩, hi.symm⟩
    · obtain ⟨i, hi⟩ := hlab a (Finset.mem_filter.1 ha).2
      obtain ⟨i', hi'⟩ := hlab b (Finset.mem_filter.1 hb).2
      rw [hi, hi']
      have hanti : ∀ {X Y : Finset (I p)}, X ⊆ Y → faceSet T v e p Y ⊆ faceSet T v e p X :=
        fun hXY => Finset.image_subset_image fun k hk => by
          simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hXY.trans hk
      rcases le_total i i' with hii | hii
      · exact Or.inr (hanti (hmono _ _ hii))
      · exact Or.inl (hanti (hmono _ _ hii))
  · intro x hx
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨a, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne one_ne_zero)
      exact absurd (hx.2 a (Finset.notMem_empty a)) hne
    obtain ⟨l, hl', hsl⟩ := hl.exists_member h hne hs
    exact mem_iUnion₂.2 ⟨l, hl', hx.1, fun a ha => hx.2 a fun has => ha
      (Finset.mem_filter.2 ⟨Finset.mem_univ a, hsl a has⟩)⟩

/-- **The space of the listed complex is the union of the cells**, each label going to the centre
of its face. -/
theorem exists_homeomorph [∀ p, Fintype (I p)] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [T2Space E] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] :
    ∃ φ : Manifold3.tetrahedraSpace (chainList cells) ≃ₜ ↥(⋃ p, cell H W e p),
      ∀ x, (φ x : E) = chainPoint (labelFace cells point)
        (x : Fin ((chainList cells).1 + 1) → ℝ) := by
  classical
  refine ⟨(Homeomorph.setCongr (hl.tetrahedraSpace_chainList h)).trans
    (h.homeomorph hl.labelFace_spec.1 fun p C hC => ?_), fun x => rfl⟩
  obtain ⟨S, ⟨j, hj⟩, rfl⟩ := hC
  obtain ⟨F, hF, hmem⟩ := hl.exists_flag_of_chain (j := j) (𝒮 := {S}) (by simpa using hj) (by simp)
  obtain ⟨D, hD, hDe⟩ := hmem S (Finset.mem_singleton_self _)
  have hDmem : D ∈ allFaces cells := mem_allFaces.2 ⟨F, hF, hD⟩
  exact ⟨⟨_, Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 hDmem)⟩,
    (labelFace_idxOf hDmem _).trans hDe⟩

/-- **The space of the listed complex is the union of the cells.** -/
theorem nonempty_homeomorph [∀ p, Fintype (I p)] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [T2Space E] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] :
    Nonempty (Manifold3.tetrahedraSpace (chainList cells) ≃ₜ ↥(⋃ p, cell H W e p)) :=
  (hl.exists_homeomorph h).nonempty

end IsCellListing

end NormalSurfaces.Retriangulate
