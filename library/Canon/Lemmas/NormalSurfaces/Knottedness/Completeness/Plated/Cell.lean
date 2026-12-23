/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Discs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Lines
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refinements
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseCapFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapsePlates

/-!
# The paths over the plate of a part

The plate of a part is a cell of the complex with plates. A side glued to a region of the chain has
that region's dart for its path, an edge beside the chain the dart of the part there, and an edge
between two lakes of the plate the line between their faces. The rim of the part is its chain and
its marks, and the paths follow one another round the lakes of the plate.

## Main definitions

* `PatternedComplex.CollapseSetting.plateCell`: the darts of the plate of a part.
* `PatternedComplex.CollapseSetting.platePath`, `PatternedComplex.CollapseSetting.plateFace`: the
  paths of its edges and the regions of the lakes of the part.

## Main results

* `PatternedComplex.CollapseSetting.isRim_plate_iff`: the rim is the chain and the marks.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv PlateData

namespace CollapseSetting

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) (k : Fin S.count)

/-- The darts of the plate of a part. -/
def plateCell (a : Fin (C.plated D).size) : Prop :=
  ∃ m < S.len k, (∃ j, a = S.sideDart k m j) ∨ ∃ b, a = S.coverDart k m b

variable {k}

/-- A side is once in the plates. -/
theorem sideDart_inj {l : Fin S.count} {m m' : ℕ} {j j' : Fin 4} (hm : m < S.len k)
    (hm' : m' < S.len l) (h : S.sideDart k m j = S.sideDart l m' j') :
    k = l ∧ m = m' ∧ j = j' := by
  simp only [sideDart, EmbeddingLike.apply_eq_iff_eq, PlateData.PlateDart.side.injEq,
    Prod.mk.injEq] at h
  exact ⟨(S.index_inj _ _ _ _ hm hm' h.1).1, (S.index_inj _ _ _ _ hm hm' h.1).2, h.2⟩

/-- An end at a side is once in the plates. -/
theorem coverDart_inj {l : Fin S.count} {m m' : ℕ} {b b' : Bool} (hm : m < S.len k)
    (hm' : m' < S.len l) (h : S.coverDart k m b = S.coverDart l m' b') :
    k = l ∧ m = m' ∧ b = b' := by
  simp only [coverDart, EmbeddingLike.apply_eq_iff_eq, PlateData.PlateDart.cover.injEq] at h
  exact ⟨(S.index_inj _ _ _ _ hm hm' h.1).1, (S.index_inj _ _ _ _ hm hm' h.1).2, h.2⟩

/-- Sides are not ends. -/
theorem sideDart_ne_coverDart {l : Fin S.count} {m m' : ℕ} {j : Fin 4} {b : Bool} :
    S.sideDart k m j ≠ S.coverDart l m' b := by
  simp [sideDart, coverDart]

variable (k)

/-- The plate is whole at its edges and along its rims. -/
theorem plateCell_step {a : Fin (C.plated D).size} (h : S.plateCell k a) :
    S.plateCell k ((C.plated D).flip a) ∧ S.plateCell k ((C.plated D).next a) := by
  obtain ⟨m, hm, h⟩ := h
  have hup : (m + 1) % S.len k < S.len k := Nat.mod_lt _ (by omega)
  have hdown : (m + S.len k - 1) % S.len k < S.len k := Nat.mod_lt _ (by omega)
  have hs : D.succ (S.index k m) = S.index k ((m + 1) % S.len k) := S.succ_index k m hm
  have hs' := S.succ_symm_index k hm
  rcases h with ⟨j, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨?_, m, hm, .inl ⟨j - 1, by rw [sideDart, sideDart, plated_next_apply]; rfl⟩⟩
    rw [sideDart, plated_flip_apply]
    fin_cases j
    · exact ⟨m, hm, .inr ⟨false, rfl⟩⟩
    · exact ⟨_, hup, .inl ⟨3, by rw [sideDart, ← hs]; rfl⟩⟩
    · exact ⟨m, hm, .inr ⟨true, rfl⟩⟩
    · exact ⟨_, hdown, .inl ⟨1, by rw [sideDart, ← hs']; rfl⟩⟩
  · cases b
    · exact ⟨⟨m, hm, .inl ⟨0, by rw [coverDart, sideDart, plated_flip_apply]; rfl⟩⟩, _, hup,
        .inr ⟨false, by rw [coverDart, coverDart, plated_next_apply, ← hs]; rfl⟩⟩
    · exact ⟨⟨m, hm, .inl ⟨2, by rw [coverDart, sideDart, plated_flip_apply]; rfl⟩⟩, _, hdown,
        .inr ⟨true, by rw [coverDart, coverDart, plated_next_apply, ← hs']; rfl⟩⟩

/-- The plate holds the edge of a dart with the dart. -/
theorem plateCell_flip_iff (a : Fin (C.plated D).size) :
    S.plateCell k ((C.plated D).flip a) ↔ S.plateCell k a :=
  ⟨fun h => by simpa [(C.plated D).flip_flip] using (S.plateCell_step k h).1,
    fun h => (S.plateCell_step k h).1⟩

/-- The plate holds the region of a dart with the dart. -/
theorem plateCell_next_iff (a : Fin (C.plated D).size) :
    S.plateCell k ((C.plated D).next a) ↔ S.plateCell k a := by
  refine ⟨fun h => ?_, fun h => (S.plateCell_step k h).2⟩
  obtain ⟨i, hi⟩ := Perm.SameCycle.exists_nat_pow_eq
    (Perm.SameCycle.refl (C.plated D).next a).apply_left
  rw [← hi]
  generalize (C.plated D).next a = x at h
  clear hi
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (S.plateCell_step k ih).2

/-- What holds along one region of a plate at an end or a side. -/
theorem exists_of_sameRegion {m : ℕ} (hm : m < S.len k) {x : Fin (C.plated D).size} :
    (∀ b, (C.plated D).SameRegion (S.coverDart k m b) x →
      ∃ m' < S.len k, x = S.coverDart k m' b) ∧
    ∀ j, (C.plated D).SameRegion (S.sideDart k m j) x → ∃ j', x = S.sideDart k m j' := by
  constructor
  · intro b h
    obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
    clear h
    induction n with
    | zero => exact ⟨m, hm, rfl⟩
    | succ n ih =>
      obtain ⟨m', hm', e⟩ := ih
      rw [pow_succ', Perm.mul_apply, e, coverDart, plated_next_apply]
      cases b
      · refine ⟨(m' + 1) % S.len k, Nat.mod_lt _ (by omega), ?_⟩
        rw [coverDart, show S.index k ((m' + 1) % S.len k) = D.succ (S.index k m') from
          (S.succ_index k m' hm').symm]
        rfl
      · refine ⟨(m' + S.len k - 1) % S.len k, Nat.mod_lt _ (by omega), ?_⟩
        rw [coverDart, ← S.succ_symm_index k hm']
        rfl
  · intro j h
    obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
    clear h
    induction n with
    | zero => exact ⟨j, rfl⟩
    | succ n ih =>
      obtain ⟨j', e⟩ := ih
      rw [pow_succ', Perm.mul_apply, e, sideDart, plated_next_apply]
      exact ⟨j' - 1, rfl⟩

/-- The dart of a face of a plate by its number. -/
theorem faceDart_cases {A : Fin 4} (hA : (A : ℕ) < S.lakes k + 2) :
    (A = 0 ∧ S.faceDart k A = S.coverDart k 0 false) ∨
      (A = 1 ∧ S.faceDart k A = S.coverDart k 0 true) ∨
      (2 ≤ (A : ℕ) ∧ (S.out k).length + ((A : ℕ) - 2) < S.len k ∧
        S.faceDart k A = S.sideDart k ((S.out k).length + ((A : ℕ) - 2)) 0) := by
  fin_cases A
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  all_goals
    refine .inr (.inr ⟨by simp, ?_, rfl⟩)
    simp at hA
    simp [len]
    omega

/-- The faces of a plate are apart. -/
theorem eq_of_sameRegion_faceDart {A B : Fin 4} (hA : (A : ℕ) < S.lakes k + 2)
    (hB : (B : ℕ) < S.lakes k + 2)
    (h : (C.plated D).SameRegion (S.faceDart k A) (S.faceDart k B)) : A = B := by
  have h0 : 0 < S.len k := lt_of_lt_of_le (S.length_pos k) (Nat.le_add_right _ _)
  rcases S.faceDart_cases k hA with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨hA2, hlt, e⟩
  iterate 2
    rw [e] at h
    obtain ⟨m', hm', e'⟩ := (S.exists_of_sameRegion k h0).1 _ h
    rcases S.faceDart_cases k hB with ⟨rfl, eB⟩ | ⟨rfl, eB⟩ | ⟨-, -, eB⟩ <;> rw [eB] at e' <;>
      first
      | rfl
      | exact absurd (S.coverDart_inj h0 hm' e').2.2 (by decide)
      | exact absurd e' S.sideDart_ne_coverDart
  rw [e] at h
  obtain ⟨j', e'⟩ := (S.exists_of_sameRegion k hlt).2 _ h
  rcases S.faceDart_cases k hB with ⟨-, eB⟩ | ⟨-, eB⟩ | ⟨hB2, hlt', eB⟩ <;> rw [eB] at e'
  iterate 2 exact absurd e'.symm S.sideDart_ne_coverDart
  have := (S.sideDart_inj hlt' hlt e').2.1
  exact Fin.ext (by omega)

/-- The dart of a line lies in the plate, in the face with the first number. -/
theorem lineDart_cases {A B : Fin 4} (h : IsPlateLine (S.lakes k) A B) :
    S.plateCell k (S.lineDart k A B) ∧
      (C.plated D).SameRegion (S.faceDart k A) (S.lineDart k A B) := by
  have hA : (A : ℕ) < S.lakes k + 2 := h.2.2.1
  have hB : (B : ℕ) < S.lakes k + 2 := h.2.2.2
  have hm : ∀ {X : Fin 4}, (X : ℕ) < S.lakes k + 2 → 2 ≤ (X : ℕ) →
      (S.out k).length + ((X : ℕ) - 2) < S.len k := fun hX hX' => by unfold len; omega
  have hn : (S.out k).length < S.len k := by
    have h₁ := h.1
    have h₂ := h.2.1
    have : 0 < (S.lakes k : ℕ) := by
      by_contra hl
      exact h₂ ⟨by omega, by omega⟩
    unfold len
    omega
  rcases S.faceDart_cases k hA with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨hA2, hlt, e⟩
  · have hB2 : 2 ≤ (B : ℕ) := by
      by_contra hlt
      exact h.2.1 ⟨by simp, by omega⟩
    rw [e]
    exact ⟨⟨_, hm hB hB2, .inr ⟨false, rfl⟩⟩, S.sameRegion_coverDart k (hm hB hB2) false⟩
  · have hB2 : 2 ≤ (B : ℕ) := by
      by_contra hlt
      exact h.2.1 ⟨by simp, by omega⟩
    rw [e]
    exact ⟨⟨_, hm hB hB2, .inr ⟨true, rfl⟩⟩, S.sameRegion_coverDart k (hm hB hB2) true⟩
  · rw [e]
    suffices ∃ j, S.lineDart k A B = S.sideDart k ((S.out k).length + ((A : ℕ) - 2)) j by
      obtain ⟨j, e'⟩ := this
      rw [e']
      exact ⟨⟨_, hlt, .inl ⟨j, rfl⟩⟩, S.sameRegion_sideDart k _ j⟩
    fin_cases A
    · simp at hA2
    · simp at hA2
    all_goals (simp only [lineDart]; split_ifs <;> first | exact ⟨_, rfl⟩ | simp_all)

/-- A dart of a part where the path of a dart of its plate starts. -/
def IsStart (a : Fin (C.plated D).size) (y : Fin (S.part k).size) : Prop :=
  (y ∈ (S.part k).quadDarts (S.out k) ∧ S.across (S.emb k y) = a) ∨
    (S.IsExit k y ∧ S.exitImage k y = a) ∨
    ∃ A B, IsPlateLine (S.lakes k) A B ∧ y = S.seg k A B ∧ S.lineDart k A B = a

variable {k}

/-- Across from a chain is a glued region of a plate. -/
theorem kind_across {x : Fin (S.part k).size} (hx : x ∈ (S.part k).quadDarts (S.out k)) :
    (C.plated D).kind (S.across (S.emb k x)) = .glued := by
  obtain ⟨hg, hk, -, -⟩ := S.chain_dart k hx
  rw [across, (C.plated D).kind_glue, S.kind_old hk, C.kind_glue, hg]

variable {S} in
/-- An exit is marked in its part. -/
theorem IsExit.mark_eq {x : Fin (S.part k).size} (hx : S.IsExit k x) :
    (S.part k).mark x = true := by
  by_contra hu
  exact ((S.shape k).face_mate x hx.1 (Bool.not_eq_true _ ▸ hu)).1.2 hx.2

variable {S} in
/-- A path starts at one dart. -/
theorem IsStart.right_unique {a : Fin (C.plated D).size} {y y' : Fin (S.part k).size}
    (h : S.IsStart k a y) (h' : S.IsStart k a y') : y = y' := by
  have hkind : ∀ {x A B}, x ∈ (S.part k).quadDarts (S.out k) → IsPlateLine (S.lakes k) A B →
      S.across (S.emb k x) ≠ S.lineDart k A B := fun hx hAB e => by
    have := S.kind_across hx
    rw [e, (S.lineDart_spec k hAB).1] at this
    exact absurd this (by decide)
  have hkind' : ∀ {x z}, x ∈ (S.part k).quadDarts (S.out k) → S.IsExit k z →
      S.across (S.emb k x) ≠ S.exitImage k z := fun hx hz e => by
    have := S.kind_across hx
    rw [e, (S.exitImage_spec k hz).1] at this
    exact absurd this (by decide)
  have hmark : ∀ {z A B}, S.IsExit k z → IsPlateLine (S.lakes k) A B →
      S.exitImage k z ≠ S.lineDart k A B := fun hz hAB e => by
    have := (S.exitImage_spec k hz).2.1
    rw [e, (S.lineDart_spec k hAB).2.1] at this
    exact absurd this (by decide)
  rcases h with ⟨hq, rfl⟩ | ⟨he, rfl⟩ | ⟨A, B, hAB, rfl, rfl⟩ <;>
    rcases h' with ⟨hq', e⟩ | ⟨he', e⟩ | ⟨A', B', hAB', rfl, e⟩
  · exact S.emb_injective k (S.across_inj hq hq' e.symm)
  · exact absurd e.symm (hkind' hq he')
  · exact absurd e.symm (hkind hq hAB')
  · exact absurd e (hkind' hq' he)
  · have hq := S.across_inj he.2 he'.2 ((C.plated D).flip.injective e.symm)
    exact (S.part k).boundaryMate.injective (S.emb_injective k hq)
  · exact absurd e.symm (hmark he hAB')
  · exact absurd e (hkind hq' hAB)
  · exact absurd e (hmark he' hAB)
  · have hA : A' = A := S.eq_of_sameRegion_faceDart k hAB'.2.2.1 hAB.2.2.1
      ((S.lineDart_cases k hAB').2.trans (e ▸ (S.lineDart_cases k hAB).2.symm))
    have hBA := HasPlateShape.isPlateLine_symm hAB
    have hBA' := HasPlateShape.isPlateLine_symm hAB'
    have e' : S.lineDart k B' A' = S.lineDart k B A := by
      rw [← (S.lineDart_spec k hAB').2.2, ← (S.lineDart_spec k hAB).2.2, e]
    have hB : B' = B := S.eq_of_sameRegion_faceDart k hBA'.2.2.1 hBA.2.2.1
      ((S.lineDart_cases k hBA').2.trans (e' ▸ (S.lineDart_cases k hBA).2.symm))
    rw [hA, hB]

variable (k)

/-- A dart where a path starts is over a dart of the plate. -/
theorem plateCell_of_isStart {a : Fin (C.plated D).size} {y : Fin (S.part k).size}
    (h : S.IsStart k a y) : S.plateCell k a := by
  rcases h with ⟨hq, rfl⟩ | ⟨he, rfl⟩ | ⟨A, B, hAB, -, rfl⟩
  · obtain ⟨m, hm, hc⟩ := S.quad_cases k hq
    have hm' : m < S.len k := lt_of_lt_of_le hm (Nat.le_add_right _ _)
    rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      exact ⟨m, hm', .inl ⟨_, e⟩⟩
  · have hn := S.length_pos k
    rcases S.exit_cases k he with ⟨m, hm, ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨hl, ⟨-, e⟩ | ⟨-, e⟩⟩
    iterate 2 exact ⟨m, lt_of_lt_of_le hm (Nat.le_add_right _ _), .inr ⟨_, e⟩⟩
    all_goals
      refine ⟨_, ?_, .inl ⟨_, e⟩⟩
      have : 0 < (S.lakes k : ℕ) := Nat.pos_of_ne_zero fun h0 => hl (Fin.ext h0)
      unfold len
      omega
  · exact (S.lineDart_cases k hAB).1

/-- Every dart of a side glued to the chain is across from a dart of the chain. -/
theorem exists_across {m : ℕ} (hm : m < (S.out k).length) (j : Fin 4) :
    ∃ x ∈ (S.part k).quadDarts (S.out k), S.across (S.emb k x) = S.sideDart k m j := by
  obtain ⟨-, -, h₀, h₃, h₂, h₁⟩ := S.isCorner_out k hm
  have ho := List.getElem_mem hm
  fin_cases j
  · exact ⟨_, mem_quadDarts.2 ⟨_, ho, .inl rfl⟩, S.across_of_isCorner h₀⟩
  · exact ⟨_, mem_quadDarts.2 ⟨_, ho, .inr (.inr (.inr rfl))⟩, by
      rw [S.emb_next, S.emb_next, S.emb_next]; exact S.across_of_isCorner h₁⟩
  · exact ⟨_, mem_quadDarts.2 ⟨_, ho, .inr (.inr (.inl rfl))⟩, by
      rw [S.emb_next, S.emb_next]; exact S.across_of_isCorner h₂⟩
  · exact ⟨_, mem_quadDarts.2 ⟨_, ho, .inr (.inl rfl)⟩, by
      rw [S.emb_next]; exact S.across_of_isCorner h₃⟩

/-- Over a lake of a plate. -/
theorem exists_isLiftAt {a : Fin (C.plated D).size} (ha : S.plateCell k a)
    (hk : (C.plated D).kind a ≠ .glued) : ∃ y z, S.IsLiftAt k a y z := by
  obtain ⟨m, hm, ⟨j, rfl⟩ | ⟨b, rfl⟩⟩ := ha
  · by_cases hmn : m < (S.out k).length
    · obtain ⟨x, hx, e⟩ := S.exists_across k hmn j
      exact absurd (e ▸ S.kind_across hx) hk
    · exact S.exists_isLiftAt_side k hm (by omega) j
  · exact S.exists_isLiftAt_cover k hm b

variable {k}

variable {S} in
/-- What is over a lake of a plate starts its path. -/
theorem IsLiftAt.isStart {a : Fin (C.plated D).size} {y z : Fin (S.part k).size}
    (h : S.IsLiftAt k a y z) : S.IsStart k a y := by
  obtain ⟨-, -, -, -, ⟨he, e, -⟩ | ⟨A, B, hAB, hy, e, -⟩⟩ := h
  exacts [.inr (.inl ⟨he, e⟩), .inr (.inr ⟨A, B, hAB, hy, e⟩)]

/-- A path starts for every dart of a plate. -/
theorem exists_isStart {a : Fin (C.plated D).size} (ha : S.plateCell k a) :
    ∃ y, S.IsStart k a y := by
  by_cases hk : (C.plated D).kind a = .glued
  · obtain ⟨m, hm, ⟨j, rfl⟩ | ⟨b, rfl⟩⟩ := ha
    · by_cases hmn : m < (S.out k).length
      · obtain ⟨x, hx, e⟩ := S.exists_across k hmn j
        exact ⟨x, .inl ⟨hx, e⟩⟩
      · obtain ⟨y, z, hy⟩ := S.exists_isLiftAt_side k hm (by omega) j
        exact ⟨y, hy.isStart⟩
    · obtain ⟨y, z, hy⟩ := S.exists_isLiftAt_cover k hm b
      exact ⟨y, hy.isStart⟩
  · obtain ⟨y, z, hy⟩ := S.exists_isLiftAt k ha hk
    exact ⟨y, hy.isStart⟩

variable (k)

open scoped Classical in
/-- The path in a part of a dart of its plate. -/
noncomputable def platePath (a : Fin (C.plated D).size) : List (Fin (S.part k).size) :=
  if h : ∃ y, S.IsStart k a y then (S.part k).lineFrom (S.out k) h.choose else []

open scoped Classical in
/-- The region of the plate in which a lake of a part is. -/
noncomputable def plateFace (e : Fin (S.part k).size) : Fin (C.plated D).size :=
  if e ∈ (S.part k).quadDarts (S.out k) then S.across (S.emb k e)
  else S.faceDart k (S.face k e)

variable {k}

variable {S} in
/-- A path is the line from where it starts. -/
theorem IsStart.platePath_eq {a : Fin (C.plated D).size} {y : Fin (S.part k).size}
    (h : S.IsStart k a y) : S.platePath k a = (S.part k).lineFrom (S.out k) y := by
  rw [platePath, dif_pos ⟨y, h⟩]
  exact congrArg _ ((Exists.choose_spec (p := S.IsStart k a) ⟨y, h⟩).right_unique h)

/-- Beside the chain a path is one dart. -/
theorem lineFrom_singleton {y : Fin (S.part k).size}
    (h : y ∈ (S.part k).quadDarts (S.out k) ∨ S.IsExit k y) :
    (S.part k).lineFrom (S.out k) y = [y] :=
  (lineFrom_eq_singleton (h.imp (fun hq hy => hy.2 hq) fun he hy => hy.2 he.2)).1

variable {S} in
/-- The first dart of a path. -/
theorem IsStart.head? {a : Fin (C.plated D).size} {y : Fin (S.part k).size}
    (h : S.IsStart k a y) : (S.platePath k a).head? = some y := by
  rw [h.platePath_eq]
  rcases h with ⟨hq, -⟩ | ⟨he, -⟩ | ⟨A, B, hAB, rfl, -⟩
  · rw [S.lineFrom_singleton (.inl hq)]; rfl
  · rw [S.lineFrom_singleton (.inr he)]; rfl
  · exact (lineFrom_spec ((S.shape k).not_lineStep_seg hAB)).2.1

/-- **The darts of the paths**: of the chain, of the exits, and of the lines. -/
theorem mem_platePath_iff {a : Fin (C.plated D).size} {e : Fin (S.part k).size} :
    e ∈ S.platePath k a ↔
      (e ∈ (S.part k).quadDarts (S.out k) ∧ S.across (S.emb k e) = a) ∨
      (S.IsExit k e ∧ S.exitImage k e = a) ∨
      ((S.part k).mark e = true ∧ (S.part k).IsOffChain (S.out k) e ∧
        (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate e) ∧
        S.lineDart k (S.face k e) (S.face k ((S.part k).boundaryMate e)) = a) := by
  constructor
  · intro he
    obtain ⟨y, hy⟩ : ∃ y, S.IsStart k a y := by
      by_contra hne
      rw [platePath, dif_neg hne] at he
      simp at he
    rw [hy.platePath_eq] at he
    rcases hy with ⟨hq, hya⟩ | ⟨hx, hya⟩ | ⟨A, B, hAB, rfl, hya⟩
    · obtain rfl : e = y := by simpa [S.lineFrom_singleton (.inl hq)] using he
      exact .inl ⟨hq, hya⟩
    · obtain rfl : e = y := by simpa [S.lineFrom_singleton (.inr hx)] using he
      exact .inr (.inl ⟨hx, hya⟩)
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ((S.shape k).mem_lineFrom_seg hAB).1 he
      exact .inr (.inr ⟨h₁, h₂, h₃, by rw [h₄, h₅, hya]⟩)
  · rintro (⟨hq, rfl⟩ | ⟨hx, rfl⟩ | ⟨h₁, h₂, h₃, rfl⟩)
    · rw [(show S.IsStart k _ e from .inl ⟨hq, rfl⟩).platePath_eq,
        S.lineFrom_singleton (.inl hq)]
      exact List.mem_singleton_self e
    · rw [(show S.IsStart k _ e from .inr (.inl ⟨hx, rfl⟩)).platePath_eq,
        S.lineFrom_singleton (.inr hx)]
      exact List.mem_singleton_self e
    · obtain ⟨hAB, -⟩ := (S.shape k).mark_line e h₂ h₃ h₁
      rw [(show S.IsStart k _ (S.seg k _ _) from .inr (.inr ⟨_, _, hAB, rfl, rfl⟩)).platePath_eq,
        (S.shape k).mem_lineFrom_seg hAB]
      exact ⟨h₁, h₂, h₃, rfl, rfl⟩

/-- **The rim of a part**: its chain and the marks. -/
theorem isRim_plate_iff {e : Fin (S.part k).size} :
    (S.part k).IsRim (S.plateCell k) (S.platePath k) e ↔
      (S.part k).kind e = .lake ∧
        (e ∈ (S.part k).quadDarts (S.out k) ∨ (S.part k).mark e = true) := by
  constructor
  · rintro ⟨a, -, he⟩
    rcases S.mem_platePath_iff.1 he with ⟨hq, -⟩ | ⟨hx, -⟩ | ⟨hm, ho, -, -⟩
    exacts [⟨(S.shape k).chain.kind_of_mem_quadDarts hq, .inl hq⟩, ⟨hx.1.1, .inr hx.mark_eq⟩,
      ⟨ho.1, .inr hm⟩]
  · rintro ⟨hk, h⟩
    by_cases hq : e ∈ (S.part k).quadDarts (S.out k)
    · exact ⟨_, S.plateCell_of_isStart k (.inl ⟨hq, rfl⟩),
        S.mem_platePath_iff.2 (.inl ⟨hq, rfl⟩)⟩
    have hm := h.resolve_left hq
    by_cases hq' : (S.part k).boundaryMate e ∈ (S.part k).quadDarts (S.out k)
    · exact ⟨_, S.plateCell_of_isStart k (.inr (.inl ⟨⟨⟨hk, hq⟩, hq'⟩, rfl⟩)),
        S.mem_platePath_iff.2 (.inr (.inl ⟨⟨⟨hk, hq⟩, hq'⟩, rfl⟩))⟩
    have ho : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate e) :=
      ⟨(S.shape k).kind_mate e hk, hq'⟩
    obtain ⟨hAB, -⟩ := (S.shape k).mark_line e ⟨hk, hq⟩ ho hm
    exact ⟨_, (S.lineDart_cases k hAB).1,
      S.mem_platePath_iff.2 (.inr (.inr ⟨hm, ⟨hk, hq⟩, ho, rfl⟩))⟩

/-- Off the chain the rim is the marks. -/
theorem isRim_plate_iff_mark {e : Fin (S.part k).size}
    (he : (S.part k).IsOffChain (S.out k) e) :
    (S.part k).IsRim (S.plateCell k) (S.platePath k) e ↔ (S.part k).mark e = true := by
  rw [S.isRim_plate_iff]
  exact ⟨fun h => h.2.resolve_left he.2, fun h => ⟨he.1, .inr h⟩⟩

/-- The region of the chain after a dart goes across to the next dart round the side. -/
theorem next_across {y : Fin (S.part k).size} (hy : y ∈ (S.part k).quadDarts (S.out k)) :
    (C.plated D).next (S.across (S.emb k y)) = S.across (S.emb k ((S.part k).next y)) := by
  obtain ⟨m, hm, hc⟩ := S.quad_cases k hy
  obtain ⟨-, -, h₀, h₃, h₂, h₁⟩ := S.isCorner_out k hm
  rcases hc with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    rw [e, plated_next_apply]
  · rw [S.emb_next, S.across_of_isCorner h₃]; rfl
  · rw [S.emb_next, S.emb_next, S.across_of_isCorner h₂]; rfl
  · rw [S.emb_next, S.emb_next, S.emb_next, S.across_of_isCorner h₁]; rfl
  · rw [(S.shape k).chain.rim _ (List.getElem_mem hm), S.across_of_isCorner h₀]; rfl

/-- **Round a lake of a plate**: the last dart of a path and the first of the next are neighbours
round a point, and differ. -/
theorem exists_sector_next {a : Fin (C.plated D).size} (ha : S.plateCell k a)
    (hk : (C.plated D).kind a ≠ .glued) :
    ∃ l z, (S.platePath k a).getLast? = some l ∧ S.IsStart k ((C.plated D).next a) z ∧
      (S.part k).IsOffChain (S.out k) l ∧ (S.part k).IsOffChain (S.out k) z ∧
      (S.part k).Sector ((S.part k).boundaryMate l) z ∧ (S.part k).boundaryMate l ≠ z := by
  obtain ⟨y, z, h⟩ := S.exists_isLiftAt k ha hk
  obtain ⟨y', z', h'⟩ := S.exists_isLiftAt k (S.plateCell_step k ha).2
    (by rwa [next_apply, (C.plated D).kind_next])
  obtain rfl : y' = z := S.emb_injective k (h'.1.symm.trans h.2.1)
  obtain ⟨-, -, hy, hr, hc⟩ := id h
  rcases hc with ⟨he, -, hs⟩ | ⟨A, B, hAB, rfl, e, hs⟩
  · refine ⟨y, y', ?_, h'.isStart, hy, h'.2.2.1, hs, fun e => h'.2.2.1.2 (e ▸ he.2)⟩
    rw [h.isStart.platePath_eq, S.lineFrom_singleton (.inr he)]
    rfl
  · have hBA := HasPlateShape.isPlateLine_symm hAB
    obtain ⟨-, -, hBo, -⟩ := (S.shape k).seg_spec _ _ hBA
    refine ⟨(S.part k).boundaryMate (S.seg k B A), y', ?_, h'.isStart, hBo, h'.2.2.1,
      by rwa [boundaryMate_boundaryMate], fun e' => hAB.1 ?_⟩
    · rw [h.isStart.platePath_eq, (S.shape k).getLast?_lineFrom_seg hAB]
    rw [boundaryMate_boundaryMate] at e'
    have hr' := h'.2.2.2.1
    obtain ⟨-, ⟨-, hfA⟩, -⟩ := (S.shape k).seg_spec _ _ hAB
    obtain ⟨-, ⟨-, hfB⟩, -⟩ := (S.shape k).seg_spec _ _ hBA
    rw [← e', hfB] at hr'
    rw [hfA] at hr
    exact S.eq_of_sameRegion_faceDart k hAB.2.2.1 hAB.2.2.2
      ((hr.trans ⟨1, by rw [zpow_one]⟩).trans hr'.symm)


end CollapseSetting

end NormalSurfaces.Knottedness.PatternedComplex
