/-
Derived subdivision by starrings.
-/
import Canon.Lemmas.SpineCalculus.Moves.Starring
import Mathlib.Logic.Relation

/-!
# Derived subdivision by starrings

Starring a triangulation at the centres of its tetrahedra, then of its faces, then of its edges,
gives its derived subdivision. The intermediate stages are described by the pieces they consist
of, so no order of the cells of one dimension is needed and no gluing is written down.

## Main definitions

* `SpineCalculus.levelPoint`: a chamber of the derived subdivision above a dimension.
* `SpineCalculus.LinkedTriangulation.IsStage`: the cells above a dimension, and some in it, are
  starred.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_flagStarred`: the derived subdivision by starrings.
-/

noncomputable section

open TuraevViro Finset

namespace SpineCalculus

/-- The centre of the face on the first `d + 1` labels. -/
def centrePoint (d : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨fun j => if j ≤ d then 1 / ((d : ℝ) + 1) else 0,
    fun j => by dsimp only; split_ifs <;> positivity,
    by fin_cases d <;> simp [Fin.sum_univ_four] <;> norm_num⟩

/-- The coordinates of a centre. -/
theorem centrePoint_apply (d j : Fin 4) :
    (centrePoint d : Fin 4 → ℝ) j = if j ≤ d then 1 / ((d : ℝ) + 1) else 0 :=
  rfl

/-- The point with weights `x` at the first `d + 1` corners and at the centres of the faces on
the first labels of every larger number. -/
def levelPoint (d : Fin 4) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun j => (if j ≤ d then (x : Fin 4 → ℝ) j else 0) +
      ∑ i, if d < i ∧ j ≤ i then (x : Fin 4 → ℝ) i / ((i : ℝ) + 1) else 0,
    fun j => add_nonneg (by split_ifs; exacts [x.2.1 j, le_rfl]) (sum_nonneg fun i _ => by
      split_ifs; exacts [div_nonneg (x.2.1 i) (by positivity), le_rfl]),
    by
      have h := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_four] at h
      fin_cases d <;> simp [Fin.sum_univ_four] <;> linarith⟩

/-- The coordinates of a chamber point. -/
theorem levelPoint_apply (d : Fin 4) (x : stdSimplex ℝ (Fin 4)) (j : Fin 4) :
    (levelPoint d x : Fin 4 → ℝ) j = (if j ≤ d then (x : Fin 4 → ℝ) j else 0) +
      ∑ i, if d < i ∧ j ≤ i then (x : Fin 4 → ℝ) i / ((i : ℝ) + 1) else 0 :=
  rfl

/-- Above the top dimension nothing is starred. -/
theorem levelPoint_three (x : stdSimplex ℝ (Fin 4)) : levelPoint 3 x = x := by
  refine Subtype.ext (funext fun j => ?_)
  change (levelPoint 3 x : Fin 4 → ℝ) j = (x : Fin 4 → ℝ) j
  fin_cases j <;> simp [levelPoint_apply, Fin.sum_univ_four]

/-- The chamber coordinates determine the weights. -/
theorem levelPoint_injective (d : Fin 4) : Function.Injective (levelPoint d) := by
  intro x y h
  have h' := fun j => congrArg (fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) j) h
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  refine Subtype.ext (funext fun j => ?_)
  change (x : Fin 4 → ℝ) j = (y : Fin 4 → ℝ) j
  fin_cases d <;> simp [levelPoint_apply, Fin.sum_univ_four] at h0 h1 h2 h3 <;>
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The centre of the unstarred face is its own point. -/
theorem levelPoint_centrePoint (d : Fin 4) : levelPoint d (centrePoint d) = centrePoint d := by
  refine Subtype.ext (funext fun j => ?_)
  change (levelPoint d (centrePoint d) : Fin 4 → ℝ) j = (centrePoint d : Fin 4 → ℝ) j
  fin_cases d <;> fin_cases j <;> simp [levelPoint_apply, centrePoint_apply, Fin.sum_univ_four]

/-- A point of a chamber with the coordinates of the centre of a larger face, in some order, is
that centre. -/
theorem levelPoint_eq_centrePoint {d e : Fin 4} (hde : e ≤ d) {x : stdSimplex ℝ (Fin 4)}
    {σ : Equiv.Perm (Fin 4)} (h : levelPoint e x = renamePoint σ (centrePoint d)) :
    levelPoint e x = centrePoint d := by
  classical
  have hv : ∀ j, (levelPoint e x : Fin 4 → ℝ) j =
      if σ.symm j ≤ d then 1 / ((d : ℝ) + 1) else 0 := fun j =>
    congrArg (fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) j) h
  have hpre : ∀ j k, d < j → k ≤ j → σ.symm j ≤ d → σ.symm k ≤ d := by
    intro j k hj hk hjd
    by_contra hkd
    have hje := hv j
    have hke := hv k
    rw [if_pos hjd, levelPoint_apply, if_neg (not_le.2 (hde.trans_lt hj)), zero_add] at hje
    rw [if_neg hkd, levelPoint_apply] at hke
    have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    have hle : ∑ i, (if e < i ∧ j ≤ i then (x : Fin 4 → ℝ) i / ((i : ℝ) + 1) else 0) ≤
        ∑ i, (if e < i ∧ k ≤ i then (x : Fin 4 → ℝ) i / ((i : ℝ) + 1) else 0) :=
      sum_le_sum fun i _ => by
        have : (0 : ℝ) ≤ (x : Fin 4 → ℝ) i / ((i : ℝ) + 1) := div_nonneg (x.2.1 i) (by positivity)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, hk.trans h1.2⟩ h2
        · exact this
        · exact le_rfl
    have hx : (0 : ℝ) ≤ if k ≤ e then (x : Fin 4 → ℝ) k else 0 := by
      split_ifs
      exacts [x.2.1 k, le_rfl]
    linarith
  have hmem : ∀ j, σ.symm j ≤ d ↔ j ≤ d := by
    have hcard : #(univ.filter fun k => σ.symm k ≤ d) = #(univ.filter fun k => k ≤ d) :=
      card_equiv σ.symm fun k => by simp
    have hsub : univ.filter (fun j => σ.symm j ≤ d) ⊆ univ.filter (fun j => j ≤ d) := by
      intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, not_lt.1 fun hlt => ?_⟩
      have : insert j (univ.filter fun k => k ≤ d) ⊆ univ.filter (fun k => σ.symm k ≤ d) := by
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · exact mem_filter.2 hj
        · exact mem_filter.2 ⟨mem_univ _, hpre j k hlt ((mem_filter.1 hk).2.trans hlt.le) hj.2⟩
      have hc := card_le_card this
      rw [card_insert_of_notMem (by simp [hlt]), hcard] at hc
      omega
    have heq := eq_of_subset_of_card_le hsub hcard.ge
    exact fun j => by simpa using Finset.ext_iff.1 heq j
  refine Subtype.ext (funext fun j => ?_)
  change (levelPoint e x : Fin 4 → ℝ) j = (centrePoint d : Fin 4 → ℝ) j
  rw [hv, centrePoint_apply]
  simp only [hmem]

/-- The coordinates of a renamed point. -/
theorem renamePoint_apply (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    (renamePoint π x : Fin 4 → ℝ) a = (x : Fin 4 → ℝ) (π.symm a) :=
  rfl

/-- Renaming commutes with cones from a point. -/
theorem renamePoint_centreSubst (ρ : Equiv.Perm (Fin 4)) (i : Fin 4)
    (y x : stdSimplex ℝ (Fin 4)) :
    renamePoint ρ (centreSubst i y x) = centreSubst (ρ i) (renamePoint ρ y) (renamePoint ρ x) := by
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨c, rfl⟩ := ρ.surjective c
  change (centreSubst i y x : Fin 4 → ℝ) (ρ.symm (ρ c)) =
    (centreSubst (ρ i) (renamePoint ρ y) (renamePoint ρ x) : Fin 4 → ℝ) (ρ c)
  simp [centreSubst_apply, renamePoint_apply]

/-- A cone from the centre of an unstarred face is a chamber one dimension lower. -/
theorem levelPoint_centreSubst (e : Fin 3) {i : Fin 4} (hi : i ≤ e.succ)
    (x : stdSimplex ℝ (Fin 4)) :
    levelPoint e.succ (centreSubst i (centrePoint e.succ) x) =
      renamePoint (Equiv.swap i e.succ) (levelPoint e.castSucc
        (renamePoint (Equiv.swap i e.succ) x)) := by
  refine Subtype.ext (funext fun j => ?_)
  change (levelPoint e.succ (centreSubst i (centrePoint e.succ) x) : Fin 4 → ℝ) j =
    (levelPoint e.castSucc (renamePoint (Equiv.swap i e.succ) x) : Fin 4 → ℝ)
      ((Equiv.swap i e.succ).symm j)
  fin_cases e <;> fin_cases i <;> simp_all <;> fin_cases j <;>
    simp [levelPoint_apply, centrePoint_apply, centreSubst_apply, renamePoint_apply,
      Fin.sum_univ_four, Equiv.swap_apply_def] <;> ring

variable {M : Type*} [TopologicalSpace M]

namespace LinkedTriangulation

variable (X : LinkedTriangulation M)

/-- The chamber of `t` above the dimension `d` along the order `π` of the labels. -/
def stagePiece (t : X.tri.Tet) (π : Equiv.Perm (Fin 4)) (d : Fin 4) :
    stdSimplex ℝ (Fin 4) → M :=
  fun x => tetMap X.quasiRegular t (renamePoint π (levelPoint d x))

/-- The centre of the face of `t` on the first `d + 1` labels of the order `π`. -/
def cellCentre (t : X.tri.Tet) (π : Equiv.Perm (Fin 4)) (d : Fin 4) : M :=
  tetMap X.quasiRegular t (renamePoint π (centrePoint d))

/-- The linked triangulation `Y` is `X` starred at the centres of all cells of dimension above
`e + 1` and at those points of `A` that are centres of cells of dimension `e + 1`. -/
def IsStage (e : Fin 3) (A : Set M) (Y : LinkedTriangulation M) : Prop :=
  Y.carrier = X.carrier ∧ ∀ z, ∃ t π,
    (X.cellCentre t π e.succ ∉ A ∧ Y.IsPiece z (X.stagePiece t π e.succ)) ∨
      (X.cellCentre t π e.succ ∈ A ∧ Y.IsPiece z (X.stagePiece t π e.castSucc))

variable {X} {e : Fin 3} {A : Set M} {Y : LinkedTriangulation M}

/-- A new centre in a stage is in unstarred chambers only, at their centre. -/
theorem IsStage.eq_centrePoint {t₀ : X.tri.Tet} {π₀ : Equiv.Perm (Fin 4)}
    (hp : X.cellCentre t₀ π₀ e.succ ∉ A) {t : X.tri.Tet} {π : Equiv.Perm (Fin 4)} {d : Fin 4}
    {w : stdSimplex ℝ (Fin 4)}
    (hd : d = e.succ ∨ d = e.castSucc ∧ X.cellCentre t π e.succ ∈ A)
    (hw : X.stagePiece t π d w = X.cellCentre t₀ π₀ e.succ) :
    d = e.succ ∧ w = centrePoint e.succ ∧ X.cellCentre t π e.succ = X.cellCentre t₀ π₀ e.succ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_tetMap_eq X.quasiRegular hw.symm
  have hde : d ≤ e.succ := by
    rcases hd with rfl | ⟨rfl, -⟩
    exacts [le_rfl, (Fin.castSucc_lt_succ).le]
  have hlevel : levelPoint d w = centrePoint e.succ := by
    refine levelPoint_eq_centrePoint hde (σ := π⁻¹ * (σ * π₀)) ?_
    rw [← renamePoint_renamePoint, ← renamePoint_renamePoint, ← hσ, renamePoint_renamePoint,
      inv_mul_cancel, renamePoint_one]
  have heq : X.cellCentre t π e.succ = X.cellCentre t₀ π₀ e.succ := by
    rw [← hw, stagePiece, hlevel]
    rfl
  rcases hd with rfl | ⟨rfl, hA⟩
  · exact ⟨rfl, levelPoint_injective _ (hlevel.trans (levelPoint_centrePoint _).symm), heq⟩
  · exact absurd (heq ▸ hA) hp

/-- Starring a stage at a new centre gives the next stage. -/
theorem IsStage.insert (hY : X.IsStage e A Y) {t₀ : X.tri.Tet} {π₀ : Equiv.Perm (Fin 4)}
    (hp : X.cellCentre t₀ π₀ e.succ ∉ A) {Y' : LinkedTriangulation M}
    (hs : Y.IsStarring (X.cellCentre t₀ π₀ e.succ) Y') :
    X.IsStage e (insert (X.cellCentre t₀ π₀ e.succ) A) Y' := by
  refine ⟨hs.1.trans hY.1, fun z' => ?_⟩
  obtain ⟨φ, ⟨u, hu⟩, τ, hτ⟩ := hs.2 z'
  obtain ⟨t, π, hpiece⟩ := hY.2 u
  rcases hu with ⟨rfl, hu⟩ | ⟨y, i, hy, hi, rfl⟩
  · refine ⟨t, π, hpiece.imp ?_ ?_⟩
    · rintro ⟨hA, ρ, hρ⟩
      refine ⟨fun h => h.elim (fun he => hu (renamePoint ρ⁻¹ (centrePoint e.succ)) ?_) hA,
        ρ * τ, fun x => by rw [hτ, hρ, renamePoint_renamePoint]⟩
      rw [hρ, renamePoint_renamePoint, mul_inv_cancel, renamePoint_one, stagePiece,
        levelPoint_centrePoint]
      exact he
    · rintro ⟨hA, ρ, hρ⟩
      exact ⟨Or.inr hA, ρ * τ, fun x => by rw [hτ, hρ, renamePoint_renamePoint]⟩
  · rcases hpiece with ⟨-, ρ, hρ⟩ | ⟨hA, ρ, hρ⟩
    · obtain ⟨-, hw, heq⟩ :=
        IsStage.eq_centrePoint hp (Or.inl rfl) ((hρ y).symm.trans hy)
      have hile : ρ i ≤ e.succ := by
        by_contra hlt
        apply hi
        have := congrArg (fun v : stdSimplex ℝ (Fin 4) => (v : Fin 4 → ℝ) (ρ i)) hw
        simpa [renamePoint_apply, centrePoint_apply, hlt] using this
      refine ⟨t, π * Equiv.swap (ρ i) e.succ, Or.inr ⟨Or.inl ?_,
        Equiv.swap (ρ i) e.succ * (ρ * τ), fun x => ?_⟩⟩
      · rw [← heq, cellCentre, cellCentre, ← renamePoint_renamePoint]
        refine congrArg (fun v => tetMap X.quasiRegular t (renamePoint π v))
          (Subtype.ext (funext fun j => ?_))
        change (centrePoint e.succ : Fin 4 → ℝ) ((Equiv.swap (ρ i) e.succ).symm j) =
          (centrePoint e.succ : Fin 4 → ℝ) j
        rw [centrePoint_apply, centrePoint_apply, Equiv.symm_swap]
        rcases eq_or_ne j (ρ i) with rfl | h1
        · simp [hile]
        rcases eq_or_ne j e.succ with rfl | h2
        · simp [hile]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [hτ, Function.comp_apply, hρ, renamePoint_centreSubst, hw, stagePiece,
          levelPoint_centreSubst e hile, stagePiece, renamePoint_renamePoint,
          renamePoint_renamePoint, renamePoint_renamePoint]
        rfl
    · obtain ⟨he, -⟩ := IsStage.eq_centrePoint hp (Or.inr ⟨rfl, hA⟩) ((hρ y).symm.trans hy)
      exact absurd he (Fin.castSucc_lt_succ).ne

variable {r : LinkedTriangulation M → LinkedTriangulation M → Prop}

/-- If starrings of stages at new centres are steps, every stage leads to one with all cells of
its dimension starred. -/
theorem exists_stage_range (hstar : ∀ (B : Set M) (Z : LinkedTriangulation M) t π,
    X.IsStage e B Z → X.cellCentre t π e.succ ∉ B →
      ∃ Z', Relation.EqvGen r Z Z' ∧ Z.IsStarring (X.cellCentre t π e.succ) Z')
    (hY : X.IsStage e ∅ Y) : ∃ Y', Relation.EqvGen r Y Y' ∧
      X.IsStage e (Set.range fun q : X.tri.Tet × Equiv.Perm (Fin 4) =>
        X.cellCentre q.1 q.2 e.succ) Y' := by
  classical
  suffices h : ∀ S : Finset (X.tri.Tet × Equiv.Perm (Fin 4)), ∃ Y', Relation.EqvGen r Y Y' ∧
      X.IsStage e ((fun q : X.tri.Tet × Equiv.Perm (Fin 4) =>
        X.cellCentre q.1 q.2 e.succ) '' S) Y' by
    simpa using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Y, .refl _, by simpa using hY⟩
  | insert q S _ ih =>
    obtain ⟨Y', h, hY'⟩ := ih
    rw [coe_insert, Set.image_insert_eq]
    by_cases hp : X.cellCentre q.1 q.2 e.succ ∈ (fun q : X.tri.Tet × Equiv.Perm (Fin 4) =>
        X.cellCentre q.1 q.2 e.succ) '' S
    · exact ⟨Y', h, by rwa [Set.insert_eq_of_mem hp]⟩
    · obtain ⟨Y'', h', hs⟩ := hstar _ Y' _ _ hY' hp
      exact ⟨Y'', h.trans _ _ _ h', hY'.insert hp hs⟩

/-- **If starrings of stages at new centres are steps, steps lead to the derived subdivision**,
with the same link. -/
theorem exists_flagStarred (X : LinkedTriangulation M)
    (hstar : ∀ (e : Fin 3) (B : Set M) (Z : LinkedTriangulation M) t π,
      X.IsStage e B Z → X.cellCentre t π e.succ ∉ B →
        ∃ Z', Relation.EqvGen r Z Z' ∧ Z.IsStarring (X.cellCentre t π e.succ) Z') :
    ∃ Y, Relation.EqvGen r X Y ∧ Y.carrier = X.carrier ∧
      ∀ z, ∃ t π, Y.IsPiece z (X.stagePiece t π 0) := by
  have next' : ∀ (e : Fin 3) {Y : LinkedTriangulation M},
      (X.IsStage e (Set.range fun q : X.tri.Tet × Equiv.Perm (Fin 4) =>
        X.cellCentre q.1 q.2 e.succ) Y) → ∀ z, ∃ t π, Y.IsPiece z (X.stagePiece t π e.castSucc) :=
    fun e Y h z => by
      obtain ⟨t, π, ⟨hn, -⟩ | ⟨-, hz⟩⟩ := h.2 z
      · exact absurd ⟨(t, π), rfl⟩ hn
      · exact ⟨t, π, hz⟩
  have h3 : X.IsStage 2 ∅ X := ⟨rfl, fun z => ⟨z, 1, Or.inl ⟨id, 1, fun x => by
    simp only [stagePiece, renamePoint_one]
    exact congrArg _ (levelPoint_three x).symm⟩⟩⟩
  obtain ⟨Y₂, r₂, h₂⟩ := exists_stage_range (hstar 2) h3
  have h2 : X.IsStage 1 ∅ Y₂ := ⟨h₂.1, fun z =>
    let ⟨t, π, h⟩ := next' 2 h₂ z
    ⟨t, π, Or.inl ⟨id, h⟩⟩⟩
  obtain ⟨Y₁, r₁, h₁⟩ := exists_stage_range (hstar 1) h2
  have h1 : X.IsStage 0 ∅ Y₁ := ⟨h₁.1, fun z =>
    let ⟨t, π, h⟩ := next' 1 h₁ z
    ⟨t, π, Or.inl ⟨id, h⟩⟩⟩
  obtain ⟨Y₀, r₀, h₀⟩ := exists_stage_range (hstar 0) h1
  exact ⟨Y₀, (r₂.trans _ _ _ r₁).trans _ _ _ r₀, h₀.1, next' 0 h₀⟩

end LinkedTriangulation

end SpineCalculus

end
