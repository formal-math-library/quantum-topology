/-
Starring the stages of derived subdivision at their centres.
-/
import Canon.Lemmas.SpineCalculus.Moves.EdgeStar.Weights
import Canon.Lemmas.SpineCalculus.Moves.StarFace

/-!
# Starring stages of derived subdivision

A new centre of a stage is the barycentre of a tetrahedron, the centre of a face or the middle of
an edge. In the last case the tetrahedra around the edge are chambers; the centres of the face and
of the tetrahedron tell a chamber, so the ring has at least three tetrahedra with different third
vertices. So, when isotopies, flips and starrings of such edges are steps, the centre can be
starred by steps.

## Main results

* `SpineCalculus.LinkedTriangulation.IsStage.three_le_ringLength`,
  `SpineCalculus.LinkedTriangulation.IsStage.injOn_ring`: the ring of a middle of an edge.
* `SpineCalculus.LinkedTriangulation.IsStage.exists_isStarring`: a new centre is starred by steps.
-/

noncomputable section

open Finset TuraevViro SpineCalculus.Flip SpineCalculus.EdgeStar

namespace SpineCalculus

/-- The centre of a face is no renamed centre of a face of another dimension. -/
theorem eq_of_renamePoint_centrePoint {k l : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : renamePoint σ (centrePoint k) = centrePoint l) : k = l := by
  have h0 := congrArg (fun v : stdSimplex ℝ (Fin 4) => (v : Fin 4 → ℝ) (σ 0)) h
  simp only [renamePoint_apply, Equiv.symm_apply_apply, centrePoint_apply,
    show (0 : Fin 4) ≤ k from Fin.zero_le k, if_true] at h0
  split_ifs at h0
  · refine Fin.ext ?_
    rw [one_div, one_div, inv_inj, add_left_inj] at h0
    exact_mod_cast h0
  · exact absurd h0 (by positivity)

/-- A renaming that fixes a centre keeps the first labels. -/
theorem symm_le_iff_of_renamePoint_centrePoint {d : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : renamePoint σ (centrePoint d) = centrePoint d) (a : Fin 4) : σ.symm a ≤ d ↔ a ≤ d := by
  have ha := congrArg (fun v : stdSimplex ℝ (Fin 4) => (v : Fin 4 → ℝ) a) h
  simp only [renamePoint_apply, centrePoint_apply] at ha
  have hd : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  split_ifs at ha with h1 h2 h2
  · exact iff_of_true h1 h2
  · exact absurd ha hd.ne'
  · exact absurd ha.symm hd.ne'
  · exact iff_of_false h1 h2

/-- The point of a chamber at the middle of an edge that weighs the ends and a third centre
equally. -/
theorem levelPoint_one_facePoint {k l : Fin 4} (hk : 2 ≤ k) (hl : 2 ≤ l) (h : k ≠ l) (a : Fin 4) :
    (levelPoint 1 (facePoint l) : Fin 4 → ℝ) a =
      2 / 3 * (centrePoint 1 : Fin 4 → ℝ) a + 1 / 3 * (centrePoint k : Fin 4 → ℝ) a := by
  fin_cases k <;> fin_cases l <;> simp at hk hl h ⊢ <;> fin_cases a <;>
    simp [levelPoint_apply, centrePoint_apply, facePoint_apply, Fin.sum_univ_four] <;> norm_num

/-- The middle of a chamber at the middle of an edge, by the three centres. -/
theorem levelPoint_one_barycenter (a : Fin 4) :
    (levelPoint 1 stdSimplex.barycenter : Fin 4 → ℝ) a = 1 / 2 * (centrePoint 1 : Fin 4 → ℝ) a +
      1 / 4 * (centrePoint 2 : Fin 4 → ℝ) a + 1 / 4 * (centrePoint 3 : Fin 4 → ℝ) a := by
  fin_cases a <;>
    simp [levelPoint_apply, centrePoint_apply, Fin.sum_univ_four,
      barycenter_four] <;> norm_num

/-- The vertices of a chamber above the edges are the centres. -/
theorem levelPoint_one_single {k : Fin 4} (hk : 2 ≤ k) :
    levelPoint 1 ⟨_, single_mem_stdSimplex ℝ k⟩ = centrePoint k := by
  refine Subtype.ext (funext fun a => ?_)
  change (levelPoint 1 _ : Fin 4 → ℝ) a = (centrePoint k : Fin 4 → ℝ) a
  fin_cases k <;> simp at hk <;> fin_cases a <;>
    simp [levelPoint_apply, centrePoint_apply, Fin.sum_univ_four]

namespace LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M} {B : Set M}
  {Z : LinkedTriangulation M} {t₀ : X.tri.Tet} {π₀ : Equiv.Perm (Fin 4)}

/-- Chambers at one middle of an edge with a common third centre agree on their triangle. -/
theorem cellCentre_congr {t t' : X.tri.Tet} {π π' : Equiv.Perm (Fin 4)} {k k' : Fin 4}
    (hk : 1 ≤ k) (h₁ : X.cellCentre t π 1 = X.cellCentre t' π' 1)
    (h : X.cellCentre t π k = X.cellCentre t' π' k') :
    k = k' ∧ ∀ w : stdSimplex ℝ (Fin 4), (∀ σ : Equiv.Perm (Fin 4),
        renamePoint σ (centrePoint 1) = centrePoint 1 →
          renamePoint σ (centrePoint k) = centrePoint k → renamePoint σ w = w) →
      (∀ a, k < a → (w : Fin 4 → ℝ) a = 0) →
        tetMap X.quasiRegular t (renamePoint π w) =
          tetMap X.quasiRegular t' (renamePoint π' w) := by
  obtain ⟨σ, hσ, hagree⟩ := exists_face_of_tetMap_eq X.quasiRegular h
  have hfix : renamePoint (π'⁻¹ * (σ * π)) (centrePoint k) = centrePoint k' := by
    rw [← renamePoint_renamePoint, ← renamePoint_renamePoint, ← hσ, renamePoint_renamePoint,
      inv_mul_cancel, renamePoint_one]
  obtain rfl := eq_of_renamePoint_centrePoint hfix
  have hsupp : ∀ w : stdSimplex ℝ (Fin 4), (∀ a, k < a → (w : Fin 4 → ℝ) a = 0) →
      tetMap X.quasiRegular t (renamePoint π w) =
        tetMap X.quasiRegular t' (renamePoint σ (renamePoint π w)) := by
    intro w hw
    refine hagree _ fun a ha => hw _ ?_
    by_contra hle
    change (centrePoint k : Fin 4 → ℝ) (π.symm a) = 0 at ha
    rw [centrePoint_apply, if_pos (not_lt.1 hle)] at ha
    exact absurd ha (by positivity)
  have h1 : renamePoint (π'⁻¹ * (σ * π)) (centrePoint 1) = centrePoint 1 := by
    have h' := (hsupp (centrePoint 1) fun a ha => ?_).symm.trans h₁
    · rw [← renamePoint_renamePoint, ← renamePoint_renamePoint,
        tetMap_injective X.quasiRegular t' h', renamePoint_renamePoint, inv_mul_cancel,
        renamePoint_one]
    · rw [centrePoint_apply, if_neg (not_le.2 (hk.trans_lt ha))]
  refine ⟨rfl, fun w hw hw0 => (hsupp w hw0).trans ?_⟩
  conv_rhs => rw [← hw _ h1 hfix, renamePoint_renamePoint, mul_inv_cancel_left]
  rw [renamePoint_renamePoint]

/-- The flags around a middle of an edge are chambers. -/
theorem IsStage.exists_chamber (hZ : X.IsStage 0 B Z) (hp : X.cellCentre t₀ π₀ 1 ∉ B)
    {φ : Z.tri.Tet × Equiv.Perm (Fin 4)}
    (hφ : flagPoint Z.quasiRegular φ (centrePoint 1) = X.cellCentre t₀ π₀ 1) (i : ℕ) :
    ∃ t π, ∃ τ : Equiv.Perm (Fin 4), 2 ≤ τ 2 ∧ 2 ≤ τ 3 ∧
      X.cellCentre t π 1 = X.cellCentre t₀ π₀ 1 ∧
      ∀ x, flagPoint Z.quasiRegular (flagAt φ i) x = X.stagePiece t π 1 (renamePoint τ x) := by
  have hc : ∀ i, flagPoint Z.quasiRegular (flagAt φ i) (centrePoint 1) =
      X.cellCentre t₀ π₀ 1 := fun i => by
    induction i with
    | zero => exact hφ
    | succ i ih =>
      have h := flagPoint_flagNext Z.quasiRegular (flagAt φ i) (x := centrePoint 1)
        (by simp [centrePoint_apply])
      rw [← flagAt_succ, show renamePoint (Equiv.swap 2 3) (centrePoint 1) = centrePoint 1 from
        Subtype.ext (funext fun a => by
          change (centrePoint 1 : Fin 4 → ℝ) ((Equiv.swap 2 3).symm a) =
            (centrePoint 1 : Fin 4 → ℝ) a
          fin_cases a <;> simp [centrePoint_apply, Equiv.swap_apply_def])] at h
      exact h.trans ih
  have key : ∀ τ : Equiv.Perm (Fin 4), (∀ a, τ.symm a ≤ 1 ↔ a ≤ 1) → 2 ≤ τ 2 ∧ 2 ≤ τ 3 := by
    decide +kernel
  obtain ⟨t, π, h⟩ := hZ.2 (flagAt φ i).1
  rcases h with ⟨-, ρ, hρ⟩ | ⟨hA, ρ, hρ⟩
  · obtain ⟨-, hw, heq⟩ := IsStage.eq_centrePoint (e := 0) hp (Or.inl rfl)
      ((hρ _).symm.trans (hc i))
    rw [renamePoint_renamePoint] at hw
    obtain ⟨h2, h3⟩ := key (ρ * (flagAt φ i).2) (symm_le_iff_of_renamePoint_centrePoint hw)
    exact ⟨t, π, ρ * (flagAt φ i).2, h2, h3, heq, fun x =>
      (hρ _).trans (by rw [renamePoint_renamePoint]; rfl)⟩
  · obtain ⟨he, -⟩ := IsStage.eq_centrePoint (e := 0) hp (Or.inr ⟨rfl, hA⟩)
      ((hρ _).symm.trans (hc i))
    exact absurd he (by decide)

/-- The third and fourth vertices of a chamber are centres. -/
theorem cornerPoint_eq_cellCentre {ψ : Z.tri.Tet × Equiv.Perm (Fin 4)} {t : X.tri.Tet}
    {π τ : Equiv.Perm (Fin 4)}
    (h : ∀ x, flagPoint Z.quasiRegular ψ x = X.stagePiece t π 1 (renamePoint τ x)) {k : Fin 4}
    (hk : 2 ≤ τ k) : cornerPoint Z.quasiRegular ψ.1 (ψ.2 k) = X.cellCentre t π (τ k) := by
  have h' := h ⟨_, single_mem_stdSimplex ℝ k⟩
  rw [flagPoint, renamePoint_vertex, renamePoint_vertex, stagePiece, levelPoint_one_single hk] at h'
  exact h'

variable (hZ : X.IsStage 0 B Z) (hp : X.cellCentre t₀ π₀ 1 ∉ B)
  {φ : Z.tri.Tet × Equiv.Perm (Fin 4)}
  (hφ : flagPoint Z.quasiRegular φ (centrePoint 1) = X.cellCentre t₀ π₀ 1)

include hZ hp hφ

/-- The third vertices around a middle of an edge are different. -/
theorem IsStage.injOn_ring :
    Set.InjOn (fun i => cornerPoint Z.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
      (Set.Iio (ringLength φ)) := by
  intro i hi j hj hij
  refine Nat.ModEq.eq_of_lt_of_lt ((flagAt_eq_iff φ).1 ?_) hi hj
  obtain ⟨t, π, τ, h2, h3, hc, hx⟩ := hZ.exists_chamber hp hφ i
  obtain ⟨t', π', τ', h2', h3', hc', hx'⟩ := hZ.exists_chamber hp hφ j
  change cornerPoint _ _ _ = cornerPoint _ _ _ at hij
  rw [cornerPoint_eq_cellCentre hx h2, cornerPoint_eq_cellCentre hx' h2'] at hij
  obtain ⟨hk, hagree⟩ := cellCentre_congr (k := τ 2) (le_trans (by decide) h2)
    (hc.trans hc'.symm) hij
  have hface : ∀ (τ : Equiv.Perm (Fin 4)) a, (renamePoint τ (facePoint 3) : Fin 4 → ℝ) a =
      (facePoint (τ 3) : Fin 4 → ℝ) a := fun τ a => by
    simp [renamePoint_apply, facePoint_apply, Equiv.symm_apply_eq]
  have hne : ∀ τ : Equiv.Perm (Fin 4), τ 2 ≠ τ 3 := fun τ => τ.injective.ne (by decide)
  have hmix : levelPoint 1 (renamePoint τ' (facePoint 3)) =
      levelPoint 1 (renamePoint τ (facePoint 3)) := by
    rw [Subtype.ext (funext (hface τ)), Subtype.ext (funext (hface τ'))]
    refine Subtype.ext (funext fun a => ?_)
    change (levelPoint 1 (facePoint (τ' 3)) : Fin 4 → ℝ) a =
      (levelPoint 1 (facePoint (τ 3)) : Fin 4 → ℝ) a
    rw [levelPoint_one_facePoint h2 h3 (hne τ) a, levelPoint_one_facePoint h2' h3' (hne τ') a, hk]
  have hq : flagPoint Z.quasiRegular (flagAt φ i) (facePoint 3) =
      flagPoint Z.quasiRegular (flagAt φ j) (facePoint 3) := by
    rw [hx, hx', stagePiece, stagePiece, hmix, Subtype.ext (funext (hface τ))]
    refine hagree _ (fun σ hσ1 hσk => Subtype.ext (funext fun a => ?_)) fun a ha => ?_
    · change (levelPoint 1 (facePoint (τ 3)) : Fin 4 → ℝ) (σ.symm a) =
        (levelPoint 1 (facePoint (τ 3)) : Fin 4 → ℝ) a
      rw [levelPoint_one_facePoint h2 h3 (hne τ), levelPoint_one_facePoint h2 h3 (hne τ),
        ← renamePoint_apply σ (centrePoint 1), ← renamePoint_apply σ (centrePoint (τ 2)), hσ1, hσk]
    · rw [levelPoint_one_facePoint h2 h3 (hne τ), centrePoint_apply, centrePoint_apply,
        if_neg (not_le.2 ha), if_neg (not_le.2 (lt_trans (lt_of_lt_of_le (by decide) h2) ha))]
      ring
  have hzero : ∀ c, (renamePoint (flagAt φ i).2 (facePoint 3) : Fin 4 → ℝ) c = 0 ↔
      c = (flagAt φ i).2 3 := fun c => by
    rw [renamePoint_apply, facePoint_apply]
    simp [Equiv.symm_apply_eq]
  rcases eq_or_of_tetrahedronMap_eq_of_side Z.tri ((flagAt φ i).1, (flagAt φ i).2 3)
    (x := simplexPoint Z.quasiRegular (flagAt φ i).1 (renamePoint (flagAt φ i).2 (facePoint 3)))
    hzero hq with ⟨h, -⟩ | ⟨h, hcoord⟩
  · exact (flagAt_eq_of_tet_eq φ Z.quasiRegular h).symm
  · exfalso
    obtain ⟨k, hk'⟩ := exists_flagAt_succ φ i
    have hside : ((flagAt φ i).1, (flagAt φ i).2 3) =
        otherSide Z.tri ((flagAt φ k).1, (flagAt φ k).2 2) := by
      rw [← hk', flagAt_succ]
      refine Prod.ext rfl ?_
      simp [flagNext, ← sideGluing_apex]
    have hjk := flagAt_eq_of_tet_eq φ Z.quasiRegular
      (h.trans (by rw [hside, otherSide_otherSide]))
    have h0 : (renamePoint (flagAt φ j).2 (facePoint 3) : Fin 4 → ℝ) ((flagAt φ k).2 2) = 0 := by
      refine (congrFun hcoord _).trans ((hzero _).2 ?_)
      rw [Equiv.symm_apply_eq, sideGluing_apex, hside, otherSide_otherSide]
    rw [hjk, renamePoint_apply, Equiv.symm_apply_apply, facePoint_apply,
      if_neg (show ¬((2 : Fin 4) = 3) by decide)] at h0
    norm_num at h0

/-- At least three tetrahedra run around a middle of an edge. -/
theorem IsStage.three_le_ringLength : 3 ≤ ringLength φ := by
  have hpos := period_pos φ
  by_contra hlt
  have h2 : flagAt φ 2 = flagAt φ 0 := by
    refine (flagAt_eq_iff φ).2 ?_
    obtain h | h : ringLength φ = 1 ∨ ringLength φ = 2 := by omega
    all_goals
      rw [h]
      rfl
  refine otherSide_fst_ne Z.quasiRegular (φ.1, φ.2 2) (Eq.symm ?_)
  show (flagAt φ 0).1 = (flagAt φ 1).1
  obtain ⟨t, π, τ, ha, hb, hc, hx⟩ := hZ.exists_chamber hp hφ 0
  obtain ⟨t', π', τ', ha', hb', hc', hx'⟩ := hZ.exists_chamber hp hφ 1
  have e1 := cornerPoint_flagAt_three Z.quasiRegular φ 0
  have e2 := cornerPoint_flagAt_three Z.quasiRegular φ 1
  unfold ringVertex at e1 e2
  rw [show 1 + 1 = 2 from rfl, h2] at e2
  rw [cornerPoint_eq_cellCentre hx hb, cornerPoint_eq_cellCentre hx' ha'] at e1
  rw [cornerPoint_eq_cellCentre hx' hb', cornerPoint_eq_cellCentre hx ha] at e2
  have hcentre : ∀ k, 2 ≤ k → X.cellCentre t π k = X.cellCentre t' π' k := by
    intro k hk
    obtain ⟨k3, -⟩ := cellCentre_congr (le_trans (by decide) hb) (hc.trans hc'.symm) e1
    obtain ⟨k2, -⟩ := cellCentre_congr (le_trans (by decide) ha) (hc.trans hc'.symm) e2.symm
    have hcase : k = τ 2 ∨ k = τ 3 := by
      have := τ.injective.ne (show (2 : Fin 4) ≠ 3 by decide)
      revert this ha hb hk
      generalize τ 2 = u
      generalize τ 3 = v
      intros
      omega
    rcases hcase with rfl | rfl
    · rw [← e2, ← k2]
    · rw [e1, ← k3]
  obtain ⟨rfl, h3⟩ := eq_of_tetMap_eq_of_forall_ne_zero X.quasiRegular (fun a => by
    change (centrePoint 3 : Fin 4 → ℝ) (π.symm a) ≠ 0
    rw [centrePoint_apply, if_pos (show _ ≤ (3 : Fin 4) from Fin.le_last _)]
    positivity) (hcentre 3 (by decide))
  have h12 := tetMap_injective X.quasiRegular t (hc.trans hc'.symm)
  have h22 := tetMap_injective X.quasiRegular t (hcentre 2 le_rfl)
  have hmid : ∀ τ : Equiv.Perm (Fin 4), renamePoint τ stdSimplex.barycenter =
      stdSimplex.barycenter := fun _ => rfl
  refine (eq_of_tetMap_eq_of_forall_ne_zero Z.quasiRegular
    (renamePoint_barycenter_ne_zero (flagAt φ 0).2) ((hx stdSimplex.barycenter).trans
      (Eq.trans ?_ (hx' stdSimplex.barycenter).symm))).1
  rw [hmid, hmid]
  refine congrArg (tetMap X.quasiRegular t) (Subtype.ext (funext fun a => ?_))
  change (levelPoint 1 stdSimplex.barycenter : Fin 4 → ℝ) (π.symm a) =
    (levelPoint 1 stdSimplex.barycenter : Fin 4 → ℝ) (π'.symm a)
  rw [levelPoint_one_barycenter, levelPoint_one_barycenter, ← renamePoint_apply π,
    ← renamePoint_apply π, ← renamePoint_apply π, h12, h22, h3]
  rfl

omit hZ hp hφ

variable [T2Space M] {r : LinkedTriangulation M → LinkedTriangulation M → Prop}

/-- **A new centre of a stage is starred by steps**, when isotopies, flips adding a vertex, 2–3
flips and starrings of edges with embedded rings are steps. -/
theorem IsStage.exists_isStarring
    (hiso : ∀ A C : LinkedTriangulation M, A.IsIsotopicTo C → r A C)
    (hadd : ∀ (A : LinkedTriangulation M) {P : Finset (Fin 5)} (s : A.FlipSite P) (ord),
      P.card = 1 → r A (s.flip ord))
    (hflip : ∀ (A : LinkedTriangulation M) (s : A.FlipSite poles) (ord), r A (s.flip ord))
    (hedge : ∀ (A : LinkedTriangulation M) (φ : A.tri.Tet × Equiv.Perm (Fin 4))
      (y : stdSimplex ℝ (Fin 4)), y.1 2 = 0 → y.1 3 = 0 → 0 < y.1 0 → 0 < y.1 1 →
      3 ≤ ringLength φ →
      Set.InjOn (fun i => cornerPoint A.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
        (Set.Iio (ringLength φ)) →
      ∃ Y, Relation.EqvGen r A Y ∧ A.IsStarring (flagPoint A.quasiRegular φ y) Y)
    {e : Fin 3} {C : Set M} {W : LinkedTriangulation M} {t : X.tri.Tet} {π : Equiv.Perm (Fin 4)}
    (hW : X.IsStage e C W) (hq : X.cellCentre t π e.succ ∉ C) :
    ∃ W', Relation.EqvGen r W W' ∧ W.IsStarring (X.cellCentre t π e.succ) W' := by
  obtain ⟨z, y, hy⟩ := exists_tetMap_eq W.quasiRegular (X.cellCentre t π e.succ)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin 4), renamePoint ρ (centrePoint e.succ) = y := by
    obtain ⟨u, σ, ⟨-, ρ, hρ⟩ | ⟨hA, ρ, hρ⟩⟩ := hW.2 z
    · obtain ⟨-, hw, -⟩ := IsStage.eq_centrePoint hq (Or.inl rfl) ((hρ y).symm.trans hy)
      exact ⟨ρ⁻¹, by rw [← hw, renamePoint_renamePoint, inv_mul_cancel, renamePoint_one]⟩
    · obtain ⟨he, -⟩ := IsStage.eq_centrePoint hq (Or.inr ⟨rfl, hA⟩) ((hρ y).symm.trans hy)
      exact absurd he (Fin.castSucc_lt_succ).ne
  subst hρ
  rw [← hy]
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by fin_cases e <;> simp
  · have hc : ∀ k : Fin 4, (centrePoint 1).1 k = if k ≤ 1 then 1 / (((1 : Fin 4) : ℝ) + 1) else 0 :=
      centrePoint_apply 1
    exact hedge W (z, ρ) (centrePoint 1) ((hc 2).trans (if_neg (by decide)))
      ((hc 3).trans (if_neg (by decide))) (by rw [hc, if_pos (by decide)]; positivity)
      (by rw [hc, if_pos (by decide)]; positivity)
      (IsStage.three_le_ringLength hW hq (φ := (z, ρ)) hy)
      (IsStage.injOn_ring hW hq (φ := (z, ρ)) hy)
  · have hface : renamePoint ρ (centrePoint 2) = facePoint (ρ 3) := by
      refine Subtype.ext (funext fun c => ?_)
      obtain ⟨c, rfl⟩ := ρ.surjective c
      change (centrePoint 2 : Fin 4 → ℝ) (ρ.symm (ρ c)) = (facePoint (ρ 3) : Fin 4 → ℝ) (ρ c)
      rw [Equiv.symm_apply_apply, facePoint_apply, centrePoint_apply]
      fin_cases c <;> simp <;> norm_num
    show ∃ W', _ ∧ W.IsStarring (tetMap W.quasiRegular z (renamePoint ρ (centrePoint 2))) W'
    rw [hface]
    exact W.exists_isStarring_facePoint (z, ρ 3) hiso hadd hflip
  · have hmid : renamePoint ρ (centrePoint 3) = stdSimplex.barycenter :=
      Subtype.ext (funext fun c => by
        refine Eq.trans ?_ (barycenter_four c).symm
        change (centrePoint 3 : Fin 4 → ℝ) (ρ.symm c) = 1 / 4
        rw [centrePoint_apply, if_pos (show _ ≤ (3 : Fin 4) from Fin.le_last _)]
        norm_num)
    show ∃ W', _ ∧ W.IsStarring (tetMap W.quasiRegular z (renamePoint ρ (centrePoint 3))) W'
    rw [hmid]
    exact ⟨W.coneFlip z, .rel _ _ (hadd W (W.centreSite z 1) _ rfl), W.isStarring_coneFlip z⟩

end LinkedTriangulation

end SpineCalculus

end
