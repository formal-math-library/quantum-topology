import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MoveEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RestingCrossings
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Numbering
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Side
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TriangleData
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent

/-!
# A triple point of a fine surface as a third Reidemeister move

A moving link with a triple point over the centre of a small disc, resting outside the disc, makes
a third Reidemeister move over the disc. So the time of a triple point of the slices of a fine
surface has an event move.

## Main definitions

* `CurveFamily.tripleParity`, `CurveFamily.IsNearParam`.

## Main results

* `CurveFamily.IsTripleAt.exists_three`, `CurveFamily.IsTripleAt.exists_isDrawnOver`;
* `LinkCobordism.IsFine.hasEventMove_of_isTripleAt`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

open LinkHomology

/-- Any three different elements can be numbered last, in their order. -/
private theorem exists_numbering {C : Type*} [Fintype C] [DecidableEq C] {t : Fin 3 → C}
    (ht : Injective t) :
    ∃ (n : ℕ) (h3 : 3 ≤ n) (e : Fin n ≃ C), ∀ k, e (lastThreeCrossing h3 k) = t k := by
  let rest : {d : C // d ∉ Set.range t} ≃ Fin (Fintype.card {d : C // d ∉ Set.range t}) :=
    Fintype.equivFin _
  refine ⟨_ + 3, Nat.le_add_left 3 _, (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans
    ((Equiv.sumCongr (Equiv.ofInjective t ht) rest.symm).trans
      (Equiv.sumCompl fun d => d ∈ Set.range t)), fun k => ?_⟩
  have hk : lastThreeCrossing (Nat.le_add_left 3 (Fintype.card {d : C // d ∉ Set.range t})) k =
      Fin.natAdd _ k := Fin.ext (by simp [lastThreeCrossing])
  simp [hk]

namespace CurveFamily

/-- The product of the signs of the crossings of the branches `a`, `b`, `c` from top to bottom: it
decides whether the top or the bottom branch slides in a third move with the kept corner smoothed
as the move asks. -/
def tripleParity (F : CurveFamily) (τ : ℝ) (a b c : Fin F.numComponents × ℝ) : Bool :=
  (decide (0 < F.cross τ a b) == decide (0 < F.cross τ a c)) == decide (0 < F.cross τ b c)

/-- Up to whole turns the parameter `z` is within `ρ` of `p`. -/
def IsNearParam {n : ℕ} (ρ : ℝ) (z p : Fin n × ℝ) : Prop :=
  ∃ u, |u - p.2| ≤ ρ ∧ SameParam z (p.1, u)

variable {F : CurveFamily} {τ₀ : ℝ} {a b c : Fin F.numComponents × ℝ}

private theorem isNearParam_of_sameParam {ρ : ℝ} {z p w w₀ : Fin F.numComponents × ℝ}
    (hz : SameParam z w) (hp : SameParam p w₀) (hw : w.1 = w₀.1) (hρ : |w.2 - w₀.2| ≤ ρ) :
    IsNearParam ρ z p := by
  obtain ⟨hp₁, j, hj⟩ := hp
  refine ⟨w.2 - j, by rwa [show w.2 - j - p.2 = w.2 - w₀.2 by linarith], hz.trans ?_⟩
  exact ⟨hw.trans hp₁.symm, -j, by push_cast; ring⟩

/-- A side named by a list, between two parameters over the set, is drawn over it. -/
private theorem edgeInside_of_list {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {E : LinkDiagram}
    (W : E.Drawing (F.link hσ)) {C : Type} {k : Fin E.numCrossings → C} (hk : Surjective k)
    {Q : C × Bool → Fin F.numComponents × ℝ} (hQ : (F.link hσ).IsCrossingList Q)
    (hW : ∀ x, SameParam (W.strand x) (Q (k x.1, x.2))) {π : C × Bool → C × Bool}
    (htwin : ∀ x, (Q (π x)).1 = (Q x).1) {B : Set (ℝ × ℝ)}
    (hseg : ∀ x, π x ≠ x → ∀ u ∈ uIcc (Q x).2 (Q (π x)).2, F.plane (Q x).1 (σ, u) ∈ B)
    (y : Fin E.numCrossings × Bool) (hy : π (k y.1, y.2) ≠ (k y.1, y.2)) :
    W.EdgeInside (y.1, E.sideSlot y
      (decide ((Q (k y.1, y.2)).2 < (Q (π (k y.1, y.2))).2))) B := by
  set x := (k y.1, y.2)
  refine W.edgeInside_sideSlot y (i := (Q x).1) (s := (Q x).2) (t := (Q (π x)).2)
    (hW y) (fun heq => hy (hQ.eq_of_sameParam _ _ ⟨htwin x, 0, by simp [heq]⟩)) ?_ fun u hu => ?_
  · obtain ⟨l, hl⟩ := hk (π x).1
    have h' : SameParam (W.strand (l, (π x).2)) (Q (π x)) := by simpa [hl] using hW (l, (π x).2)
    obtain ⟨hi, m, hm⟩ := h'
    rw [hm, ← htwin x, ← hi]
    exact ((F.link hσ).isDoublePoint_iff_of_eq_add_int _ _ m).2 ((W.mem_range _).1 ⟨_, rfl⟩).2
  · rw [congrFun (link_shadow hσ _) u]
    exact hseg x hy u (Ioo_subset_Icc_self hu)

/-- An edge leaves a closed set if a parameter beyond its visit is drawn outside and no visit
paired by the list that is drawn in the set comes before. -/
private theorem not_edgeInside_of_list {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {E : LinkDiagram}
    (W : E.Drawing (F.link hσ)) {C : Type} {k : Fin E.numCrossings → C}
    {Q : C × Bool → Fin F.numComponents × ℝ}
    (hW : ∀ x, SameParam (W.strand x) (Q (k x.1, x.2))) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    {π : C × Bool → C × Bool} (hoff : ∀ x, π x = x → F.plane (Q x).1 (σ, (Q x).2) ∉ K)
    (y : Fin E.numCrossings × Bool) {w : ℝ} (hne : (Q (k y.1, y.2)).2 ≠ w)
    (hw : F.plane (Q (k y.1, y.2)).1 (σ, w) ∉ K)
    (hfree : ∀ z, π z ≠ z → ∀ u ∈ uIoo (Q (k y.1, y.2)).2 w,
      ¬ SameParam (Q z) ((Q (k y.1, y.2)).1, u)) :
    ¬ W.EdgeInside (y.1, E.sideSlot y (decide ((Q (k y.1, y.2)).2 < w))) K := by
  refine W.not_edgeInside_sideSlot y (hW y) hne hK ((congrFun (link_shadow hσ _) w).symm ▸ hw)
    fun u hu hd => ?_
  obtain ⟨z, hz⟩ := W.exists_sameParam_strand hd
  have hz' := (hW z).symm.trans hz
  by_cases hπ : π (k z.1, z.2) = (k z.1, z.2)
  · rw [congrFun (link_shadow hσ _) u]
    exact plane_eq_of_sameParam hz' σ ▸ hoff _ hπ
  · exact absurd hz' (hfree _ hπ u hu)

/-- Two times with lists of crossings that differ by the visits of a triangle, those of the
triangle and its sides over a set, the others off it in the same places, each strand leaving the
set beyond the triangle, have drawings that differ by a third move over the set. -/
private theorem exists_three_isDrawnOver {C : Type} [Fintype C] [DecidableEq C]
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    {Q Q' : C × Bool → Fin F.numComponents × ℝ} {c₁ c₂ c₃ : C} (h₁₂ : c₁ ≠ c₂) (h₂₃ : c₂ ≠ c₃)
    (h₁₃ : c₁ ≠ c₃)
    (hPs : (F.link hs).IsCrossingList Q) (hgs : (F.link hs).IsGeneric)
    (hPs' : (F.link hs').IsCrossingList Q') (hgs' : (F.link hs').IsGeneric)
    (hcomp : ∀ x, (Q' x).1 = (Q x).1)
    (htwin : ∀ x, (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).1 = (Q x).1)
    {p : C → Bool} (hp : ∀ d, decide (0 < F.cross s (Q (d, true)) (Q (d, false))) = p d)
    (hp' : ∀ d, decide (0 < F.cross s' (Q' (d, true)) (Q' (d, false))) = p d)
    (hnext : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x →
      (Q x).2 < (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2 →
        IsNextVisit Q x (LinkDiagram.triangleVisits c₁ c₂ c₃ x))
    (hM : decide ((Q (c₁, false)).2 < (Q (c₃, true)).2) =
      ((decide ((Q (c₁, true)).2 < (Q (c₂, true)).2) == p c₂) == p c₃))
    (hB : decide ((Q (c₂, false)).2 < (Q (c₃, false)).2) =
      (decide ((Q (c₁, true)).2 < (Q (c₂, true)).2) == (p c₁ == p c₃)))
    (hflip : ∀ x y, (Q x).1 = (Q y).1 → x ≠ y → ⌊(Q y).2 - (Q x).2⌋ =
      ⌊(Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ y)).2 -
        (Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2⌋)
    {B : Set (ℝ × ℝ)}
    (hin : ∀ d, (d = c₁ ∨ d = c₂ ∨ d = c₃) → F.plane (Q (d, true)).1 (s, (Q (d, true)).2) ∈ B ∧
      F.plane (Q' (d, true)).1 (s', (Q' (d, true)).2) ∈ B)
    (hstay : ∀ d, ¬ (d = c₁ ∨ d = c₂ ∨ d = c₃) →
      F.plane (Q (d, true)).1 (s, (Q (d, true)).2) ∉ closure B ∧
      F.plane (Q (d, true)).1 (s, (Q (d, true)).2) =
        F.plane (Q' (d, true)).1 (s', (Q' (d, true)).2))
    (hseg : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x →
      ∀ u ∈ uIcc (Q x).2 (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2,
        F.plane (Q x).1 (s, u) ∈ B)
    (hseg' : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x →
      ∀ u ∈ uIcc (Q' x).2 (Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2,
        F.plane (Q' x).1 (s', u) ∈ B)
    (hexit : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x → ∃ w,
      0 < (w - (Q x).2) * ((Q x).2 - (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2) ∧
        F.plane (Q x).1 (s, w) ∉ closure B ∧ ∀ z, LinkDiagram.triangleVisits c₁ c₂ c₃ z ≠ z →
          ∀ u ∈ uIoo (Q x).2 w, ¬ SameParam (Q z) ((Q x).1, u))
    (hexit' : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x → ∃ w,
      0 < (w - (Q' x).2) * ((Q' x).2 - (Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2) ∧
        F.plane (Q' x).1 (s', w) ∉ closure B ∧ ∀ z, LinkDiagram.triangleVisits c₁ c₂ c₃ z ≠ z →
          ∀ u ∈ uIoo (Q' x).2 w, ¬ SameParam (Q' z) ((Q' x).1, u))
    (hpoint : ∀ i, ∃ v v', F.plane i (s, v) ∉ B ∧
      (F.link hs).curve i v = (F.link hs').curve i v')
    (himage : (F.link hs).image \ cylinderOver B = (F.link hs').image \ cylinderOver B) :
    ∃ (D D' : LinkDiagram) (V : D.Drawing (F.link hs)) (V' : D'.Drawing (F.link hs')),
      ((((p c₁ == p c₂) == p c₃) = false ∧ ∃ M : ReidemeisterThreeData D D',
          (ReidemeisterMove.three M).IsDrawnOver V V' B ∧
          ∀ β, SameParam (V.strand (M.crossingA, β)) (Q (c₁, β)) ∧
            SameParam (V.strand (M.crossingB, β)) (Q (c₂, β)) ∧
              SameParam (V.strand (M.crossingC, β)) (Q (c₃, β))) ∨
        (((p c₁ == p c₂) == p c₃) = true ∧ ∃ M : ReidemeisterThreeData D.mirror D'.mirror,
          (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' B ∧
          ∀ β, SameParam (V.strand (M.crossingA, β)) (Q (c₃, β)) ∧
            SameParam (V.strand (M.crossingB, β)) (Q (c₂, β)) ∧
              SameParam (V.strand (M.crossingC, β)) (Q (c₁, β)))) := by
  set π := LinkDiagram.triangleVisits c₁ c₂ c₃
  have htwin' : ∀ x, (Q' (π x)).1 = (Q' x).1 := fun x => by rw [hcomp, hcomp, htwin]
  -- the numbering
  set par := ((p c₁ == p c₂) == p c₃)
  let t : Fin 3 → C := if par then ![c₃, c₂, c₁] else ![c₁, c₂, c₃]
  have ht : Injective t := by
    intro i j
    simp only [t]
    cases par <;> fin_cases i <;> fin_cases j <;>
      simp [h₁₂, h₁₂.symm, h₂₃, h₂₃.symm, h₁₃, h₁₃.symm]
  have htmem : ∀ d, (d = t 0 ∨ d = t 1 ∨ d = t 2) ↔ (d = c₁ ∨ d = c₂ ∨ d = c₃) := fun d => by
    simp only [t]
    cases par
    · simp
    · simp
      tauto
  obtain ⟨n, h3, e, he⟩ := exists_numbering ht
  let e' : Fin n ≃ C := e.trans (Equiv.swap (t 0) (t 1))
  obtain ⟨m, ⟨g⟩⟩ : ∃ m, Nonempty (Fin m ≃ {i // ∀ x, (Q x).1 ≠ i}) :=
    ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨D, V, hn, hm, hV, hVg⟩ := LinkDiagram.exists_numberedDrawing hgs hPs e g
  obtain ⟨D', V', hn', hm', hV', hV'g⟩ := LinkDiagram.exists_numberedDrawing hgs' hPs' e'
    (g.trans (Equiv.subtypeEquivRight fun i => forall_congr' fun x => by rw [hcomp x]; rfl))
  subst hn hm
  have hnn : D.numCrossings = D'.numCrossings := hn'.symm
  let f : Fin D'.numCrossings → C := fun k => e' (Fin.cast hn' k)
  have hv := V.followsOrder_numbered hPs (fun k => e k) hV
  have hv' := V'.followsOrder_numbered hPs' f hV'
  have hpos : ∀ k, D.isPositive k = p (e k) := fun k => by
    rw [← hp, Bool.eq_iff_iff, V.positive, decide_eq_true_iff, ← planeCross_link hs,
      (F.link hs).deriv_shadow_eq_of_sameParam (hV (k, true)).symm,
      (F.link hs).deriv_shadow_eq_of_sameParam (hV (k, false)).symm]
    rfl
  have hpos' : ∀ k, D'.isPositive k = p (f k) := fun k => by
    rw [← hp', Bool.eq_iff_iff, V'.positive, decide_eq_true_iff, ← planeCross_link hs',
      (F.link hs').deriv_shadow_eq_of_sameParam (hV' (k, true)).symm,
      (F.link hs').deriv_shadow_eq_of_sameParam (hV' (k, false)).symm]
  have hpt : ∀ k, V.crossingPoint k = F.plane (Q (e k, true)).1 (s, (Q (e k, true)).2) :=
    fun k => ((F.link hs).shadow_eq_of_sameParam (hV (k, true)).symm).trans
      (congrFun (link_shadow hs _) _)
  have hpt' : ∀ k, V'.crossingPoint k = F.plane (Q' (f k, true)).1 (s', (Q' (f k, true)).2) :=
    fun k => ((F.link hs').shadow_eq_of_sameParam (hV' (k, true)).symm).trans
      (congrFun (link_shadow hs' _) _)
  set A := lastThreeCrossing h3 0
  set Bc := lastThreeCrossing h3 1
  set Cc := lastThreeCrossing h3 2
  have hswap : ∀ k, f (Fin.cast hnn (Equiv.swap A Bc k)) = e k := fun k => by
    show Equiv.swap (t 0) (t 1) (e (Equiv.swap A Bc k)) = e k
    rw [← he 0, ← he 1, e.injective.map_swap, Equiv.swap_apply_self]
  have hmem : ∀ k, k ∈ ({A, Bc, Cc} : Finset _) ↔ (e k = c₁ ∨ e k = c₂ ∨ e k = c₃) := fun k => by
    rw [← htmem, ← he 0, ← he 1, ← he 2]
    simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff]
    rfl
  have hkeep : ∀ k, k ∈ ({A, Bc, Cc} : Finset _) ↔
      (f (Fin.cast hnn k) = c₁ ∨ f (Fin.cast hnn k) = c₂ ∨ f (Fin.cast hnn k) = c₃) := fun k => by
    rw [show f (Fin.cast hnn k) = Equiv.swap (t 0) (t 1) (e k) from rfl, hmem, ← htmem, ← htmem]
    rcases eq_or_ne (e k) (t 0) with h0 | h0
    · simp [h0]
    rcases eq_or_ne (e k) (t 1) with h1 | h1
    · simp [h1]
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hagree : V.AgreesOutside V' B {A, Bc, Cc}
      {Fin.cast hnn A, Fin.cast hnn Bc, Fin.cast hnn Cc} (Fin.cast hnn)
      (fun k => .inr (Fin.cast hm'.symm k)) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k => ?_, ?_⟩
    · have hk' := (hmem k).not.1 hk
      have hek : f (Fin.cast hnn k) = e k := by
        rw [show f (Fin.cast hnn k) = Equiv.swap (t 0) (t 1) (e k) from rfl]
        exact Equiv.swap_apply_of_ne_of_ne (fun h0 => hk' ((htmem _).1 (Or.inl h0)))
          fun h1 => hk' ((htmem _).1 (Or.inr (Or.inl h1)))
      obtain ⟨hoff, hsame⟩ := hstay (e k) hk'
      refine ⟨fun h => hk ?_, fun h => hoff ?_, ?_⟩
      · simpa [Fin.ext_iff] using h
      · rwa [← hpt]
      · rw [hpt, hpt', hek, hsame]
    · rw [hpt]
      exact (hin _ ((hmem k).1 hk)).1
    · obtain ⟨k', rfl⟩ := (finCongr hnn).surjective k
      rw [hpt']
      exact (hin _ ((hkeep k').1 (by simpa [Fin.ext_iff] using hk))).2
    · obtain ⟨v, v', hv, hvv⟩ := hpoint (g k).1
      exact ⟨((g k).1, v), ((g k).1, v'), (hVg k).symm,
        ((hV'g (Fin.cast hm'.symm k)).trans rfl).symm,
        (congrFun (link_shadow hs (g k).1) v).symm ▸ hv, hvv⟩
    · exact himage
  -- the sides
  have hcompE : ∀ x, Prod.map e id
      (LinkDiagram.triangleVisits (e.symm c₁) (e.symm c₂) (e.symm c₃) x) = π (Prod.map e id x) :=
    fun x => by
      have := LinkDiagram.triangleVisits_map e (e.symm c₁) (e.symm c₂) (e.symm c₃) x
      simpa only [Equiv.apply_symm_apply] using this
  set π' := LinkDiagram.triangleVisits (e.symm c₁) (e.symm c₂) (e.symm c₃)
  have hmv : ∀ x, π' x ≠ x → π (Prod.map e id x) ≠ Prod.map e id x := fun x hx h => hx
    ((e.injective.prodMap injective_id) ((hcompE x).trans h))
  have hP' : ∀ x : Fin D.numCrossings × Bool,
      Q' (f ((Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id ∘ π') x).1, (π' x).2) =
        Q' (π (Prod.map e id x)) := fun x => by
    rw [← hcompE]
    exact congrArg (fun d => Q' (d, (π' x).2)) (hswap _)
  have hk : LinkDiagram.KeepsOrder (fun x : Fin D.numCrossings × Bool => Q (e x.1, x.2))
      (fun y => Q' (f y.1, y.2))
      (Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id ∘ π') := by
    refine LinkDiagram.keepsOrder_of_floor hv hv'
      ((((Fin.cast_injective hnn).comp (Equiv.injective _)).prodMap injective_id).comp
        π'.injective) (fun x y => ?_) fun x y hxy hne => ?_
    · show (Q _).1 = (Q _).1 ↔ (Q' (f _, (π' x).2)).1 = (Q' (f _, (π' y).2)).1
      rw [hP', hP', hcomp, hcomp, htwin, htwin]
      rfl
    · show ⌊_⌋ = ⌊(Q' (f _, (π' y).2)).2 - (Q' (f _, (π' x).2)).2⌋
      rw [hP', hP']
      exact hflip _ _ hxy fun h => hne ((e.injective.prodMap injective_id) h)
  have hold : ∀ x, π' x ≠ x → V.EdgeInside (x.1, D.sideSlot x
      (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2))) B := fun x hx => by
    rw [hcompE]
    exact edgeInside_of_list hs V e.surjective hPs hV htwin hseg x (hmv x hx)
  have hππ : ∀ z, π (π z) = z := LinkDiagram.triangleVisits_triangleVisits h₁₂ h₂₃ h₁₃
  -- the direction is the same on both sides
  have hdir : ∀ z, π z ≠ z →
      decide ((Q' (π z)).2 < (Q' z).2) = decide ((Q z).2 < (Q (π z)).2) := fun z hz => by
    have hfl := hflip _ _ (htwin _).symm hz.symm
    rw [hππ] at hfl
    have h0 : (Q (π z)).2 - (Q z).2 ≠ 0 := fun h => hz
      (hPs.eq_of_sameParam _ _ ⟨htwin _, 0, by simp; linarith⟩)
    have h0' : (Q' z).2 - (Q' (π z)).2 ≠ 0 := fun h => hz
      (hPs'.eq_of_sameParam _ _ ⟨htwin' _, 0, by simp; linarith⟩)
    have hiff : ∀ d : ℝ, d ≠ 0 → (0 < d ↔ 0 ≤ ⌊d⌋) := fun d hd => by
      rw [Int.floor_nonneg]
      exact ⟨le_of_lt, fun h => h.lt_of_ne hd.symm⟩
    rw [decide_eq_decide, ← sub_pos, ← sub_pos (b := (Q z).2), hiff _ h0', ← hfl, ← hiff _ h0]
  have hnew : ∀ x, π' x ≠ x →
      let y := Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id (π' x)
      V'.EdgeInside (y.1, D'.sideSlot y
        (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2))) B := by
    intro x hx y
    have hy : (f y.1, y.2) = π (Prod.map e id x) := by
      rw [← hcompE]
      exact Prod.ext (hswap _) rfl
    have hxx := hmv x hx
    have hyne : π (π (Prod.map e id x)) ≠ π (Prod.map e id x) := by
      rw [hππ]
      exact hxx.symm
    have hfe : Surjective f := fun d => ⟨Fin.cast hn'.symm (e'.symm d), by simp [f]⟩
    have := edgeInside_of_list hs' V' hfe hPs' hV' htwin' hseg' y (by rw [hy]; exact hyne)
    rw [hy, hππ] at this
    rw [hcompE]
    rw [hdir _ hxx] at this
    exact this
  -- the other edges leave the set
  have hfour : ∀ (E : LinkDiagram) (d : Fin E.numCrossings) (q : Fin 4),
      ∃ β o, q = E.sideSlot (d, β) o := fun E d => by
    unfold LinkDiagram.sideSlot LinkDiagram.inSlot LinkDiagram.outSlot
    cases hp : E.isPositive d <;> simp only [hp] <;> decide
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
  have hmoved : ∀ d β, d = c₁ ∨ d = c₂ ∨ d = c₃ → π (d, β) ≠ (d, β) := fun d β hd h => by
    rcases hd with rfl | rfl | rfl <;> cases β <;>
      simp [π, r₁, r₂, r₃, r₄, r₅, r₆, h₁₂, h₁₂.symm, h₂₃, h₂₃.symm, h₁₃, h₁₃.symm] at h
  have hrest : ∀ x, π x = x → ¬ (x.1 = c₁ ∨ x.1 = c₂ ∨ x.1 = c₃) := fun x hx hd =>
    hmoved x.1 x.2 hd hx
  have hoff : ∀ x, π x = x → F.plane (Q x).1 (s, (Q x).2) ∉ closure B := by
    rintro ⟨d, β⟩ hx
    cases β
    · exact (congrFun (link_shadow hs _) _).symm.trans ((hPs.shadow_eq d).symm.trans
        (congrFun (link_shadow hs _) _)) ▸ (hstay d (hrest _ hx)).1
    · exact (hstay d (hrest _ hx)).1
  have hoff' : ∀ x, π x = x → F.plane (Q' x).1 (s', (Q' x).2) ∉ closure B := by
    rintro ⟨d, β⟩ hx
    cases β
    · exact (congrFun (link_shadow hs' _) _).symm.trans ((hPs'.shadow_eq d).symm.trans
        (congrFun (link_shadow hs' _) _)) ▸ (hstay d (hrest _ hx)).2 ▸ (hstay d (hrest _ hx)).1
    · exact (hstay d (hrest _ hx)).2 ▸ (hstay d (hrest _ hx)).1
  have hopp : ∀ a b w : ℝ, 0 < (w - a) * (a - b) →
      a ≠ w ∧ decide (a < w) = !decide (a < b) := fun a b w h => by
    have hne : a ≠ w := fun e => by simp [e] at h
    refine ⟨hne, ?_⟩
    rw [← decide_not, decide_eq_decide]
    constructor <;> intro h'
    · intro hab
      nlinarith
    · rcases lt_or_gt_of_ne hne with h'' | h''
      · exact h''
      · exact absurd (by nlinarith : a < b) h'
  have hclosed : IsClosed (closure B) := isClosed_closure
  have hcover : ∀ (l : List (Fin D.numCrossings × Fin 4))
      (l' : List (Fin D'.numCrossings × Fin 4)),
      (∀ x, π' x ≠ x →
        let z := (x.1, D.sideSlot x (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))
        let y := Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id (π' x)
        let z' := (y.1, D'.sideSlot y
          (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))
        (z ∈ l ∨ D.edge z ∈ l) ∧ (z' ∈ l' ∨ D'.edge z' ∈ l')) →
      (∀ x, V.crossingPoint x.1 ∈ B → V.EdgeInside x (closure B) → x ∈ l ∨ D.edge x ∈ l) ∧
      ∀ x, V'.crossingPoint x.1 ∈ B → V'.EdgeInside x (closure B) →
        x ∈ l' ∨ D'.edge x ∈ l' := by
    refine fun l l' H => ⟨fun z hB' hz => ?_, fun z hB' hz => ?_⟩
    · obtain ⟨d, q⟩ := z
      have hd : d ∈ ({A, Bc, Cc} : Finset _) := by
        by_contra hd
        exact (hagree.1 d hd).2.1 (subset_closure hB')
      obtain ⟨β, o, rfl⟩ := hfour D d q
      have hx : π (e d, β) ≠ (e d, β) := hmoved _ _ ((hmem d).1 hd)
      have hx' : π' (d, β) ≠ (d, β) := fun h => hx <| by
        have := hcompE (d, β)
        rw [h] at this
        exact this.symm
      rcases Bool.eq_or_eq_not o (decide ((Q (e d, β)).2 < (Q (π (e d, β))).2)) with rfl | rfl
      · have := (H (d, β) hx').1
        rw [hcompE] at this
        exact this
      · obtain ⟨w, hw, hwout, hfree⟩ := hexit _ hx
        obtain ⟨hne, hdec⟩ := hopp _ _ _ hw
        refine absurd hz ?_
        have := not_edgeInside_of_list hs V hV hclosed hoff (d, β) hne hwout hfree
        rwa [hdec] at this
    · obtain ⟨d', q⟩ := z
      obtain ⟨d, rfl⟩ : ∃ d, Fin.cast hnn (Equiv.swap A Bc d) = d' :=
        ⟨Equiv.swap A Bc (Fin.cast hnn.symm d'), by simp⟩
      have hd : Fin.cast hnn (Equiv.swap A Bc d) ∈
          ({Fin.cast hnn A, Fin.cast hnn Bc, Fin.cast hnn Cc} : Finset _) := by
        by_contra hd
        have hd' : Equiv.swap A Bc d ∉ ({A, Bc, Cc} : Finset _) := fun h =>
          hd (by simpa [Fin.ext_iff] using h)
        obtain ⟨-, hout, hsame⟩ := hagree.1 _ hd'
        exact hout (subset_closure (hsame ▸ hB'))
      obtain ⟨β, o, rfl⟩ := hfour D' (Fin.cast hnn (Equiv.swap A Bc d)) q
      have hy : π (e d, β) ≠ (e d, β) := hmoved _ _ <| hswap d ▸ (hkeep (Equiv.swap A Bc d)).1
        (by simpa [Fin.ext_iff] using hd)
      set x := π' (d, β)
      have hxy : π' x = (d, β) := LinkDiagram.triangleVisits_triangleVisits
        (fun h => h₁₂ (e.symm.injective h)) (fun h => h₂₃ (e.symm.injective h))
        (fun h => h₁₃ (e.symm.injective h)) (d, β)
      have hex : π (Prod.map e id x) = (e d, β) := by
        rw [← hcompE, hxy]
        rfl
      have hx : π' x ≠ x := fun h => hy <| by
        rw [hxy] at h
        have := hcompE (d, β)
        rw [show π' (d, β) = x from rfl, ← h] at this
        exact this.symm
      rcases Bool.eq_or_eq_not o
          (decide ((Q' (e d, β)).2 < (Q' (π (e d, β))).2)) with rfl | rfl
      · have := (H x hx).2
        rw [hcompE, hxy] at this
        rw [show decide ((Q' (e d, β)).2 < (Q' (π (e d, β))).2) =
          decide ((Q (e x.1, x.2)).2 < (Q (π (Prod.map e id x))).2) from by
            rw [← hex, hππ]
            exact hdir _ (hmv x hx)]
        exact this
      · obtain ⟨w, hw, hwout, hfree⟩ := hexit' _ hy
        obtain ⟨hne, hdec⟩ := hopp _ _ _ hw
        refine absurd hz ?_
        have := not_edgeInside_of_list hs' V' (k := f) hV' hclosed hoff'
          (Fin.cast hnn (Equiv.swap A Bc d), β) (w := w) (by rw [hswap]; exact hne)
          (by rw [hswap]; exact hwout) (by rw [hswap]; exact hfree)
        rw [hswap, hdec] at this
        exact this
  -- the move
  have hdata : ((D.isPositive (e.symm c₁) == D.isPositive (e.symm c₂)) ==
      D.isPositive (e.symm c₃)) = par := by simp [hpos, par]
  have hargs : (∀ x, π' x ≠ x → (Q (Prod.map e id (π' x))).1 = (Q (e x.1, x.2)).1) ∧
      (∀ x, π' x ≠ x → (Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2 →
        ∀ z : Fin D.numCrossings × Bool, (Q (e z.1, z.2)).1 = (Q (e x.1, x.2)).1 → z ≠ π' x →
          circleGap (Q (e x.1, x.2)).2 (Q (Prod.map e id (π' x))).2 <
            circleGap (Q (e x.1, x.2)).2 (Q (e z.1, z.2)).2) := by
    refine ⟨fun x hx => by rw [hcompE]; exact htwin _, fun x hx hlt z hz hzx => ?_⟩
    rw [hcompE] at hlt ⊢
    exact (hnext _ (hmv x hx) hlt).2 (Prod.map e id z) hz fun h => hzx
      ((e.injective.prodMap injective_id) (h.trans (hcompE x).symm))
  have hsgn : ∀ d, D'.isPositive (Fin.cast hnn (Equiv.swap A Bc d)) = D.isPositive d := fun d => by
    rw [hpos', hpos, hswap]
  have hedges : ∀ (l : List (Fin D.numCrossings × Fin 4)) (l' : List (Fin D'.numCrossings × Fin 4)),
      (∀ z ∈ l, ∃ x, π' x ≠ x ∧ z = (x.1, D.sideSlot x
        (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))) →
      (∀ z ∈ l', ∃ x, π' x ≠ x ∧
        let y := Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id (π' x)
        z = (y.1, D'.sideSlot y
          (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))) →
      (∀ z ∈ l, V.EdgeInside z B) ∧ ∀ z ∈ l', V'.EdgeInside z B := fun l l' h₁ h₂ =>
    ⟨fun z hz => by obtain ⟨x, hx, rfl⟩ := h₁ z hz; exact hold x hx,
      fun z hz => by obtain ⟨x, hx, rfl⟩ := h₂ z hz; exact hnew x hx⟩
  cases hpar : par with
  | false =>
    have htt : t = ![c₁, c₂, c₃] := by simp [t, hpar]
    have hA : e.symm c₁ = A := e.symm_apply_eq.2 (by simp [A, he, htt])
    have hB' : e.symm c₂ = Bc := e.symm_apply_eq.2 (by simp [Bc, he, htt])
    have hC : e.symm c₃ = Cc := e.symm_apply_eq.2 (by simp [Cc, he, htt])
    obtain ⟨M, hMo, hMn, hMe⟩ := LinkDiagram.exists_three (v := fun x => Q (e x.1, x.2)) hnn h3
      hm'.symm hv hv' (a := A) (b := Bc) (c := Cc) rfl rfl rfl hsgn
      (by rw [← hA, ← hB', ← hC]; exact hdata.trans hpar)
      (by rw [← hA, ← hB', ← hC]; exact hargs.1) (by rw [← hA, ← hB', ← hC]; exact hargs.2)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hM)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hB)
      (by simp only [π', hA, hB', hC] at hk; exact hk)
    obtain ⟨hins, hins'⟩ : _ ∧ _ := hedges _ _ (by simp only [π', hA, hB', hC]; exact hMo)
      (by simp only [π', hA, hB', hC]; exact hMn)
    exact ⟨D, D', V, V', .inl ⟨rfl, M, ⟨hagree, hins, hins',
      hcover _ _ (by simp only [π', hA, hB', hC]; exact hMe)⟩, fun β =>
        ⟨e.apply_symm_apply c₁ ▸ hA.symm ▸ hV (A, β), e.apply_symm_apply c₂ ▸ hB'.symm ▸ hV (Bc, β),
          e.apply_symm_apply c₃ ▸ hC.symm ▸ hV (Cc, β)⟩⟩⟩
  | true =>
    have htt : t = ![c₃, c₂, c₁] := by simp [t, hpar]
    have hA : e.symm c₃ = A := e.symm_apply_eq.2 (by simp [A, he, htt])
    have hB' : e.symm c₂ = Bc := e.symm_apply_eq.2 (by simp [Bc, he, htt])
    have hC : e.symm c₁ = Cc := e.symm_apply_eq.2 (by simp [Cc, he, htt])
    obtain ⟨M, hMo, hMn, hMe⟩ := LinkDiagram.exists_mirrorThree (v := fun x => Q (e x.1, x.2))
      hnn h3
      hm'.symm hv hv' (a := Cc) (b := Bc) (c := A) rfl rfl rfl hsgn
      (by rw [← hA, ← hB', ← hC]; exact hdata.trans hpar)
      (by rw [← hA, ← hB', ← hC]; exact hargs.1) (by rw [← hA, ← hB', ← hC]; exact hargs.2)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hM)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hB)
      (by simp only [π', hA, hB', hC] at hk; exact hk)
    obtain ⟨hins, hins'⟩ : _ ∧ _ := hedges _ _ (by simp only [π', hA, hB', hC]; exact hMo)
      (by simp only [π', hA, hB', hC]; exact hMn)
    exact ⟨D, D', V, V', .inr ⟨rfl, M, ⟨hagree, hins, hins',
      hcover _ _ (by simp only [π', hA, hB', hC]; exact hMe)⟩, fun β =>
        ⟨e.apply_symm_apply c₃ ▸ hA.symm ▸ hV (A, β), e.apply_symm_apply c₂ ▸ hB'.symm ▸ hV (Bc, β),
          e.apply_symm_apply c₁ ▸ hC.symm ▸ hV (Cc, β)⟩⟩⟩

/-- A moving link with a triple point over the centre of a disc, resting outside it, with no other
meeting over the closed disc and no component wholly over the open one, makes a third Reidemeister
move over the disc, if each of the three strands is off the closed disc at the ends of windows
about the point that share no parameter. The parity says which of the two third moves it is, and
the windows hold the strands of its crossings. -/
theorem IsTripleAt.exists_three (h : F.IsTripleAt τ₀ a b c) (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r)
    (hfar : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ F.plane a.1 (τ₀, a.2) →
      F.plane p.1 (τ₀, p.2) ∉ roundDisc (F.plane a.1 (τ₀, a.2)) r)
    (hout : ∀ i, ∃ u, F.plane i (τ₀, u) ∉ openRoundDisc (F.plane a.1 (τ₀, a.2)) r)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hends : ∀ p ∈ [a, b, c],
      F.plane p.1 (τ₀, p.2 - ρ) ∉ roundDisc (F.plane a.1 (τ₀, a.2)) r ∧
        F.plane p.1 (τ₀, p.2 + ρ) ∉ roundDisc (F.plane a.1 (τ₀, a.2)) r)
    (hsep : ∀ p ∈ [a, b, c], ∀ q ∈ [a, b, c], ¬ SameParam p q →
      ∀ u v, |u - p.2| ≤ ρ → |v - q.2| ≤ ρ → ¬ SameParam (p.1, u) (q.1, v))
    (hrest : ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      (F.link hτ).image \ cylinderOver (openRoundDisc (F.plane a.1 (τ₀, a.2)) r) =
        (F.link (Ioo_subset_Icc_self hτ₀)).image \
          cylinderOver (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (D D' : LinkDiagram)
      (V : D.Drawing (F.link hs)) (V' : D'.Drawing (F.link hs')),
      τ₀ - δ < s ∧ s < τ₀ ∧ τ₀ < s' ∧ s' < τ₀ + δ ∧
        ((F.tripleParity τ₀ a b c = false ∧ ∃ M : ReidemeisterThreeData D D',
            (ReidemeisterMove.three M).IsDrawnOver V V' (openRoundDisc (F.plane a.1 (τ₀, a.2)) r) ∧
            (IsNearParam ρ (V.strand (M.crossingA, true)) a ∧
              IsNearParam ρ (V.strand (M.crossingA, false)) b) ∧
            (IsNearParam ρ (V.strand (M.crossingB, true)) a ∧
              IsNearParam ρ (V.strand (M.crossingB, false)) c) ∧
            (IsNearParam ρ (V.strand (M.crossingC, true)) b ∧
              IsNearParam ρ (V.strand (M.crossingC, false)) c)) ∨
          (F.tripleParity τ₀ a b c = true ∧ ∃ M : ReidemeisterThreeData D.mirror D'.mirror,
            (ReidemeisterMove.mirrorThree M).IsDrawnOver V V'
              (openRoundDisc (F.plane a.1 (τ₀, a.2)) r) ∧
            (IsNearParam ρ (V.strand (M.crossingA, true)) b ∧
              IsNearParam ρ (V.strand (M.crossingA, false)) c) ∧
            (IsNearParam ρ (V.strand (M.crossingB, true)) a ∧
              IsNearParam ρ (V.strand (M.crossingB, false)) c) ∧
            (IsNearParam ρ (V.strand (M.crossingC, true)) a ∧
              IsNearParam ρ (V.strand (M.crossingC, false)) b))) := by
  obtain ⟨C, _, _, P, c₁, c₂, c₃, ⟨h₁₂, h₂₃, h₁₃⟩, htrack, hπ₀, hsplit, hlist, ⟨hsa, hsb, hsc⟩,
    G, hG, hgen, hshape, hsign, hfloor⟩ := h.exists_slide (Ioo_subset_Icc_self hτ₀)
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
  set π := LinkDiagram.triangleVisits c₁ c₂ c₃
  set x₀ := F.plane a.1 (τ₀, a.2)
  set B := openRoundDisc x₀ r
  have hBclosed : IsClosed (roundDisc x₀ r) := isClosed_le (by fun_prop) continuous_const
  have hBsub : B ⊆ roundDisc x₀ r := fun y hy => show _ ≤ r ^ 2 from le_of_lt hy
  have hBopen : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  have hx₀B : x₀ ∈ B := by
    show (x₀.1 - x₀.1) ^ 2 + (x₀.2 - x₀.2) ^ 2 < r ^ 2
    rw [sub_self, sub_self]
    nlinarith
  -- the crossings at the point
  set q : C → ℝ × ℝ := fun d => F.plane (P τ₀ (d, true)).1 (τ₀, (P τ₀ (d, true)).2)
  have hmeet : ∀ d, F.IsMeeting τ₀ (P τ₀ (d, true)) (P τ₀ (d, false)) := fun d =>
    ⟨(htrack.meet d).self_of_nhds, fun e => (htrack.height_lt d).ne (height_eq_of_sameParam e τ₀)⟩
  have hat : ∀ x : C × Bool, F.plane (P τ₀ x).1 (τ₀, (P τ₀ x).2) = q x.1 := by
    rintro ⟨d, _ | _⟩
    exacts [(hmeet d).1.symm, rfl]
  have hin : ∀ d, d = c₁ ∨ d = c₂ ∨ d = c₃ → q d = x₀ := by
    have h1 : q c₁ = x₀ := (plane_eq_of_sameParam hsa τ₀).symm
    rintro d (rfl | rfl | rfl)
    · exact h1
    · refine Eq.trans ?_ h1
      show F.plane (P τ₀ (d, true)).1 _ = F.plane (P τ₀ (c₁, true)).1 _
      rw [← r₁, hπ₀]
    · refine Eq.trans ?_ ((hat (c₁, false)).trans h1)
      show F.plane (P τ₀ (d, true)).1 _ = F.plane (P τ₀ (c₁, false)).1 _
      rw [← r₃, hπ₀]
  have hthree : ∀ d, q d = x₀ → d = c₁ ∨ d = c₂ ∨ d = c₃ := fun d hd => by
    by_cases ha : SameParam a (P τ₀ (d, true))
    · rcases hsplit _ _ (hsa.trans ha) with e | e
      · exact Or.inl (congrArg Prod.fst e :)
      · rw [r₁] at e
        exact Or.inr (Or.inl (congrArg Prod.fst e :))
    · rcases h.sameParam_of_isMeeting _ ⟨hd.symm, ha⟩ with hs | hs
      · rcases hsplit _ _ (hsb.trans hs) with e | e
        · exact absurd (congrArg Prod.snd e) (by simp)
        · rw [r₃] at e
          exact Or.inr (Or.inr (congrArg Prod.fst e :))
      · rcases hsplit _ _ (hsc.trans hs) with e | e
        · exact absurd (congrArg Prod.snd e) (by simp)
        · rw [r₅] at e
          exact absurd (congrArg Prod.snd e) (by simp)
  have houter : ∀ d, ¬ (d = c₁ ∨ d = c₂ ∨ d = c₃) → q d ∉ roundDisc x₀ r := fun d hd =>
    hfar _ _ (hmeet d) fun e => hd (hthree d e)
  -- what holds at all times near the triple point
  choose w hw using hout
  have hnearB : ∀ᶠ τ in 𝓝 τ₀, ∀ x, π x ≠ x → ∀ u ∈ uIcc (P τ x).2 (P τ (π x)).2,
      F.plane (P τ₀ x).1 (τ, u) ∈ B := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : π x = x
    · exact Eventually.of_forall fun _ hne => absurd hx hne
    have hqx : F.plane (P τ₀ x).1 (τ₀, (P τ₀ x).2) ∈ B := by
      rw [hat, hin x.1 (by_contra fun hn => hx (by
        simp only [not_or] at hn
        exact r₇ x hn.1 hn.2.1 hn.2.2))]
      exact hx₀B
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
      ((F.contDiff_plane (P τ₀ x).1).continuous.continuousAt.preimage_mem_nhds
        (hBopen.mem_nhds hqx))
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    have h1 : ∀ y, (P τ₀ y).2 = (P τ₀ x).2 →
        ∀ᶠ τ in 𝓝 τ₀, (P τ y).2 ∈ Ioo ((P τ₀ x).2 - ε) ((P τ₀ x).2 + ε) := fun y hy =>
      (htrack.differentiableAt y).continuousAt.eventually
        (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hU, h1 x rfl, h1 (π x) (by rw [hπ₀])] with τ hτU hy hy' _ u hu
    refine hUV (Set.mk_mem_prod hτU (hεV ?_))
    rw [Real.ball_eq_Ioo]
    exact (convex_Ioo _ _).ordConnected.uIcc_subset hy hy' hu
  have hinB : ∀ᶠ τ in 𝓝 τ₀, ∀ d, (d = c₁ ∨ d = c₂ ∨ d = c₃) →
      F.plane (P τ (d, true)).1 (τ, (P τ (d, true)).2) ∈ B :=
    eventually_all.2 fun d => by
      by_cases hd : d = c₁ ∨ d = c₂ ∨ d = c₃
      · refine ((htrack.continuousAt_comp F.plane (fun i => (F.contDiff_plane i).continuous)
          (d, true)).eventually (hBopen.mem_nhds ?_)).mono fun τ hτ _ => hτ
        show q d ∈ B
        rw [hin d hd]
        exact hx₀B
      · exact Eventually.of_forall fun _ hd' => absurd hd' hd
  have hstay : ∀ᶠ τ in 𝓝 τ₀, ∀ d, ¬ (d = c₁ ∨ d = c₂ ∨ d = c₃) → τ ∈ Icc (0 : ℝ) 1 →
      F.plane (P τ (d, true)).1 (τ, (P τ (d, true)).2) = q d :=
    eventually_all.2 fun d => by
      by_cases hd : d = c₁ ∨ d = c₂ ∨ d = c₃
      · exact Eventually.of_forall fun _ hd' => absurd hd hd'
      refine (htrack.eventually_plane_eq_of_resting hBclosed hBsub hrest (fun p p' hm _ => ?_)
        (houter d hd)).mono fun τ hτ _ => hτ
      obtain ⟨d', β, hp', -⟩ := hlist p p' hm
      exact ⟨d', (plane_eq_of_sameParam hp' τ₀).trans (hat (d', β))⟩
  have hcomp : ∀ᶠ τ in 𝓝 τ₀, ∀ i, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      ∃ v, (F.link hτ).curve i v = (F.link (Ioo_subset_Icc_self hτ₀)).curve i (w i) :=
    eventually_all.2 fun i => eventually_exists_curve_eq_of_resting hrest (hw i)
  -- the strand of each visit of the triangle, and its window
  have hbranch : ∀ x, π x ≠ x → ∃ p ∈ [a, b, c], SameParam p (P τ₀ x) := fun x hx => by
    have hd : x.1 = c₁ ∨ x.1 = c₂ ∨ x.1 = c₃ := by_contra fun hn => by
      simp only [not_or] at hn
      exact hx (r₇ x hn.1 hn.2.1 hn.2.2)
    obtain ⟨d, β⟩ := x
    rcases hd with rfl | rfl | rfl <;> cases β
    · exact ⟨b, by simp, hsb.symm⟩
    · exact ⟨a, by simp, hsa.symm⟩
    · exact ⟨c, by simp, hsc.symm⟩
    · exact ⟨a, by simp, (by rw [← r₁, hπ₀]; exact hsa.symm)⟩
    · exact ⟨c, by simp, (by rw [← r₅, hπ₀]; exact hsc.symm)⟩
    · exact ⟨b, by simp, (by rw [← r₃, hπ₀]; exact hsb.symm)⟩
  have hwindow : ∀ x, π x ≠ x → ∀ z, π z ≠ z → ∀ u v, |u - (P τ₀ x).2| ≤ ρ →
      |v - (P τ₀ z).2| ≤ ρ → SameParam ((P τ₀ x).1, u) ((P τ₀ z).1, v) →
        (z = x ∨ z = π x) ∧ v - u = (P τ₀ z).2 - (P τ₀ x).2 := by
    intro x hx z hz u v hu hv huv
    obtain ⟨p, hp, hpx⟩ := hbranch x hx
    obtain ⟨q, hq, hqz⟩ := hbranch z hz
    obtain ⟨hp₁, j, hj⟩ := hpx
    obtain ⟨hq₁, l, hl⟩ := hqz
    have hpq : SameParam p q := by
      by_contra hpq
      obtain ⟨huv₁, m, hm⟩ := huv
      simp only at hm
      refine hsep p hp q hq hpq (u - j) (v - l) ?_ ?_
        ⟨hp₁.trans (huv₁.trans hq₁.symm), m + j - l, ?_⟩
      · rwa [show u - j - p.2 = u - (P τ₀ x).2 by linarith]
      · rwa [show v - l - q.2 = v - (P τ₀ z).2 by linarith]
      · push_cast
        linarith
    have hxz := hsplit x z
      ((SameParam.symm ⟨hp₁, j, hj⟩).trans (hpq.trans ⟨hq₁, l, hl⟩))
    refine ⟨hxz, ?_⟩
    have hval : P τ₀ z = P τ₀ x := by
      rcases hxz with rfl | rfl
      exacts [rfl, hπ₀ x]
    rw [hval] at hv ⊢
    obtain ⟨-, m, hm⟩ := huv
    simp only at hm
    rw [abs_le] at hu hv
    have hlo : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
    have hhi : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at hlo hhi
    obtain rfl : m = 0 := by omega
    simp only [Int.cast_zero, add_zero] at hm
    linarith
  have hescape : ∀ᶠ τ in 𝓝 τ₀, ∀ x, π x ≠ x →
      |(P τ x).2 - (P τ₀ x).2| < ρ ∧
      F.plane (P τ₀ x).1 (τ, (P τ₀ x).2 - ρ) ∉ roundDisc x₀ r ∧
        F.plane (P τ₀ x).1 (τ, (P τ₀ x).2 + ρ) ∉ roundDisc x₀ r := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : π x = x
    · exact Eventually.of_forall fun _ hne => absurd hx hne
    obtain ⟨p, hp, hp₁, j, hj⟩ := hbranch x hx
    have hat' : ∀ e : ℝ, F.plane p.1 (τ₀, p.2 + e) ∉ roundDisc x₀ r →
        ∀ᶠ τ in 𝓝 τ₀, F.plane (P τ₀ x).1 (τ, (P τ₀ x).2 + e) ∉ roundDisc x₀ r := fun e he =>
      ((F.contDiff_plane _).continuous.comp (continuous_id.prodMk continuous_const)
        ).continuousAt.eventually (hBclosed.isOpen_compl.mem_nhds (by
          show F.plane (P τ₀ x).1 (τ₀, (P τ₀ x).2 + e) ∉ roundDisc x₀ r
          rwa [← hp₁, show (P τ₀ x).2 + e = p.2 + e + j by linarith, F.plane_add_int]))
    filter_upwards [(htrack.differentiableAt x).continuousAt.eventually
        (Metric.ball_mem_nhds _ hρ),
      hat' (-ρ) (by rw [← sub_eq_add_neg]; exact (hends p hp).1), hat' ρ (hends p hp).2]
      with τ h₁ h₂ h₃ _
    exact ⟨by rwa [Real.dist_eq] at h₁, by rwa [sub_eq_add_neg], h₃⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_mem_set.2 hG).and ((show ∀ᶠ τ in 𝓝 τ₀, τ ∈ Ioo (0 : ℝ) 1 from
      isOpen_Ioo.mem_nhds hτ₀).and
      (hnearB.and (hinB.and (hstay.and (hcomp.and (hescape.and hrest)))))))
  set η' := min η δ / 2
  have hη' : 0 < η' := half_pos (lt_min hη hδ)
  have hη'' : η' < η := (half_lt_self (lt_min hη hδ)).trans_le (min_le_left _ _)
  have hηδ : η' < δ := (half_lt_self (lt_min hη hδ)).trans_le (min_le_right _ _)
  obtain ⟨hsG, hsI, hsB, hsin, hsstay, hscomp, hsesc, hsimg⟩ := hball (y := τ₀ - η')
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨hs'G, hs'I, hs'B, hs'in, hs'stay, hs'comp, hs'esc, hs'img⟩ := hball (y := τ₀ + η')
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  set s := τ₀ - η' with hs_def
  set s' := τ₀ + η' with hs'_def
  have hs : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hsI
  have hs' : s' ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs'I
  have hne : s ≠ τ₀ := by linarith
  have hne' : s' ≠ τ₀ := by linarith
  obtain ⟨hPs, hgs⟩ := hgen s hsG hne hs
  obtain ⟨hPs', hgs'⟩ := hgen s' hs'G hne' hs'
  obtain ⟨hnext, hM, hB⟩ := hshape s hsG hne
  have hflip : ∀ x y, (P s x).1 = (P s y).1 → x ≠ y →
      ⌊(P s y).2 - (P s x).2⌋ = ⌊(P s' (π y)).2 - (P s' (π x)).2⌋ := fun x y hxy hxy' =>
    (hfloor s hsG s' hs'G hne hne' x y hxy hxy').2 (by rw [hs_def, hs'_def]; nlinarith)
  have hexit : ∀ τ ∈ G, τ ≠ τ₀ → τ ∈ Icc (0 : ℝ) 1 → (∀ x, π x ≠ x →
      |(P τ x).2 - (P τ₀ x).2| < ρ ∧
      F.plane (P τ₀ x).1 (τ, (P τ₀ x).2 - ρ) ∉ roundDisc x₀ r ∧
        F.plane (P τ₀ x).1 (τ, (P τ₀ x).2 + ρ) ∉ roundDisc x₀ r) →
      ∀ x, π x ≠ x → ∃ w, 0 < (w - (P τ x).2) * ((P τ x).2 - (P τ (π x)).2) ∧
        F.plane (P τ x).1 (τ, w) ∉ closure B ∧ ∀ z, π z ≠ z →
          ∀ u ∈ uIoo (P τ x).2 w, ¬ SameParam (P τ z) ((P τ x).1, u) := by
    intro τ hτG hτne hτI hesc x hx
    have hππx : π (π x) ≠ π x := fun h => hx (π.injective h)
    obtain ⟨hx₁, hlo, hhi⟩ := hesc x hx
    obtain ⟨hy₁, -⟩ := hesc (π x) hππx
    rw [hπ₀] at hy₁
    rw [abs_lt] at hx₁ hy₁
    have hne2 : (P τ x).2 ≠ (P τ (π x)).2 := fun e => hx <|
      ((hgen τ hτG hτne hτI).1.eq_of_sameParam _ _
        ⟨by rw [htrack.comp, htrack.comp τ, hπ₀], 0, by simp [e]⟩).symm
    set w := if (P τ x).2 < (P τ (π x)).2 then (P τ₀ x).2 - ρ else (P τ₀ x).2 + ρ with hw
    have hin : ∀ u ∈ uIoo (P τ x).2 w,
        |u - (P τ₀ x).2| ≤ ρ ∧ u ≠ (P τ x).2 ∧ u ≠ (P τ (π x)).2 := fun u hu => by
      simp only [hw] at hu
      split_ifs at hu with hlt
      · rw [uIoo_of_gt (by linarith)] at hu
        exact ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, hu.2.ne,
          (hu.2.trans hlt).ne⟩
      · rw [uIoo_of_lt (by linarith)] at hu
        exact ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, hu.1.ne',
          (((not_lt.1 hlt).trans_lt hu.1)).ne'⟩
    refine ⟨w, ?_, fun hin' => ?_, fun z hz u hu hzu => ?_⟩
    · simp only [hw]
      split_ifs with hlt
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (sub_pos.2 ((not_lt.1 hlt).lt_of_ne hne2.symm))
    · have h' := closure_minimal hBsub hBclosed hin'
      rw [htrack.comp] at h'
      simp only [hw] at h'
      split_ifs at h'
      exacts [hlo h', hhi h']
    · obtain ⟨hu₁, hu₂, hu₃⟩ := hin u hu
      have hzρ : |(P τ z).2 - (P τ₀ z).2| ≤ ρ := (hesc z hz).1.le
      obtain ⟨hor, hd⟩ := hwindow x hx z hz u _ hu₁ hzρ (by
        rw [← htrack.comp τ x, ← htrack.comp τ z]
        exact hzu.symm)
      rcases hor with rfl | rfl
      · exact hu₂ (by linarith)
      · rw [hπ₀, sub_self] at hd
        exact hu₃ (by linarith)
  obtain ⟨D, D', V, V', hm⟩ := exists_three_isDrawnOver hs hs' h₁₂ h₂₃ h₁₃ hPs hgs hPs' hgs'
    (fun x => by rw [htrack.comp, htrack.comp s]) (fun x => by rw [htrack.comp, htrack.comp s, hπ₀])
    (p := fun d => decide (0 < F.cross s (P s (d, true)) (P s (d, false)))) (fun _ => rfl)
    (fun d => decide_eq_decide.2 ((hsign s' hs'G d).trans (hsign s hsG d).symm)) hnext hM hB hflip
    (B := B) (fun d hd => ⟨hsin d hd, hs'in d hd⟩)
    (fun d hd => ⟨fun h => houter d hd (hsstay d hd hs ▸ closure_minimal hBsub hBclosed h),
      (hsstay d hd hs).trans (hs'stay d hd hs').symm⟩)
    (fun x hx u hu => by rw [htrack.comp]; exact hsB x hx u hu)
    (fun x hx u hu => by rw [htrack.comp]; exact hs'B x hx u hu)
    (fun x hx => hexit s hsG hne hs hsesc x hx) (fun x hx => hexit s' hs'G hne' hs' hs'esc x hx)
    (fun i => by
      obtain ⟨v, hv⟩ := hscomp i hs
      obtain ⟨v', hv'⟩ := hs'comp i hs'
      refine ⟨v, v', fun hin => hw i ?_, hv.trans hv'.symm⟩
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1)) hv
      exact ((congrFun (link_shadow hs i) v).symm.trans (this.trans
        (congrFun (link_shadow (Ioo_subset_Icc_self hτ₀) i) (w i)))) ▸ hin)
    ((hsimg hs).trans (hs'img hs').symm)
  refine ⟨s, s', hs, hs', D, D', V, V', by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hA : P τ₀ (c₂, true) = P τ₀ (c₁, true) := by rw [← r₁, hπ₀]
  have hB' : P τ₀ (c₃, true) = P τ₀ (c₁, false) := by rw [← r₃, hπ₀]
  have hC : P τ₀ (c₃, false) = P τ₀ (c₂, false) := by rw [← r₅, hπ₀]
  -- the parity is that of the signs at the time of the event
  have hpar : ((decide (0 < F.cross s (P s (c₁, true)) (P s (c₁, false))) ==
      decide (0 < F.cross s (P s (c₂, true)) (P s (c₂, false)))) ==
      decide (0 < F.cross s (P s (c₃, true)) (P s (c₃, false)))) = F.tripleParity τ₀ a b c := by
    have e₁ := (cross_eq_of_sameParam hsa hsb τ₀).symm
    have e₂ : F.cross τ₀ (P τ₀ (c₂, true)) (P τ₀ (c₂, false)) = F.cross τ₀ a c := by
      rw [hA]; exact (cross_eq_of_sameParam hsa hsc τ₀).symm
    have e₃ : F.cross τ₀ (P τ₀ (c₃, true)) (P τ₀ (c₃, false)) = F.cross τ₀ b c := by
      rw [hB', hC]; exact (cross_eq_of_sameParam hsb hsc τ₀).symm
    simp only [tripleParity, hsign s hsG, e₁, e₂, e₃]
  rw [hpar] at hm
  have hnear : ∀ {z : Fin F.numComponents × ℝ} (x : C × Bool) {p : Fin F.numComponents × ℝ},
      π x ≠ x → SameParam z (P s x) → SameParam p (P τ₀ x) → IsNearParam ρ z p :=
    fun x _ hx hz hp =>
    isNearParam_of_sameParam hz hp (htrack.comp s x) (hsesc x hx).1.le
  have m₁ : π (c₁, true) ≠ (c₁, true) := by simp [π, r₁, h₁₂.symm]
  have m₂ : π (c₁, false) ≠ (c₁, false) := by simp [π, r₃]
  have m₃ : π (c₂, true) ≠ (c₂, true) := by simp [π, r₂, h₁₂]
  have m₄ : π (c₂, false) ≠ (c₂, false) := by simp [π, r₅, h₂₃.symm]
  have m₅ : π (c₃, true) ≠ (c₃, true) := by simp [π, r₄]
  have m₆ : π (c₃, false) ≠ (c₃, false) := by simp [π, r₆, h₂₃]
  refine hm.imp (fun ⟨hp, M, hM, hV⟩ => ⟨hp, M, hM, ?_⟩) fun ⟨hp, M, hM, hV⟩ => ⟨hp, M, hM, ?_⟩
  · exact ⟨⟨hnear _ m₁ (hV true).1 hsa.symm, hnear _ m₂ (hV false).1 hsb.symm⟩,
      ⟨hnear _ m₃ (hV true).2.1 (hA.symm ▸ hsa.symm), hnear _ m₄ (hV false).2.1 hsc.symm⟩,
      hnear _ m₅ (hV true).2.2 (hB'.symm ▸ hsb.symm),
      hnear _ m₆ (hV false).2.2 (hC.symm ▸ hsc.symm)⟩
  · exact ⟨⟨hnear _ m₅ (hV true).1 (hB'.symm ▸ hsb.symm),
        hnear _ m₆ (hV false).1 (hC.symm ▸ hsc.symm)⟩,
      ⟨hnear _ m₃ (hV true).2.1 (hA.symm ▸ hsa.symm), hnear _ m₄ (hV false).2.1 hsc.symm⟩,
      hnear _ m₁ (hV true).2.2 hsa.symm, hnear _ m₂ (hV false).2.2 hsb.symm⟩

/-- A moving link with a triple point over the centre of a disc, resting outside it, with no other
meeting over the closed disc and no component wholly over the open one, makes a third Reidemeister
move over the disc, if each of the three strands is off the closed disc at the ends of windows
about the point that share no parameter. -/
theorem IsTripleAt.exists_isDrawnOver (h : F.IsTripleAt τ₀ a b c) (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r)
    (hfar : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ F.plane a.1 (τ₀, a.2) →
      F.plane p.1 (τ₀, p.2) ∉ roundDisc (F.plane a.1 (τ₀, a.2)) r)
    (hout : ∀ i, ∃ u, F.plane i (τ₀, u) ∉ openRoundDisc (F.plane a.1 (τ₀, a.2)) r)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hends : ∀ p ∈ [a, b, c],
      F.plane p.1 (τ₀, p.2 - ρ) ∉ roundDisc (F.plane a.1 (τ₀, a.2)) r ∧
        F.plane p.1 (τ₀, p.2 + ρ) ∉ roundDisc (F.plane a.1 (τ₀, a.2)) r)
    (hsep : ∀ p ∈ [a, b, c], ∀ q ∈ [a, b, c], ¬ SameParam p q →
      ∀ u v, |u - p.2| ≤ ρ → |v - q.2| ≤ ρ → ¬ SameParam (p.1, u) (q.1, v))
    (hrest : ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      (F.link hτ).image \ cylinderOver (openRoundDisc (F.plane a.1 (τ₀, a.2)) r) =
        (F.link (Ioo_subset_Icc_self hτ₀)).image \
          cylinderOver (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (D D' : LinkDiagram)
      (V : D.Drawing (F.link hs)) (V' : D'.Drawing (F.link hs')) (m : ReidemeisterMove D D'),
      τ₀ - δ < s ∧ s < τ₀ ∧ τ₀ < s' ∧ s' < τ₀ + δ ∧
        m.IsDrawnOver V V' (openRoundDisc (F.plane a.1 (τ₀, a.2)) r) := by
  obtain ⟨s, s', hs, hs', D, D', V, V', h₁, h₂, h₃, h₄, hm⟩ :=
    h.exists_three hτ₀ hr hfar hout hρ hρ4 hends hsep hrest hδ
  rcases hm with ⟨-, M, hM, -⟩ | ⟨-, M, hM, -⟩ <;>
    exact ⟨s, s', hs, hs', D, D', V, V', _, h₁, h₂, h₃, h₄, hM⟩

end CurveFamily

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- The time of a triple point of the slices of a fine surface has an event move. -/
theorem IsFine.hasEventMove_of_isTripleAt (hT : T.IsFine) {a b : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (ht : a + s₀ * (b - a) ∈ Ioo (0 : ℝ) 1) {x y z : Fin F.numComponents × ℝ}
    (h : F.IsTripleAt s₀ x y z) : T.HasEventMove (a + s₀ * (b - a)) := by
  have hI := Ioo_subset_Icc_self hs₀
  set x₀ := F.plane x.1 (s₀, x.2)
  have hsh : ∀ i u, (F.link hI).shadow i u = F.plane i (s₀, u) := fun i u =>
    congrFun (CurveFamily.link_shadow hI i) u
  -- only the triple point lies over `x₀`
  have hthree : ∀ p q r, F.IsMeeting s₀ p q → F.IsMeeting s₀ p r → ¬ SameParam q r →
      F.plane p.1 (s₀, p.2) = x₀ := fun p q r h₁ h₂ h₃ => by
    rcases h.sameParam p q r h₁ h₂ h₃ with e | e | e
    · exact CurveFamily.plane_eq_of_sameParam e s₀
    · exact (CurveFamily.plane_eq_of_sameParam e s₀).trans h.isMeeting_top_middle.1.symm
    · exact (CurveFamily.plane_eq_of_sameParam e s₀).trans h.isMeeting_top_bottom.1.symm
  have hgen : T.IsGenericOver (a + s₀ * (b - a)) {x₀}ᶜ := by
    refine (hF.2 s₀ hI).isGenericOver
      (fun i u _ => (CurveFamily.deriv_link_shadow hI i u).symm ▸ h.immersed i u)
      (fun p q hne he _ => ?_) fun p q r hq hr hx => ?_
    · exact (CurveFamily.planeCross_link hI p q).trans_ne
        (h.cross_ne p q ⟨(CurveFamily.link_shadow_eq_iff hI p q).1 he, hne⟩)
    · refine or_iff_not_imp_left.2 fun hpq => or_iff_not_imp_left.2 fun hpr => ?_
      by_contra hqr
      exact hx ((hsh _ _).trans (hthree p q r
        ⟨(CurveFamily.link_shadow_eq_iff hI p q).1 hq, hpq⟩
        ⟨(CurveFamily.link_shadow_eq_iff hI p r).1 hr, hpr⟩ hqr))
  have hout : ∀ i, ∃ u, F.plane i (s₀, u) ≠ x₀ := fun i => by
    by_contra! hall
    exact h.immersed i 0 ((F.hasDerivAt_plane i s₀ 0).unique (by
      simpa only [hall] using hasDerivAt_const (0 : ℝ) x₀))
  refine hT.hasEventMove_of_moves hF hs₀ ht x₀ hgen hout ?_
  choose u hu using hout
  -- windows about the point on the three strands, whose ends are elsewhere
  obtain ⟨ρ, hρ, hρ4, hsep, hne⟩ : ∃ ρ > 0, ρ ≤ 1 / 4 ∧
      (∀ p ∈ [x, y, z], ∀ q ∈ [x, y, z], ¬ SameParam p q →
        ∀ u v, |u - p.2| ≤ ρ → |v - q.2| ≤ ρ → ¬ SameParam (p.1, u) (q.1, v)) ∧
      ∀ p ∈ [x, y, z], ∀ d, |d| = ρ → F.plane p.1 (s₀, p.2 + d) ≠ x₀ := by
    have hall : ∀ p q : Fin F.numComponents × ℝ, ∃ ρ > 0, ¬ SameParam p q →
        ∀ u v, |u - p.2| ≤ ρ → |v - q.2| ≤ ρ → ¬ SameParam (p.1, u) (q.1, v) := fun p q => by
      by_cases hpq : SameParam p q
      · exact ⟨1, one_pos, fun hn => absurd hpq hn⟩
      · obtain ⟨ρ, hρ, hρ'⟩ := exists_pos_forall_not_sameParam hpq
        exact ⟨ρ, hρ, fun _ => hρ'⟩
    choose ρ' hρ' hρsep using hall
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 / 4 ∧ ∀ p ∈ [x, y, z], ∀ q ∈ [x, y, z], ρ ≤ ρ' p q := by
      have hb : ∀ c : ℝ, 0 < c → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ c := fun c hc =>
        (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact (hb _ (by norm_num)).and
        (((hb _ (hρ' _ _)).and ((hb _ (hρ' _ _)).and (hb _ (hρ' _ _)))).and
        ((((hb _ (hρ' _ _)).and ((hb _ (hρ' _ _)).and (hb _ (hρ' _ _))))).and
          ((hb _ (hρ' _ _)).and ((hb _ (hρ' _ _)).and (hb _ (hρ' _ _))))))
    obtain ⟨ρ, ⟨hρ4, hle⟩, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
    have hsep : ∀ p ∈ [x, y, z], ∀ q ∈ [x, y, z], ¬ SameParam p q →
        ∀ u v, |u - p.2| ≤ ρ → |v - q.2| ≤ ρ → ¬ SameParam (p.1, u) (q.1, v) :=
      fun p hp q hq hpq u v hu hv =>
        hρsep p q hpq u v (hu.trans (hle p hp q hq)) (hv.trans (hle p hp q hq))
    refine ⟨ρ, hρ, hρ4, hsep, fun p hp d hd hat => ?_⟩
    -- a further branch through the point would be one of the three
    have hρpos : (0 : ℝ) < ρ := hρ
    have hdne : d ≠ 0 := fun e => by simp [e] at hd; linarith
    have hnot : ∀ q : Fin F.numComponents × ℝ, q.1 = p.1 → q.2 = p.2 + d →
        ∀ w ∈ [x, y, z], ¬ SameParam w q := by
      rintro ⟨qi, qt⟩ rfl rfl w hw hwq
      by_cases hpw : SameParam p w
      · obtain ⟨-, k, hk⟩ := hpw.trans hwq
        simp only at hk
        have hk0 : (k : ℝ) = d := by linarith
        have h₁ : |(k : ℝ)| < 1 := by rw [hk0, hd]; linarith
        have h₂ : |k| < 1 := by exact_mod_cast h₁
        obtain rfl : k = 0 := Int.abs_lt_one_iff.1 h₂
        exact hdne (by simpa using hk0.symm)
      · exact hsep p hp w hw hpw (p.2 + d) w.2 (by simp [hd]) (by simp [hρpos.le]) hwq.symm
    have hxq : ¬ SameParam x (p.1, p.2 + d) := hnot (p.1, p.2 + d) rfl rfl x (by simp)
    rcases h.sameParam_of_isMeeting (p.1, p.2 + d) ⟨hat.symm, hxq⟩ with e | e
    · exact hnot (p.1, p.2 + d) rfl rfl y (by simp) e
    · exact hnot (p.1, p.2 + d) rfl rfl z (by simp) e
  -- small discs about the triple point
  obtain ⟨C, _, _, P₀, -, -, -, -, -, -, -, hlist, -⟩ := h.exists_list hI
  have hplaces : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d β, F.plane (P₀ (d, β)).1 (s₀, (P₀ (d, β)).2) ≠ x₀ →
      F.plane (P₀ (d, β)).1 (s₀, (P₀ (d, β)).2) ∉ roundDisc x₀ r :=
    eventually_all.2 fun d => eventually_all.2 fun β =>
      eventually_imp_distrib_left.2 eventually_notMem_roundDisc
  have hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ [x, y, z], F.plane p.1 (s₀, p.2 - ρ) ∉ roundDisc x₀ r ∧
      F.plane p.1 (s₀, p.2 + ρ) ∉ roundDisc x₀ r := by
    have hp : ∀ p ∈ [x, y, z], ∀ᶠ r in 𝓝[>] (0 : ℝ), F.plane p.1 (s₀, p.2 - ρ) ∉ roundDisc x₀ r ∧
        F.plane p.1 (s₀, p.2 + ρ) ∉ roundDisc x₀ r := fun p hp =>
      (eventually_notMem_roundDisc (by
        rw [sub_eq_add_neg]; exact hne p hp (-ρ) (by rw [abs_neg, abs_of_pos hρ]))).and
        (eventually_notMem_roundDisc (hne p hp ρ (abs_of_pos hρ)))
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hp ⊢
    exact hp.1.and (hp.2.1.and hp.2.2)
  filter_upwards [show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin, hplaces,
    eventually_all.2 fun i => eventually_notMem_roundDisc (hu i), hside]
    with r hr hfar houtr hsider e he he' hsnd hfix hrest δ hδ
  have hx₀ : x₀ ∈ openRoundDisc x₀ (r / 2) := by
    show (x₀.1 - x₀.1) ^ 2 + (x₀.2 - x₀.2) ^ 2 < (r / 2) ^ 2
    rw [sub_self, sub_self]
    nlinarith
  set G := F.image a b he he' hsnd
  have hW : IsOpen (openRoundDisc x₀ (r / 2)) := isOpen_lt (by fun_prop) continuous_const
  have hG : G.IsTripleAt s₀ x y z := h.image he he' hsnd hW hfix hx₀
  have hsame : ∀ i v, G.plane i (s₀, v) = F.plane i (s₀, v) ∧
      G.height i (s₀, v) = F.height i (s₀, v) := fun i v =>
    F.image_apply_eq he he' hsnd hfix i (q := (s₀, v)) (Or.inl rfl)
  have hx : G.plane x.1 (s₀, x.2) = x₀ := (hsame _ _).1
  have himage : (G.link hI).image = (F.link hI).image :=
    F.image_link_image he he' hsnd hI fun p hp => hfix p (Or.inl hp)
  obtain ⟨s, s', hs, hs', D, D', V, V', m, h₁, h₂, h₃, h₄, hm⟩ :=
    hG.exists_isDrawnOver hs₀ hr
      (fun p q hpq hne => by
        rw [(hsame p.1 p.2).1, hx] at hne ⊢
        obtain ⟨d, β, hd, -⟩ := hlist p q ((F.isMeeting_image he he' hsnd hfix p q).1 hpq)
        rw [CurveFamily.plane_eq_of_sameParam hd s₀] at hne ⊢
        exact hfar d β hne)
      (fun i => ⟨u i, by
        rw [(hsame i (u i)).1, hx]
        exact fun hin => houtr i (show _ ≤ r ^ 2 from le_of_lt hin)⟩)
      hρ hρ4 (fun p hp => by rw [hx, (hsame _ _).1, (hsame _ _).1]; exact hsider p hp) hsep
      (hrest.mono fun τ hτ hτI => by rw [hx, himage]; exact hτ hτI) hδ
  rw [hx] at hm
  exact ⟨s, s', hs, hs', D, D', V, V', h₁, h₂, h₃, h₄, Or.inl ⟨m, hm⟩⟩

end LinkCobordism

end Canon
