/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.EndPair
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Pattern.BandExists

/-!
# A run of coloured points is born

When the points strictly between two uncoloured points of an edge are coloured, all of them and
both ends being uncoloured before, a sphere round the edge is added to the surface.  Read from the
other side this undoes a step.

* `NormalSurfaces.State.IsBirth`: such an interval.
* `NormalSurfaces.State.IsBirth.step`: the new state has a step back to the old one.
* `NormalSurfaces.State.IsBirth.isSpherical`: spheres stay spheres.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces

namespace FlagMove

variable {Φ : Type*} [Finite Φ] {r₀ r₁ r₂ : Perm Φ}

/-- A surface with polygons of two sides and two classes of ends is a union of spheres. -/
theorem isSpherical_of_two_ends (h : IsFlagSurface r₀ r₁ r₂) (ε : Φ → Bool)
    (h₀ : ∀ x, ε (r₀ x) = !ε x) (h₁ : ∀ x, ε (r₁ x) = ε x) (h₂ : ∀ x, ε (r₂ x) = ε x)
    (hcomm : ∀ x, r₀ (r₁ x) = r₁ (r₀ x)) : IsSpherical r₀ r₁ r₂ := by
  have h' : IsFlagSurface r₀ r₂ r₁ :=
    ⟨h.invol₀, h.invol₂, h.invol₁, h.ne₀, h.ne₂, h.ne₁, hcomm, fun x e => by
      have := h₀ x
      rw [e, h₁ x] at this
      simp at this⟩
  have hcard : numCircles r₀ r₁ = numCircles r₀ r₂ := by
    have := h.card_eq_four_mul
    have := h'.card_eq_four_mul
    omega
  let f : Quotient (circleSetoid r₁ r₂) → Quotient (flagSetoid r₀ r₁ r₂) × Bool :=
    Quotient.lift (fun x => (Quotient.mk _ x, ε x)) fun x y e => Prod.ext
      (Quotient.sound ((le_sup_right : circleSetoid r₁ r₂ ≤ flagSetoid r₀ r₁ r₂) e))
      ((circleSetoid_le (r := Setoid.ker ε) (fun z => (h₁ z).symm) (fun z => (h₂ z).symm)) e)
  have hf : Function.Surjective f := by
    rintro ⟨q, b⟩
    induction q using Quotient.inductionOn with
    | _ x =>
      by_cases hx : ε x = b
      · exact ⟨Quotient.mk _ x, Prod.ext rfl hx⟩
      · refine ⟨Quotient.mk _ (r₀ x),
          Prod.ext (Quotient.sound (Setoid.symm' _ (flagSetoid_apply₀ r₀ r₁ r₂ x))) ?_⟩
        change ε (r₀ x) = b
        rw [h₀]
        revert hx
        cases ε x <;> cases b <;> simp
  have hle := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
  have hnonneg := defect_nonneg h
  unfold IsSpherical defect eulerChar at *
  unfold numCircles at *
  omega

/-- Defects on a closed set of flags and off it add up. -/
theorem defect_eq_add {K : Set Φ} (h₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K) (h₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K)
    (h₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K) :
    defect r₀ r₁ r₂ = defect (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) +
      defect (r₀.subtypePerm (apply_mem_compl_iff h₀)) (r₁.subtypePerm (apply_mem_compl_iff h₁))
        (r₂.subtypePerm (apply_mem_compl_iff h₂)) := by
  have hle : flagSetoid r₀ r₁ r₂ ≤ Setoid.ker fun x => x ∈ K :=
    flagSetoid_le (fun x => propext (h₀ x).symm) (fun x => propext (h₁ x).symm)
      fun x => propext (h₂ x).symm
  simp only [defect, flagSetoid_subtypePerm, eulerChar_eq_add h₀ h₁ h₂,
    NormalSurfaces.card_quotient_eq_add_of_isSaturated _ (K := K) fun x y e hx => cast (hle e) hx]
  push_cast
  ring

omit [Finite Φ] in
/-- A bijection that commutes with the involutions keeps the defect. -/
theorem defect_congr {Ψ : Type*} (e : Φ ≃ Ψ) {s₀ s₁ s₂ : Perm Ψ}
    (h₀ : ∀ x, e (r₀ x) = s₀ (e x)) (h₁ : ∀ x, e (r₁ x) = s₁ (e x))
    (h₂ : ∀ x, e (r₂ x) = s₂ (e x)) : defect r₀ r₁ r₂ = defect s₀ s₁ s₂ := by
  simp only [defect, eulerChar, card_flagSetoid_congr e h₀ h₁ h₂, numCircles_congr e h₁ h₂,
    numCircles_congr e h₀ h₂, numCircles_congr e h₀ h₁]

end FlagMove

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- An edge is carried as a whole to every copy of one of its inner points. -/
theorem exists_map_edge {t s : τ} {z y : Point N} {a b : Fin 4}
    (ha : z.1 a ≠ 0) (hb : z.1 b ≠ 0)
    (hy : y ∈ pointClass g (t, z) s) :
    ∃ σ : Equiv.Perm (Fin 4), y = z.map σ ∧
      ∀ w : Point N, (∀ c, c ≠ a → c ≠ b → w.1 c = 0) → w.map σ ∈ pointClass g (t, w) s := by
  let V : τ × Point N → Prop := fun u => ∃ σ : Equiv.Perm (Fin 4), u.2 = z.map σ ∧
    ∀ w : Point N, (∀ c, c ≠ a → c ≠ b → w.1 c = 0) → w.map σ ∈ pointClass g (t, w) u.1
  have step : ∀ u v, PointGlued g u v → V u → V v := by
    rintro u v ⟨c, hc, rfl⟩ ⟨σ, hσ, hw⟩
    refine ⟨g.vertexMap (u.1, c) * σ, by rw [hσ]; rfl, fun w hw0 => ?_⟩
    have hzc : z.1 (σ.symm c) = 0 := by
      have hc' : u.2.1 c = 0 := hc
      rw [hσ] at hc'
      exact hc'
    have hwc : (w.map σ).OnFace c :=
      show w.1 (σ.symm c) = 0 from hw0 _ (fun e => ha (e ▸ hzc)) fun e => hb (e ▸ hzc)
    exact (isGlueInvariant_pointClass (g := g) (t, w) (u.1, c) _ hwc).1 (hw w hw0)
  have iff : ∀ u v, Relation.EqvGen (PointGlued g) u v → (V u ↔ V v) := by
    intro u v huv
    induction huv with
    | rel u v h => exact ⟨step u v h, step v u (pointGlued_symm h)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact (iff (t, z) (s, y) hy).1 ⟨1, rfl, fun w _ => mem_pointClass_self (t, w)⟩

namespace State

variable (Q : State g N)

/-- An interval of uncoloured points, ends included, that can be coloured between its ends. -/
structure IsBirth (t : τ) (q r : Point N) : Prop where
  /-- Something lies between. -/
  exists_between : ∃ z, Point.StrictBetween q z r
  /-- The first end is not coloured. -/
  left_notMem : q ∉ Q.pts t
  /-- The second end is not coloured. -/
  right_notMem : r ∉ Q.pts t
  /-- Nothing between is coloured. -/
  notMem_of_between : ∀ z, Point.StrictBetween q z r → z ∉ Q.pts t
  /-- The first end is no copy of a point between. -/
  left_notMem_gap : q ∉ gapPoints g t q r t
  /-- The second end is no copy of a point between. -/
  right_notMem_gap : r ∉ gapPoints g t q r t
  /-- The two ends are no copies of one another. -/
  ends_ne : r ∉ pointClass g (t, q) t

variable {Q} {t : τ} {q r : Point N}

namespace IsBirth

variable (h : Q.IsBirth t q r)

include h in
/-- A new point with the map of its edge. -/
theorem exists_frame {s : τ} {y : Point N} (hy : y ∈ gapPoints g t q r s) :
    ∃ (a b : Fin 4) (σ : Equiv.Perm (Fin 4)) (z : Point N), a ≠ b ∧
      (∀ c, c ≠ a → c ≠ b → q.1 c = 0 ∧ z.1 c = 0 ∧ r.1 c = 0) ∧
      q.1 b < z.1 b ∧ z.1 b < r.1 b ∧ y = z.map σ ∧
      (∀ w : Point N, (∀ c, c ≠ a → c ≠ b → w.1 c = 0) → w.map σ ∈ pointClass g (t, w) s) ∧
      (q.map σ ∉ gapPoints g t q r s ∧ r.map σ ∉ gapPoints g t q r s) ∧
      ∀ w : Point N, (∀ c, c ≠ a → c ≠ b → w.1 c = 0) → q.1 b ≤ w.1 b → w.1 b ≤ r.1 b →
        w.map σ ∉ Q.pts s ∧
          (q.1 b < w.1 b → w.1 b < r.1 b → w.map σ ∈ gapPoints g t q r s) := by
  obtain ⟨z, hz, hyz⟩ : ∃ z, Point.StrictBetween q z r ∧ y ∈ pointClass g (t, z) s := by
    simpa only [gapPoints, Set.mem_iUnion, exists_prop] using hy
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hz
  have hz0 : ∀ c, c ≠ a → c ≠ b → z.1 c = 0 := fun c hca hcb => (h0 c hca hcb).2.1
  have hq0 : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := fun c hca hcb => (h0 c hca hcb).1
  have hr0 : ∀ c, c ≠ a → c ≠ b → r.1 c = 0 := fun c hca hcb => (h0 c hca hcb).2.2
  have hsz := Point.weight_add hab hz0
  have := r.le_succ b
  obtain ⟨σ, hσ, hw⟩ := exists_map_edge (a := a) (b := b) (by omega) (by omega) hyz
  have hP := isGlueInvariant_gapPoints (g := g) t q r
  refine ⟨a, b, σ, z, hab, h0, h1, h2, hσ, hw,
    ⟨fun e => h.left_notMem_gap ((hP.mem_iff_of_mem_pointClass (hw q hq0)).1 e),
      fun e => h.right_notMem_gap ((hP.mem_iff_of_mem_pointClass (hw r hr0)).1 e)⟩,
    fun w hw0 hqw hwr => ⟨fun e => ?_, fun hlt hlt' => ?_⟩⟩
  · have hwt : w ∈ Q.pts t := (Q.mem_iff_of_mem_pointClass (hw w hw0)).1 e
    rcases hqw.lt_or_eq with hlt | he
    · rcases hwr.lt_or_eq with hlt' | he'
      · exact h.notMem_of_between w ⟨a, b, hab,
          fun c hca hcb => ⟨hq0 c hca hcb, hw0 c hca hcb, hr0 c hca hcb⟩, hlt, hlt'⟩ hwt
      · exact h.right_notMem (Point.eq_of_edge hab hw0 hr0 he' ▸ hwt)
    · exact h.left_notMem (Point.eq_of_edge hab hq0 hw0 he ▸ hwt)
  · exact Set.mem_iUnion₂.2 ⟨w, ⟨a, b, hab,
      fun c hca hcb => ⟨hq0 c hca hcb, hw0 c hca hcb, hr0 c hca hcb⟩, hlt, hlt'⟩, hw w hw0⟩

/-- The faces through an inner point of the edge. -/
private theorem face_ne {z : Point N} {a b : Fin 4} {σ : Equiv.Perm (Fin 4)} {c : Fin 4}
    (hc : (z.map σ).OnFace c) (ha : z.1 a ≠ 0) (hb : z.1 b ≠ 0) :
    c ≠ σ a ∧ c ≠ σ b := by
  have hc' : z.1 (σ.symm c) = 0 := hc
  exact ⟨fun e => ha (by simpa [e] using hc'), fun e => hb (by simpa [e] using hc')⟩

include h in
/-- A new point was uncoloured. -/
theorem notMem_pts {s : τ} {y : Point N} (hy : y ∈ gapPoints g t q r s) : y ∉ Q.pts s := by
  obtain ⟨a, b, σ, z, -, h0, h1, h2, rfl, -, -, hw⟩ := h.exists_frame hy
  exact (hw z (fun c hca hcb => (h0 c hca hcb).2.1) h1.le h2.le).1

include h in
/-- The neighbours of a new point were uncoloured. -/
theorem notMem_of_adj {s : τ} {y x : Point N} (hy : y ∈ gapPoints g t q r s) (hyx : y.Adj x) :
    x ∉ Q.pts s := by
  obtain ⟨a, b, σ, z, hab, h0, h1, h2, rfl, -, -, hw⟩ := h.exists_frame hy
  have hzx : z.Adj (x.map σ⁻¹) := by simpa only [Point.map_inv_map] using hyx.map σ⁻¹
  obtain ⟨hx0, hxb, hxb'⟩ := hzx.onEdge hab h0 h1 h2
  simpa [← Point.map_mul] using (hw _ hx0 hxb hxb').1

include h in
/-- **The new state has a step back.** -/
theorem step : (Q.fillGap t q r).Step Q := by
  classical
  have hP := isGlueInvariant_gapPoints (g := g) t q r
  set F := (Q.dual.restrict _ hP).fill _ hP with hF
  have hR : (Q.fillGap t q r).dual = Q.dual.restrict _ hP := Q.dual_fill hP
  have hYR : ∀ x, x ∈ (Q.fillGap t q r).dual.pts t ↔ x ∉ Q.pts t ∧ x ∉ gapPoints g t q r t :=
    fun x => by rw [hR]; exact Iff.rfl
  have hgap : (Q.fillGap t q r).dual.IsGap t q r :=
    ⟨(hYR q).2 ⟨h.left_notMem, h.left_notMem_gap⟩, (hYR r).2 ⟨h.right_notMem, h.right_notMem_gap⟩,
      h.exists_between, fun z hz e => ((hYR z).1 e).2
        (Set.mem_iUnion₂.2 ⟨z, hz, mem_pointClass_self (t, z)⟩)⟩
  have hshort : (Q.fillGap t q r).dual.IsShort t q r := by
    refine ⟨hgap, ?_⟩
    obtain ⟨z, hz⟩ := h.exists_between
    obtain ⟨a, b, hab, h0, h1, h2⟩ := id hz
    have key : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨c, hca, hcb⟩ := key a b
    have hrel : Q.dual.rel (t, c) q r := rel_of_forall_strictBetween hz
      (h0 c hca hcb).1 (h0 c hca hcb).2.2 h.left_notMem h.right_notMem
      fun w hw => h.notMem_of_between w hw
    refine conn_of_rel _ (a := c) ?_
    rw [hR]
    exact ⟨hrel, h.left_notMem_gap, h.right_notMem_gap⟩
  have hle : F ≤ Q.dual := ((Q.dual.restrict _ hP).fill_le_iff hP).2
    ⟨Q.dual.restrict_le hP, fun s x hx => h.notMem_pts hx⟩
  have hFpts : ∀ s x, x ∉ Q.pts s → x ∈ F.pts s := fun s x hx => by
    refine ((Q.dual.restrict _ hP).mem_fill_pts hP).2 ?_
    by_cases hxP : x ∈ gapPoints g t q r s
    · exact Or.inr hxP
    · exact Or.inl ⟨hx, hxP⟩
  have hout : ∀ {s : τ} {c : Fin 4} {u : Point N}, u.OnFace c → u ∉ Q.pts s →
      ∃ u', F.rel (s, c) u u' ∧ u' ∉ gapPoints g t q r s := by
    intro s c u hu huX
    by_cases huP : u ∈ gapPoints g t q r s
    swap
    · exact ⟨u, F.rel_refl (s, c) u hu (hFpts s u huX), huP⟩
    obtain ⟨a, b, σ, z, hab, h0, h1, h2, rfl, -, ⟨hqP, -⟩, hw⟩ := h.exists_frame huP
    have hz0 : ∀ d, d ≠ a → d ≠ b → z.1 d = 0 := fun d hda hdb => (h0 d hda hdb).2.1
    have hq0 : ∀ d, d ≠ a → d ≠ b → q.1 d = 0 := fun d hda hdb => (h0 d hda hdb).1
    have hsz := Point.weight_add hab hz0
    have := r.le_succ b
    obtain ⟨hca, hcb⟩ := face_ne (a := a) (b := b) hu (by omega) (by omega)
    refine ⟨q.map σ, F.rel_symm _ _ _ ?_, hqP⟩
    have hsupp : ∀ {w : Point N}, (∀ d, d ≠ a → d ≠ b → w.1 d = 0) →
        ∀ d, d ≠ σ a → d ≠ σ b → (w.map σ).1 d = 0 := fun {w} hw0 d hda hdb => by
      change w.1 (σ.symm d) = 0
      exact hw0 _ (fun e => hda (by simp [← e])) fun e => hdb (by simp [← e])
    refine rel_of_edge (f := (s, c)) (σ.injective.ne hab) hca hcb (hsupp hq0) (hsupp hz0)
      (by simpa using h1.le) fun x hx hqx hxz => hFpts s x ?_
    have hx0 : ∀ d, d ≠ a → d ≠ b → (x.map σ⁻¹).1 d = 0 := fun d hda hdb =>
      hx (σ d) (σ.injective.ne hda) (σ.injective.ne hdb)
    simp only [Point.map_apply] at hqx hxz
    have := (hw (x.map σ⁻¹) hx0 hqx (le_trans hxz h2.le)).1
    simpa [← Point.map_mul] using this
  have hge : Q.dual ≤ F := by
    refine ⟨fun s x hx => hFpts s x hx, fun f u v e => ?_⟩
    obtain ⟨hu, hv, huX, hvX⟩ := Q.dual.rel_mem' e
    obtain ⟨u', hu', hu'P⟩ := hout (c := f.2) hu huX
    obtain ⟨v', hv', hv'P⟩ := hout (c := f.2) hv hvX
    have hQ' : Q.dual.rel f u' v' := Q.dual.rel_trans _ _ _ _
      (Q.dual.rel_symm _ _ _ (hle.2 _ _ _ hu')) (Q.dual.rel_trans _ _ _ _ e (hle.2 _ _ _ hv'))
    exact F.rel_trans _ _ _ _ hu' (F.rel_trans _ _ _ _
      ((Q.dual.restrict _ hP |>.le_fill hP).2 _ _ _ ⟨hQ', hu'P, hv'P⟩) (F.rel_symm _ _ _ hv'))
  refine Or.inr ⟨t, q, r, hshort, ?_⟩
  rw [fillGap, hR, ← hF]
  exact le_antisymm hge hle

/-- A crossing of the old state is one of the new state. -/
def keep (φ : Q.Crossing) : (Q.fillGap t q r).Crossing where
  tetrahedron := φ.tetrahedron
  face := φ.face
  near := φ.near
  far := φ.far
  onFace_near := φ.onFace_near
  onFace_far := φ.onFace_far
  adj := φ.adj
  near_mem := (Q.mem_fill_pts _).2 (Or.inl φ.near_mem)
  far_notMem := fun e => ((Q.mem_fill_pts _).1 e).elim φ.far_notMem fun hP =>
    h.notMem_of_adj hP φ.adj.symm φ.near_mem

/-- The crossings at new points. -/
def newCrossings (Q : State g N) (t : τ) (q r : Point N) : Set (Q.fillGap t q r).Crossing :=
  {φ | φ.near ∈ gapPoints g t q r φ.tetrahedron}

include h in
/-- Regions of the new state keep to the new points or avoid them. -/
theorem mem_iff_of_rel {f : τ × Fin 4} {x y : Point N} (e : (Q.fillGap t q r).rel f x y) :
    x ∈ gapPoints g t q r f.1 ↔ y ∈ gapPoints g t q r f.1 := by
  obtain ⟨hx, -, hxY, -⟩ := (Q.fillGap t q r).rel_mem' e
  have := ((Q.rel_fill_iff _).1 e).2.2
  clear e hx hxY
  induction this with
  | rel x y e =>
    rcases e with e | ⟨-, -, hadj, hxY, hyY⟩
    · obtain ⟨-, -, hxY, hyY⟩ := Q.rel_mem' e
      exact ⟨fun hP => absurd hxY (h.notMem_pts hP), fun hP => absurd hyY (h.notMem_pts hP)⟩
    · exact ⟨fun hP => hyY.resolve_left (h.notMem_of_adj hP hadj),
        fun hP => hxY.resolve_left (h.notMem_of_adj hP hadj.symm)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include h in
/-- **The other end at a new point.** -/
theorem exists_otherEnd {φ : (Q.fillGap t q r).Crossing} (hφ : φ ∈ newCrossings Q t q r) :
    ∃ y x : Point N, (x ∈ pointClass g (t, q) φ.tetrahedron ↔
        φ.far ∉ pointClass g (t, q) φ.tetrahedron) ∧
      ∀ χ : (Q.fillGap t q r).Crossing, χ.tetrahedron = φ.tetrahedron → χ.near = φ.near →
        χ.far = φ.far → χ.endFlip.near = y ∧ χ.endFlip.far = x := by
  obtain ⟨a, b, σ, z, hab, h0, h1, h2, hy, hcls, ⟨hqP, hrP⟩, hw⟩ := h.exists_frame hφ
  let R := Q.fillGap t q r
  have hz0 : ∀ d, d ≠ a → d ≠ b → z.1 d = 0 := fun d hda hdb => (h0 d hda hdb).2.1
  have hq0 : ∀ d, d ≠ a → d ≠ b → q.1 d = 0 := fun d hda hdb => (h0 d hda hdb).1
  have hr0 : ∀ d, d ≠ a → d ≠ b → r.1 d = 0 := fun d hda hdb => (h0 d hda hdb).2.2
  have hsz := Point.weight_add hab hz0
  have := r.le_succ b
  -- the uncoloured point is one of the two ends
  have hzx : z.Adj (φ.far.map σ⁻¹) := by
    simpa only [hy, Point.map_inv_map] using φ.adj.map σ⁻¹
  obtain ⟨hx0, hxb, hxb'⟩ := hzx.onEdge hab h0 h1 h2
  have hfar : φ.far = (φ.far.map σ⁻¹).map σ := by simp [← Point.map_mul]
  have hxend : (φ.far.map σ⁻¹).1 b = q.1 b ∨ (φ.far.map σ⁻¹).1 b = r.1 b := by
    by_contra e
    simp only [not_or] at e
    exact φ.far_notMem ((Q.mem_fill_pts _).2 (Or.inr (hfar ▸
      (hw _ hx0 hxb hxb').2 (lt_of_le_of_ne hxb (Ne.symm e.1)) (lt_of_le_of_ne hxb' e.2))))
  -- the points at the other end
  obtain ⟨z', hz'0, hz'lt, hz'lt', x', hx'0, hx'le, hx'le', hadj, hflip⟩ : ∃ z' : Point N,
      (∀ d, d ≠ a → d ≠ b → z'.1 d = 0) ∧ q.1 b < z'.1 b ∧ z'.1 b < r.1 b ∧ ∃ x' : Point N,
      (∀ d, d ≠ a → d ≠ b → x'.1 d = 0) ∧ q.1 b ≤ x'.1 b ∧ x'.1 b ≤ r.1 b ∧ z'.Adj x' ∧
        ((φ.far.map σ⁻¹ = q ∧ x' = r) ∨ (φ.far.map σ⁻¹ = r ∧ x' = q)) := by
    have hp0 : ∀ k, q.1 b ≤ k → k ≤ r.1 b → ∃ p : Point N,
        (∀ d, d ≠ a → d ≠ b → p.1 d = 0) ∧ p.1 b = k := by
      intro k hk hk'
      induction k, hk using Nat.le_induction with
      | base => exact ⟨q, hq0, rfl⟩
      | succ k _ ih =>
        obtain ⟨p, hp, hpb⟩ := ih (by omega)
        obtain ⟨p', -, hp', hpb'⟩ := Point.exists_adj_of_lt hab hp (by omega)
        exact ⟨p', hp', by omega⟩
    rcases hxend with e | e
    · obtain ⟨p, hp, hpb⟩ := hp0 (r.1 b - 1) (by omega) (by omega)
      obtain ⟨p', hpp', hp', hpb'⟩ := Point.exists_adj_of_lt hab hp (by omega)
      exact ⟨p, hp, by omega, by omega, r, hr0, by omega, le_rfl,
        Point.eq_of_edge hab hp' hr0 (by omega) ▸ hpp',
        Or.inl ⟨Point.eq_of_edge hab hx0 hq0 e, rfl⟩⟩
    · obtain ⟨p', hqp', hp', hpb'⟩ := Point.exists_adj_of_lt hab hq0 (by omega)
      exact ⟨p', hp', by omega, by omega, q, hq0, le_rfl, by omega, hqp'.symm,
        Or.inr ⟨Point.eq_of_edge hab hx0 hr0 e, rfl⟩⟩
  have hsupp : ∀ {w : Point N}, (∀ d, d ≠ a → d ≠ b → w.1 d = 0) →
      ∀ d, d ≠ σ a → d ≠ σ b → (w.map σ).1 d = 0 := fun {w} hw0 d hda hdb => by
    change w.1 (σ.symm d) = 0
    exact hw0 _ (fun e => hda (by simp [← e])) fun e => hdb (by simp [← e])
  have hclass : (x'.map σ ∈ pointClass g (t, q) φ.tetrahedron ↔
      φ.far ∉ pointClass g (t, q) φ.tetrahedron) := by
    have hqC := hcls q hq0
    have hrC : r.map σ ∉ pointClass g (t, q) φ.tetrahedron := fun e =>
      h.ends_ne (Relation.EqvGen.trans (t, q) (φ.tetrahedron, r.map σ) (t, r) e
        (Relation.EqvGen.symm _ _ (hcls r hr0)))
    rcases hflip with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [hfar, e] <;> simp [hqC, hrC]
  refine ⟨z'.map σ, x'.map σ, hclass, fun χ ht hn hf => ?_⟩
  have hχn : χ.near = z.map σ := hn.trans hy
  obtain ⟨hca, hcb⟩ := face_ne (a := a) (b := b) (hχn ▸ χ.onFace_near) (by omega) (by omega)
  have hxY : x'.map σ ∉ R.pts φ.tetrahedron := fun e => ((Q.mem_fill_pts _).1 e).elim
    (hw x' hx'0 hx'le hx'le').1 fun hP => by
      rcases hflip with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hrP hP
      · exact hqP hP
  have hzY : z'.map σ ∈ R.pts φ.tetrahedron :=
    (Q.mem_fill_pts _).2 (Or.inr ((hw z' hz'0 hz'lt.le hz'lt'.le).2 hz'lt hz'lt'))
  let ψ : R.Crossing :=
    ⟨φ.tetrahedron, χ.face, z'.map σ, x'.map σ, hsupp hz'0 _ hca hcb, hsupp hx'0 _ hca hcb,
      hadj.map σ, hzY, hxY⟩
  have hne : ψ ≠ χ := fun e => by
    have e' : x'.map σ = φ.far := (congrArg Crossing.far e).trans hf
    rw [e'] at hclass
    tauto
  have hback : ∀ {x : Point N}, (∀ d, d ≠ σ a → d ≠ σ b → x.1 d = 0) →
      (∀ d, d ≠ a → d ≠ b → (x.map σ⁻¹).1 d = 0) ∧ (x.map σ⁻¹).1 b = x.1 (σ b) ∧
        (x.map σ⁻¹).map σ = x := fun hx =>
    ⟨fun d hda hdb => hx (σ d) (σ.injective.ne hda) (σ.injective.ne hdb),
      rfl, by simp [← Point.map_mul]⟩
  have hrel : R.rel (φ.tetrahedron, χ.face) (z.map σ) (z'.map σ) := by
    have key : ∀ {u v : Point N}, (∀ d, d ≠ a → d ≠ b → u.1 d = 0) →
        (∀ d, d ≠ a → d ≠ b → v.1 d = 0) → u.1 b ≤ v.1 b → q.1 b < u.1 b → v.1 b < r.1 b →
        R.rel (φ.tetrahedron, χ.face) (u.map σ) (v.map σ) := fun hu hv hle hqu hvr =>
      rel_of_edge (σ.injective.ne hab) hca hcb (hsupp hu) (hsupp hv) (by simpa using hle)
        fun x hx hux hxv => by
          obtain ⟨hx0', hxb, hx'⟩ := hback hx
          simp only [Point.map_apply] at hux hxv
          exact (Q.mem_fill_pts _).2 (Or.inr (hx' ▸
            (hw _ hx0' (by omega) (by omega)).2 (by omega) (by omega)))
    rcases le_total (z.1 b) (z'.1 b) with e | e
    · exact key hz0 hz'0 e h1 hz'lt'
    · exact R.rel_symm _ _ _ (key hz'0 hz0 e hz'lt h2)
  have hdual : R.dualRel (φ.tetrahedron, χ.face) φ.far (x'.map σ) := by
    have hqr : Q.dual.rel (φ.tetrahedron, χ.face) (q.map σ) (r.map σ) :=
      rel_of_edge (σ.injective.ne hab) hca hcb (hsupp hq0) (hsupp hr0)
        (by simp; omega) fun x hx hqx hxr => by
          obtain ⟨hx0', hxb, hx'⟩ := hback hx
          simp only [Point.map_apply] at hqx hxr
          exact hx' ▸ (hw _ hx0' (by omega) (by omega)).1
    have hR : R.dual.rel (φ.tetrahedron, χ.face) (q.map σ) (r.map σ) := by
      rw [show R.dual = _ from Q.dual_fill _]
      exact ⟨hqr, hqP, hrP⟩
    rcases hflip with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [hfar, e]
    · exact hR
    · exact R.dual.rel_symm _ _ _ hR
  have := Crossing.IsOtherEnd.endFlip_eq (φ := χ) (ψ := ψ)
    ⟨hne, ht.symm, rfl, ht.symm ▸ hχn.symm ▸ hrel, ht.symm ▸ hf.symm ▸ hdual⟩
  rw [this]
  exact ⟨rfl, rfl⟩

include h in
/-- The crossings at new points are closed under the change of the end. -/
theorem endPerm_mem (φ : (Q.fillGap t q r).Crossing) :
    (Q.fillGap t q r).endPerm φ ∈ newCrossings Q t q r ↔ φ ∈ newCrossings Q t q r := by
  obtain ⟨-, ht, -, hrel, -⟩ := φ.isOtherEnd_endFlip
  have := h.mem_iff_of_rel hrel
  change φ.endFlip.near ∈ gapPoints g t q r φ.endFlip.tetrahedron ↔ _
  rw [ht]
  exact this.symm

/-- The crossings at new points are closed under the change of the tetrahedron. -/
theorem sheetPerm_mem (φ : (Q.fillGap t q r).Crossing) :
    (Q.fillGap t q r).sheetPerm φ ∈ newCrossings Q t q r ↔ φ ∈ newCrossings Q t q r :=
  (isGlueInvariant_gapPoints (g := g) t q r (φ.tetrahedron, φ.face) _ φ.onFace_near).symm

include h in
/-- **The birth adds a sphere.** -/
theorem isSpherical [Finite τ] (hs : Q.IsSpherical) : (Q.fillGap t q r).IsSpherical := by
  classical
  set R := Q.fillGap t q r
  have h₀ := h.endPerm_mem
  have h₁ : ∀ φ, R.sidePerm φ ∈ newCrossings Q t q r ↔ φ ∈ newCrossings Q t q r :=
    fun φ => Iff.rfl
  have h₂ := sheetPerm_mem (Q := Q) (t := t) (q := q) (r := r)
  rw [isSpherical_iff_defect] at hs ⊢
  unfold FlagMove.IsSpherical at hs ⊢
  rw [FlagMove.defect_eq_add h₀ h₁ h₂]
  -- the new crossings
  have hnew : FlagMove.IsSpherical (R.endPerm.subtypePerm h₀) (R.sidePerm.subtypePerm h₁)
      (R.sheetPerm.subtypePerm h₂) := by
    refine FlagMove.isSpherical_of_two_ends
      (FlagMove.isFlagSurface_subtypePerm R.isFlagSurface h₀ h₁ h₂)
      (fun φ => decide (φ.1.far ∈ pointClass g (t, q) φ.1.tetrahedron)) (fun φ => ?_)
      (fun φ => rfl) (fun φ => decide_eq_decide.2 ?_) fun φ => Subtype.ext ?_
    · obtain ⟨y, x, hx, hend⟩ := h.exists_otherEnd φ.2
      change decide (φ.1.endFlip.far ∈ pointClass g (t, q) φ.1.endFlip.tetrahedron) = _
      rw [(hend φ.1 rfl rfl rfl).2, φ.1.isOtherEnd_endFlip.2.1, ← decide_not]
      exact decide_eq_decide.2 hx
    · exact (isGlueInvariant_pointClass (g := g) (t, q) (φ.1.tetrahedron, φ.1.face) _
        φ.1.onFace_far).symm
    · obtain ⟨y, x, -, hend⟩ := h.exists_otherEnd φ.2
      obtain ⟨e1, e2⟩ := hend φ.1.sideFlip rfl rfl rfl
      obtain ⟨e1', e2'⟩ := hend φ.1 rfl rfl rfl
      refine Crossing.eq_sideFlip ?_ (e1.trans e1'.symm) (e2.trans e2'.symm) ?_
      · exact φ.1.sideFlip.isOtherEnd_endFlip.2.1.trans φ.1.isOtherEnd_endFlip.2.1.symm
      · change φ.1.sideFlip.endFlip.face ≠ φ.1.endFlip.face
        rw [φ.1.sideFlip.isOtherEnd_endFlip.2.2.1, φ.1.isOtherEnd_endFlip.2.2.1]
        exact φ.1.sideFlip_face_ne
  -- the old ones
  let K := newCrossings Q t q r
  have hkeep : ∀ φ : Q.Crossing, h.keep φ ∈ Kᶜ := fun φ hP => h.notMem_pts hP φ.near_mem
  let e : Q.Crossing ≃ (Kᶜ : Set R.Crossing) :=
    { toFun := fun φ => ⟨h.keep φ, hkeep φ⟩
      invFun := fun ψ => ⟨ψ.1.tetrahedron, ψ.1.face, ψ.1.near, ψ.1.far, ψ.1.onFace_near,
        ψ.1.onFace_far, ψ.1.adj, ((Q.mem_fill_pts _).1 ψ.1.near_mem).resolve_right ψ.2,
        fun hY => ψ.1.far_notMem ((Q.mem_fill_pts _).2 (Or.inl hY))⟩
      left_inv := fun φ => rfl
      right_inv := fun ψ => rfl }
  have hold := FlagMove.defect_congr e (r₀ := Q.endPerm) (r₁ := Q.sidePerm) (r₂ := Q.sheetPerm)
    (s₀ := R.endPerm.subtypePerm (FlagMove.apply_mem_compl_iff h₀))
    (s₁ := R.sidePerm.subtypePerm (FlagMove.apply_mem_compl_iff h₁))
    (s₂ := R.sheetPerm.subtypePerm (FlagMove.apply_mem_compl_iff h₂)) (fun φ => ?_)
    (fun φ => ?_) fun φ => Subtype.ext rfl
  · rw [hnew, ← hold, hs, add_zero]
  · refine Subtype.ext (Crossing.IsOtherEnd.endFlip_eq ?_).symm
    obtain ⟨hne, ht, ha, hrel, hdual⟩ := φ.isOtherEnd_endFlip
    refine ⟨fun e' => hne (e.injective (Subtype.ext e')), ht, ha, (Q.le_fill _).2 _ _ _ hrel, ?_⟩
    change R.dual.rel (φ.tetrahedron, φ.face) φ.far φ.endFlip.far
    rw [show R.dual = _ from Q.dual_fill _]
    exact ⟨hdual, fun hP => h.notMem_of_adj hP φ.adj.symm φ.near_mem,
      fun hP => h.notMem_of_adj (ht.symm ▸ hP : _ ∈ gapPoints g t q r φ.endFlip.tetrahedron)
        φ.endFlip.adj.symm φ.endFlip.near_mem⟩
  · exact Subtype.ext (Crossing.eq_sideFlip (φ := h.keep φ) (ψ := h.keep φ.sideFlip) rfl rfl rfl
      φ.sideFlip_face_ne)

end IsBirth

end State

end NormalSurfaces
