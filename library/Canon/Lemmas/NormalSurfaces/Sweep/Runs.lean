/-
The points at one place on an edge.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Moves
import Canon.Lemmas.NormalSurfaces.Pattern.Edges
import Canon.Lemmas.NormalSurfaces.Pattern.EndRuns
import Canon.Lemmas.NormalSurfaces.Sweep.Stage

/-!
# The points at one place on an edge

The points of order `N` that stand at the place of an inner point form an interval of its edge.
The two points bounding it stand at neighbouring vertices, which differ, and these are the only
vertices next to it along the edges of the gluing.  The points at one vertex are the glued copies
of one such interval.

## Main results

* `NormalSurfaces.SweptSkeleton.exists_run`: the interval and its two ends.
* `NormalSurfaces.SweptSkeleton.gapPoints_eq_vertexPoints`: all points at its vertex.
-/

namespace NormalSurfaces

variable {τ : Type} {V : Type*} {g : TetrahedralGluing τ} {N : ℕ}
  (D : SweptSkeleton g N V)

namespace SweptSkeleton

/-- The points at a vertex. -/
def vertexPoints (w : V) (t : τ) : Set (Point N) :=
  {p | D.proj t (D.pos t p) = w}

/-- The points at a vertex respect the gluing. -/
theorem isGlueInvariant_vertexPoints (w : V) : IsGlueInvariant g (D.vertexPoints w) :=
  fun f p hp => by simp [vertexPoints, D.proj_pos_map f p hp]

/-- Glued points stand at one vertex. -/
theorem proj_eq_of_mem_pointClass {t t' : τ} {p q : Point N} (h : q ∈ pointClass g (t, p) t') :
    D.proj t' (D.pos t' q) = D.proj t (D.pos t p) := by
  have : ∀ u v : τ × Point N, Relation.EqvGen (PointGlued g) u v →
      D.proj v.1 (D.pos v.1 v.2) = D.proj u.1 (D.pos u.1 u.2) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨a, ha, rfl⟩ := h
      exact D.proj_pos_map (u.1, a) u.2 ha
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih'.trans ih
  exact this _ _ h

variable {D}

/-- Points at one place lie on the same faces. -/
theorem onFace_iff_of_pos_eq {t : τ} {p q : Point N} (h : D.pos t p = D.pos t q) (c : Fin 4) :
    p.OnFace c ↔ q.OnFace c :=
  (D.pos_eq_zero_iff t p c).symm.trans (h ▸ D.pos_eq_zero_iff t q c)

/-- An interval of an edge at whose ends the place changes, and inside which it stays. -/
structure IsRun (D : SweptSkeleton g N V) (t : τ) (q p r : Point N) : Prop where
  /-- The point lies inside. -/
  between : Point.StrictBetween q p r
  /-- The inside is the place of the point. -/
  pos_iff : ∀ x, Point.StrictBetween q x r ↔ D.pos t x = D.pos t p

/-- A run may be read from its other end. -/
theorem IsRun.symm {t : τ} {q p r : Point N} (h : D.IsRun t q p r) : D.IsRun t r p q :=
  ⟨h.between.symm, fun x => ⟨fun e => (h.pos_iff x).1 e.symm, fun e => ((h.pos_iff x).2 e).symm⟩⟩

/-- The ends of a run are at other places. -/
theorem IsRun.pos_ne {t : τ} {q p r : Point N} (h : D.IsRun t q p r) :
    D.pos t r ≠ D.pos t p := fun e =>
  (Point.strictBetween_iff.1 ((h.pos_iff r).2 e)).2.2 rfl

/-- **The points at the place of an inner point form a run.** -/
theorem exists_run {t : τ} {p : Point N} (hp : ∀ c, p.1 c ≠ N + 1) :
    ∃ q r, D.IsRun t q p r := by
  classical
  obtain ⟨a, b, h0⟩ := p.2.2
  have hab : a ≠ b := by
    rintro rfl
    have := p.2.1
    rw [Finset.sum_eq_single a (fun c _ hc => h0 c hc hc) (by simp)] at this
    exact hp a this
  -- the first change of place towards one end of the edge
  have side : ∀ {a b : Fin 4}, a ≠ b → (∀ c, c ≠ a → c ≠ b → p.1 c = 0) →
      ∃ r : Point N, (∀ c, c ≠ a → c ≠ b → r.1 c = 0) ∧ p.1 b < r.1 b ∧
        D.pos t r ≠ D.pos t p ∧ ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) →
          p.1 b ≤ x.1 b → x.1 b < r.1 b → D.pos t x = D.pos t p := by
    intro a b hab h0
    have hsum := Point.weight_add hab h0
    have hpa : p.1 a ≠ 0 := fun e => hp b (by omega)
    have hex : ∃ k, ∃ r : Point N, (∀ c, c ≠ a → c ≠ b → r.1 c = 0) ∧ r.1 b = k ∧
        p.1 b < k ∧ D.pos t r ≠ D.pos t p := by
      refine ⟨N + 1, Point.corner N b, fun c _ hc => Pi.single_eq_of_ne hc _,
        Pi.single_eq_same b _, by have := hp b; have := p.le_succ b; omega, fun e => hpa ?_⟩
      rw [← D.pos_eq_zero_iff t p a, ← e, D.pos_eq_zero_iff]
      exact Pi.single_eq_of_ne hab _
    obtain ⟨r, hr0, hrb, hlt, hne⟩ := Nat.find_spec hex
    refine ⟨r, hr0, hrb ▸ hlt, hne, fun x hx h1 h2 => by_contra fun h => ?_⟩
    refine Nat.find_min hex (hrb ▸ h2) ⟨x, hx, rfl, lt_of_le_of_ne h1 fun e => h ?_, h⟩
    rw [Point.eq_of_edge hab hx h0 e.symm]
  obtain ⟨r, hr0, hpr, hrne, hr⟩ := side hab h0
  obtain ⟨q, hq0', hpq, hqne, hq⟩ := side hab.symm fun c h h' => h0 c h' h
  have hq0 : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := fun c h h' => hq0' c h' h
  have hsum := Point.weight_add hab h0
  have hsq := Point.weight_add hab hq0
  have hbetween : Point.StrictBetween q p r :=
    ⟨a, b, hab, fun c h h' => ⟨hq0 c h h', h0 c h h', hr0 c h h'⟩, by omega, hpr⟩
  refine ⟨q, r, hbetween, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨u, v, huv, h0', h1, h2⟩
    have hx0 : ∀ c, c ≠ a → c ≠ b → x.1 c = 0 := fun c hca hcb => by
      by_cases hu : c = u
      · subst hu
        have h' := Point.weight_add huv fun d h h' => (h0' d h h').1
        have := Point.weight_add huv fun d h h' => (h0' d h h').2.1
        have h'' := hq0 c hca hcb
        omega
      by_cases hv : c = v
      · subst hv
        have := hr0 c hca hcb
        omega
      exact (h0' c hu hv).2.1
    have hsx := Point.weight_add hab hx0
    rcases le_total (p.1 b) (x.1 b) with h | h
    · refine hr x hx0 h ?_
      have hua : u = a ∨ u = b := by
        by_contra e
        simp only [not_or] at e
        have := hq0 u e.1 e.2
        have := Point.weight_add huv fun d h h' => (h0' d h h').1
        have := Point.weight_add huv fun d h h' => (h0' d h h').2.1
        omega
      have hva : v = a ∨ v = b := by
        by_contra e
        simp only [not_or] at e
        have := hr0 v e.1 e.2
        omega
      rcases hua with rfl | rfl <;> rcases hva with rfl | rfl <;>
        first
          | exact absurd rfl huv
          | omega
    · refine hq x (fun c h h' => hx0 c h' h) (by omega) ?_
      have hsr := Point.weight_add hab hr0
      have hua : u = a ∨ u = b := by
        by_contra e
        simp only [not_or] at e
        have := hq0 u e.1 e.2
        have := Point.weight_add huv fun d h h' => (h0' d h h').1
        have := Point.weight_add huv fun d h h' => (h0' d h h').2.1
        omega
      have hva : v = a ∨ v = b := by
        by_contra e
        simp only [not_or] at e
        have := hr0 v e.1 e.2
        omega
      rcases hua with rfl | rfl <;> rcases hva with rfl | rfl <;>
        first
          | exact absurd rfl huv
          | omega
  · -- a chain of neighbours at one place cannot pass an end
    induction D.pos_connected t p x hx.symm with
    | refl => exact hbetween
    | @tail y z hpy hyz ih =>
      have hy := ih (hyz.2.symm.trans hx)
      obtain ⟨u, v, huv, h0', h1, h2⟩ := id hy
      obtain ⟨hz0, hz1, hz2⟩ := hyz.1.onEdge huv h0' h1 h2
      refine Point.strictBetween_iff.2 ⟨⟨u, v, huv, fun c h h' =>
        ⟨(h0' c h h').1, hz0 c h h', (h0' c h h').2.2⟩, hz1, hz2⟩, fun e => ?_, fun e => ?_⟩
      · exact hqne (e ▸ hx)
      · exact hrne (e ▸ hx)

/-- Beside an end of a run is a point at its place. -/
theorem IsRun.exists_adj {t : τ} {q p r : Point N} (h : D.IsRun t q p r) :
    ∃ x, D.pos t x = D.pos t p ∧ x.Adj r := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h.between
  have hsq := Point.weight_add hab fun c ha hb => (h0 c ha hb).1
  have hsr := Point.weight_add hab fun c ha hb => (h0 c ha hb).2.2
  have hsp := Point.weight_add hab fun c ha hb => (h0 c ha hb).2.1
  obtain ⟨x, hrx, hx0, hxa⟩ := Point.exists_adj_of_lt hab.symm
    (fun c hb ha => (h0 c ha hb).2.2) (by omega)
  have hx0' : ∀ c, c ≠ a → c ≠ b → x.1 c = 0 := fun c ha hb => hx0 c hb ha
  have hsx := Point.weight_add hab hx0'
  exact ⟨x, (h.pos_iff x).1 ⟨a, b, hab, fun c ha hb => ⟨(h0 c ha hb).1, hx0' c ha hb,
    (h0 c ha hb).2.2⟩, by omega, by omega⟩, hrx.symm⟩

/-- The place of a run and those at its ends are joined in the tetrahedron. -/
theorem IsRun.cell_adj {t : τ} {q p r : Point N} (h : D.IsRun t q p r) :
    (D.cell t).Adj (D.pos t p) (D.pos t r) := by
  obtain ⟨x, hx, hxr⟩ := h.exists_adj
  exact hx ▸ (D.pos_adj t x r hxr).resolve_left fun e => h.pos_ne (e.symm.trans hx)

/-- The vertices at the ends of a run differ from its own, and from each other, and are the only
ones next to it along the edges. -/
theorem IsRun.neighbours {t : τ} {q p r : Point N} (h : D.IsRun t q p r) :
    D.proj t (D.pos t r) ≠ D.proj t (D.pos t p) ∧
      D.proj t (D.pos t q) ≠ D.proj t (D.pos t r) ∧
        ∀ t' (a b : Point N), a.Adj b → D.proj t' (D.pos t' a) = D.proj t (D.pos t p) →
          D.proj t' (D.pos t' b) ≠ D.proj t (D.pos t p) →
            D.proj t' (D.pos t' b) = D.proj t (D.pos t q) ∨
              D.proj t' (D.pos t' b) = D.proj t (D.pos t r) := by
  obtain ⟨x, hx, hxr⟩ := h.exists_adj
  refine ⟨fun e => (D.adj_proj t _ _ ((D.pos_adj t x r hxr).resolve_left
    (hx.trans_ne h.pos_ne.symm))).ne (hx.symm ▸ e.symm), D.two_neighbours t q p r
      (Point.strictBetween_iff.1 h.between).1 h.symm.pos_ne h.pos_ne.symm fun y hy => ?_⟩
  by_cases hq : y = q
  · exact .inl (hq ▸ rfl)
  by_cases hr : y = r
  · exact .inr (.inr (hr ▸ rfl))
  exact .inr (.inl ((h.pos_iff y).1 (Point.strictBetween_iff.2 ⟨hy, hq, hr⟩)))

/-- A face through an inner point holds the ends of its run. -/
theorem IsRun.onFace {t : τ} {q p r : Point N} (h : D.IsRun t q p r) {c : Fin 4}
    (hc : p.OnFace c) : q.OnFace c ∧ r.OnFace c :=
  h.between.onFace hc

/-- **The points at the vertex of a run are the points of its gap.** -/
theorem gapPoints_eq_vertexPoints {t : τ} {q p r : Point N} (h : D.IsRun t q p r) :
    gapPoints g t q r = D.vertexPoints (D.proj t (D.pos t p)) := by
  funext s
  ext x
  simp only [gapPoints, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, hy, hx⟩
    show D.proj s (D.pos s x) = D.proj t (D.pos t p)
    rw [D.proj_eq_of_mem_pointClass hx, (h.pos_iff y).1 hy]
  · intro hx
    have hp : ∀ c, p.1 c ≠ N + 1 :=
      Point.Between.inner (Point.strictBetween_iff.1 h.between).1
        (Point.strictBetween_iff.1 h.between).2.1.symm
        (Point.strictBetween_iff.1 h.between).2.2.symm
    obtain ⟨p', hp', hxp⟩ := D.proj_eq t s p x hp hx.symm
    exact ⟨p', (h.pos_iff p').2 hp', hxp⟩

/-- No two points of a run are glued. -/
theorem IsRun.eq_of_mem_pointClass {t : τ} {q p r x y : Point N} (h : D.IsRun t q p r)
    (hx : Point.StrictBetween q x r) (hy : Point.StrictBetween q y r)
    (hxy : y ∈ pointClass g (t, x) t) : y = x := by
  obtain ⟨σ, rfl, hq, hr, -⟩ := exists_map_of_mem_pointClass hx hxy
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hx
  have hsq := Point.weight_add hab fun c ha hb => (h0 c ha hb).1
  have hsx := Point.weight_add hab fun c ha hb => (h0 c ha hb).2.1
  have hsr := Point.weight_add hab fun c ha hb => (h0 c ha hb).2.2
  have hqr : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 ∧ r.1 c = 0 :=
    fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩
  obtain ⟨hy0, hy1, hy2⟩ := hy.of_edge hab hqr (h1.trans h2)
  have hin : ∀ c, x.1 c ≠ 0 → σ c = a ∨ σ c = b := fun c hc => by
    by_contra e
    simp only [not_or] at e
    exact hc (by simpa using hy0 _ e.1 e.2)
  by_cases hsb : σ b = b
  · exact Point.eq_of_edge hab hy0 (fun c ha hb => (h0 c ha hb).2.1)
      (by rw [← Point.map_apply σ x b, hsb])
  have hσb : σ b = a := (hin b (by omega)).resolve_right hsb
  have hσa : σ a = b :=
    (hin a (by omega)).resolve_left fun e => hab (σ.injective (e.trans hσb.symm))
  have himg : ∀ z : Point N, (∀ c, c ≠ a → c ≠ b → z.1 c = 0) →
      (∀ c, c ≠ a → c ≠ b → (z.map σ).1 c = 0) ∧ (z.map σ).1 b = z.1 a := fun z hz =>
    ⟨fun c ha hb => hz _ (fun e => hb (by rw [← σ.apply_symm_apply c, e, hσa]))
      (fun e => ha (by rw [← σ.apply_symm_apply c, e, hσb])),
      by rw [← hσa]; exact Point.map_apply σ z a⟩
  obtain ⟨hq0, hqb⟩ := himg q fun c ha hb => (h0 c ha hb).1
  obtain ⟨hr0, hrb⟩ := himg r fun c ha hb => (h0 c ha hb).2.2
  obtain ⟨-, hxb⟩ := himg x fun c ha hb => (h0 c ha hb).2.1
  -- the glued ends are not inside the run
  have hout : ∀ z z' : Point N, z'.map σ = z → (∀ c, c ≠ a → c ≠ b → z.1 c = 0) →
      z ∈ pointClass g (t, z') t → D.proj t (D.pos t z') ≠ D.proj t (D.pos t p) →
        ¬(q.1 b < z.1 b ∧ z.1 b < r.1 b) := fun z z' _ hz hzz hne e => hne (by
    rw [← D.proj_eq_of_mem_pointClass hzz, (h.pos_iff z).1 ⟨a, b, hab,
      fun c ha hb => ⟨(hqr c ha hb).1, hz c ha hb, (hqr c ha hb).2⟩, e.1, e.2⟩])
  have oq := hout _ q rfl hq0 hq h.symm.neighbours.1
  have or' := hout _ r rfl hr0 hr h.neighbours.1
  refine absurd ?_ h.neighbours.2.1
  rw [← D.proj_eq_of_mem_pointClass hq, Point.eq_of_edge hab hq0
    (fun c ha hb => (h0 c ha hb).2.2) (by omega)]

end SweptSkeleton

end NormalSurfaces
