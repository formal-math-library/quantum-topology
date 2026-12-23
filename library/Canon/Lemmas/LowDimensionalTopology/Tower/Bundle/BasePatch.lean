/-
The trees of fans of a flag surface as a patchwork.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseSides
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Patchwork

/-!
# The patchwork of a cut surface

Forgetting the owners glues the charted trees of fans along their sides.  Off the marked spots a
point has one lift in a tree, and every tree with a lift has the same sides there.  The sides at
a vertex are the halves of the boundary edges.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.heads`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.exists_basePatchwork`: **the patchwork**.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ}

/-- The spot has cells of the flag alone. -/
def IsSpotOf (φ : Φ) (g : B.Spot) : Prop :=
  (∀ v, g.1 = some v → v = B.cellOf 0 φ) ∧ (∀ e, g.2.1 = some e → e = B.cellOf 1 φ) ∧
    (∀ f, g.2.2 = some f → f = B.cellOf 2 φ) ∧ g ≠ (none, none, none)

theorem IsSpotOf.componentOf_eq {φ ψ : Φ} {g : B.Spot} (h : IsSpotOf φ g) (h' : IsSpotOf ψ g) :
    B.componentOf φ = B.componentOf ψ := by
  obtain ⟨v | _, e | _, f | _⟩ := g
  all_goals first
    | exact FlagSurface.componentOf_eq ((h.1 _ rfl).symm.trans (h'.1 _ rfl))
    | exact FlagSurface.componentOf_eq ((h.2.1 _ rfl).symm.trans (h'.2.1 _ rfl))
    | exact FlagSurface.componentOf_eq ((h.2.2.1 _ rfl).symm.trans (h'.2.2.1 _ rfl))
    | exact absurd rfl h.2.2.2

namespace SplitForests

variable (S : B.SplitForests)

/-- The heads of the lists. -/
def heads (l : Bool × B.Component → List B.Point) : Set B.Spot :=
  {g | ∃ t a m, l t = a :: m ∧ g = a.1}

/-- A point of a side has the cells of a flag of the tree, and an owner only at cut edges. -/
theorem exists_flag_of_outer {t : Bool × B.Component} {z : Sym2 B.Point}
    (hz : z ∈ S.outerSides t) {u : B.Point} (hu : u ∈ z) :
    (∃ φ, B.componentOf φ = t.2 ∧ IsSpotOf φ u.1 ∧
      (t.1 = true → u.1 = (S.sideMid false φ).1 ∨ u.1 = (B.cornerMid φ).1)) ∧
      (u.2 = none ∨ u.1 ∈ S.cutSpots) := by
  obtain ⟨φ, hC, h⟩ := hz
  have hne := S.sf_ne φ
  refine ⟨⟨φ, hC, ?_⟩, ?_⟩ <;>
    rcases h with rfl | ⟨hb, ⟨hT, hF, rfl⟩ | ⟨hs, rfl⟩⟩ <;>
    rcases Sym2.mem_iff.1 hu with rfl | rfl <;>
    by_cases hT' : B.cellOf 1 φ ∈ S.T <;> by_cases hF' : B.cellOf 1 φ ∈ S.F <;>
    simp_all [IsSpotOf, sideMid, cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint, owner,
      cutSpots]

/-- The owner of a point next to an uncut one. -/
theorem owner_of_outer {t : Bool × B.Component} {w a : B.Point}
    (hz : s(w, a) ∈ S.outerSides t) (hw : w.1 ∉ S.cutSpots) :
    (t.1 = false ∧ a.1 ∈ S.cutSpots ∧ a.2 = w.1.1) ∨
      ((t.1 = true ∨ a.1 ∉ S.cutSpots) ∧ a.2 = none) := by
  obtain ⟨φ, hC, h⟩ := hz
  have hne := S.sf_ne φ
  rcases h with h | ⟨hb, ⟨hT, hF, h⟩ | ⟨hs, h⟩⟩ <;>
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases t with ⟨_ | _, C⟩ <;>
    by_cases hT' : B.cellOf 1 φ ∈ S.T <;> by_cases hF' : B.cellOf 1 φ ∈ S.F <;>
    simp_all [sideMid, cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint, owner, cutSpots]

/-- A side at a spot that is not cut is seen in every tree with that spot. -/
theorem exists_side_over {t t' : Bool × B.Component} {a b : B.Point}
    (hz : s(a, b) ∈ S.outerSides t') (ha : a.1 ∉ S.cutSpots) {z : Sym2 B.Point}
    (hz' : z ∈ S.outerSides t) {w : B.Point} (hw : w ∈ z) (e : w.1 = a.1) :
    ∃ c d, s(c, d) ∈ S.outerSides t ∧ c.1 = a.1 ∧ d.1 = b.1 := by
  obtain ⟨⟨ψ, hψ, hspot, htrue⟩, -⟩ := S.exists_flag_of_outer hz' hw
  obtain ⟨φ, -, h⟩ := hz
  have hmid : ∀ c, (S.sideMid c φ).1 = (S.sideMid false φ).1 := fun c => by
    by_cases hT : B.cellOf 1 φ ∈ S.T <;> simp [sideMid, hT, edgeMid]
  have hcomp : IsSpotOf φ a.1 → B.componentOf φ = t.2 := fun hφ =>
    (hφ.componentOf_eq (e ▸ hspot)).trans hψ
  rcases h with h | ⟨-, ⟨hT, hF, h⟩ | ⟨hs, h⟩⟩ <;>
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨S.sideMid t.1 φ, B.cornerMid φ, ⟨φ, hcomp (by
      by_cases hT : B.cellOf 1 φ ∈ S.T <;>
        simp [IsSpotOf, sideMid, hT, vertexMid, edgeMid]), .inl rfl⟩,
      (hmid _).trans (hmid _).symm, rfl⟩
  · exact ⟨B.cornerMid φ, S.sideMid t.1 φ, ⟨φ, hcomp (by simp [IsSpotOf, cornerMid]),
      .inl Sym2.eq_swap⟩, rfl, (hmid _).trans (hmid _).symm⟩
  · exact absurd ⟨rfl, _, rfl, hT, hF⟩ ha
  · exact absurd ⟨rfl, _, rfl, hT, hF⟩ ha
  all_goals
    have hfalse : t.1 = false := Bool.eq_false_iff.2 fun ht => by
      rcases htrue ht with h | h <;> rw [e] at h <;>
        by_cases hT : B.cellOf 1 ψ ∈ S.T <;>
          simp [sideMid, hT, vertexMid, edgeMid, edgePoint, vertexPoint, cornerMid] at h
  · exact ⟨B.vertexPoint φ, B.edgePoint (B.owner S.F φ) φ,
      ⟨φ, hcomp (by simp [IsSpotOf, vertexPoint]), .inr ⟨hfalse, .inr ⟨hs, rfl⟩⟩⟩,
      rfl, rfl⟩
  · exact ⟨B.edgePoint (B.owner S.F φ) φ, B.vertexPoint φ,
      ⟨φ, hcomp (by simp [IsSpotOf, edgePoint]),
        .inr ⟨hfalse, .inr ⟨hs, Sym2.eq_swap⟩⟩⟩, rfl, rfl⟩

/-- The ends of a side have different spots. -/
theorem fst_ne_of_outer {t : Bool × B.Component} {a b : B.Point}
    (hz : s(a, b) ∈ S.outerSides t) : a.1 ≠ b.1 := by
  obtain ⟨φ, hC, h⟩ := hz
  rcases h with h | ⟨hb, ⟨hT, hF, h⟩ | ⟨hs, h⟩⟩ <;>
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    by_cases hT' : B.cellOf 1 φ ∈ S.T <;>
    simp [sideMid, hT', cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint]

variable [DecidableEq B.Point]

/-- The points of a triangle of a tree. -/
def IsTreePoint (b : Bool) (φ : Φ) (a : B.Point) : Prop :=
  a = B.cornerMid φ ∨ a = S.sideMid b φ ∨
    (b = false ∧ (a = B.vertexPoint φ ∨
      (B.cellOf 1 φ ∉ S.T ∧ a = B.edgePoint (B.owner S.F φ) φ))) ∨
    (b = true ∧ (a = B.facePoint φ ∨ (B.cellOf 1 φ ∈ S.T ∧ a = B.edgePoint none φ)))

/-- A triangle of a tree has points of one flag. -/
theorem exists_flag_of_tree {t : Bool × B.Component} {σ : Finset B.Point}
    (h : σ ∈ S.treeTriangles t) :
    ∃ φ, B.componentOf φ = t.2 ∧ ∀ a ∈ σ, S.IsTreePoint t.1 φ a := by
  obtain ⟨_ | _, C⟩ := t <;> obtain ⟨φ, hφ, h⟩ := mem_iUnion₂.1 h <;>
    refine ⟨φ, hφ, fun a ha => ?_⟩ <;>
    by_cases hT : B.cellOf 1 φ ∈ S.T <;>
    simp [FanData.flagTriangles, vertexFan, faceFan, hT] at h <;>
    (try rcases h with rfl | rfl) <;> simp at ha <;>
    rcases ha with rfl | rfl | rfl <;>
    simp [IsTreePoint, sideMid, hT, vertexPoint, facePoint]

variable {S} in
omit [DecidableEq B.Point] in
/-- The spots of a tree point have the cells of its flag. -/
theorem IsTreePoint.isSpotOf {b : Bool} {φ : Φ} {a : B.Point} (h : S.IsTreePoint b φ a) :
    IsSpotOf φ a.1 := by
  rcases h with rfl | rfl | ⟨-, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl | ⟨-, rfl⟩⟩ <;>
    by_cases hT : B.cellOf 1 φ ∈ S.T <;>
    simp [IsSpotOf, sideMid, hT, cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint, facePoint]

variable {S} in
omit [DecidableEq B.Point] in
/-- Two points over one spot differ only by owners at a cut edge. -/
theorem IsTreePoint.eq_or_cut {b : Bool} {φ ψ : Φ} {a a' : B.Point} (h : S.IsTreePoint b φ a)
    (h' : S.IsTreePoint b ψ a') (e : a.1 = a'.1) :
    a = a' ∨ (b = false ∧ B.cellOf 1 φ ∉ S.T ∧ B.cellOf 1 φ ∉ S.F ∧
      B.cellOf 0 φ ≠ B.cellOf 0 ψ) := by
  rcases h with rfl | rfl | ⟨hb, rfl | ⟨hT, rfl⟩⟩ | ⟨hb, rfl | ⟨hT, rfl⟩⟩ <;>
    rcases h' with rfl | rfl | ⟨hb', rfl | ⟨hT', rfl⟩⟩ | ⟨hb', rfl | ⟨hT', rfl⟩⟩ <;>
    cases b <;> by_cases u : B.cellOf 1 φ ∈ S.T <;> by_cases u' : B.cellOf 1 ψ ∈ S.T <;>
    by_cases w : B.cellOf 1 φ ∈ S.F <;> by_cases w' : B.cellOf 1 ψ ∈ S.F <;>
    simp_all [sideMid, cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint, facePoint, owner,
      Prod.ext_iff]
  all_goals tauto

omit [DecidableEq B.Point] in
/-- Triangles that are not joined apart meet within a side of the first. -/
theorem exists_common_side {t t' : Bool × B.Component} {φ ψ : Φ} {σ σ' : Finset B.Point}
    (hC : B.componentOf φ = t.2) (hC' : B.componentOf ψ = t'.2)
    (h : ∀ a ∈ σ, S.IsTreePoint t.1 φ a) (h' : ∀ a ∈ σ', S.IsTreePoint t'.1 ψ a)
    (hne : ¬(t = t' ∧ ∀ a ∈ σ, ∀ a' ∈ σ', a.1 = a'.1 → a = a')) :
    ∃ p q, s(p, q) ∈ S.outerSides t ∧
      ∀ a ∈ σ, (∃ a' ∈ σ', a'.1 = a.1) → a = p ∨ a = q := by
  have hc : ∀ a ∈ σ, (∃ a' ∈ σ', a'.1 = a.1) → t.2 = t'.2 := fun a ha ⟨a', h2, e⟩ => by
    rw [← hC, ← hC']
    exact (h a ha).isSpotOf.componentOf_eq (e ▸ (h' a' h2).isSpotOf)
  by_cases htt : t = t'
  · subst htt
    obtain ⟨a₀, ha₀, a₁, ha₁, e₀, hne₀⟩ : ∃ a ∈ σ, ∃ a' ∈ σ', a.1 = a'.1 ∧ a ≠ a' := by
      by_contra g
      push Not at g
      exact hne ⟨rfl, g⟩
    obtain ⟨hb, hT, hF, hv⟩ := ((h a₀ ha₀).eq_or_cut (h' a₁ ha₁) e₀).resolve_left hne₀
    refine ⟨_, _, ⟨φ, hC, .inr ⟨hb, .inl ⟨hT, hF, rfl⟩⟩⟩, fun a ha ha' => ?_⟩
    obtain ⟨a', h2, e⟩ := ha'
    have u := h a ha
    have hv' : a.1.1 ≠ some (B.cellOf 0 φ) := fun g =>
      hv ((h' a' h2).isSpotOf.1 _ (by rw [e, g]))
    rw [hb] at u
    rcases u with rfl | rfl | ⟨-, rfl | ⟨-, rfl⟩⟩ | ⟨g, -⟩
    · exact absurd rfl hv'
    · exact .inr (by simp [sideMid, hT])
    · exact absurd rfl hv'
    · exact .inl rfl
    · cases g
  · refine ⟨S.sideMid t.1 φ, B.cornerMid φ, ⟨φ, hC, .inl rfl⟩, fun a ha ha' => ?_⟩
    have hb : t.1 ≠ t'.1 := fun e => htt (Prod.ext e (hc a ha ha'))
    obtain ⟨a', h2, e⟩ := ha'
    rcases h a ha with rfl | rfl | u | u
    · exact .inr rfl
    · exact .inl rfl
    all_goals
      rcases u with ⟨hu, rfl | ⟨hT, rfl⟩⟩ <;>
        rcases h' a' h2 with rfl | rfl | ⟨hu', rfl | ⟨hT', rfl⟩⟩ | ⟨hu', rfl | ⟨hT', rfl⟩⟩
    all_goals first
      | exact absurd (hu.trans hu'.symm) hb
      | (simp [edgePoint] at e; simp [e, hT] at hT')
      | (by_cases u₁ : B.cellOf 1 ψ ∈ S.T <;>
          simp [sideMid, u₁, cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint,
            facePoint] at e)

/-- A tree's triangles are injective over the spots. -/
theorem injOn_fst {t : Bool × B.Component} {σ : Finset B.Point} (h : σ ∈ S.treeTriangles t) :
    InjOn Prod.fst (σ : Set B.Point) := fun a ha a' ha' e => by
  obtain ⟨φ, -, hσ⟩ := S.exists_flag_of_tree h
  exact ((hσ a ha).eq_or_cut (hσ a' ha') e).resolve_right fun g => g.2.2.2 rfl

/-- Every side is a side of a triangle. -/
theorem exists_triangle_of_outer {t : Bool × B.Component} {a b : B.Point}
    (h : s(a, b) ∈ S.outerSides t) : ∃ σ ∈ S.treeTriangles t, a ∈ σ ∧ b ∈ σ := by
  suffices ∃ σ ∈ S.treeTriangles t, ∀ u ∈ s(a, b), u ∈ σ by
    obtain ⟨σ, hσ, hu⟩ := this
    exact ⟨σ, hσ, hu a (by simp), hu b (by simp)⟩
  obtain ⟨_ | _, C⟩ := t <;> obtain ⟨φ, hC, h⟩ := h
  · rcases h with h | ⟨-, ⟨hT, -, h⟩ | ⟨hs, h⟩⟩ <;> simp only [h]
    · by_cases hT : B.cellOf 1 φ ∈ S.T
      · exact ⟨_, mem_iUnion₂.2 ⟨φ, hC, by simp [FanData.flagTriangles, vertexFan, hT]; rfl⟩,
          by simp [sideMid, hT]⟩
      · exact ⟨_, mem_iUnion₂.2 ⟨φ, hC, by
          simp only [FanData.flagTriangles, vertexFan, if_neg hT]; exact .inr rfl⟩,
          by simp [sideMid, hT]⟩
    · exact ⟨_, mem_iUnion₂.2 ⟨φ, hC, by
        simp only [FanData.flagTriangles, vertexFan, if_neg hT]; exact .inl rfl⟩, by simp⟩
    · have hT : B.cellOf 1 φ ∉ S.T := fun h => S.sf_ne φ h hs
      exact ⟨_, mem_iUnion₂.2 ⟨φ, hC, by
        simp only [FanData.flagTriangles, vertexFan, if_neg hT]; exact .inl rfl⟩,
        by simp [vertexPoint]⟩
  · rcases h with h | ⟨h, -⟩
    · simp only [h]
      by_cases hT : B.cellOf 1 φ ∈ S.T
      · exact ⟨_, mem_iUnion₂.2 ⟨φ, hC, by
          simp only [FanData.flagTriangles, faceFan, if_pos hT]; exact .inr rfl⟩,
          by simp [sideMid, hT]⟩
      · exact ⟨_, mem_iUnion₂.2 ⟨φ, hC, by
          simp only [FanData.flagTriangles, faceFan, if_neg hT]; rfl⟩, by simp [sideMid, hT]⟩
    · cases h

variable [Finite Φ] [Fintype B.Point] [DecidableEq B.Spot]

/-- **The patchwork of a cut surface**: the trees glued by forgetting owners, and its sides at
the vertices and at the middles of uncut boundary edges. -/
theorem exists_basePatchwork [DecidableEq (Bool × B.Component)] (hc : B.HasUniqueCorners)
    (P₀ : Set B.Spot) (hP₀ : S.cutSpots ⊆ P₀) :
    ∃ l : Bool × B.Component → List B.Point,
      IsPatchwork Prod.fst S.treeTriangles l (P₀ ∪ heads l) ∧
      (∀ φ, B.sf φ = φ → {(B.vertexPoint φ).1, (B.edgePoint none φ).1} ∈ geoSides Prod.fst l) ∧
      (∀ s ∈ geoSides Prod.fst l, ∀ v : B.Cell 0, (some v, none, none) ∈ s →
        ∃ φ, B.sf φ = φ ∧ B.cellOf 0 φ = v ∧ s = {(B.vertexPoint φ).1, (B.edgePoint none φ).1}) ∧
      (∀ s ∈ geoSides Prod.fst l, ∀ φ, B.sf φ = φ → (B.edgePoint none φ).1 ∈ s →
        B.cellOf 1 φ ∈ S.F →
          ∃ ψ, B.sf ψ = ψ ∧ B.cellOf 1 ψ = B.cellOf 1 φ ∧
            s = {(B.vertexPoint ψ).1, (B.edgePoint none ψ).1}) := by
  classical
  choose l hnd hlen hsides hchart using S.exists_treeList hc
  set P := P₀ ∪ heads l
  have hP : S.cutSpots ⊆ P := hP₀.trans subset_union_left
  have hflag : ∀ t, ∀ w ∈ l t, ∃ z ∈ S.outerSides t, w ∈ z := fun t w hw => by
    simpa only [hsides] using exists_cyclicSide hw
  have hnone : ∀ t, ∀ w ∈ l t, w.1 ∉ P → w.2 = none := fun t w hw hwP => by
    obtain ⟨z, hz, hwz⟩ := hflag t w hw
    exact (S.exists_flag_of_outer hz hwz).2.resolve_right fun h => hwP (hP h)
  have huniq : ∀ t, ∀ w ∈ l t, ∀ w' ∈ l t, w.1 = w'.1 → w.1 ∉ P → w = w' :=
    fun t w hw w' hw' e hwP =>
      Prod.ext e ((hnone t w hw hwP).trans (hnone t w' hw' (e ▸ hwP)).symm)
  have hmem : ∀ {t a b}, s(a, b) ∈ cyclicSides (l t) → a ∈ l t := fun {t a b} h => by
    obtain ⟨e, he, hab⟩ := h
    obtain ⟨h1, h2⟩ := mem_of_mem_closedSides he
    rcases Sym2.eq_iff.1 hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h1, h2]
  have hglue : IsGluedLists Prod.fst l P :=
    { nodup := hnd
      three_le := hlen
      head_mem := fun t a m h => .inr ⟨t, a, m, h, rfl⟩
      ne := fun t a b h => S.fst_ne_of_outer (t := t) (hsides t ▸ h)
      unique := huniq
      complete := fun t t' w hw hwP a b h e => by
        obtain ⟨z, hz, hwz⟩ := hflag t w hw
        rw [hsides] at h
        have ha : a.1 ∉ P := e ▸ hwP
        obtain ⟨c, d, hcd, hc, hd⟩ :=
          S.exists_side_over h (fun g => ha (hP g)) hz hwz e.symm
        rw [← hsides] at hcd
        obtain rfl := huniq t w hw c (hmem hcd) (e.symm.trans hc.symm) hwP
        exact ⟨d, hcd, hd⟩
      back := fun t w a b hwP ha hb e => by
        rw [hsides] at ha hb
        have hw : w.1 ∉ S.cutSpots := fun g => hwP (hP g)
        refine Prod.ext e ?_
        rcases S.owner_of_outer ha hw with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ <;>
          rcases S.owner_of_outer hb hw with ⟨g1, g2, g3⟩ | ⟨g1, g3⟩
        · exact h3.trans g3.symm
        · rw [h1, ← e] at g1
          simp [h2] at g1
        · rw [g1, e] at h1
          simp [g2] at h1
        · exact h3.trans g3.symm }
  have hedge : ∀ {t : Bool × B.Component} {p q : B.Point}, s(p, q) ∈ S.outerSides t →
      ({p, q} : Finset B.Point) ∈ closedEdges (l t) := fun {t p q} h => by
    rw [← hsides] at h
    obtain ⟨e, he, hpq⟩ := h
    refine ⟨e, he, ?_⟩
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Finset.pair_comm _ _]
  refine ⟨l, ⟨hglue, hchart, fun t s hs => ?_, fun t σ => S.injOn_fst, fun t t' σ hσ σ' hσ' => ?_⟩,
    fun φ hs => ?_, ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := hs
    obtain ⟨σ, hσ, h1, h2⟩ :=
      S.exists_triangle_of_outer (t := t) (hsides t ▸ ⟨e, he, rfl⟩ : s(e.1, e.2) ∈ _)
    exact ⟨σ, hσ, Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2)⟩
  · obtain ⟨φ, hC, h⟩ := S.exists_flag_of_tree hσ
    obtain ⟨ψ, hC', h'⟩ := S.exists_flag_of_tree hσ'
    by_cases hj : t = t' ∧ ∀ a ∈ σ, ∀ a' ∈ σ', a.1 = a'.1 → a = a'
    · exact .inl hj
    obtain ⟨p, q, hpq, hsub⟩ := S.exists_common_side hC hC' h h' hj
    obtain ⟨p', q', hpq', hsub'⟩ := S.exists_common_side hC' hC h' h fun g =>
      hj ⟨g.1.symm, fun a ha a' ha' e => (g.2 a' ha' a ha e.symm).symm⟩
    exact .inr ⟨⟨_, hedge hpq, fun a ha ha' => by
      simpa using hsub a ha (Finset.mem_image.1 ha')⟩,
      ⟨_, hedge hpq', fun a ha ha' => by
      simpa using hsub' a ha (Finset.mem_image.1 ha')⟩⟩
  · exact ⟨(false, B.componentOf φ), B.vertexPoint φ, B.edgePoint (B.owner S.F φ) φ,
      hsides _ ▸ ⟨φ, rfl, .inr ⟨rfl, .inr ⟨hs, rfl⟩⟩⟩, rfl⟩
  · rintro s ⟨t, a, b, hab, rfl⟩ v hv
    rw [hsides] at hab
    obtain ⟨φ, -, h⟩ := hab
    rcases h with h | ⟨-, ⟨hT, hF, h⟩ | ⟨hs, h⟩⟩ <;>
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      by_cases hT' : B.cellOf 1 φ ∈ S.T <;>
      simp [sideMid, hT', cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint] at hv
    all_goals exact ⟨φ, hs, hv.symm, by first | rfl | exact Finset.pair_comm _ _⟩
  · rintro s ⟨t, a, b, hab, rfl⟩ φ₀ hs₀ hv hF₀
    rw [hsides] at hab
    obtain ⟨φ, -, h⟩ := hab
    rcases h with h | ⟨-, ⟨hT, hF, h⟩ | ⟨hs, h⟩⟩ <;>
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      by_cases hT' : B.cellOf 1 φ ∈ S.T <;>
      simp [sideMid, hT', cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint] at hv
    all_goals first
      | exact ⟨φ, hs, hv.symm, by first | rfl | exact Finset.pair_comm _ _⟩
      | exact absurd (hv ▸ hF₀) hF

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
