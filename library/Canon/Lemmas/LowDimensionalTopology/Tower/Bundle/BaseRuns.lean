/-
The stretches along the boundary of a patched flag surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RefinedFlags
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StretchMap

/-!
# Stretches along the boundary

A boundary point off the marked points has sides on the boundary alone, and a stretch with points
inside has no marked point, so a stretch with a side on the boundary lies on it as a whole.  If
the marks of boundary cells agree along sides without marked points, the places of the marked
boundary points are a union of faces of the sides between the corners.  Two marked vertices next
to one spot are ends of one edge of the boundary.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.IsNextSpot`, `FlagSurface.markedSpots`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.eq_of_isNextSpot`, `FlagSurface.exists_markedEdges`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ N : Type} {B : FlagSurface Φ} {P : Set B.Spot} {l : N → List B.Point}

/-- A spot at or next to a vertex among the corners. -/
def IsNextSpot (P : Set B.Spot) (l : N → List B.Point) (φ : Φ) (g : B.Spot) : Prop :=
  g = (B.vertexPoint φ).1 ∨ ∃ t a b, s(a, b) ∈ cyclicSides (corners Prod.fst l P t) ∧
    a.1 = (B.vertexPoint φ).1 ∧ b.1 = g

/-- A spot next to a marked vertex is the edge of a side of the boundary. -/
theorem IsNextSpot.eq_or_exists [DecidableEq B.Spot] (hl : IsGluedLists Prod.fst l P)
    (hvertex : ∀ s ∈ geoSides Prod.fst l, ∀ v : B.Cell 0, (some v, none, none) ∈ s →
      ∃ φ, B.sf φ = φ ∧ B.cellOf 0 φ = v ∧ s = {(B.vertexPoint φ).1, (B.edgePoint none φ).1})
    {φ : Φ} (hφ : (B.vertexPoint φ).1 ∈ P) {g : B.Spot} (h : IsNextSpot P l φ g) :
    g = (B.vertexPoint φ).1 ∨
      ∃ ψ, B.cellOf 0 ψ = B.cellOf 0 φ ∧ g = (B.edgePoint none ψ).1 := by
  rcases h with h | ⟨t, a, b, hs, ha, rfl⟩
  · exact .inl h
  have hne := hl.corners_ne hs
  have hside : s(a, b) ∈ cyclicSides (l t) := by
    obtain ⟨e, he, hse⟩ := hs
    obtain ⟨m, hr⟩ := hl.exists_run_of_corners he
    obtain rfl : m = [] := by
      by_contra hm
      obtain ⟨h1, h2⟩ := hr.notMem_ends hm
      rcases Sym2.eq_iff.1 hse with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [h1 (ha ▸ hφ), h2 (ha ▸ hφ)]
    rw [hse]
    exact IsPath.side (A := []) (by simpa using hr.path)
  obtain ⟨ψ, -, hψ, he⟩ := hvertex {a.1, b.1} ⟨t, a, b, hside, rfl⟩ (B.cellOf 0 φ)
    (by rw [ha]; exact Finset.mem_insert_self _ _)
  refine .inr ⟨ψ, hψ, ?_⟩
  have hb : b.1 ∈ ({(B.vertexPoint ψ).1, (B.edgePoint none ψ).1} : Finset B.Spot) := by
    rw [← he]; simp
  rcases Finset.mem_insert.1 hb with hb | hb
  · refine absurd ?_ hne
    show a.1 = b.1
    rw [ha, hb]
    simp [vertexPoint, hψ]
  · exact Finset.mem_singleton.1 hb

/-- Two marked vertices at or next to one spot are one. -/
theorem eq_of_isNextSpot [DecidableEq B.Spot] (hl : IsGluedLists Prod.fst l P)
    (hvertex : ∀ s ∈ geoSides Prod.fst l, ∀ v : B.Cell 0, (some v, none, none) ∈ s →
      ∃ φ, B.sf φ = φ ∧ B.cellOf 0 φ = v ∧ s = {(B.vertexPoint φ).1, (B.edgePoint none φ).1})
    {φ φ' : Φ}
    (hlab : ∀ ψ ψ', B.cellOf 0 ψ = B.cellOf 0 φ → B.cellOf 0 ψ' = B.cellOf 0 φ' →
      B.cellOf 1 ψ = B.cellOf 1 ψ' → B.cellOf 0 φ = B.cellOf 0 φ')
    (hφ : (B.vertexPoint φ).1 ∈ P) (hφ' : (B.vertexPoint φ').1 ∈ P) {g : B.Spot}
    (h : IsNextSpot P l φ g) (h' : IsNextSpot P l φ' g) : B.cellOf 0 φ = B.cellOf 0 φ' := by
  rcases h.eq_or_exists hl hvertex hφ with e | ⟨ψ, hψ, e⟩ <;>
    rcases h'.eq_or_exists hl hvertex hφ' with e' | ⟨ψ', hψ', e'⟩ <;> rw [e] at e'
  · simpa [vertexPoint] using e'
  · simp [vertexPoint, edgePoint] at e'
  · simp [vertexPoint, edgePoint] at e'
  · exact hlab ψ ψ' hψ hψ' (by simpa [edgePoint] using e')

/-- The boundary points marked by `C`, on spots. -/
def markedSpots [Fintype B.Spot] [DecidableEq B.Spot] (C : Set B.CellPoint) :
    Set (B.Spot → ℝ) :=
  {z | ∃ φ, B.sf φ = φ ∧
    z ∈ weightsOn {(B.vertexPoint φ).1, (B.edgePoint none φ).1} ∧
    (z (B.vertexPoint φ).1 ≠ 0 → (⟨0, B.cellOf 0 φ⟩ : B.CellPoint) ∈ C) ∧
    (z (B.edgePoint none φ).1 ≠ 0 → (⟨1, B.cellOf 1 φ⟩ : B.CellPoint) ∈ C)}

/-- The cell of the spot is marked. -/
def IsMarkedSpot (C : Set B.CellPoint) (g : B.Spot) : Prop :=
  (∃ v, g = (some v, none, none) ∧ (⟨0, v⟩ : B.CellPoint) ∈ C) ∨
    ∃ e, g = (none, some e, none) ∧ (⟨1, e⟩ : B.CellPoint) ∈ C

/-- A boundary spot off the marked points. -/
def IsFreeBoundarySpot (P : Set B.Spot) (g : B.Spot) : Prop :=
  g ∉ P ∧ ∃ φ, B.sf φ = φ ∧ (g = (B.vertexPoint φ).1 ∨ g = (B.edgePoint none φ).1)

theorem isMarkedSpot_vertexPoint {C : Set B.CellPoint} {φ : Φ} :
    IsMarkedSpot C (B.vertexPoint φ).1 ↔ (⟨0, B.cellOf 0 φ⟩ : B.CellPoint) ∈ C := by
  simp [IsMarkedSpot, vertexPoint]

theorem isMarkedSpot_edgePoint {C : Set B.CellPoint} {φ : Φ} :
    IsMarkedSpot C (B.edgePoint none φ).1 ↔ (⟨1, B.cellOf 1 φ⟩ : B.CellPoint) ∈ C := by
  simp [IsMarkedSpot, edgePoint]

/-- The places of marked boundary points are a union of faces of corner edges. -/
theorem exists_markedEdges [Fintype B.Spot] [DecidableEq B.Spot] [DecidableEq B.Point]
    (T F : Set (B.Cell 1))
    (hl : IsGluedLists Prod.fst l P) {pos : B.Spot → B.Spot → ℝ}
    {place : N → B.Point → B.Point → ℝ} (hp : IsPlacing Prod.fst l P pos place)
    (hside : ∀ φ, B.sf φ = φ →
      {(B.vertexPoint φ).1, (B.edgePoint none φ).1} ∈ geoSides Prod.fst l)
    (hvertex : ∀ s ∈ geoSides Prod.fst l, ∀ v : B.Cell 0, (some v, none, none) ∈ s →
      ∃ φ, B.sf φ = φ ∧ B.cellOf 0 φ = v ∧ s = {(B.vertexPoint φ).1, (B.edgePoint none φ).1})
    (hforest : ∀ s ∈ geoSides Prod.fst l, ∀ φ, B.sf φ = φ → (B.edgePoint none φ).1 ∈ s →
      B.cellOf 1 φ ∈ F → ∃ ψ, B.sf ψ = ψ ∧ B.cellOf 1 ψ = B.cellOf 1 φ ∧
        s = {(B.vertexPoint ψ).1, (B.edgePoint none ψ).1})
    (hT : ∀ φ, B.cellOf 1 φ ∈ T → B.sf φ ≠ φ)
    (hcut : ∀ φ, B.cellOf 1 φ ∉ T → B.cellOf 1 φ ∉ F → (B.edgePoint none φ).1 ∈ P)
    {C : Set B.CellPoint}
    (hC : ∀ φ, B.sf φ = φ → (B.vertexPoint φ).1 ∉ P → (B.edgePoint none φ).1 ∉ P →
      ((⟨0, B.cellOf 0 φ⟩ : B.CellPoint) ∈ C ↔ (⟨1, B.cellOf 1 φ⟩ : B.CellPoint) ∈ C)) :
    ∃ E : Set (Finset B.Spot),
      (∀ e ∈ E, ∃ t a b, s(a, b) ∈ cyclicSides (corners Prod.fst l P t) ∧
        e ⊆ {a.1, b.1}) ∧
      Fintype.linearCombination ℝ pos '' markedSpots C = trianglesSpace E := by
  -- a side at a free boundary spot is on the boundary
  have hbdry : ∀ s ∈ geoSides Prod.fst l, ∀ g ∈ s, IsFreeBoundarySpot P g →
      ∃ ψ, B.sf ψ = ψ ∧ s = {(B.vertexPoint ψ).1, (B.edgePoint none ψ).1} := by
    rintro s hs g hg ⟨hP, φ, hφ, rfl | rfl⟩
    · obtain ⟨ψ, hψ, -, he⟩ := hvertex s hs (B.cellOf 0 φ) hg
      exact ⟨ψ, hψ, he⟩
    · have hF : B.cellOf 1 φ ∈ F := by_contra fun hF => hP (hcut φ (fun h => hT φ h hφ) hF)
      obtain ⟨ψ, hψ, -, he⟩ := hforest s hs φ hφ hg hF
      exact ⟨ψ, hψ, he⟩
  -- both spots of it are free and marked alike if they are off the marked points
  have hstep : ∀ {c d : B.Spot}, ({c, d} : Finset B.Spot) ∈ geoSides Prod.fst l → c ∉ P → d ∉ P →
      IsFreeBoundarySpot P c → IsFreeBoundarySpot P d ∧
        (IsMarkedSpot C c ↔ IsMarkedSpot C d) := by
    intro c d hs hc hd hQ
    obtain ⟨ψ, hψ, he⟩ := hbdry _ hs c (Finset.mem_insert_self _ _) hQ
    have hm : ∀ {x}, x ∈ ({c, d} : Finset B.Spot) →
        x = (B.vertexPoint ψ).1 ∨ x = (B.edgePoint none ψ).1 := fun {x} hx => by
      rw [he] at hx
      simpa using hx
    have hv : (B.vertexPoint ψ).1 ∈ ({c, d} : Finset B.Spot) := by rw [he]; simp
    have hw : (B.edgePoint none ψ).1 ∈ ({c, d} : Finset B.Spot) := by rw [he]; simp
    have hoff : ∀ {x}, x ∈ ({c, d} : Finset B.Spot) → x ∉ P := fun {x} hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hc, Finset.mem_singleton.1 hx ▸ hd]
    have hiff := hC ψ hψ (hoff hv) (hoff hw)
    have hall : ∀ {x}, x ∈ ({c, d} : Finset B.Spot) →
        (IsMarkedSpot C x ↔ (⟨0, B.cellOf 0 ψ⟩ : B.CellPoint) ∈ C) := fun {x} hx => by
      rcases hm hx with rfl | rfl
      · exact isMarkedSpot_vertexPoint
      · exact isMarkedSpot_edgePoint.trans hiff.symm
    exact ⟨⟨hd, ψ, hψ, hm (by simp)⟩,
      (hall (by simp)).trans (hall (x := d) (by simp)).symm⟩
  have hchain : ∀ {L : List B.Spot}, pathEdges L ⊆ geoSides Prod.fst l → (∀ g ∈ L, g ∉ P) →
      ∀ g ∈ L, ∀ g' ∈ L, IsFreeBoundarySpot P g →
        IsFreeBoundarySpot P g' ∧ (IsMarkedSpot C g ↔ IsMarkedSpot C g') := by
    intro L hL hP
    induction L with
    | nil => simp
    | cons c R ih =>
      have hsub : pathEdges R ⊆ pathEdges (c :: R) := by
        rintro s ⟨p, hp, rfl⟩
        rcases R with _ | ⟨d, R⟩
        · simp [sidesFrom] at hp
        · exact ⟨p, by rw [sidesFrom_cons]; exact List.mem_cons_of_mem _ hp, rfl⟩
      have ihR := ih (hsub.trans hL) fun g hg => hP g (List.mem_cons_of_mem _ hg)
      rcases R with _ | ⟨d, R⟩
      · intro g hg g' hg' hQ
        simp only [List.mem_singleton] at hg hg'
        subst hg hg'
        exact ⟨hQ, Iff.rfl⟩
      have hcd : ({c, d} : Finset B.Spot) ∈ geoSides Prod.fst l :=
        hL ⟨(c, d), by rw [sidesFrom_cons]; exact List.mem_cons_self, rfl⟩
      have hc := hP c List.mem_cons_self
      have hd := hP d (List.mem_cons_of_mem _ List.mem_cons_self)
      intro g hg g' hg' hQ
      -- to the second member and on from it
      have hto : IsFreeBoundarySpot P d ∧ (IsMarkedSpot C g ↔ IsMarkedSpot C d) := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hstep hcd hc hd hQ
        · exact ihR g hg d List.mem_cons_self hQ
      rcases List.mem_cons.1 hg' with rfl | hg'
      · have := hstep (by rwa [Finset.pair_comm]) hd hc hto.1
        exact ⟨this.1, hto.2.trans this.2⟩
      · have := ihR d List.mem_cons_self g' hg' hto.1
        exact ⟨this.1, hto.2.trans this.2⟩
  have hpath : ∀ {t : N} {a : B.Point} {m : List B.Point} {b : B.Point},
      IsRun Prod.fst l P t a m b →
      pathEdges ((a :: (m ++ [b])).map Prod.fst) ⊆ geoSides Prod.fst l := by
    rintro t a m b hr s ⟨p, hp, rfl⟩
    obtain ⟨A, R, e⟩ := sidesFrom_split hp
    obtain ⟨A', R', e', -, hR⟩ := List.map_eq_append_iff.1 e
    rcases R' with _ | ⟨c, R'⟩
    · simp at hR
    rcases R' with _ | ⟨d, R'⟩
    · simp at hR
    simp only [List.map_cons, List.cons.injEq] at hR
    exact ⟨t, c, d, IsPath.side (A := A') (B := R') (e' ▸ hr.path),
      by rw [← hR.1, ← hR.2.1]⟩
  -- a stretch with points inside and a side of the boundary
  have hlong : ∀ {t : N} {a : B.Point} {m : List B.Point} {b : B.Point} {φ : Φ},
      IsRun Prod.fst l P t a m b → m ≠ [] → B.sf φ = φ →
      {(B.vertexPoint φ).1, (B.edgePoint none φ).1} ∈
        pathEdges ((a :: (m ++ [b])).map Prod.fst) →
      ∀ g ∈ (a :: (m ++ [b])).map Prod.fst,
        IsFreeBoundarySpot P g ∧ (IsMarkedSpot C g ↔ IsMarkedSpot C a.1) := by
    intro t a m b φ hr hm hφ he g hg
    have hoff : ∀ g ∈ (a :: (m ++ [b])).map Prod.fst, g ∉ P := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      exacts [(hr.notMem_ends hm).1, fun h => hr.notMem x hx (.inl h), (hr.notMem_ends hm).2]
    obtain ⟨p, hp, hps⟩ := he
    have hv : (B.vertexPoint φ).1 ∈ (a :: (m ++ [b])).map Prod.fst := by
      have : (B.vertexPoint φ).1 ∈ ({p.1, p.2} : Finset B.Spot) := by rw [← hps]; simp
      obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom hp
      rcases Finset.mem_insert.1 this with e | e
      · exact e ▸ h1
      · exact Finset.mem_singleton.1 e ▸ h2
    have hQv : IsFreeBoundarySpot P (B.vertexPoint φ).1 := ⟨hoff _ hv, φ, hφ, .inl rfl⟩
    obtain ⟨hQa, hva⟩ := hchain (hpath hr) hoff _ hv a.1 (by simp) hQv
    obtain ⟨hQg, hvg⟩ := hchain (hpath hr) hoff _ hv g hg hQv
    exact ⟨hQg, hvg.symm.trans hva⟩
  have hfix : ∀ {z : B.Spot → ℝ}, (∀ g, z g ≠ 0 → g ∈ nearSet Prod.fst l P) →
      Fintype.linearCombination ℝ pos z = z := fun {z} hz => by
    funext u
    rw [Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_eq_single u]
    · by_cases hu : z u = 0
      · simp [hu]
      · simp [hp.pos_near u (hz u hu)]
    · intro g _ hgu
      by_cases hg : z g = 0
      · simp [hg]
      · simp [hp.pos_near g (hz g hg), Ne.symm hgu]
    · simp
  refine ⟨{e | ∃ t a m b, IsRun Prod.fst l P t a m b ∧
    (∃ φ, B.sf φ = φ ∧ {(B.vertexPoint φ).1, (B.edgePoint none φ).1} ∈
      pathEdges ((a :: (m ++ [b])).map Prod.fst)) ∧
    e ⊆ {a.1, b.1} ∧ ∀ g ∈ e, IsMarkedSpot C g}, ?_, ?_⟩
  · rintro e ⟨t, a, m, b, hr, -, he, -⟩
    exact ⟨t, a, b, hl.sideRun hr, he⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, ⟨φ, hφ, hz, h0, h1⟩, rfl⟩
    obtain ⟨t, c, d, ⟨e, he, hse⟩, hs⟩ := hside φ hφ
    obtain ⟨a, m, b, hr, hem⟩ := IsGluedLists.exists_run (π := Prod.fst) (P := P) he (hl.head_mem t)
    have hedge : {(B.vertexPoint φ).1, (B.edgePoint none φ).1} ∈
        pathEdges ((a :: (m ++ [b])).map Prod.fst) := by
      refine ⟨_, mem_sidesFrom_map Prod.fst hem, ?_⟩
      rcases Sym2.eq_iff.1 hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · exact hs.trans (Finset.pair_comm _ _)
    have hmark : ∀ g, z g ≠ 0 → IsMarkedSpot C g := fun g hg => by
      have : g ∈ ({(B.vertexPoint φ).1, (B.edgePoint none φ).1} : Finset B.Spot) :=
        by_contra fun h => hg (hz.2.2 g h)
      rcases Finset.mem_insert.1 this with rfl | h
      · exact isMarkedSpot_vertexPoint.2 (h0 hg)
      · obtain rfl := Finset.mem_singleton.1 h
        exact isMarkedSpot_edgePoint.2 (h1 hg)
    have hzs : z ∈ trianglesSpace (pathEdges ((a :: (m ++ [b])).map Prod.fst)) :=
      mem_iUnion₂.2 ⟨_, hedge, hz⟩
    by_cases hm : m = []
    · subst hm
      have hz' : z ∈ weightsOn ({a.1, b.1} : Finset B.Spot) := by
        simpa [pathEdges, sidesFrom, trianglesSpace] using hzs
      rw [hfix (z := z) fun g hg => ?_]
      · classical
        refine mem_iUnion₂.2 ⟨({a.1, b.1} : Finset B.Spot).filter fun g => z g ≠ 0,
          ⟨t, a, [], b, hr, ⟨φ, hφ, hedge⟩, Finset.filter_subset _ _,
            fun g hg => hmark g (Finset.mem_filter.1 hg).2⟩, hz'.1, hz'.2.1, fun g hg => ?_⟩
        by_contra hne
        exact hg (Finset.mem_filter.2 ⟨by_contra fun h => hne (hz'.2.2 g h), hne⟩)
      · have : g ∈ ({a.1, b.1} : Finset B.Spot) := by_contra fun h => hg (hz'.2.2 g h)
        rcases Finset.mem_insert.1 this with rfl | h
        · exact hr.left_mem
        · exact Finset.mem_singleton.1 h ▸ hr.right_mem
    · have hall : ∀ g ∈ ({a.1, b.1} : Finset B.Spot), IsMarkedSpot C g := by
        obtain ⟨g, hg⟩ : ∃ g, z g ≠ 0 := by
          by_contra h
          push Not at h
          simpa [h] using hz.2.1
        have hgm : g ∈ (a :: (m ++ [b])).map Prod.fst := by
          by_contra hn
          obtain ⟨s, ⟨p, hp', rfl⟩, hzp⟩ := mem_iUnion₂.1 hzs
          obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom hp'
          exact hg (hzp.2.2 g (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun e => hn (e ▸ h1), fun e => hn (e ▸ h2)⟩))
        intro x hx
        have hxm : x ∈ (a :: (m ++ [b])).map Prod.fst := by
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp
          · obtain rfl := Finset.mem_singleton.1 hx
            simp
        exact (hlong hr hm hφ hedge x hxm).2.2 ((hlong hr hm hφ hedge g hgm).2.1 (hmark g hg))
      exact mem_iUnion₂.2 ⟨_, ⟨t, a, m, b, hr, ⟨φ, hφ, hedge⟩, subset_rfl, hall⟩,
        (hl.bijOn_pos_run hp hr).mapsTo hzs⟩
  · obtain ⟨e, ⟨t, a, m, b, hr, ⟨φ, hφ, hedge⟩, he, hmark⟩, hye⟩ := mem_iUnion₂.1 hy
    have hy' : y ∈ weightsOn ({a.1, b.1} : Finset B.Spot) :=
      ⟨hye.1, hye.2.1, fun g hg => hye.2.2 g fun h => hg (he h)⟩
    have hymark : ∀ g, y g ≠ 0 → IsMarkedSpot C g := fun g hg =>
      hmark g (by_contra fun h => hg (hye.2.2 g h))
    by_cases hm : m = []
    · subst hm
      have hs : ({(B.vertexPoint φ).1, (B.edgePoint none φ).1} : Finset B.Spot) = {a.1, b.1} := by
        simpa [pathEdges, sidesFrom] using hedge
      refine ⟨y, ⟨φ, hφ, hs ▸ hy', fun h => isMarkedSpot_vertexPoint.1 (hymark _ h),
        fun h => isMarkedSpot_edgePoint.1 (hymark _ h)⟩, hfix fun g hg => ?_⟩
      have : g ∈ ({a.1, b.1} : Finset B.Spot) := by_contra fun h => hg (hy'.2.2 g h)
      rcases Finset.mem_insert.1 this with rfl | h
      · exact hr.left_mem
      · exact Finset.mem_singleton.1 h ▸ hr.right_mem
    · obtain ⟨x, hx, rfl⟩ := (hl.bijOn_pos_run hp hr).surjOn hy'
      obtain ⟨s, ⟨p, hp', rfl⟩, hxp⟩ := mem_iUnion₂.1 hx
      obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom hp'
      obtain ⟨ψ, hψ, hps⟩ := hbdry _ (hpath hr ⟨p, hp', rfl⟩) p.1 (Finset.mem_insert_self _ _)
        (hlong hr hm hφ hedge _ h1).1
      obtain ⟨g, hg⟩ : ∃ g, Fintype.linearCombination ℝ pos x g ≠ 0 := by
        by_contra h
        push Not at h
        simpa [h] using hy'.2.1
      have hga : IsMarkedSpot C a.1 := by
        have hgm : g ∈ (a :: (m ++ [b])).map Prod.fst := by
          have : g ∈ ({a.1, b.1} : Finset B.Spot) := by_contra fun h => hg (hy'.2.2 g h)
          rcases Finset.mem_insert.1 this with rfl | h
          · simp
          · obtain rfl := Finset.mem_singleton.1 h
            simp
        exact (hlong hr hm hφ hedge g hgm).2.1 (hymark g hg)
      have hend : ∀ {q}, q ∈ ({p.1, p.2} : Finset B.Spot) → IsMarkedSpot C q := fun {q} hq => by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact (hlong hr hm hφ hedge _ h1).2.2 hga
        · exact Finset.mem_singleton.1 hq ▸ (hlong hr hm hφ hedge _ h2).2.2 hga
      refine ⟨x, ⟨ψ, hψ, hps ▸ hxp, fun _ => isMarkedSpot_vertexPoint.1 (hend ?_),
        fun _ => isMarkedSpot_edgePoint.1 (hend ?_)⟩, rfl⟩ <;> rw [hps] <;> simp

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
