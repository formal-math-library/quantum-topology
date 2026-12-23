/-
The sides of the trees of fans of a flag surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseTrees
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RefinedFlags
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RingDisc

/-!
# The sides of the trees of fans

The fans at the vertices of a component make up one tree and those in its faces another.  The
inner sides of a tree are the chords to parents, so the chart of a tree is bounded by three kinds
of sides: from a middle on the edge to the corner, from the edge to that middle at a cut edge,
and from the vertex to the edge on the boundary.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.cutSpots`, `treeTriangles`, `outerSides`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.exists_treeList`: the list of a tree.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- A member of a closed list is on a side. -/
theorem exists_cyclicSide {V : Type*} {l : List V} {u : V} (hu : u ∈ l) :
    ∃ z ∈ cyclicSides l, u ∈ z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have h : i + 1 < (l ++ l.take 1).length := by simp; omega
  refine ⟨s(l[i], (l ++ l.take 1)[i + 1]), ⟨(l[i], (l ++ l.take 1)[i + 1]), ?_, rfl⟩, by simp⟩
  have h' : i < (sidesFrom (l ++ l.take 1)).length := by rwa [length_sidesFrom_closed]
  refine List.mem_iff_getElem.2 ⟨i, h', ?_⟩
  simp [sidesFrom, List.getElem_append_left hi, List.getElem_tail]

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ}

theorem componentOf_sv (φ : Φ) : B.componentOf (B.sv φ) = B.componentOf φ :=
  componentOf_eq (B.cellOf_sv (k := 1) (by decide) φ)

theorem componentOf_sf (φ : Φ) : B.componentOf (B.sf φ) = B.componentOf φ :=
  componentOf_eq (B.cellOf_sf (k := 1) (by decide) φ)

namespace SplitForests

variable (S : B.SplitForests)

/-- The triangles of a tree: the fans at the vertices of a component, or those in its faces. -/
def treeTriangles [DecidableEq B.Point] : Bool × B.Component → Set (Finset B.Point)
  | (false, C) => ⋃ φ ∈ {φ | B.componentOf φ = C},
      (B.vertexFan S.T S.F (B.cellOf 0 φ)).flagTriangles φ
  | (true, C) => ⋃ φ ∈ {φ | B.componentOf φ = C}, (B.faceFan S.T (B.cellOf 2 φ)).flagTriangles φ

/-- The spots on the edges in neither forest. -/
def cutSpots : Set B.Spot :=
  {g | g.1 = none ∧ ∃ e, g.2.1 = some e ∧ e ∉ S.T ∧ e ∉ S.F}

open Classical in
/-- The point of a flag in a tree that is joined to the corner. -/
def sideMid (b : Bool) (φ : Φ) : B.Point :=
  if B.cellOf 1 φ ∈ S.T then B.vertexMid φ
  else B.edgeMid (if b then none else B.owner S.F φ) φ

/-- A flag gives a tree one of three sides. -/
def IsSideOf (b : Bool) (φ : Φ) (z : Sym2 B.Point) : Prop :=
  z = s(S.sideMid b φ, B.cornerMid φ) ∨ b = false ∧
    ((B.cellOf 1 φ ∉ S.T ∧ B.cellOf 1 φ ∉ S.F ∧
        z = s(B.edgePoint (B.owner S.F φ) φ, B.edgeMid (B.owner S.F φ) φ)) ∨
      (B.sf φ = φ ∧ z = s(B.vertexPoint φ, B.edgePoint (B.owner S.F φ) φ)))

/-- The sides around a tree. -/
def outerSides (t : Bool × B.Component) : Set (Sym2 B.Point) :=
  {z | ∃ φ, B.componentOf φ = t.2 ∧ S.IsSideOf t.1 φ z}

/-- The sides of the fan at the vertex of a flag, chords apart. -/
theorem vertexFan_sides_cases {φ : Φ} {z : Sym2 B.Point}
    (h : z ∈ (B.vertexFan S.T S.F (B.cellOf 0 φ)).sides {φ}) :
    S.IsSideOf false φ z ∨ (B.cellOf 1 φ ∈ S.F ∧
      ((B.sf φ = φ ∧ z = s(B.edgePoint none φ, B.edgeMid none φ)) ∨
        (B.sf φ ≠ φ ∧ z = s(B.edgeMid none φ, B.edgeMid none (B.sf φ))))) := by
  have e₁ : B.cellOf 1 (B.sf φ) = B.cellOf 1 φ := B.cellOf_sf (by decide) φ
  obtain ⟨ψ, rfl, h⟩ := h
  by_cases hT : B.cellOf 1 ψ ∈ S.T
  · have hb := S.sf_ne ψ hT
    simp [vertexFan, hT, hb] at h
    exact .inl (.inl (by simp [sideMid, hT, h]))
  · by_cases hF : B.cellOf 1 ψ ∈ S.F
    · simp [vertexFan, hT, hF, owner, e₁] at h
      rcases h with (rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩) | ⟨hb, rfl⟩
      · exact .inl (.inl (by simp [sideMid, hT, hF, owner]))
      · exact .inr ⟨hF, .inl ⟨hb, rfl⟩⟩
      · exact .inr ⟨hF, .inr ⟨hb, rfl⟩⟩
      · exact .inl (.inr ⟨rfl, .inr ⟨hb, by simp [owner, hF, vertexPoint]⟩⟩)
    · simp [vertexFan, hT, hF] at h
      rcases h with (rfl | rfl) | ⟨hb, rfl⟩
      · exact .inl (.inl (by simp [sideMid, hT]))
      · exact .inl (.inr ⟨rfl, .inl ⟨hT, hF, rfl⟩⟩)
      · exact .inl (.inr ⟨rfl, .inr ⟨hb, rfl⟩⟩)

/-- The sides of the fan in the face of a flag, chords apart. -/
theorem faceFan_sides_cases {φ : Φ} {z : Sym2 B.Point}
    (h : z ∈ (B.faceFan S.T (B.cellOf 2 φ)).sides {φ}) :
    S.IsSideOf true φ z ∨ (B.cellOf 1 φ ∈ S.T ∧
      z = s(B.vertexMid φ, B.vertexMid (B.sv φ))) := by
  have e₁ : B.cellOf 1 (B.sv φ) = B.cellOf 1 φ := B.cellOf_sv (by decide) φ
  obtain ⟨ψ, rfl, h⟩ := h
  by_cases hT : B.cellOf 1 ψ ∈ S.T
  · simp [faceFan, hT, e₁, B.sv_ne] at h
    rcases h with rfl | rfl
    · exact .inl (.inl (by simp [sideMid, hT]))
    · exact .inr ⟨hT, rfl⟩
  · simp [faceFan, hT, B.sv_ne] at h
    exact .inl (.inl (by simp [sideMid, hT, h]))

/-- The sides of a flag in the fan at the vertex are sides of it. -/
theorem mem_vertexFan_sides {φ : Φ} {z : Sym2 B.Point} (h : S.IsSideOf false φ z) :
    z ∈ (B.vertexFan S.T S.F (B.cellOf 0 φ)).sides {φ} := by
  refine ⟨φ, rfl, ?_⟩
  rcases h with rfl | ⟨-, ⟨hT, hF, rfl⟩ | ⟨hb, rfl⟩⟩
  · by_cases hT : B.cellOf 1 φ ∈ S.T <;> simp [sideMid, vertexFan, hT]
  · simp [vertexFan, hT, hF]
  · have hT : B.cellOf 1 φ ∉ S.T := fun h => S.sf_ne φ h hb
    simp [vertexFan, hT, hb, vertexPoint]

/-- The sides of a flag in the fan in the face are sides of it. -/
theorem mem_faceFan_sides {φ : Φ} {z : Sym2 B.Point} (h : S.IsSideOf true φ z) :
    z ∈ (B.faceFan S.T (B.cellOf 2 φ)).sides {φ} := by
  refine ⟨φ, rfl, ?_⟩
  rcases h with rfl | ⟨h, -⟩
  · by_cases hT : B.cellOf 1 φ ∈ S.T <;> simp [sideMid, faceFan, hT]
  · cases h

/-- The least node of a tree is its root and the links stay in the tree. -/
theorem exists_root {N : Type} {D : FanForest B.Point Φ N} {par : N → Option (B.Cell 1)}
    {C : B.Component} {S' : Finset N} (hS : ∀ n, n ∈ S' ↔ ∃ φ, B.componentOf φ = C ∧ D.key φ = n)
    (hkey : ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par (D.key φ) = none →
      par (D.key ψ) = none → D.key φ = D.key ψ)
    (hlink : ∀ n e, par n = some e → ∃ χ χ' a m b, D.key χ = n ∧
      B.componentOf χ' = B.componentOf χ ∧ D.link n = some (D.key χ', a, m, b))
    (hpar : ∀ n p a m b, D.link n = some (p, a, m, b) → ∃ e, par n = some e)
    (hcomp : ∀ φ ψ, D.key φ = D.key ψ → B.componentOf φ = B.componentOf ψ)
    (hD : D.IsValid) :
    ∃ r ∈ S', (∀ n ∈ S', n ≠ r → ∃ p a e b, D.link n = some (p, a, e, b) ∧ p ∈ S') ∧
      ∀ p a e b, D.link r = some (p, a, e, b) → p ∉ S' := by
  have hne : S'.Nonempty := by
    obtain ⟨φ, rfl⟩ := Quotient.mk_surjective C
    exact ⟨D.key φ, (hS _).2 ⟨φ, rfl, rfl⟩⟩
  have hup : ∀ n ∈ S', ∀ e, par n = some e →
      ∃ p a m b, D.link n = some (p, a, m, b) ∧ p ∈ S' := fun n hn e he => by
    obtain ⟨χ, χ', a, m, b, rfl, hc, hl⟩ := hlink n e he
    obtain ⟨φ, hφ, hk⟩ := (hS _).1 hn
    exact ⟨_, a, m, b, hl, (hS _).2 ⟨χ', by rw [hc, ← hcomp _ _ hk, hφ], rfl⟩⟩
  obtain ⟨r, hr, hmin⟩ := S'.exists_min_image D.rank hne
  have hr0 : par r = none := by
    rcases h : par r with _ | e
    · rfl
    obtain ⟨p, a, m, b, hl, hp⟩ := hup r hr e h
    exact absurd (hD.rank_lt _ _ _ _ _ hl) (not_lt.2 (hmin p hp))
  refine ⟨r, hr, fun n hn hnr => ?_, fun p a m b hl => ?_⟩
  · rcases h : par n with _ | e
    · obtain ⟨φ, hφ, rfl⟩ := (hS _).1 hn
      obtain ⟨ψ, hψ, rfl⟩ := (hS _).1 hr
      exact absurd (hkey φ ψ (hφ.trans hψ.symm) h hr0) hnr
    · exact hup n hn e h
  · obtain ⟨e, he⟩ := hpar _ _ _ _ _ hl
    rw [hr0] at he
    cases he

variable [Finite Φ] [Fintype B.Point] [DecidableEq B.Point]

/-- **The list of a tree**: its chart and its sides. -/
theorem exists_treeList (hc : B.HasUniqueCorners) (t : Bool × B.Component) :
    ∃ l : List B.Point, l.Nodup ∧ 3 ≤ l.length ∧ cyclicSides l = S.outerSides t ∧
      IsPolygonChart (S.treeTriangles t) l ∅ := by
  classical
  obtain ⟨_ | _, C⟩ := t
  · have := Fintype.ofFinite (B.Cell 0)
    set Sv : Finset (B.Cell 0) :=
      {n | ∃ φ, B.componentOf φ = C ∧ B.cellOf 0 φ = n}.toFinite.toFinset with hSv
    have hS : ∀ n, n ∈ Sv ↔ ∃ φ, B.componentOf φ = C ∧ B.cellOf 0 φ = n := by simp [hSv]
    have hmem : ∀ φ, B.cellOf 0 φ ∈ Sv ↔ B.componentOf φ = C := fun φ =>
      ⟨fun h => by obtain ⟨ψ, hψ, e⟩ := (hS _).1 h; rw [← componentOf_eq e, hψ],
        fun h => (hS _).2 ⟨φ, h, rfl⟩⟩
    have hD := S.isValid_vertexForest hc
    obtain ⟨r, hr, hup, hroot⟩ := exists_root (D := S.vertexForest) (par := S.par₀) hS
      (fun φ ψ h h₁ h₂ => S.root₀ φ ψ h h₁ h₂)
      (fun n e he => by
        obtain ⟨χ, h1, -, h2⟩ := S.exists_vertexLink he
        exact ⟨χ, B.sv χ, _, _, _, h1, componentOf_sv χ, h2⟩)
      (fun n p a m b hl => by
        obtain ⟨χ, -, h, -⟩ := S.vertexLink_eq_some hl
        exact ⟨_, h⟩)
      (fun φ ψ h => componentOf_eq h) hD
    obtain ⟨l, h1, h2, h3, -, -, h6⟩ := FanForest.exists_chart hD hr hup hroot
    refine ⟨l, h1, h2, h3.trans (Set.ext fun z => ⟨?_, ?_⟩), ?_⟩
    · rintro ⟨hz, hchord⟩
      obtain ⟨n, hn, φ, hφ, hz⟩ := mem_iUnion₂.1 hz
      obtain rfl : B.cellOf 0 φ = n := hφ
      have hC := (hmem φ).1 hn
      rcases S.vertexFan_sides_cases ⟨φ, rfl, hz⟩ with h | ⟨hF, hz⟩
      · exact ⟨φ, hC, h⟩
      · refine absurd ?_ hchord
        obtain ⟨g, hg⟩ := (S.mem_F _).1 hF
        obtain ⟨χ, hχ₀, hχ₁, hlink⟩ := S.exists_vertexLink hg
        have hCχ : B.componentOf χ = C := (componentOf_eq hχ₁).trans hC
        have e₁ : ∀ a, B.cellOf 1 (B.sf a) = B.cellOf 1 a := B.cellOf_sf (by decide)
        have e₂ : ∀ a, B.cellOf 1 (B.sv a) = B.cellOf 1 a := B.cellOf_sv (by decide)
        have e₃ : ∀ a, B.cellOf 2 (B.sv a) = B.cellOf 2 a := B.cellOf_sv (by decide)
        by_cases hb : B.sf χ = χ
        · rw [if_pos hb] at hlink
          refine ⟨g, hχ₀ ▸ (hmem χ).2 hCχ, _, _, _, _, hlink,
            (hmem _).2 ((componentOf_sv χ).trans hCχ), ?_⟩
          rcases B.flag_of_cellOf_one hχ₁ with rfl | rfl | rfl | rfl <;>
            simp [hb, edgePoint, edgeMid, B.sf_sv, e₂, e₃] at hz ⊢ <;> exact hz
        · rw [if_neg hb] at hlink
          refine ⟨g, hχ₀ ▸ (hmem χ).2 hCχ, _, _, _, _, hlink,
            (hmem _).2 ((componentOf_sv χ).trans hCχ), ?_⟩
          have hsv : ∀ a, B.sf (B.sv a) = B.sv a → B.sf a = a := fun a h =>
            (Involutive.injective B.sv_sv) (by rw [B.sv_sf, h])
          have hsf : ∀ a, B.sf (B.sf a) = B.sf a → B.sf a = a := fun a h => by
            rwa [B.sf_sf, eq_comm] at h
          have m : ∀ a, s(B.edgeMid none (B.sv a), B.edgeMid none (B.sf (B.sv a))) =
              s(B.edgeMid none a, B.edgeMid none (B.sf a)) := fun a => by
            simp [edgeMid, B.sf_sv, e₂, e₃]
          have m' : ∀ a, s(B.edgeMid none (B.sf a), B.edgeMid none (B.sf (B.sf a))) =
              s(B.edgeMid none a, B.edgeMid none (B.sf a)) := fun a => by
            simp [B.sf_sf, Sym2.eq_swap]
          rcases B.flag_of_cellOf_one hχ₁ with rfl | rfl | rfl | rfl <;>
            obtain ⟨h, -⟩ | ⟨-, rfl⟩ := hz
          exacts [absurd h hb, rfl, absurd (hsv _ h) hb, m χ, absurd (hsf _ h) hb, m' χ,
            absurd (hsf _ (hsv _ h)) hb, (m _).trans (m' χ)]
    · rintro ⟨φ, hC, hz⟩
      refine ⟨mem_iUnion₂.2 ⟨_, (hmem φ).2 hC, ?_⟩, ?_⟩
      · obtain ⟨ψ, rfl, h⟩ := S.mem_vertexFan_sides hz
        exact ⟨ψ, rfl, h⟩
      · rintro ⟨n, -, p, a, e, b, hl, -, hz'⟩
        obtain ⟨χ, -, hpar, -, -, hcase⟩ := S.vertexLink_eq_some hl
        have hF : B.cellOf 1 χ ∈ S.F := (S.mem_F _).2 ⟨_, hpar⟩
        rcases hcase with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩ <;>
          rcases hz with rfl | ⟨-, ⟨hT, hF', rfl⟩ | ⟨-, rfl⟩⟩ <;>
            simp [sideMid, cornerMid, edgePoint, edgeMid, vertexPoint] at hz'
        all_goals simp_all
    · refine (congrArg (fun K => IsPolygonChart K l ∅) ?_).mp h6
      ext σ
      simp only [treeTriangles, mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn, φ, hφ, h⟩
        obtain rfl : B.cellOf 0 φ = n := hφ
        exact ⟨φ, (hmem φ).1 hn, h⟩
      · rintro ⟨φ, hφ, h⟩
        exact ⟨_, (hmem φ).2 hφ, φ, rfl, h⟩
  · have := Fintype.ofFinite (B.Cell 2)
    set Sf : Finset (B.Cell 2) :=
      {n | ∃ φ, B.componentOf φ = C ∧ B.cellOf 2 φ = n}.toFinite.toFinset with hSf
    have hS : ∀ n, n ∈ Sf ↔ ∃ φ, B.componentOf φ = C ∧ B.cellOf 2 φ = n := by simp [hSf]
    have hmem : ∀ φ, B.cellOf 2 φ ∈ Sf ↔ B.componentOf φ = C := fun φ =>
      ⟨fun h => by obtain ⟨ψ, hψ, e⟩ := (hS _).1 h; rw [← componentOf_eq e, hψ],
        fun h => (hS _).2 ⟨φ, h, rfl⟩⟩
    have hD := S.isValid_faceForest hc
    obtain ⟨r, hr, hup, hroot⟩ := exists_root (D := S.faceForest) (par := S.par₂) hS
      (fun φ ψ h h₁ h₂ => S.root₂ φ ψ h h₁ h₂)
      (fun n e he => by
        obtain ⟨χ, h1, -, h2⟩ := S.exists_faceLink he
        exact ⟨χ, B.sf χ, _, _, _, h1, componentOf_sf χ, h2⟩)
      (fun n p a m b hl => by
        obtain ⟨χ, -, h, -⟩ := S.faceLink_eq_some hl
        exact ⟨_, h⟩)
      (fun φ ψ h => componentOf_eq h) hD
    obtain ⟨l, h1, h2, h3, -, -, h6⟩ := FanForest.exists_chart hD hr hup hroot
    refine ⟨l, h1, h2, h3.trans (Set.ext fun z => ⟨?_, ?_⟩), ?_⟩
    · rintro ⟨hz, hchord⟩
      obtain ⟨n, hn, φ, hφ, hz⟩ := mem_iUnion₂.1 hz
      obtain rfl : B.cellOf 2 φ = n := hφ
      have hC := (hmem φ).1 hn
      rcases S.faceFan_sides_cases ⟨φ, rfl, hz⟩ with h | ⟨hT, rfl⟩
      · exact ⟨φ, hC, h⟩
      · refine absurd ?_ hchord
        obtain ⟨g, hg⟩ := (S.mem_T _).1 hT
        obtain ⟨χ, hχ₂, hχ₁, hlink⟩ := S.exists_faceLink hg
        have hCχ : B.componentOf χ = C := (componentOf_eq hχ₁).trans hC
        refine ⟨g, hχ₂ ▸ (hmem χ).2 hCχ, _, _, _, _, hlink,
          (hmem _).2 ((componentOf_sf χ).trans hCχ), ?_⟩
        have e₀ : ∀ a, B.cellOf 0 (B.sf a) = B.cellOf 0 a := B.cellOf_sf (by decide)
        have e₁ : ∀ a, B.cellOf 1 (B.sf a) = B.cellOf 1 a := B.cellOf_sf (by decide)
        rcases B.flag_of_cellOf_one hχ₁ with rfl | rfl | rfl | rfl
        · rfl
        · simp [B.sv_sv, Sym2.eq_swap]
        · simp [vertexMid, B.sv_sf, e₀, e₁]
        · simp [vertexMid, B.sv_sf, B.sv_sv, e₀, e₁, Sym2.eq_swap]
    · rintro ⟨φ, hC, hz⟩
      refine ⟨mem_iUnion₂.2 ⟨_, (hmem φ).2 hC, ?_⟩, ?_⟩
      · obtain ⟨ψ, rfl, h⟩ := S.mem_faceFan_sides hz
        exact ⟨ψ, rfl, h⟩
      · rintro ⟨n, -, p, a, e, b, hl, -, hz'⟩
        obtain ⟨χ, -, -, -, -, rfl, -, rfl⟩ := S.faceLink_eq_some hl
        rcases hz with rfl | ⟨h, -⟩
        · simp [cornerMid, vertexMid] at hz'
        · cases h
    · refine (congrArg (fun K => IsPolygonChart K l ∅) ?_).mp h6
      ext σ
      simp only [treeTriangles, mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn, φ, hφ, h⟩
        obtain rfl : B.cellOf 2 φ = n := hφ
        exact ⟨φ, (hmem φ).1 hn, h⟩
      · rintro ⟨φ, hφ, h⟩
        exact ⟨_, (hmem φ).2 hφ, φ, rfl, h⟩

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
