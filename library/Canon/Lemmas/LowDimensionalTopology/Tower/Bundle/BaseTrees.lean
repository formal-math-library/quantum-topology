/-
The two forests of fans of a flag surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BasePoints
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FanForest

/-!
# The forests of fans of a flag surface

The fans in the faces are linked along the dual forest, each in a chord over the middle of the
edge to the parent, those at the vertices along the forest of the vertices, in the like chord or,
on the boundary, in half of the edge.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests`, `faceForest`, `vertexForest`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.isValid_faceForest`, `isValid_vertexForest`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ)

/-- The dual forest `T` and the forest `F` of the vertices, by their parent edges. -/
structure SplitForests where
  /-- The parent edges of faces. -/
  T : Set (B.Cell 1)
  /-- The parent edges of vertices. -/
  F : Set (B.Cell 1)
  /-- The height of a face. -/
  rank₂ : B.Cell 2 → ℕ
  /-- The height of a vertex. -/
  rank₀ : B.Cell 0 → ℕ
  /-- The parent edge of a face. -/
  par₂ : B.Cell 2 → Option (B.Cell 1)
  /-- The parent edge of a vertex. -/
  par₀ : B.Cell 0 → Option (B.Cell 1)
  disjoint : Disjoint T F
  sf_ne : ∀ φ, B.cellOf 1 φ ∈ T → B.sf φ ≠ φ
  mem_T : ∀ e, e ∈ T ↔ ∃ f, par₂ f = some e
  mem_F : ∀ e, e ∈ F ↔ ∃ v, par₀ v = some e
  parent₂ : ∀ f e, par₂ f = some e → ∃ φ, B.cellOf 2 φ = f ∧ B.cellOf 1 φ = e ∧
    rank₂ (B.cellOf 2 (B.sf φ)) < rank₂ f
  parent₀ : ∀ v e, par₀ v = some e → ∃ φ, B.cellOf 0 φ = v ∧ B.cellOf 1 φ = e ∧
    rank₀ (B.cellOf 0 (B.sv φ)) < rank₀ v
  root₂ : ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par₂ (B.cellOf 2 φ) = none →
    par₂ (B.cellOf 2 ψ) = none → B.cellOf 2 φ = B.cellOf 2 ψ
  root₀ : ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par₀ (B.cellOf 0 φ) = none →
    par₀ (B.cellOf 0 ψ) = none → B.cellOf 0 φ = B.cellOf 0 ψ

/-- Forests with few edges in neither exist. -/
theorem exists_splitForests [Finite Φ] : ∃ S : B.SplitForests,
    ((S.T ∪ S.F)ᶜ.ncard : ℤ) ≤ B.eulerDefect + 2 * Nat.card B.Component := by
  obtain ⟨T, F, r₂, r₀, p₂, p₀, h1, h2, h3, h4, h5, h6, -, -, h9, h10, h11⟩ := B.exists_forests
  exact ⟨⟨T, F, r₂, r₀, p₂, p₀, h1, h2, h3, h4, h5, h6, h9, h10⟩, h11⟩

namespace SplitForests

variable {B} (S : B.SplitForests)

open Classical in
/-- The forest of the fans in the faces. -/
def faceForest : FanForest B.Point Φ (B.Cell 2) where
  fan := B.faceFan S.T
  key := B.cellOf 2
  rank := S.rank₂
  link f := if h : ∃ χ, B.cellOf 2 χ = f ∧ S.par₂ f = some (B.cellOf 1 χ) ∧
      S.rank₂ (B.cellOf 2 (B.sf χ)) < S.rank₂ f
    then some (B.cellOf 2 (B.sf h.choose), B.vertexMid h.choose,
      some (B.edgePoint none h.choose), B.vertexMid (B.sv h.choose))
    else none

open Classical in
/-- The forest of the fans at the vertices. -/
def vertexForest : FanForest B.Point Φ (B.Cell 0) where
  fan := B.vertexFan S.T S.F
  key := B.cellOf 0
  rank := S.rank₀
  link v := if h : ∃ χ, B.cellOf 0 χ = v ∧ S.par₀ v = some (B.cellOf 1 χ) ∧
      S.rank₀ (B.cellOf 0 (B.sv χ)) < S.rank₀ v
    then some (B.cellOf 0 (B.sv h.choose), if B.sf h.choose = h.choose
      then (B.edgePoint none h.choose, none, B.edgeMid none h.choose)
      else (B.edgeMid none h.choose, some (B.edgePoint none h.choose),
        B.edgeMid none (B.sf h.choose)))
    else none

/-- The link of a face. -/
theorem exists_faceLink {f : B.Cell 2} {e : B.Cell 1} (h : S.par₂ f = some e) :
    ∃ χ, B.cellOf 2 χ = f ∧ B.cellOf 1 χ = e ∧ S.faceForest.link f =
      some (B.cellOf 2 (B.sf χ), B.vertexMid χ, some (B.edgePoint none χ),
        B.vertexMid (B.sv χ)) := by
  obtain ⟨χ, h1, rfl, h2⟩ := S.parent₂ f e h
  have hex : ∃ χ', B.cellOf 2 χ' = f ∧ S.par₂ f = some (B.cellOf 1 χ') ∧
      S.rank₂ (B.cellOf 2 (B.sf χ')) < S.rank₂ f := ⟨χ, h1, h, h2⟩
  exact ⟨hex.choose, hex.choose_spec.1,
    Option.some_inj.1 (hex.choose_spec.2.1.symm.trans h), dif_pos hex⟩

theorem faceLink_eq_some {f p : B.Cell 2} {a b : B.Point} {e : Option B.Point}
    (h : S.faceForest.link f = some (p, a, e, b)) :
    ∃ χ, B.cellOf 2 χ = f ∧ S.par₂ f = some (B.cellOf 1 χ) ∧ S.rank₂ p < S.rank₂ f ∧
      p = B.cellOf 2 (B.sf χ) ∧ a = B.vertexMid χ ∧ e = some (B.edgePoint none χ) ∧
      b = B.vertexMid (B.sv χ) := by
  simp only [faceForest] at h
  split_ifs at h with hex
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some_inj.1 h
  exact ⟨_, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2, rfl, rfl, rfl, rfl⟩

open Classical in
/-- The link of a vertex. -/
theorem exists_vertexLink {v : B.Cell 0} {e : B.Cell 1} (h : S.par₀ v = some e) :
    ∃ χ, B.cellOf 0 χ = v ∧ B.cellOf 1 χ = e ∧ S.vertexForest.link v = some (B.cellOf 0 (B.sv χ),
      if B.sf χ = χ then (B.edgePoint none χ, none, B.edgeMid none χ)
      else (B.edgeMid none χ, some (B.edgePoint none χ), B.edgeMid none (B.sf χ))) := by
  obtain ⟨χ, h1, rfl, h2⟩ := S.parent₀ v e h
  have hex : ∃ χ', B.cellOf 0 χ' = v ∧ S.par₀ v = some (B.cellOf 1 χ') ∧
      S.rank₀ (B.cellOf 0 (B.sv χ')) < S.rank₀ v := ⟨χ, h1, h, h2⟩
  refine ⟨hex.choose, hex.choose_spec.1,
    Option.some_inj.1 (hex.choose_spec.2.1.symm.trans h), ?_⟩
  simp only [vertexForest, dif_pos hex]

open Classical in
theorem vertexLink_eq_some {v p : B.Cell 0} {a b : B.Point} {e : Option B.Point}
    (h : S.vertexForest.link v = some (p, a, e, b)) :
    ∃ χ, B.cellOf 0 χ = v ∧ S.par₀ v = some (B.cellOf 1 χ) ∧ S.rank₀ p < S.rank₀ v ∧
      p = B.cellOf 0 (B.sv χ) ∧
      ((B.sf χ = χ ∧ a = B.edgePoint none χ ∧ e = none ∧ b = B.edgeMid none χ) ∨
      (B.sf χ ≠ χ ∧ a = B.edgeMid none χ ∧ e = some (B.edgePoint none χ) ∧
        b = B.edgeMid none (B.sf χ))) := by
  simp only [vertexForest] at h
  split_ifs at h with hex hb
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some_inj.1 h
    exact ⟨_, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2, rfl,
      .inl ⟨hb, rfl, rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some_inj.1 h
    exact ⟨_, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2, rfl,
      .inr ⟨hb, rfl, rfl, rfl⟩⟩

/-- **The fans in the faces form a forest.** -/
theorem isValid_faceForest [Finite Φ] (hc : B.HasUniqueCorners) : S.faceForest.IsValid where
  valid f := B.isValidOn_faceFan hc f
  orbit f := by
    obtain ⟨φ₀, rfl⟩ := B.cellOf_surjective 2 f
    obtain ⟨fs, hfs, h₀⟩ := exists_isOrbitList B.se_se B.sv_sv B.se_ne φ₀
    exact ⟨fs, hfs, fun φ => (B.mem_pairFlags_face hfs h₀).symm⟩
  rank_lt n p a e b h := by
    obtain ⟨χ, -, -, hlt, -⟩ := S.faceLink_eq_some h
    exact hlt
  linked n p a e b h k hk := by
    obtain ⟨χ, rfl, hpar, -, rfl, rfl, rfl, rfl⟩ := S.faceLink_eq_some h
    have hT : B.cellOf 1 χ ∈ S.T := (S.mem_T _).2 ⟨_, hpar⟩
    have e₀ : ∀ φ, B.cellOf 0 (B.sf φ) = B.cellOf 0 φ := B.cellOf_sf (by decide)
    have e₁ : ∀ φ, B.cellOf 1 (B.sf φ) = B.cellOf 1 φ := B.cellOf_sf (by decide)
    have e₂ : ∀ φ, B.cellOf 1 (B.sv φ) = B.cellOf 1 φ := B.cellOf_sv (by decide)
    rcases hk with rfl | rfl
    · exact ⟨χ, rfl, by simp [FanForest.CarriesSide, faceForest, faceFan, edgePoint, vertexMid,
        hT, e₂]⟩
    · exact ⟨B.sf χ, rfl, by simp [FanForest.CarriesSide, faceForest, faceFan, edgePoint,
        vertexMid, hT, e₀, e₁, e₂, B.sv_sf]⟩
  overlap φ ψ hne u hu hu' := by
    have key : B.cellOf 1 ψ = B.cellOf 1 φ ∧ B.cellOf 1 φ ∈ S.T ∧
        (u = B.edgePoint none φ ∨ u = B.vertexMid φ) := by
      simp only [faceForest, FanData.Touches, faceFan] at hu hu' hne
      rcases hu with rfl | rfl | rfl | hu
      · by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
          simp [cornerMid, edgePoint, edgeMid, vertexMid, hT', hne] at hu'
      · by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
          simp [cornerMid, edgePoint, edgeMid, vertexMid, hT', hne] at hu'
      · by_cases hT : B.cellOf 1 φ ∈ S.T
        · by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
            simp [cornerMid, edgePoint, edgeMid, vertexMid, hT, hT'] at hu' ⊢
          all_goals simp_all
        · by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
            simp [cornerMid, edgePoint, edgeMid, vertexMid, hT, hT'] at hu'
          all_goals simp_all
      · split_ifs at hu with hT
        obtain rfl := Option.some_inj.1 hu
        by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
          simp [cornerMid, edgePoint, edgeMid, vertexMid, hT'] at hu' ⊢
        all_goals simp_all
    obtain ⟨he, hT, hu⟩ := key
    obtain ⟨g, hg⟩ := (S.mem_T _).1 hT
    obtain ⟨χ, rfl, hχe, hlink⟩ := S.exists_faceLink hg
    have e₂ : ∀ a, B.cellOf 2 (B.sv a) = B.cellOf 2 a := B.cellOf_sv (by decide)
    have hab : u = B.vertexMid χ ∨ u = B.vertexMid (B.sv χ) ∨
        some u = some (B.edgePoint none χ) := by
      rcases hu with rfl | rfl
      · exact .inr (.inr (by simp [edgePoint, hχe]))
      · rcases B.flag_of_cellOf_one hχe with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · left; simp [vertexMid, B.cellOf_sf]
        · right; left; simp [vertexMid, B.sv_sf, B.cellOf_sf]
    have two : ∀ a, B.cellOf 1 a = B.cellOf 1 φ →
        B.cellOf 2 a = B.cellOf 2 χ ∨ B.cellOf 2 a = B.cellOf 2 (B.sf χ) := fun a ha => by
      rcases B.flag_of_cellOf_one (hχe.trans ha.symm) with rfl | rfl | rfl | rfl
      exacts [.inl rfl, .inl (e₂ χ), .inr rfl, .inr (e₂ _)]
    rcases two φ rfl with h | h <;> rcases two ψ he with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · exact .inl ⟨_, _, _, by rw [show S.faceForest.key φ = _ from h,
        show S.faceForest.key ψ = _ from h']; exact hlink, hab⟩
    · exact .inr ⟨_, _, _, by rw [show S.faceForest.key φ = _ from h,
        show S.faceForest.key ψ = _ from h']; exact hlink, hab⟩
    · exact absurd (h.trans h'.symm) hne

open Classical in
/-- **The fans at the vertices form a forest.** -/
theorem isValid_vertexForest [Finite Φ] (hc : B.HasUniqueCorners) :
    S.vertexForest.IsValid where
  valid v := B.isValidOn_vertexFan hc S.disjoint v
  orbit v := by
    obtain ⟨φ₀, rfl⟩ := B.cellOf_surjective 0 v
    obtain ⟨fs, hfs, h₀⟩ := exists_isOrbitList B.se_se B.sf_sf B.se_ne φ₀
    exact ⟨fs, hfs, fun φ => (B.mem_pairFlags_vertex hfs h₀).symm⟩
  rank_lt n p a e b h := by
    obtain ⟨χ, -, -, hlt, -⟩ := S.vertexLink_eq_some h
    exact hlt
  linked n p a e b h k hk := by
    obtain ⟨χ, rfl, hpar, -, rfl, hcase⟩ := S.vertexLink_eq_some h
    have hF : B.cellOf 1 χ ∈ S.F := (S.mem_F _).2 ⟨_, hpar⟩
    have hT : B.cellOf 1 χ ∉ S.T := Set.disjoint_right.1 S.disjoint hF
    have e₁ : ∀ φ, B.cellOf 1 (B.sf φ) = B.cellOf 1 φ := B.cellOf_sf (by decide)
    have e₂ : ∀ φ, B.cellOf 1 (B.sv φ) = B.cellOf 1 φ := B.cellOf_sv (by decide)
    have e₃ : ∀ φ, B.cellOf 2 (B.sv φ) = B.cellOf 2 φ := B.cellOf_sv (by decide)
    have hsv : B.sf (B.sv χ) = B.sv χ ↔ B.sf χ = χ := by
      rw [B.sf_sv]; exact (Involutive.injective B.sv_sv).eq_iff
    rcases hcase with ⟨hb, rfl, rfl, rfl⟩ | ⟨hb, rfl, rfl, rfl⟩ <;> rcases hk with rfl | rfl
    · exact ⟨χ, rfl, by simp [FanForest.CarriesSide, vertexForest, vertexFan, edgePoint, edgeMid,
        owner, hF, hT, hb]⟩
    · exact ⟨B.sv χ, rfl, by simp [FanForest.CarriesSide, vertexForest, vertexFan, edgePoint,
        edgeMid, owner, hF, hT, hb, hsv, e₂, e₃]⟩
    · exact ⟨χ, rfl, by simp [FanForest.CarriesSide, vertexForest, vertexFan, edgePoint, edgeMid,
        owner, hF, hT, hb, e₁]⟩
    · exact ⟨B.sv χ, rfl, by simp [FanForest.CarriesSide, vertexForest, vertexFan, edgePoint,
        edgeMid, owner, hF, hT, hb, e₁, e₂, e₃, B.sf_sv, (Involutive.injective B.sv_sv).eq_iff]⟩
  overlap φ ψ hne u hu hu' := by
    have key : B.cellOf 1 ψ = B.cellOf 1 φ ∧ B.cellOf 1 φ ∈ S.F ∧
        (u = B.edgePoint none φ ∨ u = B.edgeMid none φ) := by
      simp only [vertexForest, FanData.Touches, vertexFan] at hu hu' hne
      rcases hu with rfl | rfl | rfl | hu
      · by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
          simp [cornerMid, edgePoint, edgeMid, vertexMid, owner, hT', hne] at hu'
      · by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
          simp [cornerMid, edgePoint, edgeMid, vertexMid, owner, hT', hne] at hu'
      · by_cases hT : B.cellOf 1 φ ∈ S.T <;> by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
          by_cases hF : B.cellOf 1 φ ∈ S.F <;> by_cases hF' : B.cellOf 1 ψ ∈ S.F <;>
            simp [cornerMid, edgePoint, edgeMid, vertexMid, owner, hT, hT', hF, hF'] at hu' ⊢ <;>
              simp_all
      · split_ifs at hu with hT
        obtain rfl := Option.some_inj.1 hu
        by_cases hT' : B.cellOf 1 ψ ∈ S.T <;>
          by_cases hF : B.cellOf 1 φ ∈ S.F <;> by_cases hF' : B.cellOf 1 ψ ∈ S.F <;>
            simp [cornerMid, edgePoint, edgeMid, vertexMid, owner, hT', hF, hF'] at hu' ⊢ <;>
              simp_all
    obtain ⟨he, hF, hu⟩ := key
    obtain ⟨g, hg⟩ := (S.mem_F _).1 hF
    obtain ⟨χ, rfl, hχe, hlink⟩ := S.exists_vertexLink hg
    have e₀ : ∀ a, B.cellOf 0 (B.sf a) = B.cellOf 0 a := B.cellOf_sf (by decide)
    have two : ∀ a, B.cellOf 1 a = B.cellOf 1 φ →
        B.cellOf 0 a = B.cellOf 0 χ ∨ B.cellOf 0 a = B.cellOf 0 (B.sv χ) := fun a ha => by
      rcases B.flag_of_cellOf_one (hχe.trans ha.symm) with rfl | rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, .inl (e₀ χ), .inr (by rw [B.sv_sf, e₀])]
    have e₃ : ∀ a, B.cellOf 2 (B.sv a) = B.cellOf 2 a := B.cellOf_sv (by decide)
    have hmid : u = B.edgePoint none χ ∨ u = B.edgeMid none χ ∨
        u = B.edgeMid none (B.sf χ) := by
      rcases hu with rfl | rfl
      · exact .inl (by simp [edgePoint, hχe])
      · rcases B.flag_of_cellOf_one hχe with rfl | rfl | rfl | rfl
        · exact .inr (.inl rfl)
        · right; left; simp [edgeMid, hχe, e₃]
        · exact .inr (.inr rfl)
        · right; right; simp [edgeMid, e₃, B.cellOf_sv]
    have hout : ∀ {a b : B.Point} {e : Option B.Point}, (if B.sf χ = χ then
        (B.edgePoint none χ, none, B.edgeMid none χ)
        else (B.edgeMid none χ, some (B.edgePoint none χ), B.edgeMid none (B.sf χ))) =
          (a, e, b) → u = a ∨ u = b ∨ some u = e := fun {a b e} h => by
      split_ifs at h with hb
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb] at hmid
        rcases hmid with h | h | h
        exacts [.inl h, .inr (.inl h), .inr (.inl h)]
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rcases hmid with h | h | h
        exacts [.inr (.inr (congrArg some h)), .inl h, .inr (.inl h)]
    rcases two φ rfl with h | h <;> rcases two ψ he with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · exact .inl ⟨_, _, _, by rw [show S.vertexForest.key φ = _ from h,
        show S.vertexForest.key ψ = _ from h']; exact hlink, hout rfl⟩
    · exact .inr ⟨_, _, _, by rw [show S.vertexForest.key φ = _ from h,
        show S.vertexForest.key ψ = _ from h']; exact hlink, hout rfl⟩
    · exact absurd (h.trans h'.symm) hne

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
