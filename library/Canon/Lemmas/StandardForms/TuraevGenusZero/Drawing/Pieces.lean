/-
Two swept sides of a two-cut, placed below and above and joined along the axis.
-/
import Canon.Lemmas.Diagram.Realization.Moves
import Canon.Lemmas.StandardForms.TuraevGenusZero.CutFlows
import Canon.Lemmas.StandardForms.TuraevGenusZero.Drawing.Placed

/-!
# The paths glued from the two sides of a two-cut

Both sides of a two-cut have layered drawings with the ends of the two boundary arcs on their
upper lines.  The side `S` is moved below the first axis, the other side is turned by a half turn
and moved high above it, and the ends are joined by two connectors, each of which leaves the
rectangle around `S` along the axis.

* `StandardForms.TuraevGenusZero.CutPieces`: the two drawings with bounds for the first.
* `StandardForms.TuraevGenusZero.CutPieces.full`: the glued paths.
* `StandardForms.TuraevGenusZero.CutPieces.classify`: the segments of the glued paths.
* `StandardForms.TuraevGenusZero.CutPieces.meet_full`: they meet only in common ends.
-/

open Diagram Diagram.Realization
open Diagram.PD (segPoint)

namespace StandardForms.TuraevGenusZero

/-- Layered drawings of the two sides of a two-cut, and bounds for the first one placed below the
axis. -/
structure CutPieces (D : PD) (S : D.Crossing → Bool) (p q : D.Dart) where
  /-- The two-cut. -/
  cut : IsTwoCut D S p q
  /-- The level of the line above the side `S`. -/
  HS : ℤ
  /-- The paths of the side `S`. -/
  pathS : D.Dart → List (ℤ × ℤ)
  /-- The squares of the crossings of `S`. -/
  cornerS : D.Crossing → ℤ × ℤ
  /-- The positions of the squares of `S`. -/
  turnS : D.Crossing → ZMod 4
  /-- The drawing of the side `S`. -/
  drawS : IsStateDrawing D.edge (Finset.univ.filter fun c => S c = true) [p, q] HS pathS cornerS
    turnS
  /-- The level of the line above the other side. -/
  HT : ℤ
  /-- The paths of the other side. -/
  pathT : D.Dart → List (ℤ × ℤ)
  /-- The squares of the other crossings. -/
  cornerT : D.Crossing → ℤ × ℤ
  /-- The positions of these squares. -/
  turnT : D.Crossing → ZMod 4
  /-- The drawing of the other side. -/
  drawT : IsStateDrawing D.edge (Finset.univ.filter fun c => (!S c) = true)
    [D.edge q, D.edge p] HT pathT cornerT turnT
  /-- Half the width of the rectangle around `S`. -/
  K : ℤ
  /-- Half its height. -/
  R : ℤ
  /-- The rectangle is wide enough for the two ends. -/
  two_le_K : 2 ≤ K
  /-- The rectangle is high enough for the two ends. -/
  two_le_R : 2 ≤ R
  /-- The side `S`, placed, lies in the rectangle. -/
  bound : ∀ d, ∀ P ∈ (pathS d).map (place 1 (-1, -(HS + 1))), |P.1| < K ∧ |P.2| < R

namespace CutPieces

variable {D : PD} {S : D.Crossing → Bool} {p q : D.Dart} (g : CutPieces D S p q)

/-- The height of the line below the other side. -/
def top : ℤ := 2 * g.R + 2

/-- The paths of the side `S`, below the axis. -/
def inS (d : D.Dart) : List (ℤ × ℤ) := (g.pathS d).map (place 1 (-1, -(g.HS + 1)))

/-- The paths of the other side, turned and moved above the axis. -/
def inT (d : D.Dart) : List (ℤ × ℤ) := (g.pathT d).map (place (-1) (1, g.top + g.HT))

/-- The inner points of the connector on the side `σ` of the vertical axis. -/
def middle (σ : ℤ) : List (ℤ × ℤ) :=
  [(σ, g.top - 1), (σ * (g.K + 2), g.top - 1), (σ * (g.K + 2), 0), (σ, 0)]

/-- The connector on the side `σ`, with its two ends. -/
def chain (σ : ℤ) : List (ℤ × ℤ) :=
  [(σ, g.top), (σ, g.top - 1), (σ * (g.K + 2), g.top - 1), (σ * (g.K + 2), 0), (σ, 0), (σ, -1)]

/-- The inner points of the connector that a dart leads into. -/
def connect (d : D.Dart) : List (ℤ × ℤ) :=
  if d = p then g.middle (-1) else if d = q then g.middle 1 else []

/-- The glued path of a dart. -/
def full (d : D.Dart) : List (ℤ × ℤ) :=
  if S d.1 then g.inS d ++ (g.connect (D.edge d)).reverse ++ g.inT d
  else g.inT d ++ g.connect d ++ g.inS d

/-- A segment of a connector, in either direction. -/
def InChain (P Q : ℤ × ℤ) : Prop :=
  ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ([P, Q] <:+: g.chain σ ∨ [Q, P] <:+: g.chain σ)

/-- The top is high above the rectangle. -/
theorem six_le_top : 6 ≤ g.top := by
  have := g.two_le_R
  unfold top
  omega

/-- The reverse of a placed path of `S`. -/
theorem inS_edge (d : D.Dart) : g.inS (D.edge d) = (g.inS d).reverse := by
  rw [inS, inS, g.drawS.path_edge, List.map_reverse]

/-- The reverse of a placed path of the other side. -/
theorem inT_edge (d : D.Dart) : g.inT (D.edge d) = (g.inT d).reverse := by
  rw [inT, inT, g.drawT.path_edge, List.map_reverse]

/-- Outside `S` only the two boundary darts have paths in the side `S`. -/
theorem inS_eq_nil {d : D.Dart} (h : S d.1 = false) (hp : d ≠ p) (hq : d ≠ q) :
    g.inS d = [] := by
  rw [inS, g.drawS.path_eq_nil d ?_, List.map_nil]
  simp [Active, h, hp, hq]

/-- Inside `S` only the two boundary darts have paths in the other side. -/
theorem inT_eq_nil {d : D.Dart} (h : S d.1 = true) (h' : S (D.edge d).1 = true) :
    g.inT d = [] := by
  rw [inT, g.drawT.path_eq_nil d ?_, List.map_nil]
  rintro (h₁ | h₁)
  · simp [h] at h₁
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁
    rcases h₁ with rfl | rfl
    · rw [D.edge_edge, g.cut.outside_right] at h'
      simp at h'
    · rw [D.edge_edge, g.cut.outside_left] at h'
      simp at h'

/-- A dart with a connector is one of the two boundary darts. -/
theorem connect_eq_nil {d : D.Dart} (hp : d ≠ p) (hq : d ≠ q) : g.connect d = [] := by
  simp [connect, hp, hq]

/-- Away from the boundary darts a connector is empty. -/
theorem connect_eq_nil_of_true {d : D.Dart} (h : S d.1 = true) : g.connect d = [] := by
  refine g.connect_eq_nil ?_ ?_ <;> rintro rfl
  · rw [g.cut.outside_left] at h
    simp at h
  · rw [g.cut.outside_right] at h
    simp at h

/-- The glued path of the other end of an arc is the path run backwards. -/
theorem full_edge (d : D.Dart) : g.full (D.edge d) = (g.full d).reverse := by
  cases h₁ : S d.1 <;> cases h₂ : S (D.edge d).1
  · have hp : d ≠ p := by rintro rfl; rw [g.cut.inside_left] at h₂; simp at h₂
    have hq : d ≠ q := by rintro rfl; rw [g.cut.inside_right] at h₂; simp at h₂
    have hep : D.edge d ≠ p := fun e => by
      have := g.cut.inside_left
      rw [← e, D.edge_edge, h₁] at this
      simp at this
    have heq : D.edge d ≠ q := fun e => by
      have := g.cut.inside_right
      rw [← e, D.edge_edge, h₁] at this
      simp at this
    simp [full, h₁, h₂, g.connect_eq_nil hp hq, g.connect_eq_nil hep heq, g.inS_eq_nil h₁ hp hq,
      g.inS_eq_nil h₂ hep heq, g.inT_edge]
  · simp [full, h₁, h₂, D.edge_edge, g.inS_edge, g.inT_edge, List.append_assoc]
  · simp [full, h₁, h₂, g.inS_edge, g.inT_edge, List.append_assoc]
  · have e1 := g.inT_eq_nil h₁ h₂
    have e2 : g.inT (D.edge d) = [] := g.inT_eq_nil h₂ (by rw [D.edge_edge]; exact h₁)
    simp [full, h₁, h₂, e1, e2, g.connect_eq_nil_of_true h₁, g.connect_eq_nil_of_true h₂,
      D.edge_edge, g.inS_edge]

/-- The crossings of `S` are active in its state. -/
theorem active_inS {d : D.Dart} (h : S d.1 = true) :
    Active (Finset.univ.filter fun c => S c = true) [p, q] d :=
  Or.inl (by simp [h])

/-- The other crossings are active in their state. -/
theorem active_inT {d : D.Dart} (h : S d.1 = false) :
    Active (Finset.univ.filter fun c => (!S c) = true) [D.edge q, D.edge p] d :=
  Or.inl (by simp [h])

/-- The end of a dart at a crossing of `S`. -/
theorem head_full_true {d : D.Dart} (h : S d.1 = true) :
    ∃ B, (g.pathS d).head? = some B ∧
      (g.full d).head? = some (place 1 (-1, -(g.HS + 1)) B) := by
  have h2 := g.drawS.two_le_length d (active_inS h)
  obtain ⟨B, l, hl⟩ := List.exists_cons_of_length_pos (l := g.pathS d) (by omega)
  exact ⟨B, by simp [hl], by simp [full, h, inS, hl]⟩

/-- The end of a dart at another crossing. -/
theorem head_full_false {d : D.Dart} (h : S d.1 = false) :
    ∃ B, (g.pathT d).head? = some B ∧
      (g.full d).head? = some (place (-1) (1, g.top + g.HT) B) := by
  have h2 := g.drawT.two_le_length d (active_inT h)
  obtain ⟨B, l, hl⟩ := List.exists_cons_of_length_pos (l := g.pathT d) (by omega)
  exact ⟨B, by simp [hl], by simp [full, h, inT, hl]⟩

/-- Every glued path has at least two points. -/
theorem two_le_length_full (d : D.Dart) : 2 ≤ (g.full d).length := by
  cases h : S d.1
  · have := g.drawT.two_le_length d (active_inT h)
    simp only [full, h, Bool.false_eq_true, if_false, List.length_append, inT, List.length_map]
    omega
  · have := g.drawS.two_le_length d (active_inS h)
    simp only [full, h, if_true, List.length_append, inS, List.length_map]
    omega

/-- The placed side `S` lies below the axis and in the rectangle. -/
theorem mem_inS {d : D.Dart} {P : ℤ × ℤ} (h : P ∈ g.inS d) :
    P.2 ≤ -1 ∧ |P.1| < g.K ∧ |P.2| < g.R := by
  refine ⟨?_, g.bound d P h⟩
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 h
  have := g.drawS.level_le d B hB
  simp only [place]
  omega

/-- The placed other side lies above the top. -/
theorem mem_inT {d : D.Dart} {P : ℤ × ℤ} (h : P ∈ g.inT d) : g.top ≤ P.2 := by
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 h
  have := g.drawT.level_le d B hB
  simp only [place]
  omega

/-- The inner points of a connector lie between the axis and the top. -/
theorem mem_middle {σ : ℤ} {P : ℤ × ℤ} (h : P ∈ g.middle σ) :
    0 ≤ P.2 ∧ P.2 < g.top ∧ ((σ = 1 → 0 < P.1) ∧ (σ = -1 → P.1 < 0)) := by
  have h1 := g.six_le_top
  have h2 := g.two_le_K
  simp only [middle, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    exact ⟨by simp only; omega, by simp only; omega,
      fun e => by subst e; simp only; omega, fun e => by subst e; simp only; omega⟩

/-- The boundary dart of a connector. -/
theorem mem_connect {d : D.Dart} {P : ℤ × ℤ} (h : P ∈ g.connect d) :
    ((d = p ∧ P ∈ g.middle (-1)) ∨ (d = q ∧ P ∈ g.middle 1)) ∧ 0 ≤ P.2 ∧ P.2 < g.top := by
  unfold connect at h
  split_ifs at h with h₁ h₂
  · exact ⟨Or.inl ⟨h₁, h⟩, (g.mem_middle h).1, (g.mem_middle h).2.1⟩
  · exact ⟨Or.inr ⟨h₂, h⟩, (g.mem_middle h).1, (g.mem_middle h).2.1⟩
  · simp at h

/-- Two connectors share no point. -/
theorem connect_inj {d d' : D.Dart} {P : ℤ × ℤ} (h : P ∈ g.connect d) (h' : P ∈ g.connect d') :
    d = d' := by
  rcases (g.mem_connect h).1 with ⟨e, m⟩ | ⟨e, m⟩ <;>
    rcases (g.mem_connect h').1 with ⟨e', m'⟩ | ⟨e', m'⟩
  · rw [e, e']
  · have := (g.mem_middle m).2.2.2 rfl
    have := (g.mem_middle m').2.2.1 rfl
    omega
  · have := (g.mem_middle m).2.2.1 rfl
    have := (g.mem_middle m').2.2.2 rfl
    omega
  · rw [e, e']

/-- Where the points of a glued path come from. -/
theorem mem_full {d : D.Dart} {P : ℤ × ℤ} (h : P ∈ g.full d) :
    P ∈ g.inS d ∨ P ∈ g.inT d ∨ P ∈ g.connect d ∨ P ∈ g.connect (D.edge d) := by
  unfold full at h
  split_ifs at h <;> simp only [List.mem_append, List.mem_reverse] at h <;> tauto

/-- A point lies on the two paths of one arc only. -/
theorem mem_inj_full {d d' : D.Dart} {P : ℤ × ℤ} (h : P ∈ g.full d) (h' : P ∈ g.full d') :
    d' = d ∨ d' = D.edge d := by
  have h1 := g.six_le_top
  have hc : ∀ x x' : D.Dart, (x = d ∨ x = D.edge d) → (x' = d' ∨ x' = D.edge d') →
      P ∈ g.connect x → P ∈ g.connect x' → d' = d ∨ d' = D.edge d := by
    intro x x' hx hx' hP hP'
    obtain rfl := g.connect_inj hP hP'
    rcases hx with rfl | rfl <;> rcases hx' with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, D.edge_edge])
    · exact Or.inr e.symm
    · exact Or.inl ((Function.LeftInverse.injective D.edge_edge) e).symm
  rcases g.mem_full h with a | a | a | a <;> rcases g.mem_full h' with b | b | b | b
  case inl.inl =>
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 a
    obtain ⟨B', hB', e⟩ := List.mem_map.1 b
    obtain rfl := place_injective one_ne_zero e
    exact g.drawS.mem_inj d d' _ hB hB'
  case inr.inl.inr.inl =>
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 a
    obtain ⟨B', hB', e⟩ := List.mem_map.1 b
    obtain rfl := place_injective (by norm_num) e
    exact g.drawT.mem_inj d d' _ hB hB'
  all_goals first
    | exact hc _ _ (Or.inl rfl) (Or.inl rfl) a b
    | exact hc _ _ (Or.inl rfl) (Or.inr rfl) a b
    | exact hc _ _ (Or.inr rfl) (Or.inl rfl) a b
    | exact hc _ _ (Or.inr rfl) (Or.inr rfl) a b
    | (exfalso; have := g.mem_inS a; have := g.mem_inT b; omega)
    | (exfalso; have := g.mem_inT a; have := g.mem_inS b; omega)
    | (exfalso; have := g.mem_inS a; have := g.mem_connect b; omega)
    | (exfalso; have := g.mem_inT a; have := g.mem_connect b; omega)
    | (exfalso; have := g.mem_connect a; have := g.mem_inS b; omega)
    | (exfalso; have := g.mem_connect a; have := g.mem_inT b; omega)

/-- No glued path passes twice through a point. -/
theorem nodup_full (d : D.Dart) : (g.full d).Nodup := by
  have h1 := g.six_le_top
  have hS : ∀ x, (g.inS x).Nodup := fun x =>
    (g.drawS.nodup x).map (place_injective one_ne_zero)
  have hT : ∀ x, (g.inT x).Nodup := fun x =>
    (g.drawT.nodup x).map (place_injective (by norm_num))
  have hK := g.two_le_K
  have hm : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → (g.middle σ).Nodup := by
    intro σ hσ
    rcases hσ with rfl | rfl <;>
      simp only [middle, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, List.nodup_nil, and_true, not_false_iff] <;> omega
  have hC : ∀ x, (g.connect x).Nodup := by
    intro x
    unfold connect
    split_ifs
    · exact hm _ (Or.inr rfl)
    · exact hm _ (Or.inl rfl)
    · exact List.nodup_nil
  unfold full
  split_ifs <;>
    refine List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    first
    | exact hS _
    | exact hT _
    | exact hC _
    | exact List.nodup_reverse.2 (hC _)
    | intro P a b
      try simp only [List.mem_append, List.mem_reverse] at a
      try simp only [List.mem_reverse] at b
      first
      | (rcases a with a | a
         · have := g.mem_inS a; have := g.mem_inT b; omega
         · have := g.mem_connect a; have := g.mem_inT b; omega)
      | (rcases a with a | a
         · have := g.mem_inT a; have := g.mem_inS b; omega
         · have := g.mem_connect a; have := g.mem_inS b; omega)
      | (have := g.mem_inS a; have := g.mem_connect b; omega)
      | (have := g.mem_inT a; have := g.mem_connect b; omega)

/-- The paths of the two sides end where the connector begins and ends. -/
theorem ends_boundary :
    (g.inT p).getLast? = some (-1, g.top) ∧ (g.inS p).head? = some (-1, -1) ∧
      (g.inT q).getLast? = some (1, g.top) ∧ (g.inS q).head? = some (1, -1) := by
  have a := g.drawS.head_line 0 (by simp)
  have b := g.drawS.head_line 1 (by simp)
  have c := g.drawT.head_line 0 (by simp)
  have e := g.drawT.head_line 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at a b c e
  have hp : g.inT p = (g.inT (D.edge p)).reverse := by rw [g.inT_edge, List.reverse_reverse]
  have hq : g.inT q = (g.inT (D.edge q)).reverse := by rw [g.inT_edge, List.reverse_reverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp, List.getLast?_reverse, inT, List.head?_map, e]
    simp [place]
  · rw [inS, List.head?_map, a]
    simp [place]
  · rw [hq, List.getLast?_reverse, inT, List.head?_map, c]
    simp [place]
  · rw [inS, List.head?_map, b]
    simp [place]

/-- **The segments of the glued paths.**  Each is a segment of one of the placed sides or of a
connector. -/
theorem classify {d : D.Dart} {P Q : ℤ × ℤ} (h : [P, Q] <:+: g.full d) :
    (∃ x, [P, Q] <:+: g.inS x) ∨ (∃ x, [P, Q] <:+: g.inT x) ∨ g.InChain P Q := by
  have key : ∀ x, S x.1 = false → ∀ P Q, [P, Q] <:+: g.inT x ++ g.connect x ++ g.inS x →
      (∃ x, [P, Q] <:+: g.inS x) ∨ (∃ x, [P, Q] <:+: g.inT x) ∨ g.InChain P Q := by
    intro x hx P Q hPQ
    obtain ⟨e1, e2, e3, e4⟩ := g.ends_boundary
    by_cases hxp : x = p
    · subst hxp
      have hc : g.connect x = g.middle (-1) := by simp [connect]
      rw [hc, pair_infix_append, pair_infix_append] at hPQ
      simp only [List.getLast?_append, e1, middle, List.getLast?_cons_cons,
        List.getLast?_singleton, List.head?_cons, Option.some_or, e2, Option.some.injEq] at hPQ
      rcases hPQ with (h | h | ⟨rfl, rfl⟩) | h | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨x, h⟩)
      · exact Or.inr (Or.inr ⟨-1, Or.inr rfl, Or.inl (h.trans ⟨[(-1, g.top)], [(-1, -1)],
          by simp [chain]⟩)⟩)
      · exact Or.inr (Or.inr ⟨-1, Or.inr rfl, Or.inl ⟨[], _, rfl⟩⟩)
      · exact Or.inl ⟨x, h⟩
      · exact Or.inr (Or.inr ⟨-1, Or.inr rfl, Or.inl ⟨[(-1, g.top), (-1, g.top - 1),
          ((-1) * (g.K + 2), g.top - 1), ((-1) * (g.K + 2), 0)], [], rfl⟩⟩)
    by_cases hxq : x = q
    · subst hxq
      have hc : g.connect x = g.middle 1 := by simp [connect, hxp]
      rw [hc, pair_infix_append, pair_infix_append] at hPQ
      simp only [List.getLast?_append, e3, middle, List.getLast?_cons_cons,
        List.getLast?_singleton, List.head?_cons, Option.some_or, e4, Option.some.injEq] at hPQ
      rcases hPQ with (h | h | ⟨rfl, rfl⟩) | h | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨x, h⟩)
      · exact Or.inr (Or.inr ⟨1, Or.inl rfl, Or.inl (h.trans ⟨[(1, g.top)], [(1, -1)],
          by simp [chain]⟩)⟩)
      · exact Or.inr (Or.inr ⟨1, Or.inl rfl, Or.inl ⟨[], _, rfl⟩⟩)
      · exact Or.inl ⟨x, h⟩
      · exact Or.inr (Or.inr ⟨1, Or.inl rfl, Or.inl ⟨[(1, g.top), (1, g.top - 1),
          (1 * (g.K + 2), g.top - 1), (1 * (g.K + 2), 0)], [], rfl⟩⟩)
    · rw [g.connect_eq_nil hxp hxq, g.inS_eq_nil hx hxp hxq, List.append_nil,
        List.append_nil] at hPQ
      exact Or.inr (Or.inl ⟨x, hPQ⟩)
  cases h₁ : S d.1
  · refine key d h₁ P Q ?_
    rwa [full, h₁] at h
  · cases h₂ : S (D.edge d).1
    · have h' : [Q, P] <:+: g.full (D.edge d) := by
        rw [g.full_edge, pair_infix_reverse]
        exact h
      rw [full, h₂] at h'
      rcases key _ h₂ Q P h' with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨σ, hσ, hx⟩
      · exact Or.inl ⟨D.edge x, by rw [g.inS_edge, pair_infix_reverse]; exact hx⟩
      · exact Or.inr (Or.inl ⟨D.edge x, by rw [g.inT_edge, pair_infix_reverse]; exact hx⟩)
      · exact Or.inr (Or.inr ⟨σ, hσ, hx.symm⟩)
    · rw [full, h₁, g.connect_eq_nil_of_true h₂, g.inT_eq_nil h₁ h₂] at h
      simp only [if_true, List.reverse_nil, List.append_nil] at h
      exact Or.inl ⟨d, h⟩

/-- A segment of the placed side `S` is not horizontal. -/
theorem inS_segment {x : D.Dart} {P Q : ℤ × ℤ} (h : [P, Q] <:+: g.inS x) :
    P.2 ≤ -1 ∧ Q.2 ≤ -1 ∧ (P.2 ≠ -1 ∨ Q.2 ≠ -1) := by
  obtain ⟨hP, hQ⟩ := pair_infix_mem h
  refine ⟨(g.mem_inS hP).1, (g.mem_inS hQ).1, ?_⟩
  obtain ⟨l, hl, e⟩ := List.infix_map_iff.1 h
  obtain ⟨a, b, rfl⟩ : ∃ a b, l = [a, b] := List.length_eq_two.1 (by
    have := congrArg List.length e
    simpa using this.symm)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  have := g.drawS.step x a b hl
  simp only [place]
  omega

/-- A segment of the placed other side is not horizontal. -/
theorem inT_segment {x : D.Dart} {P Q : ℤ × ℤ} (h : [P, Q] <:+: g.inT x) :
    g.top ≤ P.2 ∧ g.top ≤ Q.2 ∧ (P.2 ≠ g.top ∨ Q.2 ≠ g.top) := by
  obtain ⟨hP, hQ⟩ := pair_infix_mem h
  refine ⟨g.mem_inT hP, g.mem_inT hQ, ?_⟩
  obtain ⟨l, hl, e⟩ := List.infix_map_iff.1 h
  obtain ⟨a, b, rfl⟩ : ∃ a b, l = [a, b] := List.length_eq_two.1 (by
    have := congrArg List.length e
    simpa using this.symm)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  have := g.drawT.step x a b hl
  simp only [place]
  omega

/-- The five segments of a connector, upper one first. -/
theorem infix_chain {σ : ℤ} {P Q : ℤ × ℤ} (h : [P, Q] <:+: g.chain σ) :
    (P = (σ, g.top) ∧ Q = (σ, g.top - 1)) ∨
    (P = (σ, g.top - 1) ∧ Q = (σ * (g.K + 2), g.top - 1)) ∨
    (P = (σ * (g.K + 2), g.top - 1) ∧ Q = (σ * (g.K + 2), 0)) ∨
    (P = (σ * (g.K + 2), 0) ∧ Q = (σ, 0)) ∨ (P = (σ, 0) ∧ Q = (σ, -1)) := by
  simp only [chain, pair_infix_cons_cons, pair_infix_singleton, or_false] at h
  exact h

/-- The height of a segment of a connector. -/
theorem inChain_segment {P Q : ℤ × ℤ} (h : g.InChain P Q) :
    -1 ≤ P.2 ∧ -1 ≤ Q.2 ∧ (P.2 ≠ -1 ∨ Q.2 ≠ -1) ∧ P.2 ≤ g.top ∧ Q.2 ≤ g.top ∧
      (P.2 ≠ g.top ∨ Q.2 ≠ g.top) := by
  have h1 := g.six_le_top
  obtain ⟨σ, -, h | h⟩ := h <;>
    rcases g.infix_chain h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only <;> omega

/-- Two segments of connectors meet at most in common ends, unless they are the same. -/
theorem meet_inChain {P Q P' Q' : ℤ × ℤ} (h : g.InChain P Q) (h' : g.InChain P' Q') {t t' : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t') :
    (P = P' ∧ Q = Q') ∨ (P = Q' ∧ Q = P') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  have hY : (6 : ℝ) ≤ (g.top : ℝ) := by exact_mod_cast g.six_le_top
  have hK : (2 : ℝ) ≤ (g.K : ℝ) := by exact_mod_cast g.two_le_K
  have hY' := g.six_le_top
  have hK' := g.two_le_K
  have key : ∀ σ σ' : ℤ, (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) → ∀ (P Q P' Q' : ℤ × ℤ) (t t' : ℝ),
      [P, Q] <:+: g.chain σ → [P', Q'] <:+: g.chain σ' → t ∈ Set.Icc (0 : ℝ) 1 →
      t' ∈ Set.Icc (0 : ℝ) 1 →
      segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t' →
      (P = P' ∧ Q = Q') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
    intro σ σ' hσ hσ' P Q P' Q' t t' hi hi' ht ht' heq
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
      rcases g.infix_chain hi with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases g.infix_chain hi' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | (refine Or.inr (ends_of_perpendicular ?_ ?_ ?_ ?_ ?_ ?_ heq) <;> simp <;> omega)
      | (refine Or.inr (ends_of_perpendicular ?_ ?_ ?_ ?_ ?_ ?_ heq.symm).symm <;> simp <;> omega)
      | (exfalso
         simp only [segPoint, realPoint, Prod.mk.injEq, Int.cast_mul, Int.cast_add, Int.cast_sub,
           Int.cast_one, Int.cast_neg, Int.cast_zero, Int.cast_ofNat] at heq
         obtain ⟨hx, hy⟩ := heq
         obtain ⟨ht0, ht1⟩ := ht
         obtain ⟨ht0', ht1'⟩ := ht'
         nlinarith [hx, hy])
  obtain ⟨σ, hσ, hi | hi⟩ := h <;> obtain ⟨σ', hσ', hi' | hi'⟩ := h'
  · rcases key σ σ' hσ hσ' _ _ _ _ _ _ hi hi' ht ht' heq with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  · rw [segPoint_comm (realPoint P') (realPoint Q')] at heq
    rcases key σ σ' hσ hσ' _ _ _ _ _ _ hi hi' ht (flip_mem_Icc ht') heq with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨e.1, end_of_flip e.2⟩)
  · rw [segPoint_comm (realPoint P) (realPoint Q)] at heq
    rcases key σ σ' hσ hσ' _ _ _ _ _ _ hi hi' (flip_mem_Icc ht) ht' heq with e | e
    · exact Or.inr (Or.inl ⟨e.2, e.1⟩)
    · exact Or.inr (Or.inr ⟨end_of_flip e.1, e.2⟩)
  · rw [segPoint_comm (realPoint P) (realPoint Q),
      segPoint_comm (realPoint P') (realPoint Q')] at heq
    rcases key σ σ' hσ hσ' _ _ _ _ _ _ hi hi' (flip_mem_Icc ht) (flip_mem_Icc ht') heq with e | e
    · exact Or.inl ⟨e.2, e.1⟩
    · exact Or.inr (Or.inr ⟨end_of_flip e.1, end_of_flip e.2⟩)

/-- **Two segments of the glued paths meet at most in common ends.** -/
theorem meet_full {d d' : D.Dart} {P Q P' Q' : ℤ × ℤ} (hi : [P, Q] <:+: g.full d)
    (hi' : [P', Q'] <:+: g.full d') {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t') :
    (P = P' ∧ Q = Q') ∨ (P = Q' ∧ Q = P') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  have h1 := g.six_le_top
  rcases g.classify hi with ⟨x, a⟩ | ⟨x, a⟩ | a <;>
    rcases g.classify hi' with ⟨x', b⟩ | ⟨x', b⟩ | b
  · exact meet_seg_place g.drawS one_ne_zero a b ht ht' heq
  · obtain ⟨a1, a2, a3⟩ := g.inS_segment a
    obtain ⟨b1, b2, b3⟩ := g.inT_segment b
    exact Or.inr (Or.inr (ends_of_snd_le a1 a2 (by omega) (by omega) a3 (by omega) ht ht' heq))
  · obtain ⟨a1, a2, a3⟩ := g.inS_segment a
    obtain ⟨b1, b2, b3, -⟩ := g.inChain_segment b
    exact Or.inr (Or.inr (ends_of_snd_le a1 a2 b1 b2 a3 b3 ht ht' heq))
  · obtain ⟨a1, a2, a3⟩ := g.inT_segment a
    obtain ⟨b1, b2, b3⟩ := g.inS_segment b
    exact Or.inr (Or.inr
      (ends_of_snd_le b1 b2 (by omega) (by omega) b3 (by omega) ht' ht heq.symm).symm)
  · exact meet_seg_place g.drawT (by norm_num) a b ht ht' heq
  · obtain ⟨a1, a2, a3⟩ := g.inT_segment a
    obtain ⟨-, -, -, b1, b2, b3⟩ := g.inChain_segment b
    exact Or.inr (Or.inr (ends_of_snd_le b1 b2 a1 a2 b3 a3 ht' ht heq.symm).symm)
  · obtain ⟨a1, a2, a3, -⟩ := g.inChain_segment a
    obtain ⟨b1, b2, b3⟩ := g.inS_segment b
    exact Or.inr (Or.inr (ends_of_snd_le b1 b2 a1 a2 b3 a3 ht' ht heq.symm).symm)
  · obtain ⟨-, -, -, a1, a2, a3⟩ := g.inChain_segment a
    obtain ⟨b1, b2, b3⟩ := g.inT_segment b
    exact Or.inr (Or.inr (ends_of_snd_le a1 a2 b1 b2 a3 b3 ht ht' heq))
  · exact g.meet_inChain a b ht ht' heq

end CutPieces

end StandardForms.TuraevGenusZero
