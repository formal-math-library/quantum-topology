/-
Ladder bands up to an increasing renumbering of their vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.LadderBand

/-!
# Shapes of ladder bands

A ladder band only depends on the order of its vertices.  Its shape numbers them increasingly,
and a plan chosen for every shape serves all bands of that shape, so that a band keeps its plan
when the curve under it becomes a part of a larger one.

## Main definitions

* `TuraevViro.Excision.LadderShape`: the shapes, with their plans `LadderShape.plan`.
* `TuraevViro.Excision.IsShapeOf`: the shape of a ladder.

## Main results

* `TuraevViro.Excision.exists_isShapeOf`, `TuraevViro.Excision.IsShapeOf.eq`: a ladder with
  twice as many vertices as sides has one shape.
* `TuraevViro.Excision.IsShapeOf.map`: increasing maps keep the shape.
* `TuraevViro.Excision.IsShapeOf.exists_isBandClosure`: a band takes the plan of its shape.
-/

open PreAbstractSimplicialComplex StringNet

noncomputable section

namespace TuraevViro.Excision

/-- A ladder band between two circles of `period` vertices, on `period + period` vertices
numbered in their order. -/
structure LadderShape where
  /-- The number of sides of each circle. -/
  period : ℕ
  period_pos : 0 < period
  /-- The vertices of the first circle. -/
  fst : ℕ → Fin (period + period)
  /-- The vertices of the second circle. -/
  snd : ℕ → Fin (period + period)
  /-- The diagonals. -/
  turn : ℕ → Bool
  fst_closed : fst period = fst 0
  snd_closed : snd period = snd 0

namespace LadderShape

variable (s : LadderShape)

/-- The triangles of a shape. -/
abbrev triangle : Fin s.period ⊕ Fin s.period → Fin (s.period + s.period) ×
    Fin (s.period + s.period) × Fin (s.period + s.period) :=
  ladderTriangle s.fst s.snd s.turn

/-- The sides of a shape. -/
abbrev Side : Type :=
  BandSide s.triangle

/-- The triangles of a shape as lists of sides. -/
abbrev word : Fin s.period ⊕ Fin s.period → List s.Side :=
  bandWord s.triangle

/-- The sides of the merged band of a shape. -/
def sides : List s.Side :=
  (exists_ladderPlan s.fst s.snd s.turn s.period_pos s.fst_closed s.snd_closed).choose

/-- **The plan of a shape.** -/
def plan : MergePlan s.word s.sides :=
  (exists_ladderPlan s.fst s.snd s.turn s.period_pos s.fst_closed s.snd_closed).choose_spec.choose

/-- The properties of the plan of a shape. -/
theorem plan_spec :
    s.sides.map (·.1) = (List.range s.period).map (fun i => (s.fst i, s.fst (i + 1))) ++
        (s.fst 0, s.snd 0) :: ((List.range s.period).map (fun j => (s.snd j, s.snd (j + 1))) ++
          [(s.snd 0, s.fst 0)]) ∧
      s.plan.faces.Nodup ∧ (∀ j, j ∈ s.plan.faces) ∧ s.plan.spokes ≠ [] ∧
      ∀ e ∈ s.plan.spokes, e.2.1 = e.1.1.swap :=
  (exists_ladderPlan s.fst s.snd s.turn s.period_pos s.fst_closed
    s.snd_closed).choose_spec.choose_spec

/-- Every triangle of a shape has a side. -/
theorem word_ne (j : Fin s.period ⊕ Fin s.period) : s.word j ≠ [] := fun h => by
  have := congrArg List.length ((map_val_bandWord s.triangle j).symm.trans
    (congrArg (List.map (·.1)) h))
  rw [bandSides, (triangleSides_isRotated _ _ _).perm.length_eq] at this
  exact absurd this (by simp)

/-- Every side of a shape is a side of a triangle. -/
theorem exists_mem_word (x : s.Side) : ∃ j, x ∈ s.word j := by
  obtain ⟨j, hj⟩ := x.2
  exact ⟨j, List.mem_map.2 ⟨⟨x.1, hj⟩, List.mem_attach _ _, Subtype.ext rfl⟩⟩

end LadderShape

variable {m : ℕ} {p : ℕ} {x y : ℕ → Fin m} {χ : ℕ → Bool}

/-- The shape `s` of the ladder with the circles `x` and `y` and the diagonals `χ`: the map `o`
numbers the vertices of the two circles increasingly. -/
structure IsShapeOf (s : LadderShape) (p : ℕ) (x y : ℕ → Fin m) (χ : ℕ → Bool)
    (o : Fin (s.period + s.period) → Fin m) : Prop where
  period_eq : s.period = p
  strictMono : StrictMono o
  fst_eq : o ∘ s.fst = x
  snd_eq : o ∘ s.snd = y
  turn_eq : s.turn = χ
  mem_circles : ∀ i, (∃ l, x l = o i) ∨ ∃ l, y l = o i

/-- **A ladder has one shape.** -/
theorem IsShapeOf.eq {s s' : LadderShape} {o : Fin (s.period + s.period) → Fin m}
    {o' : Fin (s'.period + s'.period) → Fin m} (h : IsShapeOf s p x y χ o)
    (h' : IsShapeOf s' p x y χ o') : s = s' := by
  obtain ⟨P, hP, F, S, t, hF, hS⟩ := s
  obtain ⟨P', hP', F', S', t', hF', hS'⟩ := s'
  obtain rfl : P = P' := h.period_eq.trans h'.period_eq.symm
  have hmem : ∀ {o₁ o₂ : Fin (P + P) → Fin m} {F₂ S₂ : ℕ → Fin (P + P)}, o₂ ∘ F₂ = x →
      o₂ ∘ S₂ = y → (∀ i, (∃ l, x l = o₁ i) ∨ ∃ l, y l = o₁ i) →
        Set.range o₁ ⊆ Set.range o₂ := by
    rintro o₁ o₂ F₂ S₂ rfl rfl hc - ⟨i, rfl⟩
    exact (hc i).elim (fun ⟨l, e⟩ => ⟨_, e⟩) fun ⟨l, e⟩ => ⟨_, e⟩
  obtain rfl : o = o' := (h.strictMono.range_inj h'.strictMono).1
    ((hmem h'.fst_eq h'.snd_eq h.mem_circles).antisymm (hmem h.fst_eq h.snd_eq h'.mem_circles))
  obtain rfl : F = F' := funext fun l => h.strictMono.injective
    (congrFun (h.fst_eq.trans h'.fst_eq.symm) l)
  obtain rfl : S = S' := funext fun l => h.strictMono.injective
    (congrFun (h.snd_eq.trans h'.snd_eq.symm) l)
  obtain rfl : t = t' := h.turn_eq.trans h'.turn_eq.symm
  rfl

/-- The numbering of a ladder by its shape is unique. -/
theorem IsShapeOf.order_eq {s s' : LadderShape} {o : Fin (s.period + s.period) → Fin m}
    {o' : Fin (s'.period + s'.period) → Fin m} (h : IsShapeOf s p x y χ o)
    (h' : IsShapeOf s' p x y χ o') (e : s = s') (i : Fin (s.period + s.period)) :
    o i = o' (Fin.cast (congrArg (fun s : LadderShape => s.period + s.period) e) i) := by
  subst e
  have hmem : ∀ {o₁ o₂ : Fin (s.period + s.period) → Fin m}, o₂ ∘ s.fst = x → o₂ ∘ s.snd = y →
      (∀ i, (∃ l, x l = o₁ i) ∨ ∃ l, y l = o₁ i) → Set.range o₁ ⊆ Set.range o₂ := by
    rintro o₁ o₂ rfl rfl hc - ⟨i, rfl⟩
    exact (hc i).elim (fun ⟨l, e⟩ => ⟨_, e⟩) fun ⟨l, e⟩ => ⟨_, e⟩
  exact congrFun ((h.strictMono.range_inj h'.strictMono).1
    ((hmem h'.fst_eq h'.snd_eq h.mem_circles).antisymm (hmem h.fst_eq h.snd_eq h'.mem_circles))) i

/-- **A ladder with twice as many vertices as sides has a shape.** -/
theorem exists_isShapeOf (hp : 0 < p) (hx : x p = x 0) (hy : y p = y 0)
    (hcard : (Set.range x ∪ Set.range y).ncard = p + p) :
    ∃ (s : LadderShape) (o : Fin (s.period + s.period) → Fin m), IsShapeOf s p x y χ o := by
  classical
  let V : Finset (Fin m) := (Set.range x ∪ Set.range y).toFinset
  have hV : V.card = p + p := (Set.ncard_eq_toFinset_card' _).symm.trans hcard
  let e := V.orderIsoOfFin hV
  have hxV : ∀ l, x l ∈ V := fun l => Set.mem_toFinset.2 (Or.inl ⟨l, rfl⟩)
  have hyV : ∀ l, y l ∈ V := fun l => Set.mem_toFinset.2 (Or.inr ⟨l, rfl⟩)
  refine ⟨⟨p, hp, fun l => e.symm ⟨x l, hxV l⟩, fun l => e.symm ⟨y l, hyV l⟩, χ,
    congrArg e.symm (Subtype.ext hx), congrArg e.symm (Subtype.ext hy)⟩,
    fun i => (e i).1, rfl, fun i j h => e.strictMono h, ?_, ?_, rfl, fun i => ?_⟩
  · exact funext fun l => congrArg Subtype.val (e.apply_symm_apply _)
  · exact funext fun l => congrArg Subtype.val (e.apply_symm_apply _)
  · exact (Set.mem_toFinset.1 (show (e i).1 ∈ V from (e i).2) :)

/-- **Increasing maps keep the shape.** -/
theorem IsShapeOf.map {s : LadderShape} {o : Fin (s.period + s.period) → Fin m}
    (h : IsShapeOf s p x y χ o) {m' : ℕ} {φ : Fin m → Fin m'} (hφ : StrictMono φ) :
    IsShapeOf s p (φ ∘ x) (φ ∘ y) χ (φ ∘ o) where
  period_eq := h.period_eq
  strictMono := hφ.comp h.strictMono
  fst_eq := congrArg (φ ∘ ·) h.fst_eq
  snd_eq := congrArg (φ ∘ ·) h.snd_eq
  turn_eq := h.turn_eq
  mem_circles i := (h.mem_circles i).imp (fun ⟨l, e⟩ => ⟨l, congrArg φ e⟩)
    fun ⟨l, e⟩ => ⟨l, congrArg φ e⟩

/-- The triangles of the ladder with the numbers of a shape mapped. -/
theorem ladderTriangle_comp {m' : ℕ} (φ : Fin m → Fin m') (j : Fin p ⊕ Fin p) :
    ladderTriangle (φ ∘ x) (φ ∘ y) χ j = Prod.map φ (Prod.map φ φ) (ladderTriangle x y χ j) := by
  rcases j with i | i <;> simp only [ladderTriangle, Function.comp_apply, Prod.map_apply] <;>
    cases χ i <;> rfl

variable {n₀ n : ℕ} {ι₀ ι : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v}

open Classical in
/-- **A band takes the plan of its shape.** -/
theorem IsShapeOf.exists_isBandClosure {s : LadderShape}
    {o : Fin (s.period + s.period) → Fin m} (hsh : IsShapeOf s p x y χ o)
    {L : List (BandSide (ladderTriangle (p := p) x y χ))}
    {Pl : MergePlan (bandWord (ladderTriangle (p := p) x y χ)) L}
    (hL : L.map (·.1) = (List.range p).map (fun i => (x i, x (i + 1))) ++
      (x 0, y 0) :: ((List.range p).map (fun j => (y j, y (j + 1))) ++ [(y 0, x 0)]))
    (hall₀ : ∀ j, j ∈ Pl.faces) {a b : ι₀} {i : Fin n₀ → Fin n} {jD : ι → ι₀}
    {emb : BandSide (ladderTriangle (p := p) x y χ) → K.Dart}
    {tri : Fin p ⊕ Fin p → K.OrdTriangle} {c : K.Dart}
    (h : IsBandClosure Pl U T a b i jD emb tri c) {g : Fin m → Fin n}
    (hemb : ∀ d, (emb d).1 = (g d.1.1, g d.1.2)) :
    ∃ (emb' : s.Side → K.Dart) (tri' : Fin s.period ⊕ Fin s.period → K.OrdTriangle),
      (∀ d, (emb' d).1 = (g (o d.1.1), g (o d.1.2))) ∧
        IsBandClosure s.plan U T a b i jD emb' tri' c := by
  obtain ⟨P, hP, F, S, t, hF, hS⟩ := s
  obtain ⟨rfl, ho, hx, hy, ht, -⟩ := hsh
  dsimp only at hx hy ht
  subst hx hy ht
  obtain ⟨hsides, hnd, hall, -, hswap⟩ := (LadderShape.mk P hP F S t hF hS).plan_spec
  have hτ : ∀ j, bandSides (ladderTriangle (p := P) (o ∘ F) (o ∘ S) t) j =
      (bandSides (ladderTriangle (p := P) F S t) j).map (Prod.map o o) := fun j => by
    simp only [bandSides, ladderTriangle_comp, Prod.map_fst, Prod.map_snd]
    exact (map_triangleSides ho _ _ _).symm
  let φ : BandSide (ladderTriangle (p := P) F S t) →
      BandSide (ladderTriangle (p := P) (o ∘ F) (o ∘ S) t) := fun d =>
    ⟨Prod.map o o d.1, d.2.imp fun j hj => (hτ j).symm ▸ List.mem_map_of_mem hj⟩
  have hword : ∀ j, (bandWord (ladderTriangle (p := P) F S t) j).map φ =
      bandWord (ladderTriangle (p := P) (o ∘ F) (o ∘ S) t) j := fun j =>
    List.map_injective_iff.2 Subtype.val_injective (by
      rw [map_val_bandWord, List.map_map, hτ, ← map_val_bandWord, List.map_map]
      rfl)
  have hsides' : (LadderShape.mk P hP F S t hF hS).sides.map φ = L :=
    List.map_injective_iff.2 Subtype.val_injective (by
      refine Eq.trans ?_ hL.symm
      rw [List.map_map, show (Subtype.val ∘ φ) = Prod.map o o ∘ Subtype.val from rfl,
        ← List.map_map]
      refine (congrArg (List.map (Prod.map o o)) hsides).trans ?_
      simp [List.map_map, Function.comp_def])
  have hflip : ∀ e ∈ (LadderShape.mk P hP F S t hF hS).plan.spokes,
      (emb (φ e.1)).swap = emb (φ e.2) := fun e he => Subtype.ext (by
    show Prod.swap (emb (φ e.1)).1 = _
    rw [hemb, hemb]
    simp [φ, hswap e he])
  refine ⟨emb ∘ φ, tri, fun d => hemb (φ d), ⟨h.strictMono, h.image_mem, h.orientation, h.ne,
    h.disc_injective, h.exists_disc, h.disc_ne, h.disc_sides, ⟨h.band.cell_injective, hnd,
      fun j => by rw [← List.map_map, hword]; exact h.band.walk_eq j, hflip, fun e he => ?_⟩,
    fun t' => (h.triangle_cases t').imp_right fun ⟨j, _, hj⟩ => ⟨j, hall j, hj⟩, fun t₀ j _ => ?_,
    ?_, h.cut_lt⟩⟩
  · show (emb (φ e.1)).1.1 ≠ (emb (φ e.2)).1.1
    rw [← hflip e he]
    exact (emb (φ e.1)).2.1
  · exact h.triangle_ne t₀ j (hall₀ j)
  · rw [← List.map_map, hsides']
    exact h.merged_sides

end TuraevViro.Excision

end
