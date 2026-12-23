/-
Ladder bands in surfaces closed by discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.LadderPlan

/-!
# Bands in a triangulated surface

A band of triangles between two circles is described on an ordered set of vertices of the band
alone: its oriented triangles, and of every triangle the sides in the order in which a surface
closed by discs lists them, which is fixed by the order of the vertices and the orientation.  Two
surfaces that contain the band in the same order of vertices so merge it by one plan.  For a
ladder band, between circles with equally many sides, there is a plan.

* `TuraevViro.Excision.triangleSides`: the sides of an oriented triangle with ordered vertices.
* `TuraevViro.Excision.BandSide`, `bandWord`: the sides and the triangles of a band.
* `TuraevViro.Excision.isBandClosure_of_triangles`: **a surface with a band of triangles and a
  plan of the band is a band closure**.
* `TuraevViro.Excision.ladderTriangle`, `exists_ladderPlan`: **the plan of a ladder band**.
-/

open PreAbstractSimplicialComplex StringNet

noncomputable section

namespace TuraevViro.Excision

namespace MergePlan

/-- A plan on the images of lists of sides comes from a plan on the lists. -/
theorem exists_of_map {α β : Type} {J : Type} {word : J → List α} {word' : J → List β} (φ : α → β)
    (h : ∀ j, (word j).map φ = word' j) {L' : List β} (P : MergePlan word' L') :
    ∃ (L : List α) (P₀ : MergePlan word L), L.map φ = L' ∧ P₀.faces = P.faces ∧
      P₀.spokes.map (Prod.map φ φ) = P.spokes := by
  induction P with
  | start j => exact ⟨word j, .start j, h j, rfl, rfl⟩
  | turn L₁ L₂ P ih =>
    obtain ⟨L, P₀, hL, hf, hs⟩ := ih
    obtain ⟨M₁, M₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hL
    exact ⟨M₂ ++ M₁, .turn M₁ M₂ P₀, List.map_append, hf, hs⟩
  | @merge a L' j R₁ b R₂ hw P ih =>
    obtain ⟨L, P₀, hL, hf, hs⟩ := ih
    obtain ⟨a₀, L₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hL
    obtain ⟨S₁, S₂, hS, rfl, hS'⟩ := List.map_eq_append_iff.1 ((h j).trans hw)
    obtain ⟨b₀, S₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hS'
    exact ⟨L₀ ++ (S₃ ++ S₁), .merge j S₁ b₀ S₃ hS P₀, by simp, congrArg (List.cons j) hf,
      congrArg (List.cons (φ a₀, φ b₀)) hs⟩

end MergePlan

section Sides

variable {W W' : Type} [LinearOrder W] [LinearOrder W']

/-- The sides of a triangle with the cyclic order `u, v, w`, from the side that ends at the
vertex in the middle. -/
def triangleSides (u v w : W) : List (W × W) :=
  if u < v ∧ v < w ∨ w < v ∧ v < u then [(u, v), (v, w), (w, u)]
  else if v < w ∧ w < u ∨ u < w ∧ w < v then [(v, w), (w, u), (u, v)]
  else [(w, u), (u, v), (v, w)]

/-- They are the three sides in their cyclic order. -/
theorem triangleSides_isRotated (u v w : W) :
    triangleSides u v w ~r [(u, v), (v, w), (w, u)] := by
  unfold triangleSides
  split_ifs
  exacts [List.IsRotated.refl _, ⟨2, rfl⟩, ⟨1, rfl⟩]

/-- An increasing map of the vertices keeps the order of the sides. -/
theorem map_triangleSides {f : W → W'} (hf : StrictMono f) (u v w : W) :
    (triangleSides u v w).map (Prod.map f f) = triangleSides (f u) (f v) (f w) := by
  simp only [triangleSides, hf.lt_iff_lt]
  split_ifs <;> rfl

/-- The list of three sides in cyclic order that starts with the one ending in the middle. -/
theorem eq_triangleSides {u v w a b c : W}
    (h : [(a, b), (b, c), (c, a)] ~r [(u, v), (v, w), (w, u)])
    (hb : a < b ∧ b < c ∨ c < b ∧ b < a) : [(a, b), (b, c), (c, a)] = triangleSides u v w := by
  obtain ⟨n, hn⟩ := h.symm
  rw [← List.rotate_mod] at hn
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  simp only [List.length_cons, List.length_nil] at hn
  rcases hm with e | e | e <;> rw [e] at hn <;>
    simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
      List.cons.injEq, Prod.mk.injEq, and_true] at hn <;>
    obtain ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, -, -⟩ := hn <;>
    unfold triangleSides <;> split_ifs <;> first | rfl | grind

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n}

/-- The listed sides of a triangle of a surface closed by discs are those of its cyclic order. -/
theorem walk_eq_triangleSides (T : DiscClosure K P v) {t : K.OrdTriangle} {x y z : Fin n}
    (h : (walk T.toMap (T.base.1 (Sum.inl t))).map (·.1) ~r [(x, y), (y, z), (z, x)]) :
    (walk T.toMap (T.base.1 (Sum.inl t))).map (·.1) = triangleSides x y z := by
  classical
  rw [T.walk_triangle] at h ⊢
  generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) = e at h ⊢
  cases e <;>
    simp only [List.map_cons, List.map_nil, OrdTriangle.side, Dart.swap] at h ⊢
  exacts [eq_triangleSides h (Or.inr ⟨t.2.1, t.2.2.1⟩),
    eq_triangleSides h (Or.inl ⟨t.2.1, t.2.2.1⟩)]

end Sides

section Band

variable {m : ℕ} {J : Type} (τ : J → Fin m × Fin m × Fin m)

/-- The sides of the triangle `j` of a band with the oriented triangles `τ`. -/
def bandSides (j : J) : List (Fin m × Fin m) :=
  triangleSides (τ j).1 (τ j).2.1 (τ j).2.2

/-- The sides of a band with the oriented triangles `τ`. -/
abbrev BandSide : Type :=
  {d : Fin m × Fin m // ∃ j, d ∈ bandSides τ j}

/-- The triangles of a band as lists of its sides. -/
def bandWord (j : J) : List (BandSide τ) :=
  (bandSides τ j).attach.map fun d => ⟨d.1, j, d.2⟩

/-- The sides of a triangle of a band, as pairs of vertices. -/
theorem map_val_bandWord (j : J) : (bandWord τ j).map (·.1) = bandSides τ j := by
  simp only [bandWord, List.map_map, Function.comp_def]
  exact List.attach_map_subtype_val _

variable {n₀ n : ℕ} {ι₀ ι : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}

/-- **A surface with a band of triangles between two circles of a subcomplex is a band closure**,
by a plan of the band alone. -/
theorem isBandClosure_of_triangles {p q : ℕ} {x y : ℕ → Fin m} {L : List (BandSide τ)}
    {Pl : MergePlan (bandWord τ) L}
    (hL : L.map (·.1) = (List.range p).map (fun i => (x i, x (i + 1))) ++
      (x 0, y 0) :: ((List.range q).map (fun j => (y j, y (j + 1))) ++ [(y 0, x 0)]))
    (hnd : Pl.faces.Nodup) (hall : ∀ j, j ∈ Pl.faces)
    (hswap : ∀ e ∈ Pl.spokes, e.2.1 = e.1.1.swap)
    {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀} {i : Fin n₀ → Fin n}
    {jD : ι → ι₀} (hi : StrictMono i) (himg : ∀ s ∈ K₀.faces, s.image i ∈ K.faces)
    (hor : ∀ t : K₀.OrdTriangle,
      ![i t.1.1, i t.1.2.1, i t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₀)
    (hab : a ≠ b) (hj : Function.Injective jD) (hex : ∀ j₀, j₀ ≠ a → j₀ ≠ b → ∃ j, jD j = j₀)
    (hjne : ∀ j, jD j ≠ a ∧ jD j ≠ b)
    (hdiscs : ∀ j, (walk T.toMap (T.base.1 (Sum.inr j))).map (·.1) =
      (walk U.toMap (U.base.1 (Sum.inr (jD j)))).map fun d => (i d.1.1, i d.1.2))
    {g : Fin m → Fin n} (hg : StrictMono g) {tri : J → K.OrdTriangle}
    (htri : ∀ j, (walk T.toMap (T.base.1 (Sum.inl (tri j)))).map (·.1) ~r
      [(g (τ j).1, g (τ j).2.1),
        (g (τ j).2.1, g (τ j).2.2),
        (g (τ j).2.2, g (τ j).1)])
    (htriinj : Function.Injective tri)
    (hcases : ∀ t, (∃ t₀, RelativeComplex.mapTriangle i hi himg t₀ = t) ∨ ∃ j, tri j = t)
    (hne : ∀ t₀ j, RelativeComplex.mapTriangle i hi himg t₀ ≠ tri j)
    (ha : (walk U.toMap (U.base.1 (Sum.inr a))).map (fun d => (i d.1.1, i d.1.2)) =
      (List.range p).map fun l => (g (x l), g (x (l + 1))))
    (hb : (walk U.toMap (U.base.1 (Sum.inr b))).map (fun d => (i d.1.1, i d.1.2)) =
      (List.range q).map fun l => (g (y l), g (y (l + 1))))
    (hlt : g (y 0) < g (x 0)) :
    ∃ (emb : BandSide τ → K.Dart) (c : K.Dart),
      (∀ d, (emb d).1 = (g d.1.1, g d.1.2)) ∧ c.1 = (g (x 0), g (y 0)) ∧
        IsBandClosure Pl U T a b i jD emb tri c := by
  classical
  have hwalk : ∀ j, (walk T.toMap (T.base.1 (Sum.inl (tri j)))).map (·.1) =
      (bandWord τ j).map fun d => (g d.1.1, g d.1.2) := fun j => by
    refine (walk_eq_triangleSides T (htri j)).trans ?_
    rw [← map_triangleSides hg, ← bandSides, ← map_val_bandWord, List.map_map]
    rfl
  have hface : ∀ d : BandSide τ, ∃ e : K.Dart, e.1 = (g d.1.1, g d.1.2) := fun d => by
    obtain ⟨j, hj⟩ := d.2
    have : (g d.1.1, g d.1.2) ∈ (bandWord τ j).map fun d => (g d.1.1, g d.1.2) :=
      List.mem_map.2 ⟨d, List.mem_map.2 ⟨⟨d.1, hj⟩, List.mem_attach _ _, Subtype.ext rfl⟩, rfl⟩
    rw [← hwalk] at this
    obtain ⟨e, -, he⟩ := List.mem_map.1 this
    exact ⟨e, he⟩
  choose emb hemb using hface
  have hLg : (L.map emb).map (·.1) = (List.range p).map (fun l => (g (x l), g (x (l + 1)))) ++
      (g (x 0), g (y 0)) :: ((List.range q).map (fun l => (g (y l), g (y (l + 1)))) ++
        [(g (y 0), g (x 0))]) := by
    have := congrArg (List.map (Prod.map g g)) hL
    simpa [List.map_map, Function.comp_def, hemb, Prod.map] using this
  obtain ⟨c, hc⟩ : ∃ c : K.Dart, c.1 = (g (x 0), g (y 0)) := by
    have hm : (g (x 0), g (y 0)) ∈ (L.map emb).map (·.1) := by simp [hLg]
    obtain ⟨c, -, hc⟩ := List.mem_map.1 hm
    exact ⟨c, hc⟩
  refine ⟨emb, c, hemb, hc, ⟨hi, himg, hor, hab, hj, hex, hjne, hdiscs, ?_,
    fun t => (hcases t).imp_right fun ⟨j, hj⟩ => ⟨j, hall j, hj⟩, fun t₀ j _ => hne t₀ j, ?_,
    by rwa [hc]⟩⟩
  · refine ⟨fun j j' e => htriinj (Sum.inl.inj e), hnd, fun j => ?_, fun e he => ?_, fun e he => ?_⟩
    · refine List.map_injective_iff.2 Subtype.val_injective ?_
      rw [List.map_map]
      refine Eq.trans ?_ (hwalk j).symm
      exact List.map_congr_left fun d _ => hemb d
    · refine Subtype.ext ?_
      show (Prod.swap (emb e.1).1) = _
      rw [hemb, hemb, hswap e he]
      rfl
    · intro hv
      have h₁ : (emb e.1).1.1 = (emb e.2).1.1 := hv
      rw [hemb e.2, hswap e he] at h₁
      refine (emb e.1).2.1 (h₁.trans ?_)
      rw [hemb]
      rfl
  · rw [ha, hb, hLg, hc]
    simp [Dart.swap, hc]

end Band

section Ladder

variable {m p : ℕ} (x y : ℕ → Fin m) (χ : ℕ → Bool)

/-- The oriented triangles of the ladder band between the circles `x 0, …, x p` and `y 0, …, y p`:
two in the square between the side from `x i` and that to `y (p - i)`, divided by the diagonal
from `x (i + 1)` when `χ i` and from `x i` otherwise. -/
def ladderTriangle : Fin p ⊕ Fin p → Fin m × Fin m × Fin m
  | .inl i => (cond (χ i) (y (p - i)) (y (p - (i + 1))), x i, x (i + 1))
  | .inr i => (y (p - (i + 1)), y (p - i), cond (χ i) (x (i + 1)) (x i))

/-- **The plan of a ladder band**: it uses every triangle once and leaves the two circles and
the cut between their first vertices; only inner edges are erased. -/
theorem exists_ladderPlan (hp : 1 ≤ p) (hx : x p = x 0) (hy : y p = y 0) :
    ∃ (L : List (BandSide (ladderTriangle (p := p) x y χ)))
      (Pl : MergePlan (bandWord (ladderTriangle (p := p) x y χ)) L),
      L.map (·.1) = (List.range p).map (fun i => (x i, x (i + 1))) ++
          (x 0, y 0) :: ((List.range p).map (fun j => (y j, y (j + 1))) ++ [(y 0, x 0)]) ∧
        Pl.faces.Nodup ∧ (∀ j, j ∈ Pl.faces) ∧ Pl.spokes ≠ [] ∧
        ∀ e ∈ Pl.spokes, e.2.1 = e.1.1.swap := by
  classical
  let f : ℕ → Fin p ⊕ Fin p := fun i => Sum.inl ⟨i % p, Nat.mod_lt _ (by omega)⟩
  let g : ℕ → Fin p ⊕ Fin p := fun j => Sum.inr ⟨j % p, Nat.mod_lt _ (by omega)⟩
  obtain ⟨Pl, hfaces, hne, hspokes⟩ := MergePlan.exists_ladder
    (word := bandSides (ladderTriangle (p := p) x y χ)) Prod.mk x χ hp y hx hy f g
    (fun i hi => by
      have hf : f i = Sum.inl ⟨i, hi⟩ := congrArg Sum.inl (Fin.ext (Nat.mod_eq_of_lt hi))
      rw [hf]
      exact triangleSides_isRotated _ _ _)
    (fun j hj => by
      have hg : g j = Sum.inr ⟨j, hj⟩ := congrArg Sum.inr (Fin.ext (Nat.mod_eq_of_lt hj))
      rw [hg]
      exact triangleSides_isRotated _ _ _)
  obtain ⟨L, P₀, hL, hf, hs⟩ := MergePlan.exists_of_map (φ := Subtype.val)
    (map_val_bandWord _) Pl
  refine ⟨L, P₀, hL, hf ▸ hfaces.nodup_iff.2 ?_, fun j => hf ▸ hfaces.mem_iff.2 ?_,
    fun e => hne (by rw [← hs, e, List.map_nil]), fun e he => ?_⟩
  · refine List.nodup_append'.2 ⟨List.nodup_range.map_on fun i hi i' hi' e => ?_,
      List.nodup_range.map_on fun i hi i' hi' e => ?_, List.disjoint_left.2 fun z hz hz' => ?_⟩
    · simpa [f, Nat.mod_eq_of_lt (List.mem_range.1 hi), Nat.mod_eq_of_lt (List.mem_range.1 hi')]
        using e
    · simpa [g, Nat.mod_eq_of_lt (List.mem_range.1 hi), Nat.mod_eq_of_lt (List.mem_range.1 hi')]
        using e
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hz'
      exact Sum.inr_ne_inl hj
  · rcases j with i | j
    · exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2,
        congrArg Sum.inl (Fin.ext (Nat.mod_eq_of_lt i.2))⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 j.2,
        congrArg Sum.inr (Fin.ext (Nat.mod_eq_of_lt j.2))⟩)
  · obtain ⟨u, w, h⟩ := hspokes (e.1.1, e.2.1) (hs ▸ List.mem_map_of_mem he)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [h₁, h₂, Prod.swap_prod_mk]

end Ladder

end TuraevViro.Excision
