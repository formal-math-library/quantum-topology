/-
Moving loops in the punctured torus.
-/
import Canon.Lemmas.Published5.TorusRose

/-!
# Moving loops in the punctured torus

Two loops in the torus without the origin, which have the same base point at every time, give a
homotopy of maps of the thickened fat graph `torusRose`.

## Main definitions

* `Published5.Follows f w`: the path `f` runs along the edge path `w`.
* `Published5.MovingLoops`: two such loops.
* `Published5.MovingLoops.homotopy`: the homotopy.
* `Published5.MovingLoops.last`: its last map, as a map of the thickened graph to itself.

## Main results

* `Published5.MovingLoops.homotopic`: a self-map of the punctured torus that takes the graph to the
  loops at the time zero is homotopic to the last map.
* `Published5.MovingLoops.last_stripPoint`: the last map runs along edge paths when the loops do.
-/

noncomputable section

open Set unitInterval

namespace Published5

/-- The path `f` in the plane runs with constant speed over the edge path `w` in the torus. -/
def Follows (f : ℝ → ℝ × ℝ) (w : List (Fin 4)) : Prop :=
  ∀ (i : Fin w.length), ∀ s ∈ I, ∀ x, w.length * x = i + s →
    torusPoint (f x) = torusPoint (squareSide w[i] s)

/-- The reversed path runs over the reversed edge path. -/
theorem Follows.reverse {f : ℝ → ℝ × ℝ} {w : List (Fin 4)} (hf : Follows f w) :
    Follows (fun x => f (1 - x)) (w.map (· + 2)).reverse := by
  intro i s hs x hx
  have hi : (i : ℕ) < w.length := by simpa using i.2
  have hi' : w.length - 1 - i < w.length := by lia
  have hc : ((w.length - 1 - i : ℕ) : ℝ) = w.length - 1 - i := by
    rw [Nat.sub_sub, Nat.cast_sub (by lia)]
    push_cast
    ring
  have hx' : (w.length : ℝ) * x = i + s := by simpa using hx
  refine (hf ⟨_, hi'⟩ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (1 - x) ?_).trans ?_
  · rw [mul_sub, hx', hc]
    ring
  · refine (torusPoint_squareSide_add_two _ _).symm.trans ?_
    rw [sub_sub_cancel]
    simp [List.getElem_reverse]

/-- Two loops in the torus without the origin, which move with the time `s`.  The points `a s x` and
`b s x` of the plane lie over the points of the loops at the parameter `x`. -/
structure MovingLoops where
  /-- The first loop. -/
  a : ℝ → ℝ → ℝ × ℝ
  /-- The second loop. -/
  b : ℝ → ℝ → ℝ × ℝ
  continuous_a : Continuous fun p : ℝ × ℝ => a p.1 p.2
  continuous_b : Continuous fun p : ℝ × ℝ => b p.1 p.2
  a_ne : ∀ s ∈ I, ∀ x ∈ I, torusPoint (a s x) ≠ 0
  b_ne : ∀ s ∈ I, ∀ x ∈ I, torusPoint (b s x) ≠ 0
  a_one : ∀ s ∈ I, torusPoint (a s 1) = torusPoint (a s 0)
  b_zero : ∀ s ∈ I, torusPoint (b s 0) = torusPoint (a s 0)
  b_one : ∀ s ∈ I, torusPoint (b s 1) = torusPoint (a s 0)

namespace MovingLoops

variable (L : MovingLoops)

/-- The image of a half-edge at the time `s` and the parameter `x`. -/
def point (h : Fin 4) (s x : ℝ) : ℝ × ℝ :=
  ![L.a s x, L.b s x, L.a s (1 - x), L.b s (1 - x)] h

theorem continuous_point (h : Fin 4) : Continuous fun p : ℝ × ℝ => L.point h p.1 p.2 := by
  fin_cases h
  exacts [L.continuous_a, L.continuous_b,
    L.continuous_a.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, 1 - p.2)),
    L.continuous_b.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, 1 - p.2))]

theorem torusPoint_point_ne (h : Fin 4) {s x : ℝ} (hs : s ∈ I) (hx : x ∈ I) :
    torusPoint (L.point h s x) ≠ 0 := by
  have hx' : 1 - x ∈ I := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  fin_cases h
  exacts [L.a_ne s hs x hx, L.b_ne s hs x hx, L.a_ne s hs _ hx', L.b_ne s hs _ hx']

/-- All half-edges begin and end at the base point. -/
theorem torusPoint_point_end (h : Fin 4) {s : ℝ} (hs : s ∈ I) :
    torusPoint (L.point h s 0) = torusPoint (L.a s 0) ∧
      torusPoint (L.point h s 1) = torusPoint (L.a s 0) := by
  fin_cases h
  · exact ⟨rfl, L.a_one s hs⟩
  · exact ⟨L.b_zero s hs, L.b_one s hs⟩
  · exact ⟨(congrArg (torusPoint <| L.a s ·) (sub_zero 1)).trans (L.a_one s hs),
      congrArg (torusPoint <| L.a s ·) (sub_self 1)⟩
  · exact ⟨(congrArg (torusPoint <| L.b s ·) (sub_zero 1)).trans (L.b_one s hs),
      (congrArg (torusPoint <| L.b s ·) (sub_self 1)).trans (L.b_zero s hs)⟩

/-- The map of the thickened graph at the time `s`. -/
def map (s : I) : torusRose.surface → UnitAddCircle × UnitAddCircle :=
  Quot.lift (r := torusRose.StripRel) (fun p => torusPoint (L.point p.1 s p.2.1)) (by
    rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
    · have key (h : Fin 4) (x : ℝ) : L.point h s x = L.point (h + 2) s (1 - x) := by
        fin_cases h
        exacts [congrArg (L.a s) (sub_sub_cancel 1 x).symm,
          congrArg (L.b s) (sub_sub_cancel 1 x).symm, rfl, rfl]
      exact congrArg torusPoint (key h x)
    · exact (L.torusPoint_point_end h s.2).2.trans (L.torusPoint_point_end _ s.2).1.symm)

/-- The homotopy that the moving loops give. -/
def homotopy : C(I × torusRose.surface, ({0}ᶜ : Set (UnitAddCircle × UnitAddCircle))) where
  toFun p := ⟨L.map p.1 p.2, by
    obtain ⟨s, h, x, y⟩ := p
    exact L.torusPoint_point_ne h s.2 x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_of_strips fun h => ?_) _
    exact continuous_torusPoint.comp ((L.continuous_point h).comp
      (by fun_prop : Continuous fun p : I × I × Ico (0 : ℝ) 1 => ((p.1 : ℝ), (p.2.1 : ℝ))))

/-- The last map of the homotopy. -/
def last : C(torusRose.surface, torusRose.surface) where
  toFun z := torusRose.homeomorph.symm (L.homotopy (1, z))
  continuous_toFun := by fun_prop

/-- The last map runs along edge paths when the loops do at the end. -/
theorem last_stripPoint {g : Fin 4 → List (Fin 4)}
    (hg : ∀ h, g (h + 2) = ((g h).map (· + 2)).reverse)
    (ha : Follows (L.a 1) (g 0)) (hb : Follows (L.b 1) (g 1)) (h : Fin 4) (i : Fin (g h).length)
    (x s : I) (hx : (g h).length * (x : ℝ) = i + s) :
    L.last (torusRose.stripPoint h x 0) = torusRose.stripPoint (g h)[i] s 0 := by
  have key (h : Fin 4) : Follows (L.point h 1) (g h) := by
    fin_cases h
    exacts [ha, hb, hg 0 ▸ ha.reverse, hg 1 ▸ hb.reverse]
  refine torusRose.homeomorph.injective (Subtype.ext ?_)
  refine (congrArg Subtype.val (torusRose.homeomorph.apply_symm_apply _)).trans ?_
  refine (key h i s s.2 x hx).trans ?_
  simp [torusRose.homeomorph_stripPoint, squarePoint]

/-- A map of the torus without the origin that takes the graph to the loops at the time zero is
homotopic to the last map. -/
theorem homotopic (f : C(({0}ᶜ : Set (UnitAddCircle × UnitAddCircle)),
      ({0}ᶜ : Set (UnitAddCircle × UnitAddCircle))))
    (hf : ∀ h x, (f (torusRose.homeomorph (torusRose.stripPoint h x 0)) :
      UnitAddCircle × UnitAddCircle) = torusPoint (L.point h 0 x)) :
    (f.comp (toContinuousMap torusRose.homeomorph)).Homotopic
      ((toContinuousMap torusRose.homeomorph).comp L.last) := by
  let f' := f.comp (toContinuousMap torusRose.homeomorph)
  have h1 : f'.Homotopic (f'.comp ((squeeze torusRose).comp (.prodMk (.const _ 1) (.id _)))) :=
    ⟨{ toContinuousMap := f'.comp (squeeze torusRose)
       map_zero_left z := congrArg f' (squeeze_zero torusRose z)
       map_one_left _ := rfl }⟩
  refine h1.trans
    ⟨{ toContinuousMap := L.homotopy, map_zero_left z := ?_, map_one_left z := ?_ }⟩
  · obtain ⟨h, x, y⟩ := z
    refine Subtype.ext ((hf h x).symm.trans ?_)
    refine congrArg (fun y => (f (torusRose.homeomorph (torusRose.stripPoint h x y))).1) ?_
    exact (lower_one_left y).symm
  · exact (torusRose.homeomorph.apply_symm_apply _).symm

end MovingLoops

end Published5
