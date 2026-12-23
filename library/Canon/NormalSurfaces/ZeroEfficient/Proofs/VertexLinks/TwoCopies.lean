/-
Two copies of a gluing.
-/
import Canon.Lemmas.NormalSurfaces.Manifold.TwoCopies
import Canon.Lemmas.TopManifold.Closed

/-!
# Closed manifolds and vertices of two copies of a gluing

The gluing beside a copy of itself has twice as many tetrahedra, two copies of the glued space,
and at each vertex the corners and edge ends of the vertex in one copy.  It lets statements proved
for several tetrahedra reach gluings of one tetrahedron.

## Main results

* `NormalSurfaces.isClosedManifold_twoCopies`, `NormalSurfaces.isSphericalVertex_twoCopies_iff`.
-/

open TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The glued space of two copies is two copies of the glued space. -/
theorem nonempty_homeomorph_twoCopies :
    Nonempty ((twoCopies g).space ≃ₜ g.space ⊕ g.space) := by
  let side : Bool → g.space → g.space ⊕ g.space := fun b => bif b then .inl else .inr
  have hside : ∀ b, Continuous (side b) := fun b => by
    cases b
    exacts [continuous_inr, continuous_inl]
  let f : (twoCopies g).space → g.space ⊕ g.space :=
    Quot.lift (fun p => side p.1.2 (Quot.mk g.Glued ⟨p.1.1, p.2⟩)) fun p q ⟨a, ha, hq, hc⟩ => by
      have hb : q.1.2 = p.1.2 := (congrArg Prod.snd hq).symm
      show side p.1.2 _ = side q.1.2 _
      rw [hb]
      exact congrArg (side p.1.2) (Quot.sound ⟨a, ha, congrArg Prod.fst hq, hc⟩)
  let copy : Bool → g.space → (twoCopies g).space := fun b =>
    Quot.lift (fun p => Quot.mk (twoCopies g).Glued ⟨(p.1, b), p.2⟩) fun p q ⟨a, ha, hq, hc⟩ =>
      Quot.sound ⟨a, ha, Prod.ext hq rfl, hc⟩
  have hcopy : ∀ b, Continuous (copy b) := fun b =>
    continuous_quot_lift _ (continuous_sigma fun t =>
      continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ × Bool => stdSimplex ℝ (Fin 4))
        (i := (t, b))))
  refine ⟨
    { toFun := f
      invFun := Sum.elim (copy true) (copy false)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_quot_lift _ (continuous_sigma fun p =>
        (hside p.2).comp (continuous_quot_mk.comp
          (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := p.1))))
      continuous_invFun := (hcopy true).sumElim (hcopy false) }⟩
  · rintro ⟨⟨⟨t, b⟩, x⟩⟩
    cases b <;> rfl
  · rintro (⟨⟨t, x⟩⟩ | ⟨⟨t, x⟩⟩) <;> rfl

/-- Two copies of a closed manifold form a closed manifold. -/
theorem isClosedManifold_twoCopies {k : ℕ} (hM : TopManifold.IsClosedManifold k g.space) :
    TopManifold.IsClosedManifold k (twoCopies g).space :=
  (hM.sum hM).of_homeomorph (nonempty_homeomorph_twoCopies g).some.symm

/-- The class in one copy of a class of end pairs. -/
def copyEndPair (b : Bool) : g.EndPair → (twoCopies g).EndPair :=
  Quot.lift (fun x => (twoCopies g).endPair ((x.1, b), x.2)) fun x y ⟨a, hi, hj, h⟩ => by
    subst h
    exact ((twoCopies g).endPair_map (t := (x.1, b)) hi hj).symm

/-- Forgetting the copy. -/
def forgetCopy : (twoCopies g).EndPair → g.EndPair :=
  Quot.lift (fun x => g.endPair (x.1.1, x.2)) fun x y ⟨a, hi, hj, h⟩ => by
    subst h
    exact (g.endPair_map hi hj).symm

/-- The copy of a class. -/
def copyOf : (twoCopies g).EndPair → Bool :=
  Quot.lift (fun x => x.1.2) fun x y ⟨a, _, _, h⟩ => by
    subst h
    rfl

/-- The vertices in a copy are spherical exactly when the vertices of the gluing are. -/
theorem isSphericalVertex_twoCopies_iff (b : Bool) (v : g.EndPair) :
    (twoCopies g).IsSphericalVertex (copyEndPair g b v) ↔ g.IsSphericalVertex v := by
  have hback : ∀ w, copyEndPair g (copyOf g w) (forgetCopy g w) = w := fun w => by
    obtain ⟨x, rfl⟩ := (twoCopies g).exists_endPair w
    rfl
  have hforget : ∀ c w, forgetCopy g (copyEndPair g c w) = w := fun c w => by
    obtain ⟨x, rfl⟩ := g.exists_endPair w
    rfl
  have hcopy : ∀ c w, copyOf g (copyEndPair g c w) = c := fun c w => by
    obtain ⟨x, rfl⟩ := g.exists_endPair w
    rfl
  have htail : ∀ w, (twoCopies g).tail w = copyEndPair g (copyOf g w) (g.tail (forgetCopy g w)) :=
    fun w => by
      obtain ⟨x, rfl⟩ := (twoCopies g).exists_endPair w
      rfl
  let eC : g.CornerAt v ≃ (twoCopies g).CornerAt (copyEndPair g b v) :=
    { toFun := fun c => ⟨((c.1.1, b), c.1.2), congrArg (copyEndPair g b) c.2⟩
      invFun := fun c => ⟨(c.1.1.1, c.1.2),
        (congrArg (forgetCopy g) c.2).trans (hforget b v)⟩
      left_inv := fun c => rfl
      right_inv := fun c => Subtype.ext (Prod.ext (Prod.ext rfl
        ((congrArg (copyOf g) c.2).trans (hcopy b v)).symm) rfl) }
  let eE : g.EdgeFrom v ≃ (twoCopies g).EdgeFrom (copyEndPair g b v) :=
    { toFun := fun e => ⟨copyEndPair g b e.1, by
        rw [htail, hcopy, hforget, e.2.1], fun h => e.2.2 (by
          simpa [hforget] using congrArg (forgetCopy g) h)⟩
      invFun := fun e => ⟨forgetCopy g e.1, by
        simpa [htail, hforget] using congrArg (forgetCopy g) e.2.1, fun h => e.2.2 (by
          have hb := congrArg (copyOf g) e.2.1
          rw [htail, hcopy, hcopy] at hb
          rw [← hback e.1, h, hb])⟩
      left_inv := fun e => Subtype.ext (hforget b e.1)
      right_inv := fun e => Subtype.ext (by
        have hb := congrArg (copyOf g) e.2.1
        rw [htail, hcopy, hcopy] at hb
        exact (congrArg (copyEndPair g · (forgetCopy g e.1)) hb.symm).trans (hback e.1)) }
  rw [IsSphericalVertex, IsSphericalVertex, ← Nat.card_congr eC, ← Nat.card_congr eE]

end NormalSurfaces
