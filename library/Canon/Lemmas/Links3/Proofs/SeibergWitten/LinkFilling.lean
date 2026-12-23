import Canon.Lemmas.Links3.Proofs.Manifold3.TorusFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling

/-!
# Fillings of link complements are Dehn fillings

The proofs about torsion fill one end of a link complement in two ways: `linkFilling` takes any map
that carries the complement of a link onto that of a link with one component fewer, less a knot,
and `TubeTurn.filling` the maps that turn the tube of the last component.  Both are Dehn fillings
in the sense of the official `Manifold3.IsTorusFilling`.

## Main results

* `isTorusFilling_linkFilling`: the complement of the second link is the filling of the exterior
  of the knot along its boundary torus, in the coordinates of the tube of the knot.
* `isTorusFilling_filling`: a map that turns the tube of the last component `q` times makes the
  complement of the image of the other components the filling, with slope `q/1`, of the exterior of
  the last component, in the coordinates of its own tube.
-/

open scoped Manifold ContDiff
open Set Knot SeibergWitten.TorsionSide

noncomputable section

namespace Published3.Links.LinkFilling

section

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {n m : ℕ}
  {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) M' m} {K : Link (𝓡 3) M' 1}

/-- **Filling a component of a link complement is a Dehn filling.** When `linkFilling` fills the
end of the complement of `L` at a component by the tube `τ` of a knot, the complement of `L'` is
the Dehn filling of the complement of `L` less the tube of radius one, along the boundary torus of
this tube, with the slope of the meridian of the knot. -/
theorem isTorusFilling_linkFilling {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {T' : Tube L'}
    {o' : Manifold.Orientation (𝓡 3) M'} {τ : Tube K} {F : M → M'} {k : Fin n}
    {e : {i // i ≠ k} ≃ Fin m} {hinj hloc hor himg hτ hend hslot} :
    let f := linkFilling T o T' o' τ F k e hinj hloc hor himg hτ hend hslot
    ∃ b : Circle × Circle → {x : L.complement // (f.incl x).1 ∉ τ 0 '' {p | ‖p.2‖ < 1}},
      (∀ (t : ℝ) (u : Circle), (f.incl (b (Circle.exp t, u)).1).1 = τ 0 (t, u)) ∧
        Manifold3.IsTorusFilling b 0 1 L'.complement := by
  intro f
  have hs : ∀ p, (f.solidTorus p).1 = solidMap τ 0 p := fun _ => rfl
  obtain ⟨b, hb, h⟩ := TorusFilling.exists_isTorusFilling f
  obtain ⟨P, hP⟩ : ∃ P : L.complement → Prop,
      P = fun x => f.incl x ∉ f.solidTorus '' {p | ‖p.2‖ < 1} := ⟨_, rfl⟩
  have hP' : P = fun x => (f.incl x).1 ∉ τ 0 '' {p | ‖p.2‖ < 1} := by
    subst hP
    refine funext fun x => propext (not_congr ⟨?_, ?_⟩)
    · rintro ⟨p, hp, hx⟩
      exact ⟨_, hp, (hs p).symm.trans (congrArg Subtype.val hx)⟩
    · rintro ⟨⟨t, w⟩, hw, hx⟩
      exact ⟨(Circle.exp t, w), hw, Subtype.ext ((hs _).trans ((solidMap_exp τ 0 t w).trans hx))⟩
  have key : ∃ b : Circle × Circle → {x : L.complement // P x},
      (∀ (t : ℝ) (u : Circle), (f.incl (b (Circle.exp t, u)).1).1 = τ 0 (t, u)) ∧
        Manifold3.IsTorusFilling b 0 1 L'.complement := by
    subst hP
    exact ⟨b, fun t u => (congrArg Subtype.val (hb _)).trans (solidMap_exp τ 0 t u), h⟩
  subst hP'
  exact key

end

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] {n : ℕ}
  {L : Link (𝓡 3) M (n + 1)} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {q : ℤ} {F : M → M}

/-- The torus of the end at a component is the boundary of its tube of radius one. -/
theorem coe_endTorus (i : Fin (n + 1)) (t : ℝ) (u : Circle) :
    ((TorusFilling.endTorus (linkPiece T o) i (Circle.exp t, u)).1 : L.complement).1 =
      T i (t, u) := by
  show punctMap T i ((Circle.exp t, u), 0) = _
  rw [← Circle.exp_arg u, punctMap_exp, Circle.coe_exp]
  simp [mul_comm]

/-- The shear of the torus that takes the meridian to the curve `u ↦ (u ^ q, u)`. -/
theorem slopeDiffeomorph_shear (q : ℤ) (a b : Circle) :
    slopeDiffeomorph 1 q 0 1 (by ring) (a, b) =
      (Circle.exp (Complex.arg a + q * Complex.arg b), b) := by
  conv_lhs => rw [← Circle.exp_arg a, ← Circle.exp_arg b, slopeDiffeomorph_exp]
  simp [add_comm]

/-- **Turning the tube of a component is a Dehn filling.** When a map turns the tube of the last
component of `L` by `q` times the meridian angle, `TubeTurn.filling` puts the complement of `L`
into that of the image of the other components so that the curve that runs `q` times along the last
component and once around it, as the meridian, bounds a disc of the new solid torus.  So the new
complement is the Dehn filling, with the slope `q/1`, of the exterior of the last component. -/
theorem isTorusFilling_filling (h : TubeTurn T o q F) :
    (∀ a b : Circle, h.filling.incl (TorusFilling.endTorus (linkPiece T o) (Fin.last n)
      (Circle.exp (Complex.arg a + q * Complex.arg b), b)).1 = h.filling.solidTorus (a, b)) ∧
    Manifold3.IsTorusFilling (TorusFilling.endTorus (linkPiece T o) (Fin.last n)) q 1
      h.link.complement := by
  have key : ∀ x, h.filling.incl ((linkPiece T o).torusEnd (Fin.last n)
      (slopeDiffeomorph 1 q 0 1 (by ring) x.1, x.2)) =
        h.filling.solidTorus (coreCoordinates x) := fun ⟨⟨a, b⟩, s⟩ => Subtype.ext (by
    have hb : Complex.arg (Real.exp (-s) • (b : ℂ)) = Complex.arg (b : ℂ) := by
      rw [Complex.real_smul, Complex.arg_real_mul _ (Real.exp_pos _)]
    rw [slopeDiffeomorph_shear]
    refine (congrArg F (solidMap_exp T _ _ _)).trans ((h.apply_tube _ _
      (smul_ne_zero (Real.exp_ne_zero _) b.coe_ne_zero)).trans ?_)
    rw [hb, add_sub_cancel_right]
    rfl)
  refine ⟨fun a b => ?_, (TorusFilling.isTorusFilling_endTorus_iff _ _ _ _ _).2 ⟨_, h.filling,
    slopeDiffeomorph 1 q 0 1 (by ring), rfl, fun u => ?_, key, ⟨.refl _⟩⟩⟩
  · rw [← slopeDiffeomorph_shear]
    exact (key ((a, b), 0)).trans (congrArg h.filling.solidTorus (by simp [coreCoordinates]))
  · rw [slopeDiffeomorph_shear]
    simp [Circle.exp_intCast_mul]

end

end Published3.Links.LinkFilling
