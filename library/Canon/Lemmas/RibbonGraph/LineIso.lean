/-
Objects of the category of ribbon diagrams over the square whose points stand on the centre
line with the same colours and directions in the same order are isomorphic.
-/
import Canon.Lemmas.RibbonGraph.PointInduction

/-!
# Points on the centre line in the same order

Two objects of the category of coloured ribbon diagrams over the square whose points lie on the
centre line, are framed by the first coordinate direction and carry the same colours and
directions in the same order are isomorphic: the points of the first move along the centre line
to the points of the second without meeting.

* `RibbonGraphB.RibbonCat.nonempty_iso_of_strictMono`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Points on the centre line in the same order.** Two objects whose points stand on the
centre line of the square at the heights `y i` and `y' i`, both increasing with `i`, framed by
the first coordinate direction, with the same colours `X i` and directions `d i`, are
isomorphic in the category of ribbon diagrams over the square. -/
theorem RibbonCat.nonempty_iso_of_strictMono (k : Type w) [CommRing k] {n : ℕ}
    {y y' : Fin n → ℝ} (hy : StrictMono y) (hy' : StrictMono y')
    (h0 : ∀ i, y i ∈ Ioo (0 : ℝ) 1) (h0' : ∀ i, y' i ∈ Ioo (0 : ℝ) 1) (X : Fin n → C)
    (d : Fin n → Bool) (A B : RibbonCat k C)
    (hA : Boundary.pts A = range fun i => (((1 : ℝ) / 2, y i), ((1 : ℝ), (0 : ℝ)), X i, d i))
    (hB : Boundary.pts B = range fun i => (((1 : ℝ) / 2, y' i), ((1 : ℝ), (0 : ℝ)), X i, d i)) :
    Nonempty (A ≅ B) := by
  have hp : ∀ i, ((1 : ℝ) / 2, y i) ∈ openSquare := fun i => ⟨⟨by norm_num, by norm_num⟩, h0 i⟩
  have hq : ∀ i, ((1 : ℝ) / 2, y' i) ∈ openSquare := fun i =>
    ⟨⟨by norm_num, by norm_num⟩, h0' i⟩
  have hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • ((1 : ℝ) / 2, y i) + t • ((1 : ℝ) / 2, y' i) =
        (1 - t) • ((1 : ℝ) / 2, y j) + t • ((1 : ℝ) / 2, y' j) → i = j := by
    intro i j t ht h
    have h2 : (1 - t) * y i + t * y' i = (1 - t) * y j + t * y' j := by
      simpa using congrArg Prod.snd h
    have key : ∀ a b : Fin n, a < b →
        (1 - t) * y a + t * y' a ≠ (1 - t) * y b + t * y' b := by
      intro a b hab e
      have h1 := hy hab
      have h1' := hy' hab
      have a1 : 0 ≤ (1 - t) * (y b - y a) := mul_nonneg (by linarith [ht.2]) (by linarith)
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h] at e
        linarith
      · have a2 : 0 < t * (y' b - y' a) := mul_pos h (by linarith)
        linarith
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd h2 (key i j hij)
    · exact hij
    · exact absurd h2.symm (key j i hij)
  have hv : ∀ (i : Fin n), ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • ((1 : ℝ), (0 : ℝ)) + t • ((1 : ℝ), (0 : ℝ)) ≠ 0 := by
    intro i t _ h
    have h1 : (1 - t) * 1 + t * 1 = (0 : ℝ) := by simpa using congrArg Prod.fst h
    linarith
  let W : MovingPoints (Fin n) C :=
    MovingPoints.ofSegments (fun i => ((1 : ℝ) / 2, y i)) (fun i => ((1 : ℝ) / 2, y' i))
      (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => ((1 : ℝ), (0 : ℝ)))
      X d hp hq hinj hv hv
  have hA' : A = W.boundary 0 :=
    Boundary.eq_of_pts_eq (hA.trans (MovingPoints.boundary_ofSegments_zero _ _ _ _ _ X d hp hq
      hinj hv hv).symm)
  have hB' : B = W.boundary 1 :=
    Boundary.eq_of_pts_eq (hB.trans (MovingPoints.boundary_ofSegments_one _ _ _ _ _ X d hp hq
      hinj hv hv).symm)
  obtain ⟨E', hE'⟩ : ∃ E' : Diagram (W.boundary 1) (W.boundary 0), E'.figure = W.rev.figure := by
    have e0 : W.rev.boundary 0 = W.boundary 1 := Boundary.eq_of_pts_eq W.boundary_rev_zero
    have e1 : W.rev.boundary 1 = W.boundary 0 := Boundary.eq_of_pts_eq W.boundary_rev_one
    rw [← e0, ← e1]
    exact ⟨W.rev.diagram, W.rev.figure_diagram⟩
  have h1 : RibbonCat.stackHom k (W.diagram.toHom k) (E'.toHom k) =
      RibbonCat.idHom k (W.boundary 0) :=
    MovingPoints.stackHom_toHom_rev k W rfl W.figure_diagram hE'
  have h2 : RibbonCat.stackHom k (E'.toHom k) (W.diagram.toHom k) =
      RibbonCat.idHom k (W.boundary 1) :=
    MovingPoints.stackHom_toHom_rev k W.rev W.boundary_rev_zero.symm hE'
      (by rw [W.rev_rev]; exact W.figure_diagram)
  rw [hA', hB']
  exact ⟨⟨W.diagram.toHom k, E'.toHom k, h1, h2⟩⟩

end RibbonGraphB

end
