/-
A part squeezed towards a point over the centre of an affine box, at the heights in the middle of
the box, for the value of skein relations over the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.AffineBox
import Canon.Lemmas.RibbonGraph.Surface.CubeShrink
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SqueezeFaces

/-!
# Squeezed parts in the middle heights

A part in an affine box, squeezed towards a point over the centre, stays at the middle heights
within the column over the small box. Near the bottom and the top of the small box it consists
of the shrunk columns over the boundaries of the part.

## Main statements

* `RibbonGraphB.affineBox_mainSqueeze_fst`
* `RibbonGraphB.mem_squeezed_column_iff`
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {c : (ℝ × ℝ) × ℝ} {s δ sf ζ : ℝ} {x : ℝ × ℝ × ℝ}

/-- At the middle heights the squeeze towards a point over the centre moves a point over the
middle square into the column over the small box. -/
theorem affineBox_mainSqueeze_fst (hs : 0 ≤ s) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hsf : sf ∈ Ico (0 : ℝ) 1) (hζ : ζ ∈ Icc δ (1 - δ)) (h1 : x.1 ∈ Icc δ (1 - δ))
    (h2 : x.2.1 ∈ Icc δ (1 - δ))
    (h3 : (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 x).2.2 ∈ Icc δ (1 - δ)) :
    |(affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 x)).1.1 - c.1.1| ≤ s * (1 - sf) ∧
      |(affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 x)).1.2 - c.1.2| ≤
        s * (1 - sf) / 2 := by
  set x₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, ζ) with hx₀def
  have hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [hx₀def] <;> linarith [hζ.1, hζ.2]
  have e : (mainSqueeze δ x₀ sf 1 x).2.2 = squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf x.2.2 := by
    rw [mainSqueeze_one, boxSqueeze_height, plateau_eq_one (half_pos hδ) h1.1 h1.2,
      plateau_eq_one (half_pos hδ) h2.1 h2.2, mul_one, mul_one]
  rw [mainSqueeze_one_eq_line hδ hsf hx₀ h1 h2 (e ▸ h3)]
  simp only [affineBox, homothetyMap, hx₀def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, add_sub_cancel_left, abs_le]
  have hp := mul_nonneg hs (sub_nonneg.2 hsf.2.le)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} (E : Diagram X Y)

/-- **The squeezed part near a face of the small box**: the shrunk column over the boundary. -/
theorem mem_squeezed_column_iff (hs : 0 < s) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hsf : sf ∈ Ico (0 : ℝ) 1) (hζ : ζ ∈ Icc δ (1 - δ))
    (hfig : ∀ z ∈ E.figure.1, z.1.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧
      z.1.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1)
    (hnear : ∀ top, ∀ z ∈ E.figure.1, |z.1.2.2 - level top| ≤ 2 * δ →
      z ∈ (if top then Y else X).cylinder.1)
    (hcyl : ∀ top, ∀ z ∈ (if top then Y else X).cylinder.1,
      |z.1.2.2 - level top| ≤ 2 * δ → z ∈ E.figure.1)
    (top : Bool) (z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hz : |z.1.2 - (c.2 + s * (sf * (ζ - 1 / 2)) + s * (1 - sf) * (level top - 1 / 2))| ≤
      s * (1 - sf) * δ)
    (hzm : z.1.2 ∈ Ioo (c.2 + s * (δ - 1 / 2)) (c.2 + s * (1 / 2 - δ))) :
    (∃ d ∈ E.figure.1, d.1 ∈ openCube ∧
      (affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 d.1),
        spaceDeriv (affineBox c s) (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 d.1)
          (fderiv ℝ (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1) d.1 d.2.1),
        spaceDeriv (affineBox c s) (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 d.1)
          (fderiv ℝ (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1) d.1 d.2.2.1), d.2.2.2) = z) ↔
      ∃ d ∈ (if top then Y else X).column,
        (((c.1.1 + 2 * (s * (1 - sf)) * (d.1.1 - 1 / 2),
              c.1.2 + s * (1 - sf) * (d.1.2.1 - 1 / 2)), z.1.2),
          (2 * (s * (1 - sf)) * d.2.1.1, s * (1 - sf) * d.2.1.2.1, s * (1 - sf) * d.2.1.2.2),
          (2 * (s * (1 - sf)) * d.2.2.1.1, s * (1 - sf) * d.2.2.1.2.1,
            s * (1 - sf) * d.2.2.1.2.2), d.2.2.2) = z := by
  set x₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, ζ) with hx₀def
  have hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [hx₀def] <;> linarith [hζ.1, hζ.2]
  have hm : 0 < 1 - sf := sub_pos.2 hsf.2
  set ν : ℝ := 1 / 2 + (z.1.2 - c.2) / s with hνdef
  have hν : c.2 + s * (ν - 1 / 2) = z.1.2 := by
    rw [hνdef, add_sub_cancel_left]
    field_simp
    ring
  have hνm : ν ∈ Ioo δ (1 - δ) := ⟨by nlinarith [hzm.1], by nlinarith [hzm.2]⟩
  have hνtop : |ν - (x₀.2.2 + (1 - sf) * (level top - x₀.2.2))| ≤ (1 - sf) * δ := by
    rw [← hν, show c.2 + s * (ν - 1 / 2) -
        (c.2 + s * (sf * (ζ - 1 / 2)) + s * (1 - sf) * (level top - 1 / 2)) =
        s * (ν - (ζ + (1 - sf) * (level top - ζ))) by ring, abs_mul, abs_of_pos hs,
      mul_assoc] at hz
    exact le_of_mul_le_mul_left hz hs
  have hface := fun y => mem_map_mainSqueeze_face_iff hδ (by linarith) hsf hx₀
    (T := E.figure) (A := X) (B := Y)
    (fun top z hz hI => ⟨fun hzT => ((Boundary.mem_cylinder_iff _ z).1 (hnear top z hzT hz)).2,
      fun hzc => hcyl top z ((Boundary.mem_cylinder_iff _ z).2 ⟨hI, hzc⟩) hz⟩)
    (fun z hz => by
      obtain ⟨a, b, d⟩ := hfig z hz
      exact ⟨⟨by linarith [a.1], by linarith [a.2]⟩, ⟨by linarith [b.1], by linarith [b.2]⟩, d⟩)
    top y
  -- a point of the homothetic copy in the box
  have hP : ∀ d : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      ((affineBox c s (homothetyMap x₀ sf d.1),
        spaceDeriv (affineBox c s) (homothetyMap x₀ sf d.1) ((1 - sf) • d.2.1),
        spaceDeriv (affineBox c s) (homothetyMap x₀ sf d.1) ((1 - sf) • d.2.2.1), d.2.2.2) :
          ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
        (((c.1.1 + 2 * (s * (1 - sf)) * (d.1.1 - 1 / 2),
              c.1.2 + s * (1 - sf) * (d.1.2.1 - 1 / 2)),
            c.2 + s * (ζ + (1 - sf) * (d.1.2.2 - ζ) - 1 / 2)),
          (2 * (s * (1 - sf)) * d.2.1.1, s * (1 - sf) * d.2.1.2.1, s * (1 - sf) * d.2.1.2.2),
          (2 * (s * (1 - sf)) * d.2.2.1.1, s * (1 - sf) * d.2.2.1.2.1,
            s * (1 - sf) * d.2.2.1.2.2), d.2.2.2) := fun d => by
    simp only [affineBox, spaceDeriv_affineBox, homothetyMap, hx₀def, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Prod.mk.injEq,
      and_true]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring
  constructor
  · rintro ⟨d, hd, -, hdz⟩
    have hy : (mainSqueeze δ x₀ sf 1 d.1).2.2 = ν := by
      have e : (affineBox c s (mainSqueeze δ x₀ sf 1 d.1)).2 = c.2 + s * (ν - 1 / 2) := by
        rw [hν, ← hdz]
      have e' := mul_left_cancel₀ hs.ne' (add_left_cancel e)
      linarith
    obtain ⟨d', hd', he⟩ := (hface (mainSqueeze δ x₀ sf 1 d.1,
      fderiv ℝ (mainSqueeze δ x₀ sf 1) d.1 d.2.1, fderiv ℝ (mainSqueeze δ x₀ sf 1) d.1 d.2.2.1,
      d.2.2.2) (hy ▸ hνm) (hy ▸ hνtop)).1 ⟨d, hd, rfl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3, e4⟩ := he
    refine ⟨d', hd', ?_⟩
    rw [← e1, ← e2, ← e3, ← e4, hP d'] at hdz
    rw [← hdz]
  · rintro ⟨d, hd, hdz⟩
    set d' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
      ((d.1.1, d.1.2.1, ζ + (ν - ζ) / (1 - sf)), d.2) with hd'
    have hy : (homothetyMap x₀ sf d'.1).2.2 = ν := by
      simp only [hd', hx₀def, homothetyMap, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul,
        add_sub_cancel_left, mul_div_cancel₀ _ hm.ne', add_sub_cancel]
    obtain ⟨z₁, hz₁, he⟩ := (hface (homothetyMap x₀ sf d'.1, (1 - sf) • d'.2.1,
      (1 - sf) • d'.2.2.1, d'.2.2.2) (hy ▸ hνm) (hy ▸ hνtop)).2 ⟨d', hd, rfl⟩
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hfig z₁ hz₁
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3, e4⟩ := he
    have hyz : (mainSqueeze δ x₀ sf 1 z₁.1).2.2 = ν := by rw [e1, hy]
    have hfix : ∀ top, z₁.1.2.2 ≠ level top := fun top h0 => by
      rw [mainSqueeze_eq_self hδ 1 fun hK => ?_, h0] at hyz
      · cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hyz <;>
          linarith [hνm.1, hνm.2]
      · have k1 := hK.1.2.2
        have k2 := hK.2.2.2
        cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h0 <;>
          simp only at k1 k2 <;> linarith
    refine ⟨z₁, hz₁, ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      a5.1.lt_of_ne fun h => hfix false (by simp [level, ← h]),
      a5.2.lt_of_ne fun h => hfix true (by simp [level, h])⟩, ?_⟩
    rw [e1, e2, e3, e4, hP d', ← hdz]
    simp only [hd', add_sub_cancel_left, mul_div_cancel₀ _ hm.ne', add_sub_cancel, hν]

end RibbonGraphB

end
