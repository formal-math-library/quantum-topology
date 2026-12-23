/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Cut
import Canon.Lemmas.Skein.Kauffman.Tilt
import Canon.Lemmas.Diagram.OfLink

/-!
# Shearing a gated family about the plane at mid-height

The shears `p ↦ p - u (p₂ - 1/2) v` of `ℝ³` along a horizontal vector `v` fix the plane at
mid-height pointwise, and so the outer strips and the collars of a gated family of bands.  If the
strips of a gated family continue as exact collars down to the radius `1/2` and everything else
lies over the disc of radius `1/2`, at heights between `1/4` and `3/4`, then the shears of ratio
at most `1` along a short vector carry it to gated families with the same window data; and some
arbitrarily short vector makes the vertical projection of the sheared cores regular.

## Main definitions and results

* `Skein.RelKauffmanCylinder.midShear`: the shear about the plane at mid-height.
* `Skein.RelKauffmanCylinder.isBandFamily_midShear`: sheared families of bands.
* `Skein.RelKauffmanCylinder.IsGated.midShear`: sheared gated families are gated.
* `Skein.RelKauffmanCylinder.exists_midShear_regular`: arbitrarily short shears make the vertical
  projection of the cores of a family of bands regular.
-/

open scoped Manifold ContDiff

open Set Diagram Knot.RegularProjection

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {σ : Fin n → ℝ × ℝ → E3}

/-- The shear of ratio `u` along the vector `v` about the plane at mid-height: a point is moved
by `-u` times its height above the plane `z = 1/2` times `v`. -/
def midShear (v : E3) (u : ℝ) (p : E3) : E3 :=
  p - (u * (p 2 - 1 / 2)) • v

/-- The coordinates of a sheared point. -/
theorem midShear_apply (v : E3) (u : ℝ) (p : E3) (j : Fin 3) :
    midShear v u p j = p j - u * (p 2 - 1 / 2) * v j := by
  simp [midShear]

/-- The shear about the plane at mid-height fixes the points of that plane. -/
theorem midShear_of_apply_two {p : E3} (h : p 2 = 1 / 2) (v : E3) (u : ℝ) :
    midShear v u p = p := by
  simp [midShear, h]

/-- The shear of ratio zero is the identity. -/
theorem midShear_zero (v : E3) (p : E3) : midShear v 0 p = p := by
  simp [midShear]

/-- The shear about the plane at mid-height is the linear shear, moved by a constant. -/
theorem midShear_eq_shear_add (v : E3) (u : ℝ) (p : E3) :
    midShear v u p = shear v u p + (u * (1 / 2)) • v := by
  rw [shear_apply, midShear, mul_sub, sub_smul, mul_smul]
  abel

/-- The shears about the plane at mid-height depend smoothly on the ratio and the point. -/
theorem contDiff_midShear (v : E3) :
    ContDiff ℝ ∞ fun q : ℝ × E3 => midShear v q.1 q.2 := by
  unfold midShear
  fun_prop

/-- A shear along a horizontal vector preserves the height. -/
theorem midShear_apply_two {v : E3} (hv : v 2 = 0) (u : ℝ) (p : E3) :
    midShear v u p 2 = p 2 := by
  rw [midShear_apply, hv, mul_zero, sub_zero]

/-- A shear along a horizontal vector is undone by the shear of the opposite ratio. -/
theorem midShear_neg_midShear {v : E3} (hv : v 2 = 0) (u : ℝ) (p : E3) :
    midShear v (-u) (midShear v u p) = p := by
  rw [midShear, midShear_apply_two hv, midShear]
  module

/-- A shear along a horizontal vector carries a family of bands to a family of bands. -/
theorem isBandFamily_midShear {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) Ψ) {v : E3} (hv : v 2 = 0) (u : ℝ) :
    IsBandFamily 𝓘(ℝ, E3) (fun i q => midShear v u (Ψ i q)) := by
  have hsm : ∀ u' : ℝ, ContDiff ℝ ∞ (midShear v u') := fun u' =>
    (contDiff_midShear v).comp (contDiff_const.prodMk contDiff_id)
  refine hb.comp_of_injOn (hsm u).contMDiff
    (Function.LeftInverse.injective (midShear_neg_midShear hv u)).injOn (fun x _ => ?_)
    (fun x _ => BoundarylessManifold.isInteriorPoint)
  exact injective_mfderiv_of_leftInverse ((hsm u).contMDiff.mdifferentiableAt (by simp))
    ((hsm (-u)).contMDiff.mdifferentiableAt (by simp)) (midShear_neg_midShear hv u)

/-- In a gated family whose strips continue as exact collars, the points of the bands over the
extended windows lie in the plane at mid-height. -/
theorem IsGated.apply_two_of_inWindow (hσ : ∀ l x t, σ l (x, t) 2 = 1 / 2) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW)
    (hcol : ∀ l x t, -(1 / 4) ≤ x → x ≤ 5 / 4 → |t| ≤ 1 →
      Ψ (iW l) (tW l + cW l * x, eW l * t) = σ l (x, t))
    {i : Fin k} {s t : ℝ} (ht : |t| ≤ 1) (hw : InWindow iW tW cW (-(1 / 4)) (5 / 4) i s) :
    Ψ i (s, t) 2 = 1 / 2 := by
  obtain ⟨l, m, x, rfl, hx1, hx2, rfl⟩ := hw
  have he : eW l * eW l = 1 := by
    have h1 := (hg.sign l).2
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> rw [h] <;> norm_num
  have ht' : |eW l * t| ≤ 1 := by rw [abs_mul, (hg.sign l).2, one_mul]; exact ht
  have h2 := hcol l x (eW l * t) hx1 hx2 ht'
  rw [← mul_assoc, he, one_mul] at h2
  rw [hg.band.apply_add_int, h2, hσ]

/-- A short shear keeps the points over the disc of radius `1/2`, at heights between `1/4` and
`3/4`, over the open disc of radius `5/8`. -/
theorem midShear_sq_add_sq_lt {v : E3} (hv0 : |v 0| ≤ 1 / 8) (hv1 : |v 1| ≤ 1 / 8) {u : ℝ}
    (hu : |u| ≤ 1) {p : E3} (h1 : p 0 ^ 2 + p 1 ^ 2 ≤ 1 / 4) (h2 : |p 2 - 1 / 2| ≤ 1 / 4) :
    midShear v u p 0 ^ 2 + midShear v u p 1 ^ 2 < (5 / 8) ^ 2 := by
  rw [midShear_apply, midShear_apply]
  have ha : |u * (p 2 - 1 / 2)| ≤ 1 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg u, abs_nonneg (p 2 - 1 / 2)]
  have he0 : |u * (p 2 - 1 / 2) * v 0| ≤ 1 / 32 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (u * (p 2 - 1 / 2)), abs_nonneg (v 0)]
  have he1 : |u * (p 2 - 1 / 2) * v 1| ≤ 1 / 32 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (u * (p 2 - 1 / 2)), abs_nonneg (v 1)]
  have hp0 : |p 0| ≤ 1 / 2 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
    |> abs_le.2
  have hp1 : |p 1| ≤ 1 / 2 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p 0)]) (by norm_num)
    |> abs_le.2
  obtain ⟨a1, a2⟩ := abs_le.1 he0
  obtain ⟨b1, b2⟩ := abs_le.1 he1
  obtain ⟨c1, c2⟩ := abs_le.1 hp0
  obtain ⟨d1, d2⟩ := abs_le.1 hp1
  nlinarith

/-- **Shears of a closed gated family are gated.**  Let `Ψ` be a gated family whose strips
continue as exact collars for the strip parameter in `[-1/4, 5/4]`, in the plane at mid-height,
and whose other points lie over the disc of radius `1/2` at heights between `1/4` and `3/4`.
The shears of ratio at most `1` about the plane at mid-height, along a short horizontal vector,
carry `Ψ` to gated families with the same window data. -/
theorem IsGated.midShear (hpl : ∀ l x t, σ l (x, t) 2 = 1 / 2) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW)
    (hcol : ∀ l x t, -(1 / 4) ≤ x → x ≤ 5 / 4 → |t| ≤ 1 →
      Ψ (iW l) (tW l + cW l * x, eW l * t) = σ l (x, t))
    (hin : ∀ i s t, |t| ≤ 1 → ¬ InWindow iW tW cW (-(1 / 4)) (5 / 4) i s →
      Ψ i (s, t) 0 ^ 2 + Ψ i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |Ψ i (s, t) 2 - 1 / 2| ≤ 1 / 4)
    {v : E3} (hv : v 2 = 0) (hv0 : |v 0| ≤ 1 / 8) (hv1 : |v 1| ≤ 1 / 8) {u : ℝ}
    (hu : |u| ≤ 1) :
    IsGated σ (fun i q => midShear v u (Ψ i q)) iW tW cW eW where
  band := isBandFamily_midShear hg.band hv u
  sign := hg.sign
  window l x t hx0 hx1 ht := by
    show RelKauffmanCylinder.midShear v u (Ψ (iW l) (tW l + cW l * x, eW l * t)) = σ l (x, t)
    rw [hg.window l x t hx0 hx1 ht]
    exact midShear_of_apply_two (hpl l x t) v u
  collar l x hx := by
    obtain ⟨π, hπ0, hπ1, h⟩ := hg.collar l x hx
    refine ⟨π, hπ0, hπ1, fun t ht => ?_⟩
    show RelKauffmanCylinder.midShear v u (Ψ (iW l) (tW l + cW l * x, eW l * t)) = σ l (x, π * t)
    rw [h t ht]
    exact midShear_of_apply_two (hpl l x (π * t)) v u
  transit l x hx := by
    show vertProj (RelKauffmanCylinder.midShear v u (Ψ (iW l) (tW l + cW l * x, 0))) =
      vertProj (σ l (x, 0))
    have h := hcol l x 0 (by rcases hx with h | h <;> linarith [h.1, h.2])
      (by rcases hx with h | h <;> linarith [h.1, h.2]) (by simp)
    rw [mul_zero] at h
    rw [h, midShear_of_apply_two (hpl l x 0)]
  inner i s t ht hnw := by
    show RelKauffmanCylinder.midShear v u (Ψ i (s, t)) ∈ arena
    by_cases hw : InWindow iW tW cW (-(1 / 4)) (5 / 4) i s
    · rw [midShear_of_apply_two (hg.apply_two_of_inWindow hpl hcol ht hw)]
      exact hg.inner i s t ht hnw
    · obtain ⟨h1, h2⟩ := hin i s t ht hw
      refine ⟨(midShear_sq_add_sq_lt hv0 hv1 hu h1 h2).trans (by norm_num), ?_⟩
      rw [midShear_apply_two hv]
      exact h2.trans_lt (by norm_num)
  core i s hnw := by
    show RelKauffmanCylinder.midShear v u (Ψ i (s, 0)) 0 ^ 2 +
      RelKauffmanCylinder.midShear v u (Ψ i (s, 0)) 1 ^ 2 < (5 / 8) ^ 2
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    by_cases hw : InWindow iW tW cW (-(1 / 4)) (5 / 4) i s
    · rw [midShear_of_apply_two (hg.apply_two_of_inWindow hpl hcol h0 hw)]
      exact hg.core i s hnw
    · obtain ⟨h1, h2⟩ := hin i s 0 h0 hw
      exact midShear_sq_add_sq_lt hv0 hv1 hu h1 h2

/-- **Small regular shears about the plane at mid-height.**  For every family of bands of `ℝ³`
there are arbitrarily short horizontal vectors `v` such that the cores of the family sheared
along `v`, with ratio `1`, about the plane at mid-height have a regular vertical projection:
they are the link of a plane diagram. -/
theorem exists_midShear_regular {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) Ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E3, v 2 = 0 ∧ |v 0| < δ ∧ |v 1| < δ ∧
      ∀ hb' : IsBandFamily 𝓘(ℝ, E3) (fun i q => midShear v 1 (Ψ i q)),
        ∃ D : PlaneDiagram k, D.IsProjectionOf (coreLink _ hb') := by
  set L := coreLink Ψ hb with hL
  obtain ⟨v, hv2, hv0, hv1, himm, htr, htri⟩ := KauffmanSphere.exists_shear_regular L hδ
  refine ⟨v, hv2, hv0, hv1, fun hb' => ?_⟩
  set L' := coreLink _ hb' with hL'
  have key : ∀ i x, L' i x = shear v 1 (L i x) + ((1 : ℝ) * (1 / 2)) • v := fun i x =>
    midShear_eq_shear_add v 1 _
  have hvp : ∀ i j s t, vertProj (L' i s) = vertProj (L' j t) →
      vertProj (shear v 1 (L i s)) = vertProj (shear v 1 (L j t)) := by
    intro i j s t h
    rw [key, key] at h
    exact add_right_cancel ((vertProjL.map_add _ _).symm.trans (h.trans (vertProjL.map_add _ _)))
  have hd : ∀ i x, deriv (L' i) x = shear v 1 (deriv (L i) x) := by
    intro i x
    have h1 : L' i = fun y => shear v 1 (L i y) + ((1 : ℝ) * (1 / 2)) • v := funext (key i)
    rw [h1, deriv_add_const, deriv_shear_comp v 1 ((L.contDiff i).differentiable (by simp) x)]
  have himm' : ∀ i t, vertProj (deriv (L' i) t) ≠ 0 := fun i t => by
    rw [hd]
    exact himm i t
  have htr' : ∀ i j s t, vertProj (L' i s) = vertProj (L' j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L' i) s), vertProj (deriv (L' j) t)] :=
    fun i j s t h hne => by
      rw [hd, hd]
      exact htr i j s t (hvp i j s t h) hne
  have htri' : ∀ i j l s t x, vertProj (L' i s) = vertProj (L' j t) →
      vertProj (L' j t) = vertProj (L' l x) →
      SameParam i j s t ∨ SameParam j l t x ∨ SameParam i l s x :=
    fun i j l s t x h h' => htri i j l s t x (hvp i j s t h) (hvp j l t x h')
  exact ⟨PlaneDiagram.ofLink L' himm' htr' htri',
    PlaneDiagram.isProjectionOf_ofLink L' himm' htr' htri'⟩

end RelKauffmanCylinder

end Skein
