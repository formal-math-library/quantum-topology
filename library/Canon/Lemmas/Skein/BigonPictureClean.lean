/-
Cleanness outside the small column passes to a framed tangle with the same framed set there.
-/
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Tangle.CarrierJets
import Canon.Lemmas.Tangle.LevelStraighten

/-!
# Clean outside the column: transfer

`Skein.Bigon.IsCleanOutside` speaks of the framing vectors, of the depths and of the velocities
of a framed tangle outside the small column of a chart.  The first two are read from the framed
set; the velocities are read from the set of points, up to a factor
(`TangleB.exists_mem_jets_of_carrier_inter_subset`), which keeps a vertical direction vertical.
So a framed tangle which is the same framed set as a clean one off a column inside the small
column is clean (`Skein.Bigon.IsCleanOutside.of_eqOff`).
-/

open Set

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-- The points of two framed tangles which are the same framed set off `K` are the same off
`K`. -/
theorem EqOff.mem_carrier {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {K : Set (ℝ × ℝ × ℝ)} (e : EqOff B B' K) {P : ℝ × ℝ × ℝ} (hP : P ∉ K)
    (h : P ∈ B.carrier) : P ∈ B'.carrier := by
  rw [TangleB.carrier_eq_image_jets] at h
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨q, hq, hqj⟩ := B.exists_mem_framing_of_mem_jets hj
  have hq' : q ∈ B'.framing := (e.2.2 q (by rw [hqj]; exact hP)).1 hq
  obtain ⟨j', hj', e', -, -⟩ := B'.exists_mem_jets_of_mem_framing hq'
  rw [TangleB.carrier_eq_image_jets]
  exact ⟨j', hj', e'.trans hqj⟩

/-- Being the same framed set off `K` is symmetric. -/
theorem EqOff.symm {B : FramedTangleB a c} {B' : FramedTangleB a' c'} {K : Set (ℝ × ℝ × ℝ)}
    (e : EqOff B B' K) : EqOff B' B K :=
  ⟨e.1.symm, e.2.1.symm, fun x hx => (e.2.2 x hx).symm⟩

/-- **Cleanness passes to the same framed set.**  A framed tangle which is the same framed set
as a clean one off a column inside the small column of the chart is clean in the same slab. -/
theorem IsCleanOutside.of_eqOff {T : FramedTangleB a c} {T' : FramedTangleB a' c'} {f g : ℝ → ℝ}
    {Z₁ κ r ρ : ℝ} (hc : IsPictureChart T.width T.height f g Z₁ κ) (hr : r ≤ 3) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 1 / 8) (ho : IsCleanOutside f Z₁ κ r T)
    (e : EqOff T T' (pictureColumn f Z₁ κ ρ)) : IsCleanOutside f Z₁ κ r T' := by
  have hsub : pictureColumn f Z₁ κ ρ ⊆ pictureColumn f Z₁ κ (1 / 8) := pictureColumn_subset hρ'
  have hκ : 0 < κ := hc.2.2.2.2.1
  refine ⟨fun x hx hz hx8 => ho.1 x ((e.2.2 x fun h => hx8 (hsub h)).2 hx) hz hx8,
    fun j hj hz hj8 => ?_⟩
  -- the level of the point lies strictly between the faces
  have hlev : j.1.2.2 ∈ Ioo 0 T.height := by
    have h1 : |(j.1.2.2 - Z₁) / κ| ≤ 3 := by
      rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
      nlinarith
    have h2 := hc.height_mem_Ioo h1
    rwa [mul_div_cancel₀ _ hκ.ne', add_sub_cancel] at h2
  have hU : IsOpen (pictureColumn f Z₁ κ ρ)ᶜ := (hc.isClosed_pictureColumn hρ).isOpen_compl
  obtain ⟨l, -, v, hv, hjv⟩ := TangleB.exists_mem_jets_of_carrier_inter_subset
    (T := T.toTangleB) (T' := T'.toTangleB) hU
    (fun P hP => e.symm.mem_carrier hP.2 hP.1) hj (fun h => hj8 (hsub h)) hlev.1.ne'
    (by rw [show T'.toTangleB.height = T.height from e.2.1.symm]; exact hlev.2.ne)
  obtain ⟨h1, h2⟩ := ho.2 (j.1, v) hv hz hj8
  have h1' : v.1 = 0 := h1
  have h2' : v.2.1 = 0 := h2
  rw [hjv]
  exact ⟨by show l * v.1 = 0; rw [h1', mul_zero], by show l * v.2.1 = 0; rw [h2', mul_zero]⟩

end Skein.Bigon
