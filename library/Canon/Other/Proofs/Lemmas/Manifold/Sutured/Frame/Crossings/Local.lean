import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs

/-!
# The discs of a frame near one of their points

Near a point of a disc the disc is where `Im disc` is zero on the piece outside the core through
the point, if there is one.

## Main results

* `Canon.Sutured.Frame.eventually_mem_iff`
* `Canon.Sutured.Frame.eventually_mem_iff_of_core_neg`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} (F : Frame O P) {D : Set N} {z : N}

/-- Near a point of the discs they are where `Im disc` is zero outside the cores at the point. -/
theorem eventually_mem_discSet_iff (hz : z ∈ discSet P F.core F.disc) :
    ∀ᶠ y in 𝓝 z, y ∈ discSet P F.core F.disc ↔
      0 ≤ P.height y ∧ (∀ i, F.core i z = 0 → F.core i y ≤ 0) ∧ (F.disc y).im = 0 := by
  have hre : ∀ᶠ y in 𝓝 z, 0 < (F.disc y).re :=
    continuousAt_const.eventually_lt
      (Complex.continuous_re.comp F.contMDiff.continuous).continuousAt
      (by simp [show F.disc z = 1 from hz.2])
  have hneg : ∀ᶠ y in 𝓝 z, ∀ i, F.core i z ≠ 0 → F.core i y < 0 :=
    eventually_all.2 fun i => by
      by_cases h : F.core i z = 0
      · exact .of_forall fun y h' => absurd h h'
      · exact ((F.continuous_core i).continuousAt.eventually_lt continuousAt_const
          (lt_of_le_of_ne (hz.1.2 i) h)).mono fun y hy _ => hy
  filter_upwards [hre, hneg] with y hy hyn
  refine ⟨fun h => ⟨h.1.1, fun i _ => h.1.2 i, by simp [show F.disc y = 1 from h.2]⟩, ?_⟩
  rintro ⟨h0, hk, him⟩
  have hoff : y ∈ offCores P F.core := ⟨h0, fun i => by
    by_cases h : F.core i z = 0
    exacts [hk i h, (hyn i h).le]⟩
  refine ⟨hoff, Complex.ext ?_ (by simpa using him)⟩
  have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, F.norm_eq_one y hoff, one_pow]
  rw [Complex.one_re]
  nlinarith

variable [IsManifold (𝓡 3) ∞ N]

/-- Near a point of a disc no other disc passes. -/
theorem eventually_mem_of_mem_discs (hD : D ∈ F.discs) (hz : z ∈ D) :
    ∀ᶠ y in 𝓝 z, y ∈ discSet P F.core F.disc → y ∈ D := by
  obtain ⟨W, hW, hzW, -, hconn, -⟩ :=
    F.exists_disc_box (F.subset_discSet hD hz) (U := univ) univ_mem
  filter_upwards [hW.mem_nhds hzW] with y hy hy'
  rw [← F.eq_of_mem_discs hD hz]
  exact hconn.subset_connectedComponentIn ⟨hzW, F.subset_discSet hD hz⟩ inter_subset_right
    ⟨hy, hy'⟩

/-- Near a point of a disc it is where `Im disc` is zero outside the cores at the point. -/
theorem eventually_mem_iff (hD : D ∈ F.discs) (hz : z ∈ D) :
    ∀ᶠ y in 𝓝 z, y ∈ D ↔
      0 ≤ P.height y ∧ (∀ i, F.core i z = 0 → F.core i y ≤ 0) ∧ (F.disc y).im = 0 := by
  filter_upwards [F.eventually_mem_discSet_iff (F.subset_discSet hD hz),
    F.eventually_mem_of_mem_discs hD hz] with y hy hyD
  exact ⟨fun h => hy.1 (F.subset_discSet hD h), fun h => hyD (hy.2 h)⟩

/-- Away from the cores a disc is where `Im disc` is zero on the piece. -/
theorem eventually_mem_iff_of_core_neg (hD : D ∈ F.discs) (hz : z ∈ D)
    (hk : ∀ i, F.core i z < 0) :
    ∀ᶠ y in 𝓝 z, y ∈ D ↔ 0 ≤ P.height y ∧ (F.disc y).im = 0 :=
  (F.eventually_mem_iff hD hz).mono fun _ hy =>
    hy.trans ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun i hi => absurd hi (hk i).ne, h.2⟩⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A point of a disc on the sheet lies off the cores. -/
theorem core_neg_of_eq_one {φ : N → ℂ} (hD : D ∈ F.discs) (hz : z ∈ D) (hφ : φ z = 1)
    (hcores : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1) (i : Fin F.card) :
    F.core i z < 0 :=
  lt_of_not_ge fun h => hcores i z (F.subset_discSet hD hz).1.1 h hφ

omit [IsManifold (𝓡 3) ∞ N] in
/-- A point of a disc on the sutures lies off the cores. -/
theorem core_neg_of_mem_sutures (hz : z ∈ P.sutures) (i : Fin F.card) : F.core i z < 0 :=
  lt_of_not_ge fun h => F.mouth_off_sutures i z hz.1 h hz.2

end Canon.Sutured.Frame

end
