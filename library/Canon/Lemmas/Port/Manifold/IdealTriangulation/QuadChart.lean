import Canon.Lemmas.Port.Manifold.IdealTriangulation.OpenFace
import Canon.Lemmas.Port.Manifold.IdealTriangulation.IdealArc
import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.Isotopy.Orientation
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Connected.Basic
import Canon.Lemmas.Port.Skein.ChekhovFock.Adjacency
import Canon.Lemmas.Port.Manifold.IdealTriangulation.SquareModel

/-!
# The square chart of two adjacent faces

Two different faces with an edge in common glue to a continuous map of the closed square which is
injective and positive on the open square, covers there the two open faces and the open edge, and
runs on the four sides along the other edges of the two faces, anticlockwise. That the two faces
run along their common edge in opposite directions follows from positivity on the open square.
-/

noncomputable section

open Set Filter Topology

namespace Port

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- On each side the face map is the edge in a strictly monotone parameter onto the interval. -/
lemma exists_side_parameter_bijOn (f : Fin T.numFaces) (k : Fin 3) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ BijOn φ (Icc 0 1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side f k) (φ s) = T.face f (sidePath k s) := by
  obtain ⟨φ, hc, hm, h₀, h₁, he⟩ := T.exists_side_parameter f k
  set a := T.edge (T.side f k)
  have hside : ∀ s ∈ Ioo (0 : ℝ) 1, sidePath k s ∈ stdTriangleSide k := fun s hs =>
    sidePath_image k ▸ mem_image_of_mem _ hs
  have hIoo : ∀ s ∈ Ioo (0 : ℝ) 1, φ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    obtain ⟨t, ht, hta⟩ := (T.face_side f k).mapsTo (hside s hs)
    have hn : a (φ s) ∉ S.marked := by
      rw [he s (Ioo_subset_Icc_self hs), ← hta]; exact a.notMem_marked t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm (Ioo_subset_Icc_self hs)) with h | h | h
    · exact absurd (h ▸ a.zero_mem) hn
    · exact absurd (h ▸ a.one_mem) hn
    · exact h
  have hi : InjOn φ (Ioo 0 1) := fun s hs t ht e => sidePath_injective k <|
    (T.face_side f k).injOn (hside s hs) (hside t ht)
      (by rw [← he s (Ioo_subset_Icc_self hs), ← he t (Ioo_subset_Icc_self ht), e])
  have hne : φ 0 ≠ φ 1 := by
    intro e
    rcases (hc.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo zero_lt_one hi with hmono | hmono
    · have hlow : φ 0 ≤ φ (1 / 4) := by
        refine le_of_tendsto ((hc 0 (left_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsGT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
        exact (hmono ⟨hs.1, by linarith [hs.2]⟩ (by norm_num) hs.2).le
      have hhigh : φ (3 / 4) ≤ φ 1 := by
        refine ge_of_tendsto ((hc 1 (right_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 1 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsLT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with s hs
        exact (hmono (by norm_num) ⟨by linarith [hs.1], hs.2⟩ hs.1).le
      have := hmono (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
        (show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (by norm_num)
      linarith
    · have hlow : φ (1 / 4) ≤ φ 0 := by
        refine ge_of_tendsto ((hc 0 (left_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsGT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
        exact (hmono ⟨hs.1, by linarith [hs.2]⟩ (by norm_num) hs.2).le
      have hhigh : φ 1 ≤ φ (3 / 4) := by
        refine le_of_tendsto ((hc 1 (right_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 1 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsLT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with s hs
        exact (hmono (by norm_num) ⟨by linarith [hs.1], hs.2⟩ hs.1).le
      have := hmono (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
        (show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (by norm_num)
      linarith
  refine ⟨φ, hc, ⟨hm, fun s hs t ht e => ?_, fun y hy => ?_⟩, he⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    all_goals first
      | rfl
      | exact hi hs ht e
      | exact absurd e hne
      | exact absurd e.symm hne
      | (exfalso
         first
         | (obtain ⟨a, b⟩ := hIoo _ hs; rcases h₀ with h | h <;> rcases h₁ with h' | h' <;>
              linarith)
         | (obtain ⟨a, b⟩ := hIoo _ ht; rcases h₀ with h | h <;> rcases h₁ with h' | h' <;>
              linarith))
  · have hsub := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at hsub
    apply hsub
    rcases h₀ with h | h <;> rcases h₁ with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rwa [h, h', uIcc_of_le zero_le_one]
    · rwa [h, h', uIcc_of_ge zero_le_one]
    · exact absurd (h.trans h'.symm) hne

/-- The common edge of two sides gives an increasing change of parameter from one to the other,
after reversing the second or not. -/
lemma exists_seam {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3} (h : T.side f₂ n₂ = T.side f₁ n₁) :
    ∃ (b : Bool) (θ : ℝ → ℝ), ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧
      θ 1 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        T.face f₁ (sidePath n₁ s) = T.face f₂ (sidePath n₂ (θ (if b then s else 1 - s))) := by
  obtain ⟨φ₁, hc₁, hb₁, he₁⟩ := T.exists_side_parameter_bijOn f₁ n₁
  obtain ⟨φ₂, hc₂, hb₂, he₂⟩ := T.exists_side_parameter_bijOn f₂ n₂
  set χ : ℝ → ℝ := Function.invFunOn φ₂ (Icc 0 1) ∘ φ₁
  have hinv : ContinuousOn (Function.invFunOn φ₂ (Icc (0 : ℝ) 1)) (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨φ₂ '' (Icc 0 1 ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn (hc₂.mono inter_subset_left)).isClosed,
      ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyI⟩
      obtain ⟨x, hx, rfl⟩ := hb₂.surjOn hyI
      rw [mem_preimage, hb₂.injOn.leftInvOn_invFunOn hx] at hy
      exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, hyI⟩
    · rintro ⟨⟨x, hx, rfl⟩, hyI⟩
      exact ⟨show _ ∈ C by rw [hb₂.injOn.leftInvOn_invFunOn hx.1]; exact hx.2, hyI⟩
  have hχb : BijOn χ (Icc 0 1) (Icc 0 1) :=
    (hb₂.invOn_invFunOn.symm.bijOn (hb₂.surjOn.mapsTo_invFunOn) hb₂.mapsTo).comp hb₁
  have hχc : ContinuousOn χ (Icc 0 1) := hinv.comp hc₁ hb₁.mapsTo
  have hχe : ∀ s ∈ Icc (0 : ℝ) 1,
      T.face f₁ (sidePath n₁ s) = T.face f₂ (sidePath n₂ (χ s)) := fun s hs => by
    rw [← he₁ s hs, ← he₂ (χ s) (hχb.mapsTo hs), h]
    congr 1
    exact (hb₂.invOn_invFunOn.2 (hb₁.mapsTo hs)).symm
  have hflip : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hends : ∀ θ : ℝ → ℝ, StrictMonoOn θ (Icc 0 1) → MapsTo θ (Icc 0 1) (Icc 0 1) →
      SurjOn θ (Icc 0 1) (Icc 0 1) → θ 0 = 0 ∧ θ 1 = 1 := fun θ hm hmap hsurj => by
    obtain ⟨u, hu, hu0⟩ := hsurj (left_mem_Icc.2 zero_le_one)
    obtain ⟨v, hv, hv1⟩ := hsurj (right_mem_Icc.2 zero_le_one)
    have a := hm.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
    have c := hm.monotoneOn hv (right_mem_Icc.2 zero_le_one) hv.2
    exact ⟨le_antisymm (a.trans hu0.le) (hmap (left_mem_Icc.2 zero_le_one)).1,
      le_antisymm (hmap (right_mem_Icc.2 zero_le_one)).2 (hv1.ge.trans c)⟩
  rcases hχc.strictMonoOn_of_injOn_Icc' zero_le_one hχb.injOn with hm | hm
  · exact ⟨true, χ, hχc, hm, (hends χ hm hχb.mapsTo hχb.surjOn).1,
      (hends χ hm hχb.mapsTo hχb.surjOn).2, fun s hs => by simpa using hχe s hs⟩
  · have hm' : StrictMonoOn (fun u => χ (1 - u)) (Icc 0 1) := fun u hu v hv huv =>
      hm (hflip hv) (hflip hu) (by linarith)
    have hsurj : SurjOn (fun u => χ (1 - u)) (Icc 0 1) (Icc 0 1) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hχb.surjOn hy
      exact ⟨1 - x, hflip hx, by simp⟩
    exact ⟨false, fun u => χ (1 - u), hχc.comp (by fun_prop) hflip, hm',
      (hends _ hm' (hχb.mapsTo.comp hflip) hsurj).1, (hends _ hm' (hχb.mapsTo.comp hflip) hsurj).2,
      fun s hs => by simpa using hχe s hs⟩

end IdealTriangulation

end Port

end
