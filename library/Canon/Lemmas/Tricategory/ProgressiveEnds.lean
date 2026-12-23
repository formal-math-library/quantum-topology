import Canon.Lemmas.Tricategory.ProgressiveOfGraph
import Canon.Lemmas.Tricategory.ProgressiveSquare

/-!
# Strata on the side faces reach the bottom

In a progressive stratification of the square without vertices every stratum meets the bottom
edge. Hence in a progressive 3d diagram the stratum through a point of the boundary of the cube
meets the bottom or the top face.
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace CategoryTheory

namespace IsGraphStratification

variable {dim : (Fin 2 → I) → ℕ}

/-- A line stratum of the square reaching no vertex, or a region beside it, meets each height. -/
theorem exists_mem_dimStratum_height (H : IsGraphStratification dim) (h1 : ∀ q, 1 ≤ dim q)
    (q : Fin 2 → I) (t : I) : ∃ r ∈ dimStratum dim q, r 1 = t := by
  have L : IsLocallyProgressiveSquare dim :=
    ⟨H.dim_le, H.isClosed_skeleton, H.exists_graph, H.boundary⟩
  set P : Set I := (fun r : Fin 2 → I => r 1) '' dimStratum dim q with hP
  suffices hu : P = univ by
    obtain ⟨r, hr, e⟩ := (hu.symm ▸ mem_univ t : t ∈ P)
    exact ⟨r, hr, e⟩
  have hne : P.Nonempty := ⟨q 1, q, mem_dimStratum q, rfl⟩
  refine IsClopen.eq_univ ⟨?_, ?_⟩ hne
  · -- the heights of the closure are heights of the stratum
    have himg : P = (fun r : Fin 2 → I => r 1) '' closure (dimStratum dim q) := by
      refine Subset.antisymm (image_mono subset_closure) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hle := (H.frontier r q ⟨r, mem_dimStratum r, hr⟩).1
      have hge := h1 r
      have h2 := H.dim_le q
      by_cases hrq : dim r = dim q
      · exact ⟨r, mem_dimStratum_of_mem_closure hr hrq, rfl⟩
      obtain ⟨g, δ, ε, hg, hδ, hε, hgc, hgJ, ht⟩ := L.exists_tube (show dim r = 1 by omega)
      set W : Set (Fin 2 → I) := {s | |(s 1 : ℝ) - r 1| < δ ∧ |(s 0 : ℝ) - g (s 1)| < ε}
      have hW : IsOpen W :=
        (isOpen_lt (f := fun s : Fin 2 → I => |(s 1 : ℝ) - r 1|) (by fun_prop)
          continuous_const).inter
          (isOpen_lt (f := fun s : Fin 2 → I => |(s 0 : ℝ) - g (s 1)|) (by fun_prop)
            continuous_const)
      obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 hr W hW
        ⟨by simpa using hδ, by simpa [hgc] using hε⟩
      have hy2 : dim y = dim q := dim_eq_of_mem_dimStratum hy
      set u : ℝ := (y 0 : ℝ) - g (y 1) with hu
      have hu0 : u ≠ 0 := fun h => by
        have := (ht y hyW.1 hyW.2).2.2.1.2 (sub_eq_zero.1 h)
        omega
      have huε : |u| < ε := hyW.2
      set γ : ℝ → Fin 2 → I := fun s => squarePoint (g s + u) s with hγ
      have hγc : Continuous γ :=
        continuous_squarePoint.comp ((hg.add continuous_const).prodMk continuous_id)
      have key : ∀ s ∈ uIcc (y 1 : ℝ) (r 1 : ℝ), dim (γ s) = dim y ∧ (γ s 1 : ℝ) = s := by
        intro s hs
        have hs01 : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (y 1).2 (r 1).2 hs
        have hsd : |s - r 1| < δ := (abs_sub_comm s (r 1 : ℝ) ▸
          abs_sub_right_of_mem_uIcc hs).trans_lt
          (by rw [abs_sub_comm]; exact hyW.1)
        obtain ⟨hg0, hg1⟩ := hgJ s hsd
        have hu' := abs_lt.1 huε
        have e1 : (γ s 1 : ℝ) = s := squarePoint_one _ hs01
        have e0 : (γ s 0 : ℝ) = g s + u := squarePoint_zero _ ⟨by linarith, by linarith⟩
        have := (ht (γ s) (by rw [e1]; exact hsd)
          (by rw [e0, e1, add_sub_cancel_left]; exact huε)).2.2.2
          (by rw [e0, e1]; exact fun h => hu0 (by linarith))
        exact ⟨by omega, e1⟩
      have hγy : γ (y 1) = y := by simp [hγ, hu, squarePoint_coe]
      have hsub := (isPreconnected_uIcc.image γ hγc.continuousOn).subset_connectedComponentIn
        (x := y) (F := {s | dim s = dim y}) ⟨_, left_mem_uIcc, hγy⟩
        (image_subset_iff.2 fun s hs => (key s hs).1)
      refine ⟨γ (r 1), ?_, Subtype.ext (key _ right_mem_uIcc).2⟩
      exact dimStratum_eq_of_mem hy ▸ hsub ⟨_, right_mem_uIcc, rfl⟩
    rw [himg]
    exact (isClosed_closure.isCompact.image (continuous_apply 1)).isClosed
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    have hcq := dimStratum_eq_of_mem hc
    have hge := h1 c
    have hle := H.dim_le c
    by_cases h2 : dim c = 2
    · exact mem_of_superset
        ((isOpenMap_eval 1).image_mem_nhds ((L.isOpen_region h2).mem_nhds (mem_dimStratum c)))
        (image_mono (hcq ▸ Subset.rfl))
    · obtain ⟨δ, hδ, h⟩ := L.exists_near (show dim c = 1 by omega)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds (c 1) hδ) fun s hs => ?_
      obtain ⟨r, hr, e⟩ := h s s.2 (by simpa [Subtype.dist_eq, Real.dist_eq] using hs)
      exact ⟨r, hcq ▸ hr, Subtype.ext e⟩

end IsGraphStratification

namespace Progressive3dDiagram

/-- The stratum through a point of the boundary of the cube meets the bottom or the top face. -/
theorem exists_mem_dimStratum_end (Γ : Progressive3dDiagram) {p : Fin 3 → I}
    (hp : ∃ k, p k = 0 ∨ p k = 1) : ∃ r ∈ dimStratum Γ.dimAt p, r 2 = 0 ∨ r 2 = 1 := by
  obtain ⟨k, hk⟩ := hp
  have H := Progressive3dDiagram.isGraphStratification Γ
  have hk' : (p k : ℝ) = 0 ∨ (p k : ℝ) = 1 := hk.imp (congrArg _) (congrArg _)
  have hmem := IsGraphStratification.mem_dimStratum (dim := Γ.dimAt) p
  fin_cases k
  · have h3 : ∀ r : Fin 3 → I, r 0 = p 0 → Γ.dimAt r = 3 := fun r hr => by
      have := H.dim_le r
      have := H.one_le_dim_of_boundary (p := r) (i := 0) (by rw [hr]; exact hk')
      simp at this
      omega
    set E : (I × I) → Fin 3 → I := fun v => ![p 0, v.1, v.2] with hE
    have hEc : Continuous E := continuous_pi fun i => by fin_cases i <;> simp [hE] <;> fun_prop
    have hpE : p = E (p 1, p 2) := funext fun i => by fin_cases i <;> rfl
    exact ⟨E (p 1, 0), (isPreconnected_range hEc).subset_connectedComponentIn ⟨_, hpE.symm⟩
      (F := {r | Γ.dimAt r = Γ.dimAt p})
      (range_subset_iff.2 fun v => (h3 (E v) rfl).trans (h3 p rfl).symm) ⟨_, rfl⟩, .inl rfl⟩
  · set e : (Fin 2 → I) → Fin 3 → I := fun q => ![q 0, p 1, q 1] with he
    have hec : Continuous e := continuous_pi fun i => by fin_cases i <;> simp [he] <;> fun_prop
    have hd : ∀ q, 2 ≤ Γ.dimAt (e q) := fun q => by
      have := H.one_le_dim_of_boundary (p := e q) (i := 1) hk'
      simp at this
      omega
    have Hs := H.side (p 1) hk
    obtain ⟨r, hr, hr1⟩ := Hs.exists_mem_dimStratum_height
      (fun q => by
        show 1 ≤ Γ.dimAt (e q) - 1
        have := hd q
        omega) ![p 0, p 2] 0
    have hpe : e ![p 0, p 2] = p := funext fun i => by fin_cases i <;> rfl
    refine ⟨e r, (isPreconnected_connectedComponentIn.image e hec.continuousOn
      ).subset_connectedComponentIn (F := {s | Γ.dimAt s = Γ.dimAt p})
      ⟨_, IsGraphStratification.mem_dimStratum _, hpe⟩ (image_subset_iff.2 fun q hq => ?_)
      ⟨r, hr, rfl⟩, .inl hr1⟩
    have h : Γ.dimAt (e q) - 1 = Γ.dimAt (e ![p 0, p 2]) - 1 :=
      IsGraphStratification.dim_eq_of_mem_dimStratum (dim := fun q => Γ.dimAt (e q) - 1) hq
    have := hd q
    have := hd ![p 0, p 2]
    show Γ.dimAt (e q) = Γ.dimAt p
    rw [← hpe]
    omega
  · exact ⟨p, hmem, hk⟩

end Progressive3dDiagram

end CategoryTheory
