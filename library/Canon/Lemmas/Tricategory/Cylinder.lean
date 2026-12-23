import Canon.CategoryTheory.Tricategory.VertexSource

/-!
# Cylinders over progressive squares

A progressive 2d diagram gives the progressive 3d diagram `s × [0,1]`, with which the sources and
targets of 3d diagrams are identified.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory

namespace Progressive2dDiagram

variable (s : Progressive2dDiagram)

/-- A progressive 2d diagram is a stratification of the square by local graphs. -/
theorem isGraph : IsGraphStratification s.dimAt :=
  CubeStratification.isGraphStratification s.isProgressive.1 s.isProgressive.2

/-- The strata of a cylinder are the preimages of those of the square. -/
theorem image_cylinder_stratum (p : Fin 3 → I) :
    dimStratum (fun q : Fin 3 → I => s.dimAt ![q 0, q 1] + 1) p =
      (fun q : Fin 3 → I => ![q 0, q 1]) ⁻¹' dimStratum s.dimAt ![p 0, p 1] := by
  have hπ : Continuous fun q : Fin 3 → I => ![q 0, q 1] :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  apply Subset.antisymm
  · refine image_subset_iff.1 ((isPreconnected_connectedComponentIn.image _
      hπ.continuousOn).subset_connectedComponentIn
      ⟨p, IsGraphStratification.mem_dimStratum p, rfl⟩ ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact Nat.succ_injective (IsGraphStratification.dim_eq_of_mem_dimStratum hq)
  · intro q hq
    set ψ : (Fin 2 → I) × I → Fin 3 → I := fun v => ![v.1 0, v.1 1, v.2]
    have hψ : Continuous ψ := continuous_pi fun i => by fin_cases i <;> simp [ψ] <;> fun_prop
    have hrep : ∀ x : Fin 3 → I, ψ (![x 0, x 1], x 2) = x := fun x => by
      funext i; fin_cases i <;> rfl
    exact (((isPreconnected_connectedComponentIn (F := {x | s.dimAt x = s.dimAt ![p 0, p 1]})
      (x := ![p 0, p 1])).prod isPreconnected_univ).image ψ hψ.continuousOn
      ).subset_connectedComponentIn
        ⟨_, ⟨IsGraphStratification.mem_dimStratum _, trivial⟩, hrep p⟩
        (by
          rintro _ ⟨⟨u, z⟩, ⟨hu, -⟩, rfl⟩
          have e : (![(ψ (u, z)) 0, (ψ (u, z)) 1] : Fin 2 → I) = u := by
            funext i; fin_cases i <;> rfl
          show s.dimAt _ + 1 = s.dimAt _ + 1
          rw [e, IsGraphStratification.dim_eq_of_mem_dimStratum hu])
        ⟨(![q 0, q 1], q 2), ⟨hq, trivial⟩, hrep q⟩

/-- A cylinder over a progressive square is progressive. -/
theorem isProgressive_cylinder :
    IsGraphStratification fun q : Fin 3 → I => s.dimAt ![q 0, q 1] + 1 := by
  set π : (Fin 3 → I) → Fin 2 → I := fun q => ![q 0, q 1] with hπdef
  have hπ : Continuous π := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  refine ⟨fun p => by have := s.isGraph.dim_le ![p 0, p 1]; show _ + 1 ≤ 3; omega, ?_, fun p q =>
    ?_,
    fun p => ?_, fun p i hi => ?_⟩
  · refine (s.isGraph.finite_strata.image (preimage π)).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨π p, rfl⟩, (s.image_cylinder_stratum p).symm⟩
  · rw [s.image_cylinder_stratum p, s.image_cylinder_stratum q]
    have ho : IsOpenMap π := by
      refine IsOpenMap.of_sections fun x => ⟨fun u => ![u 0, u 1, x 2], ?_, ?_, ?_⟩
      · exact (continuous_pi fun i => by fin_cases i <;> fun_prop).continuousAt
      · funext i; fin_cases i <;> rfl
      · intro u; funext i; fin_cases i <;> rfl
    rw [← ho.preimage_closure_eq_closure_preimage hπ]
    rintro ⟨z, hz, hz'⟩
    have h := s.isGraph.frontier _ _ ⟨π z, hz, hz'⟩
    exact ⟨Nat.add_le_add_right h.1 1, preimage_mono h.2⟩
  · obtain ⟨f, hf, hdep, hev⟩ := s.isGraph.exists_graph (π p)
    have hh := s.isGraph.dim_le (π p)
    refine ⟨fun x => ![f ![x 0, x 1] 0, f ![x 0, x 1] 1, 0], ?_, fun x y hxy => ?_, ?_⟩
    · have h2 : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => f ![x 0, x 1] :=
        hf.comp (contDiff_pi' fun i => by fin_cases i <;> exact contDiff_apply ℝ ℝ _)
      refine contDiff_pi' fun i => ?_
      fin_cases i
      exacts [(contDiff_apply ℝ ℝ (0 : Fin 2)).comp h2, (contDiff_apply ℝ ℝ (1 : Fin 2)).comp h2,
        contDiff_const]
    · dsimp only
      rw [hdep ![x 0, x 1] ![y 0, y 1] fun i hi => ?_]
      fin_cases i
      · exact hxy 0 (by simp [hπdef] at hi ⊢; omega)
      · exact hxy 1 (by simp [hπdef] at hi ⊢; omega)
    · filter_upwards [hπ.continuousAt.eventually hev] with q hq
      have e : (fun l => ((π q) l : ℝ)) = ![(q 0 : ℝ), q 1] := by
        funext l; fin_cases l <;> rfl
      rw [Nat.add_right_cancel_iff]
      refine hq.trans ⟨fun h i hi => ?_, fun h i hi => ?_⟩
      · fin_cases i
        · exact (h 0 (by simp [hπdef] at hi ⊢; omega)).trans (congrFun (congrArg f e) 0)
        · exact (h 1 (by simp [hπdef] at hi ⊢; omega)).trans (congrFun (congrArg f e) 1)
        · simp at hi; omega
      · have := h i.castSucc (by simp [hπdef] at hi ⊢; omega)
        rw [e]
        fin_cases i <;> exact this
  · have := s.isGraph.dim_le (π p)
    fin_cases i
    · exact s.isGraph.boundary (π p) 0 (by simp [hπdef] at hi ⊢; omega)
    · exact s.isGraph.boundary (π p) 1 (by simp [hπdef] at hi ⊢; omega)
    · simp at hi; omega

/-- The cylinder `s × [0,1]`, with which the sources and targets are identified: a point has one
dimension more than its projection to the square. -/
def cylinder : Progressive3dDiagram :=
  Progressive3dDiagram.ofDimFun (fun q => s.dimAt ![q 0, q 1] + 1) s.isProgressive_cylinder

end Progressive2dDiagram

end CategoryTheory
