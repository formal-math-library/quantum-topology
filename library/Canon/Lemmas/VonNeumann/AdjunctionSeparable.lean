import Canon.Lemmas.VonNeumann.AdjunctionReverse
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace

/-!
# Adjoint bimodules of separably acting algebras

Let the von Neumann algebras `M` and `N` act on separable spaces and let `X` and `Y` be adjoint
bimodules. The image of the unit is separable, so countably many elementary tensors `η ⊠ x` span
its closure, and the zigzag identity puts each vector `ξ v` in the closed span of the orbits
`M x` of their second components. These orbits are separable, so `X` is, and so is `Y`.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.separableSpace`: the first bimodule is separable.
* `VonNeumannAlgebra.Bimodule.Adjunction.separableSpace'`: the second bimodule is separable.
-/

universe u

open CategoryTheory TopologicalSpace Topology

noncomputable section

namespace VonNeumannAlgebra

/-- A separable subset of a closed span lies in the closed span of countably many of the
generators. -/
theorem exists_countable_subset_closure_span {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A G : Set E} (hA : IsSeparable A) (hAG : A ⊆ closure (Submodule.span ℂ G : Set E)) :
    ∃ C ⊆ G, C.Countable ∧ A ⊆ closure (Submodule.span ℂ C : Set E) := by
  obtain ⟨c, hcA, hc, hAc⟩ := hA.exists_countable_dense_subset
  have : Countable c := hc.to_subtype
  have h : ∀ (a : c) (n : ℕ), ∃ p ∈ Submodule.span ℂ G, dist (a : E) p < 1 / ((n : ℝ) + 1) :=
    fun a n => Metric.mem_closure_iff.1 (hAG (hcA a.2)) _ Nat.one_div_pos_of_nat
  choose p hp hd using h
  choose T hT hpT using fun a n => Submodule.mem_span_finite_of_mem_span (hp a n)
  refine ⟨⋃ a, ⋃ n, (T a n : Set E), Set.iUnion_subset fun a => Set.iUnion_subset (hT a),
    Set.countable_iUnion fun a => Set.countable_iUnion fun n => (T a n).countable_toSet,
    hAc.trans (closure_minimal (fun a ha => ?_) isClosed_closure)⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨p ⟨a, ha⟩ n, Submodule.span_mono
    ((Set.subset_iUnion (fun n => (T ⟨a, ha⟩ n : Set E)) n).trans
      (Set.subset_iUnion (fun a => ⋃ n, (T a n : Set E)) ⟨a, ha⟩)) (hpT ⟨a, ha⟩ n),
    (hd ⟨a, ha⟩ n).trans hn⟩

namespace Bimodule

open StandardForm RelativeTensorProduct

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {S : StandardForm M} {T : StandardForm N}
  {X : Bimodule M N} {Y : Bimodule N M}

/-- The zigzag identity on `X` makes `X` separable when the left algebra acts on a separable space
and the standard space of the right one is separable. -/
theorem IsTriangle.separableSpace [SeparableSpace H] [SeparableSpace T.space]
    {XY : RelativeTensorProduct T X Y} {YX : RelativeTensorProduct S Y X}
    {r : XY.toBimodule ⟶ S.toBimodule} {s : T.toBimodule ⟶ YX.toBimodule}
    (h : IsTriangle XY YX r s) : SeparableSpace X.space := by
  have : SeparableSpace T.toBimodule.space := ‹SeparableSpace T.space›
  obtain ⟨C, hCG, hC, hsC⟩ := exists_countable_subset_closure_span
    (isSeparable_range s.toCLM.continuous) fun z _ => YX.dense_span z
  choose q hq using hCG
  have : Countable C := hC.to_subtype
  have hO : IsSeparable
      (⋃ c : C, Set.range fun m => X.left m (q c.2).2) :=
    IsSeparable.iUnion fun c =>
      IsNormalMap.isSeparable_range_apply X.left.toAlgHom.toLinearMap X.left_normal _
  set W := (Submodule.span ℂ (⋃ c : C, Set.range fun m => X.left m (q c.2).2)).topologicalClosure
    with hW
  have hWsep : IsSeparable (W : Set X.space) := by
    rw [hW, Submodule.topologicalClosure_coe, isSeparable_closure]
    exact hO.span
  suffices hX : W = ⊤ by
    rw [← isSeparable_univ_iff]
    exact hWsep.mono fun x _ => by simp [hX]
  rw [eq_top_iff, ← topologicalClosure_boundedRange_eq_top T X]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨ξ, v, rfl⟩
  obtain ⟨Z, hZ, hZs⟩ := h ξ
  rw [← hZs v]
  have hsub : closure (Submodule.span ℂ C : Set YX.toBimodule.space) ⊆ Z ⁻¹' W := by
    refine closure_minimal (Submodule.span_le (p := W.comap Z.toLinearMap).2 fun c hc => ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage Z.continuous)
    obtain ⟨m, hm⟩ := exists_rep_eq_boundedVector (S.boundedVectorsComp r.toCLM r.comp_right
      (S.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ) (q hc).1))
    show Z c ∈ W
    rw [← hq hc, hZ (q hc).1 m (q hc).2 fun w => congrArg (fun A : S.space →L[ℂ] S.space => A w) hm]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_iUnion.2 ⟨⟨c, hc⟩, m, rfl⟩))
  exact hsub (hsC ⟨v, rfl⟩)

namespace Adjunction

/-- A bimodule with an adjoint is separable when both algebras act on separable spaces. -/
theorem separableSpace [SeparableSpace H] [SeparableSpace K] (a : Adjunction S T X Y) :
    SeparableSpace X.space :=
  have := StandardForm.separableSpace T
  a.triangle.separableSpace

/-- The adjoint of a bimodule is separable when both algebras act on separable spaces. -/
theorem separableSpace' [SeparableSpace H] [SeparableSpace K] (a : Adjunction S T X Y) :
    SeparableSpace Y.space := by
  obtain ⟨b⟩ := a.nonempty_symm
  exact b.separableSpace

end Adjunction

end Bimodule

end VonNeumannAlgebra
