/-
A criterion for points of a polyhedron without disc neighbourhoods, and for regions.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Topology.PiecewiseLinear.Shadow.Embedding

/-!
# Singular points and regions

* `Geometry.SimplicialComplex.notMem_discPoints_of_branching`: a point near which embedded
  squares are approached by further points of the set has no disc neighbourhood.
* `Geometry.SimplicialComplex.regionAt_eq`: a preconnected part of the disc points that is open
  and closed among them is a region.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology Filter SpineModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If arbitrarily close to `x` a square is embedded in `X` and its centre is a limit of points of
`X` off the square, then `x` has no disc neighbourhood in `X`. -/
theorem notMem_discPoints_of_branching {X : Set E} {x : E}
    (h : ∀ V ∈ 𝓝 x, ∃ φ : (Fin 2 → ℝ) → E, ContinuousOn φ (Icc (-1) 1) ∧
      InjOn φ (Icc (-1) 1) ∧ MapsTo φ (Icc (-1) 1) X ∧ φ 0 ∈ V ∧
        φ 0 ∈ closure (X \ φ '' Icc (-1) 1)) :
    x ∉ discPoints X := by
  rintro ⟨-, f, hf, -, -, hn⟩
  obtain ⟨V₀, hV₀, hV₀s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hn
  obtain ⟨V, hVV₀, hVo, hxV⟩ := mem_nhds_iff.1 hV₀
  have hVs : V ∩ X ⊆ f '' disc := fun z hz => hV₀s ⟨hVV₀ hz.1, hz.2⟩
  obtain ⟨φ, hφc, hφi, hφm, hφV, hcl⟩ := h V (hVo.mem_nhds hxV)
  have hI : Icc (-1 : Fin 2 → ℝ) 1 ∈ 𝓝 0 :=
    pi_Icc_mem_nhds (fun _ => by simp) fun _ => by simp
  have hU : Icc (-1 : Fin 2 → ℝ) 1 ∩ φ ⁻¹' V ∈ 𝓝 (0 : Fin 2 → ℝ) :=
    inter_mem hI ((hφc.continuousAt hI).preimage_mem_nhds (hVo.mem_nhds hφV))
  set U := Icc (-1 : Fin 2 → ℝ) 1 ∩ φ ⁻¹' V with hUdef
  have hmaps : MapsTo φ U (f '' disc) := fun u hu => hVs ⟨hu.2, hφm hu.1⟩
  have hdisc : IsCompact disc := by rw [disc_eq_Icc]; exact isCompact_Icc
  have hinv := hf.continuousOn_invFunOn hdisc
  let π : (Fin 3 → ℝ) → Fin 2 → ℝ := fun z => ![z 0, z 1]
  have hπc : Continuous π := by fun_prop
  have hπi : InjOn π disc := fun z hz w hw e => by
    ext l
    fin_cases l
    · exact (congrFun e 0 :)
    · exact (congrFun e 1 :)
    · exact hz.1.trans hw.1.symm
  let ψ : E → Fin 2 → ℝ := fun z => π (Function.invFunOn f disc z)
  have hψc : ContinuousOn ψ (f '' disc) := hπc.comp_continuousOn hinv
  have hψi : InjOn ψ (f '' disc) := fun z hz w hw e => by
    have := congrArg f (hπi (Function.invFunOn_mem hz) (Function.invFunOn_mem hw) e)
    rwa [Function.invFunOn_eq hz, Function.invFunOn_eq hw] at this
  have hint : ψ (φ 0) ∈ interior ((ψ ∘ φ) '' U) :=
    Brouwer.mem_interior_image_of_injOn rfl (hψc.comp (hφc.mono inter_subset_left) hmaps)
      (hψi.comp (hφi.mono inter_subset_left) hmaps) (mem_interior_iff_mem_nhds.2 hU)
  obtain ⟨W, hW, hWs⟩ : ∃ W ∈ 𝓝 (φ 0), ∀ z ∈ W ∩ f '' disc, ψ z ∈ interior ((ψ ∘ φ) '' U) := by
    obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      ((hψc (φ 0) (hmaps ⟨mem_of_mem_nhds hI, hφV⟩)).preimage_mem_nhdsWithin
        (isOpen_interior.mem_nhds hint))
    exact ⟨W, hW, hWs⟩
  obtain ⟨z, ⟨hzW, hzV⟩, hzX, hzφ⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem hW (hVo.mem_nhds hφV))
  have hzD := hVs ⟨hzV, hzX⟩
  obtain ⟨u, hu, hue⟩ := interior_subset (hWs z ⟨hzW, hzD⟩)
  exact hzφ ⟨u, hu.1, hψi (hmaps hu) hzD hue⟩

/-- A preconnected set of disc points that is cut out among them by an open and by a closed set
is the region at each of its points. -/
theorem regionAt_eq {X S U F : Set E} {x : E} (hS : IsPreconnected S) (hx : x ∈ S)
    (hSd : S ⊆ discPoints X) (hU : IsOpen U) (hF : IsClosed F) (hSU : S ⊆ U)
    (hSF : S ⊆ F) (hUS : discPoints X ∩ U ⊆ S) (hFS : discPoints X ∩ F ⊆ S) :
    regionAt X x = S := by
  refine Subset.antisymm ?_ (hS.subset_connectedComponentIn hx hSd)
  have hC : IsPreconnected (regionAt X x) := isPreconnected_connectedComponentIn
  have hsub : regionAt X x ⊆ discPoints X := connectedComponentIn_subset _ _
  intro y hy
  by_contra hyS
  obtain ⟨z, hz, hzU, hzF⟩ := hC U Fᶜ hU hF.isOpen_compl
    (fun w hw => (em (w ∈ F)).imp (fun h => hSU (hFS ⟨hsub hw, h⟩)) id)
    ⟨x, mem_connectedComponentIn (hSd hx), hSU hx⟩
    ⟨y, hy, fun h => hyS (hFS ⟨hsub hy, h⟩)⟩
  exact hzF (hSF (hUS ⟨hsub hz, hzU⟩))

end Geometry.SimplicialComplex
