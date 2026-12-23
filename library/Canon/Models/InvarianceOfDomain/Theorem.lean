import Canon.Models.InvarianceOfDomain.Header
import Canon.Models.InvarianceOfDomain.CellsPointlike
import Canon.Models.InvarianceOfDomain.SphereLH
import Canon.Models.InvarianceOfDomain.H0Bridge
import Canon.Models.InvarianceOfDomain.Low

open Set

namespace InvarianceOfDomain

/-- Invariance of domain in every dimension (Hatcher, Theorem 2B.3), from `Shapes`: Hatcher 2B.1(a)
(`cellsPointlike`), 2B.1(b) (`sphereLH_of_shapes`), path components (`h0Bridge`) and the low
dimensions (`invarianceOfDomainLow`). -/
theorem invarianceOfDomain_of_shapes (hD : Shapes) (n : ℕ) : InvarianceOfDomainIn n :=
  invarianceOfDomain_of_parts_all cellsPointlike (sphereLH_of_shapes hD) h0Bridge hD
    invarianceOfDomainLow n

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Invariance of domain (Hatcher, Theorem 2B.3): if `finrank E = finrank F`, a map `f : E → F`
that is continuous and injective on an open set `U` maps `U` to an open set. -/
theorem isOpen_image_of_injOn_of_shapes (hD : Shapes)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set E} {f : E → F} (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) :=
  invarianceOfDomain_of_shapes hD _ E F rfl hEF.symm U f hU hc hi

/-- Invariance of domain: a continuous injective map between real normed
spaces of the same finite dimension is an open map. -/
theorem isOpenMap_of_injective_of_shapes (hD : Shapes)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} (hc : Continuous f) (hi : Function.Injective f) : IsOpenMap f :=
  fun _ hU => isOpen_image_of_injOn_of_shapes hD hEF hU hc.continuousOn hi.injOn

/-- Invariance of domain: a continuous injective map between real normed
spaces of the same finite dimension is an open embedding. -/
theorem isOpenEmbedding_of_injective_of_shapes (hD : Shapes)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} (hc : Continuous f)
    (hi : Function.Injective f) : Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hc hi (isOpenMap_of_injective_of_shapes hD hEF hc hi)

/-- Invariance of domain (Hatcher, Theorem 2B.3) on an open set: if `f` is continuous and injective
on an open `U ⊆ E` and `finrank E = finrank F`, then `f` restricted to `U` is an open embedding
`U → F`. -/
theorem isOpenEmbedding_domRestrict_of_shapes (hD : Shapes)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set E} {f : E → F} (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) :
    Topology.IsOpenEmbedding (U.domRestrict f) := by
  refine .of_continuous_injective_isOpenMap hc.domRestrict hi.injective fun V hV => ?_
  have hVU : Subtype.val '' V ⊆ U := Subtype.coe_image_subset U V
  have hO := isOpen_image_of_injOn_of_shapes hD hEF (hU.isOpenMap_subtype_val V hV) (hc.mono hVU)
    (hi.mono hVU)
  rw [← image_comp] at hO
  exact hO

end InvarianceOfDomain
