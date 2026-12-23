import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FramedOneTransfer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']

/-- A change of model from `I` to `I'`: a homeomorphism of model spaces and a linear equivalence
of model vector spaces, intertwining the embeddings and their inverses (the inverses on the
whole vector space, not only on the ranges). -/
structure ModelChange (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') where
  /-- The homeomorphism of model spaces. -/
  homeo : H ≃ₜ H'
  /-- The linear equivalence of model vector spaces. -/
  lin : E ≃L[𝕜] E'
  /-- The embeddings agree through the two equivalences. -/
  apply_homeo : ∀ x, I' (homeo x) = lin (I x)
  /-- The inverses of the embeddings agree through the two equivalences. -/
  symm_apply : ∀ y, I.symm y = homeo.symm (I'.symm (lin y))

namespace ModelChange

variable {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} (c : ModelChange I I')

/-- The reverse change of model. -/
def symm : ModelChange I' I where
  homeo := c.homeo.symm
  lin := c.lin.symm
  apply_homeo y := by
    have h := c.apply_homeo (c.homeo.symm y)
    rw [Homeomorph.apply_symm_apply] at h
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
  symm_apply z := by
    rw [c.symm_apply (c.lin.symm z), ContinuousLinearEquiv.apply_symm_apply,
      Homeomorph.symm_symm, Homeomorph.apply_symm_apply]

/-- The inverse of the old embedding, read through the linear equivalence. -/
theorem symm_lin_symm (z : E') : I.symm (c.lin.symm z) = c.homeo.symm (I'.symm z) := by
  rw [c.symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The range of the new embedding is the linear image of the range of the old one. -/
theorem range_eq : range I' = c.lin '' range I := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨I (c.homeo.symm y), mem_range_self _, by
      rw [← c.apply_homeo, Homeomorph.apply_symm_apply]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨c.homeo x, c.apply_homeo x⟩

/-- A vector lies in the new range iff its linear preimage lies in the old range. -/
theorem lin_symm_mem_range_iff {z : E'} : c.lin.symm z ∈ range I ↔ z ∈ range I' := by
  rw [c.range_eq, ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage]

/-- The type `M`, to be charted on the new model space `H'`. -/
def Carrier (_c : ModelChange I I') (M : Type*) : Type _ := M

variable (M : Type*) [TopologicalSpace M]

/-- The carrier has the topology of `M`. -/
instance : TopologicalSpace (c.Carrier M) := inferInstanceAs (TopologicalSpace M)

/-- The carrier of a compact space is compact. -/
instance [CompactSpace M] : CompactSpace (c.Carrier M) := inferInstanceAs (CompactSpace M)

/-- The carrier of a Hausdorff space is Hausdorff. -/
instance [T2Space M] : T2Space (c.Carrier M) := inferInstanceAs (T2Space M)

/-- The identity `M ≃ c.Carrier M`. -/
def equiv : M ≃ c.Carrier M := Equiv.refl M

/-- The identity `M ≃ₜ c.Carrier M`. -/
def homeomorph : M ≃ₜ c.Carrier M where
  toEquiv := c.equiv M
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- The underlying map of `homeomorph` is `equiv`. -/
@[simp] theorem coe_homeomorph : ⇑(c.homeomorph M) = c.equiv M := rfl

variable {M} in
/-- Closed embeddings into the carrier are the closed embeddings into `M`. -/
theorem isClosedEmbedding_equiv_comp_iff {X : Type*} [TopologicalSpace X] {f : X → M} :
    Topology.IsClosedEmbedding (c.equiv M ∘ f) ↔ Topology.IsClosedEmbedding f := Iff.rfl

variable [ChartedSpace H M]

/-- The carrier is charted on `H'`: every chart of `M` is post-composed with `c.homeo`. -/
instance : ChartedSpace H' (c.Carrier M) where
  atlas := (fun φ : OpenPartialHomeomorph M H ↦ φ.transHomeomorph c.homeo) '' atlas H M
  chartAt x := (chartAt H ((c.equiv M).symm x)).transHomeomorph c.homeo
  mem_chart_source x := mem_chart_source H ((c.equiv M).symm x)
  chart_mem_atlas _ := mem_image_of_mem _ (chart_mem_atlas H _)

/-- The preferred chart of the carrier. -/
theorem chartAt_equiv (x : M) :
    chartAt H' (c.equiv M x) = (chartAt H x).transHomeomorph c.homeo := rfl

variable {M}

/-- The extended charts of the carrier are the old ones followed by the linear equivalence. -/
theorem extChartAt_apply (x y : M) :
    extChartAt I' (c.equiv M x) (c.equiv M y) = c.lin (extChartAt I x y) :=
  c.apply_homeo _

/-- The inverse extended charts of the carrier. -/
theorem extChartAt_symm_apply (x : M) (z : E') :
    (extChartAt I' (c.equiv M x)).symm z =
      c.equiv M ((extChartAt I x).symm (c.lin.symm z)) := by
  show (chartAt H x).symm (c.homeo.symm (I'.symm z)) = (chartAt H x).symm (I.symm (c.lin.symm z))
  rw [c.symm_lin_symm]

/-- The extended charts of the carrier have the old sources. -/
theorem extChartAt_source (x : M) :
    (extChartAt I' (c.equiv M x)).source = c.equiv M '' (extChartAt I x).source := by
  rw [_root_.extChartAt_source, _root_.extChartAt_source, chartAt_equiv]
  exact (image_id _).symm

/-- The extended charts of the carrier have the linear images of the old targets. -/
theorem extChartAt_target (x : M) :
    (extChartAt I' (c.equiv M x)).target = c.lin.symm ⁻¹' (extChartAt I x).target := by
  ext z
  rw [_root_.extChartAt_target, _root_.extChartAt_target, chartAt_equiv, mem_preimage,
    mem_inter_iff, mem_inter_iff, mem_preimage, mem_preimage, c.symm_lin_symm,
    c.lin_symm_mem_range_iff]
  rfl

/-- The carrier of an `I`-manifold is an `I'`-manifold. -/
instance {n : WithTop ℕ∞} [IsManifold I n M] : IsManifold I' n (c.Carrier M) := by
  refine isManifold_of_contDiffOn I' n (c.Carrier M) fun e₁ e₂ h₁ h₂ ↦ ?_
  obtain ⟨φ₁, hφ₁, rfl⟩ := h₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := h₂
  have hc := ((contDiffGroupoid n I).compatible hφ₁ hφ₂).1
  refine (c.lin.contDiff.comp_contDiffOn (hc.comp c.lin.symm.contDiff.contDiffOn ?_)).congr ?_
  · rintro z ⟨hz, hr⟩
    refine ⟨?_, c.lin_symm_mem_range_iff.2 hr⟩
    rw [mem_preimage, c.symm_lin_symm]
    exact hz
  · intro z _
    show I' (c.homeo (φ₂ (φ₁.symm (c.homeo.symm (I'.symm z))))) =
      c.lin (I (φ₂ (φ₁.symm (I.symm (c.lin.symm z)))))
    rw [c.apply_homeo, c.symm_lin_symm]

variable (n : WithTop ℕ∞) (M) [IsManifold I n M]

/-- The identity of `M`, a diffeomorphism from `M` (model `I`) to `c.Carrier M` (model `I'`). -/
def toCarrier : M ≃ₘ^n⟮I, I'⟯ c.Carrier M where
  toEquiv := c.equiv M
  contMDiff_toFun x := by
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine c.lin.contDiff.contDiffWithinAt.congr_of_mem (fun y hy ↦ ?_) ?_
    · show extChartAt I' (c.equiv M x) (c.equiv M ((extChartAt I x).symm y)) = c.lin y
      rw [c.extChartAt_apply, (extChartAt I x).right_inv hy.1]
    · refine ⟨(extChartAt I x).map_source (mem_extChartAt_source x), trivial, ?_⟩
      rw [mem_preimage, c.extChartAt_source, (extChartAt I x).left_inv (mem_extChartAt_source x)]
      exact mem_image_of_mem _ (mem_extChartAt_source x)
  contMDiff_invFun p := by
    obtain ⟨x, rfl⟩ := (c.equiv M).surjective p
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine c.lin.symm.contDiff.contDiffWithinAt.congr_of_mem (fun y hy ↦ ?_) ?_
    · have h : c.lin.symm y ∈ (extChartAt I x).target := by
        rw [← mem_preimage, ← c.extChartAt_target]
        exact hy.1
      show extChartAt I x ((extChartAt I' (c.equiv M x)).symm y) = c.lin.symm y
      rw [c.extChartAt_symm_apply]
      exact (extChartAt I x).right_inv h
    · refine ⟨(extChartAt I' _).map_source (mem_extChartAt_source _), trivial, ?_⟩
      rw [(extChartAt I' _).left_inv (mem_extChartAt_source _), mem_preimage,
        Equiv.symm_apply_apply]
      exact mem_extChartAt_source x

omit [IsManifold I n M] in
/-- The underlying map of `toCarrier` is `equiv`. -/
@[simp] theorem coe_toCarrier : ⇑(c.toCarrier M n) = c.equiv M := rfl

omit [IsManifold I n M] in
/-- The underlying map of the inverse of `toCarrier` is the inverse of `equiv`. -/
@[simp] theorem coe_toCarrier_symm : ⇑(c.toCarrier M n).symm = (c.equiv M).symm := rfl

end ModelChange

section Diffeo

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {G' : Type*} [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {K : ModelWithCorners 𝕜 F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] {n : WithTop ℕ∞}

/-- Precomposing with a diffeomorphism keeps `mfderiv` injective, and conversely. -/
theorem injective_mfderiv_comp_diffeomorph_iff (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {f : N → P}
    {x : M} (hf : MDifferentiableAt J K f (Φ x)) :
    Injective (mfderiv I K (f ∘ Φ) x) ↔ Injective (mfderiv J K f (Φ x)) := by
  rw [mfderiv_comp x hf (Φ.mdifferentiable hn x), ContinuousLinearMap.coe_comp]
  exact Injective.of_comp_iff' _ (Φ.mfderivToContinuousLinearEquiv hn x).bijective

/-- Postcomposing with a diffeomorphism keeps `mfderiv` injective, and conversely. -/
theorem injective_mfderiv_diffeomorph_comp_iff (Φ : N ≃ₘ^n⟮J, K⟯ P) (hn : n ≠ 0) {f : M → N}
    {x : M} (hf : MDifferentiableAt I J f x) :
    Injective (mfderiv I K (Φ ∘ f) x) ↔ Injective (mfderiv I J f x) := by
  rw [mfderiv_comp x (Φ.mdifferentiable hn (f x)) hf, ContinuousLinearMap.coe_comp]
  exact (Φ.mfderivToContinuousLinearEquiv hn (f x)).injective.of_comp_iff _

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {G₂ : Type*} [TopologicalSpace G₂]
  {K₂ : ModelWithCorners 𝕜 F₂ G₂} {Q : Type*} [TopologicalSpace Q] [ChartedSpace G₂ Q]

/-- Conjugating by diffeomorphisms on both sides keeps smoothness, and conversely. -/
theorem contMDiff_conj_iff (Φ : M ≃ₘ^n⟮I, J⟯ N) (Ψ : P ≃ₘ^n⟮K, K₂⟯ Q) {m : WithTop ℕ∞}
    (hm : m ≤ n) {f : N → P} : ContMDiff I K₂ m (Ψ ∘ f ∘ Φ) ↔ ContMDiff J K m f := by
  rw [← comp_assoc, Φ.contMDiff_comp_diffeomorph_iff hm, Ψ.contMDiff_diffeomorph_comp_iff hm]

/-- Conjugating by diffeomorphisms on both sides keeps `mfderiv` injective, and conversely. -/
theorem injective_mfderiv_conj_iff (Φ : M ≃ₘ^n⟮I, J⟯ N) (Ψ : P ≃ₘ^n⟮K, K₂⟯ Q) (hn : n ≠ 0)
    {f : N → P} {x : M} (hf : MDifferentiableAt J K f (Φ x)) :
    Injective (mfderiv I K₂ (Ψ ∘ f ∘ Φ) x) ↔ Injective (mfderiv J K f (Φ x)) := by
  rw [← comp_assoc, injective_mfderiv_comp_diffeomorph_iff Φ hn
    ((Ψ.mdifferentiable hn (f (Φ x))).comp (Φ x) hf),
    injective_mfderiv_diffeomorph_comp_iff Ψ hn hf]

end Diffeo

namespace ModelChange

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
  (c : ModelChange I I')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A map of `I`-manifolds, read as a map of their carriers. -/
def map (j : M₁ → M₂) : c.Carrier M₁ → c.Carrier M₂ := c.equiv M₂ ∘ j ∘ (c.equiv M₁).symm

omit [TopologicalSpace M₁] [ChartedSpace H M₁] [TopologicalSpace M₂] [ChartedSpace H M₂] in
/-- `map` at a point of the carrier. -/
@[simp] theorem map_equiv (j : M₁ → M₂) (x : M₁) : c.map j (c.equiv M₁ x) = c.equiv M₂ (j x) :=
  rfl

omit [ChartedSpace H M₁] [ChartedSpace H M₂] in
/-- Closed embeddings of carriers are closed embeddings of the manifolds. -/
theorem isClosedEmbedding_map_iff {j : M₁ → M₂} :
    Topology.IsClosedEmbedding (c.map j) ↔ Topology.IsClosedEmbedding j := Iff.rfl

omit [ChartedSpace H M₁] [ChartedSpace H M₂] in
/-- Open embeddings of carriers are open embeddings of the manifolds. -/
theorem isOpenEmbedding_map_iff {j : M₁ → M₂} :
    Topology.IsOpenEmbedding (c.map j) ↔ Topology.IsOpenEmbedding j := Iff.rfl

omit [TopologicalSpace M₁] [ChartedSpace H M₁] [TopologicalSpace M₂] [ChartedSpace H M₂] in
/-- The range of `map j` is the range of `j`. -/
theorem range_map (j : M₁ → M₂) : range (c.map j) = c.equiv M₂ '' range j := by
  rw [map, range_comp, (c.equiv M₁).symm.surjective.range_comp]

/-- A point of the carrier is a boundary point for `I'` iff it is one of `M` for `I`. -/
theorem mem_boundary_iff (x : M) :
    c.equiv M x ∈ I'.boundary (c.Carrier M) ↔ x ∈ I.boundary M := by
  show I'.IsBoundaryPoint (c.equiv M x) ↔ I.IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff,
    c.extChartAt_apply, c.range_eq, ← ContinuousLinearEquiv.coe_toHomeomorph,
    ← Homeomorph.image_frontier]
  exact c.lin.toHomeomorph.injective.mem_set_image

/-- The boundary of the carrier is the boundary of `M`. -/
theorem preimage_boundary : c.equiv M ⁻¹' I'.boundary (c.Carrier M) = I.boundary M := by
  ext x
  exact c.mem_boundary_iff x

variable {n : WithTop ℕ∞} {m : WithTop ℕ∞}

/-- Maps into the carrier: smooth for `I'` iff smooth for `I`. -/
theorem contMDiff_toCarrier_comp_iff [IsManifold I n M] (hm : m ≤ n) {f : N → M} :
    ContMDiff J I' m (c.toCarrier M n ∘ f) ↔ ContMDiff J I m f :=
  (c.toCarrier M n).contMDiff_diffeomorph_comp_iff hm

/-- Maps out of the carrier: smooth for `I'` iff smooth for `I`. -/
theorem contMDiff_comp_toCarrier_symm_iff [IsManifold I n M] (hm : m ≤ n) {f : M → N} :
    ContMDiff I' J m (f ∘ (c.toCarrier M n).symm) ↔ ContMDiff I J m f :=
  (c.toCarrier M n).symm.contMDiff_comp_diffeomorph_iff hm

/-- Maps between carriers: smooth for `I'` iff smooth for `I`. -/
theorem contMDiff_map_iff [IsManifold I n M₁] [IsManifold I n M₂] (hm : m ≤ n)
    {j : M₁ → M₂} : ContMDiff I' I' m (c.map j) ↔ ContMDiff I I m j := by
  show ContMDiff I' I' m ((c.toCarrier M₂ n ∘ j) ∘ (c.toCarrier M₁ n).symm) ↔ _
  rw [(c.toCarrier M₁ n).symm.contMDiff_comp_diffeomorph_iff hm,
    (c.toCarrier M₂ n).contMDiff_diffeomorph_comp_iff hm]

/-- Maps into the carrier: `mfderiv` is injective for `I'` iff it is for `I`. -/
theorem injective_mfderiv_toCarrier_comp_iff [IsManifold I n M] (hn : n ≠ 0) {f : N → M}
    {x : N} (hf : MDifferentiableAt J I f x) :
    Injective (mfderiv J I' (c.toCarrier M n ∘ f) x) ↔ Injective (mfderiv J I f x) :=
  injective_mfderiv_diffeomorph_comp_iff (c.toCarrier M n) hn hf

/-- Maps out of the carrier: `mfderiv` is injective for `I'` iff it is for `I`. -/
theorem injective_mfderiv_comp_toCarrier_symm_iff [IsManifold I n M] (hn : n ≠ 0) {f : M → N}
    {x : M} (hf : MDifferentiableAt I J f x) :
    Injective (mfderiv I' J (f ∘ (c.toCarrier M n).symm) (c.equiv M x)) ↔
      Injective (mfderiv I J f x) :=
  injective_mfderiv_comp_diffeomorph_iff (c.toCarrier M n).symm hn hf

/-- Maps between carriers: `mfderiv` is injective for `I'` iff it is for `I`, pointwise. -/
theorem injective_mfderiv_map_iff [IsManifold I n M₁] [IsManifold I n M₂] (hn : n ≠ 0)
    {j : M₁ → M₂} {x : M₁} (hj : MDifferentiableAt I I j x) :
    Injective (mfderiv I' I' (c.map j) (c.equiv M₁ x)) ↔ Injective (mfderiv I I j x) := by
  have hd : MDifferentiableAt I I' (c.toCarrier M₂ n ∘ j) x :=
    ((c.toCarrier M₂ n).mdifferentiable hn (j x)).comp x hj
  rw [← c.injective_mfderiv_toCarrier_comp_iff hn hj]
  exact injective_mfderiv_comp_diffeomorph_iff (c.toCarrier M₁ n).symm hn hd

/-- Maps between carriers: `mfderiv` is injective everywhere for `I'` iff it is for `I`. -/
theorem forall_injective_mfderiv_map_iff [IsManifold I n M₁] [IsManifold I n M₂] (hn : n ≠ 0)
    {j : M₁ → M₂} (hj : MDifferentiable I I j) :
    (∀ p, Injective (mfderiv I' I' (c.map j) p)) ↔ ∀ x, Injective (mfderiv I I j x) :=
  ⟨fun h x ↦ (c.injective_mfderiv_map_iff hn (hj x)).1 (h (c.equiv M₁ x)),
    fun h p ↦ (c.injective_mfderiv_map_iff hn (hj ((c.equiv M₁).symm p))).2 (h _)⟩

/-- A diffeomorphism of `I`-manifolds, read on the carriers. -/
def mapDiffeomorph [IsManifold I n M₁] [IsManifold I n M₂] (Φ : M₁ ≃ₘ^n⟮I, I⟯ M₂) :
    c.Carrier M₁ ≃ₘ^n⟮I', I'⟯ c.Carrier M₂ :=
  (c.toCarrier M₁ n).symm.trans (Φ.trans (c.toCarrier M₂ n))

/-- The underlying map of `mapDiffeomorph`. -/
@[simp] theorem coe_mapDiffeomorph [IsManifold I n M₁] [IsManifold I n M₂]
    (Φ : M₁ ≃ₘ^n⟮I, I⟯ M₂) : ⇑(c.mapDiffeomorph Φ) = c.map Φ := rfl

/-- A diffeomorphism of carriers, read on the `I`-manifolds. -/
def unmapDiffeomorph [IsManifold I n M₁] [IsManifold I n M₂]
    (Ψ : c.Carrier M₁ ≃ₘ^n⟮I', I'⟯ c.Carrier M₂) : M₁ ≃ₘ^n⟮I, I⟯ M₂ :=
  (c.toCarrier M₁ n).trans (Ψ.trans (c.toCarrier M₂ n).symm)

/-- The underlying map of `unmapDiffeomorph`: `map` of it is the given map. -/
@[simp] theorem map_unmapDiffeomorph [IsManifold I n M₁] [IsManifold I n M₂]
    (Ψ : c.Carrier M₁ ≃ₘ^n⟮I', I'⟯ c.Carrier M₂) : c.map (c.unmapDiffeomorph Ψ) = Ψ := rfl

/-- Two `I`-manifolds are diffeomorphic iff their carriers are. -/
theorem nonempty_diffeomorph_iff [IsManifold I n M₁] [IsManifold I n M₂] :
    Nonempty (M₁ ≃ₘ^n⟮I, I⟯ M₂) ↔ Nonempty (c.Carrier M₁ ≃ₘ^n⟮I', I'⟯ c.Carrier M₂) :=
  ⟨fun ⟨Φ⟩ ↦ ⟨c.mapDiffeomorph Φ⟩, fun ⟨Ψ⟩ ↦ ⟨c.unmapDiffeomorph Ψ⟩⟩

/-- There and back: an `I'`-manifold is diffeomorphic (by the identity) to the carrier, along
`c`, of its carrier along `c.symm`. -/
def roundTrip (X : Type*) [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' n X] :
    X ≃ₘ^n⟮I', I'⟯ c.Carrier (c.symm.Carrier X) :=
  (c.symm.toCarrier X n).trans (c.toCarrier _ n)

/-- Mixed carriers (the shape met when a gluing map built on the `I` side is brought back):
for `f : c.symm.Carrier X → V`, the map `X → c.Carrier V` is smooth for `I'` iff `f` is for `I`. -/
theorem contMDiff_transport_iff (X : Type*) [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' n X] [IsManifold I n M] (hm : m ≤ n) {f : c.symm.Carrier X → M} :
    ContMDiff I' I' m (c.toCarrier M n ∘ f ∘ c.symm.toCarrier X n) ↔ ContMDiff I I m f :=
  contMDiff_conj_iff _ _ hm

/-- Mixed carriers: injectivity of `mfderiv` transfers as in `contMDiff_transport_iff`. -/
theorem injective_mfderiv_transport_iff (X : Type*) [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' n X] [IsManifold I n M] (hn : n ≠ 0) {f : c.symm.Carrier X → M} {x : X}
    (hf : MDifferentiableAt I I f (c.symm.toCarrier X n x)) :
    Injective (mfderiv I' I' (c.toCarrier M n ∘ f ∘ c.symm.toCarrier X n) x) ↔
      Injective (mfderiv I I f (c.symm.toCarrier X n x)) :=
  injective_mfderiv_conj_iff _ _ hn hf

/-- The underlying map of `roundTrip` is the identity. -/
@[simp] theorem roundTrip_apply (X : Type*) [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' n X] (x : X) :
    c.roundTrip (n := n) X x = c.equiv (c.symm.Carrier X) (c.symm.equiv X x) := rfl

end ModelChange

namespace ModelChange

/-- The change of model from the cobordisms' `𝓑 0 = (𝓡 0).prod (𝓡∂ 1)` to `𝓡∂ 1`: forget the
`ℝ⁰` factor, on model spaces and on model vector spaces. -/
def halfLine : ModelChange ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) where
  homeo := Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)
  lin := ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0))
  apply_homeo _ := rfl
  symm_apply _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- `halfLine` on model spaces is the second projection (the sizing's `modelEquiv`). -/
theorem halfLine_homeo_apply (p : ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) :
    halfLine.homeo p = p.2 := rfl

/-- Smoke test, way there: a `𝓑 0`-manifold gives a `𝓡∂ 1`-manifold. -/
theorem halfLine_isManifold (W : Type*) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W] : IsManifold (𝓡∂ 1) ∞ (halfLine.Carrier W) :=
  inferInstance

/-- Smoke test, way back: a `𝓡∂ 1`-manifold gives a `𝓑 0`-manifold. -/
theorem halfLine_symm_isManifold (W : Type*) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 1) W] [IsManifold (𝓡∂ 1) ∞ W] :
    IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ (halfLine.symm.Carrier W) :=
  inferInstance

/-- The linear change `ℝⁿ × ℝ¹ ≃ ℝⁿ⁺¹`: the `ℝ¹` coordinate becomes coordinate `0`. -/
def consLin (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := WithLp.toLp 2 (Fin.cons (p.2 0) (fun i ↦ p.1 i) : Fin (n + 1) → ℝ)
      invFun y := (WithLp.toLp 2 (fun i ↦ y i.succ), WithLp.toLp 2 (fun _ ↦ y 0))
      map_add' p q := by
        ext i
        refine Fin.cases ?_ (fun i ↦ ?_) i <;>
          simp only [Prod.snd_add, PiLp.add_apply, Prod.fst_add, Fin.cons_zero, Fin.cons_succ]
      map_smul' a p := by
        ext i
        refine Fin.cases ?_ (fun i ↦ ?_) i <;>
          simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, Prod.smul_fst, Fin.cons_zero,
            Fin.cons_succ, RingHom.id_apply]
      left_inv p := by
        refine Prod.ext ?_ ?_ <;> ext i
        · simp only [Fin.cons_succ]
        · rw [Subsingleton.elim i 0]
          simp only [Fin.cons_zero]
      right_inv y := by
        ext i
        refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] }

/-- `consLin` at coordinate `0` reads the `ℝ¹` part. -/
@[simp] theorem consLin_apply_zero (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    consLin n p 0 = p.2 0 := rfl

/-- `consLin` at coordinate `i + 1` reads the `ℝⁿ` part. -/
@[simp] theorem consLin_apply_succ (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
    consLin n p i.succ = p.1 i := rfl

/-- The inverse of `consLin`. -/
@[simp] theorem consLin_symm_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (consLin n).symm y = (WithLp.toLp 2 (fun i ↦ y i.succ), WithLp.toLp 2 (fun _ ↦ y 0)) := rfl

/-- The homeomorphism `ℝⁿ × [0, ∞) ≃ₜ EuclideanHalfSpace (n + 1)` on model spaces. -/
def consHomeo (n : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace (n + 1) where
  toFun p := ⟨consLin n (p.1, p.2.1), p.2.2⟩
  invFun y := (((consLin n).symm y.1).1, ⟨((consLin n).symm y.1).2, y.2⟩)
  left_inv p := by
    have h := (consLin n).symm_apply_apply (p.1, p.2.1)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · have h₁ := congrArg Prod.fst h
      exact h₁
    · have h₂ := congrArg Prod.snd h
      exact h₂
  right_inv y := Subtype.ext ((consLin n).apply_symm_apply y.1)
  continuous_toFun :=
    ((consLin n).continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp ((consLin n).symm.continuous.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp ((consLin n).symm.continuous.comp continuous_subtype_val)).subtype_mk _)

/-- The change of model from `(𝓡 n).prod (𝓡∂ 1)` (the cobordisms' `𝓑 n`) to `𝓡∂ (n + 1)`. -/
def halfSpace (n : ℕ) : ModelChange ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) where
  homeo := consHomeo n
  lin := consLin n
  apply_homeo _ := rfl
  symm_apply y := by
    refine Prod.ext ?_ (Subtype.ext ?_) <;> ext i
    · simp only [modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe_symm, Prod.map_fst,
        id_eq, consHomeo, consLin_symm_apply,
        modelWithCornersEuclideanHalfSpace_symm_apply, consLin_apply_zero,
        Homeomorph.homeomorph_mk_coe_symm, Equiv.symm_mk, Equiv.coe_fn_mk, ne_eq, Fin.succ_ne_zero,
        not_false_eq_true, update_of_ne, consLin_apply_succ, WithLp.toLp_ofLp, update_self]
    · rw [Subsingleton.elim i 0]
      simp only [modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe_symm, Prod.map_snd,
        consHomeo, consLin_symm_apply,
        modelWithCornersEuclideanHalfSpace_symm_apply, consLin_apply_zero,
        Homeomorph.homeomorph_mk_coe_symm, Equiv.symm_mk, Equiv.coe_fn_mk, ne_eq, Fin.succ_ne_zero,
        not_false_eq_true, update_of_ne, consLin_apply_succ, WithLp.toLp_ofLp, update_self]

/-- Smoke test, way there, any `n`: a `𝓑 n`-manifold gives a `𝓡∂ (n + 1)`-manifold. -/
theorem halfSpace_isManifold (n : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] : IsManifold (𝓡∂ (n + 1)) ∞ ((halfSpace n).Carrier W) :=
  inferInstance

/-- Smoke test, way back, any `n`: a `𝓡∂ (n + 1)`-manifold gives a `𝓑 n`-manifold. -/
theorem halfSpace_symm_isManifold (n : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W] :
    IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ ((halfSpace n).symm.Carrier W) :=
  inferInstance

/-- Smoke test: at `n = 0` the general change lands on the model `𝓡∂ 1` of `FramedOne`. -/
theorem halfSpace_zero_isManifold (W : Type*) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W] : IsManifold (𝓡∂ 1) ∞ ((halfSpace 0).Carrier W) :=
  inferInstance

/-- Smoke test: the boundary of the carrier of a `𝓑 n`-manifold is its old boundary. -/
theorem halfSpace_preimage_boundary (n : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W] :
    (halfSpace n).equiv W ⁻¹' (𝓡∂ (n + 1)).boundary ((halfSpace n).Carrier W) =
      ((𝓡 n).prod (𝓡∂ 1)).boundary W :=
  (halfSpace n).preimage_boundary

end ModelChange

end FramedOneTransfer
