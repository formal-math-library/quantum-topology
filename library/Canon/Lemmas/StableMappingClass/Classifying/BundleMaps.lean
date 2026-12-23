/-
Bundle maps to the bundle of complex lines as structures on the vertical planes.
-/
import Canon.Lemmas.StableMappingClass.Classifying.PlaneStructures
import Canon.Lemmas.StableMappingClass.Classifying.SlabFields

/-!
# Bundle maps to the complex lines

A bundle map from the vertical bundle of a family of embedded surfaces to the bundle of complex
lines is the same as a structure of complex lines on the field of its vertical planes: a
continuous field of injective linear maps to `ℝ^∞` with locally bounded supports whose images are
invariant under `i`.

## Main results

* `StableMappingClass.Classifying.IsSlabEmbedding.exists_isStructure_of_bundleMap`
* `StableMappingClass.Classifying.IsSlabEmbedding.exists_bundleMap_of_isStructure`
-/

open Set Filter Topology Function Bundle HigherBord CobordismProgram
open CobordismProgram.TangentialFibre (vec)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

/-- The vectors of a line, linearly. -/
def lineVec (b : ComplexLine) : ComplexFibre b →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun := vec
  map_add' := TangentialFibre.vec_add
  map_smul' := TangentialFibre.vec_smul

/-- The coordinates of a vector of a plane vanish beyond those of the plane. -/
theorem eq_zero_of_le_finiteCoordinates {W : Submodule ℝ (ℕ →₀ ℝ)} {q n : ℕ}
    (hW : W ≤ LinearMap.range (TopCat.finiteCoordinates q)) {v : ℕ →₀ ℝ} (hv : v ∈ W)
    (hn : q ≤ n) : v n = 0 := by
  obtain ⟨x, rfl⟩ := hW hv
  rw [TopCat.finiteCoordinates_apply, dif_neg (not_lt.2 hn)]

/-- A bundle map is fibrewise an injective linear map to `ℝ^∞` with invariant image, and the line
under it depends only on the point. -/
theorem exists_linear_of_bundleMap {r k : ℕ} {M : Set (Total r 1 k)}
    {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}
    (hf : IsBundleMap ComplexModel M f) :
    ∃ (b : M → ComplexLine) (L : ∀ x : M, verticalSpace M x.1 →ₗ[ℝ] (ℕ →₀ ℝ)),
      ∀ x, Injective (L x) ∧ (∀ v, complexJ (L x v) ∈ LinearMap.range (L x)) ∧
        ∀ v : verticalSpace M x.1, (f ⟨(x.1, v.1), x.2, v.2⟩).proj = b x ∧
          vec (f ⟨(x.1, v.1), x.2, v.2⟩).snd = L x v := by
  choose b e he using hf.2
  refine ⟨b, fun x => lineVec (b x) ∘ₗ (e x).toLinearMap, fun x =>
    ⟨TangentialFibre.vec_injective.comp (e x).injective, fun v => ?_, fun v => ?_⟩⟩
  · let w : ComplexFibre (b x) :=
      ⟨complexJ (vec (e x v)), (b x).2 _ (TangentialFibre.vec_mem (e x v))⟩
    exact ⟨(e x).symm w, congrArg vec ((e x).apply_symm_apply w)⟩
  · rw [he x v]
    exact ⟨rfl, rfl⟩

/-- Vectors of lines that depend continuously on a locally compact base have continuous
coordinates and locally bounded supports. -/
theorem isFinitary_vec {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    [LocallyCompactSpace B] {pr : Z → B} (hpr : Continuous pr) {s : B → Z} (hs : Continuous s)
    {F : Z → TotalSpace ComplexModel ComplexFibre} (hF : Continuous F)
    (hline : ∀ z, (F z).proj = (F (s (pr z))).proj) : IsFinitary fun z => vec (F z).snd := by
  refine ⟨fun i => (continuous_apply i).comp ((TangentialFibre.continuous_vec _).comp hF),
    fun z => ?_⟩
  have hP : Continuous fun b => (F (s b)).proj.1 :=
    continuous_subtype_val.comp ((continuous_fst.comp continuous_induced_dom).comp (hF.comp hs))
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (pr z)
  obtain ⟨q, hq⟩ := Theta.exists_le_finiteCoordinates (hKc.image hP)
  refine ⟨q, ?_⟩
  filter_upwards [hpr.continuousAt.preimage_mem_nhds hK] with y hy i hi
  refine eq_zero_of_le_finiteCoordinates (hq _ ⟨pr y, hy, rfl⟩) ?_ hi
  exact (congrArg (fun c : ComplexLine => c.1.1) (hline y)).le (TangentialFibre.vec_mem (F y).snd)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] {n l : ℕ} {a b : ℝ}
  {g : S → ExtSimplex l → (Fin n → ℝ) × ℝ}

/-- The base of the fields is locally compact. -/
instance instLocallyCompactSlabBase [T2Space S] : LocallyCompactSpace (SlabBase S l) := by
  have h1 : IsOpen (((𝓡∂ 2).boundary S)ᶜ) :=
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isOpen_compl
  have := h1.locallyCompactSpace
  have : LocallyCompactSpace (ExtSimplex l) :=
    (IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq (continuous_finsetSum _ fun i _ =>
      continuous_apply i) continuous_const)).locallyCompactSpace
  exact inferInstanceAs (LocallyCompactSpace (↥((𝓡∂ 2).boundary S)ᶜ × ExtSimplex l))

variable [T2Space S]

/-- **A bundle map gives a structure on the vertical planes.** -/
theorem IsSlabEmbedding.exists_isStructure_of_bundleMap (hg : IsSlabEmbedding a b g)
    {f : verticalBundle (slabCarrier g) → TotalSpace ComplexModel ComplexFibre}
    (hf : IsBundleMap ComplexModel (slabCarrier g) f) :
    ∃ L : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ), hg.field.IsStructure L ∧
      ∀ x : hg.field.Point,
        L x.1.1 (hg.field.vector x) = vec (f (hg.bundleHomeomorph x)).snd := by
  obtain ⟨c, L₀, hL₀⟩ := exists_linear_of_bundleMap hf
  let L : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ) := fun z =>
    L₀ (hg.baseHomeomorph z) ∘ₗ
      (LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint z).symm).toLinearMap
  have hval : ∀ x : hg.field.Point, (f (hg.bundleHomeomorph x)).proj = c (hg.baseHomeomorph x.1.1) ∧
      vec (f (hg.bundleHomeomorph x)).snd = L x.1.1 (hg.field.vector x) := fun x =>
    (hL₀ (hg.baseHomeomorph x.1.1)).2.2
      (LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint x.1.1).symm (hg.field.vector x))
  refine ⟨L, ⟨?_, fun z => (hL₀ _).1.comp (LinearEquiv.injective _), fun z v => ?_⟩,
    fun x => (hval x).2.symm⟩
  · have h := isFinitary_vec (pr := fun x : hg.field.Point => x.1.1)
      (continuous_fst.comp continuous_subtype_val) (s := fun z => hg.field.point z 0)
      ((continuous_id.prodMk continuous_const).subtype_mk _)
      (hf.1.comp hg.bundleHomeomorph.continuous)
      fun x => ((hval x).1).trans ((hval (hg.field.point x.1.1 0)).1).symm
    unfold PlaneField.IsContinuousHom
    rw [show (fun x : hg.field.Point => L x.1.1 (hg.field.vector x)) =
      fun x => vec (f (hg.bundleHomeomorph x)).snd from funext fun x => (hval x).2.symm]
    exact h
  · obtain ⟨w, hw⟩ := (hL₀ (hg.baseHomeomorph z)).2.1
      (LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint z).symm v)
    exact ⟨LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint z) w, hw⟩

omit [T2Space S] in
/-- **A structure on the vertical planes gives a bundle map.** -/
theorem IsSlabEmbedding.exists_bundleMap_of_isStructure (hg : IsSlabEmbedding a b g)
    {L : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ)} (hL : hg.field.IsStructure L) :
    ∃ f : verticalBundle (slabCarrier g) → TotalSpace ComplexModel ComplexFibre,
      IsBundleMap ComplexModel (slabCarrier g) f ∧
      ∀ x : hg.field.Point,
        vec (f (hg.bundleHomeomorph x)).snd = L x.1.1 (hg.field.vector x) := by
  have hrank : ∀ z, Module.rank ℝ (LinearMap.range (L z)) = (2 : ℕ) := fun z => by
    rw [← Module.finrank_eq_rank, LinearMap.finrank_range_of_inj (hL.injective z),
      PlaneField.finrank_plane]
  let line : SlabBase S l → ComplexLine := fun z =>
    ⟨⟨LinearMap.range (L z), hrank z⟩, fun v hv => by
      obtain ⟨u, rfl⟩ := hv
      exact hL.complexJ_mem z u⟩
  let e : ∀ z, hg.field.plane z ≃ₗ[ℝ] ComplexFibre (line z) := fun z =>
    LinearEquiv.ofInjective (L z) (hL.injective z)
  have hline : Continuous line := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    obtain ⟨N, U, hU, hN⟩ := hL.continuous.exists_uniform_bound z₀
    obtain ⟨V, w₁, w₂, hV, hzV, h1, h2, h⟩ := hg.field.exists_frame z₀
    set O := interior U ∩ V with hO
    have hOo : IsOpen O := isOpen_interior.inter hV
    have hzO : z₀ ∈ O := ⟨mem_interior_iff_mem_nhds.2 hU, hzV⟩
    refine ((continuousOn_iff_continuous_domRestrict (s := O)).2 ?_).continuousAt
      (hOo.mem_nhds hzO)
    let p₁ : O → hg.field.Point := fun z => ⟨(z.1, w₁ z.1), (h _ z.2.2).1⟩
    let p₂ : O → hg.field.Point := fun z => ⟨(z.1, w₂ z.1), (h _ z.2.2).2.1⟩
    have hp₁ : Continuous p₁ := (continuous_subtype_val.prodMk
      (h1.comp_continuous continuous_subtype_val fun z => z.2.2)).subtype_mk _
    have hp₂ : Continuous p₂ := (continuous_subtype_val.prodMk
      (h2.comp_continuous continuous_subtype_val fun z => z.2.2)).subtype_mk _
    let u : (O → hg.field.Point) → O → EuclideanSpace ℝ (Fin N) := fun p z =>
      WithLp.toLp 2 fun i => L (p z).1.1 (hg.field.vector (p z)) i
    let v : O → Fin 2 → EuclideanSpace ℝ (Fin N) := fun z => ![u p₁ z, u p₂ z]
    have hu : ∀ p, Continuous p → Continuous (u p) := fun p hp =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (hL.continuous.continuous_apply i).comp hp)
    have hv : Continuous v := continuous_pi (Fin.forall_fin_two.2 ⟨hu p₁ hp₁, hu p₂ hp₂⟩)
    have hcoord : ∀ (z : O) (x : hg.field.plane z.1),
        TopCat.finiteCoordinates N (WithLp.toLp 2 fun i => L z.1 x i) = L z.1 x := fun z x => by
      refine Finsupp.ext fun i => ?_
      rw [TopCat.finiteCoordinates_apply]
      split_ifs with hi
      · rfl
      · exact (hN z.1 (interior_subset z.2.1) x i (not_lt.1 hi)).symm
    have hfr : ∀ z : O, (fun j => TopCat.finiteCoordinates N (v z j)) =
        ![L z.1 ⟨w₁ z.1, (h _ z.2.2).1⟩, L z.1 ⟨w₂ z.1, (h _ z.2.2).2.1⟩] := fun z =>
      funext (Fin.forall_fin_two.2 ⟨hcoord z _, hcoord z _⟩)
    have hli : ∀ z : O, LinearIndependent ℝ (v z) := fun z => by
      refine LinearIndependent.of_comp (TopCat.finiteCoordinates N) ?_
      rw [show ⇑(TopCat.finiteCoordinates N) ∘ v z = _ from hfr z, LinearIndependent.pair_iff]
      intro s t hst
      rw [← map_smul, ← map_smul, ← map_add] at hst
      exact (h _ z.2.2).2.2.1 s t
        (congrArg Subtype.val ((injective_iff_map_eq_zero _).1 (hL.injective _) _ hst))
    have hgs : Continuous fun z : O => (⟨InnerProductSpace.gramSchmidtNormed ℝ (v z),
        InnerProductSpace.gramSchmidtNormed_orthonormal (hli z)⟩ :
          {v : Fin 2 → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ v}) :=
      (continuous_pi fun i =>
        (InnerProductSpace.continuousOn_gramSchmidtNormed_linearIndependent i).comp_continuous hv
          hli).subtype_mk _
    refine ((Theta.continuous_plane (d := 2) N).comp hgs).congr fun z => Subtype.ext ?_
    show Submodule.span ℝ (range (TopCat.finiteCoordinates N ∘
      InnerProductSpace.gramSchmidtNormed ℝ (v z))) = LinearMap.range (L z.1)
    rw [range_comp, ← Submodule.map_span, InnerProductSpace.span_gramSchmidtNormed_range,
      InnerProductSpace.span_gramSchmidt, Submodule.map_span, ← range_comp,
      show ⇑(TopCat.finiteCoordinates N) ∘ v z = _ from hfr z]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      fin_cases j <;> exact LinearMap.mem_range_self _ _
    · rintro _ ⟨x, rfl⟩
      obtain ⟨s, t, hst⟩ := (h _ z.2.2).2.2.2 x.1 x.2
      rw [show x = s • (⟨w₁ z.1, (h _ z.2.2).1⟩ : hg.field.plane z.1) +
        t • ⟨w₂ z.1, (h _ z.2.2).2.1⟩ from Subtype.ext hst, map_add, map_smul, map_smul]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let F : hg.field.Point → TotalSpace ComplexModel ComplexFibre := fun x =>
    ⟨line x.1.1, e x.1.1 (hg.field.vector x)⟩
  have hF : Continuous F := continuous_induced_rng.2 ((hline.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (IsFinitary.continuous_coe hL.continuous))
  refine ⟨fun y => F (hg.bundleHomeomorph.symm y), ⟨hF.comp hg.bundleHomeomorph.symm.continuous,
    fun x => ?_⟩, fun x => ?_⟩
  · set z := hg.baseHomeomorph.symm x with hz
    have heq : verticalSpace (slabCarrier g) x.1 = hg.field.plane z := by
      rw [← hg.verticalSpace_slabPoint, hz, hg.slabPoint_baseHomeomorph_symm]
    exact ⟨line z, (LinearEquiv.ofEq _ _ heq).trans (e z), fun v => rfl⟩
  · show vec (F (hg.bundleHomeomorph.symm (hg.bundleHomeomorph x))).snd = _
    rw [hg.bundleHomeomorph.symm_apply_apply]
    rfl

end StableMappingClass.Classifying
