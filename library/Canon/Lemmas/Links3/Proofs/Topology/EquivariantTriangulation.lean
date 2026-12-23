import Canon.Bridge.Proofs.SmithConjecture.Core.Model.Complex
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.Published3.Topology.EquivariantTriangulation

/-!
# Equivariant complexes

The proof of the Smith conjecture uses smooth complexes with a periodic linear map of their space
that the map of the complex carries to a given periodic map of the manifold.  Such a complex
triangulates its image.  The linear map need not take simplices into simplices; when it does, and
only then, the triangulation is officially equivariant.

## Main results

* `Published3.Links.EquivariantTriangulation.exists_homeomorph`: the triangulation of the image.
* `Published3.Links.EquivariantTriangulation.isEquivariantTriangulation_iff`: when it is
  equivariant.
* `Published3.Links.EquivariantTriangulation.exists_not_isEquivariantTriangulation`: a complex whose
  triangulation is not.
-/

open Set Function Geometry SmithConjecture Canon

namespace Published3.Links.EquivariantTriangulation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E} {L : E ≃L[ℝ] E}
  {h : E → M} {g : M → M} {p : ℕ}

/-- A smooth complex in a Hausdorff manifold triangulates its image. -/
theorem exists_homeomorph [T2Space M] (hK : IsSmoothComplex K h) :
    ∃ φ : K.Polyhedron ≃ₜ h '' K.space, ∀ y, (φ y : M) = h y.1 := by
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 hK.isCompact_space
  let e : K.space ≃ₜ h '' K.space := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn h K.space hK.injOn)
    (hK.continuousOn.domRestrict.subtype_mk fun x => mem_image_of_mem h x.2)
  exact ⟨e.ofTopologyEq (SimplicialComplex.iSup_coinduced_eq_of_finite hK.finite) rfl,
    fun y => congrArg Subtype.val (Homeomorph.ofTopologyEq_apply _ _ _ y)⟩

/-- **Equivariant complexes.**  A group acts on the image of the complex through the iterates of the
periodic map, which is itself among them.  The triangulation of the image by the complex is
equivariant exactly when the linear map takes every simplex into a simplex. -/
theorem isEquivariantTriangulation_iff (hK : IsEquivariantComplex K L h g p)
    {φ : K.Polyhedron ≃ₜ h '' K.space} (hφ : ∀ y, (φ y : M) = h y.1)
    {Γ : Type*} [Group Γ] [MulAction Γ (h '' K.space)]
    (hΓ : ∀ γ : Γ, ∃ j, ∀ z : h '' K.space, (γ • z : h '' K.space).1 = g^[j] z)
    (hg : ∃ γ : Γ, ∀ z : h '' K.space, (γ • z : h '' K.space).1 = g z) :
    IsEquivariantTriangulation Γ (⟨K, φ⟩ : SpaceTriangulation (h '' K.space) E) ↔
      ∀ s ∈ K.faces, ∃ t ∈ K.faces,
        MapsTo L (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) := by
  have key : ∀ (γ : Γ) (j : ℕ), (∀ z : h '' K.space, (γ • z : h '' K.space).1 = g^[j] z) →
      ∀ y : K.Polyhedron, (φ.symm (γ • φ y)).1 = L^[j] y.1 := fun γ j hj y => by
    have h1 : γ • φ y = φ ⟨L^[j] y.1, hK.iterate_mem j y.2⟩ :=
      Subtype.ext ((hj _).trans ((congrArg _ (hφ y)).trans
        ((hK.comm_iterate j y.2).symm.trans (hφ ⟨L^[j] y.1, hK.iterate_mem j y.2⟩).symm)))
    exact congrArg Subtype.val ((congrArg φ.symm h1).trans (φ.symm_apply_apply _))
  constructor
  · intro hT s hs
    obtain ⟨γ, hγ⟩ := hg
    obtain ⟨t, ht, a, ha⟩ := hT γ s hs
    refine ⟨t, ht, fun x hx => ?_⟩
    have h1 := ha ⟨x, K.convexHull_subset_space hs hx⟩ hx
    have h2 : a x = L x := h1.1.symm.trans (key γ 1 hγ ⟨x, K.convexHull_subset_space hs hx⟩)
    exact h2 ▸ h1.2
  · intro hL γ
    obtain ⟨j, hj⟩ := hΓ γ
    have hit : ∀ j, ∀ s ∈ K.faces, ∃ t ∈ K.faces,
        MapsTo L^[j] (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) := fun j => by
      induction j with
      | zero => exact fun s hs => ⟨s, hs, fun _ hx => hx⟩
      | succ j ih =>
        intro s hs
        obtain ⟨t, ht, h1⟩ := hL s hs
        obtain ⟨u, hu, h2⟩ := ih t ht
        exact ⟨u, hu, h2.comp h1⟩
    intro s hs
    obtain ⟨t, ht, h1⟩ := hit j s hs
    refine ⟨t, ht, ((L : E →ₗ[ℝ] E) ^ j).toAffineMap, fun x hx => ?_⟩
    have h2 : ((L : E →ₗ[ℝ] E) ^ j) x.1 = L^[j] x.1 := by
      rw [Module.End.pow_apply]
      rfl
    exact ⟨(key γ j hj x).trans h2.symm, h2 ▸ h1 hx⟩

open SimplicialComplex in
/-- **The condition is needed.**  The segment from `-1` to `1` of a line in space, with a further
vertex at `1 / 2`, is an equivariant complex of the reflection in the origin, which takes the
simplex from `-1` to `1 / 2` into no simplex.  So the triangulation of the segment is not
equivariant. -/
theorem exists_not_isEquivariantTriangulation :
    ∃ (K : SimplicialComplex ℝ ℝ) (L : ℝ ≃L[ℝ] ℝ) (h : ℝ → EuclideanSpace ℝ (Fin 3))
      (φ : K.Polyhedron ≃ₜ h '' K.space) (e : Equiv.Perm (h '' K.space)),
      IsEquivariantComplex K L h Neg.neg 2 ∧ (∀ y, (φ y).1 = h y.1) ∧ (∀ z, (e z).1 = -z.1) ∧
      ¬ IsEquivariantTriangulation (Subgroup.zpowers e)
        (⟨K, φ⟩ : SpaceTriangulation (h '' K.space) ℝ) := by
  have h1 : (-1 : ℝ) < 1 / 2 := by norm_num
  have h2 : (1 / 2 : ℝ) < 1 := by norm_num
  let K := realBrokenSegment (-1) (1 / 2) 1 h1 h2
  have hK : K.space = Icc (-1) 1 := space_realBrokenSegment h1 h2
  let f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hf : Injective f := smul_left_injective ℝ fun h => by simpa using congrArg (· 0) h
  have hs : IsSmoothComplex K f := by
    refine ⟨(Finset.finite_toSet ({-1, 1 / 2, 1} : Finset ℝ).powerset).subset fun s hs => ?_,
      hf.injOn, fun s hs => ⟨f, univ, isOpen_univ, subset_univ _, f.contMDiff.contMDiffOn,
        fun _ _ => rfl, fun x _ w _ hw => hf ?_⟩⟩
    · refine Finset.mem_coe.2 (Finset.mem_powerset.2 (hs.2.elim (·.trans ?_) (·.trans ?_))) <;>
        intro x <;> simp <;> tauto
    · rw [mfderiv_eq_fderiv, f.fderiv] at hw
      exact hw.trans (map_zero f).symm
  have hE : IsEquivariantComplex K (ContinuousLinearEquiv.neg ℝ) f Neg.neg 2 :=
    ⟨hs, fun x hx => by
      rw [hK] at hx ⊢
      exact ⟨neg_le_neg hx.2, neg_le.1 hx.1⟩, neg_neg, fun x _ => map_neg f x⟩
  obtain ⟨φ, hφ⟩ := exists_homeomorph hs
  have hneg : ∀ z : f '' K.space, -z.1 ∈ f '' K.space := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨-x, hE.mapsTo hx, map_neg f x⟩
  let e : Equiv.Perm (f '' K.space) := ⟨fun z => ⟨-z.1, hneg z⟩, fun z => ⟨-z.1, hneg z⟩,
    fun z => Subtype.ext (neg_neg _), fun z => Subtype.ext (neg_neg _)⟩
  have he : e ^ 2 = 1 := Equiv.ext fun z => Subtype.ext (neg_neg _)
  have hit : ∀ n : ℕ, ∀ z, ((e ^ n) z).1 = Neg.neg^[n] z.1 := fun n => by
    induction n with
    | zero => exact fun z => rfl
    | succ n ih => exact fun z => by rw [pow_succ, Equiv.Perm.mul_apply, ih]; rfl
  refine ⟨K, ContinuousLinearEquiv.neg ℝ, f, φ, e, hE, hφ, fun z => rfl, fun hT => ?_⟩
  obtain ⟨t, ht, hmap⟩ := (isEquivariantTriangulation_iff hE hφ (fun γ => by
    obtain ⟨n, hn⟩ :=
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, he⟩).mem_powers_iff_mem_zpowers.2 γ.2
    exact ⟨n, fun z => (congrArg (fun a => (a z).1) hn.symm).trans (hit n z)⟩)
    ⟨⟨e, Subgroup.mem_zpowers e⟩, fun z => rfl⟩).1 hT {-1, 1 / 2} ⟨by simp, .inl subset_rfl⟩
  have h3 := hmap (subset_convexHull ℝ _ (by simp : (-1 : ℝ) ∈ _))
  have h4 := hmap (subset_convexHull ℝ _ (by simp : (1 / 2 : ℝ) ∈ _))
  rcases ht.2 with ht | ht
  · have := (convexHull_subset_Icc_of_subset_pair h1.le ht h3).2
    norm_num at this
  · have := (convexHull_subset_Icc_of_subset_pair h2.le ht h4).1
    norm_num at this

end Published3.Links.EquivariantTriangulation
