import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.IsMesh

/-!
# A straightening chart of a tetrahedron of a mesh

About a tetrahedron of a mesh in a 3-manifold there is a parametrisation of an open set of the
manifold by an open set of space in which the tetrahedron and all its faces are straight: it is the
map of the mesh after an affine map.

## Main results

* `Canon.IsMesh.exists_tetraChart`
-/

noncomputable section

open Set Filter Function Geometry Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : SimplicialComplex ℝ E} {h : E → M}

omit [T2Space M] in
/-- A smooth map of an open set of space into a 3-manifold with injective differential at a point
is injective, with bijective differential, near the point. -/
theorem exists_nhds_injOn_bijective_mfderiv {f : EuclideanSpace ℝ (Fin 3) → M}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U)
    (hd : Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ InjOn f W ∧
      ∀ y ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) f y) := by
  let c := chartAt (EuclideanSpace ℝ (Fin 3)) (f x)
  have hU' : IsOpen (U ∩ f ⁻¹' c.source) := hf.continuousOn.isOpen_inter_preimage hU c.open_source
  have hxU' : x ∈ U ∩ f ⁻¹' c.source := ⟨hx, mem_chart_source _ (f x)⟩
  have hc : c.MDifferentiable (𝓡 3) (𝓡 3) := mdifferentiable_chart _
  have hfd : ∀ y ∈ U, MDifferentiableAt (𝓡 3) (𝓡 3) f y := fun y hy =>
    (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp : ∀ y ∈ U ∩ f ⁻¹' c.source, ∀ w, mfderiv (𝓡 3) (𝓡 3) (c ∘ f) y w =
      mfderiv (𝓡 3) (𝓡 3) c (f y) (mfderiv (𝓡 3) (𝓡 3) f y w) := fun y hy w => by
    rw [mfderiv_comp y (hc.mdifferentiableAt hy.2) (hfd y hy.1)]
    rfl
  have hsurj : ∀ (y : EuclideanSpace ℝ (Fin 3)), Injective (mfderiv (𝓡 3) (𝓡 3) f y) →
      Bijective (mfderiv (𝓡 3) (𝓡 3) f y) := fun y hy => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) f y
    have h2 : Surjective D.toLinearMap := LinearMap.surjective_of_injective hy
    exact ⟨hy, h2⟩
  have hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) (c ∘ f) x) := by
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) (c ∘ f) x) =
      mfderiv (𝓡 3) (𝓡 3) c (f x) ∘ mfderiv (𝓡 3) (𝓡 3) f x from funext (hcomp x hxU')]
    exact (hc.mfderiv_bijective hxU'.2).comp (hsurj x hd)
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU'
    ((contMDiffOn_chart.comp (hf.mono inter_subset_left) fun y hy => hy.2)) hxU' hbij
  refine ⟨Φ.source ∩ (U ∩ f ⁻¹' c.source), Φ.open_source.inter hU', ⟨hxΦ, hxU'⟩,
    fun y hy => hy.2.1, fun y hy z hz hyz => ?_, fun y hy => hsurj y fun a b hab => ?_⟩
  · refine Φ.injOn hy.1 hz.1 ?_
    rw [← hΦ hy.1, ← hΦ hz.1]
    exact congrArg c hyz
  · have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c ∘ f) y := ⟨Φ, hy.1, hΦ⟩
    refine (hl.mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv (𝓡 3) (𝓡 3) (c ∘ f) y a = mfderiv (𝓡 3) (𝓡 3) (c ∘ f) y b
    rw [hcomp y hy.2, hcomp y hy.2, hab]

/-- About a tetrahedron of a mesh there is a smooth parametrisation, the map of the mesh after an
affine map, in which it and its faces are straight. -/
theorem IsMesh.exists_tetraChart (hh : IsMesh K h) {s : Finset E}
    (hs : s ∈ K.faces) (h4 : s.card = 4) :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin 3))) (a : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] E)
      (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M ∞),
      AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3)) ∧ T.card = 4 ∧ Injective a ∧
        a '' T = s ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ψ.source ∧
        EqOn ψ (h ∘ a) ψ.source := by
  classical
  let v : Fin 4 → E := fun i => (s.equivFinOfCardEq h4).symm i
  have hvs : range v = (s : Set E) := by
    rw [show v = Subtype.val ∘ (s.equivFinOfCardEq h4).symm from rfl, range_comp,
      Equiv.range_eq_univ, image_univ]
    exact Subtype.range_coe
  have hv : AffineIndependent ℝ v :=
    (K.indep hs).comp_embedding (s.equivFinOfCardEq h4).symm.toEmbedding
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (v i.succ - v 0)
  have hLw : ∀ w : EuclideanSpace ℝ (Fin 3), L w = ∑ i : Fin 3, w i • (v i.succ - v 0) :=
    fun w => by simp [L]
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).1 hv
    have h0 := Fintype.linearIndependent_iff.1 (hli.comp (fun i : Fin 3 =>
      (⟨i.succ, Fin.succ_ne_zero i⟩ : {j : Fin 4 // j ≠ 0}))
      fun i j hij => Fin.succ_injective _ (congrArg Subtype.val hij)) (fun i => w i)
        (by simpa [hLw] using hw)
    exact PiLp.ext fun i => by simpa using h0 i
  let a : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] E :=
    L.toLinearMap.toAffineMap + AffineMap.const ℝ _ (v 0)
  have ha : ∀ x, a x = L x + v 0 := fun x => rfl
  have hinj : Injective a := fun x y hxy => hL (add_right_cancel ((ha x).symm.trans
    (hxy.trans (ha y))))
  let p : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 fun i => EuclideanSpace.single i 1
  have hap : ∀ i, a (p i) = v i := fun i => by
    cases i using Fin.cases with
    | zero => simp [p, ha]
    | succ i => simp [p, ha, hLw, PiLp.single_apply, Finset.sum_ite_eq']
  let T : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image p
  have hT : (T : Set (EuclideanSpace ℝ (Fin 3))) = range p := by simp [T]
  have haT : a '' T = s := by
    rw [hT, ← range_comp, show a ∘ p = v from funext hap, hvs]
  have hp : AffineIndependent ℝ p := AffineIndependent.of_comp a (by
    rw [show (a ∘ p) = v from funext hap]; exact hv)
  have hT4 : T.card = 4 := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]
  have hTi : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3)) := by
    have := hp.range
    rwa [← hT] at this
  obtain ⟨O, hO, hKO, hg⟩ := hh.contMDiffOn
  have hgd := hh.injective_mfderiv s hs
  have hsO : convexHull ℝ (s : Set E) ⊆ O := (K.convexHull_subset_space hs).trans hKO
  set C := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))
  have haC : a '' C = convexHull ℝ (s : Set E) := by rw [a.image_convexHull, haT]
  have hac : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ a := (L.contDiff.add contDiff_const).contMDiff
  let U := a ⁻¹' O
  have hU : IsOpen U := hO.preimage hac.continuous
  have hCU : C ⊆ U := fun x hx => hsO (haC ▸ mem_image_of_mem a hx)
  let f := h ∘ a
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U := hg.comp hac.contMDiffOn fun x hx => hx
  have hfd : ∀ x ∈ C, Injective (mfderiv (𝓡 3) (𝓡 3) f x) := fun x hx => by
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E) a x L :=
      (L.hasFDerivAt.add_const (v 0)).hasMFDerivAt
    rw [mfderiv_comp x ((hg.contMDiffAt (hO.mem_nhds (hCU hx))).mdifferentiableAt (by simp))
      h1.mdifferentiableAt, h1.mfderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => hL ?_
    refine (hgd (a x) (haC ▸ mem_image_of_mem a hx) (L w) ?_ hw).trans (map_zero L).symm
    rw [show L w = _ from hLw w]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ
      (hvs ▸ mem_range_self _) (hvs ▸ mem_range_self _))
  choose W hW hxW hWU hWi hWb using fun x : C =>
    exists_nhds_injOn_bijective_mfderiv hU hf (hCU x.2) (hfd x x.2)
  have hinjC : InjOn f C := fun x hx y hy hxy => hinj (hh.injOn
    (K.convexHull_subset_space hs (haC ▸ mem_image_of_mem a hx))
    (K.convexHull_subset_space hs (haC ▸ mem_image_of_mem a hy))
    hxy)
  obtain ⟨t, ht, hCt, hti⟩ := hinjC.exists_isOpen_superset
    (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (fun x hx => hf.continuousOn.continuousAt (hU.mem_nhds (hCU hx)))
    fun x hx => ⟨W ⟨x, hx⟩, (hW _).mem_nhds (hxW _), hWi _⟩
  have ho : IsOpen (t ∩ ⋃ x, W x) := ht.inter (isOpen_iUnion hW)
  have hsub : t ∩ ⋃ x, W x ⊆ U := fun y hy => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy.2
    exact hWU x hx
  have hld : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (t ∩ ⋃ x, W x) := fun y =>
    isLocalDiffeomorphAt_of_injOn ho (hf.mono hsub) (hti.mono inter_subset_left)
      (fun z hz => by
        obtain ⟨x, hx⟩ := mem_iUnion.1 hz.2
        exact hWb x z hx) y.2
  exact ⟨T, a, hld.toPartialDiffeomorphOfInjOn (hti.mono inter_subset_left) ho, hTi, hT4, hinj,
    haT, fun x hx => ⟨hCt hx, mem_iUnion.2 ⟨⟨x, hx⟩, hxW _⟩⟩, fun x _ => rfl⟩

end Canon
