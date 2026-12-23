/-
The local class of the signed tetrahedra of a triangulation with collapsed boundary.
-/
import Canon.Lemmas.Manifold.LocalSignCycle
import Canon.Lemmas.Ptolemy.SignPairing
import Canon.Lemmas.SingularHomology.ChainPush
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# The local class of the signed tetrahedra

Let a triangulation of a 3-manifold with collapsed boundary have the signs `ε`. At a point `x` of
the manifold inside an open tetrahedron, the collapsed image of a chain that represents the
orientation at `x` and the chain `∑ ε_t t` of the tetrahedra differ by a boundary and a chain
that avoids the image of `x`: the other tetrahedra do not reach it, and the tetrahedron at `x`
is deformed, away from it, to a small affine simplex, whose class its sign gives.

## Main results

* `Ptolemy.HasSigns.exists_push_sub_eq`.
* `AlgebraicTopology.HomologousRel.exists_chainEquiv_sub_eq`: relative homology on chains of maps.
-/

noncomputable section

open Set Topology Module AlgebraicTopology SingularSubdivision Finsupp
open scoped Manifold

namespace AlgebraicTopology

/-- Chains homologous relative to a subset differ, as chains of maps, by a boundary and a chain
of simplices in the subset. -/
theorem HomologousRel.exists_chainEquiv_sub_eq {X : Type*} [TopologicalSpace X] {S : Set X}
    {n : ℕ} {c c' : singularChain X n} (h : HomologousRel S c c') :
    ∃ (b : SChain X (n + 1)) (e : SChain X n),
      chainEquiv (TopCat.of X) n c' - chainEquiv (TopCat.of X) n c = sbdry X n b + e ∧
        ∀ τ ∈ e.support, range τ ⊆ S := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨chainEquiv (TopCat.of X) (n + 1) w, chainEquiv (TopCat.of X) n u, ?_, fun τ hτ => ?_⟩
  · have h1 := congrArg (chainEquiv (TopCat.of X) n) hw
    rw [map_sub, map_sub] at h1
    have h2 : chainEquiv (TopCat.of X) n (singularChainBoundary X (n + 1) w) =
        sbdry X n (chainEquiv (TopCat.of X) (n + 1) w) :=
      chainEquiv_intBoundary (TopCat.of X) n w
    rw [h2] at h1
    exact (sub_eq_iff_eq_add).1 h1.symm
  · obtain ⟨σ, rfl⟩ := (simplexEquiv (TopCat.of X) n).surjective τ
    rintro _ ⟨t, rfl⟩
    exact (mem_singularChainsIn_iff u).1 hu σ ((mem_support_chainEquiv (TopCat.of X) n u σ).2 hτ) t

end AlgebraicTopology

namespace Ptolemy

universe u v

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

/-- A tetrahedron in the collapsed manifold. -/
def collapsedTetrahedron (t : τ) : C(Splx 3, BoundaryCollapse M) :=
  ⟨fun x => h (Quot.mk _ ⟨t, x⟩),
    h.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)⟩

variable {g h}

/-- The collapse sends no other point to the image of an interior point. -/
lemma eq_of_mk_eq_of_notMem_boundary {x z : M} (hx : x ∉ (𝓡∂ 3).boundary M)
    (e : (Quot.mk _ z : BoundaryCollapse M) = Quot.mk _ x) : z = x := by
  have h1 := congrArg BoundaryCollapse.interiorLift e
  by_cases hz : z ∈ (𝓡∂ 3).boundary M
  · rw [BoundaryCollapse.interiorLift_mk hx] at h1
    simp [BoundaryCollapse.interiorLift, hz] at h1
  · rw [BoundaryCollapse.interiorLift_mk hx, BoundaryCollapse.interiorLift_mk hz] at h1
    exact Option.some_injective _ h1

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}

/-- The vertices of the coordinate tetrahedron. -/
def coordVertex : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons 0 fun i => EuclideanSpace.single i 1

lemma affine_coordVertex (x : Splx 3) :
    SingularSimplex.affine coordVertex x = WithLp.toLp 2 fun i => x i.succ := by
  rw [affine_eq_add_sum]
  ext j
  simp [coordVertex, Pi.single_apply]

variable [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M} {ε : τ → ℤ}
  {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices}

/-- **The local class of the tetrahedra.** At the image `x` of a point of the open tetrahedron
`t₀`, the collapsed image of a chain representing the orientation at `x` and the signed chain of
the tetrahedra differ by a boundary and a chain avoiding the collapsed image of `x`. -/
theorem HasSigns.exists_push_sub_eq [Fintype τ] (hε : HasSigns o g (g.complementMap h hcone) ε)
    (t₀ : τ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ openTetrahedron) {z : singularChain M 3}
    (hz : Manifold.IsLocalCycleAt o z (tetrahedronMap g (g.complementMap h hcone) t₀ y)) :
    ∃ (b : SChain (BoundaryCollapse M) 4) (e : SChain (BoundaryCollapse M) 3),
      push ⟨Quot.mk _, continuous_quot_mk⟩ 3 (chainEquiv (TopCat.of M) 3 z) -
          ∑ t, single (collapsedTetrahedron g h t) (ε t) = sbdry (BoundaryCollapse M) 3 b + e ∧
        ∀ τ' ∈ e.support,
          (Quot.mk _ (tetrahedronMap g (g.complementMap h hcone) t₀ y) : BoundaryCollapse M) ∉
            range τ' := by
  classical
  set ι := g.complementMap h hcone
  set f := tetrahedronMap g ι t₀
  set X : Splx 3 := ⟨simplexPoint y, (mem_domain_of_mem_openTetrahedron hy).1⟩ with hX
  set x' : BoundaryCollapse M := Quot.mk _ (f y) with hx'
  have hι : Function.Injective ι := (g.isEmbedding_complementMap h hcone).injective
  have hfh : ∀ v ∈ openTetrahedron, ∀ hv, (Quot.mk _ (f v) : BoundaryCollapse M) =
      collapsedTetrahedron g h t₀ ⟨simplexPoint v, hv⟩ := fun v hv _ => by
    rw [show f v = _ from tetrahedronMap_of_mem g ι (mem_domain_of_mem_openTetrahedron hv)]
    exact g.mk_complementMap h hcone _
  have hxX : x' = collapsedTetrahedron g h t₀ X := hfh y hy _
  have hxb : f y ∉ (𝓡∂ 3).boundary M := by
    rw [show f y = _ from tetrahedronMap_of_mem g ι (mem_domain_of_mem_openTetrahedron hy)]
    exact g.notMem_boundary_complementMap h hcone _
  -- only the point of the tetrahedron goes to its image
  have huniq : ∀ t x, collapsedTetrahedron g h t x = x' → t = t₀ ∧ x = X := by
    intro t x e
    rw [hxX] at e
    have e' := TetrahedralGluing.eq_of_mk_eq_of_interior (p := ⟨t₀, X⟩) (q := ⟨t, x⟩)
      (fun c => (hy c).ne') (h.injective e).symm
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e'
    exact ⟨e₁.symm, (eq_of_heq e₂).symm⟩
  -- the small affine simplex
  let a : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k => y + (1 / 2 : ℝ) • (coordVertex k - y)
  have haff : ∀ x : Splx 3, SingularSimplex.affine a x =
      (1 / 2 : ℝ) • SingularSimplex.affine coordVertex x + (1 / 2 : ℝ) • y := fun x => by
    rw [affine_eq_add_sum, affine_eq_add_sum]
    simp only [a, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    simp only [smul_comm _ (1 / 2 : ℝ), ← Finset.smul_sum]
    module
  have hcoord : ∀ (x : Splx 3) (c : Fin 4),
      simplexPoint (SingularSimplex.affine a x) c = 1 / 2 * x c + 1 / 2 * X c := fun x c => by
    rw [haff, simplexPoint_combination _ _ (by norm_num), affine_coordVertex,
      simplexPoint_toLp (x := ⇑x) (stdSimplex.sum_eq_one x)]
    rfl
  have ha : ∀ x : Splx 3, SingularSimplex.affine a x ∈ openTetrahedron := fun x c => by
    rw [hcoord]
    have h1 := stdSimplex.zero_le x c
    have h2 : 0 < X c := hy c
    linarith
  have hXy : SingularSimplex.affine a X = y := by
    refine simplexPoint_injective (funext fun c => ?_)
    rw [hcoord, hX]
    show 1 / 2 * simplexPoint y c + 1 / 2 * simplexPoint y c = _
    ring
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.smulOfNeZero ℝ _ (1 / 2 : ℝ) (by norm_num)
  let w := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map R
  have hw : ∀ i, w i = a i.succ - a 0 := fun i => by
    simp [w, R, a, coordVertex, smul_sub]
  have hω : w.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Basis.orientation_map]
    refine (_root_.Orientation.map_eq_iff_det_pos _ R (by simp)).2 ?_
    rw [show R.toLinearMap = (1 / 2 : ℝ) • LinearMap.id from LinearMap.ext fun v => rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have hf : ContinuousOn f openTetrahedron :=
    (continuousOn_tetrahedronMap g ι t₀).mono fun _ => mem_domain_of_mem_openTetrahedron
  have hloc : Manifold.IsLocalCycleAt o (single (affineSimplexOn hf a ha) (ε t₀)) (f y) :=
    (hε.hasLocalSign hι t₀ hy).isLocalCycleAt isOpen_openTetrahedron hf
      (injOn_tetrahedronMap hι t₀) a ha X (fun c => hy c) hXy w hw hω
  have hrel := hz.homologousRel finrank_euclideanSpace_fin
    (by
      rw [← ModelWithCorners.compl_interior, notMem_compl_iff] at hxb
      exact hxb) hloc
  -- into the collapsed manifold
  let q : C(M, BoundaryCollapse M) := ⟨Quot.mk _, continuous_quot_mk⟩
  obtain ⟨wz, uz, huz, hwz⟩ := hrel
  have hrelN : HomologousRel ({x'}ᶜ : Set (BoundaryCollapse M)) (singularChainPush 3 q z)
      (single (singularSimplexMap 3 q (affineSimplexOn hf a ha)) (ε t₀)) := by
    refine ⟨singularChainPush 4 q wz, singularChainPush 3 q uz,
      singularChainPush_mem_singularChainsIn 3 q (S := {f y}ᶜ) (T := {x'}ᶜ)
        (fun v hv e => hv (eq_of_mk_eq_of_notMem_boundary hxb e)) huz, ?_⟩
    refine (singularChainBoundary_singularChainPush 4 q wz).trans ?_
    change singularChainPush 3 q (singularChainBoundary M 4 wz) = _
    rw [hwz, map_sub, map_sub, singularChainPush_single]
  -- the tetrahedron and the small simplex
  have hmem : ∀ p : Splx 3 × unitInterval,
      (fun c => (1 - (p.2 : ℝ) / 2) * p.1 c + (p.2 : ℝ) / 2 * X c) ∈ stdSimplex ℝ (Fin 4) :=
    fun p =>
    convex_stdSimplex ℝ (Fin 4) p.1.2 X.2 (by have := p.2.2.2; linarith)
      (by have := p.2.2.1; linarith) (by ring)
  let G : C(Splx 3 × unitInterval, BoundaryCollapse M) :=
    ⟨fun p => collapsedTetrahedron g h t₀ ⟨_, hmem p⟩,
    (collapsedTetrahedron g h t₀).continuous.comp (Continuous.subtype_mk (continuous_pi fun c =>
      (((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)).mul
        ((continuous_apply c).comp (continuous_subtype_val.comp continuous_fst))).add
        (((continuous_subtype_val.comp continuous_snd).div_const 2).mul continuous_const))) _)⟩
  have hhom : HomologousRel ({x'}ᶜ : Set (BoundaryCollapse M))
      (single (SingularSimplex.ofMap (collapsedTetrahedron g h t₀)) (1 : ℤ))
      (single (singularSimplexMap 3 q (affineSimplexOn hf a ha)) 1) := by
    have he : singularSimplexMap 3 q (affineSimplexOn hf a ha) = SingularSimplex.ofMap
        (q.comp ⟨fun x => f (SingularSimplex.affine a x),
          hf.comp_continuous (SingularSimplex.affine a).continuous ha⟩) := rfl
    rw [he]
    refine Manifold.homologousRel_single_ofMap_of_homotopy ({x'}ᶜ : Set (BoundaryCollapse M)) G
      (fun x ⟨c, hc⟩ u e => ?_)
      (fun x => ?_) fun x => ?_
    · have h1 := congrArg (fun p : Splx 3 => p c) (huniq _ _ e).2
      have h2 : (1 - (u : ℝ) / 2) * x c + (u : ℝ) / 2 * X c = X c := h1
      rw [hc] at h2
      have h3 : 0 < X c := hy c
      nlinarith [u.2.2]
    · refine congrArg (collapsedTetrahedron g h t₀) (Subtype.ext (funext fun c => ?_))
      show x c = (1 - ((0 : unitInterval) : ℝ) / 2) * x c + ((0 : unitInterval) : ℝ) / 2 * X c
      simp
    · show (Quot.mk _ (f (SingularSimplex.affine a x)) : BoundaryCollapse M) = _
      rw [hfh _ (ha x) (mem_domain_of_mem_openTetrahedron (ha x)).1]
      refine congrArg (collapsedTetrahedron g h t₀) (Subtype.ext (funext fun c => ?_))
      show simplexPoint (SingularSimplex.affine a x) c =
        (1 - ((1 : unitInterval) : ℝ) / 2) * x c + ((1 : unitInterval) : ℝ) / 2 * X c
      rw [hcoord, Icc.coe_one]
      ring
  have hbig : HomologousRel ({x'}ᶜ : Set (BoundaryCollapse M))
      (single (SingularSimplex.ofMap (collapsedTetrahedron g h t₀)) (ε t₀))
      (singularChainPush 3 q z) := by
    have h1 := hhom.zsmul (ε t₀)
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one] at h1
    exact h1.trans hrelN.symm
  obtain ⟨b, e, hbe, he⟩ := hbig.exists_chainEquiv_sub_eq
  refine ⟨b, e - ∑ t ∈ Finset.univ.erase t₀, single (collapsedTetrahedron g h t) (ε t), ?_,
    fun σ hσ hx => ?_⟩
  · have hpush := chainEquiv_singularChainPush (n := 3) q z
    have hsingle : chainEquiv (TopCat.of (BoundaryCollapse M)) 3
        (single (SingularSimplex.ofMap (collapsedTetrahedron g h t₀)) (ε t₀)) =
          single (collapsedTetrahedron g h t₀) (ε t₀) := by
      refine (Finsupp.domLCongr_single _ _ _).trans ?_
      rfl
    rw [hpush, hsingle] at hbe
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
    linear_combination (norm := abel) hbe
  · rcases Finset.mem_union.1 (Finsupp.support_sub hσ) with h1 | h1
    · exact he σ h1 hx rfl
    · obtain ⟨t, ht, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h1)
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h2)
      obtain ⟨v, hv⟩ := hx
      exact Finset.ne_of_mem_erase ht (huniq t v hv).1

end Ptolemy

end
