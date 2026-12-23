/-
The intersection form of two four-manifolds glued along a homology sphere.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.FundamentalCycleExists
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.SimplyConnectedFour.Proofs.Forms.Unimodular
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueHomology

/-!
# The intersection form of a gluing along a homology sphere

Let a closed simply connected four-manifold be glued from two compact pieces along an integral
homology sphere.  Its intersection form is the orthogonal sum of the forms of the pieces: a
functional on its second homology is the value of a cocycle which can be taken to vanish on the
seam, and such a cocycle restricts to relative cocycles of the two pieces.

## Main results

* `SimplyConnectedFour.exists_coboundary_map_sub_eq_zero`: making a cocycle vanish on a
  subspace without homology in degrees one and two.
* `SimplyConnectedFour.glue_forms`: the orthogonal sum.
-/

open Set Function CategoryTheory Simplicial Opposite AlgebraicTopology
open BordismB (glue glueInl glueInr)
open HandleCalculus.Wall (H₂ push₂)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- A cocycle of degree two of a space differs by a coboundary from one which vanishes on a
subspace without homology in degrees one and two. -/
theorem exists_coboundary_map_sub_eq_zero {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    [PathConnectedSpace M] {i : C(M, X)} (hi : Injective i)
    (h1 : Subsingleton ((singularChainsOver ℤ M).homology 1)) (h2 : Subsingleton (H₂ M))
    {φ : singularCochain X ℤ 2} (hφ : singularCoboundary ℤ X ℤ 2 φ = 0) :
    ∃ g, singularCochainMap ℤ ℤ 2 i (φ - singularCoboundary ℤ X ℤ 1 g) = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := Forms.exists_coboundary_eq_of_subsingleton h1 h2
    (φ := singularCochainMap ℤ ℤ 2 i φ)
    (by rw [← singularCochainMap_singularCoboundary, hφ, map_zero])
  let push : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
    fun s => SingularSimplex.ofMap (i.comp (SingularSimplex.toMap s))
  have hinj : Injective push := fun s t h => SingularSimplex.ext_toMap fun z => hi (by
    simpa [push] using DFunLike.congr_fun (congrArg SingularSimplex.toMap h) z)
  refine ⟨Function.extend push ψ 0, ?_⟩
  have hmap : singularCochainMap ℤ ℤ 1 i (Function.extend push ψ 0) = ψ :=
    funext fun u => hinj.extend_apply ψ 0 u
  rw [map_sub, singularCochainMap_singularCoboundary, hmap, hψ, sub_self]

/-- A cocycle which vanishes on the boundary pieces is a relative one. -/
theorem mem_relativeCocycles_of_map_eq_zero {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    {S : Set X} {i : C(M, X)} (hi : Topology.IsEmbedding i) (hS : S ⊆ range i)
    {φ : singularCochain X ℤ 2} (h : singularCochainMap ℤ ℤ 2 i φ = 0)
    (hφ : singularCoboundary ℤ X ℤ 2 φ = 0) : φ ∈ relativeCocycles ℤ X ℤ S 2 := by
  let g : C(S, M) := ⟨fun z => hi.toHomeomorph.symm ⟨z, hS z.2⟩,
    hi.toHomeomorph.symm.continuous.comp (by fun_prop)⟩
  have e : (ContinuousMap.id X).restrict S = i.comp g := ContinuousMap.ext fun z =>
    (congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨z.1, hS z.2⟩)).symm
  refine ⟨?_, hφ⟩
  show singularCochainMap ℤ ℤ 2 ((ContinuousMap.id X).restrict S) φ = 0
  rw [e, singularCochainMap_comp, LinearMap.comp_apply, h, map_zero]

/-- Cap classes add in the chain. -/
theorem isCapClass_add {M : Type} [TopologicalSpace M] {μ ν : singularChain M (2 + 2)}
    {α : singularCochain M ℤ 2} {x y : H₂ M}
    (hx : Manifold.IsHomologyIntersectionForm.IsCapClass μ α x)
    (hy : Manifold.IsHomologyIntersectionForm.IsCapClass ν α y) :
    Manifold.IsHomologyIntersectionForm.IsCapClass (μ + ν) α (x + y) := by
  obtain ⟨c, rfl, hc⟩ := hx
  obtain ⟨d, rfl, hd⟩ := hy
  exact ⟨c + d, map_add _ _ _, fun φ => by rw [map_add, map_add, map_add, hc, hd]⟩

/-- The value of a pulled back cocycle on a class is the value on the image. -/
theorem singularCocycleEval_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (φ : singularCocyclesB ℤ Y ℤ 2) (ψ : singularCocyclesB ℤ X ℤ 2)
    (h : (ψ : singularCochain X ℤ 2) = singularCochainMap ℤ ℤ 2 f φ) (u : H₂ X) :
    singularCocycleEval ℤ 2 ψ u = singularCocycleEval ℤ 2 φ (push₂ f u) := by
  have e : singularCohomologyB.map ℤ ℤ 2 f (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ψ := by
    rw [singularCohomologyB.map_mk]
    exact congrArg _ (Subtype.ext ((coe_singularCocycleMap ℤ ℤ 2 f φ).trans h.symm))
  have k := singularCohomologyB.kronecker_map (R := ℤ) f (Submodule.Quotient.mk φ) u
  rw [e] at k
  exact k

variable {L : BordismB.ClosedOrientedManifold 3}

/-- **The form of a gluing along a homology sphere** is the orthogonal sum of those of the
pieces. -/
theorem glue_forms (X : BordismB (BordismB.ClosedOrientedManifold.empty 3) L)
    (Y : BordismB L (BordismB.ClosedOrientedManifold.empty 3)) [ConnectedSpace L.carrier]
    [SimplyConnectedSpace (glue X Y).carrier] [ConnectedSpace X.carrier] [ConnectedSpace Y.carrier]
    (hL : Manifold3.IsIntegralHomologySphere (𝓡 3) L.carrier)
    {Q : LinearMap.BilinForm ℤ (H₂ (glue X Y).carrier)}
    (hQ : Manifold.IsHomologyIntersectionForm (glue X Y).orientation Q) :
    ∃ (P : LinearMap.BilinForm ℤ (H₂ X.carrier)) (R : LinearMap.BilinForm ℤ (H₂ Y.carrier)),
      Manifold.IsHomologyIntersectionForm X.orientation P ∧
      (∀ P', Manifold.IsHomologyIntersectionForm X.orientation P' → P' = P) ∧
      Manifold.IsHomologyIntersectionForm Y.orientation R ∧
      (∀ R', Manifold.IsHomologyIntersectionForm Y.orientation R' → R' = R) ∧
      (∀ x x', Q (push₂ (inlMap X Y) x) (push₂ (inlMap X Y) x') = P x x') ∧
      (∀ y y', Q (push₂ (inrMap X Y) y) (push₂ (inrMap X Y) y') = R y y') ∧
      ∀ x y, Q (push₂ (inlMap X Y) x) (push₂ (inrMap X Y) y) = 0 := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) L.carrier
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) X.carrier
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Y.carrier
  have h1 : Subsingleton ((singularChainsOver ℤ L.carrier).homology 1) := hL.2.2.2.2.2
  have h2 := Forms.subsingleton_H₂_of_homologySphere hL L.orientation
  obtain ⟨hX1, hY1⟩ := subsingleton_homology_one_of_glue X Y h1
    (Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv)
  have hiX : Topology.IsEmbedding X.outEnd := X.isClosedEmbedding_outCollar_zero.isEmbedding
  have hiY : Topology.IsEmbedding Y.inEnd := Y.isClosedEmbedding_inCollar_zero.isEmbedding
  have hrX : range X.outEnd = (𝓡∂ 4).boundary X.carrier := by
    rw [X.boundary_eq, X.image_outCollar_zero, X.image_inCollar_zero,
      range_eq_empty fun x => X.inCollar (Manifold.halfLineMk 0, x), empty_union]
    rfl
  have hrY : range Y.inEnd = (𝓡∂ 4).boundary Y.carrier := by
    rw [Y.boundary_eq, Y.image_outCollar_zero, Y.image_inCollar_zero,
      range_eq_empty fun x => Y.outCollar (Manifold.halfLineMk 0, x), union_empty]
    rfl
  have hG : (𝓡∂ 4).boundary (glue X Y).carrier = ∅ := by
    rw [(glue X Y).boundary_eq, (glue X Y).image_inCollar_zero,
      (glue X Y).image_outCollar_zero, range_eq_empty, range_eq_empty, union_empty]
  obtain ⟨P, hP, hPu⟩ := Forms.existsUnique_form hiX hrX h1 h2 X.orientation
  obtain ⟨R, hR, hRu⟩ := Forms.existsUnique_form hiY hrY h1 h2 Y.orientation
  -- fundamental cycles of the pieces with opposite boundaries
  have hj := BordismB.isGluing_glue X Y
  obtain ⟨w₁, hw₁⟩ := X.exists_isFundamentalCycle
  obtain ⟨w₂, hw₂⟩ := Y.exists_isFundamentalCycle
  obtain ⟨y, y', -, hy', hb₁⟩ := X.exists_isFundamentalCycle_ends hw₁
  obtain ⟨z, z', hz, -, hb₂⟩ := Y.exists_isFundamentalCycle_ends hw₂
  obtain ⟨a, ha⟩ := L.exists_boundary_eq_sub hy' hz
  have ha' : singularChainBoundary X.carrier (3 + 1) (singularChainPush (3 + 1) X.outEnd a) =
      singularChainPush 3 X.outEnd (z - y') :=
    (singularChainBoundary_singularChainPush (3 + 1) X.outEnd a).trans
      (congrArg (singularChainPush 3 X.outEnd) ha)
  have hw₁' : Manifold.IsFundamentalCycle X.orientation
      (w₁ + singularChainPush (3 + 1) X.outEnd a) :=
    hw₁.add_of_mem_boundary
      (singularChainPush_mem_singularChainsIn_of_forall _ X.outEnd (fun q => hrX ▸ ⟨q, rfl⟩) a)
  obtain ⟨hμ, -⟩ := hj.isFundamentalCycle hw₁' hw₂ (y := y) (y' := z) (y'' := z')
    (by rw [map_add, hb₁, ha', map_sub]; abel) hb₂
  have seam : (inlMap X Y).comp X.outEnd = (inrMap X Y).comp Y.inEnd :=
    hj.comp_outEnd_eq_comp_inEnd
  -- the splitting of the homology
  let e := AddEquiv.ofBijective
    ((push₂ (inlMap X Y)).toAddMonoidHom.coprod (push₂ (inrMap X Y)).toAddMonoidHom)
    (bijective_glue X Y h1 h2)
  have key : ∀ x y u v,
      Q (push₂ (inlMap X Y) x + push₂ (inrMap X Y) y)
        (push₂ (inlMap X Y) u + push₂ (inrMap X Y) v) = P x u + R y v := by
    intro x y
    let f := ((P x).toAddMonoidHom.coprod (R y).toAddMonoidHom).comp e.symm.toAddMonoidHom
    obtain ⟨γ, hγ⟩ := exists_singularCocycleEval_eq (X := (glue X Y).carrier) (k := 2)
      { toFun := f
        map_add' := map_add f
        map_smul' := fun c t => map_intCast_smul f ℤ ℤ c t }
    have hf : ∀ u v, singularCocycleEval ℤ 2 γ
        (push₂ (inlMap X Y) u + push₂ (inrMap X Y) v) = P x u + R y v := fun u v => by
      rw [hγ]
      exact congrArg ((P x).toAddMonoidHom.coprod (R y).toAddMonoidHom)
        (e.symm_apply_apply (u, v))
    obtain ⟨g, hg⟩ := exists_coboundary_map_sub_eq_zero (i := (inlMap X Y).comp X.outEnd)
      ((BordismB.injective_glueInl X Y).comp hiX.injective) h1 h2 (mem_singularCocycles.1 γ.2)
    set δ := (γ : singularCochain (glue X Y).carrier ℤ 2) -
      singularCoboundary ℤ (glue X Y).carrier ℤ 1 g with hδ
    have hδ0 : singularCoboundary ℤ (glue X Y).carrier ℤ 2 δ = 0 := by
      rw [hδ, map_sub, mem_singularCocycles.1 γ.2, singularCoboundary_singularCoboundary, sub_zero]
    have hδX : singularCochainMap ℤ ℤ 2 (inlMap X Y) δ ∈
        relativeCocycles ℤ X.carrier ℤ ((𝓡∂ 4).boundary X.carrier) 2 :=
      mem_relativeCocycles_of_map_eq_zero hiX hrX.ge
        (by rw [← LinearMap.comp_apply, ← singularCochainMap_comp]; exact hg)
        (by rw [← singularCochainMap_singularCoboundary, hδ0, map_zero])
    have hδY : singularCochainMap ℤ ℤ 2 (inrMap X Y) δ ∈
        relativeCocycles ℤ Y.carrier ℤ ((𝓡∂ 4).boundary Y.carrier) 2 :=
      mem_relativeCocycles_of_map_eq_zero hiY hrY.ge
        (by rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← seam]; exact hg)
        (by rw [← singularCochainMap_singularCoboundary, hδ0, map_zero])
    obtain ⟨x₁, hx₁⟩ :=
      Manifold.IsHomologyIntersectionForm.exists_isCapClass (p := 2) hδX hw₁'.2.1
    obtain ⟨y₁, hy₁⟩ := Manifold.IsHomologyIntersectionForm.exists_isCapClass (p := 2) hδY hw₂.2.1
    have hsame : ∀ s, singularCocycleEval ℤ 2 ⟨δ, mem_singularCocycles.2 hδ0⟩ s =
        singularCocycleEval ℤ 2 γ s := fun s => by
      refine LinearMap.congr_fun (congrArg (singularCohomologyB.kronecker ℤ _ ℤ 2)
        ((Submodule.Quotient.eq _).2 (mem_singularCoboundaries_succ_iff.2 ⟨-g, ?_⟩))) s
      simp [hδ]
    obtain rfl : x₁ = x := (Forms.form_bijective hiX hrX h1 h2 hX1 hP).1 <|
      LinearMap.ext fun u => by
        rw [Forms.form_apply hP hw₁' (α := ⟨_, hδX⟩) hx₁ u,
          singularCocycleEval_map (inlMap X Y) ⟨δ, mem_singularCocycles.2 hδ0⟩ _ rfl, hsame]
        simpa using hf u 0
    obtain rfl : y₁ = y := (Forms.form_bijective hiY hrY h1 h2 hY1 hR).1 <|
      LinearMap.ext fun v => by
        rw [Forms.form_apply hR hw₂ (α := ⟨_, hδY⟩) hy₁ v,
          singularCocycleEval_map (inrMap X Y) ⟨δ, mem_singularCocycles.2 hδ0⟩ _ rfl, hsame]
        simpa using hf 0 v
    have hrel : δ ∈ relativeCocycles ℤ (glue X Y).carrier ℤ
        ((𝓡∂ 4).boundary (glue X Y).carrier) 2 := by
      refine ⟨mem_relativeCochains_iff_forall.2 fun s hs => ?_, hδ0⟩
      obtain ⟨q⟩ := (inferInstance : Nonempty (stdSimplex ℝ (Fin (2 + 1))))
      exact absurd (hs q) (hG ▸ notMem_empty _)
    intro u v
    exact (Forms.form_apply hQ hμ (α := ⟨δ, hrel⟩)
      (isCapClass_add (hx₁.map _) (hy₁.map _)) _).trans ((hsame _).trans (hf u v))
  refine ⟨P, R, hP, hPu, hR, hRu, fun x x' => ?_, fun y y' => ?_, fun x y => ?_⟩
  · simpa using key x 0 x' 0
  · simpa using key 0 y 0 y'
  · simpa using key x 0 0 y

end SimplyConnectedFour

end
