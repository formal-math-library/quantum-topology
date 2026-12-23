/-
Tests for `Manifold.Orientation.IsProduct`.
-/
import Canon.Manifold.Orientation.IsProduct
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold3.Models.Standard

/-!
# Tests for `Manifold.Orientation.IsProduct`

Examples: the product manifold itself with the product orientation; the closed 3-manifold `S¹ × S²`
charted over `ℝ³`, as the product of the circle and the sphere and as the product of the sphere and
the circle; the 3-torus charted over `ℝ³`, as the product of the torus and the circle; every
oriented surface times the circle, charted over `ℝ³`.  Non-examples: the product with the reversed
orientation; a map that preserves orientation everywhere without being a diffeomorphism; the
exchange of the factors of the plane `ℝ × ℝ`.  Properties: the orientation of the product is
determined by the map and exists for every diffeomorphism onto `S × N`; the identity map gives the
product orientation back; two oriented products of the same factors differ by an
orientation-preserving diffeomorphism; invariance under such diffeomorphisms of the manifold and of
the factors; compactness; the effect of reversing the orientation of a factor and of exchanging the
factors; the dimension; the oriented products with the counterclockwise circle are the oriented
mapping tori of the identity.
-/

namespace Manifold

open scoped Manifold ContDiff
open Module

namespace Orientation

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G F' G' : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold K ∞ N]

/-- Example. The product manifold `S × N` with the product orientation is the oriented product
of `S` and `N`, through the identity map. -/
theorem isProduct_prod_id (oS : Orientation J S) (oN : Orientation K N) :
    (oS.prod oN).IsProduct oS oN id :=
  ⟨⟨Diffeomorph.refl (J.prod K) (S × N) ∞, rfl⟩, fun x => (oS.prod oN).preservesAt_id x⟩

/-- Non-example. The product manifold `S × N` with the reverse of the product orientation is
not the oriented product of `S` and `N` through the identity map. -/
theorem not_isProduct_neg_prod_id [Nonempty S] [Nonempty N] (oS : Orientation J S)
    (oN : Orientation K N) : ¬ (-(oS.prod oN)).IsProduct oS oN id := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty (S × N))
  exact (h.2 x).not_neg
    (Orientation.preservesAt_neg_neg_iff.2 ((oS.prod oN).preservesAt_id x))

/-- Property, uniqueness. The orientation of an oriented product is determined by the
orientations of the factors and the map. -/
theorem IsProduct.unique {o o' : Orientation I M} {oS : Orientation J S} {oN : Orientation K N}
    {φ : M → S × N} (h : o.IsProduct oS oN φ) (h' : o'.IsProduct oS oN φ) : o = o' := by
  obtain ⟨ψ, rfl⟩ := h.1
  have hu := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) (oS.prod oN)
    ψ.symm
  exact hu.unique h.2.diffeomorph_symm h'.2.diffeomorph_symm

/-- Property, existence. Every diffeomorphism of `M` onto `S × N` exhibits `M`, with exactly one
orientation, as the oriented product of `S` and `N`. -/
theorem existsUnique_isProduct (oS : Orientation J S) (oN : Orientation K N)
    (ψ : M ≃ₘ^∞⟮I, J.prod K⟯ S × N) : ∃! o : Orientation I M, o.IsProduct oS oN ψ := by
  obtain ⟨o, ho, -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    (oS.prod oN) ψ.symm
  have h : o.IsProduct oS oN ψ := ⟨⟨ψ, rfl⟩, ho.diffeomorph_symm⟩
  exact ⟨o, h, fun o' h' => h'.unique h⟩

/-- Property, the product itself. The identity map exhibits `S × N` with an orientation `o` as
the oriented product of its factors exactly when `o` is the product orientation. -/
theorem isProduct_id_iff {o : Orientation (J.prod K) (S × N)} {oS : Orientation J S}
    {oN : Orientation K N} : o.IsProduct oS oN id ↔ o = oS.prod oN :=
  ⟨fun h => h.unique (isProduct_prod_id oS oN), fun h => h ▸ isProduct_prod_id oS oN⟩

/-- Property, reversal. Reversing the orientation of `M` and of the first factor keeps an
oriented product. -/
theorem isProduct_neg_neg_left_iff {o : Orientation I M} {oS : Orientation J S}
    {oN : Orientation K N} {φ : M → S × N} :
    (-o).IsProduct (-oS) oN φ ↔ o.IsProduct oS oN φ := by
  unfold Orientation.IsProduct
  rw [Orientation.neg_prod, Orientation.preserves_neg_neg_iff]

/-- Property, reversal. Reversing the orientation of `M` and of the second factor keeps an
oriented product. -/
theorem isProduct_neg_neg_right_iff {o : Orientation I M} {oS : Orientation J S}
    {oN : Orientation K N} {φ : M → S × N} :
    (-o).IsProduct oS (-oN) φ ↔ o.IsProduct oS oN φ := by
  unfold Orientation.IsProduct
  rw [Orientation.prod_neg, Orientation.preserves_neg_neg_iff]

/-- Property, reversal. Reversing the orientations of both factors does not change the oriented
products. -/
theorem isProduct_neg_neg_iff {o : Orientation I M} {oS : Orientation J S}
    {oN : Orientation K N} {φ : M → S × N} :
    o.IsProduct (-oS) (-oN) φ ↔ o.IsProduct oS oN φ := by
  unfold Orientation.IsProduct
  rw [Orientation.neg_prod_neg]

/-- Non-example, the orientation of a factor. An oriented product of `S` and `N` is not, through
the same map, an oriented product of `S` and `N` with the orientation of `N` reversed. -/
theorem IsProduct.not_isProduct_neg_right [Nonempty M] {o : Orientation I M}
    {oS : Orientation J S} {oN : Orientation K N} {φ : M → S × N} (h : o.IsProduct oS oN φ) :
    ¬ o.IsProduct oS (-oN) φ := by
  intro h'
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have h2 := h'.2 x
  rw [Orientation.prod_neg] at h2
  exact (h.2 x).not_neg h2

/-- Non-example, the orientation of the manifold. An oriented product is not an oriented product
of the same factors, through the same map, after its orientation is reversed. -/
theorem IsProduct.not_isProduct_neg [Nonempty M] {o : Orientation I M}
    {oS : Orientation J S} {oN : Orientation K N} {φ : M → S × N} (h : o.IsProduct oS oN φ) :
    ¬ (-o).IsProduct oS oN φ := by
  intro h'
  have h2 : o.IsProduct oS (-oN) φ := isProduct_neg_neg_right_iff.1 (by rwa [Orientation.neg_neg])
  exact h.not_isProduct_neg_right h2

/-- Property, invariance. An orientation-preserving diffeomorphism onto an oriented product
gives an oriented product of the same factors. -/
theorem IsProduct.comp_diffeomorph {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] {o : Orientation I M} {o₁ : Orientation I₁ M₁}
    {oS : Orientation J S} {oN : Orientation K N} {φ : M → S × N} (h : o.IsProduct oS oN φ)
    (g : M₁ ≃ₘ^∞⟮I₁, I⟯ M) (hg : o₁.Preserves o g) : o₁.IsProduct oS oN (φ ∘ g) := by
  obtain ⟨ψ, rfl⟩ := h.1
  exact ⟨⟨g.trans ψ, rfl⟩, hg.diffeomorph_trans h.2⟩

/-- Property, change of the factors. Orientation-preserving diffeomorphisms `f` of `S` onto `S₁`
and `g` of `N` onto `N₁` turn an oriented product of `S` and `N` into an oriented product of
`S₁` and `N₁`, through the map followed by `f × g`. -/
theorem IsProduct.prodMap_diffeomorph {F₁ G₁ F₁' G₁' : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [TopologicalSpace G₁]
    {J₁ : ModelWithCorners ℝ F₁ G₁} {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace G₁ S₁]
    [IsManifold J₁ ∞ S₁] [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] [FiniteDimensional ℝ F₁']
    [TopologicalSpace G₁'] {K₁ : ModelWithCorners ℝ F₁' G₁'} {N₁ : Type*} [TopologicalSpace N₁]
    [ChartedSpace G₁' N₁] [IsManifold K₁ ∞ N₁] {o : Orientation I M} {oS : Orientation J S}
    {oN : Orientation K N} {oS₁ : Orientation J₁ S₁} {oN₁ : Orientation K₁ N₁} {φ : M → S × N}
    (h : o.IsProduct oS oN φ) (f : S ≃ₘ^∞⟮J, J₁⟯ S₁) (g : N ≃ₘ^∞⟮K, K₁⟯ N₁)
    (hf : oS.Preserves oS₁ f) (hg : oN.Preserves oN₁ g) :
    o.IsProduct oS₁ oN₁ (Prod.map f g ∘ φ) := by
  obtain ⟨ψ, rfl⟩ := h.1
  have hp : (oS.prod oN).Preserves (oS₁.prod oN₁) (prodCongrDiffeomorph f g) :=
    Orientation.Preserves.prodMap hf hg (f.mdifferentiable (by simp)) (g.mdifferentiable (by simp))
  exact ⟨⟨ψ.trans (prodCongrDiffeomorph f g), rfl⟩, h.2.diffeomorph_trans hp⟩

/-- Property, uniqueness of the product. Two oriented products of the same oriented factors
differ by an orientation-preserving diffeomorphism that respects the maps to `S × N`. -/
theorem IsProduct.exists_diffeomorph {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] {o : Orientation I M} {o₁ : Orientation I₁ M₁}
    {oS : Orientation J S} {oN : Orientation K N} {φ : M → S × N} {φ₁ : M₁ → S × N}
    (h : o.IsProduct oS oN φ) (h₁ : o₁.IsProduct oS oN φ₁) :
    ∃ d : M ≃ₘ^∞⟮I, I₁⟯ M₁, o.Preserves o₁ d ∧ φ₁ ∘ d = φ := by
  obtain ⟨ψ, rfl⟩ := h.1
  obtain ⟨ψ₁, rfl⟩ := h₁.1
  exact ⟨ψ.trans ψ₁.symm, h.2.diffeomorph_trans h₁.2.diffeomorph_symm,
    funext fun x => ψ₁.apply_symm_apply (ψ x)⟩

/-- Property, compactness. An oriented product of compact manifolds is compact. -/
theorem IsProduct.compactSpace [CompactSpace S] [CompactSpace N] {o : Orientation I M}
    {oS : Orientation J S} {oN : Orientation K N} {φ : M → S × N} (h : o.IsProduct oS oN φ) :
    CompactSpace M := by
  obtain ⟨ψ, -⟩ := h.1
  exact ψ.toHomeomorph.symm.compactSpace

/-- Property, the order of the factors. When `dim S * dim N` is even, exchanging the factors
turns an oriented product of `S` and `N` into an oriented product of `N` and `S`. -/
theorem IsProduct.swap_of_even {o : Orientation I M} {oS : Orientation J S}
    {oN : Orientation K N} {φ : M → S × N} (h : o.IsProduct oS oN φ)
    (he : Even (finrank ℝ F * finrank ℝ F')) : o.IsProduct oN oS (Prod.swap ∘ φ) := by
  obtain ⟨ψ, rfl⟩ := h.1
  have hs : (oS.prod oN).Preserves (oN.prod oS) (Diffeomorph.prodComm J K S N ∞) :=
    Orientation.preserves_prod_swap_of_even oS oN he
  exact ⟨⟨ψ.trans (Diffeomorph.prodComm J K S N ∞), rfl⟩, h.2.diffeomorph_trans hs⟩

/-- Property, the order of the factors. When `dim S * dim N` is odd, exchanging the factors
turns an oriented product of `S` and `N` into an oriented product of `N` and `S` with the
orientation of the manifold reversed. -/
theorem IsProduct.neg_swap_of_odd {o : Orientation I M} {oS : Orientation J S}
    {oN : Orientation K N} {φ : M → S × N} (h : o.IsProduct oS oN φ)
    (ho : Odd (finrank ℝ F * finrank ℝ F')) : (-o).IsProduct oN oS (Prod.swap ∘ φ) := by
  obtain ⟨ψ, rfl⟩ := h.1
  have hs : (oS.prod oN).Preserves (-(oN.prod oS)) (Diffeomorph.prodComm J K S N ∞) :=
    Orientation.reverses_prod_swap_of_odd oS oN ho
  exact ⟨⟨ψ.trans (Diffeomorph.prodComm J K S N ∞), rfl⟩,
    Orientation.neg_preserves_iff.2 (h.2.diffeomorph_trans hs)⟩

/-- Example. The plane `ℝ × ℝ` with its product orientation is the oriented product of its two
factors through the identity map. -/
theorem isProduct_real_id (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ((ofModel 𝓘(ℝ, ℝ) w).prod (ofModel 𝓘(ℝ, ℝ) w)).IsProduct (ofModel 𝓘(ℝ, ℝ) w)
      (ofModel 𝓘(ℝ, ℝ) w) id :=
  isProduct_prod_id _ _

/-- Non-example, the order of the factors. The plane `ℝ × ℝ` with its product orientation is not
the oriented product of its two factors through the exchange of the coordinates. -/
theorem not_isProduct_real_swap (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ ((ofModel 𝓘(ℝ, ℝ) w).prod (ofModel 𝓘(ℝ, ℝ) w)).IsProduct (ofModel 𝓘(ℝ, ℝ) w)
      (ofModel 𝓘(ℝ, ℝ) w) Prod.swap := by
  intro h
  have h1 := (isProduct_prod_id (ofModel 𝓘(ℝ, ℝ) w) (ofModel 𝓘(ℝ, ℝ) w)).neg_swap_of_odd
    (by simp)
  exact h.not_isProduct_neg h1

/-- Non-example, a map that is not onto. The map `(x, y) ↦ (exp x, y)` of the plane preserves
the product orientation, but it does not exhibit the plane as the oriented product of two
lines: it is not a diffeomorphism onto `ℝ × ℝ`. -/
theorem preserves_and_not_isProduct_exp_prodMap
    (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ((ofModel 𝓘(ℝ, ℝ) w).prod (ofModel 𝓘(ℝ, ℝ) w)).Preserves
        ((ofModel 𝓘(ℝ, ℝ) w).prod (ofModel 𝓘(ℝ, ℝ) w)) (Prod.map Real.exp id) ∧
      ¬ ((ofModel 𝓘(ℝ, ℝ) w).prod (ofModel 𝓘(ℝ, ℝ) w)).IsProduct (ofModel 𝓘(ℝ, ℝ) w)
        (ofModel 𝓘(ℝ, ℝ) w) (Prod.map Real.exp id) := by
  refine ⟨Orientation.Preserves.prodMap
    (fun t => Orientation.preservesAt_ofModel_of_hasDerivAt_pos (Real.hasDerivAt_exp t)
      (Real.exp_pos t) w)
    (fun t => (ofModel 𝓘(ℝ, ℝ) w).preservesAt_id t)
    Real.differentiable_exp.mdifferentiable mdifferentiable_id, fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := h.1
  obtain ⟨p, hp⟩ := ψ.surjective ((-1 : ℝ), (0 : ℝ))
  have hp' : Prod.map Real.exp id p = ((-1 : ℝ), (0 : ℝ)) := (congrFun hψ p).symm.trans hp
  have h1 : Real.exp p.1 = -1 := congrArg Prod.fst hp'
  linarith [Real.exp_pos p.1]

/-- Property, dimension. The dimension of an oriented product is the sum of the dimensions of
the factors. -/
theorem IsProduct.finrank_eq [Nonempty M] {o : Orientation I M} {oS : Orientation J S}
    {oN : Orientation K N} {φ : M → S × N} (h : o.IsProduct oS oN φ) :
    finrank ℝ E = finrank ℝ F + finrank ℝ F' := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨A, -, -⟩ := h.2 x
  exact (show finrank ℝ E = finrank ℝ (F × F') from A.finrank_eq).trans finrank_prod

/-- Example, a closed 3-manifold with charts of its own. The product `S¹ × S²` charted over
`ℝ³`, with its standard orientation, is the oriented product of the counterclockwise circle
and the sphere with its standard orientation. -/
theorem isProduct_circleSphere :
    (OverEuclidean.orientation 3 Manifold3.CircleSphere.orientation).IsProduct
      Surface.circleOrientation (sphereOrientation 2)
      (Manifold3.CircleSphere.ofProd.trans
        (OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞)).symm :=
  ⟨⟨_, rfl⟩, (Manifold3.CircleSphere.preserves_ofProd.diffeomorph_trans
    (ModelChange.preserves_equiv _ _ _)).diffeomorph_symm⟩

/-- Example, a closed surface times the circle. The same closed 3-manifold charted over `ℝ³` is
the oriented product `S² × S¹` of the sphere and the counterclockwise circle, through the map
with the two coordinates exchanged. -/
theorem isProduct_sphereCircle :
    (OverEuclidean.orientation 3 Manifold3.CircleSphere.orientation).IsProduct
      (sphereOrientation 2) Surface.circleOrientation
      (Prod.swap ∘ (Manifold3.CircleSphere.ofProd.trans
        (OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞)).symm) :=
  isProduct_circleSphere.swap_of_even (by simp)

/-- Non-example, the direction of the circle. The product `S¹ × S²` charted over `ℝ³`, with its
standard orientation, is not through the same map the oriented product of the clockwise circle
and the sphere. -/
theorem not_isProduct_circleSphere_neg :
    ¬ (OverEuclidean.orientation 3 Manifold3.CircleSphere.orientation).IsProduct
      (-Surface.circleOrientation) (sphereOrientation 2)
      (Manifold3.CircleSphere.ofProd.trans
        (OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞)).symm := by
  intro h
  have h1 := isProduct_neg_neg_left_iff.2 isProduct_circleSphere
  rw [← isProduct_neg_neg_left_iff, Orientation.neg_neg] at h
  have : Nonempty (OverEuclidean 3 Manifold3.CircleSphere) :=
    ⟨OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞
      (Manifold3.CircleSphere.mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  exact isProduct_circleSphere.not_isProduct_neg h

/-- Example, a surface of genus one times the circle. The 3-torus charted over `ℝ³`, with its
standard orientation, is the oriented product `(S¹ × S¹) × S¹` of the torus with its product
orientation and the counterclockwise circle, through the identification of the 3-torus with
`S¹ × (S¹ × S¹)` followed by the exchange of the two factors. -/
theorem isProduct_torus_circle_threeTorus :
    (OverEuclidean.orientation 3 Manifold3.ThreeTorus.orientation).IsProduct
      Surface.torusOrientation Surface.circleOrientation
      (Prod.swap ∘ (Manifold3.ThreeTorus.ofProd.trans
        (OverEuclidean.diffeomorph 3 Manifold3.ThreeTorus ∞)).symm) :=
  IsProduct.swap_of_even (oS := Surface.circleOrientation) (oN := Surface.torusOrientation)
    ⟨⟨_, rfl⟩, (Manifold3.ThreeTorus.preserves_ofProd.diffeomorph_trans
      (ModelChange.preserves_equiv _ _ _)).diffeomorph_symm⟩ (by simp)

/-- Example, every surface times the circle. For every oriented smooth surface `S₂`, of any
genus, the product `S₂ × S¹` is a smooth 3-manifold charted over `ℝ³`, through a linear
isomorphism of `ℝ² × ℝ¹` onto `ℝ³`, and with the orientation that corresponds to the product
orientation it is the oriented product of `S₂` and the counterclockwise circle. -/
theorem exists_isProduct_circleOrientation {S₂ : Type u} [TopologicalSpace S₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₂] [IsManifold (𝓡 2) ∞ S₂]
    (oS : Orientation (𝓡 2) S₂) :
    ∃ (M₃ : Type u) (_ : TopologicalSpace M₃) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃)
      (_ : IsManifold (𝓡 3) ∞ M₃) (o : Orientation (𝓡 3) M₃) (φ : M₃ → S₂ × Circle),
      o.IsProduct oS Surface.circleOrientation φ := by
  let L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ψ : OpenPartialHomeomorph
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 3)) := L.toHomeomorph.toOpenPartialHomeomorph
  have h : ∀ x : S₂ × Circle,
      chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x x ∈ ψ.source :=
    fun x => Set.mem_univ _
  have hψ : ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ ψ ψ.source :=
    contMDiffOn_of_model_eq (Φ := L) (U := Set.univ) L.continuous.continuousOn
      L.contDiff.contDiffOn (Set.subset_univ _) fun x _ => rfl
  have hψ' : ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ ψ.symm ψ.target :=
    contMDiffOn_of_model_eq (Φ := L.symm) (U := Set.univ) L.symm.continuous.continuousOn
      L.symm.contDiff.contDiffOn (Set.subset_univ _) fun x _ => rfl
  have : IsManifold (𝓡 3) ∞ (ModelChange ψ (S₂ × Circle) h) :=
    ModelChange.isManifold ((𝓡 2).prod (𝓡 1)) (𝓡 3) hψ hψ' (S₂ × Circle) h
  exact ⟨ModelChange ψ (S₂ × Circle) h, inferInstance, inferInstance, inferInstance,
    ModelChange.orientation (hψ.of_le (by simp)) (hψ'.of_le (by simp))
      (oS.prod Surface.circleOrientation),
    (ModelChange.equiv ψ (S₂ × Circle) h).symm,
    ⟨(ModelChange.diffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) hψ hψ' (S₂ × Circle) h).symm, rfl⟩,
    ModelChange.preserves_equiv_symm _ _ _⟩

/-- Property, link with mapping tori. The oriented manifolds that are an oriented product of
`S` and the counterclockwise circle are the oriented mapping tori of the identity of `S`. -/
theorem exists_isProduct_circleOrientation_iff_isMappingTorus {E₂ H₂ E₃ H₃ : Type}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    {J₂ : ModelWithCorners ℝ E₂ H₂} {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H₂ S₂]
    [IsManifold J₂ ∞ S₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I₃ : ModelWithCorners ℝ E₃ H₃} {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    [IsManifold I₃ ∞ M₃] {oS : Orientation J₂ S₂} {o : Orientation I₃ M₃} :
    (∃ φ : M₃ → S₂ × Circle, o.IsProduct oS Surface.circleOrientation φ) ↔
      Manifold3.IsMappingTorus oS (Diffeomorph.refl J₂ S₂ ∞) o := by
  have h0 : Manifold3.IsMappingTorus oS (Diffeomorph.refl J₂ S₂ ∞)
      (oS.prod Surface.circleOrientation) :=
    ⟨_, Manifold3.isMappingTorusMap_prod_circle oS Surface.preserves_circleExp⟩
  rw [h0.iff_exists_diffeomorph]
  constructor
  · rintro ⟨φ, ⟨ψ, rfl⟩, hψ⟩
    exact ⟨ψ.symm, hψ.diffeomorph_symm⟩
  · rintro ⟨d, hd⟩
    exact ⟨d.symm, ⟨d.symm, rfl⟩, hd.diffeomorph_symm⟩

end Orientation

end Manifold
