/-
Stated skein algebras of diffeomorphic surfaces, and the model triangle.
-/
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Skein.TangleGluingUnique
import Canon.Lemmas.Surface.TriangleDiffeomorph
import Canon.Skein.Splitting

/-!
# The model triangle and the pull-back of stated tangles

A pair of smooth orientation-preserving maps between two oriented surfaces with boundary which
are inverse to each other, that is, an orientation-preserving diffeomorphism, gives two
embeddings of marked surfaces for the boundaries.  The image of a stated tangle under one of them
is its pull-back under the other, and the two embeddings induce inverse isomorphisms of the
stated skein algebras and of the coarser skein algebras of stated tangles.

Two smooth ideal triangles are diffeomorphic in this way, by a map matching their faces.  So all
smooth ideal triangles have the same stated skein algebra, and for an ideal triangulation with
one face, whose three sides lie on three different edges, the cut of a stated tangle into the
faces is its pull-back to the triangle: there is no wall to cross.

## Main results

* `Skein.IsMarkedEmbedding.of_inverse`: a smooth orientation-preserving map with a smooth
  orientation-preserving inverse is an embedding of marked surfaces for the boundaries.
* `Skein.StatedTangle.mapEmbedding_mapEmbedding`, `Skein.StatedTangle.mapEmbedding_fst_eq_preimage`,
  `Skein.StatedTangle.mapEmbedding_snd_eq_preimage`: the image under an embedding with an inverse
  is the pull-back under the inverse.
* `Skein.StatedSkein.exists_algEquiv_mapEmbedding`: the isomorphism of stated skein algebras.
* `Skein.exists_markedEmbedding_pair`: two smooth ideal triangles are related by a pair of inverse
  embeddings of marked surfaces that match their faces.
* `Skein.IsTriangularDecomposition.lifts_eq_singleton`: with one piece and no wall, the only lift
  of a stated tangle is its pull-back.
* `Skein.StatedSkein.exists_algHom_tprod_mapEmbedding`,
  `Skein.exists_isTriangularDecomposition_of_subsingleton`: the cut map of a triangulation with
  one face is the pull-back isomorphism, and it is a triangular decomposition.
-/

open Set Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Skein

variable {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ V₁ H₁}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H₁ S₁] [IsManifold I₁ ∞ S₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ V₂ H₂}
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H₂ S₂] [IsManifold I₂ ∞ S₂]
  {o₁ : Manifold.Orientation I₁ S₁} {o₂ : Manifold.Orientation I₂ S₂}
  {j : S₁ → S₂} {k : S₂ → S₁}

/-! ### Diffeomorphisms as embeddings of marked surfaces -/

/-- A smooth orientation-preserving map with a left inverse that is smooth and preserves
orientation sends boundary points to boundary points. -/
theorem mem_boundary_of_leftInverse (h1 : ∀ x, k (j x) = x) (hk : ContMDiff I₂ I₁ ∞ k)
    (ho' : o₂.Preserves o₁ k) {x : S₁} (hx : x ∈ I₁.boundary S₁) : j x ∈ I₂.boundary S₂ := by
  by_contra hx'
  have h3 : I₂.IsInteriorPoint (j x) := by
    rw [← ModelWithCorners.compl_interior] at hx'
    exact not_not.1 hx'
  have h4 : I₁.IsInteriorPoint (k (j x)) := isInteriorPoint_of_preserves hk ho' h3
  rw [h1] at h4
  rw [← ModelWithCorners.compl_interior] at hx
  exact hx h4

/-- **An orientation-preserving diffeomorphism is an embedding of marked surfaces.**  A smooth
orientation-preserving map between oriented surfaces with boundary which has a smooth
orientation-preserving inverse is an embedding of marked surfaces, the marked sets being the
boundaries. -/
theorem IsMarkedEmbedding.of_inverse (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hj : ContMDiff I₁ I₂ ∞ j) (hk : ContMDiff I₂ I₁ ∞ k) (ho : o₁.Preserves o₂ j)
    (ho' : o₂.Preserves o₁ k) :
    IsMarkedEmbedding o₁ o₂ (I₁.boundary S₁) (I₂.boundary S₂) j := by
  have hb : ∀ x ∈ I₁.boundary S₁, j x ∈ I₂.boundary S₂ :=
    fun x hx => mem_boundary_of_leftInverse h1 hk ho' hx
  have hb' : ∀ y ∈ I₂.boundary S₂, k y ∈ I₁.boundary S₁ :=
    fun y hy => mem_boundary_of_leftInverse h2 hj ho hy
  refine ⟨hj, LeftInverse.injective h1, ho, hb, hb, fun x hx y hy hxy => ?_⟩
  let e : S₁ ≃ₜ S₂ := ⟨⟨j, k, h1, h2⟩, hj.continuous, hk.continuous⟩
  have himg : e '' I₁.boundary S₁ = I₂.boundary S₂ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hb x hx
    · intro hz
      exact ⟨k z, hb' z hz, h2 z⟩
  have hx' := e.image_connectedComponentIn hx
  have hy' := e.image_connectedComponentIn hy
  rw [himg] at hx' hy'
  exact (image_eq_image e.injective).1 (hx'.trans (hxy.trans hy'.symm))

/-! ### Images and pull-backs of stated tangles -/

section Inverse

variable [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] {P₁ : Set S₁} {P₂ : Set S₂}
  {L : Type*}

namespace StatedTangle

/-- The image of the image of a stated tangle under two embeddings of marked surfaces, the second
a left inverse of the first, is the tangle. -/
theorem mapEmbedding_mapEmbedding (h : IsMarkedEmbedding o₁ o₂ P₁ P₂ j)
    (h' : IsMarkedEmbedding o₂ o₁ P₂ P₁ k) (h1 : ∀ x, k (j x) = x) (T : StatedTangle I₁ P₁ L) :
    (T.mapEmbedding h).mapEmbedding h' = T := by
  have key : ∀ A : Set (S₁ × ℝ),
      Prod.map k (id : ℝ → ℝ) '' (Prod.map j (id : ℝ → ℝ) '' A) = A := by
    intro A
    rw [image_image]
    have hid : (fun p : S₁ × ℝ => Prod.map k (id : ℝ → ℝ) (Prod.map j (id : ℝ → ℝ) p)) = id :=
      funext fun p => Prod.ext (h1 p.1) rfl
    rw [hid, image_id]
  exact Subtype.ext (Prod.ext (key _) (funext fun l => key _))

omit [TopologicalSpace S₁] [TopologicalSpace S₂] in
/-- The image of a set of the thickened surface under a map of the surface with an inverse is
its preimage under the inverse. -/
theorem image_prodMap_eq_preimage (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (A : Set (S₂ × ℝ)) :
    Prod.map k (id : ℝ → ℝ) '' A = Prod.map j (id : ℝ → ℝ) ⁻¹' A :=
  congrFun (image_eq_preimage_of_inverse (f := Prod.map k (id : ℝ → ℝ))
    (g := Prod.map j (id : ℝ → ℝ)) (fun p => Prod.ext (h2 p.1) rfl)
    (fun p => Prod.ext (h1 p.1) rfl)) A

/-- **The image under an embedding with an inverse is the pull-back under the inverse**: the
bands. -/
theorem mapEmbedding_fst_eq_preimage (h' : IsMarkedEmbedding o₂ o₁ P₂ P₁ k)
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) (T : StatedTangle I₂ P₂ L) :
    (T.mapEmbedding h').1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 :=
  image_prodMap_eq_preimage h1 h2 _

/-- **The image under an embedding with an inverse is the pull-back under the inverse**: the
ends with a given label. -/
theorem mapEmbedding_snd_eq_preimage (h' : IsMarkedEmbedding o₂ o₁ P₂ P₁ k)
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) (T : StatedTangle I₂ P₂ L) (l : L) :
    (T.mapEmbedding h').1.2 l = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.2 l :=
  image_prodMap_eq_preimage h1 h2 _

end StatedTangle

/-! ### Isomorphisms of skein algebras -/

namespace TangleSkein

/-- **An embedding of marked surfaces induces a homomorphism of the skein algebras of stated
tangles**, which sends the class of every stated tangle to the class of its image. -/
theorem exists_algHom_mapEmbedding (h : IsMarkedEmbedding o₁ o₂ P₁ P₂ j) (L : Type*)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ F : TangleSkein o₁ P₁ L R A →ₐ[R] TangleSkein o₂ P₂ L R A,
      ∀ T : StatedTangle I₁ P₁ L, F (mk o₁ P₁ L R A T) = mk o₂ P₂ L R A (T.mapEmbedding h) := by
  obtain ⟨F, hF⟩ := exists_linearMap_of_relations o₁ P₁ L R A
    (fun T => mk o₂ P₂ L R A (T.mapEmbedding h))
    (fun _ _ hT => mk_eq_of_isotopicB _ _ L R A (hT.mapEmbedding h))
    (fun _ _ _ hT => mk_of_isSkeinTriple _ _ L R A (hT.mapEmbedding h))
    (fun _ _ hT => mk_of_isTrivialLoopUnion _ _ L R A (hT.mapEmbedding h))
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    induction x using induction_on with
    | hmk T₁ =>
      induction y using induction_on with
      | hmk T₂ =>
        rw [mk_mul_mk, hF, hF, hF, mk_mul_mk, StatedTangle.mapEmbedding_stack]
      | hzero => simp
      | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
      | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | hzero => simp
    | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  have hone : F 1 = 1 := by
    rw [one_def, hF, StatedTangle.mapEmbedding_empty, ← one_def]
  exact ⟨AlgHom.ofLinearMap F hone hmul, hF⟩

end TangleSkein

namespace StatedSkein

/-- **A pair of inverse embeddings of surfaces with boundary induces an isomorphism of stated
skein algebras**, which sends the class of every stated tangle to the class of its image, and
whose inverse does the same for the inverse embedding. -/
theorem exists_algEquiv_mapEmbedding
    (h : IsMarkedEmbedding o₁ o₂ (I₁.boundary S₁) (I₂.boundary S₂) j)
    (h' : IsMarkedEmbedding o₂ o₁ (I₂.boundary S₂) (I₁.boundary S₁) k)
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ e : StatedSkein o₁ R r ≃ₐ[R] StatedSkein o₂ R r,
      (∀ T : StatedTangle I₁ (I₁.boundary S₁) ℤˣ,
        e (mk o₁ R r T) = mk o₂ R r (T.mapEmbedding h)) ∧
      ∀ T : StatedTangle I₂ (I₂.boundary S₂) ℤˣ,
        e.symm (mk o₂ R r T) = mk o₁ R r (T.mapEmbedding h') := by
  obtain ⟨F, hF⟩ := exists_algHom_mapEmbedding R r h
  obtain ⟨G, hG⟩ := exists_algHom_mapEmbedding R r h'
  have hGF : G.comp F = AlgHom.id R _ := algHom_ext o₁ R r fun T => by
    rw [AlgHom.comp_apply, hF, hG, StatedTangle.mapEmbedding_mapEmbedding h h' h1]
    rfl
  have hFG : F.comp G = AlgHom.id R _ := algHom_ext o₂ R r fun T => by
    rw [AlgHom.comp_apply, hG, hF, StatedTangle.mapEmbedding_mapEmbedding h' h h2]
    rfl
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, hF, hG⟩

end StatedSkein

end Inverse

/-! ### Smooth ideal triangles -/

section Triangle

variable {F₁ E₁ F₂ E₂ : Type*} {T₁ : Surface.IdealTriangulation S₁ F₁ E₁}
  {T₂ : Surface.IdealTriangulation S₂ F₂ E₂}

/-- **Two smooth ideal triangles are related by inverse embeddings of marked surfaces.**  For two
smooth ideal triangulations, each with one face whose three sides lie on three different edges,
there are two maps between the surfaces, inverse to each other, which are embeddings of marked
surfaces for the boundaries and match the two faces point by point in barycentric
coordinates. -/
theorem exists_markedEmbedding_pair [Subsingleton F₁] [Subsingleton F₂]
    (h₁ : T₁.IsSmooth I₁ o₁) (h₂ : T₂.IsSmooth I₂ o₂) (f₁ : F₁)
    (hf₁ : Injective (T₁.side f₁)) (f₂ : F₂) (hf₂ : Injective (T₂.side f₂)) :
    ∃ (j : S₁ → S₂) (k : S₂ → S₁), (∀ x, k (j x) = x) ∧ (∀ y, j (k y) = y) ∧
      IsMarkedEmbedding o₁ o₂ (I₁.boundary S₁) (I₂.boundary S₂) j ∧
      IsMarkedEmbedding o₂ o₁ (I₂.boundary S₂) (I₁.boundary S₁) k ∧
      (∀ x : Surface.idealTriangle, j (T₁.faceMap f₁ x) = T₂.faceMap f₂ x) ∧
      ∀ x : Surface.idealTriangle, k (T₂.faceMap f₂ x) = T₁.faceMap f₁ x := by
  obtain ⟨j, k, h1, h2, hs, hs', ho, ho', hc, hc'⟩ := h₁.exists_inverse_pair h₂ f₁ hf₁ f₂ hf₂
  exact ⟨j, k, h1, h2, .of_inverse h1 h2 hs hs' ho ho', .of_inverse h2 h1 hs' hs ho' ho, hc, hc'⟩

variable {τ : Surface.IdealTriangulation S₁ Unit (Fin 3)} {χ : F₂ → S₁ → S₂}

/-- **The characteristic map of a single embedded face is an embedding of marked surfaces with
an inverse.**  If a smooth ideal triangulation has one face, whose three sides lie on three
different edges, the characteristic map of this face, read on a smooth triangle, and its inverse
are embeddings of marked surfaces for the boundaries. -/
theorem exists_isMarkedEmbedding_inverse_of_isFaceMapFamily [Subsingleton F₂]
    (hχ : T₂.IsFaceMapFamily τ χ) (hτ : τ.IsSmooth I₁ o₁) (h₂ : T₂.IsSmooth I₂ o₂) (f : F₂)
    (hf : Injective (T₂.side f)) :
    ∃ k : S₂ → S₁, (∀ x, k (χ f x) = x) ∧ (∀ y, χ f (k y) = y) ∧
      IsMarkedEmbedding o₁ o₂ (I₁.boundary S₁) (I₂.boundary S₂) (χ f) ∧
      IsMarkedEmbedding o₂ o₁ (I₂.boundary S₂) (I₁.boundary S₁) k := by
  obtain ⟨k, h1, h2, hs', ho', -⟩ := hχ.exists_inverse hτ h₂ f hf
  have hs := hχ.contMDiff hτ h₂ f
  have ho := hχ.preserves hτ h₂ f
  exact ⟨k, h1, h2, .of_inverse h1 h2 hs hs' ho ho', .of_inverse h2 h1 hs' hs ho' ho⟩

end Triangle

/-! ### One face: the cut of a tangle is its pull-back -/

section OneFace

universe u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {D S : Type u} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o' : Manifold.Orientation I D} {o : Manifold.Orientation I S} {F : Type*} [Subsingleton F]
  {χ : F → D → S} {k : S → D}

/-- **With one piece and no wall, a stated tangle has one lift: its pull-back.**  Let the family
`χ` have one member `χ f`, a map with an inverse `k` which is an embedding of marked surfaces
for the boundaries, and let `χ f` send boundary points to boundary points.  Then the only lift
of a stated tangle `K` along `χ` is the family of its image under `k`, whose bands and ends are
the preimages under `χ f` of those of `K`. -/
theorem IsTriangularDecomposition.lifts_eq_singleton (f : F) (h1 : ∀ x, k (χ f x) = x)
    (h2 : ∀ y, χ f (k y) = y) (hk : IsMarkedEmbedding o o' (I.boundary S) (I.boundary D) k)
    (hχ : ∀ x ∈ I.boundary D, χ f x ∈ I.boundary S) (K : StatedSurfaceTangle I S) :
    IsTriangularDecomposition.lifts χ K = {fun _ => K.mapEmbedding hk} := by
  ext T₀
  simp only [IsTriangularDecomposition.lifts, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hB, hE, -⟩
    funext g
    obtain rfl := Subsingleton.elim f g
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [hB f, StatedTangle.mapEmbedding_fst_eq_preimage hk h1 h2]
    · rw [StatedTangle.mapEmbedding_snd_eq_preimage hk h1 h2]
      ext p
      by_cases hp : χ f p.1 ∈ I.boundary S
      · exact hE f l p hp
      · exact ⟨fun h => absurd (hχ _ ((T₀ f).fst_mem_of_mem_ends h)) hp,
          fun h => absurd (K.fst_mem_of_mem_ends h) hp⟩
  · rintro rfl
    refine ⟨fun g => ?_, fun g l p _ => ?_, fun g g' l p q hpq hh => ?_⟩
    · obtain rfl := Subsingleton.elim f g
      exact StatedTangle.mapEmbedding_fst_eq_preimage hk h1 h2 K
    · obtain rfl := Subsingleton.elim f g
      rw [StatedTangle.mapEmbedding_snd_eq_preimage hk h1 h2]
      rfl
    · obtain rfl := Subsingleton.elim f g
      obtain rfl := Subsingleton.elim f g'
      have hfst : p.1 = q.1 := by
        have := congrArg k hpq
        rwa [h1, h1] at this
      rw [Prod.ext hfst hh]

/-- **The cut map for one piece is the pull-back isomorphism.**  Let the family `χ` have one
member `χ f`, an embedding of marked surfaces for the boundaries with an inverse `k` of the same
kind.  Then there is an isomorphism of algebras from the stated skein algebra of `S` to the
tensor power, over the one-element index set, of the stated skein algebra of `D`, which sends
the class of every stated tangle to the tensor of the class of its pull-back; this is the sum
over the lifts of the tangle, of which there is one. -/
theorem StatedSkein.exists_algHom_tprod_mapEmbedding (f : F) (h1 : ∀ x, k (χ f x) = x)
    (h2 : ∀ y, χ f (k y) = y)
    (hj : IsMarkedEmbedding o' o (I.boundary D) (I.boundary S) (χ f))
    (hk : IsMarkedEmbedding o o' (I.boundary S) (I.boundary D) k) (R : Type*) [CommRing R]
    (r : Rˣ) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      Function.Bijective ρ ∧
      (∀ K : StatedSurfaceTangle I S, ρ (mk o R r K) =
        PiTensorProduct.tprod R fun _ => mk o' R r (K.mapEmbedding hk)) ∧
      ∀ K : StatedSurfaceTangle I S, ρ (mk o R r K) =
        ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
          PiTensorProduct.tprod R fun g => mk o' R r (T₀ g) := by
  obtain ⟨e, he, -⟩ := exists_algEquiv_mapEmbedding hk hj h2 h1 R r
  let L : StatedSkein o' R r ≃ₗ[R] ⨂[R] _ : F, StatedSkein o' R r :=
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : F => StatedSkein o' R r) f).symm
  have hL : ∀ x, L x = PiTensorProduct.tprod R fun _ : F => x :=
    fun x => PiTensorProduct.subsingletonEquiv_symm_apply' f x
  have hone : (L.toLinearMap ∘ₗ e.toLinearMap) 1 = 1 := by
    change L (e 1) = 1
    rw [map_one, hL]
    rfl
  have hmul : ∀ x y, (L.toLinearMap ∘ₗ e.toLinearMap) (x * y) =
      (L.toLinearMap ∘ₗ e.toLinearMap) x * (L.toLinearMap ∘ₗ e.toLinearMap) y := by
    intro x y
    change L (e (x * y)) = L (e x) * L (e y)
    rw [map_mul, hL, hL, hL, PiTensorProduct.tprod_mul_tprod]
    rfl
  have hρ : ∀ K : StatedSurfaceTangle I S,
      AlgHom.ofLinearMap (L.toLinearMap ∘ₗ e.toLinearMap) hone hmul (mk o R r K) =
        PiTensorProduct.tprod R fun _ => mk o' R r (K.mapEmbedding hk) := by
    intro K
    change L (e (mk o R r K)) = _
    rw [he, hL]
  refine ⟨AlgHom.ofLinearMap (L.toLinearMap ∘ₗ e.toLinearMap) hone hmul, ?_, hρ, fun K => ?_⟩
  · exact L.bijective.comp e.bijective
  · rw [hρ, IsTriangularDecomposition.lifts_eq_singleton f h1 h2 hk
      (fun x hx => hj.boundary x hx) K, finsum_mem_singleton]

end OneFace

/-! ### The triangular decomposition of a triangle -/

section TriangularDecomposition

universe u

variable {D S : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Subsingleton F]
  {Δ : Surface.IdealTriangulation S F E} {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- **The triangular decomposition of a triangle is the pull-back isomorphism.**  Let `Δ` be a
smooth ideal triangulation with one face, whose three sides lie on three different edges, and
let the face be read on a smooth triangle `τ` through its characteristic map `χ f`.  Then there
is a triangular decomposition `ρ` for `Δ` (`Skein.IsTriangularDecomposition`); it is an
isomorphism of algebras, and it sends the class of every stated tangle `K` to the tensor of the
class of the stated tangle of the triangle whose bands and ends are the preimages under `χ f` of
those of `K`.  No tangle has to be moved: there is no wall. -/
theorem exists_isTriangularDecomposition_of_subsingleton (hΔ : Δ.IsSmooth (𝓡∂ 2) o)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (f : F) (hf : Injective (Δ.side f)) {χ : F → D → S}
    (hχ : Δ.IsFaceMapFamily τ χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsTriangularDecomposition Δ τ ρ ∧ Function.Bijective ρ ∧
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₀ : StatedSurfaceTangle (𝓡∂ 2) D),
        K₀.1.1 = Prod.map (χ f) (id : ℝ → ℝ) ⁻¹' K.1.1 →
        (∀ l, K₀.1.2 l = Prod.map (χ f) (id : ℝ → ℝ) ⁻¹' K.1.2 l) →
        ρ (StatedSkein.mk o R r K) = PiTensorProduct.tprod R fun _ => StatedSkein.mk o' R r K₀ := by
  obtain ⟨k, h1, h2, hj, hk⟩ := exists_isMarkedEmbedding_inverse_of_isFaceMapFamily hχ hτ hΔ f hf
  obtain ⟨ρ, hbij, hρ, hsum⟩ := StatedSkein.exists_algHom_tprod_mapEmbedding f h1 h2 hj hk R r
  refine ⟨ρ, ⟨hΔ, hτ, χ, hχ, ⟨hχ.isQuotientMap, fun _ _ _ _ h => hχ.eq_or_mem_boundary h⟩,
    fun K _ => hsum K⟩, hbij, fun K K₀ hB hE => ?_⟩
  have hK₀ : K₀ = K.mapEmbedding hk := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [hB, StatedTangle.mapEmbedding_fst_eq_preimage hk h1 h2]
    · rw [hE, StatedTangle.mapEmbedding_snd_eq_preimage hk h1 h2]
  rw [hρ, hK₀]

end TriangularDecomposition

end Skein
