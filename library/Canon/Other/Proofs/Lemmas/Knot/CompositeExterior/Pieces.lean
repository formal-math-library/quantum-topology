import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.JSJTransport
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifert
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeEnd
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.JSJAssembly
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The pieces of a composite exterior

In a model of a composite exterior the boundary tori of the copies cut the open exterior into the
copies of the open exteriors and the product of the planar body with the circle.

## Main definitions

* `Canon.CompositeExterior.Model.innerPiece`, `Canon.CompositeExterior.Model.innerFibre`: the
  copies and the product in the open exterior.

## Main results

* `Canon.CompositeExterior.Model.isIncompressibleTorus`
* `Canon.CompositeExterior.Model.isSeifertFibred_range_innerFibre`
* `Canon.CompositeExterior.Model.hasHyperbolicVolume_part`
-/

noncomputable section

open Function Set Topology Metric Filter

namespace Canon

theorem manifoldInterior_sphereThree : manifoldInterior 3 SphereThree = univ :=
  manifoldInterior_eq_univ_of_chartedSpace

/-- The open exterior of a tube in the three-sphere is the complement of its core. -/
theorem IsTube.nonempty_homeomorph_compl_range_torus {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) :
    Nonempty (↥(tubeCore τ)ᶜ ≃ₜ ↥(range hτ.exteriorTorusMap)ᶜ) := by
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_manifoldInterior manifoldInterior_sphereThree
  refine ⟨φ.trans (Homeomorph.setCongr ?_)⟩
  rw [← compl_compl (manifoldInterior 3 _)]
  exact congrArg compl (hτ.manifoldBoundary_knotExterior manifoldInterior_sphereThree)

/-- The complement of the core of a tube in the three-sphere is a manifold without boundary. -/
theorem IsTube.manifoldInterior_compl_tubeCore {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    manifoldInterior 3 ↥(tubeCore τ)ᶜ = univ := by
  have h : IsOpen (tubeCore τ)ᶜ :=
    ((isCompact_range (by unfold SolidTorus.core; fun_prop :
      Continuous SolidTorus.core)).image hτ.isEmbedding.continuous).isClosed.isOpen_compl
      |> fun h => (congrArg (fun s : Set SphereThree => IsOpen sᶜ) (range_comp τ _).symm).mp h
  exact manifoldInterior_eq_univ_of_chartedSpace (M := (⟨_, h⟩ : TopologicalSpace.Opens _))

/-- The open exterior of a tube in the three-sphere is a manifold without boundary. -/
theorem IsTube.manifoldInterior_compl_range_torus {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    manifoldInterior 3 ↥(range hτ.exteriorTorusMap)ᶜ = univ := by
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_compl_range_torus
  rw [← image_manifoldInterior φ, hτ.manifoldInterior_compl_tubeCore, image_univ,
    φ.surjective.range_eq]

/-- An injective map of a torus times an open interval to a three-manifold is an open
embedding. -/
theorem isOpenEmbedding_of_injective_torusInterval {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) {Φ : Torus × Ioo (-1 : ℝ) 1 → M}
    (hΦ : Continuous Φ) (hinj : Injective Φ) : IsOpenEmbedding Φ := by
  let h₁ : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun t => ⟨2 + t, mem_Ioi.2 (by linarith [t.2.1])⟩
  have h₁o : IsOpenEmbedding h₁ := IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
    ((Homeomorph.addLeft (2 : ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  let h₂ : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun w => ⟨w, w.2⟩
      invFun := fun w => ⟨w, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have h₃ : IsOpenEmbedding fun x : Circle × Ioo (-1 : ℝ) 1 =>
      (((homeomorphUnitSphereProd ℂ).symm (h₂ x.1, h₁ x.2) : ({0}ᶜ : Set ℂ)) : ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
        (h₂.isOpenEmbedding.prodMap h₁o))
  obtain ⟨f₀, hf₀⟩ := exists_isOpenEmbedding_circle_prod_complex
  have hf := hf₀.comp ((IsOpenEmbedding.id.prodMap h₃).comp
    (Homeomorph.prodAssoc Circle Circle (Ioo (-1 : ℝ) 1)).isOpenEmbedding)
  set f := f₀ ∘ _ with hfdef
  refine .of_continuous_injective_isOpenMap hΦ hinj fun W hW => ?_
  let y₀ : M := Φ ((1, 1), ⟨0, by norm_num⟩)
  have hg : ∀ x, Function.extend f Φ (fun _ => y₀) (f x) = Φ x :=
    fun x => hf.injective.extend_apply _ _ x
  have h := (isOpen_image_and_subset_manifoldInterior hM (hf.isOpenMap W hW)
    (f := Function.extend f Φ fun _ => y₀) ?_ ?_).1
  · rwa [← image_comp, show Function.extend f Φ (fun _ => y₀) ∘ f = Φ from funext hg] at h
  · rintro _ ⟨x, -, rfl⟩
    refine ContinuousAt.continuousWithinAt (hf.continuousAt_iff.1 ?_)
    rw [show Function.extend f Φ (fun _ => y₀) ∘ f = Φ from funext hg]
    exact hΦ.continuousAt
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    rw [hg, hg] at h
    rw [hinj h]

namespace CompositeExterior.Model

variable {τ : SolidTorus → SphereThree} {hτ : IsTube τ} {ι : Type}
  {σ : ι → SolidTorus → SphereThree} {hσ : ∀ i, IsTube (σ i)} (𝔐 : Model hτ σ hσ)

/-- A point of the product lies on the boundary torus exactly over the boundary circle. -/
theorem fibre_mem_range_torus_iff (p : ↥𝔐.pattern.domain × Circle) :
    𝔐.fibre p ∈ range hτ.exteriorTorusMap ↔ (p.1 : ℂ) ∈ sphere (0 : ℂ) 1 := by
  constructor
  · rintro ⟨⟨z, w⟩, h⟩
    rw [← 𝔐.fibre_coe] at h
    rw [← congrArg (fun q => (q.1 : ℂ)) (𝔐.fibre_injective h)]
    exact z.2
  · intro h
    exact ⟨(⟨p.1, h⟩, p.2), (𝔐.fibre_coe _ _).symm.trans
      (congrArg 𝔐.fibre (Prod.ext (Subtype.ext rfl) rfl))⟩

/-- A point of the product lies in a copy exactly over its circle. -/
theorem fibre_mem_range_piece_iff (p : ↥𝔐.pattern.domain × Circle) (i : ι) :
    𝔐.fibre p ∈ range (𝔐.piece i) ↔ (p.1 : ℂ) ∈ range (𝔐.pattern.circle i) := by
  refine ⟨fun ⟨x, h⟩ => 𝔐.mem_circle_of_fibre_eq p i x h.symm, fun ⟨z, hz⟩ => ?_⟩
  exact ⟨_, (𝔐.fibre_circle i z p.2).symm.trans
    (congrArg 𝔐.fibre (Prod.ext (Subtype.ext hz) rfl))⟩

/-- The copies miss the boundary torus. -/
theorem piece_notMem_range_torus (i : ι) (x : knotExterior (σ i)) :
    𝔐.piece i x ∉ range hτ.exteriorTorusMap := by
  rintro ⟨⟨z, w⟩, h⟩
  rw [← 𝔐.fibre_coe] at h
  obtain ⟨u, hu⟩ := 𝔐.mem_circle_of_fibre_eq _ _ _ h
  exact 𝔐.pattern.circle_notMem_sphere i u (hu ▸ z.2)

/-- A point of a copy lies in the product exactly on its boundary torus. -/
theorem piece_mem_range_fibre_iff (i : ι) (x : knotExterior (σ i)) :
    𝔐.piece i x ∈ range 𝔐.fibre ↔ x ∈ range (hσ i).exteriorTorusMap := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨z, hz⟩ := 𝔐.mem_circle_of_fibre_eq _ _ _ h
    refine ⟨𝔐.coord i (z, p.2), 𝔐.piece_injective i ?_⟩
    rw [← 𝔐.fibre_circle, ← h]
    exact congrArg 𝔐.fibre (Prod.ext (Subtype.ext hz) rfl)
  · rintro ⟨q, rfl⟩
    exact ⟨_, (𝔐.fibre_circle i ((𝔐.coord i).symm q).1 ((𝔐.coord i).symm q).2).trans
      (by rw [Prod.mk.eta, Homeomorph.apply_symm_apply])⟩

/-- A copy of an exterior in the open exterior. -/
def innerPiece (i : ι) : C(knotExterior (σ i), ↥(range hτ.exteriorTorusMap)ᶜ) :=
  ⟨fun x => ⟨𝔐.piece i x, 𝔐.piece_notMem_range_torus i x⟩,
    (𝔐.piece i).continuous.subtype_mk _⟩

/-- The product of the planar body with the circle in the open exterior. -/
def innerFibre : C(↥𝔐.pattern.body × Circle, ↥(range hτ.exteriorTorusMap)ᶜ) :=
  ⟨fun p => ⟨𝔐.fibre (⟨p.1, 𝔐.pattern.body_subset_domain p.1.2⟩, p.2), fun h => by
      have := mem_ball_zero_iff.1 p.1.2.1
      rw [mem_sphere_zero_iff_norm.1 ((𝔐.fibre_mem_range_torus_iff _).1 h)] at this
      exact lt_irrefl _ this⟩, by fun_prop⟩

theorem innerPiece_injective (i : ι) : Injective (𝔐.innerPiece i) := fun _ _ h =>
  𝔐.piece_injective i (congrArg Subtype.val h)

theorem disjoint_range_innerPiece :
    Pairwise fun i j => Disjoint (range (𝔐.innerPiece i)) (range (𝔐.innerPiece j)) :=
  fun _ _ h => disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => disjoint_left.1 (𝔐.disjoint_piece h)
    (mem_range_self x) ⟨y, congrArg Subtype.val (hy.trans hx.symm)⟩

theorem isClosedEmbedding_innerPiece (i : ι) : IsClosedEmbedding (𝔐.innerPiece i) :=
  have := (hσ i).compactSpace_knotExterior
  (𝔐.innerPiece i).continuous.isClosedEmbedding (𝔐.innerPiece_injective i)

theorem innerPiece_mem_range_innerFibre (i : ι) (x : knotExterior (σ i)) :
    𝔐.innerPiece i x ∉ range 𝔐.innerFibre := by
  rintro ⟨p, h⟩
  obtain ⟨z, hz⟩ := 𝔐.mem_circle_of_fibre_eq _ _ _ (congrArg Subtype.val h)
  exact 𝔐.pattern.circle_notMem_body i z (hz ▸ p.1.2)

/-- A point of the open exterior is in the product over the body or in a copy. -/
theorem mem_range_innerFibre_or (y : ↥(range hτ.exteriorTorusMap)ᶜ) :
    y ∈ range 𝔐.innerFibre ∨ ∃ i, y ∈ range (𝔐.innerPiece i) := by
  rcases 𝔐.exists_eq y with ⟨⟨⟨z, hz⟩, w⟩, h⟩ | ⟨i, x, h⟩
  · rcases hz with hz' | hz' | hz'
    · exact absurd (h ▸ (𝔐.fibre_mem_range_torus_iff _).2 hz') y.2
    · exact Or.inl ⟨(⟨z, hz'⟩, w), Subtype.ext h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
      obtain ⟨x, hx⟩ := (𝔐.fibre_mem_range_piece_iff
        (⟨z, Or.inr (Or.inr hz')⟩, w) i).2 hi
      exact Or.inr ⟨i, x, Subtype.ext (hx.trans h)⟩
  · exact Or.inr ⟨i, x, Subtype.ext h⟩

/-- The torus along which a copy is attached. -/
def torus (i : ι) : Set ↥(range hτ.exteriorTorusMap)ᶜ :=
  range ((𝔐.innerPiece i).comp (hσ i).exteriorTorusMap)

/-- The open copy of an exterior. -/
def part (i : ι) : Set ↥(range hτ.exteriorTorusMap)ᶜ :=
  𝔐.innerPiece i '' (range (hσ i).exteriorTorusMap)ᶜ

theorem torus_union_part (i : ι) : 𝔐.torus i ∪ 𝔐.part i = range (𝔐.innerPiece i) := by
  rw [torus, part, ContinuousMap.coe_comp, range_comp, ← image_union, union_compl_self, image_univ]

theorem torus_subset_range (i : ι) : 𝔐.torus i ⊆ range (𝔐.innerPiece i) := by
  rintro _ ⟨q, rfl⟩
  exact mem_range_self _

theorem part_subset_range (i : ι) : 𝔐.part i ⊆ range (𝔐.innerPiece i) := image_subset_range _ _

theorem disjoint_torus_part (i : ι) : Disjoint (𝔐.torus i) (𝔐.part i) := by
  rw [torus, part, ContinuousMap.coe_comp, range_comp]
  exact (disjoint_image_iff (𝔐.innerPiece_injective i)).2 disjoint_compl_right

theorem disjoint_innerFibre_range (i : ι) :
    Disjoint (range 𝔐.innerFibre) (range (𝔐.innerPiece i)) :=
  disjoint_left.2 fun _ hy ⟨x, hx⟩ => 𝔐.innerPiece_mem_range_innerFibre i x (hx ▸ hy)

theorem innerFibre_union_iUnion_part :
    range 𝔐.innerFibre ∪ ⋃ i, 𝔐.part i = (⋃ i, 𝔐.torus i)ᶜ := by
  ext y
  simp only [mem_union, mem_iUnion, mem_compl_iff, not_exists]
  constructor
  · rintro (h | ⟨j, hj⟩) i hi
    · exact disjoint_left.1 (𝔐.disjoint_innerFibre_range i) h (𝔐.torus_subset_range i hi)
    · rcases eq_or_ne i j with rfl | hij
      · exact disjoint_left.1 (𝔐.disjoint_torus_part i) hi hj
      · exact disjoint_left.1 (𝔐.disjoint_range_innerPiece hij) (𝔐.torus_subset_range i hi)
          (𝔐.part_subset_range j hj)
  · intro h
    refine (𝔐.mem_range_innerFibre_or y).imp_right fun ⟨i, hi⟩ => ?_
    rw [← 𝔐.torus_union_part] at hi
    exact ⟨i, hi.resolve_left (h i)⟩

/-- Leaving out all copies but one leaves an open set. -/
theorem isOpen_innerFibre_union_torus_union_part [Finite ι] (i : ι) :
    IsOpen (range 𝔐.innerFibre ∪ 𝔐.torus i ∪ 𝔐.part i) := by
  rw [union_assoc, 𝔐.torus_union_part]
  have h : range 𝔐.innerFibre ∪ range (𝔐.innerPiece i) =
      (⋃ j ∈ ({i}ᶜ : Set ι), range (𝔐.innerPiece j))ᶜ := by
    ext y
    simp only [mem_union, mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists]
    constructor
    · rintro (h | h) j hji hj
      · exact disjoint_left.1 (𝔐.disjoint_innerFibre_range j) h hj
      · exact disjoint_left.1 (𝔐.disjoint_range_innerPiece hji) hj h
    · intro h
      refine (𝔐.mem_range_innerFibre_or y).imp_right fun ⟨j, hj⟩ => ?_
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd hj (h j hji)
  rw [h]
  exact ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (𝔐.isClosedEmbedding_innerPiece j).isClosed_range).isOpen_compl

theorem isOpen_range_innerFibre [Finite ι] : IsOpen (range 𝔐.innerFibre) := by
  have h : range 𝔐.innerFibre = (⋃ i, range (𝔐.innerPiece i))ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_iUnion]
    exact ⟨fun hy ⟨i, hi⟩ => disjoint_left.1 (𝔐.disjoint_innerFibre_range i) hy hi,
      fun hy => (𝔐.mem_range_innerFibre_or y).resolve_right hy⟩
  rw [h]
  exact (isClosed_iUnion_of_finite fun i =>
    (𝔐.isClosedEmbedding_innerPiece i).isClosed_range).isOpen_compl

theorem isOpen_part [Finite ι] (i : ι) : IsOpen (𝔐.part i) := by
  have := isCompact_iff_compactSpace.1 𝔐.pattern.isCompact_domain
  have h : 𝔐.part i = (Subtype.val ⁻¹' range 𝔐.fibre ∪
      ⋃ j ∈ ({i}ᶜ : Set ι), range (𝔐.innerPiece j))ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_union, mem_preimage, mem_iUnion, mem_singleton_iff, not_or,
      not_exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => hx ((𝔐.piece_mem_range_fibre_iff i x).1 h),
        fun j hji hj => disjoint_left.1 (𝔐.disjoint_range_innerPiece hji) hj (mem_range_self x)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, x, rfl⟩ := (𝔐.mem_range_innerFibre_or y).resolve_left
        fun ⟨p, hp⟩ => h1 ⟨_, congrArg Subtype.val hp⟩
      obtain rfl : j = i := by
        by_contra hji
        exact h2 j hji (mem_range_self x)
      exact ⟨x, fun hx => h1 ((𝔐.piece_mem_range_fibre_iff j x).2 hx), rfl⟩
  rw [h]
  exact (((isCompact_range 𝔐.fibre.continuous).isClosed.preimage continuous_subtype_val).union
    ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (𝔐.isClosedEmbedding_innerPiece j).isClosed_range)).isOpen_compl

/-- An open copy is homeomorphic to the complement of the core it copies. -/
theorem nonempty_homeomorph_part (i : ι) :
    Nonempty (↥(tubeCore (σ i))ᶜ ≃ₜ ↥(𝔐.part i)) := by
  obtain ⟨φ⟩ := (hσ i).nonempty_homeomorph_compl_range_torus
  exact ⟨φ.trans ((𝔐.isClosedEmbedding_innerPiece i).isEmbedding.homeomorphImage _)⟩

theorem hasHyperbolicVolume_part (i : ι) {v : ℝ}
    (hv : HasHyperbolicVolume ↥(tubeCore (σ i))ᶜ v) :
    HasHyperbolicVolume (manifoldInterior 3 ↥(𝔐.part i)) v := by
  obtain ⟨φ⟩ := 𝔐.nonempty_homeomorph_part i
  exact hv.congr (((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr
    (hσ i).manifoldInterior_compl_tubeCore.symm)).trans (manifoldInteriorHomeomorph 3 φ))

theorem isConnected_part (i : ι) {v : ℝ} (hv : HasHyperbolicVolume ↥(tubeCore (σ i))ᶜ v) :
    IsConnected (𝔐.part i) := by
  obtain ⟨φ⟩ := 𝔐.nonempty_homeomorph_part i
  obtain ⟨Γ, hΓ⟩ := hv.isHyperbolicThreeManifold
  have := hΓ.connectedSpace
  exact isConnected_iff_connectedSpace.2 (φ.surjective.connectedSpace φ.continuous)

theorem not_isSeifertFibred_part (i : ι) {v : ℝ} (hv : HasHyperbolicVolume ↥(tubeCore (σ i))ᶜ v) :
    ¬IsSeifertFibred ↥(𝔐.part i) := fun h => by
  obtain ⟨φ⟩ := 𝔐.nonempty_homeomorph_part i
  exact hv.not_isSeifertFibred (h.of_homeomorph φ.symm)

theorem isConnected_range_innerFibre : IsConnected (range 𝔐.innerFibre) := by
  have : ConnectedSpace ↥𝔐.pattern.body :=
    isConnected_iff_connectedSpace.1 𝔐.pattern.isPathConnected.isConnected
  exact isConnected_range 𝔐.innerFibre.continuous

theorem isEmbedding_innerFibre : IsEmbedding 𝔐.innerFibre := by
  have := isCompact_iff_compactSpace.1 𝔐.pattern.isCompact_domain
  refine IsEmbedding.of_comp 𝔐.innerFibre.continuous continuous_subtype_val
    ((𝔐.fibre.continuous.isClosedEmbedding 𝔐.fibre_injective).isEmbedding.comp
      (IsEmbedding.prodMap (.inclusion 𝔐.pattern.body_subset_domain) .id))

/-- The product part is Seifert fibred. -/
theorem isSeifertFibred_range_innerFibre [Finite ι] :
    IsSeifertFibred ↥(range 𝔐.innerFibre) := by
  let g : ↥𝔐.pattern.body × Circle → Circle × ℂ := fun p => (p.2, p.1)
  have hg : IsOpenEmbedding g :=
    (IsOpenEmbedding.id.prodMap 𝔐.pattern.isOpen_body.isOpenEmbedding_subtypeVal).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding
  obtain ⟨f, hf⟩ := exists_isOpenEmbedding_circle_prod_complex
  have hfib := SeifertEuclidean.isSeifertFibration_preimage
    (eq_univ_of_forall fun x => ⟨hf.toOpenPartialHomeomorph f, mem_univ x⟩)
    isSeifertFibration_circleProdFibers
    hg fun C hC ⟨y, hy, p, hp⟩ z hz => by
      obtain ⟨c, rfl⟩ := hC
      exact ⟨(p.1, z.1), Prod.ext rfl ((congrArg Prod.snd hp).trans (hy.trans hz.symm))⟩
  exact IsSeifertFibred.of_homeomorph
    ⟨isOrientableManifold_of_isOpenEmbedding (hf.comp hg), _, hfib⟩
    𝔐.isEmbedding_innerFibre.toHomeomorph

theorem collar_mem_domain (i : ι) (x : Circle × unitInterval) :
    𝔐.pattern.collar i x ∈ 𝔐.pattern.domain := by
  obtain ⟨z, t⟩ := x
  rcases eq_or_ne t 0 with rfl | h
  · exact 𝔐.pattern.circle_mem_domain i z
  · exact 𝔐.pattern.body_subset_domain (𝔐.pattern.collar_mem i z t h)

/-- A collar of a circle of the pattern in the domain. -/
def collarDomain (i : ι) : C(Circle × unitInterval, ↥𝔐.pattern.domain) :=
  ⟨fun x => ⟨𝔐.pattern.collar i x, 𝔐.collar_mem_domain i x⟩,
    (𝔐.pattern.collar i).continuous.subtype_mk _⟩

theorem torus_subset_closure (i : ι) :
    𝔐.torus i ⊆ closure (range 𝔐.innerFibre) ∩ closure (𝔐.part i) := by
  rintro _ ⟨q, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨z, w⟩, rfl⟩ := (𝔐.coord i).surjective q
    let α : C(unitInterval, knotExterior τ) := 𝔐.fibre.comp ⟨fun t => (𝔐.collarDomain i (z, t), w),
      by fun_prop⟩
    have hα : ∀ t, α t ∈ (range hτ.exteriorTorusMap)ᶜ := fun t h => by
      have h' := (𝔐.fibre_mem_range_torus_iff _).1 h
      rcases eq_or_ne t 0 with rfl | ht
      · exact 𝔐.pattern.circle_notMem_sphere i z h'
      · have := mem_ball_zero_iff.1 (𝔐.pattern.collar_mem i z t ht).1
        rw [show ‖𝔐.pattern.collar i (z, t)‖ = 1 from mem_sphere_zero_iff_norm.1 h'] at this
        exact lt_irrefl _ this
    let β : C(unitInterval, ↥(range hτ.exteriorTorusMap)ᶜ) := ⟨fun t => ⟨α t, hα t⟩, by fun_prop⟩
    have h0 : (0 : unitInterval) ∈ closure ({0}ᶜ : Set unitInterval) := by
      have h01 : (0 : unitInterval) ∈ closure (Ioi 0) := by
        rw [closure_Ioi' ⟨1, zero_lt_one⟩]
        exact self_mem_Ici
      exact closure_mono (fun t ht => ne_of_gt ht) h01
    have := image_closure_subset_closure_image β.continuous (mem_image_of_mem β h0)
    have hβ : (𝔐.innerPiece i).comp (hσ i).exteriorTorusMap (𝔐.coord i (z, w)) = β 0 :=
      Subtype.ext (𝔐.fibre_circle i z w).symm
    refine closure_mono ?_ (mem_of_eq_of_mem hβ this)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(⟨_, 𝔐.pattern.collar_mem i z t ht⟩, w), Subtype.ext rfl⟩
  · obtain ⟨c, s, hc, hc0, -, -, -, -⟩ := (hσ i).exists_collar
    let α : C(Ici (0 : ℝ), ↥(range hτ.exteriorTorusMap)ᶜ) :=
      (𝔐.innerPiece i).comp (c.comp ⟨fun t => (q, t), by fun_prop⟩)
    have h0 : (⟨0, self_mem_Ici⟩ : Ici (0 : ℝ)) ∈ closure ({⟨0, self_mem_Ici⟩}ᶜ : Set _) := by
      rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
      have : (Subtype.val '' ({⟨0, self_mem_Ici⟩}ᶜ : Set (Ici (0 : ℝ)))) = Ioi 0 := by
        ext x
        exact ⟨fun ⟨t, ht, e⟩ => e ▸ lt_of_le_of_ne t.2 fun h => ht (Subtype.ext h.symm),
          fun hx => ⟨⟨x, mem_Ici.2 (mem_Ioi.1 hx).le⟩, fun h => (mem_Ioi.1 hx).ne' (congrArg Subtype.val h), rfl⟩⟩
      rw [mem_preimage, this, closure_Ioi]
      exact self_mem_Ici
    have := image_closure_subset_closure_image α.continuous (mem_image_of_mem α h0)
    refine closure_mono ?_ (mem_of_eq_of_mem
      (congrArg (𝔐.innerPiece i) (hc0 q)).symm this)
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨_, fun ⟨q', hq'⟩ => ht ?_, rfl⟩
    rw [← hc0] at hq'
    exact (congrArg Prod.snd (hc.injective hq')).symm

/-- The tori are two-sided. -/
theorem isTwoSided_torus (i : ι) : IsTwoSided (𝔐.torus i) := by
  obtain ⟨c, s, hc, hc0, -, -, -, -⟩ := (hσ i).exists_collar
  let g := (𝔐.innerPiece i).comp (hσ i).exteriorTorusMap
  have hge : IsEmbedding g :=
    ((𝔐.isClosedEmbedding_innerPiece i).comp
      ((hσ i).exteriorTorusMap.continuous.isClosedEmbedding
        (hσ i).injective_exteriorTorusMap)).isEmbedding
  let out : C(Torus × ℝ, knotExterior τ) :=
    ⟨fun x => 𝔐.fibre (𝔐.collarDomain i (x.1.1, projIcc 0 1 zero_le_one x.2), x.1.2),
      by fun_prop⟩
  let inn : C(Torus × ℝ, knotExterior τ) :=
    ⟨fun x => 𝔐.piece i (c (𝔐.coord i x.1, projIci 0 (-x.2))), (𝔐.piece i).continuous.comp
      (c.continuous.comp (((𝔐.coord i).continuous.comp continuous_fst).prodMk
        ((continuous_const.max continuous_snd.neg).subtype_mk _)))⟩
  let Φ : C(Torus × ℝ, knotExterior τ) :=
    ⟨fun x => if 0 ≤ x.2 then out x else inn x, by
      refine continuous_if_le continuous_const continuous_snd out.continuous.continuousOn
        inn.continuous.continuousOn fun x hx => ?_
      simp only [out, inn, ContinuousMap.coe_mk, ← hx, neg_zero]
      rw [projIcc_left, projIci_self, hc0]
      exact 𝔐.fibre_circle i x.1.1 x.1.2⟩
  have hpos : ∀ x : Torus × ℝ, 0 ≤ x.2 → Φ x = out x := fun x h => if_pos h
  have hneg : ∀ x : Torus × ℝ, x.2 ≤ 0 → Φ x = inn x := fun x h => by
    rcases h.eq_or_lt with h | h
    · show (if 0 ≤ x.2 then out x else inn x) = inn x
      rw [if_pos h.ge]
      simp only [out, inn, ContinuousMap.coe_mk, h, neg_zero]
      rw [projIcc_left, projIci_self, hc0]
      exact 𝔐.fibre_circle i x.1.1 x.1.2
    · exact if_neg (not_le.2 h)
  have hoff : ∀ x, x.2 ≤ 1 → Φ x ∈ (range hτ.exteriorTorusMap)ᶜ := fun x hx1 h => by
    rcases le_total x.2 0 with h0 | h0
    · rw [hneg x h0] at h
      exact 𝔐.piece_notMem_range_torus i _ h
    · rw [hpos x h0] at h
      have h' := (𝔐.fibre_mem_range_torus_iff _).1 h
      rcases eq_or_ne (projIcc (0 : ℝ) 1 zero_le_one x.2) 0 with ht | ht
      · simp only [collarDomain, ContinuousMap.coe_mk, ht] at h'
        exact 𝔐.pattern.circle_notMem_sphere i _ h'
      · have := mem_ball_zero_iff.1 (𝔐.pattern.collar_mem i x.1.1 _ ht).1
        rw [show ‖𝔐.pattern.collar i (x.1.1, projIcc 0 1 zero_le_one x.2)‖ = 1
          from mem_sphere_zero_iff_norm.1 h'] at this
        exact lt_irrefl _ this
  -- the two halves meet only in the middle
  have hmix : ∀ x y : Torus × ℝ, 0 ≤ x.2 → x.2 ≤ 1 → y.2 ≤ 0 → out x = inn y →
      x.2 = 0 := fun x y hx0 hx1 hy h => by
    obtain ⟨z, hz⟩ := 𝔐.mem_circle_of_fibre_eq _ _ _ h
    by_contra hne
    have ht : projIcc (0 : ℝ) 1 zero_le_one x.2 ≠ 0 := fun e => hne <| by
      simpa [projIcc_of_mem _ ⟨hx0, hx1⟩] using congrArg Subtype.val e
    exact 𝔐.pattern.circle_notMem_body i z (hz ▸ 𝔐.pattern.collar_mem i x.1.1 _ ht)
  have houtinj : ∀ x y : Torus × ℝ, x.2 ∈ Icc (0 : ℝ) 1 → y.2 ∈ Icc (0 : ℝ) 1 →
      out x = out y → x = y := fun x y hx hy h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (𝔐.fibre_injective h)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (𝔐.pattern.collar_injective i (congrArg Subtype.val h1))
    simp only [projIcc_of_mem _ hx, projIcc_of_mem _ hy] at h4
    exact Prod.ext (Prod.ext h3 h2) (congrArg Subtype.val h4)
  have hinninj : ∀ x y : Torus × ℝ, x.2 ≤ 0 → y.2 ≤ 0 → inn x = inn y → x = y :=
    fun x y hx hy h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (𝔐.piece_injective i h))
    refine Prod.ext ((𝔐.coord i).injective h1) ?_
    have := congrArg Subtype.val h2
    simp only [coe_projIci, max_eq_right (neg_nonneg.2 hx), max_eq_right (neg_nonneg.2 hy)] at this
    linarith
  have hinj : ∀ x y : Torus × ℝ, x.2 ≤ 1 → y.2 ≤ 1 → Φ x = Φ y → x = y := by
    intro x y hx1 hy1 h
    rcases le_total x.2 0 with hx | hx <;> rcases le_total y.2 0 with hy | hy
    · exact hinninj x y hx hy (by rwa [hneg x hx, hneg y hy] at h)
    · have hy0 := hmix y x hy hy1 hx (by rwa [hneg x hx, hpos y hy, eq_comm] at h)
      exact hinninj x y hx hy0.le (by rwa [hneg x hx, hneg y hy0.le] at h)
    · have hx0 := hmix x y hx hx1 hy (by rwa [hpos x hx, hneg y hy] at h)
      exact hinninj x y hx0.le hy (by rwa [hneg x hx0.le, hneg y hy] at h)
    · exact houtinj x y ⟨hx, hx1⟩ ⟨hy, hy1⟩ (by rwa [hpos x hx, hpos y hy] at h)
  let Φ' : Torus × Ioo (-1 : ℝ) 1 → ↥(range hτ.exteriorTorusMap)ᶜ := fun x =>
    ⟨Φ (x.1, x.2), hoff _ x.2.2.2.le⟩
  have hΦc : Continuous Φ' :=
    (Φ.continuous.comp (by fun_prop : Continuous fun x : Torus × Ioo (-1 : ℝ) 1 =>
      (x.1, (x.2 : ℝ)))).subtype_mk _
  have hM : IsTopologicalManifoldWithBoundary 3 ↥(range hτ.exteriorTorusMap)ᶜ :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hτ.manifoldInterior_compl_range_torus
  have hopen := isOpenEmbedding_of_injective_torusInterval hM hΦc fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj (x.1, x.2) (y.1, y.2) x.2.2.2.le y.2.2.2.le
      (congrArg Subtype.val h))
    exact Prod.ext h1 (Subtype.ext h2)
  let e : ↥(𝔐.torus i) ≃ₜ Torus := hge.toHomeomorph.symm
  refine ⟨_, hopen.comp
    ((e.trans (𝔐.coord i).symm).isOpenEmbedding.prodMap .id), fun x => Subtype.ext ?_⟩
  have hx : g (e x) = (x : ↥(range hτ.exteriorTorusMap)ᶜ) :=
    congrArg Subtype.val (hge.toHomeomorph.apply_symm_apply x)
  show Φ ((𝔐.coord i).symm (e x), (0 : ℝ)) = _
  rw [hneg _ le_rfl, ← hx]
  simp only [inn, ContinuousMap.coe_mk, neg_zero, projIci_self, hc0,
    Homeomorph.apply_symm_apply]
  rfl

/-- The tori are incompressible. -/
theorem isIncompressibleTorus (i : ι) {v : ℝ} (hv : HasHyperbolicVolume ↥(tubeCore (σ i))ᶜ v) :
    IsIncompressibleTorus (𝔐.torus i) := by
  let g := (𝔐.innerPiece i).comp (hσ i).exteriorTorusMap
  have hge : IsEmbedding g :=
    ((𝔐.isClosedEmbedding_innerPiece i).comp
      ((hσ i).exteriorTorusMap.continuous.isClosedEmbedding
        (hσ i).injective_exteriorTorusMap)).isEmbedding
  refine ⟨⟨hge.toHomeomorph.symm⟩, ?_, 𝔐.isTwoSided_torus i, fun x => ?_⟩
  · rw [hτ.manifoldInterior_compl_range_torus]
    exact subset_univ _
  -- collapsed to the copy it is the boundary torus in the complement of the core
  let r := (𝔐.retract i).comp ⟨Subtype.val, continuous_subtype_val (p := (· ∈ (range
    hτ.exteriorTorusMap)ᶜ))⟩
  have hhom : ((hσ i).torusInCompl).Homotopic (r.comp g) :=
    ((𝔐.retract_piece i).symm.comp (.refl (hσ i).exteriorTorusMap))
  let e : C(↥(𝔐.torus i), Torus) := ⟨hge.toHomeomorph.symm, hge.toHomeomorph.symm.continuous⟩
  let e' : C(Torus, ↥(𝔐.torus i)) := ⟨hge.toHomeomorph, hge.toHomeomorph.continuous⟩
  have he' : e'.comp e = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => hge.toHomeomorph.apply_symm_apply y
  have hid : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(𝔐.torus i),
      ↥(range hτ.exteriorTorusMap)ᶜ)) = g.comp e :=
    ContinuousMap.ext fun y => (congrArg Subtype.val (hge.toHomeomorph.apply_symm_apply y)).symm
  have he : Function.Injective (FundamentalGroup.map e x) :=
    fundamentalGroup_map_injective_of_comp (g := e') (he' ▸ fundamentalGroup_map_id_injective x)
  have hg : Function.Injective (FundamentalGroup.map g (e x)) :=
    fundamentalGroup_map_injective_of_comp (g := r)
      (fundamentalGroup_map_injective_of_homotopic hhom
        ((hσ i).injective_map_torusInCompl hv (e x)))
  rw [hid]
  rw [fundamentalGroup_map_injective_iff] at he hg ⊢
  intro q hq
  refine he q (hg _ ?_)
  rw [← Path.Homotopic.Quotient.map_comp]
  exact hq

end CompositeExterior.Model

end Canon

end
