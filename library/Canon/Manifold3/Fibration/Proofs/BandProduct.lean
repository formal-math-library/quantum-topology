/-
A band whose connected ends carry its fundamental group is a product.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.Fibration.Proofs.BandModel
import Canon.Manifold3.Fibration.Proofs.ClosedProduct
import Canon.Manifold3.Fibration.Proofs.Product
import Canon.Manifold3.Fibration.Proofs.Side
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryBand.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport

/-!
# A band whose ends carry its group is a product

Let a smooth map to the circle of a compact irreducible 3-manifold, orientable or not, be regular,
boundary included, at the ends of an arc.  If the band over the arc is connected and each end is a
connected surface that carries its fundamental group, injects into that of the manifold and is
neither a sphere nor has group of order two, and the ends are homeomorphic, then the band is a
product from the lower end to the upper one.

## Main results

* `Circle.exists_band_product`
-/

open Set Topology Metric Real Function
open scoped unitInterval Manifold ContDiff

namespace Manifold3

/-- **A manifold between two ends carrying its group is a product**, whether the ends have
boundary or not, if they are no spheres and their group is not of order two. -/
private theorem exists_homeomorph_prod {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ConnectedSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
    (hX : IsIrreducible X) (hsph : IsEmpty (P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hP2 : ∀ x : P, IsEmpty (FundamentalGroup P x ≃* Multiplicative (ZMod 2)))
    (i₀ i₁ : C(P, X)) (side : C(↥((𝓡∂ 2).boundary P) × I, X))
    (h₀ : IsEmbedding i₀) (h₁ : IsEmbedding i₁) (hd : Disjoint (range i₀) (range i₁))
    (hside : Injective side) (hside₀ : ∀ p, side (p, 0) = i₀ p)
    (hside₁ : range (fun p => side (p, 1)) = i₁ '' (𝓡∂ 2).boundary P)
    (hmeet₀ : ∀ q, side q ∈ range i₀ → q.2 = 0) (hmeet₁ : ∀ q, side q ∈ range i₁ → q.2 = 1)
    (hbd : (𝓡∂ 3).boundary X = range i₀ ∪ range side ∪ range i₁)
    (hi₀ : ∀ p, Bijective (FundamentalGroup.map i₀ p))
    (hi₁ : ∀ p, Bijective (FundamentalGroup.map i₁ p)) :
    ∃ H : P × I ≃ₜ X, (∀ p, H (p, 0) = i₀ p) ∧ range (fun p => H (p, 1)) = range i₁ := by
  rcases ((𝓡∂ 2).boundary P).eq_empty_or_nonempty with hP | hP
  · have : IsEmpty ↥((𝓡∂ 2).boundary P) := isEmpty_coe_sort.2 hP
    refine exists_homeomorph_prod_of_boundaryless hX hP hsph hP2 i₀ i₁ h₀ h₁ hd ?_ hi₀ hi₁
    rw [hbd, range_eq_empty side, union_empty]
  · obtain ⟨H, hH0, -, hH1⟩ := exists_homeomorph_prod_of_boundary hX hP i₀ i₁ h₀ h₁ hd side hside
      hside₀ hside₁ hmeet₀ hmeet₁ hbd hi₀ hi₁
    exact ⟨H, hH0, hH1⟩

end Manifold3

namespace Circle

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {F : C(M, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
  (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)

include hF hab hb hreg in
/-- **A band whose connected ends carry its group is a product** from its lower end, starting at
the inclusion and ending on the upper end. -/
theorem exists_band_product
    (hM : Manifold3.IsIrreducible M)
    (hW : IsConnected (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)))
    (hconn : ∀ c, c = a ∨ c = b → IsPathConnected (F ⁻¹' {Circle.exp (2 * π * c)}))
    (hbij : ∀ c, c = a ∨ c = b → ∀ (h : F ⁻¹' {Circle.exp (2 * π * c)} ⊆
        F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) x,
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x))
    (hinj : ∀ c, c = a ∨ c = b → ∀ x : ↥(F ⁻¹' {Circle.exp (2 * π * c)}),
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(F ⁻¹' {Circle.exp (2 * π * c)}), M)) x))
    (hsph : ∀ c, c = a ∨ c = b →
      IsEmpty (↥(F ⁻¹' {Circle.exp (2 * π * c)}) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h2 : ∀ x : ↥(F ⁻¹' {Circle.exp (2 * π * a)}),
      IsEmpty (FundamentalGroup _ x ≃* Multiplicative (ZMod 2)))
    (φ : ↥(F ⁻¹' {Circle.exp (2 * π * a)}) ≃ₜ ↥(F ⁻¹' {Circle.exp (2 * π * b)})) :
    ∃ H : C(↥(F ⁻¹' {Circle.exp (2 * π * a)}) × I, M), Injective H ∧
      range H = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∧
      (∀ x, H (x, 0) = x) ∧
      range (fun x => H (x, 1)) = F ⁻¹' {Circle.exp (2 * π * b)} := by
  have hirr := isIrreducible_band hF hab hb hreg hM hW
    (fun c hc => (hconn c hc).isConnected.isPreconnected) hinj hsph
  have hW3 := isTopologicalManifoldWithBoundary_band hF hab hb hreg
  have hirr' := hirr.toOther (.ofOther hW3)
  set W := F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
  set A := F ⁻¹' {Circle.exp (2 * π * a)}
  set B := F ⁻¹' {Circle.exp (2 * π * b)}
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 isClosed_band.isCompact
  have : ConnectedSpace ↥W := isConnected_iff_connectedSpace.1 hW
  obtain ⟨X, _, _, _, _, _, ⟨κ⟩⟩ := hW3.exists_halfSpaceModel
  have : ConnectedSpace X := κ.surjective.connectedSpace κ.continuous
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hS := isSmoothTwoSidedSurface_fibre hF _ (hreg a (.inl rfl))
  obtain ⟨cs, hA, -, -⟩ := hS.exists_smoothAtlas
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hS.1.isCompact
  have : ConnectedSpace ↥A := isConnected_iff_connectedSpace.1 (hconn a (.inl rfl)).isConnected
  have hAW : A ⊆ W := fun x hx => ⟨a, ⟨le_rfl, hab.le⟩, hx.symm⟩
  have hBW : B ⊆ W := fun x hx => ⟨b, ⟨hab.le, le_rfl⟩, hx.symm⟩
  let j₀ : C(↥A, ↥W) := ContinuousMap.inclusion hAW
  let j₁ : C(↥A, ↥W) := (ContinuousMap.inclusion hBW).comp (φ : C(↥A, ↥B))
  let i₀ : C(↥A, X) := (κ : C(↥W, X)).comp j₀
  let i₁ : C(↥A, X) := (κ : C(↥W, X)).comp j₁
  have hbd : ∀ y : ↥W, (F y = Circle.exp (2 * π * a) ∨ F y = Circle.exp (2 * π * b)) →
      κ y ∈ (𝓡∂ 3).boundary X := fun y hy => by
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary κ]
    refine mem_image_of_mem κ ((mem_manifoldBoundary_band_iff hF hab hb hreg y).2 ?_)
    exact hy.imp_right .inl
  have hκ : ∀ y, Bijective (FundamentalGroup.map (κ : C(↥W, X)) y) :=
    FundamentalGroup.map_homeomorph_bijective κ
  have hπ₀ : ∀ p, Bijective (FundamentalGroup.map i₀ p) := fun p => by
    rw [funext fun g => FundamentalGroup.map_comp_apply (κ : C(↥W, X)) j₀ p g]
    exact (hκ _).comp (hbij a (.inl rfl) hAW p)
  have hπ₁ : ∀ p, Bijective (FundamentalGroup.map i₁ p) := fun p => by
    rw [funext fun g => FundamentalGroup.map_comp_apply (κ : C(↥W, X)) j₁ p g]
    refine (hκ _).comp ?_
    rw [funext fun g =>
      FundamentalGroup.map_comp_apply (ContinuousMap.inclusion hBW) (φ : C(↥A, ↥B)) p g]
    exact (hbij b (.inr rfl) hBW (φ p)).comp (FundamentalGroup.map_homeomorph_bijective φ p)
  have hdisj : Disjoint (range i₀) (range i₁) := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => by
    have e : ((p : M)) = φ q := congrArg Subtype.val (κ.injective (hp.trans hq.symm))
    obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1
      ((show F p = Circle.exp (2 * π * a) from p.2).symm.trans
        ((congrArg F e).trans (φ q).2))
    have h1 : (0 : ℝ) < n := by linarith
    have h1' : (n : ℝ) < 1 := by linarith
    have : 0 < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h1'
    omega
  have hi₀ : IsEmbedding i₀ := κ.isEmbedding.comp (IsEmbedding.inclusion hAW)
  have hi₁ : IsEmbedding i₁ :=
    κ.isEmbedding.comp ((IsEmbedding.inclusion hBW).comp φ.isEmbedding)
  -- the part of the boundary over the arc
  have hR2 := isTopologicalManifoldWithBoundary_side hF hab hb hreg
  have hRb := mem_manifoldBoundary_side_iff hF hab hb hreg
  set T := (𝓡∂ 3).boundary M ∩ W
  have : CompactSpace ↥T := isCompact_iff_compactSpace.1
    ((by rw [← Canon.manifoldBoundary_eq_boundary]; exact Canon.isClosed_manifoldBoundary :
      IsClosed ((𝓡∂ 3).boundary M)).inter isClosed_band).isCompact
  let r : C(↥T, X) := (κ : C(↥W, X)).comp (ContinuousMap.inclusion inter_subset_right)
  have hr : IsEmbedding r := κ.isEmbedding.comp (IsEmbedding.inclusion inter_subset_right)
  have hrv : ∀ y : ↥W, κ y ∈ range r ↔ (y : M) ∈ (𝓡∂ 3).boundary M := fun y =>
    ⟨fun ⟨t, ht⟩ => κ.injective ht ▸ t.2.1, fun h => ⟨⟨y, h, y.2⟩, rfl⟩⟩
  have h0v : ∀ y : ↥W, κ y ∈ range i₀ ↔ F y = Circle.exp (2 * π * a) := fun y =>
    ⟨fun ⟨p, hp⟩ => κ.injective hp ▸ p.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
  have h1v : ∀ y : ↥W, κ y ∈ range i₁ ↔ F y = Circle.exp (2 * π * b) := fun y =>
    ⟨fun ⟨p, hp⟩ => κ.injective hp ▸ (φ p).2, fun h => ⟨φ.symm ⟨y, h⟩,
      congrArg κ (Subtype.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨y, h⟩) :))⟩⟩
  have hbX : (𝓡∂ 3).boundary X = range i₀ ∪ range r ∪ range i₁ := by
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary κ]
    ext z
    obtain ⟨y, rfl⟩ := κ.surjective z
    rw [κ.injective.mem_set_image, mem_manifoldBoundary_band_iff hF hab hb hreg, mem_union,
      mem_union, h0v, h1v, hrv, Canon.manifoldBoundary_eq_boundary]
    tauto
  have hA2 := hS.isTopologicalManifoldWithBoundary
  have hB2 := (isSmoothTwoSidedSurface_fibre hF _ (hreg b (.inr rfl))
    ).isTopologicalManifoldWithBoundary
  have hbi₀ : Canon.manifoldBoundary 2 ↥(range i₀) = Subtype.val ⁻¹' range r := by
    rw [← Canon.image_manifoldBoundary hi₀.toHomeomorph]
    ext z
    obtain ⟨p, rfl⟩ := hi₀.toHomeomorph.surjective z
    rw [hi₀.toHomeomorph.injective.mem_set_image, hS.mem_boundary_iff,
      Canon.manifoldBoundary_eq_boundary]
    exact (hrv (j₀ p)).symm
  have hbi₁ : Canon.manifoldBoundary 2 ↥(range i₁) = Subtype.val ⁻¹' range r := by
    rw [← Canon.image_manifoldBoundary hi₁.toHomeomorph]
    ext z
    obtain ⟨p, rfl⟩ := hi₁.toHomeomorph.surjective z
    rw [hi₁.toHomeomorph.injective.mem_set_image,
      ← φ.injective.mem_set_image (s := Canon.manifoldBoundary 2 ↥A),
      Canon.image_manifoldBoundary φ,
      (isSmoothTwoSidedSurface_fibre hF _ (hreg b (.inr rfl))).mem_boundary_iff,
      Canon.manifoldBoundary_eq_boundary]
    exact (hrv (j₁ p)).symm
  have hbr : Canon.manifoldBoundary 2 ↥(range r) = Subtype.val ⁻¹' (range i₀ ∪ range i₁) := by
    rw [← Canon.image_manifoldBoundary hr.toHomeomorph]
    ext z
    obtain ⟨t, rfl⟩ := hr.toHomeomorph.surjective z
    rw [hr.toHomeomorph.injective.mem_set_image, hRb]
    exact (or_congr (h0v ⟨t, t.2.2⟩) (h1v ⟨t, t.2.2⟩)).symm
  obtain ⟨side, hsi, hs0, hsr, hs1⟩ :=
    Manifold3.exists_side (hirr'.of_homeomorph κ).toManifold3 hbX
    (isCompact_range i₀.continuous).isClosed (isCompact_range i₁.continuous).isClosed
    (isCompact_range r.continuous).isClosed hdisj (hA2.of_homeomorph hi₀.toHomeomorph)
    ((hB2.of_homeomorph φ.symm).of_homeomorph hi₁.toHomeomorph)
    (hR2.of_homeomorph hr.toHomeomorph) hbi₀ hbi₁ hbr
    (isConnected_range i₀.continuous) (isConnected_range i₁.continuous)
    (Manifold3.bijective_map_val_range hi₀ hπ₀) (Manifold3.bijective_map_val_range hi₁ hπ₁)
    fun x => ⟨fun e => by
      obtain ⟨p, rfl⟩ := hi₀.toHomeomorph.surjective x
      exact (h2 p).false ((MulEquiv.ofBijective _
        (FundamentalGroup.map_homeomorph_bijective hi₀.toHomeomorph p)).trans e)⟩
  -- the side over the boundary of the lower end
  have hq : ∀ p : ↥((𝓡∂ 2).boundary ↥A), i₀ p ∈ range i₀ ∩ range r := fun p =>
    ⟨mem_range_self _, (hrv (j₀ p)).2 (by
      rw [← Canon.manifoldBoundary_eq_boundary]
      exact (hS.mem_boundary_iff _).1 (Canon.manifoldBoundary_eq_boundary.ge p.2))⟩
  let q : C(↥((𝓡∂ 2).boundary ↥A), ↥(range i₀ ∩ range r)) :=
    ⟨fun p => ⟨i₀ p, hq p⟩, (i₀.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hqs : Surjective q := by
    rintro ⟨_, ⟨p, rfl⟩, hp⟩
    refine ⟨⟨p, ?_⟩, rfl⟩
    rw [← Canon.manifoldBoundary_eq_boundary, hS.mem_boundary_iff,
      Canon.manifoldBoundary_eq_boundary]
    exact (hrv (j₀ p)).1 hp
  have hbP : ∀ p : ↥A, p ∈ (𝓡∂ 2).boundary ↥A ↔ i₁ p ∈ range r := fun p => by
    rw [← Canon.manifoldBoundary_eq_boundary,
      ← hi₁.toHomeomorph.injective.mem_set_image (s := Canon.manifoldBoundary 2 ↥A),
      Canon.image_manifoldBoundary, hbi₁]
    rfl
  let sd : C(↥((𝓡∂ 2).boundary ↥A) × I, X) :=
    side.comp (q.prodMap (ContinuousMap.id I))
  have hsd : ∀ u, sd u ∈ range r := fun u => hsr.subset (mem_range_self _)
  have hrange : range sd = range r := by
    rw [← hsr]
    exact (hqs.prodMap surjective_id).range_comp side
  obtain ⟨H, hH0, hH1⟩ := Manifold3.exists_homeomorph_prod (hirr'.of_homeomorph κ).toManifold3
    (hsph a (.inl rfl)) h2 i₀ i₁ sd
    hi₀ hi₁ hdisj (fun u v h => by
      have h' := Prod.ext_iff.1 (hsi h)
      exact Prod.ext (Subtype.ext (hi₀.injective (congrArg Subtype.val h'.1))) h'.2)
    (fun p => hs0 (q p)) (by
      rw [show (fun p => sd (p, 1)) = (fun x => side (x, 1)) ∘ q from rfl, hqs.range_comp, hs1]
      ext z
      exact ⟨fun ⟨⟨p, hp⟩, hz⟩ => ⟨p, (hbP p).2 (hp ▸ hz), hp⟩,
        fun ⟨p, hp, hz⟩ => hz ▸ ⟨mem_range_self p, (hbP p).1 hp⟩⟩)
    (fun u hu => (Prod.ext_iff.1 (hsi ((hs0 ⟨sd u, hu, hsd u⟩).trans rfl) :
      ((⟨sd u, hu, hsd u⟩ : ↥(range i₀ ∩ range r)), (0 : I)) = (q u.1, u.2))).2.symm)
    (fun u hu => by
      obtain ⟨x, hx⟩ := hs1.superset ⟨hu, hsd u⟩
      exact (Prod.ext_iff.1 (hsi hx : ((x, (1 : I)) = (q u.1, u.2)))).2.symm)
    (hrange ▸ hbX) hπ₀ hπ₁
  let G : C(↥A × I, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, M)).comp
    ((κ.symm : C(X, ↥W)).comp (H : C(↥A × I, X)))
  refine ⟨G, fun p q h => H.injective (κ.symm.injective (Subtype.ext h)), ?_, fun x => ?_, ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => (κ.symm (H p)).2) fun z hz => ?_
    refine ⟨H.symm (κ ⟨z, hz⟩), ?_⟩
    show ((κ.symm (H (H.symm _))) : M) = z
    rw [H.apply_symm_apply, κ.symm_apply_apply]
  · show ((κ.symm (H (x, 0))) : M) = x
    rw [hH0]
    exact congrArg Subtype.val (κ.symm_apply_apply (j₀ x))
  · have hval : ∀ p, ((κ.symm (i₁ p)) : M) = φ p := fun p =>
      congrArg Subtype.val (κ.symm_apply_apply (j₁ p))
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun z hz => ?_
    · obtain ⟨p, hp⟩ := hH1.subset (mem_range_self x)
      show ((κ.symm (H (x, 1))) : M) ∈ B
      rw [show H (x, 1) = i₁ p from hp.symm, hval]
      exact (φ p).2
    · obtain ⟨x, hx⟩ := hH1.superset (mem_range_self (φ.symm ⟨z, hz⟩))
      refine ⟨x, ?_⟩
      show ((κ.symm (H (x, 1))) : M) = z
      rw [show H (x, 1) = _ from hx, hval, φ.apply_symm_apply]

end Circle
