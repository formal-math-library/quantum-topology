/-
Tests for the boundary tori of a 3-manifold with boundary.
-/
import Canon.Manifold3.BoundaryTori
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.Manifold3.BoundaryTori
import Canon.Manifold3.Models.Standard
import Mathlib.RingTheory.Coprime.Basic

/-!
# Tests for boundary tori

* Example: the solid torus `D² × S¹` has one boundary torus `∂D² × S¹`, with meridian the circle
  `∂D² × {1}` and longitude `{1} × S¹`.
* Example: the thickened torus `S¹ × (S¹ × [0, 1])` has two boundary tori.
* The plain notion: a Hausdorff manifold has `k` boundary tori exactly when its boundary is
  homeomorphic to the disjoint union of `k` tori; for a compact manifold this says that the
  boundary has `k` connected components, each of them a torus.
* Values: the number of boundary tori is determined by the manifold; it is `1` for the solid
  torus and `0` exactly for the manifolds without boundary, such as the 3-sphere and the 3-torus.
* Non-example: the half-space, whose boundary is a plane, has no boundary tori for any `k`.
* Properties: each boundary torus is compact, connected and lies in the boundary, the boundary
  is compact, and the curve `p m + q l` is a simple closed curve for coprime `p`, `q`, while the
  curve `2 m` is not.
* The basis: the fundamental group of each boundary torus is free abelian on the meridian and the
  longitude.
* Change of basis: an integer matrix of determinant `1` or `-1` gives again boundary tori, and so
  does exchanging the meridian and the longitude of each torus.
-/

namespace Manifold3

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k k' : ℕ}

/-- The boundary `∂D² × S¹` of the solid torus `D² × S¹` is parametrised by an embedding of
`S¹ × S¹`: the pair `(u, v)` is sent to the point with disc coordinate `u` and circle coordinate
`v`. -/
theorem exists_isEmbedding_solidTorus_boundary :
    ∃ τ : Circle × Circle → SolidTorus, Topology.IsEmbedding τ ∧
      Set.range τ = (𝓡∂ 3).boundary SolidTorus ∧
      ∀ u v : Circle, ((SolidTorus.toComplexModel (τ (u, v))).1 : ℂ) = u ∧
        (SolidTorus.toComplexModel (τ (u, v))).2 = v := by
  let τ : Circle × Circle → SolidTorus := fun p => SolidTorus.toComplexModel.symm
    (⟨(p.1 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe p.1).le⟩, p.2)
  have hval : ∀ p, SolidTorus.toComplexModel (τ p) =
      (⟨(p.1 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe p.1).le⟩, p.2) :=
    fun p => SolidTorus.toComplexModel.apply_symm_apply _
  have hc : Continuous τ := SolidTorus.toComplexModel.symm.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  have hi : Function.Injective τ := by
    intro p q h
    have h' := SolidTorus.toComplexModel.symm.injective h
    have h1 : (p.1 : ℂ) = q.1 := congrArg (fun x => (x.1 : ℂ)) h'
    have h2 : p.2 = q.2 := (Prod.mk.injEq _ _ _ _ ▸ h').2
    exact Prod.ext (Circle.ext h1) h2
  refine ⟨τ, (hc.isClosedEmbedding hi).isEmbedding, ?_, fun u v => ?_⟩
  · rw [SolidTorus.boundary_eq]
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      rw [Set.mem_ofPred_eq, ← SolidTorus.norm_toComplexModel_fst, hval]
      exact Circle.norm_coe q.1
    · intro hp
      rw [Set.mem_ofPred_eq, ← SolidTorus.norm_toComplexModel_fst] at hp
      exact ⟨(⟨((SolidTorus.toComplexModel p).1 : ℂ), mem_sphere_zero_iff_norm.2 hp⟩,
        (SolidTorus.toComplexModel p).2), SolidTorus.toComplexModel.symm_apply_apply p⟩
  · rw [hval]
    exact ⟨rfl, rfl⟩

/-- The solid torus `D² × S¹` has one boundary torus: the torus `∂D² × S¹`, parametrised so that
`(u, v)` has disc coordinate `u` and circle coordinate `v`. Its meridian `u ↦ (u, 1)` is the
boundary of the disc `D² × {1}`. -/
theorem exists_boundaryTori_solidTorus :
    ∃ T : BoundaryTori SolidTorus 1, ∀ u v : Circle,
      ((SolidTorus.toComplexModel (T.torus 0 (u, v))).1 : ℂ) = u ∧
        (SolidTorus.toComplexModel (T.torus 0 (u, v))).2 = v := by
  obtain ⟨τ, hτ, hr, hv⟩ := exists_isEmbedding_solidTorus_boundary
  refine ⟨⟨fun _ => τ, fun _ => hτ, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩, hv⟩
  rw [Set.iUnion_const, hr]

/-- A Hausdorff manifold has `k` boundary tori exactly when its boundary is a union of `k` tori
in the plain sense: it is homeomorphic to the disjoint union `Fin k × (S¹ × S¹)` of `k` copies of
the torus. -/
theorem nonempty_boundaryTori_iff_nonempty_homeomorph [T2Space M] :
    Nonempty (BoundaryTori M k) ↔
      Nonempty (Fin k × (Circle × Circle) ≃ₜ (𝓡∂ 3).boundary M) := by
  constructor
  · rintro ⟨T⟩
    have hmem : ∀ q : Fin k × (Circle × Circle), T.torus q.1 q.2 ∈ (𝓡∂ 3).boundary M := fun q => by
      rw [← T.iUnion_range]
      exact Set.mem_iUnion.2 ⟨q.1, Set.mem_range_self _⟩
    have hinj : Function.Injective fun q : Fin k × (Circle × Circle) =>
        (⟨T.torus q.1 q.2, hmem q⟩ : (𝓡∂ 3).boundary M) := by
      rintro ⟨i, p⟩ ⟨j, q⟩ h
      have h' : T.torus i p = T.torus j q := congrArg Subtype.val h
      have hij : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (T.disjoint hij) (Set.mem_range_self p)
          (h' ▸ Set.mem_range_self q)
      subst hij
      rw [(T.isEmbedding i).injective h']
    have hsurj : Function.Surjective fun q : Fin k × (Circle × Circle) =>
        (⟨T.torus q.1 q.2, hmem q⟩ : (𝓡∂ 3).boundary M) := by
      rintro ⟨x, hx⟩
      rw [← T.iUnion_range] at hx
      obtain ⟨i, p, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨(i, p), rfl⟩
    have hcont : Continuous fun q : Fin k × (Circle × Circle) =>
        (⟨T.torus q.1 q.2, hmem q⟩ : (𝓡∂ 3).boundary M) :=
      (continuous_prod_of_discrete_left.2 fun i => (T.isEmbedding i).continuous).subtype_mk _
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont⟩
  · rintro ⟨h⟩
    refine ⟨⟨fun i p => h (i, p), fun i => ?_, ?_, ?_⟩⟩
    · exact Topology.IsEmbedding.subtypeVal.comp
        (h.isEmbedding.comp (isEmbedding_prodMkRight i))
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨p, rfl⟩ ⟨q, hq⟩
      have := h.injective (Subtype.ext hq)
      exact hij (Prod.mk.injEq _ _ _ _ ▸ this).1.symm
    · ext x
      constructor
      · intro hx
        obtain ⟨i, p, rfl⟩ := Set.mem_iUnion.1 hx
        exact (h (i, p)).2
      · intro hx
        obtain ⟨⟨i, p⟩, hp⟩ := h.surjective ⟨x, hx⟩
        exact Set.mem_iUnion.2 ⟨i, p, congrArg Subtype.val hp⟩

/-- For the manifolds of the sources, which are compact, Hausdorff and smooth: there are `k`
boundary tori exactly when the boundary has `k` connected components and each of these is a
torus. -/
theorem nonempty_boundaryTori_iff_components [T2Space M] [CompactSpace M]
    [IsManifold (𝓡∂ 3) 1 M] : Nonempty (BoundaryTori M k) ↔
      Nat.card (ConnectedComponents ((𝓡∂ 3).boundary M)) = k ∧
        ∀ x : (𝓡∂ 3).boundary M, Nonempty (Circle × Circle ≃ₜ connectedComponent x) := by
  have := Manifold.locallyConnectedSpace_boundary (I := 𝓡∂ 3) (M := M)
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    ((𝓡∂ 3).isClosed_boundary (n := 1) one_ne_zero).isCompact
  rw [nonempty_boundaryTori_iff_nonempty_homeomorph]
  constructor
  · rintro ⟨h⟩
    let n (y : (𝓡∂ 3).boundary M) : Fin k := (h.symm y).1
    have hn : Continuous n := continuous_fst.comp h.symm.continuous
    have hy (y) : h (n y, (h.symm y).2) = y := h.apply_symm_apply y
    have hc (y) : connectedComponent y = Set.range fun p => h (n y, p) := by
      refine Set.Subset.antisymm (fun z hz => ⟨(h.symm z).2, ?_⟩)
        ((isPreconnected_range (h.continuous.comp (Continuous.prodMk_right _))
          ).subset_connectedComponent ⟨_, hy y⟩)
      rw [← isPreconnected_connectedComponent.constant hn.continuousOn hz mem_connectedComponent]
      exact hy z
    refine ⟨?_, fun y => ⟨(h.isEmbedding.comp (isEmbedding_prodMkRight _)).toHomeomorph.trans
      (Homeomorph.setCongr (hc y).symm)⟩⟩
    refine (Nat.card_congr ⟨hn.connectedComponentsLift, fun i => h (i, 1), fun c => ?_,
      fun i => by simp [n]⟩).trans (Nat.card_fin k)
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsLift_apply_coe, ConnectedComponents.coe_eq_coe', hc y]
    exact ⟨1, rfl⟩
  · rintro ⟨hk, hT⟩
    let e : Fin k ≃ ConnectedComponents ((𝓡∂ 3).boundary M) := (Finite.equivFinOfCardEq hk).symm
    choose y hy using fun i => ConnectedComponents.surjective_coe (e i)
    let τ i := (hT (y i)).some
    have hτ (i p) : ((τ i p : (𝓡∂ 3).boundary M) : ConnectedComponents _) = e i :=
      (ConnectedComponents.coe_eq_coe'.2 (τ i p).2).trans (hy i)
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun q : Fin k × (Circle × Circle) => (τ q.1 q.2 : (𝓡∂ 3).boundary M)) ⟨?_, fun z => ?_⟩)
      (continuous_prod_of_discrete_left.2 fun i => continuous_subtype_val.comp (τ i).continuous)⟩
    · rintro ⟨i, p⟩ ⟨j, q⟩ h
      obtain rfl : i = j := e.injective ((hτ i p).symm.trans ((congrArg _ h).trans (hτ j q)))
      exact congrArg _ ((τ i).injective (Subtype.ext h))
    · obtain ⟨i, hi⟩ := e.surjective z
      obtain ⟨p, hp⟩ := (τ i).surjective
        ⟨z, ConnectedComponents.coe_eq_coe'.1 (hi.symm.trans (hy i).symm)⟩
      exact ⟨(i, p), congrArg Subtype.val hp⟩

/-- The number of boundary tori is determined by the manifold. -/
theorem BoundaryTori.eq_of_boundaryTori [T2Space M] (T : BoundaryTori M k)
    (T' : BoundaryTori M k') : k = k' :=
  eq_of_iUnion_range_eq (fun i => (T.isEmbedding i).continuous)
    (fun j => (T'.isEmbedding j).continuous) T.disjoint T'.disjoint
    (T.iUnion_range.trans T'.iUnion_range.symm)

/-- The solid torus has exactly one boundary torus. -/
theorem isEmpty_boundaryTori_solidTorus (hk : k ≠ 1) : IsEmpty (BoundaryTori SolidTorus k) := by
  refine ⟨fun T => hk ?_⟩
  obtain ⟨T', -⟩ := exists_boundaryTori_solidTorus
  exact T.eq_of_boundaryTori T'

/-- The thickened torus `S¹ × (S¹ × [0, 1])`, the product of the circle and the annulus charted
over the half-space, has two boundary tori: the tori over the two ends `0` and `1` of the
interval. -/
theorem nonempty_boundaryTori_thickenedTorus :
    Nonempty (BoundaryTori
      (Manifold.EuclideanProdOverHalfSpace solidTorusCoord solidTorusCoord_inr_zero
        (Circle × Manifold.EuclideanProdOverHalfSpace Manifold.torusCoord
          Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1))) 2) := by
  let A := Manifold.EuclideanProdOverHalfSpace Manifold.torusCoord
    Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1)
  let eA : (Circle × Set.Icc (0 : ℝ) 1) ≃ₜ A := Manifold.ModelChange.homeomorph _ _ _
  let eM : (Circle × A) ≃ₜ Manifold.EuclideanProdOverHalfSpace solidTorusCoord
    solidTorusCoord_inr_zero (Circle × A) := Manifold.ModelChange.homeomorph _ _ _
  have hA : (𝓡∂ 2).boundary A = eA '' (Set.univ ×ˢ {⊥, ⊤}) := by
    have h := Manifold.EuclideanProdOverHalfSpace.boundary_eq Manifold.torusCoord
      Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1)
    rw [h, boundary_product]
    rfl
  have hM : (𝓡∂ 3).boundary (Manifold.EuclideanProdOverHalfSpace solidTorusCoord
      solidTorusCoord_inr_zero (Circle × A)) = eM '' (Set.univ ×ˢ (𝓡∂ 2).boundary A) := by
    have h := Manifold.EuclideanProdOverHalfSpace.boundary_eq solidTorusCoord
      solidTorusCoord_inr_zero (Circle × A)
    rw [h, ModelWithCorners.boundary_of_boundaryless_left]
    rfl
  let lev : Fin 2 → Set.Icc (0 : ℝ) 1 := fun i => if i = 0 then ⊥ else ⊤
  have hlev : Function.Injective lev := by
    have h01 : (⊥ : Set.Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by
      have := congrArg Subtype.val h
      simp at this
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [lev]
  have hc : ∀ i, Continuous fun p : Circle × Circle => eM (p.1, eA (p.2, lev i)) := fun i =>
    eM.continuous.comp (continuous_fst.prodMk
      (eA.continuous.comp (continuous_snd.prodMk continuous_const)))
  have hi : ∀ i j (p q : Circle × Circle),
      eM (p.1, eA (p.2, lev i)) = eM (q.1, eA (q.2, lev j)) → i = j ∧ p = q := by
    intro i j p q h
    have h1 := eM.injective h
    have h2 := eA.injective (Prod.mk.injEq _ _ _ _ ▸ h1).2
    exact ⟨hlev (Prod.mk.injEq _ _ _ _ ▸ h2).2,
      Prod.ext (Prod.mk.injEq _ _ _ _ ▸ h1).1 (Prod.mk.injEq _ _ _ _ ▸ h2).1⟩
  refine ⟨⟨fun i p => eM (p.1, eA (p.2, lev i)), fun i =>
    ((hc i).isClosedEmbedding fun p q h => (hi i i p q h).2).isEmbedding, ?_, ?_⟩⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hi j i q p hq).1.symm
  · rw [hM, hA]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, p, rfl⟩
      refine ⟨(p.1, eA (p.2, lev i)), ⟨(p.2, lev i), ?_, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨⟨w, a⟩, ⟨⟨u, t⟩, ht, rfl⟩, rfl⟩
      rcases ht with ht | ht
      · exact ⟨0, (w, u), by rw [show t = ⊥ from ht]; rfl⟩
      · exact ⟨1, (w, u), by rw [show t = ⊤ from ht]; rfl⟩

/-- A manifold has `0` boundary tori exactly when its boundary is empty. -/
theorem nonempty_boundaryTori_zero_iff :
    Nonempty (BoundaryTori M 0) ↔ (𝓡∂ 3).boundary M = ∅ := by
  constructor
  · rintro ⟨T⟩
    rw [← T.iUnion_range]
    exact Set.iUnion_of_empty _
  · intro h
    exact ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      (Set.iUnion_of_empty _).trans h.symm⟩⟩

/-- A manifold with empty boundary has no boundary torus. -/
theorem isEmpty_boundaryTori_of_boundary_eq_empty (h : (𝓡∂ 3).boundary M = ∅) (hk : k ≠ 0) :
    IsEmpty (BoundaryTori M k) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hmem : T.torus i (1, 1) ∈ (𝓡∂ 3).boundary M := by
    rw [← T.iUnion_range]
    exact Set.mem_iUnion.2 ⟨i, Set.mem_range_self _⟩
  rw [h] at hmem
  exact hmem

/-- The 3-sphere has no boundary torus. -/
theorem isEmpty_boundaryTori_threeSphere (hk : k ≠ 0) : IsEmpty (BoundaryTori ThreeSphere k) :=
  isEmpty_boundaryTori_of_boundary_eq_empty ThreeSphere.boundary_eq_empty hk

/-- The 3-torus has no boundary torus. -/
theorem isEmpty_boundaryTori_threeTorus (hk : k ≠ 0) : IsEmpty (BoundaryTori ThreeTorus k) :=
  isEmpty_boundaryTori_of_boundary_eq_empty ThreeTorus.boundary_eq_empty hk

/-- The half-space of dimension three, whose boundary is a plane, has no boundary tori: its
boundary is neither empty nor compact. -/
theorem isEmpty_boundaryTori_halfSpace (k : ℕ) :
    IsEmpty (BoundaryTori (EuclideanHalfSpace 3) k) := by
  refine ⟨fun T => not_isCompact_boundary_halfSpace ?_⟩
  rw [← T.iUnion_range]
  exact isCompact_iUnion fun i => isCompact_range (T.isEmbedding i).continuous

/-- Each boundary torus lies in the boundary. -/
theorem BoundaryTori.range_subset_boundary (T : BoundaryTori M k) (i : Fin k) :
    Set.range (T.torus i) ⊆ (𝓡∂ 3).boundary M := by
  rw [← T.iUnion_range]
  exact Set.subset_iUnion (fun i => Set.range (T.torus i)) i

/-- Each boundary torus is compact and connected. -/
theorem BoundaryTori.isCompact_isConnected_range (T : BoundaryTori M k) (i : Fin k) :
    IsCompact (Set.range (T.torus i)) ∧ IsConnected (Set.range (T.torus i)) :=
  ⟨isCompact_range (T.isEmbedding i).continuous, isConnected_range (T.isEmbedding i).continuous⟩

/-- A manifold with boundary tori has a compact boundary. -/
theorem BoundaryTori.isCompact_boundary (T : BoundaryTori M k) :
    IsCompact ((𝓡∂ 3).boundary M) := by
  rw [← T.iUnion_range]
  exact isCompact_iUnion fun i => isCompact_range (T.isEmbedding i).continuous

/-- The meridian `m` and the longitude `l` are a basis: the fundamental group of the torus `T i` is
free abelian on their classes, and `p m + q l` is the class of the curve
`u ↦ torus i (u ^ p, u ^ q)`. -/
theorem BoundaryTori.exists_mulEquiv_fundamentalGroup (T : BoundaryTori M k) (i : Fin k) :
    ∃ φ : Multiplicative ℤ × Multiplicative ℤ ≃*
        FundamentalGroup (Set.range (T.torus i)) ⟨T.torus i (1, 1), (1, 1), rfl⟩,
      ∀ (p q : ℤ) (γ : Path (⟨T.torus i (1, 1), (1, 1), rfl⟩ : Set.range (T.torus i)) _),
        (∀ t, (γ t : M) = T.torus i (Circle.exp (2 * Real.pi * t) ^ p,
          Circle.exp (2 * Real.pi * t) ^ q)) →
        φ (.ofAdd p, .ofAdd q) = FundamentalGroup.fromPath (.mk γ) := by
  let e := (T.isEmbedding i).toHomeomorph
  refine ⟨(FundamentalGroup.torusEquiv 1 1).symm.trans (MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective e (1, 1))), fun p q γ hγ => ?_⟩
  let δ : Path ((1, 1) : Circle × Circle) (1, 1) :=
    { toFun t := (Circle.exp (2 * Real.pi * t) ^ p, Circle.exp (2 * Real.pi * t) ^ q)
      source' := by simp
      target' := by simp }
  have h (n : ℤ) (t : ℝ) : Circle.exp t ^ n = Circle.exp (n * t) := by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  have hδ : FundamentalGroup.torusEquiv 1 1 (FundamentalGroup.fromPath (.mk δ)) =
      (.ofAdd p, .ofAdd q) :=
    (FundamentalGroup.torusEquiv_apply_eq_iff δ ⟨fun t => p * (2 * Real.pi * t), by fun_prop⟩
      ⟨fun t => q * (2 * Real.pi * t), by fun_prop⟩
      (fun t => (h p _).symm) (fun t => (h q _).symm) p q).2 (by simp)
  rw [MulEquiv.trans_apply, ← hδ, MulEquiv.symm_apply_apply]
  have h : γ = δ.map e.continuous := Path.ext (funext fun t => Subtype.ext (hγ t))
  rw [h]
  rfl

/-- For coprime integers `p`, `q` the curve `p m + q l` on a boundary torus is a simple closed
curve. -/
theorem BoundaryTori.injective_slope (T : BoundaryTori M k) (i : Fin k) {p q : ℤ}
    (h : IsCoprime p q) : Function.Injective fun u : Circle => T.torus i (u ^ p, u ^ q) := by
  intro u v huv
  have h' := (T.isEmbedding i).injective huv
  obtain ⟨a, b, hab⟩ := h
  have h1 : u ^ p = v ^ p := congrArg Prod.fst h'
  have h2 : u ^ q = v ^ q := congrArg Prod.snd h'
  have hu : u = u ^ (a * p + b * q) := by rw [hab, zpow_one]
  have hv : v = v ^ (a * p + b * q) := by rw [hab, zpow_one]
  rw [hu, hv, zpow_add, zpow_add, mul_comm a p, mul_comm b q, zpow_mul, zpow_mul, zpow_mul,
    zpow_mul, h1, h2]

/-- The curve `2 m` on a boundary torus is not a simple closed curve: it runs twice around the
meridian. -/
theorem BoundaryTori.not_injective_slope_two (T : BoundaryTori M k) (i : Fin k) :
    ¬ Function.Injective fun u : Circle => T.torus i (u ^ (2 : ℤ), u ^ (0 : ℤ)) := by
  intro h
  have h1 : (fun u : Circle => T.torus i (u ^ (2 : ℤ), u ^ (0 : ℤ))) (-1) =
      (fun u : Circle => T.torus i (u ^ (2 : ℤ), u ^ (0 : ℤ))) 1 := by
    simp
  have h2 : (-1 : Circle) = 1 := h h1
  have h3 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg _ h2
  simp at h3
  norm_num at h3

/-- Another basis of the homology of each torus: an integer matrix `(a, b; c, d)` of determinant
`1` or `-1` gives boundary tori with meridian `a m + c l` and longitude `b m + d l`. -/
theorem BoundaryTori.exists_changeOfBasis (T : BoundaryTori M k)
    (A : Fin k → GL (Fin 2) ℤ) : ∃ T' : BoundaryTori M k, ∀ i u v,
      T'.torus i (u, v) = T.torus i (u ^ A i 0 0 * v ^ A i 0 1, u ^ A i 1 0 * v ^ A i 1 1) := by
  let f (B : GL (Fin 2) ℤ) (p : Circle × Circle) : Circle × Circle :=
    (p.1 ^ B 0 0 * p.2 ^ B 0 1, p.1 ^ B 1 0 * p.2 ^ B 1 1)
  have hf (B C : GL (Fin 2) ℤ) (p) : f B (f C p) = f (B * C) p := by
    ext <;> simp [f, Matrix.mul_apply, mul_zpow, zpow_add, zpow_mul'] <;> ring
  have h1 (p) : f 1 p = p := by simp [f]
  let e (B : GL (Fin 2) ℤ) : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := f B
      invFun := f B⁻¹
      left_inv p := by rw [hf, inv_mul_cancel, h1]
      right_inv p := by rw [hf, mul_inv_cancel, h1]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hr i : Set.range (T.torus i ∘ e (A i)) = Set.range (T.torus i) :=
    (e (A i)).surjective.range_comp _
  exact ⟨⟨fun i => T.torus i ∘ e (A i), fun i => (T.isEmbedding i).comp (e (A i)).isEmbedding,
    by simpa only [hr] using T.disjoint, by simpa only [hr] using T.iUnion_range⟩,
    fun i u v => rfl⟩

/-- Exchanging the meridian and the longitude of each torus gives again boundary tori. -/
theorem BoundaryTori.exists_swap (T : BoundaryTori M k) :
    ∃ T' : BoundaryTori M k, ∀ i u v, T'.torus i (u, v) = T.torus i (v, u) := by
  obtain ⟨T', h⟩ := T.exists_changeOfBasis fun _ => ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  exact ⟨T', fun i u v => by simp [h]⟩

end Manifold3
