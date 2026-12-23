import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.FreeGroup
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceRanks
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Types and fundamental groups of compact orientable surfaces

A compact connected orientable topological surface is of some type `(g, b)`. Without boundary its
group is the surface group of genus `g`; with `b` boundary circles it is free on `2 g + b - 1`
generators. The surface is capped and smoothed, and the Euler characteristic of the capped
surface gives the genus.

## Main results

* `Canon.IsOrientableManifold.exists_surfaceGroup`
* `Canon.IsOrientableManifold.exists_isSurfaceOfType`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- Every group isomorphic to a surface group has abelianisation free of rank twice the genus. -/
theorem nonempty_abelianized_of_surfaceGroup {G : Type*} [Group G] {g : ℕ}
    (e : G ≃* PresentedGroup {SurfaceWord.orientableWord g}) :
    Nonempty (Additive (Abelianization G) ≃+ (Fin (2 * g) → ℤ)) := by
  obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g
  let σ : Fin g × Fin 2 ≃ Fin (2 * g) := finProdFinEquiv.trans (finCongr (mul_comm g 2))
  exact ⟨((MulEquiv.toAdditive e.abelianizationCongr).trans a).trans
    (LinearEquiv.funCongrLeft ℤ ℤ σ.symm).toAddEquiv⟩

/-- The abelianisation of a group free on `n` generators is free of rank `n`. -/
private theorem nonempty_abelianized_of_freeGroup {G : Type*} [Group G] {n : ℕ}
    (e : G ≃* FreeGroup (Fin n)) : Nonempty (Additive (Abelianization G) ≃+ (Fin n → ℤ)) :=
  ⟨((MulEquiv.toAdditive e.abelianizationCongr).trans (FreeAbelianGroup.equivFinsupp (Fin n))).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv⟩

/-- A free group with finitely many homomorphisms to the group of order two is free on finitely
many generators. -/
private theorem exists_mulEquiv_freeGroup_fin {G : Type*} [Group G] [IsFreeGroup G]
    [Finite (G →* Multiplicative (ZMod 2))] : ∃ n, Nonempty (G ≃* FreeGroup (Fin n)) := by
  classical
  have : Finite (IsFreeGroup.Generators G) :=
    Finite.of_injective
      (fun i => IsFreeGroup.lift (fun j : IsFreeGroup.Generators G =>
        if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1)) fun i j hij => by
      by_contra hne
      have := congrFun (IsFreeGroup.lift.injective hij) i
      simp [hne] at this
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (IsFreeGroup.Generators G)
  exact ⟨n, ⟨(IsFreeGroup.toFreeGroup G).trans (FreeGroup.freeGroupCongr σ)⟩⟩

/-- A closed connected orientable surface has the group of some surface word, and the matching
Euler characteristic. -/
theorem IsOrientableManifold.exists_surfaceGroup {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (h : IsOrientableManifold 2 X) (hint : manifoldInterior 2 X = univ) :
    ∃ g : ℕ, HasEulerChar X (2 - 2 * (g : ℤ)) ∧
      ∀ x : X, Nonempty (FundamentalGroup X x ≃* PresentedGroup {SurfaceWord.orientableWord g}) := by
  have := h.1.t2Space
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  have : LocallyPathConnectedSpace X := h.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨o⟩ := h.isSmoothlyOrientable
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨g, ⟨d⟩⟩ := (SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2) (F := X)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) x).2 ⟨o⟩
  obtain ⟨e⟩ := nonempty_abelianized_of_surfaceGroup d
  refine ⟨g, ?_, fun y => ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).trans d⟩⟩
  simpa using hasEulerChar_closedSurface o (x := x) e

/-- The boundary components of a surface correspond to the circles that parametrise them. -/
theorem CircleBoundary.nonempty_connectedComponents_equiv {S κ : Type*} [TopologicalSpace S]
    [T2Space S] [Finite κ] (B : CircleBoundary S κ) :
    Nonempty (ConnectedComponents (manifoldBoundary 2 S) ≃ κ) := by
  have hmem : ∀ i z, B.circle i z ∈ manifoldBoundary 2 S := fun i z =>
    B.iUnion_circle.subset (mem_iUnion_of_mem i ⟨z, rfl⟩)
  let A : κ → Set (manifoldBoundary 2 S) := fun i => Subtype.val ⁻¹' range (B.circle i)
  have hcl : ∀ i, IsClosed (A i) := fun i =>
    (isCompact_range (B.circle i).continuous).isClosed.preimage continuous_subtype_val
  have hconn : ∀ i, IsPreconnected (A i) := fun i => by
    have : A i = range fun z => (⟨B.circle i z, hmem i z⟩ : manifoldBoundary 2 S) := by
      ext ⟨y, hy⟩; simp [A, Subtype.ext_iff]
    rw [this]
    exact isPreconnected_range ((B.circle i).continuous.subtype_mk _)
  have hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    (B.disjoint_circle hij).preimage _
  have hopen : ∀ i, IsOpen (A i) := fun i => by
    have : A i = (⋃ j ∈ {j | j ≠ i}, A j)ᶜ := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
      refine ⟨fun hy j hj hyj => disjoint_left.1 (hdisj j i hj) hyj hy, fun hy => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (B.iUnion_circle.ge y.2)
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd hj (hy j hji)
    rw [this]
    exact ((Set.toFinite _).isClosed_biUnion fun j _ => hcl j).isOpen_compl
  choose i₀ hi₀ using fun i => (⟨⟨B.circle i 1, hmem i 1⟩, ⟨1, rfl⟩⟩ : (A i).Nonempty)
  refine ⟨(Equiv.ofBijective (fun i => ConnectedComponents.mk (i₀ i)) ⟨fun i j hij => ?_,
    fun c => ?_⟩).symm⟩
  · by_contra hne
    have hsub := IsClopen.connectedComponent_subset ⟨hcl i, hopen i⟩ (hi₀ i)
    have hj : i₀ j ∈ connectedComponent (i₀ i) :=
      ConnectedComponents.coe_eq_coe'.1 hij.symm
    exact disjoint_left.1 (hdisj i j hne) (hsub hj) (hi₀ j)
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := mem_iUnion.1 (B.iUnion_circle.ge y.2)
    exact ⟨i, ConnectedComponents.coe_eq_coe'.2
      ((hconn i).subset_connectedComponent hi (hi₀ i))⟩

/-- A compact connected orientable surface is of some type `(g, b)`, with fundamental group the
surface group of genus `g` if `b = 0` and free on `2 g + b - 1` generators otherwise. -/
theorem IsOrientableManifold.exists_isSurfaceOfType {S : Type} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (h : IsOrientableManifold 2 S) (x : S) :
    ∃ g b : ℕ, IsSurfaceOfType g b S ∧
      (b = 0 → Nonempty (FundamentalGroup S x ≃* PresentedGroup {SurfaceWord.orientableWord g})) ∧
      (0 < b → Nonempty (FundamentalGroup S x ≃* FreeGroup (Fin (2 * g + b - 1)))) := by
  have := h.1.t2Space
  have : LocallyPathConnectedSpace S := h.1.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨κ, _, ⟨B⟩⟩ := h.1.nonempty_circleBoundary
  obtain ⟨σ⟩ := B.nonempty_connectedComponents_equiv
  set b := Fintype.card κ with hb
  have hcomp : Nonempty (ConnectedComponents (manifoldBoundary 2 S) ≃ Fin b) :=
    ⟨σ.trans (Fintype.equivFin κ)⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hint : manifoldInterior 2 S = univ := compl_eq_bot.1
      (B.iUnion_circle.symm.trans (iUnion_of_empty _))
    obtain ⟨g, -, hπ⟩ := h.exists_surfaceGroup hint
    have hb0 : b = 0 := Fintype.card_eq_zero
    refine ⟨g, b, ⟨h, inferInstance, inferInstance, hcomp, fun y => ?_⟩, fun _ => hπ x,
      fun hpos => absurd hb0 hpos.ne'⟩
    obtain ⟨d⟩ := hπ y
    rw [hb0]
    exact nonempty_abelianized_of_surfaceGroup d
  -- the capped surface and its genus
  have hconnC := B.connectedSpace_cappedSet
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have hC := B.isOrientableManifold_cappedSet h
  have hintC := B.manifoldInterior_cappedSet h.1
  obtain ⟨g, hχC, -⟩ := hC.exists_surfaceGroup hintC
  have := hC.1.t2Space
  have := hC.1.secondCountable
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hintC
  -- without the tips it is a non-compact smooth surface homotopy equivalent to `S`
  let U : TopologicalSpace.Opens B.cappedSet := ⟨B.puncturedSet, B.isOpen_puncturedSet⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B.puncturedSet :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  have : IsManifold (𝓡 2) ∞ B.puncturedSet := (inferInstance : IsManifold (𝓡 2) ∞ U)
  have := B.noncompactSpace_puncturedSet
  obtain ⟨e⟩ := B.nonempty_homotopyEquiv_puncturedSet
  obtain ⟨H⟩ := e.right_inv
  have : PathConnectedSpace B.puncturedSet := by
    have hj : ∀ p, Joined (e.toFun (e.invFun p)) p := fun p =>
      ⟨(H.evalAt p).cast (by simp) (by simp)⟩
    refine ⟨⟨e.toFun x⟩, fun p q => ?_⟩
    have hm : Joined (e.toFun (e.invFun p)) (e.toFun (e.invFun q)) :=
      ⟨(PathConnectedSpace.somePath (e.invFun p) (e.invFun q)).map e.toFun.continuous⟩
    exact ((hj p).symm.trans hm).trans (hj q)
  have hfree : IsFreeGroup (FundamentalGroup B.puncturedSet (e.toFun x)) :=
    isFreeGroup_of_homotopic_isCompact (isCompact_range e.toFun.continuous)
      (r := e.toFun.comp e.invFun) (range_subset_iff.2 fun p => mem_range_self (e.invFun p))
      e.right_inv.symm _
  obtain ⟨c⟩ := e.nonempty_fundamentalGroup_mulEquiv x
  have : IsFreeGroup (FundamentalGroup S x) := IsFreeGroup.ofMulEquiv c.symm
  have := h.1.finite_hom x
  obtain ⟨n, ⟨d⟩⟩ := exists_mulEquiv_freeGroup_fin (G := FundamentalGroup S x)
  obtain ⟨a⟩ := nonempty_abelianized_of_freeGroup (c.symm.trans d)
  have hχP := hasEulerChar_noncompactSurface (X := B.puncturedSet) (x := e.toFun x) a
  have hn := (B.hasEulerChar_cappedSet hχP).unique hχC
  have hbpos : 0 < b := Fintype.card_pos
  have hn' : n = 2 * g + (b - 1) := by simp only [Fintype.card_fin] at hn; omega
  refine ⟨g, b, ⟨h, inferInstance, inferInstance, hcomp, fun y => ?_⟩,
    fun hb0 => absurd hb0 hbpos.ne', fun _ => ⟨d.trans (FreeGroup.freeGroupCongr
      (finCongr (by omega)))⟩⟩
  exact nonempty_abelianized_of_freeGroup
    (((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).trans d).trans
      (FreeGroup.freeGroupCongr (finCongr hn')))

end Canon

end
