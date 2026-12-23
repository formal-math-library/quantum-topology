/-
The kernel of a fibred class of a 3-manifold bounded by tori.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.Kernel
import Canon.Bridge.Proofs.TorusTheorem.Homology.Groups
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Lemmas.Manifold3.Hyperbolisation.ReductionQuotient
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece
import Canon.Manifold3.Hyperbolisation.Proofs.ReductionCover

/-!
# Classes with finitely generated kernel on a manifold bounded by tori

Such a class is non-trivial on every boundary torus: if the kernel has `d` generators, the group
of the cyclic cover with `d + 2` sheets has `d + 1`, while a torus on which the class vanishes
lifts to `d + 2` boundary tori of that cover, and by half lives a group needs as many generators
as there are boundary tori.  So the fibre has boundary and the kernel is free.  If no boundary
group has finite index, the free group has rank at least two and gives the finite quotient in
which every abelian subgroup has index at least three.

## Main results

* `Manifold3.exists_ne_one_on_torus_of_fg_ker`
* `Manifold3.isFreeGroup_ker_of_fg`
* `Manifold3.exists_normal_finiteIndex_of_fg_ker`
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

/-- A non-trivial homomorphism to the integers has the kernel of a surjective one. -/
theorem MonoidHom.exists_surjective_int {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (h : φ ≠ 1) : ∃ ψ : G →* Multiplicative ℤ, Surjective ψ ∧ ψ.ker = φ.ker := by
  obtain ⟨d, hd⟩ := (inferInstance : IsCyclic φ.range).exists_generator
  have hd1 : d ≠ 1 := fun h1 => h (MonoidHom.ext fun x => by
    obtain ⟨n, hn⟩ := hd ⟨φ x, x, rfl⟩
    rw [h1] at hn
    exact (congrArg Subtype.val hn).symm.trans (by simp))
  let e : Multiplicative ℤ ≃* φ.range := MulEquiv.ofBijective (zpowersHom _ d)
    ⟨(injective_iff_map_eq_one _).2 fun n hn => by
      have h1 : n.toAdd * (d : Multiplicative ℤ).toAdd = 0 := by
        have := congrArg (fun z : φ.range => (z : Multiplicative ℤ).toAdd) hn
        simpa using this
      refine Multiplicative.toAdd.injective ((mul_eq_zero.1 h1).resolve_right fun h2 => hd1 ?_)
      exact Subtype.ext (Multiplicative.toAdd.injective h2),
    fun z => by
      obtain ⟨n, hn⟩ := hd z
      exact ⟨Multiplicative.ofAdd n, hn⟩⟩
  exact ⟨e.symm.toMonoidHom.comp φ.rangeRestrict, e.symm.surjective.comp φ.rangeRestrict_surjective,
    by ext x; simp [MonoidHom.mem_ker]⟩

/-- Let a homomorphism onto the integers have cyclic kernel.  A subgroup which meets the kernel
non-trivially and is not contained in it has finite index. -/
theorem MonoidHom.finiteIndex_of_isCyclic_ker {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Surjective φ) [IsCyclic φ.ker] (P : Subgroup G) {g h : G} (hg : g ∈ P) (hgφ : φ g ≠ 1)
    (hh : h ∈ P) (hhφ : φ h = 1) (hh1 : h ≠ 1) : P.FiniteIndex := by
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨c, hc⟩ := (inferInstance : IsCyclic φ.ker).exists_generator
  obtain ⟨m, hm⟩ := hc ⟨h, hhφ⟩
  have hm' : (c : G) ^ m = h := congrArg Subtype.val hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hh1 (hm'.symm.trans (zpow_zero _))
  set n := (φ g).toAdd with hn
  have hn0 : n ≠ 0 := fun h0 => hgφ (Multiplicative.toAdd.injective h0)
  have key : ∀ x : G, ∃ (i : Fin n.natAbs) (r : Fin m.natAbs),
      (x : G ⧸ P) = ((t ^ (i : ℕ) * (c : G) ^ (r : ℕ) : G) : G ⧸ P) := fun x => by
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (φ x).toAdd hn0)
    have hilt : i < n.natAbs := by
      have := Int.emod_lt_abs (φ x).toAdd hn0
      rw [hi, Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have hk : (t ^ i)⁻¹ * x * g ^ (-((φ x).toAdd / n)) ∈ φ.ker := by
      refine Multiplicative.toAdd.injective ?_
      have hx := Int.emod_add_mul_ediv (φ x).toAdd n
      have hi' : ((φ x).toAdd % n) = (i : ℤ) := by simpa using hi
      simp [map_mul, map_inv, map_pow, map_zpow, ht, ← hn]
      nlinarith
    obtain ⟨k, hk'⟩ := hc ⟨_, hk⟩
    have hk'' : (c : G) ^ k = (t ^ i)⁻¹ * x * g ^ (-((φ x).toAdd / n)) := congrArg Subtype.val hk'
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hm0)
    have hrlt : r < m.natAbs := by
      have := Int.emod_lt_abs k hm0
      rw [hr, Int.abs_eq_natAbs] at this
      exact_mod_cast this
    refine ⟨⟨i, hilt⟩, ⟨r, hrlt⟩, QuotientGroup.eq.2 ?_⟩
    have hsplit : (c : G) ^ r = (c : G) ^ k * h ^ (-(k / m)) := by
      rw [← hm', ← zpow_mul, ← zpow_add, ← zpow_natCast]
      refine congrArg _ ?_
      have := Int.emod_add_mul_ediv k m
      have hr' : k % m = (r : ℤ) := by simpa using hr
      nlinarith
    show x⁻¹ * (t ^ i * (c : G) ^ r) ∈ P
    rw [hsplit, hk'']
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
    exact P.mul_mem (P.zpow_mem hg _) (P.zpow_mem hh _)
  have : Finite (G ⧸ P) := Finite.of_surjective
    (fun q : Fin n.natAbs × Fin m.natAbs => ((t ^ (q.1 : ℕ) * (c : G) ^ (q.2 : ℕ) : G) : G ⧸ P))
    fun z => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨i, r, h⟩ := key x
      exact ⟨(i, r), h.symm⟩
  exact Subgroup.finiteIndex_of_finite_quotient

/-- If the kernel of a homomorphism onto the integers is generated by `d` elements, the preimage
of a cyclic subgroup is generated by `d + 1`. -/
theorem MonoidHom.exists_closure_comap_zpowers {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Surjective φ) {S : Finset G} (hS : Subgroup.closure (S : Set G) = φ.ker)
    (n : Multiplicative ℤ) :
    ∃ T : Finset G, T.card ≤ S.card + 1 ∧
      Subgroup.closure (T : Set G) = (Subgroup.zpowers n).comap φ := by
  classical
  obtain ⟨t, rfl⟩ := hφ n
  refine ⟨insert t S, Finset.card_insert_le _ _, ?_⟩
  rw [Finset.coe_insert, insert_eq, Subgroup.closure_union, hS, ← Subgroup.zpowers_eq_closure,
    ← MonoidHom.map_zpowers, Subgroup.comap_map_eq]

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

omit [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- The component of the boundary at a point of one of the tori lies in that torus. -/
theorem BoundaryTori.connectedComponentIn_subset {k : ℕ} (τ : BoundaryTori M k) (i : Fin k)
    {y : M} (hy : y ∈ range (τ.torus i)) :
    connectedComponentIn (TopManifold.boundary 3 M) y ⊆ range (τ.torus i) := by
  have hcl : ∀ j, IsClosed (range (τ.torus j)) := fun j =>
    (isCompact_range (τ.isEmbedding j).continuous).isClosed
  have hsub : connectedComponentIn (TopManifold.boundary 3 M) y ⊆
      range (τ.torus i) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin k)), range (τ.torus j) := by
    refine (_root_.connectedComponentIn_subset _ _).trans fun z hz => ?_
    rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_biUnion hji hj)
  have hdisj : Disjoint (range (τ.torus i)) (⋃ j ∈ ({i}ᶜ : Set (Fin k)), range (τ.torus j)) :=
    disjoint_iUnion₂_right.2 fun j hj => τ.disjoint (Ne.symm hj)
  have hyA : y ∈ TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range]
    exact mem_iUnion.2 ⟨i, hy⟩
  intro z hz
  refine (hsub hz).resolve_right fun hz' => ?_
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (hcl i) ((toFinite _).isClosed_biUnion fun j _ => hcl j) hsub
    ⟨y, mem_connectedComponentIn hyA, hy⟩ ⟨z, hz, hz'⟩
  exact disjoint_left.1 hdisj hw hw'

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A loop of the boundary at a point of a torus that is a union of components is one of the
torus. -/
theorem exists_map_eq_of_component {A : Set M} (f : C(Circle × Circle, M)) (hf : IsEmbedding f)
    {z : Circle × Circle} (hz : f z ∈ A) (hcomp : connectedComponentIn A (f z) ⊆ range f)
    (l : FundamentalGroup A ⟨f z, hz⟩) :
    ∃ δ : FundamentalGroup (Circle × Circle) z,
      map f z δ = map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) ⟨f z, hz⟩ l := by
  induction l using Path.Homotopic.Quotient.ind with | mk l =>
  have hl : ∀ t, (l t : M) ∈ range f := fun t => hcomp
    ((isPreconnected_range (l.continuous.subtype_val)).subset_connectedComponentIn
      ⟨0, by simp⟩ (range_subset_iff.2 fun s => (l s).2) ⟨t, rfl⟩)
  let T := hf.toHomeomorph
  have hT : ∀ t, f (T.symm ⟨l t, hl t⟩) = l t := fun t =>
    congrArg Subtype.val (T.apply_symm_apply ⟨l t, hl t⟩)
  refine ⟨Path.Homotopic.Quotient.mk ⟨⟨fun t => T.symm ⟨l t, hl t⟩, by fun_prop⟩,
    hf.injective ((hT 0).trans (by simp)), hf.injective ((hT 1).trans (by simp))⟩, ?_⟩
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hT))

variable (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
  (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
  (hinj : IsPi1Injective (TopManifold.boundary 3 M))

omit [SecondCountableTopology M] in
include hor htori in
/-- **A class with finitely generated kernel is non-trivial on every boundary torus.** -/
theorem exists_ne_one_on_torus_of_fg_ker {x : M} {φ : FundamentalGroup M x →* Multiplicative ℤ}
    (hφ : Surjective φ) (hfg : φ.ker.FG) (f : C(Circle × Circle, M)) (hf : IsEmbedding f)
    (hfA : range f ⊆ TopManifold.boundary 3 M)
    (hcomp : ∀ y ∈ range f, connectedComponentIn (TopManifold.boundary 3 M) y ⊆ range f)
    (z : Circle × Circle) (q : Path x (f z)) :
    ∃ δ : FundamentalGroup (Circle × Circle) z,
      φ ((fundamentalGroupMulEquivOfPath q).symm (map f z δ)) ≠ 1 := by
  by_contra! h
  obtain ⟨S, hS⟩ := hfg
  -- the cyclic cover with more sheets than its group has generators
  let n : ℕ := S.card + 2
  set N := (Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ))).comap φ with hN
  have hindex : N.index = n := by
    rw [hN, Subgroup.index_comap_of_surjective _ hφ, show Subgroup.zpowers (Multiplicative.ofAdd
      (n : ℤ)) = (AddSubgroup.zmultiples (n : ℤ)).toSubgroup from rfl, AddSubgroup.index_toSubgroup,
      Int.index_zmultiples, Int.natAbs_natCast]
  have : N.FiniteIndex := ⟨by rw [hindex]; omega⟩
  have : N.Normal := Subgroup.Normal.comap inferInstance φ
  obtain ⟨M', _, _, _, p, x', rfl, _, _, _, _, hp, -, hfin, hld, hrange, hpinj⟩ :=
    exists_finite_cover_of_normal x N
  have hmap : FundamentalGroup.mapOfEq p rfl = FundamentalGroup.map p x' :=
    MonoidHom.ext fun g => by simp [FundamentalGroup.mapOfEq]
  rw [hmap] at hrange hpinj
  obtain ⟨o⟩ : Manifold.IsOrientableB (𝓡∂ 3) M' :=
    hor.elim fun o => Manifold.nonempty_orientation_of_isLocalDiffeomorph hld o
  obtain ⟨k, τ, hτ⟩ := exists_boundaryTori (hasToroidalBoundary_of_isCoveringMap hp hfin htori)
  -- its tori over the given one
  let a : TopManifold.boundary 3 M := ⟨f z, hfA ⟨z, rfl⟩⟩
  have hP : peripheralSubgroupB (TopManifold.boundary 3 M) a q.symm ≤ N := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    obtain ⟨δ, hδ⟩ := exists_map_eq_of_component f hf a.2 (hcomp _ ⟨z, rfl⟩) l
    have hl : φ (fundamentalGroupMulEquivOfPath q.symm (map ⟨((↑) : TopManifold.boundary 3 M → M),
        continuous_subtype_val⟩ a l)) = 1 := by
      have h1 := fundamentalGroupMulEquivOfPath_symm_apply q
        ((fundamentalGroupMulEquivOfPath q).symm (map f z δ))
      rw [MulEquiv.apply_symm_apply] at h1
      exact (congrArg φ ((congrArg _ hδ.symm).trans h1)).trans (h δ)
    rw [hN, Subgroup.mem_comap]
    exact hl ▸ one_mem _
  obtain ⟨g, hg⟩ := hp.exists_pairwise_not_joined_preimage (A := TopManifold.boundary 3 M)
    (a := a) q.symm (N := N) hrange.le
  have hpre : p ⁻¹' TopManifold.boundary 3 M = TopManifold.boundary 3 M' :=
    Set.ext fun y => TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph y
  rw [← sup_eq_left.2 hP] at hindex
  have : (N ⊔ peripheralSubgroupB (TopManifold.boundary 3 M) a q.symm).FiniteIndex :=
    ⟨by rw [hindex]; omega⟩
  let := Fintype.ofFinite
    (FundamentalGroup M (p x') ⧸ (N ⊔ peripheralSubgroupB (TopManifold.boundary 3 M) a q.symm))
  let e := Homeomorph.setCongr hpre
  have hk := hτ (fun i => e (g i)) fun i j hij hjoin =>
    hg hij (by simpa using hjoin.map e.symm.continuous)
  -- a count of generators
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index, hindex] at hk
  obtain ⟨T, hTS, hT⟩ := φ.exists_closure_comap_zpowers hφ hS (Multiplicative.ofAdd (n : ℤ))
  let E : FundamentalGroup M' x' ≃* Subgroup.closure (T : Set (FundamentalGroup M (p x'))) :=
    (MonoidHom.ofInjective hpinj).trans (MulEquiv.subgroupCongr (hrange.trans hT.symm))
  have : Group.FG (FundamentalGroup M' x') :=
    Group.fg_of_surjective (f := E.symm.toMonoidHom) E.symm.surjective
  have hr := τ.le_rank_fundamentalGroup o x'
  rw [Group.rank_congr E] at hr
  have := Subgroup.rank_closure_finset_le_card T
  omega

include hor hirr htori hne hinj

/-- The fundamental group has no torsion. -/
theorem eq_one_of_pow_eq_one_of_hasToroidalBoundary {x : M} (g : FundamentalGroup M x) (k : ℕ)
    (hk : 0 < k) (h : g ^ k = 1) : g = 1 := by
  by_contra hg
  exact TorusTheorem.not_isOfFinOrder
    (isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj) hg
    (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, h⟩)

/-- A finitely generated kernel of a surjective class is free. -/
theorem isFreeGroup_ker_of_fg {x : M} {φ : FundamentalGroup M x →* Multiplicative ℤ}
    (hφ : Surjective φ) (hfg : φ.ker.FG) : IsFreeGroup φ.ker := by
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  have hbd := (TopManifold.IsTopologicalManifold.ofOther
    hX.isOrientableManifold.1).boundary_eq_other
  obtain ⟨k, τ, -⟩ := exists_boundaryTori htori
  obtain ⟨C, y, hy, q, hC, hCp, hinjC, -, hstab, -, himg⟩ := exists_fibre_surface hirr hφ hfg
  have hmeet : (C ∩ Canon.manifoldBoundary 3 M).Nonempty := by
    by_contra hempty
    obtain ⟨i⟩ : Nonempty (Fin k) := by
      obtain ⟨b, hb⟩ := hne
      rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range] at hb
      exact ⟨(mem_iUnion.1 hb).choose⟩
    let f : C(Circle × Circle, M) := ⟨τ.torus i, (τ.isEmbedding i).continuous⟩
    have hfA : range f ⊆ TopManifold.boundary 3 M := by
      rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range]
      exact subset_iUnion (fun j => range (τ.torus j)) i
    have hfC : ∀ w, f w ∈ Cᶜ := fun w hw => hempty ⟨f w, hw, hbd ▸ hfA ⟨w, rfl⟩⟩
    have := (TopManifold.IsTopologicalManifold.of_chartedSpace :
      TopManifold.IsTopologicalManifold 3 M).pathConnectedSpace
    let r : Path x (f (1, 1)) := PathConnectedSpace.somePath _ _
    obtain ⟨δ, hδ⟩ := exists_ne_one_on_torus_of_fg_ker hor htori hφ hfg f
      (τ.isEmbedding i) hfA (fun y hy => τ.connectedComponentIn_subset i hy) (1, 1) r
    set g := (fundamentalGroupMulEquivOfPath r).symm (map f (1, 1) δ) with hg
    have hmem : g • Canon.Piece.of (hfC (1, 1)) (qmk r) =
        Canon.Piece.of (hfC (1, 1)) (qmk r) := by
      rw [Canon.Piece.smul_mk_eq_iff]
      let j : C(Circle × Circle, ↥Cᶜ) := ⟨fun w => ⟨f w, hfC w⟩, f.continuous.subtype_mk _⟩
      refine ⟨map j (1, 1) δ, ?_⟩
      apply (fundamentalGroupMulEquivOfPath r).injective
      rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.apply_symm_apply, hg, MulEquiv.apply_symm_apply]
      induction δ using Path.Homotopic.Quotient.ind with | mk l => rfl
    have hk := hstab (Canon.Piece.of (hfC (1, 1)) (qmk r)) ▸
      MulAction.mem_stabilizer_iff.2 hmem
    exact hδ hk
  have hfree : IsFreeGroup (FundamentalGroup C ⟨y, hy⟩) := hC.isFreeGroup_fundamentalGroup
    (fun z hz => by rwa [hCp.isConnected.isPreconnected.connectedComponentIn hz]) _
  let ι : C(C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Injective ((fundamentalGroupMulEquivOfPath q).symm.toMonoidHom.comp (map ι ⟨y, hy⟩)) :=
    (fundamentalGroupMulEquivOfPath q).symm.injective.comp (hinjC _)
  exact IsFreeGroup.ofMulEquiv ((MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr himg))

/-- **The finite quotient of a fibred manifold.**  If no boundary group has finite index and some
surjective class has finitely generated kernel, there is a normal subgroup `N` of finite index
with `N ⊔ P` of index at least three for every abelian subgroup `P`. -/
theorem exists_normal_finiteIndex_of_fg_ker
    (hnv : ¬ NormalSurfaces.TorusUniqueness.IsVirtuallyBoundary M) {x : M}
    {φ : FundamentalGroup M x →* Multiplicative ℤ} (hφ : Surjective φ) (hfg : φ.ker.FG) :
    ∃ N : Subgroup (FundamentalGroup M x), N.Normal ∧ N.FiniteIndex ∧
      ∀ P : Subgroup (FundamentalGroup M x), IsMulCommutative P → 3 ≤ (N ⊔ P).index := by
  have := isFreeGroup_ker_of_fg hor hirr htori hne hinj hφ hfg
  have : Group.FG φ.ker := (Group.fg_iff_subgroup_fg _).2 hfg
  let e := IsFreeGroup.toFreeGroup φ.ker
  rcases subsingleton_or_nontrivial (IsFreeGroup.Generators φ.ker) with hs | ⟨a, b, hab⟩
  swap
  · obtain ⟨g, hg⟩ := FreeGroup.exists_surjective_alternatingGroup hab
    exact φ.exists_normal_finiteIndex_three_le_index hφ (g.comp e.toMonoidHom)
      (hg.comp e.surjective)
  exfalso
  have : IsCyclic φ.ker := by
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators φ.ker) with h | ⟨⟨i⟩⟩
    · have : Subsingleton φ.ker := e.toEquiv.subsingleton
      exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    · have : Unique (IsFreeGroup.Generators φ.ker) := uniqueOfSubsingleton i
      exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  obtain ⟨k, τ, -⟩ := exists_boundaryTori htori
  obtain ⟨i⟩ : Nonempty (Fin k) := by
    obtain ⟨b, hb⟩ := hne
    rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range] at hb
    exact ⟨(mem_iUnion.1 hb).choose⟩
  let f : C(Circle × Circle, M) := ⟨τ.torus i, (τ.isEmbedding i).continuous⟩
  have hfA : range f ⊆ TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range]
    exact subset_iUnion (fun j => range (τ.torus j)) i
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  have hbd := (TopManifold.IsTopologicalManifold.ofOther
    hX.isOrientableManifold.1).boundary_eq_other
  have := (TopManifold.IsTopologicalManifold.of_chartedSpace :
    TopManifold.IsTopologicalManifold 3 M).pathConnectedSpace
  let r : Path x (f (1, 1)) := PathConnectedSpace.somePath _ _
  obtain ⟨δ, hδ⟩ := exists_ne_one_on_torus_of_fg_ker hor htori hφ hfg f
    (τ.isEmbedding i) hfA (fun y hy => τ.connectedComponentIn_subset i hy) (1, 1) r
  let a : Canon.manifoldBoundary 3 M := ⟨f (1, 1), hbd ▸ hfA ⟨_, rfl⟩⟩
  let fB : C(Circle × Circle, Canon.manifoldBoundary 3 M) :=
    ⟨fun w => ⟨f w, hbd ▸ hfA ⟨w, rfl⟩⟩, f.continuous.subtype_mk _⟩
  let ι : FundamentalGroup (Canon.manifoldBoundary 3 M) a →* FundamentalGroup M x :=
    (fundamentalGroupMulEquivOfPath r).symm.toMonoidHom.comp
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) a)
  have hι : Injective ι :=
    (fundamentalGroupMulEquivOfPath r).symm.injective.comp (hX.isPi1Injective a)
  obtain ⟨E⟩ := hX.nonempty_mulEquiv a
  -- a non-trivial element of the torus in the kernel
  obtain ⟨u, hu1, hu⟩ : ∃ u, u ≠ 1 ∧ φ (ι u) = 1 := by
    set u₀ := E.symm (Multiplicative.ofAdd (1, 0)) with hu₀
    set v₀ := E.symm (Multiplicative.ofAdd (0, 1)) with hv₀
    set m := (φ (ι u₀)).toAdd with hm
    set n := (φ (ι v₀)).toAdd with hn
    by_cases hm0 : m = 0
    · refine ⟨u₀, fun h => ?_, Multiplicative.toAdd.injective hm0⟩
      have := congrArg E h
      rw [map_one, hu₀, MulEquiv.apply_symm_apply] at this
      simp at this
    · refine ⟨u₀ ^ n * v₀ ^ (-m), fun h => hm0 ?_, Multiplicative.toAdd.injective ?_⟩
      · have := congrArg E h
        rw [map_one, map_mul, map_zpow, map_zpow, hu₀, hv₀, MulEquiv.apply_symm_apply,
          MulEquiv.apply_symm_apply] at this
        simpa using congrArg (fun w => w.toAdd.2) this
      · rw [map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow]
        rw [toAdd_mul, toAdd_zpow, toAdd_zpow, ← hm, ← hn, toAdd_one, smul_eq_mul, smul_eq_mul]
        ring
  have hmem : (fundamentalGroupMulEquivOfPath r).symm (map f (1, 1) δ) ∈ ι.range := by
    refine ⟨map fB (1, 1) δ, congrArg (fundamentalGroupMulEquivOfPath r).symm ?_⟩
    induction δ using Path.Homotopic.Quotient.ind with | mk l => rfl
  have hfin := φ.finiteIndex_of_isCyclic_ker hφ ι.range hmem hδ ⟨u, rfl⟩ hu
    fun h => hu1 (hι (h.trans (map_one ι).symm))
  refine hnv ⟨a, ⟨?_⟩⟩
  have h1 := hfin.index_ne_zero
  rw [MonoidHom.range_comp] at h1
  rwa [← Subgroup.index_map_equiv _ (fundamentalGroupMulEquivOfPath r).symm]

end Manifold3
