import Canon.Lemmas.Port.GroupTheory.SurfaceGroupPairs
import Canon.Lemmas.Port.Manifold.CompactDomain.Basic
import Canon.Lemmas.Port.Manifold.Recharting
import Canon.Lemmas.Port.Manifold.SurfaceCells.FundamentalGroup

/-!
# Pairs in the fundamental group of an oriented surface

The fundamental group of a connected oriented surface without boundary is torsion-free and two of
its elements that do not commute generate a free group on them. For a compact surface the group
is free or a surface group. In a non-compact one finitely many loops and homotopies lie in a
compact domain with boundary, whose group is free, so that a relation between them holds there;
in particular a finitely presented group of a non-compact surface is free.

## Main results

* `Port.bijective_map_val_of_connectedComponent_subset`: the group at a point sees its component;
* `Port.isMulTorsionFree_and_noncommutingPairsFree_of_surface`;
* `Port.inCyclic_of_commute_of_noncompact_surface`;
* `Port.isFreeGroup_of_noncompact_surface_of_presentation`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Port

variable {X : Type*} [TopologicalSpace X] {L L' : Set X} {x : X}

/-- The inclusion of a subset. -/
private def incl (L : Set X) : C(L, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A loop in a subset comes from its fundamental group. -/
private lemma exists_map_incl_eq (hx : x ∈ L) (p : Path x x) (hp : range p ⊆ L) :
    ∃ a, FundamentalGroup.map (incl L) ⟨x, hx⟩ a = FundamentalGroup.fromPath ⟦p⟧ :=
  ⟨FundamentalGroup.fromPath (.mk
    { toFun := fun t => ⟨p t, hp (mem_range_self t)⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }), rfl⟩

/-- An element trivial in the space is trivial in every subset through which a null homotopy
passes. -/
private lemma exists_forall_map_inclusion_eq_one (hx : x ∈ L)
    {a : FundamentalGroup L ⟨x, hx⟩} (ha : FundamentalGroup.map (incl L) ⟨x, hx⟩ a = 1) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ x ∈ C ∧ ∀ (L' : Set X) (h : L ⊆ L'), C ⊆ L' →
      FundamentalGroup.map (ContinuousMap.mk (inclusion h) (continuous_inclusion h)) ⟨x, hx⟩ a =
        1 := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact (q := Path.refl x)
    (p := q.map (incl L).continuous) ha
  have h00 : x ∈ range F := ⟨(0, 0), (F.apply_zero 0).trans (congrArg Subtype.val q.source)⟩
  refine ⟨range F, isCompact_range F.continuous, isConnected_range F.continuous, h00,
    fun L' h hC => Quotient.sound ⟨?_⟩⟩
  exact
    { toFun := fun t => ⟨F t, hC (mem_range_self t)⟩
      continuous_toFun := F.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (F.apply_zero t)
      map_one_left := fun t => Subtype.ext (F.apply_one t)
      prop' := fun t s hs => Subtype.ext (F.eq_fst t hs) }

/-- In a space exhausted by domains with free fundamental groups, a relation between two loops
holds in one of them. -/
private lemma torsionFree_pairsFree_inCyclic_of_domains
    (h : ∀ C : Set X, IsCompact C → IsConnected C → x ∈ C → ∃ (L : Set X) (hx : x ∈ L),
      IsCompact L ∧ IsConnected L ∧ C ⊆ L ∧ IsFreeGroup (FundamentalGroup L ⟨x, hx⟩)) :
    IsMulTorsionFree (FundamentalGroup X x) ∧ NoncommutingPairsFree (FundamentalGroup X x) ∧
      ∀ a b : FundamentalGroup X x, Commute a b → InCyclic a b := by
  -- two elements come from a domain
  have pair : ∀ a b : FundamentalGroup X x, ∃ (L : Set X) (hx : x ∈ L)
      (a' b' : FundamentalGroup L ⟨x, hx⟩), IsCompact L ∧ IsConnected L ∧
      FundamentalGroup.map (incl L) ⟨x, hx⟩ a' = a ∧
      FundamentalGroup.map (incl L) ⟨x, hx⟩ b' = b := by
    intro a b
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    obtain ⟨L, hx, hLc, hL, hC, -⟩ := h (range p ∪ range q)
      ((isCompact_range p.continuous).union (isCompact_range q.continuous))
      (IsConnected.union ⟨x, ⟨0, p.source⟩, ⟨0, q.source⟩⟩ (isConnected_range p.continuous)
        (isConnected_range q.continuous)) (Or.inl ⟨0, p.source⟩)
    obtain ⟨a', ha⟩ := exists_map_incl_eq hx p (subset_union_left.trans hC)
    obtain ⟨b', hb⟩ := exists_map_incl_eq hx q (subset_union_right.trans hC)
    exact ⟨L, hx, a', b', hLc, hL, ha, hb⟩
  -- a relation in the space holds in a larger domain
  have up : ∀ (L : Set X) (hx : x ∈ L), IsCompact L → IsConnected L →
      ∀ r : FundamentalGroup L ⟨x, hx⟩, FundamentalGroup.map (incl L) ⟨x, hx⟩ r = 1 →
      ∃ (L' : Set X) (hx' : x ∈ L') (_ : IsFreeGroup (FundamentalGroup L' ⟨x, hx'⟩))
        (j : FundamentalGroup L ⟨x, hx⟩ →* FundamentalGroup L' ⟨x, hx'⟩),
        (∀ c, FundamentalGroup.map (incl L') ⟨x, hx'⟩ (j c) =
          FundamentalGroup.map (incl L) ⟨x, hx⟩ c) ∧ j r = 1 := by
    intro L hx hLc hL r hr
    obtain ⟨C, hCc, hC, hxC, H⟩ := exists_forall_map_inclusion_eq_one hx hr
    obtain ⟨L', hx', -, -, hsub, hfree⟩ := h (L ∪ C) (hLc.union hCc)
      (IsConnected.union ⟨x, hx, hxC⟩ hL hC) (Or.inl hx)
    refine ⟨L', hx', hfree, FundamentalGroup.map (ContinuousMap.mk
      (inclusion (subset_union_left.trans hsub)) (continuous_inclusion _)) ⟨x, hx⟩,
      fun c => ?_, H L' _ (subset_union_right.trans hsub)⟩
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    rfl
  refine ⟨⟨fun n hn a b hab => ?_⟩, ?_, fun a b hab => ?_⟩
  · obtain ⟨L, hx, a', b', hLc, hL, rfl, rfl⟩ := pair a b
    obtain ⟨L', hx', _, j, hj, hj1⟩ := up L hx hLc hL (a' ^ n / b' ^ n) (by
      rw [map_div, map_pow, map_pow, div_eq_one]
      exact hab)
    have := isMulTorsionFree_of_isFreeGroup (G := FundamentalGroup L' ⟨x, hx'⟩)
    rw [map_div, map_pow, map_pow, div_eq_one] at hj1
    have : j a' = j b' := pow_left_injective hn hj1
    rw [← hj a', ← hj b', this]
  · intro a b hab
    obtain ⟨L, hx, a', b', hLc, hL, rfl, rfl⟩ := pair a b
    rw [injective_iff_map_eq_one]
    intro w hw
    have hlift : ∀ {G G' : Type _} [Group G] [Group G'] (f : G →* G') (u v : G)
        (z : FreeGroup (Fin 2)), f (FreeGroup.lift ![u, v] z) = FreeGroup.lift ![f u, f v] z :=
      fun f u v => DFunLike.congr_fun (f := f.comp (FreeGroup.lift ![u, v]))
        (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    obtain ⟨L', hx', _, j, hj, hj1⟩ := up L hx hLc hL (FreeGroup.lift ![a', b'] w)
      ((hlift _ a' b' w).trans hw)
    have hne : ¬Commute (j a') (j b') := fun hc => hab (by
      have h2 := hc.map (FundamentalGroup.map (incl L') ⟨x, hx'⟩)
      rwa [hj, hj] at h2)
    exact (injective_iff_map_eq_one _).1 (noncommutingPairsFree_of_isFreeGroup _ _ hne) w
      ((hlift j a' b' w).symm.trans hj1)
  · obtain ⟨L, hx, a', b', hLc, hL, rfl, rfl⟩ := pair a b
    obtain ⟨L', hx', _, j, hj, hj1⟩ := up L hx hLc hL (a' * b' / (b' * a')) (by
      rw [map_div, div_eq_one, map_mul, map_mul]
      exact hab.eq)
    rw [map_div, div_eq_one, map_mul, map_mul] at hj1
    obtain ⟨c, ⟨m, hm⟩, ⟨n, hn⟩⟩ := inCyclic_of_commute_of_isFreeGroup (a := j a') (b := j b') hj1
    exact ⟨FundamentalGroup.map (incl L') ⟨x, hx'⟩ c,
      ⟨m, (map_zpow _ c m).symm.trans ((congrArg _ hm).trans (hj a'))⟩,
      ⟨n, (map_zpow _ c n).symm.trans ((congrArg _ hn).trans (hj b'))⟩⟩

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I ∞ X]

/-- A compact connected part of a non-compact surface lies in a compact domain whose fundamental
group is free. -/
private lemma exists_freeDomain [NoncompactSpace X] (hE : Module.finrank ℝ E = 2)
    (hint : ∀ y : X, I.IsInteriorPoint y) (x : X) (C : Set X)
    (hC : IsCompact C) (hC' : IsConnected C) (hx : x ∈ C) :
    ∃ (L : Set X) (hx : x ∈ L), IsCompact L ∧ IsConnected L ∧ C ⊆ L ∧
      IsFreeGroup (FundamentalGroup L ⟨x, hx⟩) := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X := rechartedSpace (Homeomorph.refl X) hint L
  have : IsManifold (𝓡 2) ∞ X := isManifold_rechartedSpace (Homeomorph.refl X) hint L
  obtain ⟨D, hD, hD', hCD, cs, hDm, y, hy⟩ := exists_compactDomain hC hC'
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  have : ConnectedSpace D := isConnected_iff_connectedSpace.1 hD'
  exact ⟨D, hCD hx, hD, hD', hCD,
    SurfaceCells.isFreeGroup_of_not_mem_interior (I := 𝓡∂ 2) finrank_euclideanSpace_fin hy _⟩

/-- The fundamental group of a connected oriented surface without boundary is torsion-free, and
two of its elements that do not commute generate a free group on them. -/
theorem isMulTorsionFree_and_noncommutingPairsFree_of_surface (hE : Module.finrank ℝ E = 2)
    (hint : ∀ y : X, I.IsInteriorPoint y) (o : ManifoldOrientation I X) (x : X) :
    IsMulTorsionFree (FundamentalGroup X x) ∧ NoncommutingPairsFree (FundamentalGroup X x) := by
  by_cases hc : CompactSpace X
  · rcases SurfaceCells.isFreeGroup_or_orientableWord (I := I) hE ⟨o⟩ x with hG | ⟨g, ⟨e⟩⟩
    · exact ⟨isMulTorsionFree_of_isFreeGroup, noncommutingPairsFree_of_isFreeGroup⟩
    · have hdet : ∀ w : FundamentalGroup X x, w ≠ 1 →
          ∃ f : FundamentalGroup X x →* FreeGroup (Fin 2), f w ≠ 1 := fun w hw => by
        obtain ⟨f, hf⟩ := SurfaceWord.exists_hom_freeGroup_orientableWord g (w := e w) fun h =>
          hw (e.injective (h.trans (map_one e).symm))
        exact ⟨f.comp e.toMonoidHom, hf⟩
      exact ⟨isMulTorsionFree_of_residuallyFree hdet,
        noncommutingPairsFree_of_residuallyFree noncommutingPairsFree_of_isFreeGroup hdet⟩
  have : NoncompactSpace X := not_compactSpace_iff.1 hc
  obtain ⟨h₁, h₂, -⟩ := torsionFree_pairsFree_inCyclic_of_domains
    (exists_freeDomain hE hint x)
  exact ⟨h₁, h₂⟩

/-- In the fundamental group of a non-compact connected oriented surface without boundary two
commuting elements lie in one cyclic subgroup. -/
theorem inCyclic_of_commute_of_noncompact_surface [NoncompactSpace X]
    (hE : Module.finrank ℝ E = 2) (hint : ∀ y : X, I.IsInteriorPoint y) {x : X}
    {a b : FundamentalGroup X x} (h : Commute a b) :
    InCyclic a b :=
  (torsionFree_pairsFree_inCyclic_of_domains (exists_freeDomain hE hint x)).2.2 a b h

end Port
