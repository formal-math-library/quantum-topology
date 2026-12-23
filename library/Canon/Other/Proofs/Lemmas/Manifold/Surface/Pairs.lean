import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup

/-!
# Pairs in the fundamental group of an oriented surface

The fundamental group of a connected oriented surface without boundary is torsion-free and two of
its elements that do not commute generate a free group on them. For a compact surface the group
is free or a surface group. In a non-compact one finitely many loops and homotopies lie in a
compact domain with boundary, whose group is free, so that a relation between them holds there;
in particular a finitely presented group of a non-compact surface is free.

## Main results

* `Canon.bijective_map_val_of_connectedComponent_subset`: the group at a point sees its component;
* `Canon.isMulTorsionFree_and_noncommutingPairsFree_of_surface`;
* `Canon.inCyclic_of_commute_of_noncompact_surface`;
* `Canon.isFreeGroup_of_noncompact_surface_of_presentation`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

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

/-- The fundamental group at a point sees only the component of the point. -/
theorem bijective_map_val_of_connectedComponent_subset (hx : x ∈ L)
    (hL : connectedComponent x ⊆ L) :
    Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)) ⟨x, hx⟩) := by
  change Function.Bijective (FundamentalGroup.map (incl L) ⟨x, hx⟩)
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨C, -, hC, hxC, H⟩ := exists_forall_map_inclusion_eq_one hx ha
    have h := H L subset_rfl ((hC.isPreconnected.subset_connectedComponent hxC).trans hL)
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    exact h
  · obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    refine exists_map_incl_eq hx p ((IsPreconnected.subset_connectedComponent ?_ ?_).trans hL)
    · exact (isConnected_range p.continuous).isPreconnected
    · exact ⟨0, p.source⟩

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

/-- The fundamental group of a non-compact connected surface without boundary is free if it has a
finite presentation: its generators and relations hold in a compact domain, so it embeds in the
group of the domain. -/
theorem isFreeGroup_of_noncompact_surface_of_presentation [NoncompactSpace X]
    (hE : Module.finrank ℝ E = 2) (hint : ∀ y : X, I.IsInteriorPoint y) {x : X} {ι : Type*}
    [Finite ι] {rels : Set (FreeGroup ι)} (hrels : rels.Finite)
    (e : FundamentalGroup X x ≃* PresentedGroup rels) :
    IsFreeGroup (FundamentalGroup X x) := by
  have hgen : ∀ i : ι, ∃ p : Path x x,
      FundamentalGroup.fromPath ⟦p⟧ = e.symm (PresentedGroup.of i) := fun i =>
    Path.Homotopic.Quotient.mk_surjective _
  choose p hp using hgen
  -- the generators lie in a compact connected set
  set C₀ : Set X := {x} ∪ ⋃ i, range (p i) with hC₀
  have hx₀ : x ∈ C₀ := Or.inl rfl
  have hC₀c : IsCompact C₀ :=
    isCompact_singleton.union (isCompact_iUnion fun i => isCompact_range (p i).continuous)
  have hpath : ∀ i, range (p i) ⊆ C₀ := fun i =>
    (subset_iUnion (fun j => range (p j)) i).trans subset_union_right
  have hC₀' : IsConnected C₀ := by
    refine ⟨⟨x, hx₀⟩, isPreconnected_of_forall x fun y hy => ?_⟩
    rcases hy with rfl | hy
    · exact ⟨{y}, by simpa using hx₀, rfl, rfl, isPreconnected_singleton⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨range (p i), hpath i, ⟨0, (p i).source⟩, hi,
        (isConnected_range (p i).continuous).isPreconnected⟩
  choose a ha using fun i => exists_map_incl_eq hx₀ (p i) (hpath i)
  have hai : ∀ i, FundamentalGroup.map (incl C₀) ⟨x, hx₀⟩ (a i) = e.symm (PresentedGroup.of i) :=
    fun i => (ha i).trans (hp i)
  have hF : ∀ w : FreeGroup ι, FundamentalGroup.map (incl C₀) ⟨x, hx₀⟩ (FreeGroup.lift a w) =
      e.symm (PresentedGroup.mk rels w) :=
    DFunLike.congr_fun (f := (FundamentalGroup.map (incl C₀) ⟨x, hx₀⟩).comp (FreeGroup.lift a))
      (g := e.symm.toMonoidHom.comp (PresentedGroup.mk rels))
      (FreeGroup.ext_hom _ _ fun i => by simp [hai, PresentedGroup.of]; rfl)
  -- a larger one carries the relations
  have : Finite rels := hrels.to_subtype
  choose C hCc hC hxC H using fun r : rels =>
    exists_forall_map_inclusion_eq_one hx₀ (a := FreeGroup.lift a r.1)
      (by rw [hF, PresentedGroup.one_of_mem r.2, map_one]; rfl)
  have hT : IsConnected (C₀ ∪ ⋃ r, C r) := by
    refine ⟨⟨x, Or.inl hx₀⟩, isPreconnected_of_forall x fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact ⟨C₀, subset_union_left, hx₀, hy, hC₀'.isPreconnected⟩
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hy
      exact ⟨C r, (subset_iUnion C r).trans subset_union_right, hxC r, hr, (hC r).isPreconnected⟩
  obtain ⟨L, hxL, -, -, hTL, hfree⟩ := exists_freeDomain hE hint x _
    (hC₀c.union (isCompact_iUnion hCc)) hT (Or.inl hx₀)
  set j := FundamentalGroup.map (ContinuousMap.mk
    (inclusion (subset_union_left.trans hTL)) (continuous_inclusion _)) ⟨x, hx₀⟩
  have hs : ∀ r ∈ rels, FreeGroup.lift (j ∘ a) r = 1 := fun r hr => by
    rw [show FreeGroup.lift (j ∘ a) r = j (FreeGroup.lift a r) from
      (DFunLike.congr_fun (f := j.comp (FreeGroup.lift a)) (FreeGroup.ext_hom _ _ fun i => by simp)
        r).symm]
    exact H ⟨r, hr⟩ L _ (((subset_iUnion C ⟨r, hr⟩).trans subset_union_right).trans hTL)
  set s := (PresentedGroup.toGroup hs).comp e.toMonoidHom
  have hsec : (FundamentalGroup.map (incl L) ⟨x, hxL⟩).comp (PresentedGroup.toGroup hs) =
      e.symm.toMonoidHom := PresentedGroup.ext fun i => by
    show FundamentalGroup.map (incl L) ⟨x, hxL⟩ _ = e.symm (PresentedGroup.of i)
    rw [PresentedGroup.toGroup.of, Function.comp_apply, ← hai i]
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (a i)
    rw [← hq]
    rfl
  have hinj : Function.Injective s := fun u v huv => by
    have h := congrArg (FundamentalGroup.map (incl L) ⟨x, hxL⟩) huv
    have key : ∀ w, FundamentalGroup.map (incl L) ⟨x, hxL⟩ (s w) = w := fun w =>
      (DFunLike.congr_fun hsec (e w)).trans (e.symm_apply_apply w)
    rwa [key, key] at h
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj).symm

end Canon
