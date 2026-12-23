/-
Loops of a compact piece of a space with virtually abelian fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Transfer
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Loops in compact pieces

If the fundamental group of a connected manifold has an abelian subgroup of finite index, each
compact subset is contained in a larger one whose maps into any space send the loops of the smaller
one, at any of its points, into a finitely generated subgroup with an abelian subgroup of finite
index (`LocalModels.exists_compact_virtuallyAbelian`).  The homotopies that make two loops commute
have compact images, and the connected open sets with compact closure exhaust the manifold.  In
the same way a map that carries the group up to torsion controls whether the loops of a compact
set die in a space without torsion (`LocalModels.exists_compact_null`).
-/

open Set Filter TopologicalSpace

namespace LocalModels

/-- A connected manifold is exhausted by path-connected open sets with compact closure around
any given point. -/
theorem exists_isPathConnected_exhaustion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [PathConnectedSpace X] (x : X) :
    ∃ U : ℕ → Opens X, Monotone U ∧ (∀ y, ∃ n, y ∈ U n) ∧
      ∀ n, x ∈ U n ∧ IsPathConnected (U n : Set X) ∧ ∃ L, IsCompact L ∧ (U n : Set X) ⊆ L := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let C := CompactExhaustion.choice X
  obtain ⟨m, hm⟩ := C.exists_mem x
  have hx : ∀ n, x ∈ interior (C (n + (m + 1))) := fun n =>
    interior_mono (C.subset (by omega)) (C.subset_interior_succ m hm)
  refine ⟨fun n => ⟨pathComponentIn (interior (C (n + (m + 1)))) x,
    isOpen_interior.pathComponentIn x⟩, fun a b hab => ?_, fun y => ?_, fun n =>
    ⟨mem_pathComponentIn_self (hx n), isPathConnected_pathComponentIn (hx n), C (n + (m + 1)),
      C.isCompact _, pathComponentIn_subset.trans interior_subset⟩⟩
  · exact pathComponentIn_mono (interior_mono (C.subset (by omega)))
  · let σ := PathConnectedSpace.somePath x y
    obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact (isCompact_range σ.continuous)
    exact ⟨n, σ, fun t => interior_mono (C.subset (by omega))
      (C.subset_interior_succ n (hn (mem_range_self t)))⟩

/-- A compact set lies, with paths to it from the base point inside a compact set, in the first
piece of an exhaustion by path-connected open sets with compact closure. -/
theorem exists_pieces (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [PathConnectedSpace X] (x : X) {K : Set X} (hK : IsCompact K) :
    ∃ (V : ℕ → Opens X) (L : Set X), Monotone V ∧ (∀ y, ∃ n, y ∈ V n) ∧
      IsPathConnected (V 0 : Set X) ∧ IsCompact L ∧ L ⊆ V 0 ∧ x ∈ L ∧ K ⊆ L ∧
      (∀ n, ∃ W, IsCompact W ∧ (V n : Set X) ⊆ W) ∧ ∀ q ∈ K, JoinedIn L x q := by
  obtain ⟨U, hmono, hcov, hU⟩ := exists_isPathConnected_exhaustion E x
  have hcover : ∀ L : Set X, IsCompact L → ∃ n, L ⊆ U n := fun L hL =>
    hL.elim_directed_cover (fun n => (U n : Set X)) (fun n => (U n).isOpen)
      (fun y _ => mem_iUnion.2 (hcov y)) (Monotone.directed_le fun a b hab => hmono hab)
  obtain ⟨n₀, hn₀⟩ := hcover K hK
  obtain ⟨L₀, hL₀, hUL₀⟩ := (hU n₀).2.2
  obtain ⟨m, hm⟩ := hcover L₀ hL₀
  exact ⟨fun n => U (m + n), L₀, fun a b hab => hmono (by omega),
    fun y => (hcov y).imp fun k hk => hmono (by omega) hk, (hU m).2.1, hL₀, hm,
    hUL₀ (hU n₀).1, hn₀.trans hUL₀, fun n => (hU _).2.2,
    fun q hq => ((hU n₀).2.1.joinedIn x (hU n₀).1 q (hn₀ hq)).mono hUL₀⟩

/-- **Loops in compact pieces.** In a connected manifold whose fundamental group has an abelian
subgroup of finite index every compact set lies in a larger one such that every map of the larger
one sends the loops of the smaller into a finitely generated virtually abelian subgroup. -/
theorem exists_compact_virtuallyAbelian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [ChartedSpace E X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [PathConnectedSpace X] {x : X} (A : Subgroup (FundamentalGroup X x))
    [A.FiniteIndex] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {K : Set X} (hK : IsCompact K) :
    ∃ W, IsCompact W ∧ K ⊆ W ∧ ∀ {M : Type*} [TopologicalSpace M] (f : C(W, M)) (q : W),
      (q : X) ∈ K → ∃ F : Subgroup (FundamentalGroup M (f q)), F.FG ∧
        (∀ δ : Path q q, (∀ t, (δ t : X) ∈ K) →
          FundamentalGroup.map f q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) ∈ F) ∧
        ∃ B : Subgroup F, B.FiniteIndex ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨V, L₀, hVmono, hVcov, hV0, hL₀, hm, hxL, hKL, hVW, hjoin⟩ := exists_pieces E x hK
  have hxV : x ∈ V 0 := hm hxL
  set K₀ : Set (V 0) := Subtype.val ⁻¹' L₀
  have hK₀ : IsCompact K₀ := Subtype.isCompact_iff.2 (by
    rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hm)])
  obtain ⟨N, hN⟩ :=
    (exists_virtuallyAbelian_of_exhaustion E hVmono hVcov hV0 hK₀ ⟨x, hxV⟩ A hA).exists
  obtain ⟨W, hW, hNW⟩ := hVW N
  have hKV : K ⊆ V 0 := hKL.trans hm
  refine ⟨W, hW, fun y hy => hNW (hVmono (Nat.zero_le N) (hKV hy)), fun {M} _ f q hq => ?_⟩
  let f' : C(V N, M) := f.comp ⟨fun z => ⟨z, hNW z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(V 0, V N) := opensMap (hVmono (Nat.zero_le N))
  obtain ⟨F₀, hfg, hmem, B, hB, hBc⟩ := hN (M := M) f'
  -- carry the base point to `q` inside the first piece
  have hJ := hjoin q hq
  let σ : Path (⟨x, hxV⟩ : V 0) ⟨q, hKV hq⟩ :=
    { toFun := fun t => ⟨hJ.somePath t, hm (hJ.somePath_mem t)⟩
      continuous_toFun := hJ.somePath.continuous.subtype_mk _
      source' := Subtype.ext hJ.somePath.source
      target' := Subtype.ext hJ.somePath.target }
  let σ' : Path (f' (j ⟨x, hxV⟩)) (f q) := (σ.map j.continuous).map f'.continuous
  set e := FundamentalGroup.fundamentalGroupMulEquivOfPath σ'
  let ee := F₀.equivMapOfInjective e.toMonoidHom e.injective
  have : Group.FG F₀ := (Group.fg_iff_subgroup_fg F₀).2 hfg
  refine ⟨F₀.map e.toMonoidHom, (Group.fg_iff_subgroup_fg _).1
    (Group.fg_of_surjective (f := ee.toMonoidHom) ee.surjective), fun δ hδ => ?_,
    B.map ee.toMonoidHom, ⟨?_⟩, ?_⟩
  · let δ' : Path (⟨q, hKV hq⟩ : V 0) ⟨q, hKV hq⟩ :=
      { toFun := fun t => ⟨δ t, hKV (hδ t)⟩
        continuous_toFun := (continuous_subtype_val.comp δ.continuous).subtype_mk _
        source' := Subtype.ext (congrArg Subtype.val δ.source :)
        target' := Subtype.ext (congrArg Subtype.val δ.target :) }
    refine ⟨_, hmem (σ.trans (δ'.trans σ.symm)) ?_, ?_⟩
    · simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
      exact ⟨hJ.somePath_mem, fun t => hKL (hδ t), hJ.somePath_mem⟩
    · show e _ = _
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
      show Path.Homotopic.Quotient.trans _ (Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk ((σ.trans (δ'.trans σ.symm)).map (f'.comp j).continuous)) _) =
          Path.Homotopic.Quotient.mk (δ.map f.continuous)
      have hmap : (σ.trans (δ'.trans σ.symm)).map (f'.comp j).continuous =
          σ'.trans ((δ.map f.continuous).trans σ'.symm) := by
        rw [Path.map_trans, Path.map_trans]
        rfl
      simp only [hmap, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
  · rw [Subgroup.index_map_of_bijective ee.bijective]
    exact hB.index_ne_zero
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hBc a ha b hb]

/-- **Loops that die.** Let every element of the fundamental group of a connected manifold have a
positive power in the image of the group of a compact space `T` under a map `c`.  Each compact
set lies in a larger one, containing the range of `c`, such that every map of the larger one into a
space whose groups have no torsion, trivial on the group of `T`, kills the loops of the smaller
one. -/
theorem exists_compact_null (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [ChartedSpace E X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [PathConnectedSpace X] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (c : C(T, X)) (t₀ : T)
    (hpow : ∀ a : FundamentalGroup X (c t₀), ∃ m : ℕ, 0 < m ∧ ∃ b,
      a ^ m = FundamentalGroup.map c t₀ b)
    {K : Set X} (hK : IsCompact K) :
    ∃ W, IsCompact W ∧ K ⊆ W ∧ range c ⊆ W ∧ ∀ {M : Type*} [TopologicalSpace M] (f : C(W, M)),
      (∀ (y : M) (a : FundamentalGroup M y), IsOfFinOrder a → a = 1) →
      (∀ c' : C(T, W), (∀ t, (c' t : X) = c t) →
        ∀ b, FundamentalGroup.map (f.comp c') t₀ b = 1) →
      ∀ (q : W), (q : X) ∈ K → ∀ δ : Path q q, (∀ t, (δ t : X) ∈ K) →
        (δ.map f.continuous).Homotopic (Path.refl _) := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨V, L₀, hVmono, hVcov, hV0, hL₀, hm, hxL, hKL, hVW, hjoin⟩ :=
    exists_pieces E (c t₀) (hK.union (isCompact_range c.continuous))
  have hxV : c t₀ ∈ V 0 := hm hxL
  have : LocallyPathConnectedSpace (V 0) := ChartedSpace.locallyPathConnectedSpace E (V 0)
  have : PathConnectedSpace (V 0) := isPathConnected_iff_pathConnectedSpace.1 hV0
  have hK₀ : IsCompact (Subtype.val ⁻¹' L₀ : Set (V 0)) := Subtype.isCompact_iff.2 (by
    rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hm)])
  obtain ⟨F, hF, hFK⟩ := exists_fg_subgroup_of_isCompact
    (ChartedSpace.semilocallySimplyConnected E (V 0)) hK₀ ⟨c t₀, hxV⟩
  obtain ⟨S, hS⟩ := hF
  let i0 : C(V 0, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let c₁ : C(T, V 0) := ⟨fun t => ⟨c t, hm (hKL (Or.inr (mem_range_self t)))⟩,
    c.continuous.subtype_mk _⟩
  -- the relations of the finitely many generators hold in a piece
  have hrel : ∀ᶠ n in atTop, ∀ s ∈ S, ∃ m : ℕ, 0 < m ∧ ∃ b,
      FundamentalGroup.map (opensMap (hVmono (Nat.zero_le n))) ⟨c t₀, hxV⟩ s ^ m =
        FundamentalGroup.map (opensMap (hVmono (Nat.zero_le n))) ⟨c t₀, hxV⟩
          (FundamentalGroup.map c₁ t₀ b) := by
    refine (eventually_all_finset S).2 fun s _ => ?_
    obtain ⟨m, hm0, b, hb⟩ := hpow (FundamentalGroup.map i0 ⟨c t₀, hxV⟩ s)
    obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective
      (s ^ m * (FundamentalGroup.map c₁ t₀ b)⁻¹ : FundamentalGroup (V 0) ⟨c t₀, hxV⟩)
    have h1 : FundamentalGroup.map i0 ⟨c t₀, hxV⟩
        (s ^ m * (FundamentalGroup.map c₁ t₀ b)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one, hb]
      exact FundamentalGroup.map_comp_apply i0 c₁ t₀ b
    rw [← hη] at h1
    obtain ⟨H⟩ : (η.map i0.continuous).Homotopic (Path.refl (c t₀)) :=
      Path.Homotopic.Quotient.eq.1 h1
    obtain ⟨n₁, hn₁⟩ := (isCompact_range H.continuous).elim_directed_cover
      (fun n => (V n : Set X)) (fun n => (V n).isOpen) (fun y _ => mem_iUnion.2 (hVcov y))
      (Monotone.directed_le fun a b hab => hVmono hab)
    filter_upwards [eventually_ge_atTop n₁] with n hn
    refine ⟨m, hm0, b, ?_⟩
    rw [← map_pow, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← hη]
    exact Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun p => ⟨H p, hVmono hn (hn₁ (mem_range_self p))⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun s => Subtype.ext (H.apply_zero s)
        map_one_left := fun s => Subtype.ext (H.apply_one s)
        prop' := fun t s hs => Subtype.ext (H.eq_fst t hs) }⟩
  obtain ⟨N, hN⟩ := hrel.exists
  obtain ⟨W, hW, hNW⟩ := hVW N
  have hLW : L₀ ⊆ W := fun y hy => hNW (hVmono (Nat.zero_le N) (hm hy))
  refine ⟨W, hW, fun y hy => hLW (hKL (Or.inl hy)), fun y hy => hLW (hKL (Or.inr hy)),
    fun {M} _ f htf hc q hq δ hδ => ?_⟩
  let j : C(V 0, W) := ⟨fun z => ⟨z, hNW (hVmono (Nat.zero_le N) z.2)⟩,
    continuous_subtype_val.subtype_mk _⟩
  let jN : C(V N, W) := ⟨fun z => ⟨z, hNW z.2⟩, continuous_subtype_val.subtype_mk _⟩
  -- so the map kills the subgroup that contains the loops
  have hker : F ≤ (FundamentalGroup.map (f.comp j) ⟨c t₀, hxV⟩).ker := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    obtain ⟨m, hm0, b, hb⟩ := hN s hs
    refine htf _ _ (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm0, ?_⟩)
    have hcomp : ∀ a : FundamentalGroup (V 0) ⟨c t₀, hxV⟩,
        FundamentalGroup.map (f.comp j) ⟨c t₀, hxV⟩ a = FundamentalGroup.map (f.comp jN) _
          (FundamentalGroup.map (opensMap (hVmono (Nat.zero_le N))) ⟨c t₀, hxV⟩ a) := fun a => by
      induction a using Path.Homotopic.Quotient.ind with
      | mk l => rfl
    refine ((congrArg (· ^ m) (hcomp s)).trans ((map_pow _ _ m).symm.trans
      ((congrArg _ hb).trans ((hcomp _).symm.trans ?_))))
    exact (FundamentalGroup.map_comp_apply (f.comp j) c₁ t₀ b).symm.trans
      (hc (j.comp c₁) (fun t => rfl) b)
  have hJ := hjoin q (Or.inl hq)
  let σ : Path (⟨c t₀, hxV⟩ : V 0) ⟨q, hm (hKL (Or.inl hq))⟩ :=
    { toFun := fun t => ⟨hJ.somePath t, hm (hJ.somePath_mem t)⟩
      continuous_toFun := hJ.somePath.continuous.subtype_mk _
      source' := Subtype.ext hJ.somePath.source
      target' := Subtype.ext hJ.somePath.target }
  let δ₁ : Path (⟨q, hm (hKL (Or.inl hq))⟩ : V 0) ⟨q, hm (hKL (Or.inl hq))⟩ :=
    { toFun := fun t => ⟨δ t, hm (hKL (Or.inl (hδ t)))⟩
      continuous_toFun := (continuous_subtype_val.comp δ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val δ.source :)
      target' := Subtype.ext (congrArg Subtype.val δ.target :) }
  have h2 : FundamentalGroup.map (f.comp j) ⟨c t₀, hxV⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (σ.trans (δ₁.trans σ.symm)))) = 1 :=
    hker (hFK _ (by
      simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
      exact ⟨hJ.somePath_mem, fun t => hKL (Or.inl (hδ t)), hJ.somePath_mem⟩))
  have h3 : (σ.map (f.comp j).continuous).trans ((δ.map f.continuous).trans
      (σ.map (f.comp j).continuous).symm) =
        (σ.trans (δ₁.trans σ.symm)).map (f.comp j).continuous := by
    rw [Path.map_trans, Path.map_trans]
    rfl
  set σ' := σ.map (f.comp j).continuous
  have h4 : Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk σ')
      (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (δ.map f.continuous))
        (Path.Homotopic.Quotient.mk σ').symm) = Path.Homotopic.Quotient.refl _ := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, h3]
    exact h2
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h5 := congrArg (fun c => Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.mk σ').symm (c.trans (Path.Homotopic.Quotient.mk σ'))) h4
  simp only [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans] at h5
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h5
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h5
  exact h5

end LocalModels
