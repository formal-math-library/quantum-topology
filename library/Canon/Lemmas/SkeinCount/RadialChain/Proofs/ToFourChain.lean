/-
Singular four-chains that look like rays near a Lagrangian are presented by manifolds.
-/
import Canon.Lemmas.Bordism.ProperFilling.Proofs.Realisation
import Canon.Lemmas.Manifold.LocallyFiniteSum
import Canon.Lemmas.SkeinCount.RadialChain.OneSide
import Canon.Lemmas.SkeinCount.RadialChain.RadialMap
import Canon.Lemmas.SkeinCount.RadialChain.RayForm
import Canon.Lemmas.SkeinCount.RadialChain.RayHomotopy

/-!
# The four-chain of a singular chain

Let `L` be a Lagrangian with a vector field `v` without zeros.  A singular four-chain with boundary
`2L` that looks near `L` like the lines through `v`, multiplied by `±J`, is the prism of short rays
and a chain in a closed set off `L`, up to a boundary.  The second chain is represented by an
oriented manifold in this set, whose boundary consists of the endpoints of the rays, and the
manifold is led back to `L` along the rays.

## Main results

* `SkeinsOnBranes.IsRadialChain.exists_radialMap`: the manifold.
* `SkeinsOnBranes.IsRadialChain.exists_fourChain`: the `SkeinCount.FourChain`.
-/

open AlgebraicTopology Function Set SkeinCount Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {i : C(M, X)} {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m}

/-- On one side a chain of rays is the prism of short rays, up to a boundary and a chain off the
Lagrangian. -/
theorem IsRayChain.exists_eq_add (hi : IsClosedEmbedding i) {T : CotangentTube σ (𝓡 3) i}
    {α : ∀ m : M, TangentSpace (𝓡 3) m →L[ℝ] ℝ}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) M))
    (hα : ∀ m, 0 < α m (v m)) {l : locallyFiniteChains M 3}
    (hl : locallyFiniteBoundary 2 l = 0) {d : locallyFiniteChains X 4}
    (hd : IsRayChain T hi.isProperMap α l d) {s : unitInterval × M → ℝ}
    {H : C(unitInterval × M, X)} (hH : IsProperMap H)
    (hs : ∀ p, 0 ≤ s p) (hs0 : ∀ m, 0 < s (0, m)) (hs1 : ∀ m, s (1, m) = 0)
    (hsT : ∀ p, (⟨p.2, s p • α p.2⟩ : Manifold.CotangentBundle (𝓡 3) M) ∈ T.domain)
    (hHT : ∀ p, H p = T.toFun ⟨p.2, s p • α p.2⟩) :
    ∃ t ∈ locallyFiniteChainsIn (range i)ᶜ 4, ∃ b : locallyFiniteChains X 5,
      d = locallyFinitePrism 3 hH l + t + locallyFiniteBoundary 4 b := by
  have hα0 (m) : α m ≠ 0 := fun h => (hα m).ne' (by rw [h]; rfl)
  have hv0 (m) : v m ≠ 0 := fun h => (hα m).ne' (by rw [h, map_zero])
  have h1 : homotopySlice H 1 = i := ContinuousMap.ext fun m => by
    refine (hHT (1, m)).trans ?_
    simp only [hs1, zero_smul]
    exact T.apply_zero m
  have h2 := locallyFiniteBoundary_prism 2 hH l
  rw [hl, map_zero, add_zero] at h2
  simp only [h1] at h2
  have h0 (m) : homotopySlice H 0 m ∉ range i := by
    rintro ⟨m', hm⟩
    rw [← T.apply_zero m'] at hm
    obtain ⟨rfl, h3⟩ := Bundle.TotalSpace.mk.inj
      (T.injOn (T.zero_mem_domain m') (hsT (0, m)) (hm.trans (hHT (0, m))))
    exact hα0 _ ((smul_eq_zero.1 (eq_of_heq h3).symm).resolve_left (hs0 _).ne')
  have hP : locallyFinitePrism 3 hH l ∈ locallyFiniteChainsIn
      (T.toFun '' {p ∈ T.domain | 0 < p.2 (v p.1) ∨ p.2 = 0}) 4 := by
    refine locallyFinitePrism_mem hH (S := univ) (fun t m _ => ?_) fun s _ r => mem_univ _
    refine ⟨_, ⟨hsT (t, m), ?_⟩, (hHT (t, m)).symm⟩
    rcases (hs (t, m)).eq_or_lt with h4 | h4
    · exact .inr (by simp [← h4])
    · exact .inl (mul_pos h4 (hα m))
  have hd' : d ∈ locallyFiniteChainsIn
      (T.toFun '' {p ∈ T.domain | 0 < p.2 (v p.1) ∨ p.2 = 0}) 4 := by
    intro s hs' r
    obtain ⟨p, ⟨hp, hp'⟩, h3⟩ := hd.1 s hs' r
    refine ⟨p, ⟨hp, ?_⟩, h3⟩
    rcases hp' with h4 | h4 | ⟨r₁, r₂, h1, h2, h4⟩
    · exact absurd h4 (hα0 _)
    · exact .inr h4
    · refine .inl (pos_of_mul_pos_right (a := r₂) ?_ h2.le)
      exact (mul_pos h1 (hα p.1)).trans_eq (DFunLike.congr_fun h4 (v p.1))
  obtain ⟨t, ht, b, hb⟩ := T.exists_eq_add_boundary_of_pos hi hv hv0 (sub_mem hd' hP) (by
    rw [map_sub, h2, sub_sub_eq_add_sub, add_sub_right_comm]
    refine add_mem (fun s hs' r => ((hd.2 s hs' r).resolve_right ?_)) (locallyFinitePush_mem
      (isProperMap_homotopySlice hH 0) (S := univ) (fun m _ => h0 m) fun s _ r => mem_univ _)
    rintro ⟨p, ⟨-, hp⟩, -⟩
    exact hα0 _ hp)
  exact ⟨t, ht, b, by rw [add_assoc, ← hb, add_sub_cancel]⟩

/-- **Radial singular chains are represented by manifolds**: a singular four-chain with boundary
`2L` that looks near `L` like the rays through `±α` has the class of a smooth map of an oriented
manifold, which starts at `L` along these rays and meets `L` in the boundary only. -/
theorem IsRadialChain.exists_radialMap (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding (𝓡 3) i) {T : CotangentTube σ (𝓡 3) i}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) M))
    {α : ∀ m : M, TangentSpace (𝓡 3) m →L[ℝ] ℝ}
    (hα : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      fun m => (⟨m, α m⟩ : Manifold.CotangentBundle (𝓡 3) M)) (hαv : ∀ m, 0 < α m (v m))
    {c : locallyFiniteChains X 4} (hc : IsRadialChain T hi.isProperMap o α c) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (j : M ⊕ M → W) (G : C(W, X)) (hG : IsProperMap G)
      (w : locallyFiniteChains W 4) (b : locallyFiniteChains X 5) (e : locallyFiniteChains M 4),
      (o.sum o).IsBoundary j oW ∧ ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ G ∧
        (∀ b, G (j b) = i (Sum.elim id id b)) ∧ StartsAlongCovectors σ i α G j ∧
        (∀ w, G w ∈ range i → w ∈ range j) ∧ Manifold.IsFundamentalChain oW 1 w ∧
        c = locallyFinitePush 4 hG w + locallyFiniteBoundary 4 b +
          locallyFinitePush 4 hi.isProperMap e := by
  have : T2Space M := hi.isEmbedding.t2Space
  have : SigmaCompactSpace M := hi.sigmaCompactSpace
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨l, d₁, d₂, t, hl, hd₁, hd₂, ht, hcd, hcl⟩ := hc
  have hα0 (m) : α m ≠ 0 := fun h => (hαv m).ne' (by rw [h]; rfl)
  obtain ⟨δ, H, hδ, hδ0, hδT, hH, hHT⟩ := T.exists_rayHomotopy hi hα
  have hl0 : locallyFiniteBoundary 2 l = 0 := hl.boundary_eq_zero
  -- the fundamental chain of the two copies
  let y := locallyFinitePush 3 (Manifold.isProperMap_sumInl M M) l +
    locallyFinitePush 3 (Manifold.isProperMap_sumInr M M) l
  have hy : Manifold.IsFundamentalChain (o.sum o) 1 y := Manifold.IsFundamentalChain.sum (by simp)
    (Manifold.Orientation.preserves_inl o o) (Manifold.Orientation.preserves_inr o o) hl hl
  have hy0 : locallyFiniteBoundary 2 y = 0 := hy.boundary_eq_zero
  -- the chains of the rays are prisms of short rays, up to chains off the Lagrangian
  let s : unitInterval × M → ℝ := fun p => min (1 - p.1) (δ p.2)
  have hs (p) : 0 ≤ s p := le_min (sub_nonneg.2 p.1.2.2) (hδ0 _).1.le
  have hs' (p) : |s p| ≤ δ p.2 := (abs_of_nonneg (hs p)).trans_le (min_le_right _ _)
  have hs0 (m) : 0 < s (0, m) := by simp [s, (hδ0 m).1]
  have hs1 (m) : s (1, m) = 0 := by simp [s, (hδ0 m).1.le]
  have hid : IsProperMap (ContinuousMap.id unitInterval) := isProperMap_id
  let H₁ : C(unitInterval × M, X) := H.comp ((ContinuousMap.id _).prodMap ⟨Sum.inl, continuous_inl⟩)
  let H₂ : C(unitInterval × M, X) := H.comp ((ContinuousMap.id _).prodMap ⟨Sum.inr, continuous_inr⟩)
  have hH₁ : IsProperMap H₁ := hH.comp (hid.prodMap (Manifold.isProperMap_sumInl M M))
  have hH₂ : IsProperMap H₂ := hH.comp (hid.prodMap (Manifold.isProperMap_sumInr M M))
  obtain ⟨t₁, ht₁, b₁, hb₁⟩ := hd₁.exists_eq_add hi hv hαv hl0 hH₁ hs hs0 hs1
    (fun p => hδT _ _ (hs' p)) fun p =>
      (hHT _ _).trans (congrArg (fun r : ℝ => T.toFun ⟨p.2, r • α p.2⟩) (one_mul (s p)))
  have hneg (m : M) (r : ℝ) :
      (⟨m, (-r) • α m⟩ : Manifold.CotangentBundle (𝓡 3) M) = ⟨m, r • -α m⟩ :=
    congrArg (Bundle.TotalSpace.mk m) ((neg_smul r (α m)).trans (smul_neg r (α m)).symm)
  obtain ⟨t₂, ht₂, b₂, hb₂⟩ := hd₂.exists_eq_add hi hv.neg_section (fun m => by simpa using hαv m)
    hl0 hH₂ hs hs0 hs1
    (fun p => hneg p.2 (s p) ▸ hδT p.2 (-s p) ((abs_neg _).trans_le (hs' p))) fun p =>
      (hHT _ _).trans ((congrArg (fun r : ℝ => T.toFun ⟨p.2, r • α p.2⟩)
        (neg_one_mul (s p))).trans (congrArg T.toFun (hneg p.2 (s p))))
  -- the rest of the chain
  let P := locallyFinitePrism 3 hH y
  have hP : P = locallyFinitePrism 3 hH₁ l + locallyFinitePrism 3 hH₂ l :=
    (map_add _ _ _).trans (congrArg₂ (· + ·)
      (locallyFinitePrism_push 3 (Manifold.isProperMap_sumInl M M) hH hH₁ (fun _ _ => rfl) l)
      (locallyFinitePrism_push 3 (Manifold.isProperMap_sumInr M M) hH hH₂ (fun _ _ => rfl) l))
  let t' := t + t₁ + t₂
  have ht' : t' ∈ locallyFiniteChainsIn (range i)ᶜ 4 := add_mem (add_mem ht ht₁) ht₂
  have hct : c = P + t' + locallyFiniteBoundary 4 (b₁ + b₂) := by
    rw [hcd, hb₁, hb₂, hP, map_add, show t' = t + t₁ + t₂ from rfl]
    abel
  let f := homotopySlice H 0
  have hf : IsProperMap f := isProperMap_homotopySlice hH 0
  have hfT (b) : f b = T.toFun ⟨Sum.elim id id b, (sheetSign b * δ (Sum.elim id id b)) •
      α (Sum.elim id id b)⟩ := by
    refine (hHT 0 b).trans ?_
    rw [Icc.coe_zero, sub_zero, min_eq_right (hδ0 _).2.le]
  have hb' : locallyFiniteBoundary 3 t' = locallyFinitePush 3 hf y := by
    have h1 := locallyFiniteBoundary_prism 2 hH y
    rw [hy0, map_zero, add_zero] at h1
    have h2 : locallyFinitePush 3 (isProperMap_homotopySlice hH 1) y =
        2 • locallyFinitePush 3 hi.isProperMap l := by
      have h1 (b) : i (Sum.elim id id b) = homotopySlice H 1 b := by
        refine Eq.trans ?_ (hHT 1 b).symm
        rw [Icc.coe_one, sub_self, min_eq_left (hδ0 _).1.le, mul_zero, zero_smul]
        exact (T.apply_zero _).symm
      rw [map_add, two_smul]
      exact congrArg₂ (· + ·)
        (locallyFinitePush_comp 3 (Manifold.isProperMap_sumInl M M) (isProperMap_homotopySlice hH 1)
          hi.isProperMap (ContinuousMap.ext fun m => h1 (.inl m)) l).symm
        (locallyFinitePush_comp 3 (Manifold.isProperMap_sumInr M M) (isProperMap_homotopySlice hH 1)
          hi.isProperMap (ContinuousMap.ext fun m => h1 (.inr m)) l).symm
    have h3 := congrArg (locallyFiniteBoundary 3) hct
    rw [map_add, map_add, locallyFiniteBoundary_boundary, add_zero, hcl, ← h2] at h3
    have h4 : locallyFiniteBoundary 3 P = _ := h1
    rw [h4, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj] at h3
    exact h3.symm
  -- it lies in a closed set off the Lagrangian
  have hfd (b) : (⟨Sum.elim id id b, (sheetSign b * δ (Sum.elim id id b)) • α (Sum.elim id id b)⟩ :
      Manifold.CotangentBundle (𝓡 3) M) ∈ T.domain := by
    refine hδT _ _ ?_
    rcases b with m | m <;> simp [sheetSign, abs_of_pos (hδ0 m).1]
  have hsδ (b) : sheetSign b * δ (Sum.elim id id b) ≠ 0 := by
    rcases b with m | m <;> simp [sheetSign, (hδ0 m).1.ne']
  have hinj : Injective f := by
    intro b b' hbb
    rw [hfT, hfT] at hbb
    obtain ⟨h1, h2⟩ := Bundle.TotalSpace.mk.inj (T.injOn (hfd b) (hfd b') hbb)
    have h3 (m : M) (hm : HEq ((1 * δ m) • α m) ((-1 * δ m) • α m)) : False := by
      have h4 : 1 * δ m * α m (v m) = -1 * δ m * α m (v m) :=
        DFunLike.congr_fun (eq_of_heq hm) (v m)
      linarith [mul_pos (hδ0 m).1 (hαv m)]
    rcases b with m | m <;> rcases b' with m' | m' <;> obtain rfl : m = m' := h1
    · rfl
    · exact (h3 m h2).elim
    · exact (h3 m h2.symm).elim
    · rfl
  have hfi (b) : f b ∉ range i := by
    rintro ⟨m, hm⟩
    rw [hfT, ← T.apply_zero m] at hm
    obtain ⟨rfl, h1⟩ := Bundle.TotalSpace.mk.inj (T.injOn (T.zero_mem_domain m) (hfd b) hm)
    exact hα0 _ ((smul_eq_zero.1 (eq_of_heq h1).symm).resolve_left (hsδ b))
  let A : Set X := {x | ∃ s, t'.1 s ≠ 0 ∧ True ∧ x ∈ range (SingularSimplex.toMap s)} ∪ range f
  have hA : IsClosed A := (isClosed_setOf_simplex_of_locallyFiniteChain t' fun _ => True).union
    hf.isClosedMap.isClosed_range
  have hAi (x) (hx : x ∈ A) : x ∉ range i := by
    obtain ⟨s, hs, -, r, rfl⟩ | ⟨b, rfl⟩ := hx
    · exact ht' s hs r
    · exact hfi b
  let ι : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsClosedEmbedding ι := hA.isClosedEmbedding_subtypeVal
  have : SigmaCompactSpace A := hι.sigmaCompactSpace
  have : LocallyCompactSpace A := hι.locallyCompactSpace
  obtain ⟨t₀, ht₀⟩ := exists_locallyFinitePush_eq hι (c := t') fun s hs r =>
    ⟨⟨_, .inl ⟨s, hs, trivial, mem_range_self r⟩⟩, rfl⟩
  let f' : C(M ⊕ M, A) := ⟨fun b => ⟨f b, .inr (mem_range_self b)⟩, f.continuous.subtype_mk _⟩
  have hf' : IsProperMap f' :=
    isProperMap_of_comp_of_inj f'.continuous ι.continuous hf hι.injective
  have hb₀ : locallyFiniteBoundary 3 t₀ = locallyFinitePush 3 hf' y := by
    refine locallyFinitePush_injective hι.isProperMap hι.injective ?_
    rw [← locallyFiniteBoundary_push, ht₀, hb', locallyFinitePush_comp 3 hf' hι.isProperMap hf rfl]
  obtain ⟨W, _, _, _, _, _, oW, j, F', hF', w, e, hj, hjW, hFj, hw, he⟩ :=
    BordismB.exists_properRealisation (m := 1) le_rfl (o.sum o) hf' hy hb₀
  let j' : C(M ⊕ M, W) := ⟨j, hj.continuous⟩
  have hjp : IsProperMap j' := (IsClosedEmbedding.mk hjW.2.1
    (hjW.2.2.1 ▸ (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp))).isProperMap
  have hFw : locallyFinitePush 4 hF' w = locallyFiniteBoundary 4 e + t₀ :=
    sub_eq_iff_eq_add.1 he.symm
  have hwy : locallyFiniteBoundary 3 w = locallyFinitePush 3 hjp y := by
    obtain ⟨y', hy', -⟩ := Manifold.IsFundamentalChain.exists_push_eq_boundary (j := j') hj hjW hjp
      (m := 1) hw
    have h1 : y' = y := by
      refine locallyFinitePush_injective hf' (fun b b' h => hinj (congrArg Subtype.val h)) ?_
      rw [← hb₀, locallyFinitePush_comp 3 hjp hF' hf' (ContinuousMap.ext fun b => (hFj b).symm),
        hy', ← locallyFiniteBoundary_push, hFw, map_add, locallyFiniteBoundary_boundary, zero_add]
    rw [← h1, hy']
  obtain ⟨G, hG, hGs, hGj, hGα, hGi, hGc⟩ := T.exists_radialMap hi h hα hα0 hδ (fun m => (hδ0 m).1)
    hδT hH hHT (j := j') hj hjp hjW.2.1 hjW.2.2.2.1 hjW.2.2.1 (F := ι.comp F')
    (hι.isProperMap.comp hF') (fun b => congrArg Subtype.val (hFj b)) fun w => hAi _ (F' w).2
  obtain ⟨b, e', hbe⟩ := hGc w y hwy
  refine ⟨W, _, ‹_›, _, ‹_›, oW, j, G, hG, w,
    b₁ + b₂ - locallyFinitePush 5 hι.isProperMap e - b, -e', hjW, hGs, hGj, hGα, hGi, hw, ?_⟩
  rw [locallyFinitePush_comp 4 hF' hι.isProperMap (hι.isProperMap.comp hF') rfl, hFw, map_add, ht₀,
    ← locallyFiniteBoundary_push] at hbe
  rw [hct, hbe, map_sub, map_sub, map_neg]
  abel

/-- **Every singular four-chain that looks near `L` like the lines through `v`, multiplied by `±J`,
is presented by a four-chain**, a map of an oriented manifold. -/
theorem IsRadialChain.exists_fourChain
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJ : σ.IsTamed J)
    (hi : IsClosedEmbedding i) (h : σ.IsLagrangianEmbedding (𝓡 3) i) {T : CotangentTube σ (𝓡 3) i}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) M))
    (hv0 : ∀ m, v m ≠ 0) {c : locallyFiniteChains X 4}
    (hc : IsRadialChain T hi.isProperMap o (rayForm σ J i v) c) :
    ∃ C : FourChain J i o v, C.Presents hi.isProperMap c := by
  obtain ⟨W, _, _, _, _, oW, j, G, hG, w, b, e, hjW, hGs, hGj, hGα, hGi, hw, hcw⟩ :=
    hc.exists_radialMap hi h hv
      (contMDiff_rayForm hJ.toIsAlmostComplexStructure h.1.contMDiff hv)
      fun m => rayForm_pos hJ h (hv0 m)
  exact ⟨{
    isAlmostComplexStructure := hJ.toIsAlmostComplexStructure
    exists_isLagrangianEmbedding := ⟨σ, hJ, h⟩
    contMDiff_field := hv
    field_ne_zero := hv0
    carrier := W
    orientation := oW
    toFun := G
    contMDiff := hGs
    isProperMap := hG
    edge := j
    isBoundary := hjW
    apply_edge := hGj
    mem_range := hGi
    exists_ray := hGα.exists_ray h hjW hGs hGj }, w, b, e, hw, hcw⟩

end SkeinsOnBranes
