/-
The relative skein relations of a region of a thickened surface, off a cocore of the dent.
-/
import Canon.Lemmas.Skein.Relative.BallSqueeze
import Canon.Lemmas.Skein.Relative.CocorePush.Equiv
import Canon.Lemmas.Skein.Relative.IsoGeneric
import Canon.Lemmas.Skein.Relative.RelationsPush

/-!
# The relative skein relations off a cocore

Let `D` be a smooth embedding of the plane in a surface `F`, and `N` a region of the thickened
surface `F × [0, 1]` with framed points below the height `3/4`.  The cocores of the dent are the
vertical segments `{D w} × [3/4, 1]`, `w` in the open unit disc.  Every relative skein triple of
`N` is, up to isotopy of each of its three links, a relative skein triple of the complement of
one of the cocores, and likewise every union with a trivial knot:

* the coordinate ball of the relation is squeezed, inside the interior of `N`, into a small
  ball which lies over no point of a small disc `D (closedBall w₀ ρ)`
  (`Skein.IsOrientedBall.exists_diffeomorph_family_squeeze`);
* a point `w` of that disc is chosen over which no centre line of the bands passes
  (`Skein.Dent.exists_pair_cores_forall_not`);
* the bands are made narrow off the ball until the links miss the cocore over `D w`
  (`Skein.IsRelSkeinTripleAt.exists_isRelSkeinTriple_diff`,
  `Skein.IsRelLinkParam.exists_isRelTrivialUnion_diff`).

## Main results

* `Skein.Dent.exists_isRelSkeinTriple_diff_cocore`: the Kauffman relation off a cocore.
* `Skein.Dent.exists_isRelTrivialUnion_diff_cocore`: the trivial component relation off a
  cocore.
-/

open scoped Manifold ContDiff

open Set Function

namespace Skein

namespace Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F} [T2Space F] [IsManifold J ∞ F]
  {o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval)} {k : ℕ}
  {ξ : Fin k → ℝ → F × unitInterval} {N : Set (F × unitInterval)}

/-- **A coordinate ball is squeezed off the lines over a small disc.**  Let `D` be a continuous
injective map of the plane into the surface `F` and `φ` an oriented coordinate ball of
`F × [0, 1]` whose standard ball lies in the interior of the region `N`.  There are a closed
disc `closedBall w₀ ρ` inside the open unit disc, a family of diffeomorphisms `Θ u` of
`F × [0, 1]`, smooth in the time `u` and the point together, which starts at the identity and
fixes at all times every point outside the interior of `N` and every boundary point, and an
oriented coordinate ball `φ'` no point of whose standard ball lies over `D (closedBall w₀ ρ)`,
such that `Θ 1` carries `φ z` to `φ' z` for every point `z` of the standard ball. -/
theorem exists_squeeze_off_disc (hD : Continuous D) (hinj : Injective D)
    {φ : EuclideanSpace ℝ (Fin 3) → F × unitInterval} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N) :
    ∃ (Θ : ℝ → (F × unitInterval) ≃ₘ⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (F × unitInterval))
      (φ' : EuclideanSpace ℝ (Fin 3) → F × unitInterval) (w₀ : EuclideanSpace ℝ (Fin 2))
      (ρ : ℝ), 0 < ρ ∧ Metric.closedBall w₀ ρ ⊆ Metric.ball 0 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
        (fun z : ℝ × F × unitInterval => Θ z.1 z.2) ∧
      (∀ x, Θ 0 x = x) ∧
      (∀ u, ∀ x ∈ (interior N)ᶜ ∪ (J.prod (𝓡∂ 1)).boundary (F × unitInterval), Θ u x = x) ∧
      IsOrientedBall o φ' ∧ (∀ z ∈ standardBall, Θ 1 (φ z) = φ' z) ∧
      ∀ x ∈ φ' '' standardBall, x.1 ∉ D '' Metric.closedBall w₀ ρ := by
  -- a point of the open disc which is not under the centre of the ball
  obtain ⟨w₀, hw₀, hDw₀⟩ : ∃ w₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      D w₀ ≠ (φ 0).1 := by
    by_cases h0 : D 0 = (φ 0).1
    · refine ⟨EuclideanSpace.single 0 (1 / 2), ?_, fun h1 => ?_⟩
      · rw [mem_ball_zero_iff, EuclideanSpace.single, PiLp.norm_single]
        norm_num
      · have h2 := hinj (h1.trans h0.symm)
        have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
        simp at h3
    · exact ⟨0, Metric.mem_ball_self one_pos, h0⟩
  -- a closed disc about it with the same property
  have hU : IsOpen ({w | D w ≠ (φ 0).1} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isOpen_ne_fun hD continuous_const).inter Metric.isOpen_ball
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU w₀ ⟨hDw₀, hw₀⟩
  have hsub : Metric.closedBall w₀ (ε / 2) ⊆
      {w | D w ≠ (φ 0).1} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεU
  -- the points which do not lie over the closed disc
  have hO : IsOpen {x : F × unitInterval | x.1 ∉ D '' Metric.closedBall w₀ (ε / 2)} :=
    ((isCompact_closedBall w₀ (ε / 2)).image hD).isClosed.isOpen_compl.preimage continuous_fst
  have h0O : φ 0 ∈ {x : F × unitInterval | x.1 ∉ D '' Metric.closedBall w₀ (ε / 2)} := by
    rintro ⟨w, hw, hDw⟩
    exact (hsub hw).1 hDw
  obtain ⟨Θ, φ', hΘ, hΘ0, hΘZ, hφ', hΘφ, hφ'O⟩ :=
    hφ.exists_diffeomorph_family_squeeze hφN hO h0O
  exact ⟨Θ, φ', w₀, ε / 2, half_pos hε, fun w hw => (hsub hw).2, hΘ, hΘ0, hΘZ, hφ', hΘφ,
    fun x hx => hφ'O hx⟩

/-- The constant family of the bands of a parametrised relative framed link of a region of a
thickened surface: a point of any given nonempty open set of the plane over which no centre
line of the bands passes. -/
theorem exists_forall_core_ne (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (hp : IsRelLinkParam (J.prod (𝓡∂ 1)) N ξ b a) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ w ∈ U, ∀ c : Fin n ⊕ Fin m, ∀ s ∈ Icc (0 : ℝ) 1, (Sum.elim b a c (s, 0)).1 ≠ D w := by
  obtain ⟨w, hw, _, -, -, -, hT⟩ := Dent.exists_pair_cores_forall_not hJ hD
    (b := fun _ => b) (a := fun _ => a) (fun i => (hp.1.1 i).comp contDiff_snd.contMDiff)
    (fun j => (hp.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    hU hne isOpen_univ ⟨0, mem_univ _⟩
  obtain ⟨hTb, hTa⟩ := hT 0 (by simp)
  refine ⟨w, hw, ?_⟩
  rintro (i | j) s hs
  · exact (hTb i s).1
  · exact (hTa j s hs).1

/-- The ends of the rectangles of a parametrised relative framed link whose framed points lie
below the height `3/4` miss every cocore. -/
theorem end_notMem_cocore (hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (hp : IsRelLinkParam (J.prod (𝓡∂ 1)) N ξ b a) (w : EuclideanSpace ℝ (Fin 2)) (j : Fin m)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : a j (0, t) ∉ cocore D w ∧ a j (1, t) ∉ cocore D w := by
  obtain ⟨i, i', hii⟩ := hp.2.2.2.2.2.2.2.1 j
  obtain ⟨h0, h1⟩ := hii t ht
  constructor
  · rw [h0]
    exact fun hmem => absurd hmem.2 (not_le.2 (hlow i (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩))
  · rw [h1]
    exact fun hmem => absurd hmem.2 (not_le.2 (hlow i' t ht))

/-- **The Kauffman relation off a cocore.**  Let `D` be a smooth embedding of the plane in a
surface `F` and `N` a region of `F × [0, 1]` with framed points below the height `3/4`.  For
every relative skein triple of `N` there are a point `w` of the open unit disc and a relative
skein triple of the complement `N \ ({D w} × [3/4, 1])` of the cocore over `D w`, each link of
which is isotopic in `N` to the corresponding link of the given triple. -/
theorem exists_isRelSkeinTriple_diff_cocore (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4) {Lp L0 Li : Set (F × unitInterval)}
    (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) :
    ∃ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ Xp X0 Xi,
      Directed.IsRelSkeinTriple o (N \ cocore D w) ξ Xp X0 Xi ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) N ξ) Lp Xp ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) N ξ) L0 X0 ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) N ξ) Li Xi := by
  have hDo := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have : Module.Finite ℝ E' := Module.finite_of_finrank_pos (by omega)
  have hdim : Module.finrank ℝ (E' × EuclideanSpace ℝ (Fin 1)) = 3 := by
    rw [Module.finrank_prod, hJ, finrank_euclideanSpace_fin]
  obtain ⟨φ, n, m, b, a, ht⟩ := isRelSkeinTriple_iff_exists.1 h
  obtain ⟨hL0, hLi, hφ, hφN, hp, hLp, -⟩ := id ht
  obtain ⟨Θ, φ', w₀, ρ, hρ, hρ1, hΘ, hΘ0, hΘZ, hφ', hΘφ, hφ'O⟩ :=
    exists_squeeze_off_disc hDo.continuous hDo.injective hφ hφN
  have ht' := ht.image_of_fixing (Θ 1) (hΘZ 1) subset_union_left subset_union_right hφ' hΘφ
  have hp' := ht'.2.2.2.2.1
  obtain ⟨w, hw, hcore⟩ := exists_forall_core_ne hJ hD hp' Metric.isOpen_ball
    ⟨w₀, Metric.mem_ball_self hρ⟩
  have hwc : w ∈ Metric.closedBall w₀ ρ := Metric.ball_subset_closedBall hw
  obtain ⟨Xp, X0, Xi, hX, hip, hi0, hii⟩ := ht'.exists_isRelSkeinTriple_diff hdim
    (CocorePush.isClosed_cocore D w)
    (Set.disjoint_left.2 fun x hx hxc => hφ'O x hx ⟨w, hwc, hxc.1.symm⟩)
    (fun c s hs hmem => hcore c s hs hmem.1) fun j t ht => end_notMem_cocore hlow hp' w j ht
  have hLpl : Directed.IsRelLink (J.prod (𝓡∂ 1)) N ξ Lp := ⟨n, m, b, a, hp, hLp⟩
  exact ⟨w, hρ1 hwc, Xp, X0, Xi, hX,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hLpl.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hip),
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hL0.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hi0),
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hLi.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hii)⟩

/-- **The trivial component relation off a cocore.**  Let `D` be a smooth embedding of the plane
in a surface `F` and `N` a region of `F × [0, 1]` with framed points below the height `3/4`.
For every union `L'` of a relative framed link `L` of `N` with a trivial knot there are a point
`w` of the open unit disc, a relative framed link `X` of the complement
`N \ ({D w} × [3/4, 1])` of the cocore over `D w` and its union `X'` with a trivial knot there,
such that `X` is isotopic to `L` and `X'` to `L'` in `N`. -/
theorem exists_isRelTrivialUnion_diff_cocore (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4) {L L' : Set (F × unitInterval)}
    (h : Directed.IsRelTrivialUnion o N ξ L L') :
    ∃ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ X X',
      Directed.IsRelTrivialUnion o (N \ cocore D w) ξ X X' ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) N ξ) L X ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) N ξ) L' X' := by
  have hDo := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have : Module.Finite ℝ E' := Module.finite_of_finrank_pos (by omega)
  have hdim : Module.finrank ℝ (E' × EuclideanSpace ℝ (Fin 1)) = 3 := by
    rw [Module.finrank_prod, hJ, finrank_euclideanSpace_fin]
  obtain ⟨hL, hL', φ, hφ, hφN, hd, rfl⟩ := h
  obtain ⟨n, m, b, a, hp, rfl⟩ := id hL
  obtain ⟨Θ, φ', w₀, ρ, hρ, hρ1, hΘ, hΘ0, hΘZ, hφ', hΘφ, hφ'O⟩ :=
    exists_squeeze_off_disc hDo.continuous hDo.injective hφ hφN
  obtain ⟨hφ'N, hd', hunion⟩ := image_union_annulus_of_fixing hφN hd (Θ 1) (hΘZ 1)
    subset_union_left hΘφ
  have hp' := hp.comp_of_fixing (Θ 1) (hΘZ 1) subset_union_left subset_union_right
  have himg : Θ 1 '' (bandSet b ∪ arcSet a) =
      bandSet (fun i p => Θ 1 (b i p)) ∪ arcSet fun j p => Θ 1 (a j p) := by
    rw [image_union, bandSet_comp, arcSet_map]
  have hL'' := hL'.image_of_fixing (Θ 1) (hΘZ 1) subset_union_left subset_union_right
  rw [hunion, himg] at hL''
  rw [himg] at hd'
  obtain ⟨w, hw, hcore⟩ := exists_forall_core_ne hJ hD hp' Metric.isOpen_ball
    ⟨w₀, Metric.mem_ball_self hρ⟩
  have hwc : w ∈ Metric.closedBall w₀ ρ := Metric.ball_subset_closedBall hw
  obtain ⟨X, X', hX, hi, hi'⟩ := hp'.exists_isRelTrivialUnion_diff hdim hφ' hφ'N hd' hL''
    (CocorePush.isClosed_cocore D w)
    (Set.disjoint_left.2 fun x hx hxc => hφ'O x hx ⟨w, hwc, hxc.1.symm⟩)
    (fun c s hs hmem => hcore c s hs hmem.1) fun j t ht => end_notMem_cocore hlow hp' w j ht
  rw [← himg] at hi
  rw [← himg, ← hunion] at hi'
  exact ⟨w, hρ1 hwc, X, X', hX,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hL.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hi),
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hL'.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hi')⟩

end Dent

end Skein
