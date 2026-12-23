/-
Normal curves of an ideal triangulation are the simple diagrams in normal position.
-/
import Canon.Surface.IdealTriangulation.NormalPosition
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.QuantumTrace.SLn.Classical.CrossingWords
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.IdealRealization.PantsMinimal
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.NormalCurve.UTurn
import Canon.Lemmas.Surface.NormalCurveClass
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.NormalSign.FaceSign
import Canon.Lemmas.Surface.SmoothMulticurveEssential
import Canon.Manifold.ModelChangeEuclidean

/-!
# Normal curves and normal position

Let `lam` be a smooth ideal triangulation of an oriented surface without boundary.  Two notions
of normal position are in use for a multicurve `C` of the surface:

* `Surface.IdealTriangulation.IsNormalCurve lam C k`, by the pieces of the curves: the curves of
  `C` cross the edges transversally, each meets an edge, and no piece inside a face comes back to
  the side through which it entered; `k e` is the number of points on the edge `e`;
* `Surface.IdealTriangulation.IsNormalPosition lam C`, by numbers: `C` is a simple diagram and has
  on every edge as few points as any diagram isotopic to it.

For smooth curves which cross the edges transversally they agree, and `k e` is the geometric
intersection number of `C` with the edge `e`.

A normal curve has no returning piece, so its crossing word is cyclically reduced; hence it is
not contractible, and no freely homotopic curve meets an edge less often.  Conversely a returning
piece can be pushed across its edge by an isotopy, which removes points from the edges.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Published3.Links.NormalPosition

open Surface IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-! ### A normal curve has a reduced itinerary -/

namespace Itinerary

/-- One side of every edge can be called positive, so that glued sides have opposite signs. -/
theorem exists_sign (lam : IdealTriangulation S F E) : ∃ pos : F → Fin 3 → Bool,
    ∀ q q' : F × Fin 3, q ≠ q' → lam.side q.1 q.2 = lam.side q'.1 q'.2 →
      pos q'.1 q'.2 = !pos q.1 q.2 := by
  classical
  choose sec hsec using fun e : E => (by
    obtain ⟨g, k, hk⟩ := lam.side_surjective e
    exact ⟨(g, k), hk⟩ : ∃ q : F × Fin 3, lam.side q.1 q.2 = e)
  refine ⟨fun g k => decide ((g, k) = sec (lam.side g k)), fun q q' hne hq => ?_⟩
  have hqs : q = sec (lam.side q.1 q.2) ∨ q' = sec (lam.side q.1 q.2) := by
    rcases lam.side_le_two q q' (sec (lam.side q.1 q.2)) hq (hq.symm.trans (hsec _).symm) with
      h | h | h
    · exact absurd h hne
    · exact Or.inr h
    · exact Or.inl h
  simp only [Prod.mk.eta, ← hq]
  rcases hqs with h | h
  · rw [decide_eq_false (fun h' => hne (h.trans h'.symm)), decide_eq_true h]
    rfl
  · rw [decide_eq_true h, decide_eq_false (fun h' => hne (h'.trans h.symm))]
    rfl

variable {lam : IdealTriangulation S F E} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} {pos : F → Fin 3 → Bool}

/-- A cut closed curve whose pieces join different sides never crosses the same edge twice in a
row in opposite directions. -/
theorem isWallItinerary (hc : lam.IsCutStructure γ m t f a b y) (hab : ∀ k, a k ≠ b k)
    (hpos : ∀ q q' : F × Fin 3, q ≠ q' → lam.side q.1 q.2 = lam.side q'.1 q'.2 →
      pos q'.1 q'.2 = !pos q.1 q.2) :
    IsWallItinerary lam.edgeSet (lam.collarSide pos) γ m t (fun k => lam.side (f k) (a k))
      fun k => pos (f k) (a k) where
  strictMono := hc.strictMono
  t_add := hc.t_add
  j_add k := by rw [hc.f_add, hc.a_add]
  ε_add k := by rw [hc.f_add, hc.a_add]
  mem_iUnion_iff x := by rw [mem_iUnion, hc.mem_edgeSet_iff]
  mem k := by
    obtain ⟨h, h1⟩ := hc.lift k (t k) ⟨le_rfl, (hc.strictMono (lt_add_one k)).le⟩
    rw [← h1]
    exact lam.faceMap_mem_edgeSet (hc.start k)
  eventually_left k := by
    have hlt : t (k - 1) < t (k - 1 + 1) := hc.strictMono (lt_add_one _)
    have hk : t (k - 1 + 1) = t k := by rw [sub_add_cancel]
    have hside := hc.side_eq (k - 1)
    have hne := hc.side_ne (k - 1)
    rw [sub_add_cancel] at hside hne
    have hcone : ∀ᶠ x in 𝓝[<] (t k), y (k - 1) x ∈ sideCone (b (k - 1)) := by
      have h0 := hc.lift (k - 1) (t (k - 1 + 1)) ⟨hlt.le, le_rfl⟩
      have h1 := (hc.contDiffOn (k - 1)).continuousOn (t (k - 1 + 1)) ⟨hlt.le, le_rfl⟩
      have h2 := h1.eventually ((isOpen_sideCone _).mem_nhds
        (mem_sideCone_of_eq_zero h0.1 (hc.stop (k - 1))))
      rw [← hk]
      exact h2.filter_mono (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT hlt))
    rw [← hk] at hcone ⊢
    filter_upwards [hcone, Ioo_mem_nhdsLT hlt] with x hx hx'
    obtain ⟨h, h1⟩ := hc.lift (k - 1) x (Ioo_subset_Icc_self hx')
    have h2 : 0 < y (k - 1) x (b (k - 1) + 2) := hc.pos_of_mem_Ioo (k - 1) x hx' _
    rw [← h1, ← hside, lam.collarSide_faceMap pos hx, hpos _ _ hne hside]
    cases pos (f (k - 1)) (b (k - 1)) <;> simp [h2, h2.le]
  eventually_right k := by
    have hlt : t k < t (k + 1) := hc.strictMono (lt_add_one _)
    have hcone : ∀ᶠ x in 𝓝[>] (t k), y k x ∈ sideCone (a k) := by
      have h0 := hc.lift k (t k) ⟨le_rfl, hlt.le⟩
      have h1 := (hc.contDiffOn k).continuousOn (t k) ⟨le_rfl, hlt.le⟩
      have h2 := h1.eventually ((isOpen_sideCone _).mem_nhds
        (mem_sideCone_of_eq_zero h0.1 (hc.start k)))
      exact h2.filter_mono (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hlt))
    filter_upwards [hcone, Ioo_mem_nhdsGT hlt] with x hx hx'
    obtain ⟨h, h1⟩ := hc.lift k x (Ioo_subset_Icc_self hx')
    have h2 : 0 < y k x (a k + 2) := hc.pos_of_mem_Ioo k x hx' _
    rw [← h1, lam.collarSide_faceMap pos hx]
    cases pos (f k) (a k) <;> simp [h2, h2.le]
  reduced k hk := by
    have h1 : (f k, a k) ≠ (f k, b k) := fun h => hab k (congrArg Prod.snd h)
    rcases lam.side_le_two (f k, a k) (f k, b k) (f (k + 1), a (k + 1))
      (hk.symm.trans (hc.side_eq k).symm) (hc.side_eq k) with h | h | h
    · exact absurd h h1
    · exact absurd h (hc.side_ne k)
    · rw [Prod.mk.injEq] at h
      rw [← h.1, ← h.2]

/-- A closed curve with a reduced itinerary is not freely homotopic to a constant curve. -/
theorem not_loopHomotopic_const {J : Type*} {K V : J → Set S} {s : J → S → ℝ} {j : ℤ → J}
    {ε : ℤ → Bool} (hW : IsWallSystem K V s) (hI : IsWallItinerary K s γ m t j ε)
    (hγ : Continuous γ) (hp : Function.Periodic γ 1) (x : S) :
    ¬ LoopHomotopic γ fun _ => x := by
  classical
  intro hx
  obtain ⟨τ, hτU, hτV⟩ := hW.exists_transport
  have h1 := (hI.isConj_mk_word_alongCurve hW hτU hτV hγ hp).trans
    (τ.isConj_alongCurve_of_loopHomotopic hγ continuous_const hx)
  rw [show τ.alongCurve (continuous_const (y := x)) 0 1 = 1 from
    (τ.toFun_congr _ (Path.refl x) fun _ => rfl).trans (τ.map_refl x), isConj_one_left] at h1
  have h2 := FreeGroup.reduce.sound (h1.trans FreeGroup.one_eq_mk)
  rw [hI.isCyclicallyReduced_word.isReduced.reduce_eq] at h2
  have h3 := congrArg List.length h2
  simp only [IsWallItinerary.word, List.length_map, List.length_range] at h3
  exact hI.pos.ne' (by simpa using h3)

end Itinerary

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {lam : IdealTriangulation S F E} {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}
  {γ : Fin n → ℝ → S}

/-! ### Normal curves have as few points on the edges as possible -/

namespace Minimal

/-- The curves of a normal curve system form a simple diagram: none of them bounds a disc. -/
theorem isMulticurve [T2Space S] (h : lam.IsSmooth (𝓡∂ 2) o) (hγ : lam.IsNormalSystem γ) :
    IsMulticurve (⋃ i, range (γ i)) := by
  refine ⟨n, fun i => range (γ i),
    fun i => ⟨(hγ.isSmoothSimpleClosedCurve i).isSimpleClosedCurve, fun hd => ?_⟩,
    hγ.pairwise_disjoint_range, rfl⟩
  obtain ⟨x, hx⟩ := hd.exists_loopHomotopic_const (hγ.contMDiff i).continuous (hγ.periodic i)
    fun t => mem_range_self t
  obtain ⟨m, t, f, a, b, y, hc⟩ := (hγ.isEdgeTransverse i).exists_isCutStructure h
    (hγ.contMDiff i) (hγ.periodic i) (hγ.exists_mem_edgeSet i)
  obtain ⟨pos, hpos⟩ := Itinerary.exists_sign lam
  exact Itinerary.not_loopHomotopic_const (lam.exists_isWallSystem_edgeSet pos)
    (Itinerary.isWallItinerary hc (hc.a_ne_b (hγ.hasNoReturn i)) hpos)
    (hγ.contMDiff i).continuous (hγ.periodic i) x hx

/-- A subset isotopic to the union of a normal curve system has at least as many points on every
edge. -/
theorem encard_le (h : lam.IsSmooth (𝓡∂ 2) o) (hγ : lam.IsNormalSystem γ) {C : Set S}
    (hC : IsotopicWithCompactSupport (⋃ i, range (γ i)) C) (e : E) :
    ((⋃ i, range (γ i)) ∩ lam.edgeSet e).encard ≤ (C ∩ lam.edgeSet e).encard := by
  obtain ⟨φ, hφ, hφ0, -, rfl⟩ := hC
  have hinj : ∀ i j s s', φ 1 (γ i s) = φ 1 (γ j s') → i = j ∧ ∃ k : ℤ, s' = s + k :=
    fun i j s s' hs => hγ.eq_imp i j s s' ((φ 1).injective hs)
  have hH : ∀ i, LoopHomotopic (γ i) fun s => φ 1 (γ i s) := fun i =>
    ⟨fun p => φ (projIcc 0 1 zero_le_one p.1) (γ i p.2),
      hφ.comp (f := fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one p.1, γ i p.2))
        ((continuous_projIcc.comp continuous_fst).prodMk
          ((hγ.contMDiff i).continuous.comp continuous_snd)),
      fun s => by simp [hφ0], fun s => by simp, fun u s => by simp only [hγ.periodic i s]⟩
  have himg : φ 1 '' (⋃ i, range (γ i)) = ⋃ i, range fun s => φ 1 (γ i s) := by
    rw [image_iUnion]
    exact iUnion_congr fun i => (range_comp (φ 1) (γ i)).symm
  have hdisj : ∀ {δ : Fin n → ℝ → S}, (∀ i j s s', δ i s = δ j s' → i = j) →
      Pairwise (Function.onFun Disjoint fun i => range (δ i) ∩ lam.edgeSet e) := by
    intro δ hδ i j hij
    refine Set.disjoint_left.2 ?_
    rintro z ⟨⟨s, rfl⟩, -⟩ ⟨⟨s', hs'⟩, -⟩
    exact hij (hδ i j s s' hs'.symm)
  rw [himg, Set.iUnion_inter, Set.iUnion_inter,
    Set.encard_iUnion_of_finite (hdisj fun i j s s' hs => (hγ.eq_imp i j s s' hs).1),
    Set.encard_iUnion_of_finite (hdisj fun i j s s' hs => (hinj i j s s' hs).1),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨m, t, f, a, b, y, hc⟩ := (hγ.isEdgeTransverse i).exists_isCutStructure h
    (hγ.contMDiff i) (hγ.periodic i) (hγ.exists_mem_edgeSet i)
  obtain ⟨pos, hpos⟩ := Itinerary.exists_sign lam
  rw [hc.encard_range_inter_edgeSet (hγ.periodic i) (fun s s' hs => (hγ.eq_imp i i s s' hs).2),
    ← encard_setOf_mem_Ico_eq_of_periodic (fun s => by simp only [hγ.periodic i s])
      (fun s s' hs => (hinj i i s s' hs).2)]
  exact (Itinerary.isWallItinerary hc (hc.a_ne_b (hγ.hasNoReturn i)) hpos)
    |>.ncard_le_encard_of_loopHomotopic (lam.exists_isWallSystem_edgeSet pos) (hH i) e

end Minimal

/-! ### Isotopies of a compact subset can be given compact support -/

namespace CompactSupport

/-- On a surface without boundary, a compact subset which a smooth isotopy of the surface carries
onto another one is carried onto it by an isotopy with compact support. -/
theorem isotopicWithCompactSupport [T2Space S] [SigmaCompactSpace S]
    [BoundarylessManifold (𝓡∂ 2) S] {C D : Set S} (hC : IsCompact C) (h : SmoothIsotopic C D) :
    IsotopicWithCompactSupport C D := by
  obtain ⟨Φ, h1, h0, rfl⟩ := h
  let e := Manifold.OverEuclidean.diffeomorph 2 S ∞
  have : SigmaCompactSpace (Manifold.OverEuclidean 2 S) :=
    e.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let φ : ℝ → Manifold.OverEuclidean 2 S ≃ₘ⟮𝓡 2, 𝓡 2⟯ Manifold.OverEuclidean 2 S := fun t =>
    (e.symm.trans (Skein.SurfaceDiagram.timeDiffeo Φ h1 t)).trans e
  have hφ : ∀ t x, φ t x = e (Φ (t, e.symm x)).2 := fun _ _ => rfl
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × Manifold.OverEuclidean 2 S => φ p.1 p.2 := by
    simp only [hφ]
    exact e.contMDiff.comp (contMDiff_snd.comp (Φ.contMDiff.comp
      (contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd))))
  obtain ⟨Ψ, σ, h₁, -, h₃, ⟨K, hK, -, hfix⟩, -, -, hσ1, -, hΨ⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family
      (F := fun p : ℝ × Manifold.OverEuclidean 2 S => φ p.1 p.2) isOpen_univ hG.contMDiffOn
      (hC.image e.continuous) (subset_univ _) (fun t _ => (φ t).injective.injOn)
      (fun t _ x _ => ((φ t).mfderivToContinuousLinearEquiv (by simp) x).injective)
      isOpen_univ fun _ _ _ _ => mem_univ _
  refine ⟨fun t => (e.toHomeomorph.trans (Ψ t).toHomeomorph).trans e.symm.toHomeomorph, ?_,
    Homeomorph.ext fun x => ?_, ⟨e.symm '' K, hK.image e.symm.continuous, fun t x hx => ?_⟩,
    image_congr fun x hx => ?_⟩
  · exact e.symm.continuous.comp (h₁.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
  · show e.symm (Ψ ((0 : unitInterval) : ℝ) (e x)) = x
    rw [Set.Icc.coe_zero, h₃, e.symm_apply_apply]
  · show e.symm (Ψ t (e x)) = x
    rw [hfix t (e x) fun h => hx ⟨e x, h, e.symm_apply_apply x⟩, e.symm_apply_apply]
  · show e.symm (Ψ ((1 : unitInterval) : ℝ) (e x)) = (Φ (1, x)).2
    have h2 := hΨ 1 (e x) ⟨x, hx, rfl⟩
    simp only [hφ, hσ1, e.symm_apply_apply, h0] at h2
    rw [Set.Icc.coe_one, h2, e.symm_apply_apply]

end CompactSupport

/-! ### The two notions agree -/

/-- A normal curve system is in normal position: its curves form a simple diagram which has on
every edge as few points as any isotopic diagram. -/
theorem isNormalPosition (h : lam.IsSmooth (𝓡∂ 2) o) (hγ : lam.IsNormalSystem γ) :
    lam.IsNormalPosition (⋃ i, range (γ i)) := by
  have := lam.t2Space
  refine ⟨Minimal.isMulticurve h hγ, fun e => le_antisymm ?_ ?_⟩
  · obtain ⟨C, hC, hcard⟩ := exists_isotopic_encard_inter_eq (lam.edgeSet e) (⋃ i, range (γ i))
    rw [← hcard, inter_comm (lam.edgeSet e)]
    exact Minimal.encard_le h hγ hC e
  · rw [inter_comm]
    exact geometricIntersection_le_encard_inter_self _ _

variable [BoundarylessManifold (𝓡∂ 2) S]

/-- Smooth curves which cross the edges transversally and are in normal position have no
returning pieces: they form a normal curve system. -/
theorem isNormalSystem (h : lam.IsSmooth (𝓡∂ 2) o) (hγ : IsCurveSystem γ)
    (ht : ∀ i, lam.IsEdgeTransverse (γ i)) (hC : lam.IsNormalPosition (⋃ i, range (γ i))) :
    lam.IsNormalSystem γ := by
  have := lam.t2Space
  have := lam.secondCountableTopology
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have hs : IsSmoothMulticurve (⋃ i, range (γ i)) := hC.1.isSmoothMulticurve fun p hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [connectedComponentIn_iUnion_eq hγ.isSmoothSimpleClosedCurve hγ.pairwise_disjoint_range hi]
    exact hγ.isSmoothSimpleClosedCurve i
  refine ⟨hγ, hγ.exists_mem_edgeSet o hs, ht, fun i => ?_⟩
  by_contra hr
  -- a returning piece is pushed across its edge, which removes points from the edges
  obtain ⟨γ', hγ', -, hH, hlt⟩ := exists_ssubset_of_not_hasNoReturn h hγ ht hr
  have hiso := CompactSupport.isotopicWithCompactSupport hs.isCompact
    (hγ.smoothIsotopic_of_homotopic o hγ' hs hH).2
  obtain ⟨x, ⟨hx, hxe⟩, hx'⟩ := exists_of_ssubset hlt
  obtain ⟨e, he⟩ := mem_iUnion.1 hxe
  have hsub : (⋃ i, range (γ' i)) ∩ lam.edgeSet e ⊂ (⋃ i, range (γ i)) ∩ lam.edgeSet e :=
    ssubset_of_subset_of_ne
      (fun z hz => ⟨(hlt.subset ⟨hz.1, mem_iUnion.2 ⟨e, hz.2⟩⟩).1, hz.2⟩)
      fun heq => hx' ⟨(heq.symm.subset ⟨hx, he⟩).1, hxe⟩
  have hfin : ((⋃ i, range (γ i)) ∩ lam.edgeSet e).Finite :=
    (finite_iUnion_range_inter_iUnion_edgeSet hγ ht).subset
      (inter_subset_inter_right _ (subset_iUnion _ e))
  have hle := geometricIntersection_le_encard_inter (.refl (lam.edgeSet e)) hiso
  rw [← hC.2 e, inter_comm (lam.edgeSet e)] at hle
  exact absurd hle (not_le.2 ((hfin.subset hsub.subset).encard_lt_encard hsub))

/-- **Normal curve systems and normal position.**  Disjoint smooth simple closed curves which
cross the edges of a smooth ideal triangulation transversally form a normal curve system exactly
when their union is a simple diagram in normal position. -/
theorem isNormalSystem_iff (h : lam.IsSmooth (𝓡∂ 2) o) (hγ : IsCurveSystem γ)
    (ht : ∀ i, lam.IsEdgeTransverse (γ i)) :
    lam.IsNormalSystem γ ↔ lam.IsNormalPosition (⋃ i, range (γ i)) :=
  ⟨isNormalPosition h, isNormalSystem h hγ ht⟩

/-- **Normal curves and normal position.**  A subset of a surface without boundary is a normal
curve of a smooth ideal triangulation, with the edge numbers `k`, exactly when it is swept out by
disjoint smooth simple closed curves which cross the edges transversally, is in normal position,
and has the numbers `k` as geometric intersection numbers with the edges. -/
theorem isNormalCurve_iff (h : lam.IsSmooth (𝓡∂ 2) o) {C : Set S} {k : E → ℤ} :
    lam.IsNormalCurve C k ↔
      (∃ (n : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ ∧ (∀ i, lam.IsEdgeTransverse (γ i)) ∧
        C = ⋃ i, range (γ i)) ∧
      lam.IsNormalPosition C ∧ ∀ e, k e = (geometricIntersection (lam.edgeSet e) C).toNat := by
  constructor
  · rintro ⟨n, γ, hγ, rfl, hk⟩
    have hC := isNormalPosition h hγ
    exact ⟨⟨n, γ, hγ.toIsCurveSystem, hγ.isEdgeTransverse, rfl⟩, hC, fun e => by
      rw [hk, ← hC.2 e]
      rfl⟩
  · rintro ⟨⟨n, γ, hγ, ht, rfl⟩, hC, hk⟩
    exact ⟨n, γ, isNormalSystem h hγ ht hC, rfl, fun e => by
      rw [hk, ← hC.2 e]
      rfl⟩

end Published3.Links.NormalPosition
