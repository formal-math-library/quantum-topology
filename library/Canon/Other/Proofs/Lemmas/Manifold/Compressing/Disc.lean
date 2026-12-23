import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SlabHeight
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.GlueAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.FibreClass
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel

/-!
# Compressing discs of two-sided surfaces that are not π₁-injective

In a topological 3-manifold a properly embedded two-sided surface that is not injective on
fundamental groups has a compressing disc: a loop of the surface is null on one side of it, the
loop theorem in a smooth structure near a singular disc gives an embedded disc on that side with
rim essential in a parallel copy, and the product carries the rim to the surface.

## Main results

* `Canon.IsProperlyEmbeddedSurface.exists_isCompressingDisc_of_not_isPi1Injective`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric
open scoped unitInterval

namespace Canon

/-- A loop of the interior of a surface, null on one side of a product neighbourhood of it, gives
an embedded disc meeting the surface in its rim, which is not null-homotopic in the interior. -/
theorem exists_disc_of_side (H : ∀ k ≤ 3, Smoothing.HandleStraightens k) {X T : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source)
    (hT : HasPlaneCharts T) {c : T × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c)
    (hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 3 / 4})) {t₀ : Ioo (-1 : ℝ) 1}
    (ht₀ : |(t₀ : ℝ)| = 1 / 2) (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X))
    (hF : ∀ z, F z ∉ c '' {p | |(p.2 : ℝ)| < 1 / 2})
    {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T)}
    (hR : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F ⟨z, sphere_subset_closedBall z.2⟩ = c (R z, t₀)) (hRn : ¬ R.Nullhomotopic) :
    ∃ (g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X)
      (r : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T)), Continuous g ∧ Function.Injective g ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g ⟨z, sphere_subset_closedBall z.2⟩ = c (r z, ⟨0, by simp⟩)) ∧
      (∀ (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : T),
        g q = c (s, ⟨0, by simp⟩) → ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      ¬ r.Nullhomotopic := by
  classical
  obtain ⟨h, h0, hn, W, _, O, _, hO, hFO, hh, hd⟩ :=
    exists_smooth_slabHeight H hX hT hc hcl (isCompact_range F.continuous)
  have hFW : ∀ z, F z ∈ W := fun z => by
    obtain ⟨w, -, hw⟩ := hFO (mem_range_self z)
    exact hw ▸ w.2
  let FW : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, W) :=
    ⟨fun z => ⟨F z, hFW z⟩, F.continuous.subtype_mk _⟩
  have hFO' : ∀ z, FW z ∈ O := fun z => by
    obtain ⟨w, hw, hwz⟩ := hFO (mem_range_self z)
    rwa [show FW z = w from Subtype.ext hwz.symm]
  let L := {w : W // w ∈ O ∧ h w = 0}
  have hLc : ∀ w : L, (w.1 : X) ∈ range c := fun w => by
    obtain ⟨p, hp, -⟩ := (h0 _).1 w.2.2
    exact ⟨p, hp⟩
  let q : C(L, T × Ioo (-1 : ℝ) 1) :=
    ⟨fun w => hc.isEmbedding.toHomeomorph.symm ⟨_, hLc w⟩,
      hc.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hq : ∀ w, c (q w) = w.1 := fun w =>
    congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hLc w⟩)
  have hqh : ∀ w, |((q w).2 : ℝ)| = 1 / 2 := fun w => by
    obtain ⟨p, hp, hpt⟩ := (h0 _).1 w.2.2
    rwa [hc.injective ((hq w).trans hp.symm)]
  let ρ : C(L, T) := ⟨fun w => (q w).1, by fun_prop⟩
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, L) :=
    ⟨fun z => ⟨FW ⟨z, sphere_subset_closedBall z.2⟩, hFO' _, (h0 _).2 ⟨_, (hR z).symm, ht₀⟩⟩,
      (FW.continuous.comp (continuous_inclusion sphere_subset_closedBall)).subtype_mk _⟩
  have hργ : ρ.comp γ = R := ContinuousMap.ext fun z => by
    show (q (γ z)).1 = R z
    rw [hc.injective ((hq (γ z)).trans (hR z))]
  let F₀ : EuclideanSpace ℝ (Fin 2) → W := fun x =>
    if hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then FW ⟨x, hx⟩
    else FW ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨O', G, φ, δ, -, -, -, hφ, hφi, hφr, -, -, -, hδ, hδn⟩ :=
    exists_smooth_levelDisc_of_map hO hh hd (F := F₀)
      (continuousOn_iff_continuous_domRestrict.2 (FW.continuous.congr fun x => by
        simp only [Set.domRestrict, F₀, dif_pos x.2]))
      (fun x hx => by
        rw [show F₀ x = FW ⟨x, hx⟩ from dif_pos hx]
        exact ⟨hFO' _, (hn _).2 (hF _)⟩)
      γ (fun z => by simp only [F₀, dif_pos (sphere_subset_closedBall z.2)]; rfl) ρ (hργ.symm ▸ hRn)
  -- the rim lies in one level
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  let z₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set u₀ : Ioo (-1 : ℝ) 1 := (q (δ z₀)).2
  have hlev : ∀ z, (q (δ z)).2 = u₀ := fun z => Subtype.ext <| by
    by_contra hne
    have h1 := hqh (δ z)
    have h2 := hqh (δ z₀)
    rcases (abs_eq (by norm_num)).1 h1 with e1 | e1 <;>
      rcases (abs_eq (by norm_num)).1 h2 with e2 | e2
    case inl.inl => exact hne (e1.trans e2.symm)
    case inr.inr => exact hne (e1.trans e2.symm)
    all_goals
      have hcont : Continuous fun z => ((q (δ z)).2 : ℝ) := by fun_prop
    · obtain ⟨w, hw⟩ := intermediate_value_univ z₀ z hcont (by constructor <;> linarith :
        (0 : ℝ) ∈ Icc ((q (δ z₀)).2 : ℝ) (q (δ z)).2)
      have := hqh (δ w)
      norm_num [hw] at this
    · obtain ⟨w, hw⟩ := intermediate_value_univ z z₀ hcont (by constructor <;> linarith :
        (0 : ℝ) ∈ Icc ((q (δ z)).2 : ℝ) (q (δ z₀)).2)
      have := hqh (δ w)
      norm_num [hw] at this
  have hu₀ : |(u₀ : ℝ)| = 1 / 2 := hqh _
  let r := ρ.comp δ
  have hr : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c (r z, u₀) = (φ ⟨z, sphere_subset_closedBall z.2⟩ : X) := fun z => by
    rw [← hδ z, ← hq (δ z), ← hlev z]
    rfl
  -- the annulus down to the surface
  let lev : I → Ioo (-1 : ℝ) 1 := fun s => ⟨s * u₀, abs_lt.1 <| by
    rw [abs_mul, abs_of_nonneg s.2.1, hu₀]
    linarith [s.2.2]⟩
  have hlev1 : lev 1 = u₀ := Subtype.ext (one_mul _)
  have hlev0 : lev 0 = ⟨0, by simp⟩ := Subtype.ext (zero_mul _)
  let B : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × I → X := fun x => c (r x.1, lev x.2)
  have hri : Function.Injective r := fun a b hab => Subtype.ext <|
    congrArg (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => p.1) <|
      hφi (Subtype.ext (by rw [← hr, ← hr, hab]) :
        φ ⟨a, sphere_subset_closedBall a.2⟩ = φ ⟨b, sphere_subset_closedBall b.2⟩)
  have hu0 : (u₀ : ℝ) ≠ 0 := fun e => by norm_num [e] at hu₀
  have hBi : Function.Injective B := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective hab)
    exact Prod.ext (hri h1) (Subtype.ext (mul_right_cancel₀ hu0 (congrArg Subtype.val h2)))
  have hφh : ∀ p, 0 ≤ h (φ p) := fun p => (Set.ext_iff.1 hφr _).1 (mem_range_self p) |>.2.2
  let φX : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X := fun p => φ p
  have hrim : φX '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = B '' {x | x.2 = 1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(⟨p, mem_sphere_zero_iff_norm.2 hp⟩, 1), rfl,
        (congrArg (fun t => c (r _, t)) hlev1).trans (hr ⟨p, mem_sphere_zero_iff_norm.2 hp⟩)⟩
    · rintro ⟨⟨z, s⟩, (rfl : s = 1), rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall z.2⟩, mem_sphere_zero_iff_norm.1 z.2,
        (hr z).symm.trans (congrArg (fun t => c (r z, t)) hlev1).symm⟩
  have hmeet : range φX ∩ range B ⊆ B '' {x | x.2 = 1} := by
    rintro x ⟨⟨p, rfl⟩, ⟨z, s⟩, hx⟩
    refine ⟨(z, s), ?_, hx⟩
    by_contra hs
    refine (hn _).1 (hφh p) ⟨_, ?_, hx⟩
    show |(s : ℝ) * u₀| < 1 / 2
    rw [abs_mul, abs_of_nonneg s.2.1, hu₀]
    have : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e => hs (Subtype.ext e)
    linarith
  obtain ⟨g, hg, hgi, hgr, hgrim⟩ := exists_disc_union_annulus
    (continuous_subtype_val.comp hφ) (Subtype.val_injective.comp hφi)
    (B := B) (hc.continuous.comp (by fun_prop)) hBi hrim hmeet
  refine ⟨g, r, hg, hgi, fun z => (hgrim z).trans (congrArg (fun t => c (r z, t)) hlev0),
    fun p s hp => ?_, hδn⟩
  rcases hgr.subset (mem_range_self p) with ⟨p', hp'⟩ | ⟨⟨z, t⟩, hzt⟩
  · refine absurd ((hn _).1 (hφh p') ⟨(s, ⟨0, by simp⟩), by simp, ?_⟩) not_false
    exact hp.symm.trans hp'.symm
  · have h2 := congrArg (fun x : T × Ioo (-1 : ℝ) 1 => (x.2 : ℝ)) (hc.injective (hzt.trans hp))
    obtain rfl : t = 0 := Subtype.ext ((mul_eq_zero.1 h2).resolve_right hu0)
    rw [hgi (hzt.symm.trans (hgrim z).symm)]
    exact mem_sphere_zero_iff_norm.1 z.2

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- In a 3-manifold a properly embedded two-sided surface that is not injective on fundamental
groups has a compressing disc. -/
theorem IsProperlyEmbeddedSurface.exists_isCompressingDisc_of_not_isPi1Injective
    (H : ∀ k ≤ 3, Smoothing.HandleStraightens k) (hS : IsProperlyEmbeddedSurface S)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hS2 : IsTwoSided S) (hinj : ¬ IsPi1Injective S) :
    ∃ f, IsCompressingDisc S f := by
  have := hM.t2Space
  have := hM.locallyCompactSpace
  obtain ⟨c₀, hc₀, hmid, hcl₀⟩ := hS2.exists_closed_slabs hM hS.isClosed
  have hint : IsOpen (manifoldInterior 2 S) := isOpen_manifoldInterior
  have hintM : IsOpen (manifoldInterior 3 M) := isOpen_manifoldInterior
  have : LocallyCompactSpace S := hS.isClosed.locallyCompactSpace
  have : LocallyCompactSpace (manifoldInterior 2 S) := hint.locallyCompactSpace
  let c : manifoldInterior 2 S × Ioo (-1 : ℝ) 1 → manifoldInterior 3 M := fun p =>
    ⟨c₀ (p.1.1, p.2), (hS.product_mem_manifoldInterior_iff hc₀ _).2 p.1.2⟩
  have hc : IsOpenEmbedding c := hintM.isOpenEmbedding_subtypeVal.of_comp c
    (hc₀.comp (hint.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id))
  have hcl : ∀ a < 1, IsClosed (c '' {p | |(p.2 : ℝ)| ≤ a}) := fun a ha => by
    have : c '' {p | |(p.2 : ℝ)| ≤ a} = Subtype.val ⁻¹' (c₀ '' {p | |(p.2 : ℝ)| ≤ a}) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩
      · rintro ⟨p, hp, hx⟩
        exact ⟨(⟨p.1, (hS.product_mem_manifoldInterior_iff hc₀ p).1 (hx ▸ x.2)⟩, p.2), hp,
          Subtype.ext hx⟩
    rw [this]
    exact (hcl₀ a ha).preimage continuous_subtype_val
  have hX : ∀ x : manifoldInterior 3 M,
      ∃ φ : OpenPartialHomeomorph (manifoldInterior 3 M) (EuclideanSpace ℝ (Fin 3)),
        x ∈ φ.source := fun x => (manifoldInterior_manifoldInterior 3).ge (mem_univ x)
  let i : C(manifoldInterior 2 S, manifoldInterior 3 M) :=
    ⟨fun y => c (y, ⟨0, by norm_num⟩), hc.continuous.comp (by fun_prop)⟩
  obtain ⟨y, hy⟩ : ∃ y, ¬ Function.Injective (FundamentalGroup.map i y) := by
    obtain ⟨y, hy⟩ := IsProperlyEmbeddedSurface.exists_interior_not_injective hM hS hinj
    let a : C(↥(S ∩ manifoldInterior 3 M), manifoldInterior 2 S) :=
      ⟨fun z => ⟨⟨z, z.2.1⟩, (hS.mem_interior_iff _).2 z.2.2⟩, by fun_prop⟩
    let b : C(manifoldInterior 2 S, ↥(S ∩ manifoldInterior 3 M)) :=
      ⟨fun z => ⟨z.1.1, z.1.2, (hS.mem_interior_iff _).1 z.2⟩, by fun_prop⟩
    have ha : Function.Injective (FundamentalGroup.map a y) :=
      fundamentalGroup_map_injective_of_comp (g := b) (fundamentalGroup_map_id_injective y)
    rw [show (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ :
        C(↥(S ∩ manifoldInterior 3 M), manifoldInterior 3 M)) = i.comp a from
      ContinuousMap.ext fun z => Subtype.ext (hmid (a z).1).symm] at hy
    refine ⟨a y, fun h => hy ?_⟩
    rw [fundamentalGroup_map_injective_iff] at h ha ⊢
    intro q hq
    rw [Path.Homotopic.Quotient.map_comp] at hq
    exact ha q (h _ hq)
  obtain ⟨y, ε, hε, hside⟩ := exists_side_not_injective hc (hcl _ (by norm_num))
    (fun x O hO => exists_simplyConnected_nhds_of_manifoldInterior
      (manifoldInterior_manifoldInterior 3) x hO) i (fun z => rfl) hy
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  obtain ⟨t₀, ht₀⟩ : ∃ t : Ioo (-1 : ℝ) 1, (t : ℝ) = ε / 2 :=
    ⟨⟨ε / 2, abs_lt.1 (by rw [abs_div, hε]; norm_num)⟩, rfl⟩
  have ht₀a : |(t₀ : ℝ)| = 1 / 2 := by rw [ht₀, abs_div, hε, abs_two]
  let P : C(manifoldInterior 2 S, ↥(c '' {p | |(p.2 : ℝ)| < |(t₀ : ℝ)|})ᶜ) :=
    ⟨fun z => ⟨c (z, t₀), fun ⟨p, hp, e⟩ => by
      rw [hc.injective e] at hp
      exact lt_irrefl |(t₀ : ℝ)| hp⟩,
      (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hPe : IsEmbedding P := IsEmbedding.of_comp P.continuous continuous_subtype_val
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft t₀))
  obtain ⟨F, R, hR, hRn⟩ := exists_disc_of_not_injective hPe
    (hside t₀ (by rw [ht₀, ← mul_div_assoc, hεε]; norm_num)
      (by rw [ht₀, ← mul_div_assoc, hεε]) P fun _ => rfl)
  obtain ⟨g, r, hg, hgi, hrim, hgS, hrn⟩ := exists_disc_of_side H hX
    (hasPlaneCharts_of_manifoldInterior_eq_univ (manifoldInterior_manifoldInterior 2)) hc
    (hcl _ (by norm_num)) ht₀a ⟨fun z => (F z).1, by fun_prop⟩
    (fun z => fun ⟨p, hp, e⟩ => (F z).2 ⟨p, lt_of_lt_of_eq hp ht₀a.symm, e⟩)
      (fun z => congrArg Subtype.val (hR z)) hRn
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M := fun p => (g p).1
  have hfrim : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f ⟨z, sphere_subset_closedBall z.2⟩ = ((r z).1 : S) := fun z =>
    (congrArg Subtype.val (hrim z)).trans (hmid (r z).1)
  refine ⟨f, ((continuous_subtype_val.comp hg).isClosedEmbedding
    (Subtype.val_injective.comp hgi)).isEmbedding, ?_, ?_⟩
  · ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · let s : S := ⟨f p, hp⟩
      refine hgS p ⟨s, (hS.mem_interior_iff s).2 (g p).2⟩ (Subtype.ext ?_)
      exact (hmid s).symm
    · have := hfrim ⟨p, mem_sphere_zero_iff_norm.2 hp⟩
      show f p ∈ S
      exact mem_of_eq_of_mem this (r _).1.2
  -- the rim bounds no disc in the surface
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  rintro ⟨d, hd, hdS, hdrim⟩
  refine hrn (hS.isSurface.nullhomotopic_interior r ?_)
  let dS : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
    ⟨fun p => ⟨d p, hdS (mem_range_self p)⟩, hd.continuous.subtype_mk _⟩
  let dr : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
    ⟨fun z => dS ⟨z, sphere_subset_closedBall z.2⟩,
      dS.continuous.comp (continuous_inclusion sphere_subset_closedBall)⟩
  have hdri : Function.Injective dr := fun a b hab => Subtype.ext <|
    congrArg (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => p.1) <|
      hd.injective (congrArg Subtype.val hab :
        d ⟨a, sphere_subset_closedBall a.2⟩ = d ⟨b, sphere_subset_closedBall b.2⟩)
  have hex : ∀ z, ∃ w, dr w = (r z).1 := fun z => by
    obtain ⟨p, hp, e⟩ := hdrim.superset (mem_image_of_mem f
      (mem_sphere_zero_iff_norm.1 z.2 :
        ‖((⟨z, sphere_subset_closedBall z.2⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2))‖ = 1))
    exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, Subtype.ext (e.trans (hfrim z))⟩
  choose σw hσw using hex
  have hσc : Continuous σw := (dr.continuous.isClosedEmbedding hdri).isEmbedding.continuous_iff.2
    (by rw [show dr ∘ σw = fun z => (r z).1 from funext hσw]; fun_prop)
  have hn : dr.Nullhomotopic := nullhomotopic_of_disc dS fun z => rfl
  obtain ⟨e, he⟩ := hn.comp_left ⟨σw, hσc⟩
  refine ⟨e, ?_⟩
  rw [show ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior 2 S, S)).comp r) =
    dr.comp ⟨σw, hσc⟩ from ContinuousMap.ext fun z => (hσw z).symm]
  exact he

end Canon

end
