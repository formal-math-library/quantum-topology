/-
Piecewise-affine moves of boundary discs of polyhedral manifolds.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# Moving a disc of the boundary

A piecewise-affine bijection of the square that keeps its rim, read in a disc of the boundary of a
polyhedral 3-manifold, extends to a piecewise-affine bijection of the manifold supported in any
neighbourhood of the disc: the manifold with an external collar is piecewise affinely the manifold
itself, so the disc has a cube on it, and the cone extends the bijection over the cube.

## Main results

* `Manifold3.Hyperbolisation.exists_boundaryParametrisation`: a piecewise-affine collar.
* `Manifold3.Hyperbolisation.exists_move_of_disc`: the extension.
-/

open Set Function Topology Filter Geometry Geometry.SimplicialComplex Canon TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The product of a compact polyhedron with a segment is a compact polyhedron. -/
theorem isCompactPolyhedron_prod_Icc {B : Set E} (hB : IsCompactPolyhedron B) {a b : ℝ}
    (hab : a ≤ b) : IsCompactPolyhedron (B ×ˢ Icc a b) := by
  obtain ⟨K, hK, rfl⟩ := hB
  have : Finite K.faces := hK.to_subtype
  have h : K.space ×ˢ Icc a b =
      ⋃ s : K.faces, convexHull ℝ ((s : Set E) ×ˢ ({a, b} : Set ℝ)) := by
    ext ⟨x, t⟩
    simp only [mem_prod, mem_iUnion, convexHull_prod, convexHull_pair, segment_eq_Icc hab,
      SimplicialComplex.mem_space_iff, Subtype.exists, exists_prop]
    exact ⟨fun ⟨⟨s, hs, hx⟩, ht⟩ => ⟨s, hs, hx, ht⟩, fun ⟨s, hs, hx, ht⟩ => ⟨⟨s, hs, hx⟩, ht⟩⟩
  rw [h]
  exact GluingSpines.isCompactPolyhedron_iUnion fun s =>
    GluingSpines.isCompactPolyhedron_convexHull (s.1.finite_toSet.prod (toFinite _))

/-- The boundary of a polyhedral 3-manifold has a piecewise-affine collar: its open part over a
relatively open set is relatively open, and only its bottom lies in the boundary. -/
theorem exists_boundaryParametrisation {A : Set E} (hA : IsCompactPolyhedron A)
    (hM : IsTopologicalManifold 3 A) :
    ∃ c : E × ℝ → E, IsPiecewiseAffineOn c (setBoundary A ×ˢ Icc 0 1) ∧
      InjOn c (setBoundary A ×ˢ Icc 0 1) ∧ MapsTo c (setBoundary A ×ˢ Icc 0 1) A ∧
      (∀ x ∈ setBoundary A, c (x, 0) = x) ∧
      (∀ p ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1, c p ∈ setBoundary A → p.2 = 0) ∧
      ∀ U ⊆ setBoundary A, IsOpen (Subtype.val ⁻¹' U : Set (setBoundary A)) → ∀ ε ∈ Ioc (0 : ℝ) 1,
        IsOpen (Subtype.val ⁻¹' (c '' (U ×ˢ Ico 0 ε)) : Set A) := by
  have : CompactSpace A :=
    isCompact_iff_compactSpace.1 (GluingSpines.isCompact_of_isCompactPolyhedron hA)
  obtain ⟨e, he⟩ := exists_homeomorph_underGraph hM (f := fun _ => -1) continuous_const
    fun _ => by norm_num
  -- the manifold with an external collar
  set A₁ : Set (E × ℝ) := A ×ˢ Icc (0 : ℝ) 0 ∪ setBoundary A ×ˢ Icc (-1 : ℝ) 0 with hA₁
  have hA₁p : IsCompactPolyhedron A₁ := GluingSpines.isCompactPolyhedron_union
    (isCompactPolyhedron_prod_Icc hA le_rfl) (isCompactPolyhedron_prod_Icc
      (CommonTriangulation.isCompactPolyhedron_boundary hA hM) (by norm_num))
  have hA₁mem : ∀ p : E × ℝ, p ∈ A₁ ↔
      ∃ q ∈ underGraph (boundary 3 A) fun _ => -1, ((q.1 : E), q.2) = p := by
    rintro ⟨x, t⟩
    constructor
    · rintro (⟨hx, ht⟩ | ⟨⟨y, hy, rfl⟩, ht⟩)
      · exact ⟨(⟨x, hx⟩, t), .inl (le_antisymm ht.2 ht.1), rfl⟩
      · exact ⟨(y, t), .inr ⟨hy, ht.1, ht.2⟩, rfl⟩
    · rintro ⟨⟨y, u⟩, h, he'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      rcases h with rfl | ⟨hy, h₁, h₂⟩
      · exact .inl ⟨y.2, le_rfl, le_rfl⟩
      · exact .inr ⟨⟨y, hy, rfl⟩, h₁, h₂⟩
  let ι : (underGraph (boundary 3 A) fun _ => -1) ≃ₜ A₁ :=
    ((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).homeomorphImage _).trans
      (Homeomorph.setCongr (Set.ext fun p => (hA₁mem p).symm))
  let e₁ : A₁ ≃ₜ A := ι.symm.trans e
  have hM₁ : IsTopologicalManifold 3 A₁ := hM.of_homeomorph e₁.symm
  have hbottom : ∀ z : A₁, z ∈ boundary 3 A₁ ↔ z.1.2 = -1 := by
    intro z
    obtain ⟨q, rfl⟩ := ι.surjective z
    have hq : (ι q).1 = ((q.1.1 : E), q.1.2) := rfl
    rw [← mem_boundary_iff_of_isOpenEmbedding e₁.isOpenEmbedding (ι q),
      show e₁ (ι q) = e q by simp [e₁], hq]
    constructor
    · intro h
      have h₁ := he ⟨(e q, -1), .inr ⟨h, le_rfl, by norm_num⟩⟩ h rfl
      rw [← congrArg (fun w => w.1.2) (e.injective h₁)]
    · intro h
      obtain hz | ⟨hy, -⟩ := q.2
      · simp [hz] at h
      · rwa [he q hy h]
  -- the piecewise-affine identification
  obtain ⟨f, g, hf, hg, hinv⟩ := exists_piecewiseAffine_bijOn_polyhedra hA₁p hA hM₁ e₁
  have : CompactSpace A₁ :=
    isCompact_iff_compactSpace.1 (GluingSpines.isCompact_of_isCompactPolyhedron hA₁p)
  let F : A₁ ≃ₜ A := Continuous.homeoOfEquivCompactToT2 (f := hf.bijOn.equiv f)
    ((continuousOn_iff_continuous_domRestrict.1 hf.isPiecewiseAffineOn.1).subtype_mk _)
  have hfb : ∀ p ∈ A₁, f p ∈ setBoundary A ↔ p.2 = -1 := fun p hp => by
    rw [← hbottom ⟨p, hp⟩, ← mem_boundary_iff_of_isOpenEmbedding F.isOpenEmbedding ⟨p, hp⟩]
    exact ⟨fun ⟨w, hw, hwe⟩ => (Subtype.ext hwe : w = F ⟨p, hp⟩) ▸ hw, fun h => ⟨_, h, rfl⟩⟩
  have hlow : ∀ p ∈ A₁, p.2 < 0 → p.1 ∈ setBoundary A := by
    rintro p (⟨-, ht, -⟩ | ⟨hx, -⟩) h
    · exact absurd h ht.not_gt
    · exact hx
  have hgb : ∀ x ∈ setBoundary A, (g x).2 = -1 ∧ (g x).1 ∈ setBoundary A := fun x hx => by
    have hxA := setBoundary_subset A hx
    have h : (g x).2 = -1 :=
      (hfb _ (hg.bijOn.mapsTo hxA)).1 (by rwa [hinv.2 hxA])
    exact ⟨h, hlow _ (hg.bijOn.mapsTo hxA) (by rw [h]; norm_num)⟩
  let φ : E × ℝ → E × ℝ := fun p => ((g p.1).1, p.2 - 1)
  have hφ : MapsTo φ (setBoundary A ×ˢ Icc 0 1) A₁ := fun p hp =>
    .inr ⟨(hgb _ hp.1).2, by simp only [φ]; exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hφpl : IsPiecewiseAffineOn φ (setBoundary A ×ˢ Icc 0 1) :=
    ((((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ).comp hg.isPiecewiseAffineOn
        (mapsTo_univ _ _)).comp (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)
            fun p hp => setBoundary_subset A hp.1).prodMk
      (isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (E × ℝ) (1 : ℝ)) _)).congr fun p _ => by simp [φ]
  have hφinj : InjOn φ (setBoundary A ×ˢ Icc 0 1) := fun p hp q hq h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine Prod.ext (hg.bijOn.injOn (setBoundary_subset A hp.1) (setBoundary_subset A hq.1)
      (Prod.ext h₁ ?_)) (by linarith)
    rw [(hgb _ hp.1).1, (hgb _ hq.1).1]
  refine ⟨f ∘ φ, hf.isPiecewiseAffineOn.comp hφpl hφ, hf.bijOn.injOn.comp hφinj hφ,
    hf.bijOn.mapsTo.comp hφ, fun x hx => ?_, fun p hp h => ?_, fun U hU hUo ε hε => ?_⟩
  · have hxA := setBoundary_subset A hx
    show f ((g x).1, (0 : ℝ) - 1) = x
    rw [show ((g x).1, (0 : ℝ) - 1) = g x by rw [zero_sub, ← (hgb x hx).1], hinv.2 hxA]
  · have h' := (hfb _ (hφ hp)).1 h
    simp only [φ] at h'
    linarith
  · obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hUo
    have hVU' : ∀ y ∈ setBoundary A, y ∈ V ↔ y ∈ U := fun y hy => Set.ext_iff.1 hVU ⟨y, hy⟩
    set R : Set A := {y | (g y).2 < -1 + ε}
    have hgc : Continuous fun y : A => g y :=
      continuousOn_iff_continuous_domRestrict.1 hg.isPiecewiseAffineOn.1
    have hR : IsOpen R := isOpen_lt hgc.snd continuous_const
    have hdown : MapsTo (fun y : A => ((g y).1, (-1 : ℝ))) R A₁ := fun y hy =>
      .inr ⟨hlow (g y) (hg.bijOn.mapsTo y.2)
        (by linarith [hε.2, show (g y).2 < -1 + ε from hy]), le_rfl, by norm_num⟩
    have hψ : ContinuousOn (fun y : A => f ((g y).1, -1)) R :=
      hf.isPiecewiseAffineOn.1.comp (hgc.fst.prodMk continuous_const).continuousOn hdown
    convert hψ.isOpen_inter_preimage hR hV using 1
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩
      have hp : (x, t) ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hU hx, ht.1, ht.2.le.trans hε.2⟩
      have hgy : g y = ((g x).1, t - 1) := by
        rw [← hxy]
        exact hinv.1 (hφ hp)
      refine ⟨show (g y).2 < -1 + ε by rw [hgy]; linarith [ht.2], ?_⟩
      show f ((g y).1, -1) ∈ V
      rw [hgy, ← (hgb x (hU hx)).1, hinv.2 (setBoundary_subset A (hU hx))]
      exact (hVU' x (hU hx)).2 hx
    · rintro ⟨hy, hyV⟩
      set x := f ((g y).1, -1)
      have hdy := hdown hy
      have hxb : x ∈ setBoundary A := (hfb _ hdy).2 rfl
      have hgx : g x = ((g y).1, -1) := hinv.1 hdy
      refine ⟨(x, (g y).2 + 1), ⟨(hVU' x hxb).1 hyV, ?_, ?_⟩, ?_⟩
      · rcases hg.bijOn.mapsTo y.2 with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith
      · linarith [show (g y).2 < -1 + ε from hy]
      · show f ((g x).1, (g y).2 + 1 - 1) = y
        rw [hgx, show ((g y).1, (g y).2 + 1 - 1) = g y by simp, hinv.2 y.2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The boundary of a 3-manifold is a surface without boundary. -/
theorem isTopologicalManifold_setBoundary {A : Set E} (hM : IsTopologicalManifold 3 A) :
    IsTopologicalManifold 2 (setBoundary A) :=
  hM.boundary.1.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Its boundary has charts to the plane. -/
theorem hasPlaneCharts_setBoundary {A : Set E} (hM : IsTopologicalManifold 3 A) :
    HasPlaneCharts (setBoundary A) := by
  let k : boundary 3 A ≃ₜ setBoundary A := IsEmbedding.subtypeVal.homeomorphImage _
  intro q
  rcases (isTopologicalManifold_setBoundary hM).2.2 q with ⟨ψ, hψ⟩ | ⟨_, Φ, hΦ, h0⟩
  · exact ⟨ψ.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simpa using hψ⟩
  · have h : q ∈ boundary 2 (setBoundary A) := ⟨Φ, hΦ, h0⟩
    rw [← k.apply_symm_apply q, mem_boundary_iff_of_isOpenEmbedding k.isOpenEmbedding,
      hM.boundary.2] at h
    exact h.elim

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An injective image of an open set of the plane in the boundary of a 3-manifold is relatively
open there. -/
theorem isOpen_image_setBoundary {A : Set E} (hM : IsTopologicalManifold 3 A)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) {j : (Fin 2 → ℝ) → E} (hj : ContinuousOn j U)
    (hinj : InjOn j U) (hmaps : MapsTo j U (setBoundary A)) :
    IsOpen (Subtype.val ⁻¹' (j '' U) : Set (setBoundary A)) := by
  let L : ℂ ≃ₜ (Fin 2 → ℝ) := (Complex.equivRealProdCLM.trans
    (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ).symm).toHomeomorph
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  let g : L ⁻¹' U → setBoundary A := fun v => ⟨j (L v), hmaps v.2⟩
  have hg : Continuous g := ((continuousOn_iff_continuous_domRestrict.1 hj).comp
    ((L.continuous.comp continuous_subtype_val).subtype_mk fun v => v.2)).subtype_mk _
  have hinj' : Injective g := fun u v h =>
    Subtype.ext (L.injective (hinj u.2 v.2 (congrArg Subtype.val h)))
  have hcharts : HasPlaneCharts (L ⁻¹' U) := fun p => by
    have : Nonempty (L ⁻¹' U) := ⟨p⟩
    exact ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val, by simp⟩
  convert isOpen_image_of_planeCharts hcharts (hasPlaneCharts_setBoundary hM) isOpen_univ hg.continuousOn hinj'.injOn using 1
  ext q
  constructor
  · rintro ⟨u, hu, huq⟩
    exact ⟨⟨L.symm u, by simpa using hu⟩, trivial, Subtype.ext (by simpa [g] using huq)⟩
  · rintro ⟨u, -, rfl⟩
    exact ⟨L u, u.2, rfl⟩

/-- **A bijection of a disc in the boundary extends.** A piecewise-affine bijection of the square
that keeps its rim, read in a piecewise-affine disc of the boundary, is the restriction of a
piecewise-affine bijection of the manifold that moves nothing outside a given neighbourhood of the
disc and nothing else of the boundary. -/
theorem exists_move_of_disc {A : Set E} (hA : IsCompactPolyhedron A)
    (hM : IsTopologicalManifold 3 A) {j : (Fin 2 → ℝ) → E} {N : Set E}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) N) (hN : N ⊆ setBoundary A) {O : Set E}
    (hO : IsOpen O) (hNO : N ⊆ O) {h : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hh : IsPiecewiseAffineBijOn h (plBall 2) (plBall 2)) (hrim : EqOn h id (plSphere 1)) :
    ∃ g, IsPiecewiseAffineBijOn g A A ∧ EqOn g id (A \ O) ∧ EqOn g id (setBoundary A \ N) ∧
      ∀ p ∈ plBall 2, g (j p) = j (h p) := by
  obtain ⟨c, hc, hcinj, hcmaps, hc0, hcb, hcopen⟩ := exists_boundaryParametrisation hA hM
  have hAc : IsClosed A := (GluingSpines.isCompact_of_isCompactPolyhedron hA).isClosed
  have hNc : IsCompact N :=
    hj.bijOn.image_eq ▸ (isCompact_plBall 2).image_of_continuousOn hj.isPiecewiseAffineOn.1
  -- the height of the cube
  obtain ⟨ε, hε, hεO⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ N, ∀ t ∈ Icc 0 ε, c (x, t) ∈ O := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ N, t ∈ Icc 0 1 → x ∈ setBoundary A → c (x, t) ∈ O := by
      refine hNc.eventually_forall_of_forall_eventually fun x hx => ?_
      have h0 : ((x, (0 : ℝ)) : E × ℝ) ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hN hx, le_rfl, zero_le_one⟩
      have h₁ := eventually_nhdsWithin_iff.1 ((hc.1 _ h0).eventually
        (hO.eventually_mem (show c (x, 0) ∈ O by rw [hc0 x (hN hx)]; exact hNO hx)))
      have h₂ : Tendsto (fun p : ℝ × E => (p.2, p.1)) (𝓝 (0, x)) (𝓝 (x, 0)) :=
        continuous_swap.tendsto _
      exact (h₂.eventually h₁).mono fun p hp ht hpx => hp ⟨hpx, ht⟩
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, fun x hx t ht =>
      hd ?_ x hx ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ (hN hx)⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_left (δ / 2) 1]
  -- the cube on the disc
  let low : (Fin 3 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ := (ContinuousLinearMap.pi fun i : Fin 2 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i.castSucc).toContinuousAffineMap
  have hlow : ∀ w, low w = fun i => w i.castSucc := fun w => rfl
  let top : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
    (ε / 2) • ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Fin 3 → ℝ) (1 : ℝ))
  have htop : ∀ w, top w = ε / 2 * (w 2 + 1) := fun w => by simp [top]; ring
  have hball : ∀ w : Fin 3 → ℝ, w ∈ plBall 3 ↔ low w ∈ plBall 2 ∧ |w 2| ≤ 1 := fun w => by
    simp only [plBall, mem_ofPred_eq, hlow, Fin.forall_fin_succ (n := 2), Fin.forall_fin_two]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  have hsphere : ∀ w : Fin 3 → ℝ,
      w ∈ plSphere 2 ↔ w ∈ plBall 3 ∧ (low w ∈ plSphere 1 ∨ |w 2| = 1) := fun w => by
    show (w ∈ plBall 3 ∧ ∃ i, |w i| = 1) ↔ _
    refine and_congr_right fun hw => ?_
    show _ ↔ (low w ∈ plBall 2 ∧ ∃ i : Fin 2, |low w i| = 1) ∨ _
    rw [and_iff_right ((hball w).1 hw).1]
    simp only [hlow, Fin.exists_fin_two, Fin.exists_fin_succ (n := 2)]
    exact ⟨fun h => h.elim (fun h => .inl (.inl h)) (fun h => h.elim (fun h => .inl (.inr h)) .inr),
      fun h => h.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)⟩
  let up : (Fin 3 → ℝ) → E × ℝ := fun w => (j (low w), top w)
  have hupm : MapsTo up (plBall 3) (setBoundary A ×ˢ Icc 0 1) := fun w hw => by
    obtain ⟨h₁, h₂⟩ := (hball w).1 hw
    rw [abs_le] at h₂
    refine ⟨hN (hj.bijOn.mapsTo h₁), ?_, ?_⟩ <;> simp only [up, htop]
    · nlinarith [hε.1, h₂.1]
    · nlinarith [hε.1, hε.2, h₂.2]
  have hupinj : InjOn up (plBall 3) := fun w hw w' hw' he => by
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have hl := hj.bijOn.injOn ((hball w).1 hw).1 ((hball w').1 hw').1 he₁
    rw [htop, htop] at he₂
    have h2 : w 2 = w' 2 := by
      have := mul_left_cancel₀ (half_pos hε.1).ne' he₂
      linarith
    funext i
    fin_cases i
    exacts [congrFun hl 0, congrFun hl 1, h2]
  have huppl : IsPiecewiseAffineOn up (plBall 3) :=
    (hj.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap low _)
      fun w hw => ((hball w).1 hw).1).prodMk (isPiecewiseAffineOn_continuousAffineMap top _)
  have hJ : IsPiecewiseAffineBijOn (c ∘ up) (plBall 3) ((c ∘ up) '' plBall 3) :=
    ⟨hc.comp huppl hupm, (hcinj.comp hupinj hupm).bijOn_image⟩
  obtain ⟨J', hJ', hJinv⟩ := Ends.exists_symm (ι := Unit) (C := fun _ => plBall 3)
    (fun _ => convex_plBall 3) (fun _ => isCompact_plBall 3) (iUnion_const _).symm hJ
  -- the bijection of the surface of the cube
  set s₁ : Set (Fin 3 → ℝ) := plBall 3 ∩ {w | w 2 = -1} with hs₁
  set s₂ : Set (Fin 3 → ℝ) := plBall 3 ∩ ({w | w 2 = 1} ∪ low ⁻¹' plSphere 1) with hs₂
  let bottom : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w => Fin.snoc (h (low w)) (-1)
  have hbot_low : ∀ w, low (bottom w) = h (low w) := fun w => by
    rw [hlow]; funext i; simp [bottom]
  have hbot_two : ∀ w, bottom w 2 = -1 := fun w => Fin.snoc_last (α := fun _ => ℝ) _ _
  have hext : ∀ w w' : Fin 3 → ℝ, low w = low w' → w 2 = w' 2 → w = w' := fun w w' h₁ h₂ => by
    funext i
    fin_cases i
    exacts [congrFun h₁ 0, congrFun h₁ 1, h₂]
  have hb₁ : IsPiecewiseAffineBijOn bottom s₁ s₁ := by
    refine ⟨?_, fun w hw => ?_, fun w hw w' hw' he => ?_, fun w hw => ?_⟩
    · have hcomp : IsPiecewiseAffineOn (fun w => h (low w)) s₁ := hh.isPiecewiseAffineOn.comp
        (isPiecewiseAffineOn_continuousAffineMap low _) fun w hw => ((hball w).1 hw.1).1
      refine isPiecewiseAffineOn_pi fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        simp only [bottom, Fin.snoc_last]
        exact Ends.isPiecewiseAffineOn_const _ _
      | cast i =>
        simp only [bottom, Fin.snoc_castSucc]
        exact (isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 => ℝ) i).toContinuousAffineMap univ).comp hcomp (mapsTo_univ _ _)
    · refine ⟨(hball _).2 ⟨?_, by simp [hbot_two]⟩, hbot_two w⟩
      rw [hbot_low]
      exact hh.bijOn.mapsTo ((hball w).1 hw.1).1
    · refine hext w w' (hh.bijOn.injOn ((hball w).1 hw.1).1 ((hball w').1 hw'.1).1 ?_)
        (hw.2.trans hw'.2.symm)
      rw [← hbot_low, ← hbot_low, he]
    · obtain ⟨p, hp, hpe⟩ := hh.bijOn.surjOn ((hball w).1 hw.1).1
      refine ⟨Fin.snoc p (-1), ⟨(hball _).2 ⟨?_, ?_⟩, ?_⟩, hext _ _ ?_ ?_⟩
      · convert hp using 1
        rw [hlow]; funext i; simp
      · show |(Fin.snoc p (-1) : Fin 3 → ℝ) (Fin.last 2)| ≤ 1
        rw [Fin.snoc_last]
        norm_num
      · exact Fin.snoc_last (α := fun _ => ℝ) _ _
      · rw [hbot_low, ← hpe]
        congr 1
        rw [hlow]; funext i; simp
      · rw [hbot_two]; exact hw.2.symm
  have hfix : EqOn bottom id (s₁ ∩ s₂) := fun w hw => by
    rcases hw.2.2 with h1 | hl
    · exact absurd (hw.1.2.symm.trans h1) (by norm_num)
    · refine hext _ _ ?_ ((hbot_two w).trans hw.1.2.symm)
      rw [hbot_low]
      exact hrim hl
  have hcl₁ : IsClosed s₁ :=
    (isCompact_plBall 3).isClosed.inter (isClosed_eq (continuous_apply 2) continuous_const)
  have hcl₂ : IsClosed s₂ := (isCompact_plBall 3).isClosed.inter
    ((isClosed_eq (continuous_apply 2) continuous_const).union
      ((isCompact_plSphere 1).isClosed.preimage low.continuous))
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hb₁.exists_union hcl₁ hcl₂
    (IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id s₂)) hfix
    fun w hw => ⟨w, hw, hfix hw⟩
  have hunion : s₁ ∪ s₂ = plSphere 2 := by
    ext w
    rw [hsphere w]
    constructor
    · rintro (⟨hw, h1⟩ | ⟨hw, h1 | hl⟩)
      · exact ⟨hw, .inr (by simp [h1.out])⟩
      · exact ⟨hw, .inr (by simp [h1.out])⟩
      · exact ⟨hw, .inl hl⟩
    · rintro ⟨hw, hl | h1⟩
      · exact .inr ⟨hw, .inr hl⟩
      · rcases (abs_eq zero_le_one).1 h1 with h1 | h1
        · exact .inr ⟨hw, .inl h1⟩
        · exact .inl ⟨hw, h1⟩
  rw [hunion] at hψ
  have hcell : Ends.IsPLCell 2 (plBall 3) (plSphere 2) :=
    ⟨id, .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), image_id _⟩
  obtain ⟨h00, h00'⟩ := Ends.zero_mem_plBall_sdiff 2
  obtain ⟨Φ, hΦ, hΦψ, -⟩ := hcell.exists_extend hcell hψ h00 h00' h00 h00'
  -- the open part of the cube
  set U := c '' ((j '' Metric.ball 0 1) ×ˢ Ico 0 ε) with hU
  have hball2 : Metric.ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ Metric.ball_subset_closedBall
  have hjb : j '' Metric.ball 0 1 ⊆ N :=
    (image_mono hball2).trans hj.bijOn.image_eq.le
  have hUo : IsOpen (Subtype.val ⁻¹' U : Set A) :=
    hcopen _ (hjb.trans hN) (isOpen_image_setBoundary hM Metric.isOpen_ball
      (hj.isPiecewiseAffineOn.1.mono hball2) (hj.bijOn.injOn.mono hball2)
      fun p hp => hN (hj.bijOn.mapsTo (hball2 hp))) ε hε
  have hupU : ∀ w ∈ plBall 3, w ∉ s₂ → (c ∘ up) w ∈ U := fun w hw hw2 => by
    have h₁ := (hball w).1 hw
    rw [abs_le] at h₁
    have hne : w 2 < 1 := lt_of_le_of_ne h₁.2.2 fun h => hw2 ⟨hw, .inl h⟩
    refine ⟨up w, ⟨⟨low w, ?_, rfl⟩, ?_, ?_⟩, rfl⟩
    · rw [Metric.mem_ball]
      refine lt_of_le_of_ne (Metric.mem_closedBall.1 (plBall_eq_closedBall 2 ▸ h₁.1)) fun h => ?_
      exact hw2 ⟨hw, .inr (show low w ∈ plSphere 1 by rw [plSphere_eq_sphere]; exact h)⟩
    · simp only [up, htop]; nlinarith [hε.1, h₁.2.1]
    · simp only [up, htop]; nlinarith [hε.1, hne]
  have hUsub : U ⊆ (c ∘ up) '' plBall 3 := by
    rintro _ ⟨⟨x, t⟩, ⟨⟨p, hp, rfl⟩, ht⟩, rfl⟩
    refine ⟨Fin.snoc p (2 * t / ε - 1), (hball _).2 ⟨?_, ?_⟩, congrArg c (Prod.ext ?_ ?_)⟩
    · convert hball2 hp using 1
      rw [hlow]; funext i; simp
    · show |(Fin.snoc p (2 * t / ε - 1) : Fin 3 → ℝ) (Fin.last 2)| ≤ 1
      have : 2 * t / ε ≤ 2 := by rw [div_le_iff₀ hε.1]; linarith [ht.2]
      have h0 : 0 ≤ 2 * t / ε := div_nonneg (by linarith [ht.1]) hε.1.le
      rw [Fin.snoc_last, abs_le]
      constructor <;> linarith
    · show j (low (Fin.snoc p _)) = j p
      congr 1
      rw [hlow]; funext i; simp
    · show top _ = t
      rw [htop, show (Fin.snoc p (2 * t / ε - 1) : Fin 3 → ℝ) 2 = 2 * t / ε - 1 from
        Fin.snoc_last _ _]
      field_simp [hε.1.ne']
      ring
  have hBA : (c ∘ up) '' plBall 3 ⊆ A := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcmaps (hupm hw)
  have hBc : IsClosed ((c ∘ up) '' plBall 3) :=
    ((isCompact_plBall 3).image_of_continuousOn hJ.isPiecewiseAffineOn.1).isClosed
  have hrest : IsClosed (A \ U) := by
    have := hAc.isClosedEmbedding_subtypeVal.isClosedMap _ hUo.isClosed_compl
    rwa [← preimage_compl, Subtype.image_preimage_coe] at this
  have hG : IsPiecewiseAffineBijOn ((c ∘ up) ∘ Φ ∘ J') ((c ∘ up) '' plBall 3)
      ((c ∘ up) '' plBall 3) := hJ.comp (hΦ.comp hJ')
  have hGid : EqOn ((c ∘ up) ∘ Φ ∘ J') id ((c ∘ up) '' plBall 3 ∩ (A \ U)) := by
    rintro _ ⟨⟨w, hw, rfl⟩, -, hwU⟩
    have hw2 : w ∈ s₂ := by_contra fun h => hwU (hupU w hw h)
    show (c ∘ up) (Φ (J' ((c ∘ up) w))) = (c ∘ up) w
    rw [hJinv.1 hw, hΦψ (hunion ▸ .inr hw2), hψ₂ hw2]
    rfl
  obtain ⟨g, hg, hg₁, hg₂⟩ := hG.exists_union hBc hrest
    (IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ E) (bijOn_id (A \ U))) hGid
    fun y hy => ⟨y, hy, hGid hy⟩
  have hAeq : (c ∘ up) '' plBall 3 ∪ A \ U = A :=
    Subset.antisymm (union_subset hBA sdiff_subset) fun y hy =>
      (em (y ∈ U)).elim (fun h => .inl (hUsub h)) fun h => .inr ⟨hy, h⟩
  rw [hAeq] at hg
  refine ⟨g, hg, fun y hy => hg₂ ⟨hy.1, fun hyU => hy.2 ?_⟩, fun y hy =>
    hg₂ ⟨setBoundary_subset A hy.1, fun hyU => hy.2 ?_⟩, fun p hp => ?_⟩
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hyU
    exact hεO x (hjb hx) t ⟨ht.1, ht.2.le⟩
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hyU
    obtain rfl : t = 0 := hcb (x, t) ⟨hN (hjb hx), ht.1, ht.2.le.trans hε.2⟩ hy.1
    rw [hc0 x (hN (hjb hx))]
    exact hjb hx
  · have hbase : ∀ q ∈ plBall 2, (c ∘ up) (Fin.snoc q (-1)) = j q ∧
        (Fin.snoc q (-1) : Fin 3 → ℝ) ∈ s₁ ∧ low (Fin.snoc q (-1)) = q := fun q hq => by
      have hl : low (Fin.snoc q (-1)) = q := by rw [hlow]; funext i; simp
      have h2 : (Fin.snoc q (-1) : Fin 3 → ℝ) 2 = -1 := Fin.snoc_last _ _
      refine ⟨?_, ⟨(hball _).2 ⟨hl.symm ▸ hq, by simp [h2]⟩, h2⟩, hl⟩
      show c (j (low _), top _) = j q
      rw [hl, htop, h2, show ε / 2 * (-1 + 1) = 0 by ring]
      exact hc0 _ (hN (hj.bijOn.mapsTo hq))
    obtain ⟨hjp, hps, hpl⟩ := hbase p hp
    rw [← hjp, hg₁ ⟨_, hps.1, rfl⟩]
    show (c ∘ up) (Φ (J' ((c ∘ up) _))) = _
    rw [hJinv.1 hps.1, hΦψ (hunion ▸ .inl hps), hψ₁ hps]
    show (c ∘ up) (Fin.snoc (h (low _)) (-1)) = _
    rw [hpl]
    exact (hbase _ (hh.bijOn.mapsTo hp)).1

end Manifold3.Hyperbolisation
