/-
Paths, segments and sheets of the double of a surface.
-/
import Canon.Lemmas.Manifold3.TubularBoundaryBicollar
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Lemmas.BranchedCover.EvenlyCovered
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Manifold3.Incompressible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Paths, segments and sheets of a tubular boundary

Let `D` be the boundary of a tubular neighbourhood of a surface `S`, with its exchange `τ` and
its segments `h`.

## Main results

* `Manifold3.TubularBoundary.isCoveringMap_proj_of_t2Space`: the foot map is a covering map in
  every Hausdorff space.
* `Manifold3.TubularBoundary.segment_mem_boundary`: a segment that ends on the boundary of the
  manifold lies in it.
* `Manifold3.TubularBoundary.homotopic_foot`: the segments carry a path to its foot.
* `Manifold3.TubularBoundary.isPi1Injective`: `D` is injective on fundamental groups if `S` is.
* `Manifold3.TubularBoundary.exists_sheet`: over a simply connected surface every component of
  `D` is a sheet, carried onto the surface by the foot map.
* `Manifold3.TubularBoundary.isIsotopicIntoBoundary_sheet_iff`: the segments carry an isotopy of a
  sheet into the boundary to one of the surface, and conversely.
-/

open Set Topology unitInterval

namespace Manifold3.TubularBoundary

variable {M : Type*} [TopologicalSpace M] {S D : Set M} {τ : D → D} {h : D × I → M}

/-- In a Hausdorff space the foot map is a covering map: it is the quotient by the exchange, which
moves every point. -/
theorem isCoveringMap_proj_of_t2Space [T2Space M] (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x)
    (hh : Continuous h) (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) : IsCoveringMap (proj h hS) := fun s => by
  obtain ⟨x, rfl⟩ := surjective_proj hS s
  exact (isEvenlyCovered_fin_two_of_involution ((isClosedMap_proj hcl hS).isQuotientMap
    (continuous_proj hh hS) (surjective_proj hS)) hτ (tau_tau hfix hinj)
    (fun _ _ => proj_eq_proj_iff hinj hS) (hfix x)).to_isEvenlyCovered_preimage

/-- The segments that end at boundary points of the manifold stay in the boundary: the open
segments fill an open subset of the manifold. -/
theorem segment_mem_boundary [T2Space M]
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (hfr : frontier (range h) = D) {x : D}
    (hx : (x : M) ∈ TopManifold.boundary 3 M) (t : I) :
    h (x, t) ∈ TopManifold.boundary 3 M := by
  rcases eq_or_ne t 1 with rfl | ht1
  · rwa [h1]
  rcases eq_or_ne t 0 with rfl | ht0
  · exact (coe_mem_boundary_iff hSp hDp hτ hfix hh hcl hinj hS x).1 hx
  -- a coordinate of the open segments
  let φ := OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / 2)
  have hφs : φ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hφt : φ.target = Ioo (0 : ℝ) 1 := by
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), Real.ball_eq_Ioo]
    norm_num
  have hφm : ∀ s, φ s ∈ Ioo (0 : ℝ) 1 := fun s => hφt ▸ φ.map_source (hφs ▸ mem_univ s)
  have hφe : IsOpenEmbedding φ := φ.isOpenEmbedding hφs
  let θ : ℝ → I := fun s => ⟨φ s, Ioo_subset_Icc_self (hφm s)⟩
  have hθ : IsOpenEmbedding θ := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 hφe.isEmbedding, ?_⟩
    rw [show range θ = Subtype.val ⁻¹' range φ from Set.ext fun z => ⟨fun ⟨s, hs⟩ => ⟨s,
      congrArg Subtype.val hs⟩, fun ⟨s, hs⟩ => ⟨s, Subtype.ext hs⟩⟩]
    exact hφe.isOpen_range.preimage continuous_subtype_val
  have hθ0 : ∀ s, θ s ≠ 0 := fun s hs => (hφm s).1.ne' (congrArg Subtype.val hs)
  have hθ1 : ∀ s, θ s ≠ 1 := fun s hs => (hφm s).2.ne (congrArg Subtype.val hs)
  let c : D × ℝ → M := fun p => h (p.1, θ p.2)
  have hcc : Continuous c := hh.comp (continuous_fst.prodMk (hθ.continuous.comp continuous_snd))
  have hci : Function.Injective c := fun p q hpq => by
    obtain ⟨hst, hxy⟩ := (hinj _ _ _ _).1 hpq
    exact Prod.ext (hxy.resolve_right fun h2 => hθ0 _ h2.1) (hθ.injective hst)
  -- they make up the interior of the neighbourhood, less the surface
  have hrange : range c = interior (range h) ∩ (h '' (univ ×ˢ {(0 : I)}))ᶜ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      refine ⟨segment_mem_interior h1 hinj hfr p.1 (hθ1 p.2), ?_⟩
      rintro ⟨⟨y, s⟩, ⟨-, rfl⟩, hy⟩
      exact hθ0 _ ((hinj _ _ _ _).1 hy).1.symm
    · rintro _ ⟨hy, hy0⟩
      obtain ⟨⟨y, s⟩, rfl⟩ := interior_subset hy
      have hs0 : s ≠ 0 := fun hs => hy0 ⟨(y, s), ⟨trivial, hs⟩, rfl⟩
      have hs1 : s ≠ 1 := fun hs => (hfr.symm.subset (show h (y, s) ∈ D by
        rw [hs, h1]; exact y.2)).2 hy
      have hmem : (s : ℝ) ∈ φ.target := hφt ▸
        ⟨s.2.1.lt_of_ne fun e => hs0 (Subtype.ext e.symm),
          s.2.2.lt_of_ne fun e => hs1 (Subtype.ext e)⟩
      exact ⟨(y, φ.symm s), congrArg (fun u => h (y, u)) (Subtype.ext (φ.right_inv hmem))⟩
  have hro : IsOpen (range c) := hrange ▸
    isOpen_interior.inter (hcl _ (isClosed_univ.prod isClosed_singleton)).isOpen_compl
  have hco : IsOpenMap c := fun W hW => by
    set W' : Set (D × I) := Prod.map id θ '' W
    have hW'o : IsOpen W' := IsOpenMap.id.prodMap hθ.isOpenMap W hW
    rw [show c '' W = range c ∩ (h '' W'ᶜ)ᶜ from ?_]
    · exact hro.inter (hcl _ hW'o.isClosed_compl).isOpen_compl
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨mem_range_self w, ?_⟩
      rintro ⟨⟨y, s⟩, hys, hy⟩
      obtain ⟨rfl, h2⟩ := (hinj _ _ _ _).1 hy.symm
      obtain rfl := h2.resolve_right fun h3 => hθ0 _ h3.1
      exact hys ⟨w, hw, rfl⟩
    · rintro _ ⟨⟨w, rfl⟩, hw⟩
      obtain ⟨v, hv, hvw⟩ : Prod.map id θ w ∈ W' := by
        by_contra hn
        exact hw ⟨_, hn, rfl⟩
      exact ⟨v, hv, congrArg h hvw⟩
  obtain ⟨u, hu⟩ : ∃ u, θ u = t := ⟨φ.symm t, Subtype.ext (φ.right_inv (hφt ▸
    ⟨t.2.1.lt_of_ne fun e => ht0 (Subtype.ext e.symm),
      t.2.2.lt_of_ne fun e => ht1 (Subtype.ext e)⟩))⟩
  obtain ⟨ψ, hψ, h0⟩ := (hDp.mem_boundary_subtype_iff x).2 hx
  have hxu : (x, u) ∈ TopManifold.boundary (2 + 1) (D × ℝ) :=
    (TopManifold.mem_boundary_prod_iff ⟨ψ, hψ⟩
      ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩).2 ⟨ψ, hψ, h0⟩
  rw [← hu]
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding
    (.of_continuous_injective_isOpenMap hcc hci hco) (x, u)).2 hxu

/-- The segment from a point of a tubular boundary to its foot. -/
def segmentPath (hh : Continuous h) (h1 : ∀ x, h (x, 1) = x)
    (hS : range (fun x => h (x, 0)) = S) (x : D) :
    Path (x : M) (proj h hS x) :=
  ⟨⟨fun s => h (x, σ s), by fun_prop⟩, by simp [h1], by simp⟩

/-- The segments of a tubular boundary carry a path to its foot. -/
theorem homotopic_foot (hh : Continuous h) (h1 : ∀ x, h (x, 1) = x)
    (hS : range (fun x => h (x, 0)) = S) {x y : D} {α : Path x y} {β : Path (x : M) (y : M)}
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ((α.map (continuous_proj hh hS)).map continuous_subtype_val).Homotopic
      (((segmentPath hh h1 hS x).symm.trans β).trans (segmentPath hh h1 hS y)) := by
  let F : ContinuousMap.Homotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(D, M))
      ⟨fun z => h (z, 0), by fun_prop⟩ :=
    { toFun := fun q => h (q.2, σ q.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp [h1]
      map_one_left := fun z => by simp }
  have e : (Path.Homotopic.Quotient.mk (α.map continuous_subtype_val)).trans
      (Path.Homotopic.Quotient.mk (segmentPath hh h1 hS y)) =
      (Path.Homotopic.Quotient.mk (segmentPath hh h1 hS x)).trans (Path.Homotopic.Quotient.mk
        ((α.map (continuous_proj hh hS)).map continuous_subtype_val)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact Path.Homotopic.map_trans_evalAt F α
  rw [Path.Homotopic.Quotient.eq.2 hαβ] at e
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc, e, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The boundary of a tubular neighbourhood of a surface that is injective on fundamental groups
is injective on fundamental groups. -/
theorem isPi1Injective [T2Space M] (hSD : IsTubularBoundary S D) (hinjS : IsPi1Injective S) :
    IsPi1Injective D := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, -⟩ := hSD
  have hcov := isCoveringMap_proj_of_t2Space hτ hfix hh hcl hinj hS
  intro x a b hab
  induction a using Path.Homotopic.Quotient.ind with
  | mk α =>
  induction b using Path.Homotopic.Quotient.ind with
  | mk β =>
  exact hcov.injective_path_homotopic_map x x (@hinjS (proj h hS x)
    (Path.Homotopic.Quotient.mk (α.map hcov.continuous))
    (Path.Homotopic.Quotient.mk (β.map hcov.continuous))
    (Path.Homotopic.Quotient.eq.2 ((homotopic_foot hh h1 hS
      (Path.Homotopic.Quotient.eq.1 hab)).trans
      (homotopic_foot hh h1 hS (Path.Homotopic.refl _)).symm)))

/-- **Sheets over a simply connected surface.**  The component of a point of the tubular boundary
is the image of a section of the foot map through the point, which the exchange moves off
itself. -/
theorem exists_sheet [T2Space M] [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (x : D) :
    ∃ sc : C(S, D), sc (proj h hS x) = x ∧ (∀ s, proj h hS (sc s) = s) ∧ IsEmbedding sc ∧
      range sc = connectedComponent x ∧ ∀ s, τ (sc s) ∉ range sc := by
  have hcov := isCoveringMap_proj_of_t2Space hτ hfix hh hcl hinj hS
  obtain ⟨sc, ⟨hscx, hsc⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id S) (proj h hS x) x rfl
  have hsec : ∀ s, proj h hS (sc s) = s := congrFun hsc
  have hemb : IsEmbedding sc := IsEmbedding.of_leftInverse hsec hcov.continuous sc.continuous
  have hoff : ∀ s, τ (sc s) ∉ range sc := by
    rintro s ⟨s', hs'⟩
    have : s' = s := by rw [← hsec s', hs', proj_tau hinj hS, hsec]
    exact hfix _ (by rw [← hs', this])
  refine ⟨sc, hscx, hsec, hemb, Subset.antisymm ?_ ?_, hoff⟩
  · exact (isPreconnected_range sc.continuous).subset_connectedComponent ⟨_, hscx⟩
  refine IsClopen.connectedComponent_subset ⟨?_, ?_⟩ ⟨_, hscx⟩
  · rw [show range sc = {y | sc (proj h hS y) = y} from Set.ext fun y =>
      ⟨fun ⟨s, hs⟩ => hs ▸ congrArg sc (hsec s), fun hy => ⟨_, hy⟩⟩]
    exact isClosed_eq (sc.continuous.comp hcov.continuous) continuous_id
  · rw [show range sc = {y | sc (proj h hS y) = τ y}ᶜ from Set.ext fun y => ⟨?_, fun hy => ?_⟩]
    · exact (isClosed_eq (sc.continuous.comp hcov.continuous) hτ).isOpen_compl
    · rintro ⟨s, rfl⟩ hy
      exact hoff s ⟨_, hy⟩
    · rcases (proj_eq_proj_iff hinj hS).1 (hsec (proj h hS y)) with h2 | h2
      · exact ⟨_, h2.symm⟩
      · exact absurd ((tau_tau hfix hinj _).symm.trans (congrArg τ h2.symm)) hy

/-- Two isotopies, the second starting where the first ends, make an isotopy. -/
theorem isIsotopicIntoBoundary_of_trans {K : Set M} (F G : K × I → M) (hF : Continuous F)
    (hG : Continuous G) (hFe : ∀ t, IsEmbedding fun k => F (k, t))
    (hGe : ∀ t, IsEmbedding fun k => G (k, t)) (hF0 : ∀ k, F (k, 0) = k)
    (hFG : ∀ k, F (k, 1) = G (k, 0)) (hG1 : ∀ k, G (k, 1) ∈ TopManifold.boundary 3 M)
    (hFb : ∀ k : K, k ∈ TopManifold.boundary 2 K → ∀ t, F (k, t) ∈ TopManifold.boundary 3 M)
    (hGb : ∀ k : K, k ∈ TopManifold.boundary 2 K → ∀ t, G (k, t) ∈ TopManifold.boundary 3 M) :
    IsIsotopicIntoBoundary K := by
  refine ⟨fun q => if (q.2 : ℝ) ≤ 1 / 2 then F (q.1, projIcc 0 1 zero_le_one (2 * q.2))
    else G (q.1, projIcc 0 1 zero_le_one (2 * q.2 - 1)), ?_, fun t => ?_, fun k => ?_,
    fun k => ?_, fun k hk t => ?_⟩
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
      fun q hq => ?_
    · exact hF.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))
    · exact hG.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))
    · rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, projIcc_right, projIcc_left]
      exact hFG _
  · simp only
    split_ifs
    · exact hFe _
    · exact hGe _
  · simp [projIcc_left, hF0]
  · simp only [Icc.coe_one, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
    exact hG1 _
  · simp only
    split_ifs
    · exact hFb k hk _
    · exact hGb k hk _

/-- The segments carry an isotopy of a sheet into the boundary to an isotopy of the surface, and
conversely. -/
theorem isIsotopicIntoBoundary_sheet_iff [T2Space M]
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (hfr : frontier (range h) = D) (sc : C(S, D))
    (hsec : ∀ s, proj h hS (sc s) = s) (hoff : ∀ s, τ (sc s) ∉ range sc) :
    IsIsotopicIntoBoundary (Subtype.val '' range sc) ↔ IsIsotopicIntoBoundary S := by
  set K : Set M := Subtype.val '' range sc
  let ι : S → K := fun s => ⟨sc s, _, mem_range_self s, rfl⟩
  have hpc := continuous_proj hh hS
  have hemb : IsEmbedding sc := IsEmbedding.of_leftInverse hsec hpc sc.continuous
  have hscl : IsClosedEmbedding sc := ⟨hemb, by
    rw [show range sc = {y | sc (proj h hS y) = y} from Set.ext fun y =>
      ⟨fun ⟨s, hs⟩ => hs ▸ congrArg sc (hsec s), fun hy => ⟨_, hy⟩⟩]
    exact isClosed_eq (sc.continuous.comp hpc) continuous_id⟩
  have hιe : IsEmbedding ι :=
    IsEmbedding.of_comp ((continuous_subtype_val.comp sc.continuous).subtype_mk _)
      continuous_subtype_val (IsEmbedding.subtypeVal.comp hemb :)
  have hιs : Function.Surjective ι := by
    rintro ⟨_, _, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩
  let e : S ≃ₜ K := hιe.toHomeomorphOfSurjective hιs
  have hek : ∀ k : K, (sc (e.symm k) : M) = k := fun k => congrArg Subtype.val
      (e.apply_symm_apply k)
  have hfoot : ∀ s, h (sc s, 0) = s := fun s => congrArg Subtype.val (hsec s)
  -- the segments move the surface to the sheet through embeddings
  have hseg : ∀ t : I, IsEmbedding fun s => h (sc s, t) := fun t => by
    have hpr : IsClosedMap fun y : D => (y, t) := fun C hC => by
      rw [← prod_singleton]
      exact hC.prod isClosed_singleton
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop) (fun a b hab => ?_)
      (hcl.comp (hpr.comp hscl.isClosedMap))).isEmbedding
    rcases ((hinj _ _ _ _).1 hab).2 with e | ⟨-, e⟩
    · exact hemb.injective e
    · exact absurd ⟨_, e⟩ (hoff a)
  have hbd : ∀ s : S, s ∈ TopManifold.boundary 2 S → ∀ t, h (sc s, t) ∈ TopManifold.boundary 3 M :=
    fun s hs t => segment_mem_boundary hSp hDp hτ hfix hh hcl h1 hinj hS hfr
      ((coe_mem_boundary_iff hSp hDp hτ hfix hh hcl hinj hS (sc s)).2
        (by rw [hfoot]; exact (hSp.mem_boundary_subtype_iff s).1 hs)) t
  have hKb : ∀ k : K, k ∈ TopManifold.boundary 2 K → e.symm k ∈ TopManifold.boundary 2 S :=
    fun k hk => (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.symm.isOpenEmbedding k).2 hk
  have hKb' : ∀ s : S, s ∈ TopManifold.boundary 2 S → e s ∈ TopManifold.boundary 2 K :=
    fun s hs => (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding s).2 hs
  constructor
  · rintro ⟨H, hH, hHe, hH0, hH1, hHb⟩
    exact isIsotopicIntoBoundary_of_trans (fun p => h (sc p.1, p.2)) (fun p => H (e p.1, p.2))
      (by fun_prop) (by fun_prop) hseg (fun t => (hHe t).comp e.isEmbedding) hfoot
      (fun s => (h1 _).trans (hH0 (e s)).symm) (fun s => hH1 _) hbd
      fun s hs t => hHb _ (hKb' s hs) t
  · rintro ⟨H, hH, hHe, hH0, hH1, hHb⟩
    refine isIsotopicIntoBoundary_of_trans (fun p => h (sc (e.symm p.1), σ p.2))
      (fun p => H (e.symm p.1, p.2)) (by fun_prop) (by fun_prop)
      (fun t => (hseg (σ t)).comp e.symm.isEmbedding) (fun t => (hHe t).comp e.symm.isEmbedding)
      (fun k => ?_) (fun k => ?_) (fun k => hH1 _) (fun k hk t => hbd _ (hKb k hk) _)
      fun k hk t => hHb _ (hKb k hk) t
    · show h (sc (e.symm k), σ 0) = k
      rw [unitInterval.symm_zero, h1, hek]
    · show h (sc (e.symm k), σ 1) = H (e.symm k, 0)
      rw [unitInterval.symm_one, hfoot, hH0]

end Manifold3.TubularBoundary
