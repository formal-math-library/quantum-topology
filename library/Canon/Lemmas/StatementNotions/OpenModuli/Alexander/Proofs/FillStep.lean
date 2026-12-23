/-
Diffeomorphisms that keep the paths between boundary points, and fillings.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.StableMappingClass.Holed.DiscKernel
import Canon.Lemmas.StableMappingClass.Holed.Proofs.FillingExistence
import Canon.Lemmas.StableMappingClass.Holed.Proofs.SwirlRim
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.BoundaryLoops
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.Surface.PointPush.Basic

/-!
# Paths between boundary points, and fillings

A diffeomorphism of a surface which is the identity near the boundary and keeps the classes of the
paths between boundary points also does so after a circle is filled by a disc.  If the filled
surface still has boundary and the extension is isotopic to the identity, so is the diffeomorphism:
along an isotopy the centre of the disc runs through a null-homotopic loop, so what is left is a
swirl about the disc, and this winds the paths to the circle.

## Main definitions and results

* `StatementNotions.OpenModuli.KeepsPaths`.
* `StatementNotions.OpenModuli.eq_zero_of_circleClass_zpow`: boundary circles have infinite order.
* `StatementNotions.OpenModuli.KeepsPaths.extend`.
* `StatementNotions.OpenModuli.KeepsPaths.classHom_eq_one_of_extend`.
-/

open Set Function Metric Topology
open StableMappingClass FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A boundary circle has infinite order in the fundamental group, unless the surface is a disc. -/
theorem eq_zero_of_circleClass_zpow {g m : ℕ}
    (hS : Surface.IsOfType S g (m + 1) 0) (h : g ≠ 0 ∨ m ≠ 0) {c : C(Circle, S)} (hc : Injective c)
    (hcb : range c ⊆ (𝓡∂ 2).boundary S) {n : ℤ} (hn : circleClass c ^ n = 1) : n = 0 := by
  have := hS.t2Space
  obtain ⟨d, hdi, hdd, hdb, hψ⟩ := exists_boundary_circles_basis hS
  obtain ⟨k, hk⟩ := BordismPresentation.Markings.exists_range_eq_of_subset_iUnion
    (fun k => (d k).continuous) hdi hdd c.continuous hc
    (hcb.trans (boundary_eq.trans hdb.symm).subset)
  obtain ⟨ψ, hψ⟩ := hψ (c 1)
  obtain ⟨ε, hε⟩ := hψ k
  by_contra hn0
  have h1 : circleClass c = 1 := by
    exact ψ.map_eq_one_iff.1 ((IsMulTorsionFree.zpow_eq_one_iff_left hn0).1
      ((map_zpow ψ _ n).symm.trans ((congrArg ψ hn).trans (map_one ψ))))
  have hw : ψ.symm (Surface.peripheralWord g m k ^ (ε : ℤ)) = 1 := by
    have hrep := representsLoop_circleClass c
    rw [h1] at hrep
    rcases hε.of_range_eq (hdi k) hc hk.symm with h' | h'
    · exact isConj_one_left.1 (h'.isConj hrep)
    · exact inv_eq_one.1 (isConj_one_left.1 (h'.isConj hrep))
  refine peripheralWord_ne_one h k ?_
  rw [MulEquiv.map_eq_one_iff] at hw
  exact (IsMulTorsionFree.zpow_eq_one_iff_left ε.ne_zero).1 hw

/-- A homeomorphism keeps the classes of the paths between the boundary points that it fixes. -/
def KeepsPaths (f : S ≃ₜ S) : Prop :=
  ∀ ⦃x⦄, x ∈ (𝓡∂ 2).boundary S → ∀ ⦃y⦄, y ∈ (𝓡∂ 2).boundary S → ∀ (hx : f x = x) (hy : f y = y)
    (P : Path.Homotopic.Quotient x y), mapClass (f : C(S, S)) hx hy P = P

variable {o : Manifold.Orientation (𝓡∂ 2) S} {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
  {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : DiscFilling o o') [CompactSpace S] [T2Space S']

/-- The extension moves the image of a class of paths by moving the class. -/
theorem mapClass_extend_mapC (k : nearFixing o) {a b : S} (ha : (k : S ≃ₜ S) a = a)
    (hb : (k : S ≃ₜ S) b = b) (ha' : (Φ.extend k : S' ≃ₜ S') (Φ.mapC a) = Φ.mapC a)
    (hb' : (Φ.extend k : S' ≃ₜ S') (Φ.mapC b) = Φ.mapC b) (P : Path.Homotopic.Quotient a b) :
    mapClass ((Φ.extend k : S' ≃ₜ S') : C(S', S')) ha' hb' (mapClass Φ.mapC rfl rfl P) =
      mapClass Φ.mapC rfl rfl (mapClass ((k : S ≃ₜ S) : C(S, S)) ha hb P) := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Φ.extend_map k (p t)))

/-- Every class of paths of the filled surface between points of the surface comes from it. -/
theorem exists_mapClass_mapC_eq [PathConnectedSpace S] {a b : S}
    (Q : Path.Homotopic.Quotient (Φ.mapC a) (Φ.mapC b)) :
    ∃ P : Path.Homotopic.Quotient a b, mapClass Φ.mapC rfl rfl P = Q := by
  set P₀ : Path.Homotopic.Quotient a b := .mk (PathConnectedSpace.somePath a b)
  obtain ⟨R, hR⟩ := Surface.map_surjective_of_compl_disc Φ.disc Φ.isOpenEmbedding_disc Φ.mapC
    Φ.isClosedEmbedding_map.isEmbedding Φ.range_map a
    (fromPath (Q.trans (mapClass Φ.mapC rfl rfl P₀).symm))
  refine ⟨(toPath R).trans P₀, ?_⟩
  have hR' : mapClass Φ.mapC rfl rfl (toPath R) = Q.trans (mapClass Φ.mapC rfl rfl P₀).symm :=
    congrArg toPath ((StableMappingClass.map_fromPath Φ.mapC (toPath R)).symm.trans hR)
  rw [mapClass_trans Φ.mapC rfl rfl rfl, hR', Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- **Filling a circle.** The extension keeps the paths between the remaining boundary points. -/
theorem KeepsPaths.extend [PathConnectedSpace S] {k : nearFixing o}
    (hk : KeepsPaths (k : S ≃ₜ S)) : KeepsPaths (Φ.extend k : S' ≃ₜ S') := by
  intro x' hx' y' hy' hx hy Q
  obtain ⟨x, hxb, rfl⟩ := Φ.boundary_subset hx'
  obtain ⟨y, hyb, rfl⟩ := Φ.boundary_subset hy'
  change (Φ.extend k : S' ≃ₜ S') (Φ.mapC x) = Φ.mapC x at hx
  change (Φ.extend k : S' ≃ₜ S') (Φ.mapC y) = Φ.mapC y at hy
  obtain ⟨P, rfl⟩ := exists_mapClass_mapC_eq Φ Q
  exact (mapClass_extend_mapC Φ k (k.2.1.1.2 x hxb) (k.2.1.1.2 y hyb) hx hy P).trans
    (congrArg _ (hk hxb hyb _ _ P))

variable {Φ}

/-- **A swirl about the disc winds the paths to its rim.** -/
theorem mapClass_swirl {n : ℤ} {t : nearFixing o}
    (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc n (Φ.map x)) {c : C(Circle, S)}
    (hc : ∀ z, Φ.map (c z) = Φ.disc (Surface.circlePlane z)) {b : S}
    (hb : Φ.map b ∈ (𝓡∂ 2).boundary S') (hb' : (t : S ≃ₜ S) b = b) (hc' : (t : S ≃ₜ S) (c 1) = c 1)
    (P : Path.Homotopic.Quotient b (c 1)) :
    mapClass ((t : S ≃ₜ S) : C(S, S)) hb' hc' P = P.trans (toPath (circleClass c ^ n)) := by
  obtain ⟨F, hFs, -, hF⟩ := Φ.exists_isotopy_swirl (α := fun s => (n : ℝ) * s)
    (contDiff_const.mul contDiff_id) (mul_zero _)
  -- the swirls preserve the surface
  have hmem : ∀ s x, swirl Φ.disc s (Φ.map x) ∈ range Φ.map := fun s x => by
    rw [Φ.range_map]
    rintro ⟨z, hz, hzx⟩
    have h1 : swirl Φ.disc (-s) (swirl Φ.disc s (Φ.map x)) = Φ.map x := by
      rw [← swirl_add Φ.injective_disc, neg_add_cancel, swirl_zero Φ.injective_disc]
    rw [← hzx, swirl_apply Φ.injective_disc] at h1
    exact Φ.range_map.le (mem_range_self x) ⟨_, mem_ball_zero_iff.2
      ((norm_planeSwirl _ _).trans_lt (mem_ball_zero_iff.1 hz)), h1⟩
  choose h hh using fun w : I × S => hmem ((n : ℝ) * w.1) w.2
  have hcont : Continuous h := by
    rw [Φ.isClosedEmbedding_map.isInducing.continuous_iff, show Φ.map ∘ h = fun w : I × S =>
      (F w.1 : S' ≃ₜ S') (Φ.map w.2) from funext fun w => (hh w).trans (hF _ _).symm]
    exact hFs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (Φ.contMDiff_map.continuous.comp continuous_snd))
  let H : (ContinuousMap.id S).Homotopy ((t : S ≃ₜ S) : C(S, S)) := ⟨⟨h, hcont⟩,
    fun x => Φ.injective_map ((hh (0, x)).trans (by simp [swirl_zero Φ.injective_disc])),
    fun x => Φ.injective_map ((hh (1, x)).trans (by simp [ht x]))⟩
  -- the track of the point of the rim
  have htrack : ∀ s : I, H (s, c 1) = c (Circle.exp (2 * Real.pi * ((n : ℝ) * s))) := fun s => by
    refine Φ.injective_map ((hh (s, c 1)).trans ?_)
    have h1 := planeSwirl_smul_circlePlane ((n : ℝ) * s) 0 zero_le_one
    rw [mul_zero, Circle.exp_zero, one_smul, one_smul, zero_add,
      Real.smoothTransition.one_of_one_le (by norm_num), mul_one] at h1
    rw [hc, swirl_apply Φ.injective_disc, h1, hc]
  let p : Path (c 1) (c 1) :=
    { toFun := fun s => H (s, c 1)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero _
      target' := (H.apply_one _).trans hc' }
  refine (mapClass_eq_trans_track H (fun s => Φ.injective_map ((hh (s, b)).trans
    (swirl_of_notMem Φ.injective_disc _ fun ⟨z, _, hz⟩ => Φ.disc_notMem_boundary z (hz ▸ hb))))
    p (fun _ => rfl) hb' hc' P).trans (congrArg P.trans ?_)
  exact congrArg toPath (fromPath_segment_eq_zpow
    ⟨fun u : ℝ => c (Circle.exp (2 * Real.pi * u)), by fun_prop⟩ (fun u m => by
      show c _ = c _
      congr 1
      rw [Circle.exp_eq_exp]
      exact ⟨m, by ring⟩) (by simp) (circleLoop c) (fun s => rfl) n p htrack)

omit [CompactSpace S] in
/-- Isotopic diffeomorphisms move the paths between boundary points in the same way. -/
theorem mapClass_eq_of_classHom_eq [T2Space S] {k t : nearFixing o}
    (h : DiscFilling.classHom o k = DiscFilling.classHom o t) {x y : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) (hy : y ∈ (𝓡∂ 2).boundary S) (P : Path.Homotopic.Quotient x y) :
    mapClass ((k : S ≃ₜ S) : C(S, S)) (k.2.1.1.2 x hx) (k.2.1.1.2 y hy) P =
      mapClass ((t : S ≃ₜ S) : C(S, S)) (t.2.1.1.2 x hx) (t.2.1.1.2 y hy) P := by
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  have hfix : ∀ s, ∀ z ∈ ({x, y} : Set S), F s z = z := fun s z hz => by
    rcases hz with rfl | rfl
    exacts [(hF s).1.2 _ hx, (hF s).1.2 _ hy]
  refine mapClass_eq_of_homotopicRel ⟨⟨⟨⟨fun w => F w.1 w.2, hFs.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    fun z => by simp [hF0], fun z => by simp [hF1]⟩, fun s z hz => ?_⟩⟩ _ _ _ _ P
  exact (hfix s z hz).trans (by
    rcases hz with rfl | rfl
    exacts [(k.2.1.1.2 _ hx).symm, (k.2.1.1.2 _ hy).symm])

/-- **Unfilling a circle.** A diffeomorphism that keeps the paths between boundary points is
isotopic to the identity if its extension to the filled surface is, provided this has boundary. -/
theorem KeepsPaths.classHom_eq_one_of_extend [T2Space S] {g m : ℕ}
    (hS : Surface.IsOfType S g (m + 1) 0) (hgm : g ≠ 0 ∨ m ≠ 0) {k : nearFixing o}
    (hk : KeepsPaths (k : S ≃ₜ S)) (hb : ((𝓡∂ 2).boundary S').Nonempty)
    (h : (QuotientGroup.mk (Φ.extend k) : Surface.Mod o' (∅ : Set S')) = 1) :
    DiscFilling.classHom o k = 1 := by
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨_, hb'⟩ := hb
  obtain ⟨b, hb, rfl⟩ := Φ.boundary_subset hb'
  obtain ⟨c, hci, hc, hcr⟩ := Φ.exists_rimCircle
  have hcb : range c ⊆ (𝓡∂ 2).boundary S := by
    rintro x hx
    obtain ⟨y, hy, hyx⟩ := Φ.image_boundary.ge (Or.inr (hcr.le (mem_image_of_mem _ hx)))
    rwa [← Φ.injective_map hyx]
  have hc1 := hcb (mem_range_self 1)
  set P₀ : Path.Homotopic.Quotient b (c 1) := .mk (PathConnectedSpace.somePath b (c 1))
  have hkP := hk hb hc1 (k.2.1.1.2 _ hb) (k.2.1.1.2 _ hc1) P₀
  -- along an isotopy the centre runs through a null-homotopic loop
  obtain ⟨F, hF, hFs, hF0, hF1⟩ :=
    Surface.SmoothIsotopicThrough.symm ((QuotientGroup.eq_one_iff _).1 h)
  obtain ⟨q, hq⟩ := Surface.exists_path_track hFs
    (show F 0 Φ.centre = Φ.centre by rw [hF0]; rfl)
    (show F 1 Φ.centre = Φ.centre by rw [hF1]; exact Φ.extend_centre k)
  have hnull : q.Homotopic (Path.refl Φ.centre) := by
    let r : Path (Φ.mapC (c 1)) Φ.centre :=
      ((Path.segment (Surface.circlePlane 1) 0).map Φ.contMDiff_disc.continuous).cast (hc 1) rfl
    have hr : ∀ s, (Φ.extend k : S' ≃ₜ S') (r s) = r s := fun s => Φ.extend_disc k
      (mem_closedBall_zero_iff.1 ((convex_closedBall 0 1).segment_subset
        (mem_closedBall_zero_iff.2 (Surface.norm_circlePlane 1).le)
        (mem_closedBall_self zero_le_one) (by rw [← Path.range_segment]; exact mem_range_self s)))
    set G : C(S', S') := ((Φ.extend k : S' ≃ₜ S') : C(S', S'))
    let H : (ContinuousMap.id S').Homotopy G :=
      ⟨⟨fun w => F w.1 w.2, hFs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
        fun y => by simp [hF0], fun y => by simp [hF1, G]⟩
    have hx : G (Φ.mapC b) = Φ.mapC b := (Φ.extend k).2.1.2 _ hb'
    have hy : G (Φ.mapC (c 1)) = Φ.mapC (c 1) :=
      (Φ.extend_map k _).trans (congrArg Φ.map (k.2.1.1.2 _ hc1))
    have hz : G Φ.centre = Φ.centre := Φ.extend_centre k
    set A : Path.Homotopic.Quotient (Φ.mapC b) (Φ.mapC (c 1)) := mapClass Φ.mapC rfl rfl P₀
    have hmove : mapClass G hx hz (A.trans (.mk r)) = (A.trans (.mk r)).trans (.mk q) :=
      mapClass_eq_trans_track H (fun s => (hF s).1.2 _ hb') q hq hx hz _
    have hA : mapClass G hx hy A = A :=
      (mapClass_extend_mapC Φ k (k.2.1.1.2 b hb) (k.2.1.1.2 _ hc1) hx hy P₀).trans
        (congrArg _ hkP)
    rw [mapClass_trans G hx hy hz, mapClass_eq_self G r hr, hA] at hmove
    have h1 := congrArg (A.trans (.mk r)).symm.trans hmove
    rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.symm_trans_trans] at h1
    exact Path.Homotopic.Quotient.eq.1
      (h1.symm.trans (Path.Homotopic.Quotient.mk_refl (x := Φ.centre)).symm)
  have hiso := Surface.smoothIsotopicThrough_of_homotopic_tracks o' Φ.centre
    Φ.isInteriorPoint_centre hF hFs hF0 (F' := fun _ => 1) (fun _ => one_mem _) contMDiff_snd rfl hq
    (p' := Path.refl _) (fun _ => rfl) hnull
  rw [hF1] at hiso
  -- what is left is a swirl about the disc
  obtain ⟨n, t, ht, hkt⟩ := Φ.exists_classHom_eq_swirl hiso
  have h1 := (mapClass_eq_of_classHom_eq hkt hb hc1 P₀).symm.trans hkP
  rw [mapClass_swirl ht hc hb'] at h1
  have h2 := congrArg P₀.symm.trans h1
  rw [Path.Homotopic.Quotient.symm_trans_trans, Path.Homotopic.Quotient.symm_trans] at h2
  obtain rfl := eq_zero_of_circleClass_zpow hS hgm hci hcb (n := n) h2
  have ht1 : t = 1 := Subtype.ext (Homeomorph.ext fun x => Φ.injective_map (by
    rw [ht x, Int.cast_zero, swirl_zero Φ.injective_disc]
    rfl))
  rw [hkt, ht1, map_one]

end StatementNotions.OpenModuli
