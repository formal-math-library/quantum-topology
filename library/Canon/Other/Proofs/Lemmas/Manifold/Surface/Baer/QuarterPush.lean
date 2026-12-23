import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterSupported
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CrosscutPush
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Pushing an arc across a quarter to the graph

An arc across a quarter of a necklace and a part of the graph between its ends bound a half of
the quarter. A closed set that reaches the graph inside the closed quarter without meeting the
arc or that part misses this half, so an isotopy inside the quarter, off the set, carries the arc
into any given neighbourhood of the part of the graph.

## Main results

* `Canon.Necklace.exists_push_chord`: the push.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} (N : Necklace F n)

/-- **Push.** An arc across the quarter `q` whose ends lie on the part `A` of the graph is carried
into a given neighbourhood of `A` by an isotopy inside the quarter and off a closed set `X` of the
closed quarter that reaches the graph without meeting the arc or `A`. -/
theorem exists_push_chord {q : Bool × Bool} {u : ℝ → F} (huc : ContinuousOn u (Icc 0 1))
    (hui : InjOn u (Icc 0 1)) (hum : MapsTo u (Ioo 0 1) (N.quarter q)) {A : Set F}
    (hA : A ⊆ N.closedQuarter q ∩ N.graph) (hAc : IsClosed A) (hAconn : IsConnected A)
    (h0 : u 0 ∈ A) (h1 : u 1 ∈ A) (hAconn' : IsPreconnected (A \ {u 0, u 1})) {X : Set F}
    (hX : IsClosed X) (hXq : X ⊆ N.closedQuarter q) (hXA : Disjoint X A)
    (hXu : Disjoint X (u '' Ioo 0 1))
    (hreach : ∀ x ∈ X, x ∈ N.quarter q →
      ∃ C ⊆ X, IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, y ∈ N.graph)
    {O : Set F} (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ g : F → F, IsIsotopicToIdIn (𝓡 2) (N.quarter q \ X) g ∧ g '' (u '' Ioo 0 1) ⊆ O := by
  set Φ := N.model q
  have hΦ : IsDiscModel Φ (N.quarter q) (N.closedQuarter q) := N.isDiscModel q
  set M := invFunOn Φ (closedBall 0 1)
  have hMc : ContinuousOn M (N.closedQuarter q) := hΦ.image_closedBall ▸
    continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hΦ.continuousOn hΦ.injOn
  have hM : ∀ x ∈ N.closedQuarter q, M x ∈ closedBall 0 1 ∧ Φ (M x) = x := fun x hx =>
    ⟨invFunOn_mem (hΦ.image_closedBall.superset hx), invFunOn_eq (hΦ.image_closedBall.superset hx)⟩
  have hMinv : ∀ z ∈ closedBall (0 : ℂ) 1, M (Φ z) = z := fun z hz =>
    hΦ.injOn.leftInvOn_invFunOn hz
  have hKcl : IsClosed (N.closedQuarter q) :=
    (isClosed_le continuous_const (continuous_const.mul (N.height false).continuous)).inter
      (isClosed_le continuous_const (continuous_const.mul (N.height true).continuous))
  have hball : ∀ x ∈ N.closedQuarter q, (M x ∈ ball (0 : ℂ) 1 ↔ x ∈ N.quarter q) := fun x hx => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← (hM x hx).2]
      exact hΦ.image_ball.subset (mem_image_of_mem _ h)
    · obtain ⟨y, hy, e⟩ := hΦ.image_ball.superset h
      rwa [← hΦ.injOn (ball_subset_closedBall hy) (hM x hx).1 (e.trans (hM x hx).2.symm)]
  have hsph : ∀ x ∈ N.closedQuarter q, x ∈ N.graph → M x ∈ sphere (0 : ℂ) 1 := fun x hx hg => by
    refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hM x hx).1)
      (not_lt.1 fun h => ?_))
    exact N.notMem_graph_of_mem_quarter ((hball x hx).1 (mem_ball_zero_iff.2 h)) hg
  have huK : MapsTo u (Icc 0 1) (N.closedQuarter q) := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact (hA h0).1
    · exact (hA h1).1
    · exact ⟨(hum h).1.le, (hum h).2.le⟩
  have hAK : A ⊆ N.closedQuarter q := hA.trans inter_subset_left
  have hMA : ∀ {s : Set F}, s ⊆ N.closedQuarter q → M '' s = closedBall 0 1 ∩ Φ ⁻¹' s :=
    fun {s} hs => by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(hM x (hs hx)).1, show Φ (M x) ∈ s by rw [(hM x (hs hx)).2]; exact hx⟩
      · exact fun ⟨hz, hzs⟩ => ⟨Φ z, hzs, hMinv z hz⟩
  have hclosed : ∀ {s : Set F}, IsClosed s → s ⊆ N.closedQuarter q → IsClosed (M '' s) :=
    fun {s} hs hsK => by
      rw [hMA hsK]
      exact hΦ.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall hs
  have hinjM : InjOn M (N.closedQuarter q) := fun x hx y hy e => by
    rw [← (hM x hx).2, ← (hM y hy).2, e]
  obtain ⟨V, hV, hVO⟩ := continuousOn_iff'.1 hΦ.continuousOn O hO
  obtain ⟨ψ, g, C, hψo, hψs, hψd, hψr, hψX, hψu, hgs, hgb, hgd, hC, hgC, hg0, hpush⟩ :=
    Skein.exists_push_crosscut (Homeomorph.refl ℂ) (γ := M ∘ u) (hMc.comp huc huK)
      (hinjM.comp hui huK)
      (by simpa using hsph _ (hAK h0) (hA h0).2) (by simpa using hsph _ (hAK h1) (hA h1).2)
      (fun t ht => by simpa using (hball _ (huK (Ioo_subset_Icc_self ht))).2 (hum ht))
      (A := M '' A) (by
        rintro _ ⟨x, hx, rfl⟩
        simpa using hsph x (hAK hx) (hA hx).2)
      (hclosed hAc hAK) (hAconn.image M (hMc.mono hAK)) ⟨_, h0, rfl⟩ ⟨_, h1, rfl⟩
      (by
        have e : M '' A \ {(M ∘ u) 0, (M ∘ u) 1} = M '' (A \ {u 0, u 1}) := by
          rw [(hinjM.mono hAK).image_sdiff_subset (insert_subset h0 (singleton_subset_iff.2 h1)),
            image_pair]
          rfl
        rw [e]
        exact hAconn'.image M (hMc.mono (sdiff_subset.trans hAK)))
      (X := M '' X) (hclosed hX hXq)
      (by
        rintro _ ⟨x, hx, rfl⟩
        simpa using (hM x (hXq hx)).1)
      (disjoint_left.2 (by
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
        exact disjoint_left.1 hXA hx (hinjM (hAK hy) (hXq hx) e ▸ hy)))
      (disjoint_left.2 (by
        rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, e⟩
        exact disjoint_left.1 hXu hx
          ⟨t, ht, hinjM (huK (Ioo_subset_Icc_self ht)) (hXq hx) e⟩))
      (by
        rintro _ ⟨x, hx, rfl⟩ hxb
        obtain ⟨C, hCX, hC, hxC, y, hy, hyg⟩ :=
          hreach x hx ((hball x (hXq hx)).1 (by simpa using hxb))
        exact ⟨M '' C, image_mono hCX, hC.image M (hMc.mono (hCX.trans hXq)),
          mem_image_of_mem M hxC, _, mem_image_of_mem M hy,
          by simpa using hsph y (hXq (hCX hy)) hyg⟩)
      (N := V) hV (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hVO.le ⟨show Φ (M x) ∈ O by rw [(hM x (hAK hx)).2]; exact hAO hx,
          (hM x (hAK hx)).1⟩).1)
  have hψb : ∀ p, ψ p ∈ ball (0 : ℂ) 1 := fun p => by
    simpa using hψr (mem_range_self p)
  set e : ℝ × ℝ → F := Φ ∘ ψ
  have hes : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := fun p =>
    (hΦ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hψb p))).comp p hψs.contMDiff.contMDiffAt
  have hed : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e p) := fun p => by
    rw [show e = Φ ∘ ψ from rfl, mfderiv_comp p
      ((hΦ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hψb p))).mdifferentiableAt (by simp))
      (hψs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hΦ.bijective_mfderiv _ (hψb p)).comp (hψd p)
  have hel : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := fun p =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hes.contMDiffOn (hed p)
  have hei : Injective e := fun p p' h => hψo.injective (hΦ.injOn
    (ball_subset_closedBall (hψb p)) (ball_subset_closedBall (hψb p')) h)
  -- the inverse family
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, g z.1 z.2)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hgs
  have hGb : Bijective G := by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← h1] at h2
      exact Prod.ext h1 ((hgb z.1).1 h2)
    · obtain ⟨p, hp⟩ := (hgb w.1).2 w.2
      exact ⟨(w.1, p), Prod.ext rfl hp⟩
  have hGd : ∀ z, Injective (fderiv ℝ G z) := fun z => by
    set L := fderiv ℝ (fun z : ℝ × ℝ × ℝ => g z.1 z.2) z
    have hL : HasFDerivAt (fun z : ℝ × ℝ × ℝ => g z.1 z.2) L z :=
      (hgs.differentiable (by simp) z).hasFDerivAt
    rw [(hasFDerivAt_fst.prodMk hL : HasFDerivAt G _ z).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ : v.1 = 0 ∧ L v = 0 := Prod.mk.inj hv
    have hpart : HasFDerivAt (g z.1) (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) z.2 :=
      HasFDerivAt.comp (g := fun z : ℝ × ℝ × ℝ => g z.1 z.2) (f := fun p => (z.1, p)) z.2
        (show HasFDerivAt _ L (z.1, z.2) from hL) (hasFDerivAt_prodMk_right z.1 z.2)
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    rw [hv'] at hv2 ⊢
    rw [(hgd z.1 z.2).1 (a₁ := v.2) (a₂ := 0) (by rw [hpart.fderiv, map_zero]; exact hv2)]
    rfl
  obtain ⟨Γ, hΓ⟩ := exists_diffeomorph_of_bijective hG hGb hGd
  set gi : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => (Γ.symm (s, p)).2
  have hgis : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => gi z.1 z.2 :=
    contDiff_snd.comp Γ.symm.contMDiff.contDiff
  have hgi1 : ∀ s p, gi s (g s p) = p := fun s p => by
    show (Γ.symm (G (s, p))).2 = p
    rw [← congrFun hΓ, Γ.symm_apply_apply]
  have hgi2 : ∀ s p, g s (gi s p) = p := fun s p => by
    obtain ⟨p', rfl⟩ := (hgb s).2 p
    rw [hgi1]
  have hiso := isIsotopicToIdIn_extendById (φ := g) (ψ := gi) hel
    (hC.image hel.contMDiff.continuous) hgs hgis hgi1 hgi2 (fun p => congrFun hg0 p)
    (fun t a b h => congrArg (fun x => e (g t x)) (hei h))
    (fun t a b h => congrArg (fun x => e (gi t x)) (hei h)) hgC
    (U := N.quarter q \ X) (by
      rintro _ ⟨p, -, rfl⟩
      refine ⟨hΦ.image_ball.subset ⟨_, hψb p, rfl⟩, fun hx => ?_⟩
      exact disjoint_left.1 hψX (mem_range_self p)
        ⟨e p, hx, hMinv _ (ball_subset_closedBall (hψb p))⟩)
  refine ⟨_, hiso, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  obtain ⟨p, hp⟩ := hψu (mem_image_of_mem (M ∘ u) ht)
  have hpe : e p = u t := by
    show Φ (ψ p) = u t
    rw [hp]
    exact (hM _ (huK (Ioo_subset_Icc_self ht))).2
  rw [← hpe, extendById_apply hei]
  have := hpush p (hp ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  exact (hVO.ge ⟨this, ball_subset_closedBall (hψb _)⟩).1

end Canon.Necklace

end
