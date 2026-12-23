import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.DiscUnion
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.BandParallel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.BandSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CollarTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.LevelShrink
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.MovedSheet

/-!
# A sheet that is an angle of the level at the handles

For a filling, a sheet with a band rim is moved to one that near the cylinder of each handle is a
straight angle of the level, so that the rim circles parallel to filled sutures are those in the
boxes: the bands are squeezed, the sheet is turned in them and then the level is squeezed.

## Main results

* `Canon.Sutured.IsFilling.exists_levelSheet`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M}

/-- A straight angle has its levels in the middle. -/
theorem IsStraightAngle.abs_lt_of_exp_eq_one {θ : ℝ → ℝ} (h : IsStraightAngle θ) {t : ℝ}
    (ht : Circle.exp (θ t) = 1) : |t| < 1 / 2 := by
  by_contra! hge
  rcases le_abs.1 hge with h' | h'
  · exact h.ne_one.2.2 (h.eq_of_ge t h' ▸ ht)
  · exact h.ne_one.1 (h.eq_of_le t (by linarith) ▸ ht)

/-- Turns of a sheet with disjoint supports go together along a path of sheets. -/
private theorem exists_movedSheet_of_turns {α : Type*} [Finite α] (hφ : P.IsSheet φ)
    {D : α → ℝ × N → ℝ} {K U : α → Set N} (hU : ∀ i, IsOpen (U i))
    (hUd : Pairwise fun i j => Disjoint (U i) (U j)) (hK : ∀ i, IsClosed (K i))
    (hKU : ∀ i, K i ⊆ U i) (hD : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (D i))
    (hD0 : ∀ i y, D i (0, y) = 0) (hDK : ∀ i v, ∀ y ∉ K i, D i (v, y) = 0)
    (hsheet : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1,
      P.IsSheet fun y => φ y * (Circle.exp (D i (v, y)) : ℂ)) :
    ∃ φ₁ : N → ℂ, P.IsMovedSheet φ P φ₁ ∧
      (∀ i, ∀ y ∈ U i, φ₁ y = φ y * (Circle.exp (D i (1, y)) : ℂ)) ∧
      ∀ y, (∀ i, y ∉ K i) → φ₁ =ᶠ[𝓝 y] φ := by
  classical
  have := Fintype.ofFinite α
  set T : ℝ × N → ℝ := fun p => ∑ i, D i p
  have hT : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ T := contMDiff_finsetSum fun i _ => hD i
  set Φ : ℝ → N → ℂ := fun v y => φ y * (Circle.exp (T (v, y)) : ℂ)
  have hU' : ∀ i, ∀ y ∈ U i, ∀ v, T (v, y) = D i (v, y) := fun i y hy v =>
    Finset.sum_eq_single i (fun j _ hj => hDK j v y fun h =>
      disjoint_left.1 (hUd hj) (hKU j h) hy) (by simp)
  have hK' : ∀ y, (∀ i, y ∉ K i) → ∀ v, Φ v =ᶠ[𝓝 y] φ := fun y hy v => by
    filter_upwards [(isClosed_iUnion_of_finite hK).isOpen_compl.mem_nhds
      (show y ∉ ⋃ i, K i by simpa using hy)] with z hz
    simp [Φ, show T (v, z) = 0 from Finset.sum_eq_zero fun i _ =>
      hDK i v z fun h => hz (mem_iUnion.2 ⟨i, h⟩)]
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2 := by
    have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * Complex.exp (q.2 * Complex.I) :=
      contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    refine (hF.contMDiff.comp ((hφ.contMDiff.comp contMDiff_snd).prodMk_space hT)).congr
      fun p => ?_
    simp [Φ, Circle.coe_exp]
  -- near each point the stage is that of one turn
  have hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y, ∃ χ, P.IsSheet χ ∧ Φ v =ᶠ[𝓝 y] χ := fun v hv y => by
    by_cases hy : ∃ i, y ∈ U i
    · obtain ⟨i, hi⟩ := hy
      refine ⟨_, hsheet i v hv, ?_⟩
      filter_upwards [(hU i).mem_nhds hi] with z hz
      simp [Φ, hU' i z hz v]
    · exact ⟨φ, hφ, hK' y (fun i h => hy ⟨i, hKU i h⟩) v⟩
  have hsh : ∀ v ∈ Icc (0 : ℝ) 1, P.IsSheet (Φ v) := fun v hv =>
    ⟨hΦ.comp (contMDiff_const.prodMk contMDiff_id), fun y hy => by
      obtain ⟨χ, hχ, he⟩ := hloc v hv y
      rw [he.self_of_nhds]
      exact hχ.norm_eq_one y hy, fun y hy h1 => by
      obtain ⟨χ, hχ, he⟩ := hloc v hv y
      have he' : (fun z => (Φ v z).im) =ᶠ[𝓝 y] fun z => (χ z).im := he.fun_comp Complex.im
      rw [he'.mfderiv_eq]
      exact hχ.regular y hy (he.self_of_nhds.symm.trans h1), fun y hy h1 => by
      obtain ⟨χ, hχ, he⟩ := hloc v hv y
      have he' : (fun z => (P.height z, (Φ v z).im)) =ᶠ[𝓝 y]
          fun z => (P.height z, (χ z).im) := EventuallyEq.rfl.prodMk (he.fun_comp Complex.im)
      rw [he'.mfderiv_eq]
      exact hχ.transverse y hy (he.self_of_nhds.symm.trans h1), fun y hy hs h1 => by
      obtain ⟨χ, hχ, he⟩ := hloc v hv y
      have he' : (fun z => (P.height z, P.sign z, (Φ v z).im)) =ᶠ[𝓝 y]
          fun z => (P.height z, P.sign z, (χ z).im) :=
        EventuallyEq.rfl.prodMk (EventuallyEq.rfl.prodMk (he.fun_comp Complex.im))
      rw [he'.mfderiv_eq]
      exact hχ.transverse_sutures y hy hs (he.self_of_nhds.symm.trans h1), fun y hy => by
      obtain ⟨χ, hχ, he⟩ := hloc v hv y
      rw [he.self_of_nhds]
      exact hχ.ne_one_of_filled y hy⟩
  have h0 : Φ 0 = φ := funext fun y => by
    simp [Φ, show T (0, y) = 0 from Finset.sum_eq_zero fun i _ => hD0 i y]
  have hmv := Piece.IsMovedSheet.of_path (Piece.HasSameSets.refl P) (Φ := Φ) ⟨hΦ, hsh⟩
    (F := fun y => T (1, y))
      (hT.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    fun y _ => by rw [h0]; simp [Φ, Circle.coe_exp]
  rw [h0] at hmv
  exact ⟨Φ 1, hmv, fun i y hy => by simp [Φ, hU' i y hy 1], fun y hy => hK' y hy 1⟩

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A rim point on a level circle of the collar near which the sheet is a straight angle of the
level is parallel to a filled suture. -/
private theorem IsCollarChart.isParallelToFilled_of_level {x : N} {e : ℂ × ℝ → M}
    {E : OpenPartialHomeomorph (ℂ × ℝ) N} (h : IsCollarChart ι P x e E) {ψ : N → ℂ}
    {θ : ℝ → ℝ} (hθ : IsStraightAngle θ) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hst : ∀ p ∈ E.source, ‖p.1‖ = 1 → |p.2| ≤ 2 * lam → ψ (E p) = Circle.exp (θ (p.2 / lam)))
    {w : ℂ} (hw : ‖w‖ = 1) {s : ℝ} (hs : |s| ≤ 2 * lam) (hy : E (w, s) ∈ P.rim ψ) :
    P.IsParallelToFilled ψ (E (w, s)) := by
  obtain ⟨hlam0, hlam1⟩ := hlam
  have hsrc : ∀ v : ℂ, ‖v‖ = 1 → ∀ t : ℝ, |t| < 2 → (v, t) ∈ E.source := fun v hv t ht =>
    h.mem_source_of_norm_eq_one hv (abs_lt.1 ht)
  have hs2 : |s| < 2 := hs.trans_lt (by linarith)
  have h1 : Circle.exp (θ (s / lam)) = 1 :=
    Subtype.ext (((hst _ (hsrc w hw s hs2) hw hs).symm.trans hy.2).trans Circle.coe_one.symm)
  have hmid := abs_lt.1 (hθ.abs_lt_of_exp_eq_one h1)
  have hs' : |s| < lam := by
    have := hθ.abs_lt_of_exp_eq_one h1
    rw [abs_div, abs_of_pos hlam0, div_lt_iff₀ hlam0] at this
    linarith
  have hs0 : s ≠ 0 := fun h0 => hθ.ne_one.2.1 (by simpa [h0] using h1)
  -- near the level there is no other
  obtain ⟨I, hI, hIo, hsI⟩ : ∃ I : Set ℝ,
      (∀ t ∈ I, |t| < 2 * lam ∧ (Circle.exp (θ (t / lam)) = 1 → t = s)) ∧ IsOpen I ∧ s ∈ I := by
    refine eventually_nhds_iff.1 ?_
    have hd : HasDerivAt (fun t => Real.sin (θ (t / lam)))
        (Real.cos (θ (s / lam)) * (deriv θ (s / lam) * (1 / lam))) s :=
      (((hθ.contDiff.differentiable (by simp)) _).hasDerivAt.comp s
        ((hasDerivAt_id' s).div_const lam)).sin
    have hcos : Real.cos (θ (s / lam)) = 1 := by
      have := congrArg (fun z : Circle => (z : ℂ).re) h1
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
    have hne := hd.eventually_ne (c := 0) (by
      rw [hcos, one_mul]
      exact (mul_pos (hθ.deriv_pos _ hmid) (one_div_pos.2 hlam0)).ne')
    filter_upwards [eventually_nhdsWithin_iff.1 hne,
      continuous_abs.continuousAt.eventually (gt_mem_nhds (show |s| < 2 * lam by linarith))]
        with t ht ht'
    refine ⟨ht', fun he => by_contra fun hts => ht hts ?_⟩
    have := congrArg (fun z : Circle => (z : ℂ).im) he
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
  have hcirc : sphere (0 : ℂ) 1 ×ˢ {s} ⊆ E.source := fun p hp =>
    hsrc p.1 (mem_sphere_zero_iff_norm.1 hp.1) p.2 (by rw [show p.2 = s from hp.2]; exact hs2)
  set L := E '' (sphere (0 : ℂ) 1 ×ˢ {s})
  have hcl : IsClosed L := ((isCompact_sphere _ _).prod isCompact_singleton).image_of_continuousOn
    (E.continuousOn.mono hcirc) |>.isClosed
  have hLsub : L ⊆ P.rim ψ := by
    rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
    obtain rfl : t = s := ht
    have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    exact ⟨(h.mem_edge _ (hsrc v hv' t hs2)).2 hv',
      by rw [hst _ (hsrc v hv' t hs2) hv' hs, h1, Circle.coe_one]⟩
  have hpart : Chartwise.IsClopenPart L (P.rim ψ) := ⟨hLsub, hcl, by
    rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
    obtain rfl : t = s := ht
    filter_upwards [(E.isOpen_image_of_subset_source
      (E.open_source.inter (isOpen_univ.prod hIo)) inter_subset_left).mem_nhds
        ⟨(v, t), ⟨hsrc v (mem_sphere_zero_iff_norm.1 hv) t hs2, mem_univ _, hsI⟩, rfl⟩]
      with z hz hzr
    obtain ⟨p, ⟨hp, -, hpI⟩, rfl⟩ := hz
    have hn : ‖p.1‖ = 1 := (h.mem_edge p hp).1 hzr.1
    refine mem_image_of_mem E ⟨mem_sphere_zero_iff_norm.2 hn, (hI _ hpI).2 (Subtype.ext ?_)⟩
    rw [← hst p hp hn (hI _ hpI).1.le, hzr.2, Circle.coe_one]⟩
  have hLconn : IsPreconnected L :=
    ((isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1).prod
      isPreconnected_singleton).image _ (E.continuousOn.mono hcirc)
  have hL : connectedComponentIn (P.rim ψ) (E (w, s)) = L := by
    have hwL : E (w, s) ∈ L := mem_image_of_mem E ⟨mem_sphere_zero_iff_norm.2 hw, rfl⟩
    rw [← hpart.connectedComponentIn_eq hwL]
    exact (connectedComponentIn_subset _ _).antisymm
      (hLconn.subset_connectedComponentIn hwL subset_rfl)
  set c : Circle × ℝ → N := fun a => E ((a.1 : ℂ), s * (1 - a.2))
  have hm : ∀ (z : Circle) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      ((z : ℂ), s * (1 - u)) ∈ E.source := fun z u hu => by
    refine hsrc _ (Circle.norm_coe z) _ ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact (mul_le_of_le_one_right (abs_nonneg s) (by linarith [hu.1])).trans_lt hs2
  have hcc : Continuous fun a : Circle × ℝ => ((a.1 : ℂ), s * (1 - a.2)) := by fun_prop
  refine ⟨hy, c, E.continuousOn.comp hcc.continuousOn fun a ha => hm a.1 a.2 ha.2,
    fun a ha b hb he => ?_, fun a ha => (h.mem_edge _ (hm a.1 a.2 ha.2)).2 (Circle.norm_coe a.1),
    ?_, fun z => ?_, fun z u hu => ?_⟩
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (E.injOn (hm a.1 a.2 ha.2) (hm b.1 b.2 hb.2) he)
    exact Prod.ext (Subtype.ext h2) (sub_right_injective (mul_left_cancel₀ hs0 h3))
  · rw [hL]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩
      obtain rfl : u = 0 := hu
      exact mem_image_of_mem E ⟨by simp [Circle.norm_coe], by simp⟩
    · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      obtain rfl : t = s := ht
      exact ⟨(⟨v, hv⟩, 0), ⟨mem_univ _, rfl⟩, by simp [c]⟩
  · refine connectedComponentIn_subset P.filled x ?_
    rw [← h.circle]
    exact mem_image_of_mem E ⟨by simp [Circle.norm_coe], by simp⟩
  · have hmem := hm z u ⟨hu.1, hu.2.le⟩
    exact fun h0 => mul_ne_zero hs0 (sub_ne_zero.2 hu.2.ne')
      ((h.sign _ hmem (Circle.norm_coe z)).2.1 h0)

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A sheet with narrow bands is turned at all handles: off the parallel circles it keeps its rim
and the values about it, at the handles it is a straight angle of the level scaled by `lam`. -/
private theorem exists_turned_collars {α : Type*} [Finite α] (hφ : P.IsSheet φ)
    (xp : α → N) (hxp : ∀ i, xp i ∈ P.filled)
    (hrep : ∀ x ∈ P.filled, ∃ i, x ∈ connectedComponentIn P.filled (xp i))
    (e : α → ℂ × ℝ → M) (E : α → OpenPartialHomeomorph (ℂ × ℝ) N)
    (hE : ∀ i, IsCollarChart ι P (xp i) (e i) (E i))
    (hd : Pairwise fun i j => Disjoint (E i).target (E j).target)
    {η : α → ℝ} (hη : ∀ i, η i ∈ Ioc (0 : ℝ) 1)
    (hηS : ∀ i, ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η i) (η i),
      0 < fderiv ℝ (P.sign ∘ E i) (w, t) (0, 1))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hrη : ∀ i, ∀ w ∈ sphere (0 : ℂ) 1,
      r < |P.sign (E i (w, η i))| ∧ r < |P.sign (E i (w, -η i))|)
    (hb : P.HasBandRimOfWidth φ r) :
    ∃ (φ₂ : N → ℂ) (θ : α → ℝ → ℝ) (lam ρ : ℝ), lam ∈ Ioo (0 : ℝ) 1 ∧ 0 < ρ ∧
      P.IsMovedSheet φ P φ₂ ∧ (∀ i, IsStraightAngle (θ i)) ∧
      (∀ i, ∀ p ∈ (E i).source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ → |p.2| ≤ 2 * lam →
        φ₂ (E i p) = Circle.exp (θ i (p.2 / lam))) ∧
      P.rim φ₂ \ {y | P.IsParallelToFilled φ₂ y} = P.rim φ \ {y | P.IsParallelToFilled φ y} ∧
      (∀ y ∈ P.rim φ₂, ¬ P.IsParallelToFilled φ₂ y → φ₂ =ᶠ[𝓝 y] φ) ∧
      ∀ y ∈ P.rim φ₂, P.IsParallelToFilled φ₂ y ↔
        ∃ i, y ∈ E i '' (sphere 0 1 ×ˢ Icc (-(2 * lam)) (2 * lam)) := by
  classical
  choose θb hmono hcont hl hu heq using fun i => hb.1 (xp i) (hxp i)
  choose θ hθ lam₀ hlam₀ hturn using fun i => (hE i).exists_levelTurn (hxp i) hφ (hη i) (hηS i)
    hr (hrη i) (hmono i) (hcont i) (hl i) (hu i) (heq i)
  obtain ⟨lam, ⟨hlamle, hlam1⟩, hlam0⟩ := (((eventually_all.2 fun i =>
    (Iic_mem_nhds (hlam₀ i) : ∀ᶠ l in 𝓝 (0 : ℝ), l ≤ lam₀ i)).and
      (gt_mem_nhds one_pos : ∀ᶠ l in 𝓝 (0 : ℝ), l < 1)).filter_mono nhdsWithin_le_nhds
    |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  choose D K ρ' hρ' hDs hD0 hKc hKt hDK hsheet hst hKC hBC hCt hCB using fun i =>
    hturn i lam ⟨hlam0, hlamle i⟩
  obtain ⟨ρ, hρle, hρ⟩ := ((eventually_all.2 fun i =>
    (Iic_mem_nhds (hρ' i) : ∀ᶠ l in 𝓝 (0 : ℝ), l ≤ ρ' i)).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨φ₂, hmv, hon, hoff⟩ := exists_movedSheet_of_turns hφ (fun i => (E i).open_target) hd
    (fun i => (hKc i).isClosed) hKt hDs hD0 hDK hsheet
  set F : Set N := {z | z ∈ P.edge ∧ |P.sign z| ≤ r}
  set C : α → Set N := fun i => connectedComponentIn F (xp i)
  have hfF : ∀ z ∈ P.filled, z ∈ F := fun z hz => by
    refine ⟨(P.filled_subset hz).1, ?_⟩
    rw [(P.filled_subset hz).2, abs_zero]
    exact hr.1.le
  have hxF : ∀ i, xp i ∈ F := fun i => hfF _ (hxp i)
  have hCF : ∀ i, C i ⊆ F := fun i => connectedComponentIn_subset _ _
  have hband : ∀ y, y ∈ P.filledBand r → ∃ i, y ∈ C i := by
    rintro y ⟨x, hx, hy⟩
    obtain ⟨i, hi⟩ := hrep x hx
    refine ⟨i, ?_⟩
    have hxC : x ∈ C i := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hxp i))
      (fun z hz => hfF z (connectedComponentIn_subset _ _ hz)) hi
    rwa [show C i = connectedComponentIn F x from connectedComponentIn_eq hxC]
  have hCc : ∀ i, IsClosed (C i) := fun i => by
    have hF : IsClosed F :=
      P.isCompact_edge.isClosed.inter (isClosed_le P.continuous_sign.abs continuous_const)
    simp only [C]
    rw [connectedComponentIn_eq_image (hxF i)]
    exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hkeep : ∀ y ∈ P.edge, (∀ i, y ∉ C i) → φ₂ =ᶠ[𝓝 y] φ := fun y hy hn =>
    hoff y fun i hi => hn i (hKC i y hi hy)
  -- the rim off the bands
  set R := {y ∈ P.rim φ | ∀ i, y ∉ C i}
  have hRc : IsClosed R := by
    choose U hU hUC using fun i => isOpen_induced_iff.1
      (Piece.isOpen_band_diff_ends (P := P) (xp i) r)
    have hUC' : ∀ i, ∀ z ∈ P.edge, z ∈ U i ↔ z ∈ C i ∧ |P.sign z| < r := fun i z hz =>
      Set.ext_iff.1 (hUC i) ⟨z, hz⟩
    have hR : R = P.rim φ ∩ (⋃ i, U i)ᶜ := Set.ext fun y => and_congr_right fun hy => by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine forall_congr' fun i => not_congr ⟨fun h => ?_, fun h =>
        ((hUC' i y hy.1).1 h).1⟩
      refine (hUC' i y hy.1).2 ⟨h, (hCF i h).2.lt_of_ne fun he => ?_⟩
      have h1 := hy.2
      rw [heq i y h, Circle.coe_eq_one] at h1
      rcases (abs_eq hr.1.le).1 he with he | he <;> rw [he] at h1
      exacts [hu i h1, hl i h1]
    rw [hR]
    exact ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)).inter
        (isOpen_iUnion hU).isClosed_compl
  have hR2 : R ⊆ P.rim φ₂ := fun y hy =>
    ⟨hy.1.1, (hkeep y hy.1.1 hy.2).self_of_nhds.trans hy.1.2⟩
  have hcompl : ∀ y ∈ R, ∀ᶠ z in 𝓝 y, ∀ i, z ∉ C i := fun y hy =>
    eventually_all.2 fun i => (hCc i).isOpen_compl.mem_nhds (hy.2 i)
  have hRφ : Chartwise.IsClopenPart R (P.rim φ) := ⟨fun y hy => hy.1, hRc, fun y hy =>
    (hcompl y hy).mono fun z hz hzr => ⟨hzr, hz⟩⟩
  have hRφ₂ : Chartwise.IsClopenPart R (P.rim φ₂) := ⟨hR2, hRc, fun y hy =>
    ((hcompl y hy).and (hkeep y hy.1.1 hy.2)).mono fun z ⟨hz, he⟩ hzr =>
      ⟨⟨hzr.1, he.symm.trans hzr.2⟩, hz⟩⟩
  have hstraight : ∀ i, ∀ p ∈ (E i).source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ → |p.2| ≤ 2 * lam →
      φ₂ (E i p) = Circle.exp (θ i (p.2 / lam)) := fun i p hp h1 h2 h3 => by
    rw [hon i _ ((E i).map_source hp)]
    exact hst i p hp h1 (h2.trans (add_le_add le_rfl (hρle i))) h3
  have hpar₂ : ∀ i, ∀ y ∈ P.rim φ₂, y ∈ E i '' (sphere 0 1 ×ˢ Icc (-(2 * lam)) (2 * lam)) →
      P.IsParallelToFilled φ₂ y := by
    rintro i _ hy ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
    refine (hE i).isParallelToFilled_of_level (hθ i)
      ⟨hlam0, hlam1⟩ (fun p hp hn hp2 => hstraight i p hp hn.ge (by rw [hn]; nlinarith) hp2)
      (mem_sphere_zero_iff_norm.1 hw) (abs_le.2 hs) hy
  -- where the rim of the turned sheet is
  have hrim₂ : ∀ y ∈ P.rim φ₂, y ∈ R ∨
      ∃ i, y ∈ E i '' (sphere 0 1 ×ˢ Icc (-(2 * lam)) (2 * lam)) := fun y hy => by
    by_cases hC : ∃ i, y ∈ C i
    · obtain ⟨i, hi⟩ := hC
      refine .inr ⟨i, ?_⟩
      have hφ₂ := hon i y (hCt i hi)
      exact image_mono (prod_mono_right ((Ioo_subset_Ioo (by linarith) (by linarith)).trans
        Ioo_subset_Icc_self)) (hCB i y hi (hφ₂.symm.trans hy.2))
    · simp only [not_exists] at hC
      exact .inl ⟨⟨hy.1, (hkeep y hy.1 hC).self_of_nhds.symm.trans hy.2⟩, hC⟩
  have hparφ : ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y ↔ y ∉ R := fun y hy => by
    refine ⟨fun hp hyR => ?_, fun hyR => ?_⟩
    · obtain ⟨i, hi⟩ := hband y (hb.2 y hp)
      exact hyR.2 i hi
    · obtain ⟨i, hi⟩ : ∃ i, y ∈ C i := by
        by_contra! h
        exact hyR ⟨hy, h⟩
      exact hφ.isParallelToFilled_of_mem_band (hxp i) hr.1 hr.2 (hmono i) (hcont i) (hl i) (hu i)
        (heq i) hy hi
  have hparR : ∀ y ∈ R, ¬ P.IsParallelToFilled φ₂ y := fun y hy ⟨_, c, hc⟩ => by
    refine (hparφ y hy.1).1 ⟨hy.1, c, ?_⟩ hy
    rwa [← hRφ.connectedComponentIn_eq hy, hRφ₂.connectedComponentIn_eq hy]
  have hnpar : ∀ y ∈ P.rim φ₂, ¬ P.IsParallelToFilled φ₂ y → y ∈ R := fun y hy hn =>
    (hrim₂ y hy).resolve_right fun ⟨i, hi⟩ => hn (hpar₂ i y hy hi)
  refine ⟨φ₂, θ, lam, ρ, ⟨hlam0, hlam1⟩, hρ, hmv, hθ, hstraight, Set.ext fun y => ⟨fun hy => ?_,
    fun hy => ?_⟩, fun y hy hn => hkeep y hy.1 (hnpar y hy hn).2,
    fun y hy => ⟨fun hp => (hrim₂ y hy).resolve_left fun hR => hparR y hR hp,
      fun ⟨i, hi⟩ => hpar₂ i y hy hi⟩⟩
  · have hR := hnpar y hy.1 hy.2
    exact ⟨hR.1, fun hp => (hparφ y hR.1).1 hp hR⟩
  · have hR : y ∈ R := by_contra fun h => hy.2 ((hparφ y hy.1).2 h)
    exact ⟨hR2 hR, hparR y hR⟩

omit [T2Space M] in
/-- The bands squeezed, the sheet turned along a path to an angle of the level and squeezed along
the level: near the cylinder of each handle it is a straight angle, the circles parallel to filled
sutures are those in the boxes, and off them the rim is that of `φ` moved by `Ψ`. -/
theorem IsFilling.exists_levelSheet (hQ : IsFilling ι γ P Q)
    (hφ : P.IsSheet φ) (hb : P.HasBandRim φ) :
    ∃ (φ₁ : N → ℂ) (Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (e : N → ℂ × ℝ → M) (τ θ : N → ℝ → ℝ) (ρ : ℝ),
      0 < ρ ∧ P.IsMovedSheet φ P φ₁ ∧ P.HasSameSets (P.comap Ψ) ∧
      P.rim φ₁ \ {y | P.IsParallelToFilled φ₁ y} =
        Ψ ⁻¹' (P.rim φ \ {y | P.IsParallelToFilled φ y}) ∧
      (∀ y ∈ P.rim φ₁, ¬ P.IsParallelToFilled φ₁ y → φ₁ =ᶠ[𝓝 y] φ ∘ Ψ) ∧
      (∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) ∧ IsStraightAngle (θ x) ∧
        ∀ y ∈ P.side, ∀ p ∈ handleBox, ‖p.1‖ < 1 + ρ → ι y = e x p →
          φ₁ y = Circle.exp (θ x p.2)) ∧
      (∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
        e y = e x ∧ τ y = τ x ∧ θ y = θ x) ∧
      (∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
        Disjoint (e x '' handleBox) (e y '' handleBox)) ∧
      (∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox) ∧
      ∀ y ∈ P.rim φ₁,
        P.IsParallelToFilled φ₁ y ↔ ∃ x ∈ P.filled, ι y ∈ e x '' handleBox := by
  classical
  obtain ⟨e, τ, E, hch, hconst, hdisj, hcov⟩ := hQ.exists_collarCharts
  obtain ⟨ν, μ, hν, hμid, hμmono, hμlt, hch', hcov'⟩ := IsFilling.exists_levelShrink
    (fun x hx => (hch x hx).1) (fun x hx y hy => ⟨(hconst x hx y hy).1, (hconst x hx y hy).2.1⟩)
    hcov
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := hQ.exists_nhds
  have hinj : InjOn ι U := injOn_iff_injective.2 hιo.injective
  -- one chart for each filled suture
  let α := P.filledCircles
  have : Finite α := P.finite_filledCircles.to_subtype
  have hpt : ∀ i : α, ∃ x ∈ P.filled, connectedComponentIn P.filled x = i.1 := fun i => i.2
  choose xp hxp hxc using hpt
  let idx : ∀ x ∈ P.filled, α := fun x hx => ⟨_, mem_image_of_mem _ hx⟩
  have hxm : ∀ x (hx : x ∈ P.filled), x ∈ connectedComponentIn P.filled (xp (idx x hx)) :=
    fun x hx => by rw [hxc]; exact mem_connectedComponentIn hx
  have hidx : ∀ x (hx : x ∈ P.filled), e x = e (xp (idx x hx)) ∧ E x = E (xp (idx x hx)) :=
    fun x hx => let h := hconst _ (hxp _) x (hxm x hx); ⟨h.1, h.2.2⟩
  have hd : Pairwise fun i j : α => Disjoint (E (xp i)).target (E (xp j)).target := fun i j hij =>
    (hdisj _ (hxp i) _ (hxp j) fun hm => hij (Subtype.ext (by
      rw [← hxc i, ← hxc j, connectedComponentIn_eq hm]))).2
  choose η hη hηS using fun i : α => (hch _ (hxp i)).2.exists_deriv_sign_pos
  -- the width of the bands
  have hedge : ∀ i : α, ∀ t : ℝ, t ≠ 0 → |t| < 2 → ∃ b > (0 : ℝ), ∀ w ∈ sphere (0 : ℂ) 1,
      b < |P.sign (E (xp i) (w, t))| := fun i t ht ht2 => by
    have hE := (hch _ (hxp i)).2
    have hm : ∀ w ∈ sphere (0 : ℂ) 1, (w, t) ∈ (E (xp i)).source := fun w hw =>
      hE.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hw) (abs_lt.1 ht2)
    obtain ⟨b, hb, hbw⟩ := (isCompact_sphere (0 : ℂ) 1).exists_forall_le'
      (f := fun w => |P.sign (E (xp i) (w, t))|) (a := 0)
      ((P.continuous_sign.comp_continuousOn ((E (xp i)).continuousOn.comp
        (Continuous.prodMk_left t).continuousOn hm)).abs)
      fun w hw => abs_pos.2 fun h0 =>
        ht ((hE.sign _ (hm w hw) (mem_sphere_zero_iff_norm.1 hw)).2.1 h0)
    exact ⟨b / 2, half_pos hb, fun w hw => (half_lt_self hb).trans_le (hbw w hw)⟩
  have hη2 : ∀ i, |η i| < 2 := fun i => by
    rw [abs_of_pos (hη i).1]; linarith [(hη i).2]
  choose b hb0 hbw using fun i => hedge i (η i) (hη i).1.ne' (hη2 i)
  choose b' hb0' hbw' using fun i =>
    hedge i (-η i) (neg_ne_zero.2 (hη i).1.ne') (by rw [abs_neg]; exact hη2 i)
  obtain ⟨δ, hδ0, hδ1, hδb⟩ := hb
  have he₁ : ∀ᶠ l in 𝓝 (0 : ℝ), l ≤ δ := Iic_mem_nhds hδ0
  have he₂ : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ i, l ≤ min (b i) (b' i) :=
    eventually_all.2 fun i => Iic_mem_nhds (lt_min (hb0 i) (hb0' i))
  obtain ⟨r, ⟨hr_le, hrb⟩, hr0⟩ := (((he₁.and he₂).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨Ψ₁, hΨ₁, hband⟩ := P.exists_bandSqueeze ⟨hδ0, hδ1⟩ hδb ⟨hr0, hr_le⟩
  have hmv₁ := Piece.IsMovedSheet.of_diffeomorph hφ hΨ₁
  obtain ⟨φ₂, θ, lam, ρ₀, hlam, hρ₀, hmv₂, hθ, hst, hrim, hev, hpar⟩ :=
    exists_turned_collars hmv₁.isSheet xp hxp (fun x hx => ⟨idx x hx, hxm x hx⟩)
      (fun i => e (xp i)) (fun i => E (xp i)) (fun i => (hch _ (hxp i)).2) hd hη hηS
      ⟨hr0, hr_le.trans hδ1⟩
      (fun i w hw => ⟨((hrb i).trans (min_le_left _ _)).trans_lt (hbw i w hw),
        ((hrb i).trans (min_le_right _ _)).trans_lt (hbw' i w hw)⟩) hband
  obtain ⟨hlam0, hlam1⟩ := hlam
  -- the level squeezed
  have hcolsrc : ∀ i : α, ∃ u : Set ℂ, IsOpen u ∧ sphere (0 : ℂ) 1 ⊆ u ∧
      u ×ˢ Icc (-(2 - ν)) (2 - ν) ⊆ (E (xp i)).source := fun i => by
    obtain ⟨u, v, hu, -, hsu, htv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
      (isCompact_Icc (a := -(2 - ν)) (b := 2 - ν)) (E (xp i)).open_source
      fun p hp => (hch _ (hxp i)).2.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hp.1)
        ⟨by linarith [hp.2.1, hν.1], by linarith [hp.2.2, hν.1]⟩
    exact ⟨u, hu, hsu, (prod_mono_right htv).trans huv⟩
  choose u hu hsu hus using hcolsrc
  obtain ⟨ρ₁, ⟨hρ₁, -⟩, hρu⟩ := exists_norm_sq_margin (isOpen_iInter_of_finite hu)
    (subset_iInter hsu)
  set ρ₂ := min ρ₀ ρ₁
  have hρ₂ : 0 < ρ₂ := lt_min hρ₀ hρ₁
  obtain ⟨g, G, hG, hGsub, hgfix, hgkeep, hgeq⟩ := exists_levelSqueeze (lam := lam) (ν := ν)
    ⟨hlam0, hlam1⟩ ⟨hν.1, hν.2.trans (by norm_num)⟩ hρ₂
  have hGs : ∀ i, G ⊆ (E (xp i)).source := fun i p hp => hus i
    ⟨mem_iInter.1 (hρu p.1 ((hGsub hp).1.trans (min_le_right _ _))) i, abs_le.1 (hGsub hp).2⟩
  obtain ⟨Ψ₂, hΨE, hΨfix⟩ := exists_diffeomorph_transplant_family (fun i => E (xp i))
    (fun i => (hch _ (hxp i)).2.contMDiffOn) (fun i => (hch _ (hxp i)).2.contMDiffOn_symm) hd g hG
    hGs hgfix
  have hgG : ∀ p ∈ G, g p ∈ G := fun p hp => by_contra fun h' =>
    h' ((g.injective (hgfix _ h')).symm ▸ hp)
  have hcases : ∀ y, Ψ₂ y = y ∨ ∃ i, ∃ p ∈ G, y = E (xp i) p ∧ Ψ₂ y = E (xp i) (g p) := fun y => by
    by_cases h : ∃ i, y ∈ E (xp i) '' G
    · obtain ⟨i, p, hp, rfl⟩ := h
      exact .inr ⟨i, p, hp, rfl, hΨE i p (hGs i hp)⟩
    · exact .inl (hΨfix y fun i hi => h ⟨i, hi⟩)
  have hsigns : ∀ y, (Ψ₂ y ∈ P.side ↔ y ∈ P.side) ∧ (y ∈ P.edge → (0 < P.sign (Ψ₂ y) ↔
      0 < P.sign y) ∧ (P.sign (Ψ₂ y) = 0 ↔ P.sign y = 0)) ∧ (Ψ₂ y ∈ P.filled ↔ y ∈ P.filled) :=
    fun y => by
    rcases hcases y with h | ⟨i, p, hp, rfl, h⟩
    · simp [h]
    have hE := (hch _ (hxp i)).2
    have hs : p ∈ (E (xp i)).source := hGs i hp
    have hs' : g p ∈ (E (xp i)).source := hGs i (hgG p hp)
    obtain ⟨h1, h2, h3⟩ := hgkeep p
    rw [h, hE.mem_side _ hs, hE.mem_side _ hs', h1]
    have hsign : E (xp i) p ∈ P.edge → (0 < P.sign (E (xp i) (g p)) ↔
        0 < P.sign (E (xp i) p)) ∧ (P.sign (E (xp i) (g p)) = 0 ↔
          P.sign (E (xp i) p) = 0) := fun hy => by
      have hn : ‖p.1‖ = 1 := (hE.mem_edge _ hs).1 hy
      rw [(hE.sign _ hs' (h1 ▸ hn)).1, (hE.sign _ hs hn).1, (hE.sign _ hs' (h1 ▸ hn)).2,
        (hE.sign _ hs hn).2]
      exact ⟨h3, h2⟩
    refine ⟨Iff.rfl, hsign, ?_⟩
    have hcirc : ∀ q ∈ (E (xp i)).source, E (xp i) q ∈ P.filled ↔ ‖q.1‖ = 1 ∧ q.2 = 0 := by
      refine fun q hq => ⟨fun hf => ?_, fun hq' => ?_⟩
      · obtain ⟨he, h0⟩ := P.filled_subset hf
        have hn := (hE.mem_edge q hq).1 he
        exact ⟨hn, ((hE.sign q hq hn).2).1 h0⟩
      · exact connectedComponentIn_subset _ _ (hE.circle ▸ mem_image_of_mem (E (xp i))
          (show q ∈ sphere (0 : ℂ) 1 ×ˢ {0} from ⟨mem_sphere_zero_iff_norm.2 hq'.1, hq'.2⟩))
    rw [hcirc _ hs, hcirc _ hs', h1, h2]
  have hΨ₂ : P.HasSameSets (P.comap Ψ₂) := Piece.HasSameSets.of_side_eq
    (Set.ext fun y => (hsigns y).1) (fun y hy => (hsigns y).2.1 hy)
    (Set.ext fun y => (hsigns y).2.2)
  set φ₁ : N → ℂ := φ₂ ∘ Ψ₂
  have hmv : P.IsMovedSheet φ P φ₁ :=
    (hmv₁.trans hmv₂).trans (Piece.IsMovedSheet.of_diffeomorph hmv₂.isSheet hΨ₂)
  have hrim₁ : P.rim φ₁ = Ψ₂ ⁻¹' P.rim φ₂ := by
    rw [← hΨ₂.rim_eq]
    rfl
  have hpar₁ : ∀ {Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}, P.HasSameSets (P.comap Ψ) → ∀ (ψ : N → ℂ) (y : N),
      P.IsParallelToFilled (ψ ∘ Ψ) y ↔ P.IsParallelToFilled ψ (Ψ y) := fun hΨ ψ y => by
    rw [← hΨ.isParallelToFilled_iff, Piece.isParallelToFilled_comap]
  have hrimΨ₁ : P.rim (φ ∘ Ψ₁) = Ψ₁ ⁻¹' P.rim φ := by
    rw [← hΨ₁.rim_eq]
    rfl
  -- a point of the piece in a shrunk box
  have hμ1 : ∀ t : ℝ, |t| < 1 → μ t = t := fun t ht => hμid t (abs_le.1 ht.le)
  have hbox : ∀ x (hx : x ∈ P.filled), ∀ y ∈ P.side, ∀ p ∈ handleBox,
      ι y = e x (p.1, μ p.2) → y = E (xp (idx x hx)) (p.1, μ p.2) ∧
        (p.1, μ p.2) ∈ (E (xp (idx x hx))).source ∧ 1 ≤ ‖p.1‖ := by
    intro x hx y hy p hp he
    have hE := (hch x hx).2
    have hq : (p.1, μ p.2) ∈ handleBox := ⟨hp.1, abs_lt.1
      ((hμlt p.2 hp.2).trans (by linarith [hν.1]))⟩
    have h1 : 1 ≤ ‖p.1‖ := ((hch x hx).1.mem_side _ hq).1 ⟨y, hy, he⟩
    have hs := hE.mem_source _ hq h1
    rw [← (hidx x hx).2]
    exact ⟨hinj (hPU hy) (hPU ((hE.mem_side _ hs).2 h1)) (he.trans (hE.apply_eq _ hs).symm),
      hs, h1⟩
  have hsqz : ∀ (i : α) (z : ℂ) (t : ℝ), (z, t) ∈ (E (xp i)).source → |‖z‖ ^ 2 - 1| ≤ ρ₂ / 2 →
      |t| ≤ 2 - 2 * ν → Ψ₂ (E (xp i) (z, t)) = E (xp i) (z, lam * t) := fun i z t hs hz ht => by
    rw [hΨE i _ hs, hgeq (z, t) hz ht]
  refine ⟨φ₁, Ψ₂.trans Ψ₁, fun x p => e x (p.1, μ p.2), τ,
    fun x => if hx : x ∈ P.filled then θ (idx x hx) else fun _ => 0, min (ρ₂ / 8) 1,
    lt_min (by linarith) one_pos, hmv, ?_, ?_, fun y hy hn => ?_, fun x hx => ⟨hch' x hx, ?_, ?_⟩,
    fun x hx y hy =>
      ⟨funext fun p => by simp only; rw [(hconst x hx y hy).1], (hconst x hx y hy).2.1, ?_⟩,
    fun x hx y hy hxy => ?_, hcov', fun y hy => ?_⟩
  · rw [← Piece.comap_comap]
    exact hΨ₂.trans (hΨ₁.comap Ψ₂)
  · ext y
    have h2 := Set.ext_iff.1 hrim (Ψ₂ y)
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_preimage, hrim₁, Diffeomorph.coe_trans,
      Function.comp_apply, φ₁, hpar₁ hΨ₂] at h2 ⊢
    rw [h2, hrimΨ₁, hpar₁ hΨ₁]
    rfl
  · rw [hrim₁] at hy
    rw [hpar₁ hΨ₂] at hn
    exact (hev _ hy hn).comp_tendsto Ψ₂.continuous.continuousAt
  · simp only [dif_pos hx]
    exact hθ _
  · intro y hy p hp hpρ he
    simp only [dif_pos hx]
    obtain ⟨hye, hs, h1⟩ := hbox x hx y hy p hp he
    have hμt : |μ p.2| ≤ 2 - 2 * ν := (hμlt p.2 hp.2).le
    have hsq : ‖p.1‖ ^ 2 ≤ 1 + ρ₂ / 2 := by
      nlinarith [min_le_left (ρ₂ / 8) 1, min_le_right (ρ₂ / 8) 1]
    have hl2 : |lam * μ p.2| ≤ 2 * lam := by
      rw [abs_mul, abs_of_pos hlam0]; nlinarith [hν.1]
    have hs2 : (p.1, lam * μ p.2) ∈ (E (xp (idx x hx))).source :=
      (hch _ (hxp _)).2.mem_source _ ⟨hp.1, abs_lt.1 (hl2.trans_lt (by linarith))⟩ h1
    show φ₂ (Ψ₂ y) = _
    rw [hye, hsqz _ _ _ hs (by rw [abs_of_nonneg (by nlinarith)]; linarith) hμt,
      hst _ _ hs2 h1 (hsq.trans (by linarith [min_le_left ρ₀ ρ₁])) hl2]
    congr 2
    show θ (idx x hx) (lam * μ p.2 / lam) = θ (idx x hx) p.2
    rw [mul_div_cancel_left₀ _ hlam0.ne']
    rcases lt_or_ge |p.2| 1 with ht | ht
    · rw [hμ1 _ ht]
    · rcases le_abs.1 ht with ht | ht
      · have := hμmono.monotoneOn ⟨by linarith, by norm_num⟩ hp.2 ht
        rw [hμid 1 ⟨by norm_num, le_rfl⟩] at this
        rw [(hθ _).eq_of_ge _ (by linarith), (hθ _).eq_of_ge p.2 (by linarith)]
      · have := hμmono.monotoneOn hp.2 ⟨by norm_num, by norm_num⟩ (by linarith : p.2 ≤ -1)
        rw [hμid (-1) ⟨le_rfl, by norm_num⟩] at this
        rw [(hθ _).eq_of_le _ (by linarith), (hθ _).eq_of_le p.2 (by linarith)]
  · have hyf : y ∈ P.filled := connectedComponentIn_subset _ _ hy
    simp only [dif_pos hx, dif_pos hyf]
    exact congrArg θ (Subtype.ext (connectedComponentIn_eq hy).symm)
  · refine (hdisj x hx y hy hxy).1.mono ?_ ?_ <;>
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(p.1, μ p.2), ⟨hp.1, abs_lt.1 ?_⟩, rfl⟩
      linarith [hν.1, hμlt p.2 hp.2]
  · rw [hrim₁] at hy
    rw [hpar₁ hΨ₂, hpar _ hy]
    constructor
    · rintro ⟨i, ⟨w, s⟩, ⟨hw, hs⟩, hye⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have hs' : |s / lam| < 1 / 2 := (hθ i).abs_lt_of_exp_eq_one (Subtype.ext (by
        rw [← hst i (w, s) ((hch _ (hxp i)).2.mem_source_of_norm_eq_one hw'
          (abs_lt.1 ((abs_le.2 hs).trans_lt (by linarith)))) hw'.ge (by rw [hw']; linarith)
          (abs_le.2 hs), hye, hy.2, Circle.coe_one]))
      have hq : (w, s / lam) ∈ handleBox :=
        ⟨mem_ball_zero_iff.2 (by rw [hw']; norm_num), abs_lt.1 (hs'.trans (by norm_num))⟩
      have hqs := (hch _ (hxp i)).2.mem_source _ hq hw'.ge
      have hΨq := hsqz i w (s / lam) hqs (by rw [hw']; simp; linarith)
        (by linarith [hν.2])
      rw [mul_div_cancel₀ _ hlam0.ne', hye] at hΨq
      refine ⟨xp i, hxp i, (w, s / lam), hq, ?_⟩
      show e (xp i) (w, μ (s / lam)) = ι y
      rw [hμ1 _ (hs'.trans (by norm_num)), ← (hch _ (hxp i)).2.apply_eq _ hqs, Ψ₂.injective hΨq]
    · rintro ⟨x, hx, p, hp, he⟩
      have hye' : Ψ₂ y ∈ P.side := le_of_eq hy.1.symm
      obtain ⟨hye, hs, -⟩ := hbox x hx y ((hsigns y).1.1 hye') p hp he.symm
      have hedge : y ∈ P.edge := by
        have := Set.ext_iff.1 hΨ₂.edge_eq y
        exact this.1 hy.1
      have hn : ‖p.1‖ = 1 := ((hch _ (hxp _)).2.mem_edge _ hs).1 (hye ▸ hedge)
      refine ⟨idx x hx, (p.1, lam * μ p.2), ⟨mem_sphere_zero_iff_norm.2 hn, abs_le.1 ?_⟩, ?_⟩
      · rw [abs_mul, abs_of_pos hlam0]; nlinarith [hν.1, hμlt p.2 hp.2]
      · rw [hye, hsqz _ _ _ hs (by rw [hn]; simp; linarith) (hμlt p.2 hp.2).le]

end Canon.Sutured

end
