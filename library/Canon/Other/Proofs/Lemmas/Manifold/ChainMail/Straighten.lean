import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Placement
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.RingCollar
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SurfaceMove
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power

/-!
# Placements with straight bands

The real axis of a thin tube cuts the surface of its ring in a band round the ring. Straightening
this band in the collar of the ring, and less and less at the neighbouring heights, gives a
homeomorphism of the triangulated manifold that keeps the height and the rings; after it the tube,
thinned, meets the surface in the straight band.

## Main results

* `Canon.ChainMail.Placement.exists_ringMove`: the straightening in the surface of one ring;
* `Canon.ChainMail.Placement.exists_banded`: a placement along a link gives a banded one.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Canon

/-- Squeezing carries the segment from `-1` to `1` onto the one of half length `δ / √2`. -/
theorem image_squeeze_segment {d : ℝ} (hd : 0 < d) :
    squeeze (√2 * d) '' {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} = {z : ℂ | z.im = 0 ∧ |z.re| ≤ d} := by
  have h2 : (√2 * d) ^ 2 = 2 * d ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hδ : 0 < √2 * d := by positivity
  have hval : ∀ x : ℝ, squeeze (√2 * d) (x : ℂ) = ((√2 * d * (√(1 + x ^ 2))⁻¹ * x : ℝ) : ℂ) :=
    fun x => by rw [squeeze_eq hδ]; simp [Complex.real_smul, Complex.norm_real]
  refine Subset.antisymm ?_ fun z ⟨hz, hzd⟩ => ?_
  · rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = (x : ℂ) := ⟨z.re, Complex.ext rfl (by simpa using hz)⟩
    have hx : x ^ 2 ≤ 1 := by simpa [sq_le_one_iff_abs_le_one] using hz1
    rw [hval]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    refine abs_le_of_sq_le_sq ?_ hd.le
    rw [mul_pow, mul_pow _ (√(1 + x ^ 2))⁻¹, h2, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith [pow_pos hd 2]
  · obtain ⟨u, rfl⟩ : ∃ u : ℝ, z = (u : ℂ) := ⟨z.re, Complex.ext rfl (by simpa using hz)⟩
    have hu : u ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hzd) 2
    have hs : 0 < 2 * d ^ 2 - u ^ 2 := by nlinarith [pow_pos hd 2]
    refine ⟨((u / √(2 * d ^ 2 - u ^ 2) : ℝ) : ℂ), ⟨Complex.ofReal_im _, ?_⟩, ?_⟩
    · rw [Complex.ofReal_re, ← sq_le_one_iff_abs_le_one, div_pow, Real.sq_sqrt hs.le,
        div_le_one hs]
      linarith
    · have hs' : √(2 * d ^ 2 - u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
      rw [hval]
      congr 1
      have e : √(1 + (u / √(2 * d ^ 2 - u ^ 2)) ^ 2) = √2 * d / √(2 * d ^ 2 - u ^ 2) := by
        rw [div_pow, Real.sq_sqrt hs.le, ← Real.sqrt_sq hδ.le, ← Real.sqrt_div (sq_nonneg _), h2]
        congr 1
        field_simp
        ring
      rw [e]
      generalize √(2 * d ^ 2 - u ^ 2) = q at hs'
      field_simp

namespace ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- A ring lies on the surface of its height. -/
theorem ring_subset_levelSet (c : T.Simplex 1 ⊕ T.Simplex 2) :
    ring T c ⊆ levelSet T (ringHeight T c) := by
  rcases c with e | s
  · exact edgeRing_subset_levelSet e
  · exact triangleRing_subset_levelSet s

/-- The rings lie at heights inside the dual handlebody. -/
theorem ringHeight_mem (c : T.Simplex 1 ⊕ T.Simplex 2) :
    ringHeight T c ∈ Icc (1 / 2 : ℝ) (3 / 5) := by
  rcases c with e | s <;> norm_num [ringHeight]

/-- The surface of a ring lies in the dual handlebody. -/
theorem mem_lowSet_of_mem_levelSet {c : T.Simplex 1 ⊕ T.Simplex 2} {x : Space T}
    (hx : x ∈ levelSet T (ringHeight T c)) : x ∈ lowSet T (2 / 3) :=
  lowSet_mono (by linarith [(ringHeight_mem c).2]) hx.1

variable {L : SpatialFramedLink}

/-- In the surface of a ring the short segment of its tube is moved to the band by an isotopy
that fixes the ring as a set and every point outside its collar. -/
theorem Placement.exists_ringMove (P : Placement T L) (c : T.Simplex 1 ⊕ T.Simplex 2) :
    ∃ d > 0, ∃ A : Set (Space T),
      P.map '' {x | x.1 ∈ A} = P.tube (P.comp c) '' {p | p.2.im = 0 ∧ |p.2.re| ≤ d} ∧
      ∃ G : I × levelSet T (ringHeight T c) ≃ₜ I × levelSet T (ringHeight T c),
        (∀ p, (G p).1 = p.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
        (∀ p, p.2.1 ∉ ringSide T c → G p = p) ∧
        A ⊆ levelSet T (ringHeight T c) ∩ ringSide T c ∧
        ring T c ⊆ ringSide T c ∧
        (fun x => ((G (1, x)).2.1 : Space T)) '' (Subtype.val ⁻¹' A) = band T c ∧
        (fun x => ((G (1, x)).2.1 : Space T)) '' (Subtype.val ⁻¹' ring T c) = ring T c := by
  classical
  set r := ringHeight T c with hr
  set i := P.comp c with hi
  set τ := P.tube i with hτ
  have htube := P.hasTubeFramings.1
  -- the tube over the circle
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let τc : ℝ → C(ℝ, EuclideanSpace ℝ (Fin 3)) := (⟨fun p => τ (p.1, (p.2 : ℂ)),
    (htube.smooth i).continuous.comp (continuous_fst.prodMk
      (Complex.continuous_ofReal.comp continuous_snd))⟩ : C(ℝ × ℝ, _)).curry
  have hper : Periodic τc 1 := fun t => ContinuousMap.ext fun u => htube.periodic i t _
  have hlift : Continuous hper.lift := continuous_quot_lift _ (ContinuousMap.continuous _)
  let g : C(Circle × ℝ, EuclideanSpace ℝ (Fin 3)) := ContinuousMap.uncurry
    (⟨fun z => hper.lift (e.symm z), hlift.comp e.symm.continuous⟩ :
      C(Circle, C(ℝ, EuclideanSpace ℝ (Fin 3))))
  have hg : ∀ t u : ℝ, g (e t, u) = τ (t, (u : ℂ)) := fun t u => by
    show hper.lift (e.symm (e t)) u = _
    rw [Homeomorph.symm_apply_apply, Periodic.lift_coe]
    rfl
  have het : ∀ z : Circle, ∃ t : ℝ, e t = z := fun z => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm z)
    exact ⟨t, (congrArg e ht).trans (e.apply_symm_apply z)⟩
  have hgi : Injective g := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain ⟨t, rfl⟩ := het z
    obtain ⟨t', rfl⟩ := het z'
    rw [hg, hg] at h
    obtain ⟨-, hu, k, hk⟩ := htube.eq_imp i i _ _ h
    obtain rfl : u = u' := by simpa using hu
    obtain rfl : t' = t + k := by simpa using hk
    simp
  -- the ring, parametrised by the core
  have hcore : ∀ z, g (z, 0) ∈ P.map '' {x | x.1 ∈ ring T c} := fun z => by
    obtain ⟨t, rfl⟩ := het z
    rw [hg, Complex.ofReal_zero, hτ, htube.core, ← P.range_curve]
    exact mem_range_self _
  choose φ hφring hφ using hcore
  have hφc : Continuous φ := P.isClosedEmbedding.isEmbedding.continuous_iff.2
    (by rw [show P.map ∘ φ = fun z => g (z, 0) from funext hφ]; fun_prop)
  have hφi : Injective φ := fun a b h => congrArg Prod.fst (hgi (by
    rw [← hφ, ← hφ, h] : g (a, 0) = g (b, 0)))
  have hφr : range (fun z => (φ z).1) = ring T c := by
    refine Subset.antisymm (range_subset_iff.2 hφring) fun x hx => ?_
    have hx' := mem_lowSet_of_mem_levelSet (ring_subset_levelSet c hx)
    obtain ⟨t, ht⟩ := (P.range_curve c).symm ▸ mem_image_of_mem
      (a := {y : lowSet T (2 / 3) | y.1 ∈ ring T c})
      P.map (show (⟨x, hx'⟩ : lowSet T (2 / 3)) ∈ _ from hx)
    refine ⟨e t, congrArg Subtype.val (P.injective (a₁ := φ (e t)) (a₂ := ⟨x, hx'⟩) ?_)⟩
    rw [hφ, hg, Complex.ofReal_zero, hτ, htube.core]
    exact ht
  obtain ⟨ψ, hψi, hψU, hψband, hψ0⟩ := exists_ringCollar c
    (continuous_subtype_val.comp hφc) (Subtype.val_injective.comp hφi) hφr
  -- the collar inside the surface
  have h32 : (-(3 / 2) : ℝ) ≤ 3 / 2 := by norm_num
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  set B := cylinderBand (-(3 / 2)) (3 / 2) with hB
  set O : Set (Circle × ℝ) := univ ×ˢ Ioo (-(3 / 2)) (3 / 2) with hO
  have hOB : O ⊆ B := prod_mono le_rfl Ioo_subset_Icc_self
  have hBS : ∀ p ∈ B, ψ p ∈ levelSet T r := by
    have hcl : closure O = B := by
      rw [hO, closure_prod_eq, closure_Ioo (by norm_num)]
      simp [hB, cylinderBand]
    intro p hp
    have hs : IsClosed (levelSet T r) := (isClosed_lowSet _).inter (isClosed_highSet _)
    exact closure_minimal (fun q hq => (hψU ▸ mem_image_of_mem ψ hq :
      ψ q ∈ levelSet T r ∩ ringSide T c).1) (hs.preimage ψ.continuous) (hcl ▸ hp)
  let ψ' : C(Circle × ℝ, levelSet T r) :=
    ⟨fun p => ⟨ψ (p.1, (projIcc (-(3 / 2) : ℝ) (3 / 2) h32 p.2 : ℝ)),
      hBS _ ⟨mem_univ _, Subtype.coe_prop _⟩⟩,
      (ψ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        ((continuous_projIcc (h := h32)).comp continuous_snd)))).subtype_mk _⟩
  have hψ' : ∀ p ∈ B, (ψ' p).1 = ψ p := fun p hp => by
    show ψ _ = _
    rw [projIcc_of_mem _ hp.2]
  have hψ'i : InjOn ψ' B := fun p hp q hq h => hψi hp hq (by rw [← hψ' p hp, ← hψ' q hq, h])
  have hψ'U : ψ' '' O = Subtype.val ⁻¹' ringSide T c := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) fun x hx => ?_
    · rw [mem_preimage, mem_preimage, hψ' p (hOB hp)]
      exact (hψU ▸ mem_image_of_mem ψ hp : ψ p ∈ levelSet T r ∩ ringSide T c).2
    · obtain ⟨p, hp, hpx⟩ : x.1 ∈ ψ '' O := hψU.symm ▸ ⟨x.2, hx⟩
      exact ⟨p, hp, Subtype.ext ((hψ' p (hOB hp)).trans hpx)⟩
  -- thin tubes stay in the collar
  let j : levelSet T r → lowSet T (2 / 3) := fun x => ⟨x.1, mem_lowSet_of_mem_levelSet x.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let J : Circle × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => P.map (j (ψ' p))
  have hJi : InjOn J B := fun p hp q hq h => hψ'i hp hq
    (Subtype.ext (congrArg (fun y : lowSet T (2 / 3) => y.1) (P.injective h) : (ψ' p).1 = (ψ' q).1))
  have : CompactSpace (levelSet T r) :=
    isCompact_iff_compactSpace.1 ((isClosed_lowSet _).inter (isClosed_highSet _)).isCompact
  have hC : IsClosed ((P.map ∘ j) '' (Subtype.val ⁻¹' ringSide T c)ᶜ) :=
    (((isOpen_ringSide c).preimage continuous_subtype_val).isClosed_compl.isCompact.image
      (P.map.continuous.comp hj)).isClosed
  have hring : ring T c ⊆ ringSide T c := fun x hx => by
    rw [← hφr] at hx
    obtain ⟨z, rfl⟩ := hx
    show (φ z).1 ∈ _
    rw [← show ψ (z, 0) = (φ z).1 from hψ0 z]
    exact (hψU ▸ mem_image_of_mem ψ ⟨mem_univ _, by norm_num, by norm_num⟩ :
      ψ (z, 0) ∈ levelSet T r ∩ ringSide T c).2
  obtain ⟨δ, hδ, hthin⟩ := htube.exists_thin i hC fun t ⟨y, hy, hyt⟩ => by
    obtain ⟨x, hx, hxt⟩ := P.range_curve c ▸ mem_range_self (f := L.curve i) t
    exact hy (by
      have := congrArg Subtype.val (P.injective (hyt.trans hxt.symm))
      exact mem_preimage.2 (this ▸ hring hx))
  have hJ : ∀ z, ∀ u : ℝ, |u| < δ → g (z, u) ∈ J '' O := fun z u hu => by
    obtain ⟨t, rfl⟩ := het z
    rw [hg]
    obtain ⟨x, hx, hxt⟩ := P.tube_height c (mem_range_self (t, (u : ℂ)))
    have hxr : x.1 ∈ levelSet T r :=
      ⟨(P.mem_lowSet_iff c _ x hxt).2 (by simp), (P.mem_highSet_iff c _ x hxt).2 (by simp)⟩
    have hxU : (⟨x.1, hxr⟩ : levelSet T r) ∈ Subtype.val ⁻¹' ringSide T c :=
      by_contra fun h => hthin t u (by simpa using hu) ⟨_, h, hxt⟩
    rw [← hψ'U] at hxU
    obtain ⟨p, hp, hpx⟩ := hxU
    refine ⟨p, hp, ?_⟩
    show P.map (j (ψ' p)) = _
    rw [hpx]
    exact hxt
  set d := δ / 2 with hd
  have hdu : ∀ u : ℝ, |d * (projIcc (-1 : ℝ) 1 h11 u : ℝ)| < δ := fun u => by
    have := abs_le.2 (projIcc (-1 : ℝ) 1 h11 u).2
    rw [abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith
  let f : Circle × ℝ → Circle × ℝ := fun p =>
    invFunOn J B (g (p.1, d * (projIcc (-1 : ℝ) 1 h11 p.2 : ℝ)))
  have hf : ∀ p, f p ∈ O ∧ J (f p) = g (p.1, d * (projIcc (-1 : ℝ) 1 h11 p.2 : ℝ)) :=
    fun p => by
      obtain ⟨q, hq, hqp⟩ := hJ p.1 _ (hdu p.2)
      have : f p = q := by
        show invFunOn J B _ = q
        rw [← hqp, hJi.leftInvOn_invFunOn (hOB hq)]
      rw [this]
      exact ⟨hq, hqp⟩
  have hfc : Continuous f := by
    refine (continuousOn_invFunOn (isCompact_cylinderBand _ _)
      (P.map.continuous.comp (hj.comp ψ'.continuous)).continuousOn hJi).comp_continuous
      (g.continuous.comp (continuous_fst.prodMk (continuous_const.mul
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))))) fun p => ?_
    obtain ⟨q, hq, hqp⟩ := hJ p.1 _ (hdu p.2)
    exact ⟨q, hOB hq, hqp⟩
  have hf0 : ∀ z, f (z, 0) = (z, 0) := fun z => by
    refine hJi (hOB (hf _).1) ⟨mem_univ _, by norm_num, by norm_num⟩ ?_
    rw [(hf _).2, projIcc_of_mem _ ⟨by norm_num, by norm_num⟩, mul_zero, ← hφ]
    exact congrArg P.map (Subtype.ext ((hψ' (z, 0) ⟨mem_univ _, by norm_num, by norm_num⟩).trans
      (hψ0 z)).symm)
  -- the straightening of the band
  let a : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr
    ((Homeomorph.addRight (3 / 2 : ℝ)).trans (Homeomorph.mulRight₀ (1 / 3 : ℝ) (by norm_num)))
  have ha : ∀ p : Circle × ℝ, a p = (p.1, (p.2 + 3 / 2) * (1 / 3)) := fun p => rfl
  let E : C(Circle × ℝ, Circle × ℝ) := ⟨fun p => a (f p), a.continuous.comp hfc⟩
  have hE : IsEssentialBand 0 1 E :=
    { injOn := fun p hp q hq h => by
        have h' := (hf p).2.symm.trans ((congrArg J (a.injective h)).trans (hf q).2)
        have h1 := hgi h'
        rw [projIcc_of_mem _ hp.2, projIcc_of_mem _ hq.2, Prod.mk.injEq] at h1
        exact Prod.ext h1.1 (mul_left_cancel₀ (half_pos hδ).ne' h1.2)
      snd_mem := fun p _ => by
        obtain ⟨-, h1, h2⟩ := (hf p).1
        show (a (f p)).2 ∈ _
        rw [ha]
        exact ⟨by linarith, by linarith⟩
      not_nullhomotopic := fun hn => by
        refine one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1)
          (f := ContinuousMap.id Circle) (fun z => (zpow_one z).symm) ?_)
        have e1 : ContinuousMap.fst.comp (E.comp (circleAtLevel 0)) = ContinuousMap.id Circle := by
          ext z
          show ((a (f (z, 0))).1 : ℂ) = _
          rw [hf0]
          rfl
        exact e1 ▸ hn.comp_right ContinuousMap.fst }
  obtain ⟨Φ, hΦ1, hΦ0, hΦout, π, η, θ, -, hΦ⟩ := exists_straightening_family
    (fun _ : Unit => E) (fun _ => hE) (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun _ => 1 / 2) (1 / 3) (by norm_num) (fun _ _ => by norm_num)
    (fun i j hij hj => absurd hj (by simp; omega))
  obtain ⟨-, hη, hΦE⟩ := hΦ ()
  let Φ' := ((Homeomorph.refl I).prodCongr a).trans
    (Φ.trans ((Homeomorph.refl I).prodCongr a).symm)
  have hΦ' : ∀ t y, Φ' (t, y) = ((Φ (t, a y)).1, a.symm (Φ (t, a y)).2) := fun t y => rfl
  obtain ⟨G, hG1, hG0, hGout, hGψ⟩ := exists_family_extension hψ'i
    (hψ'U ▸ (isOpen_ringSide c).preimage continuous_subtype_val) Φ'
    (fun p => by rw [← Prod.mk.eta (p := p), hΦ', hΦ1])
    (fun y => by rw [hΦ', hΦ0, a.symm_apply_apply])
    (fun p hp => by
      rw [← Prod.mk.eta (p := p), hΦ', hΦout _ fun h => hp ?_, a.symm_apply_apply]
      rw [show ((p.1, a p.2) : I × (Circle × ℝ)).2.2 = (p.2.2 + 3 / 2) * (1 / 3) from rfl] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hmove : ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1,
      (G (1, ψ' (f (θ () u, t)))).2.1 = ψ (u, η () * t) := fun u t ht => by
    have e' : a.symm (u, 1 / 2 + η () * (1 / 3) * t) = (u, η () * t) := by
      rw [Homeomorph.symm_apply_eq, ha]
      ext <;> simp
      ring
    rw [hGψ 1 _ (hOB (hf _).1), hΦ']
    show (ψ' (a.symm (Φ (1, E (θ () u, t))).2)).1 = _
    rw [hΦE u t ht]
    show (ψ' (a.symm (u, _))).1 = _
    rw [e']
    refine hψ' _ ⟨mem_univ _, ?_⟩
    rcases hη with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
  refine ⟨d, half_pos hδ, (fun p => (ψ' (f p)).1) '' cylinderBand (-1) 1, ?_, G, hG1, hG0,
    fun p hp => hGout p (hψ'U.symm ▸ hp), ?_, hring, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨x, ⟨p, hp, hpx⟩, rfl⟩
      obtain ⟨t, ht⟩ := het p.1
      refine ⟨(t, ((d * p.2 : ℝ) : ℂ)), ⟨by simp, ?_⟩, ?_⟩
      · rw [Complex.ofReal_re, abs_mul, abs_of_pos (half_pos hδ)]
        exact mul_le_of_le_one_right (half_pos hδ).le (abs_le.2 hp.2)
      · rw [← show j (ψ' (f p)) = x from Subtype.ext hpx, ← hg, ht]
        exact ((hf p).2.trans (by rw [projIcc_of_mem _ hp.2])).symm
    · rintro ⟨⟨t, z⟩, ⟨hz, hzd⟩, rfl⟩
      obtain ⟨u, rfl⟩ : ∃ u : ℝ, z = (u : ℂ) := ⟨z.re, Complex.ext rfl (by simpa using hz)⟩
      have hu : u / d ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
        rw [abs_div, abs_of_pos (half_pos hδ), div_le_one (half_pos hδ)]
        simpa using hzd)
      refine ⟨j (ψ' (f (e t, u / d))), mem_image_of_mem _ ⟨mem_univ _, hu⟩, ?_⟩
      show J _ = _
      rw [(hf _).2, projIcc_of_mem _ hu, mul_div_cancel₀ _ (half_pos hδ).ne', hg]
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨(ψ' (f p)).2, hψ'U.subset (mem_image_of_mem ψ' (hf p).1)⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, ⟨p, hp, hpx⟩, rfl⟩
      obtain ⟨u, hu⟩ := (θ ()).surjective p.1
      obtain rfl : ψ' (f p) = x := Subtype.ext hpx
      show (G (1, ψ' (f (p.1, p.2)))).2.1 ∈ _
      rw [← hu, hmove u p.2 hp.2, ← hψband]
      refine mem_image_of_mem ψ ⟨mem_univ _, ?_⟩
      rcases hη with h | h <;> rw [h] <;> constructor <;> linarith [hp.2.1, hp.2.2]
    · rw [← hψband] at hy
      obtain ⟨⟨u, b⟩, ⟨-, hb⟩, rfl⟩ := hy
      have hηb : η () * b ∈ Icc (-1 : ℝ) 1 := by
        rcases hη with h | h <;> rw [h] <;> constructor <;> linarith [hb.1, hb.2]
      refine ⟨ψ' (f (θ () u, η () * b)), ⟨_, ⟨mem_univ _, hηb⟩, rfl⟩, ?_⟩
      show (G (1, ψ' (f _))).2.1 = _
      rw [hmove u _ hηb]
      rcases hη with h | h <;> rw [h] <;> simp
  · have hval : ∀ z, (ψ' (z, 0)).1 = (φ z).1 := fun z =>
      (hψ' _ ⟨mem_univ _, by norm_num, by norm_num⟩).trans (hψ0 z)
    have h0 : ∀ u, (G (1, ψ' (θ () u, 0))).2.1 = (φ u).1 := fun u => by
      conv_lhs => rw [← hf0 (θ () u)]
      rw [hmove u 0 ⟨by norm_num, by norm_num⟩, mul_zero, hψ0]
      rfl
    rw [← hφr]
    refine Subset.antisymm ?_ fun y ⟨z, hz⟩ => ⟨ψ' (θ () z, 0), ⟨_, (hval _).symm⟩, (h0 z).trans hz⟩
    rintro _ ⟨x, ⟨z, hz⟩, rfl⟩
    obtain ⟨u, rfl⟩ := (θ ()).surjective z
    obtain rfl : ψ' (θ () u, 0) = x := Subtype.ext ((hval _).trans hz)
    exact ⟨u, (h0 u).symm⟩

/-- A placement along a link gives one whose bands are straight. -/
theorem Placement.exists_banded (P : Placement T L) : ∃ P' : Placement T L, P'.IsBanded := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨P, fun c => ?_⟩
    rcases c with e | s
    · exact absurd (e.injective (Subsingleton.elim (e 0) (e 1))) zero_ne_one
    · exact absurd (s.injective (Subsingleton.elim (s 0) (s 1))) (by decide)
  choose d hd A hA hG using P.exists_ringMove
  -- all rings of one height together
  have hlev : ∀ r : ℝ, 2 / 5 + 1 / 25 ≤ r → r ≤ 2 / 3 - 1 / 25 → ∃ Θ : Space T ≃ₜ Space T,
      (∀ x, height (Θ x) = height x) ∧ (∀ x, 1 / 25 ≤ |height x - r| → Θ x = x) ∧
      ∀ c, ringHeight T c = r → Θ '' A c = band T c ∧ Θ '' ring T c = ring T c := by
    intro r hr0 hr1
    have hex : ∀ c : {c // ringHeight T c = r}, ∃ G : I × levelSet T r ≃ₜ I × levelSet T r,
        (∀ p, (G p).1 = p.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
        (∀ p, p.2 ∉ Subtype.val ⁻¹' ringSide T c.1 → G p = p) ∧
        A c.1 ⊆ levelSet T r ∩ ringSide T c.1 ∧ ring T c.1 ⊆ ringSide T c.1 ∧
        (fun x => ((G (1, x)).2.1 : Space T)) '' (Subtype.val ⁻¹' A c.1) = band T c.1 ∧
        (fun x => ((G (1, x)).2.1 : Space T)) '' (Subtype.val ⁻¹' ring T c.1) = ring T c.1 := by
      rintro ⟨c, rfl⟩
      exact hG c
    choose G hG1 hG0 hGout hGA hGr hGband hGring using hex
    obtain ⟨H, hH1, hH0, -, hHG⟩ := exists_family_disjoint Finset.univ
      (fun c : {c // ringHeight T c = r} =>
        (Subtype.val ⁻¹' ringSide T c.1 : Set (levelSet T r)))
      G (fun c _ => hG1 c) (fun c _ => hG0 c) (fun c _ => hGout c)
      fun c _ c' _ x h h' => Subtype.ext (eq_of_mem_ringSide (c.2.trans c'.2.symm) h h')
    obtain ⟨Θ, hΘh, hΘf, hΘ⟩ := exists_heightFamily (η := 1 / 25) (by norm_num) (by linarith)
      (by linarith) H hH1 hH0
    refine ⟨Θ, hΘh, hΘf, fun c hc => ?_⟩
    have himage : ∀ {W : Set (Space T)}, W ⊆ levelSet T r → W ⊆ ringSide T c →
        Θ '' W = (fun x => ((G ⟨c, hc⟩ (1, x)).2.1 : Space T)) '' (Subtype.val ⁻¹' W) := by
      intro W hW hU
      rw [← image_congr (f := fun x : levelSet T r => Θ x.1) fun x hx => by
        rw [hΘ, hHG ⟨c, hc⟩ (Finset.mem_univ _) (1, x) (hU hx)]]
      rw [← image_image Θ Subtype.val, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 hW]
    exact ⟨(himage (fun x hx => (hGA ⟨c, hc⟩ hx).1) fun x hx => (hGA ⟨c, hc⟩ hx).2).trans
        (hGband ⟨c, hc⟩),
      (himage (hc ▸ ring_subset_levelSet c) (hGr ⟨c, hc⟩)).trans (hGring ⟨c, hc⟩)⟩
  obtain ⟨Θ₁, h₁h, h₁f, h₁⟩ := hlev (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Θ₂, h₂h, h₂f, h₂⟩ := hlev (3 / 5) (by norm_num) (by norm_num)
  let Θ := Θ₁.trans Θ₂
  have hh : ∀ x, height (Θ x) = height x := fun x => (h₂h _).trans (h₁h x)
  have hlow : ∀ {c : ℝ} (x), c < 1 → (Θ x ∈ lowSet T c ↔ x ∈ lowSet T c) := fun x hc => by
    rw [mem_lowSet_iff_cutHeight hc, mem_lowSet_iff_cutHeight hc]
    rw [show cutHeight 3 (Θ x).1 = cutHeight 3 x.1 from hh x]
  have hhigh : ∀ {c : ℝ} (x), c ≤ 1 → (Θ x ∈ highSet T c ↔ x ∈ highSet T c) := fun x hc => by
    rw [mem_highSet_iff_cutHeight hc, mem_highSet_iff_cutHeight hc]
    rw [show cutHeight 3 (Θ x).1 = cutHeight 3 x.1 from hh x]
  have hlev' : ∀ {c x}, x ∈ levelSet T (ringHeight T c) → height x = ringHeight T c :=
    fun {c x} hx => (mem_levelSet_iff_height (by linarith [(ringHeight_mem c).2])).1 hx
  have hband : ∀ c, Θ '' A c = band T c ∧ Θ '' ring T c = ring T c := by
    intro c
    show (Θ₂ ∘ Θ₁) '' _ = _ ∧ (Θ₂ ∘ Θ₁) '' _ = _
    rw [image_comp, image_comp]
    have hAS : A c ⊆ levelSet T (ringHeight T c) := fun x hx => by
      obtain ⟨G, -, -, -, hGA, -⟩ := hG c
      exact (hGA hx).1
    rcases c with e | s
    · obtain ⟨hb, hr⟩ := h₁ (Sum.inl e) rfl
      have hfix : ∀ x ∈ levelSet T (1 / 2), Θ₂ x = x := fun x hx => h₂f x (by
        rw [hlev' (c := Sum.inl e) hx]; norm_num [ringHeight])
      rw [hb, hr]
      exact ⟨(image_congr fun x hx => hfix x (by exact hx.1)).trans (image_id' _),
        (image_congr fun x hx => hfix x (edgeRing_subset_levelSet e hx)).trans (image_id' _)⟩
    · obtain ⟨hb, hr⟩ := h₂ (Sum.inr s) rfl
      have hfix : ∀ x ∈ levelSet T (3 / 5), Θ₁ x = x := fun x hx => h₁f x (by
        rw [hlev' (c := Sum.inr s) hx]; norm_num [ringHeight])
      rw [(image_congr (f := Θ₁) fun x hx => hfix x (hAS hx)).trans (image_id' _),
        (image_congr (f := Θ₁) (s := ring T (Sum.inr s)) fun x hx =>
          hfix x (triangleRing_subset_levelSet s hx)).trans (image_id' _)]
      exact ⟨hb, hr⟩
  -- the new placement
  have hmem : ∀ x : lowSet T (2 / 3), Θ.symm x.1 ∈ lowSet T (2 / 3) := fun x => by
    rw [← hlow _ (by norm_num), Θ.apply_symm_apply]
    exact x.2
  let map' : C(lowSet T (2 / 3), EuclideanSpace ℝ (Fin 3)) := P.map.comp
    ⟨fun x => ⟨Θ.symm x.1, hmem x⟩, (Θ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have himg : ∀ W : Set (Space T),
      map' '' {x | x.1 ∈ W} = P.map '' {x | Θ x.1 ∈ W} := fun W => by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, show Θ (Θ.symm x.1) ∈ W by rwa [Θ.apply_symm_apply], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨Θ x.1, (hlow _ (by norm_num)).2 x.2⟩, hx,
        congrArg P.map (Subtype.ext (Θ.symm_apply_apply _))⟩
  have hpull : ∀ {W W' : Set (Space T)}, Θ '' W = W' →
      {x : lowSet T (2 / 3) | Θ x.1 ∈ W'} = {x | x.1 ∈ W} := fun {W W'} h => by
    ext x
    simp [← h, Θ.injective.mem_set_image]
  let δ : Fin L.numComponents → ℝ := fun i => √2 * d (P.comp.symm i)
  have hδ : ∀ i, 0 < δ i := fun i => mul_pos (by positivity) (hd _)
  have him : ∀ i z, ((squeeze (δ i) z).im ≤ 0 ↔ z.im ≤ 0) ∧
      (0 ≤ (squeeze (δ i) z).im ↔ 0 ≤ z.im) := fun i z => by
    have : 0 < δ i * (√(1 + ‖z‖ ^ 2))⁻¹ := mul_pos (hδ i) (by positivity)
    rw [squeeze_eq (hδ i), Complex.smul_im, smul_eq_mul]
    constructor <;> constructor <;> intro h <;> nlinarith
  refine ⟨{ map := map'
            injective := fun x y h => Subtype.ext (Θ.symm.injective
              (congrArg Subtype.val (P.injective h)))
            oriented := fun t => ?_
            comp := P.comp
            range_curve := fun c => by
              rw [P.range_curve, himg, hpull (hband c).2]
            tube := fun i p => P.tube i (p.1, squeeze (δ i) p.2)
            hasTubeFramings := P.hasTubeFramings.shrink hδ
            tube_height := fun c => ?_
            mem_lowSet_iff := fun c p x h => ?_
            mem_highSet_iff := fun c p x h => ?_ }, fun c => ?_⟩
  · have hfix : ∀ u, (⟨Θ.symm (tetSimplex t u), hmem ⟨_, tetSimplex_mem_lowSet t u⟩⟩ :
        lowSet T (2 / 3)) = ⟨tetSimplex t u, tetSimplex_mem_lowSet t u⟩ := fun u => by
      refine Subtype.ext (Θ.symm_apply_eq.2 (Eq.symm ?_))
      have h25 : height (tetSimplex t u) ≤ 2 / 5 :=
        (mem_lowSet_iff_cutHeight (by norm_num) _).1 (tetSimplex_mem_tetCell t u).1
      show Θ₂ (Θ₁ _) = _
      rw [h₁f _ (le_abs.2 (Or.inr (by linarith))), h₂f _ (le_abs.2 (Or.inr (by linarith)))]
    have hmap : map'.comp ⟨fun u => ⟨tetSimplex t u, tetSimplex_mem_lowSet t u⟩,
          (tetSimplex t).continuous.subtype_mk _⟩ =
        P.map.comp ⟨fun u => ⟨tetSimplex t u, tetSimplex_mem_lowSet t u⟩,
          (tetSimplex t).continuous.subtype_mk _⟩ :=
      ContinuousMap.ext fun u => congrArg P.map (hfix u)
    rw [hmap, show map' ⟨tetSimplex t SimplexSphere.barycentre, tetSimplex_mem_lowSet t _⟩ =
      P.map ⟨_, tetSimplex_mem_lowSet t _⟩ from congrArg P.map (hfix _)]
    exact P.oriented t
  · refine (range_subset_iff.2 fun p => mem_range_self _).trans ((P.tube_height c).trans ?_)
    rw [show {x : lowSet T (2 / 3) | x.1 ∈ lowSet T (ringHeight T c + 1 / 25) ∧
        x.1 ∈ highSet T (ringHeight T c - 1 / 25)} = {x | x.1 ∈ lowSet T (ringHeight T c + 1 / 25) ∩
        highSet T (ringHeight T c - 1 / 25)} from rfl]
    rw [himg]
    refine image_mono fun x hx => ?_
    exact ⟨(hlow _ (by linarith [(ringHeight_mem c).2])).2 hx.1,
      (hhigh _ (by linarith [(ringHeight_mem c).2])).2 hx.2⟩
  · have : Θ.symm x.1 ∈ lowSet T (ringHeight T c) ↔ _ := P.mem_lowSet_iff c _ _ h
    rw [← hlow _ (by linarith [(ringHeight_mem c).2]), Θ.apply_symm_apply] at this
    exact this.trans (him _ _).1
  · have : Θ.symm x.1 ∈ highSet T (ringHeight T c) ↔ _ := P.mem_highSet_iff c _ _ h
    rw [← hhigh _ (by linarith [(ringHeight_mem c).2]), Θ.apply_symm_apply] at this
    exact this.trans (him _ _).2
  · show map' '' _ =
      (fun p : ℝ × ℂ => P.tube (P.comp c) (p.1, squeeze (δ (P.comp c)) p.2)) '' _
    rw [himg, hpull (hband c).1, hA c,
      show δ (P.comp c) = √2 * d c by simp [δ],
      ← image_image (P.tube (P.comp c)) fun p : ℝ × ℂ => (p.1, squeeze (√2 * d c) p.2)]
    congr 1
    ext ⟨t, z⟩
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := (image_squeeze_segment (hd c)).symm.subset
        (show z ∈ {z : ℂ | z.im = 0 ∧ |z.re| ≤ d c} from hz)
      exact ⟨(t, w), hw, rfl⟩
    · rintro ⟨⟨t', w⟩, hw, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (image_squeeze_segment (hd c)).subset (mem_image_of_mem _ hw)

end ChainMail

end Canon

end
