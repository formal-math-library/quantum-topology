import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfOpenArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.GluedLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ReflectedPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels

/-!
# The link with a reflected picture

A reflection in a rim carries the strands near it onto themselves backwards, so the picture over
the disc and its reflection outside, run backwards, make one link, in general position if the
picture is.

## Main results

* `Canon.Link.RimMirror.exists_collar`: near the rim the link is its own reflection;
* `Canon.Link.RimMirror.exists_reflected`: the link.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.Link.RimMirror

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} (Φ : L.RimMirror c r)

/-- At the rim the reflection reverses a strand onto itself, exchanging its sides. -/
theorem eventually_reverses (he : ∀ i s, L.sqDist c i s = r ^ 2 → L.radialSpeed c i s ≠ 0)
    {i : Fin L.numComponents} {s : ℝ} (hs : L.sqDist c i s = r ^ 2) :
    (∀ᶠ v in 𝓝 s, r ^ 2 < L.sqDist c i v → ∃ u, L.sqDist c i u < r ^ 2 ∧
        Φ.spaceMap (L.curve i u) = L.curve i v) ∧
      ∀ᶠ u in 𝓝 s, ∃ (v a : ℝ), a < 0 ∧ Φ.spaceMap (L.curve i u) = L.curve i v ∧
        HasDerivAt (fun w => Φ.spaceMap (L.curve i w)) (a • deriv (L.curve i) v) u := by
  obtain ⟨τ, hτ, hτc, hτneg, hev⟩ := Φ.reflects i s hs
  have h1 : ContDiffAt ℝ 1 τ s := hτc.of_le (by exact_mod_cast le_top)
  have hev' : ∀ᶠ u in 𝓝 s, Φ.spaceMap (L.curve i u) = L.curve i (τ u) := by
    filter_upwards [hev] with u hu
    obtain ⟨hp, hz⟩ := hu
    ext j
    fin_cases j
    · simpa [spaceMap, Link.shadow] using congrArg Prod.fst hp
    · simpa [spaceMap, Link.shadow] using congrArg Prod.snd hp
    · simpa [spaceMap, Link.shadow] using hz
  refine ⟨?_, ?_⟩
  · have hstrict := h1.hasStrictDerivAt (by simp)
    have hg := L.hasDerivAt_sqDist_self c i s
    set D := 2 * L.radialSpeed c i s
    have hD : D ≠ 0 := mul_ne_zero two_ne_zero (he i s hs)
    have hd2 : HasDerivAt (fun u => L.sqDist c i (τ u)) (D * deriv τ s) s :=
      (show HasDerivAt (L.sqDist c i) D (τ s) by rw [hτ]; exact hg).comp s hstrict.hasDerivAt
    have hneg : D * (D * deriv τ s) < 0 := by nlinarith [mul_self_pos.2 hD]
    have hopp : ∀ᶠ u in 𝓝[≠] s, slope (L.sqDist c i) s u *
        slope (fun w => L.sqDist c i (τ w)) s u < 0 :=
      (hg.tendsto_slope.mul hd2.tendsto_slope).eventually (gt_mem_nhds hneg)
    have hmap := hstrict.map_nhds_eq hτneg.ne
    rw [hτ] at hmap
    rw [← hmap, eventually_map]
    filter_upwards [hev', eventually_nhdsWithin_iff.1 hopp] with u hu hu' hout
    refine ⟨u, ?_, hu⟩
    have hus : u ≠ s := fun e => by
      rw [e, hτ, hs] at hout
      exact lt_irrefl _ hout
    have h := hu' hus
    simp only [slope_def_field, hτ, hs] at h
    rw [div_mul_div_comm, div_neg_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 (mul_self_nonneg _))
    · by_contra hno
      exact absurd h (not_lt.2 (mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_nonneg.2 hout.le)))
  · have hd : ∀ᶠ u in 𝓝 s, deriv τ u < 0 := by
      have hc : ContinuousAt (deriv τ) s := by
        have h0 := ((h1.fderiv_right (m := 0) le_rfl).continuousAt).clm_apply
          (continuousAt_const (y := (1 : ℝ)))
        exact h0
      exact hc.eventually (gt_mem_nhds hτneg)
    filter_upwards [hev'.eventually_nhds, hd, h1.eventually (by simp)] with u hu hdu hcu
    refine ⟨τ u, deriv τ u, hdu, hu.self_of_nhds, ?_⟩
    exact ((((L.smooth i).differentiable (by simp)) (τ u)).hasDerivAt.scomp u
      (hcu.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq hu

/-- There is a collar round the rim over which the link is its reflection run backwards. -/
theorem exists_collar
    (he : ∀ i s, L.sqDist c i s = r ^ 2 → L.radialSpeed c i s ≠ 0) :
    ∃ R, r < R ∧
      (∀ i v, L.sqDist c i v ∈ Ioo (r ^ 2) (R ^ 2) →
        ∃ u, L.sqDist c i u < r ^ 2 ∧ Φ.spaceMap (L.curve i u) = L.curve i v) ∧
      ∀ i u, L.shadow i u ∈ openRoundDisc c r → Φ.plane (L.shadow i u) ∈ openRoundDisc c R →
        ∃ (v a : ℝ), a < 0 ∧ Φ.spaceMap (L.curve i u) = L.curve i v ∧
          HasDerivAt (fun w => Φ.spaceMap (L.curve i w)) (a • deriv (L.curve i) v) u := by
  let Q : Fin L.numComponents → ℝ → ℝ → Prop := fun i R x =>
    (L.sqDist c i x ∈ Ioo (r ^ 2) (R ^ 2) →
      ∃ u, L.sqDist c i u < r ^ 2 ∧ Φ.spaceMap (L.curve i u) = L.curve i x) ∧
    (L.sqDist c i x < r ^ 2 → Φ.plane (L.shadow i x) ∈ openRoundDisc c R →
      ∃ (v a : ℝ), a < 0 ∧ Φ.spaceMap (L.curve i x) = L.curve i v ∧
        HasDerivAt (fun w => Φ.spaceMap (L.curve i w)) (a • deriv (L.curve i) v) x)
  have hev : ∀ᶠ R in 𝓝 r, ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, Q i R x := eventually_all.2 fun i =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => by
      rw [nhds_prod_eq]
      rcases lt_trichotomy (L.sqDist c i x) (r ^ 2) with h | h | h
      · have hxd : L.shadow i x ∈ openRoundDisc c r := h
        have hout := Φ.notMem_disc i x hxd
        set d : ℝ × ℝ → ℝ := fun P => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2
        have hd : r ^ 2 < d (Φ.plane (L.shadow i x)) := not_le.1 hout
        obtain ⟨m, hm₁, hm₂⟩ := exists_between hd
        have hc : ContinuousAt (fun w => d (Φ.plane (L.shadow i w))) x :=
          (show Continuous d by fun_prop).continuousAt.comp
            (((Φ.smoothAt i x (le_of_lt (α := ℝ) hxd)).1.continuousAt).comp
              (L.contDiff_shadow_infty i).continuous.continuousAt)
        exact (((continuous_pow 2).continuousAt.eventually (gt_mem_nhds hm₁)).prod_mk
          (((L.continuous_sqDist c i).continuousAt.eventually (gt_mem_nhds h)).and
            (hc.eventually (lt_mem_nhds hm₂)))).mono fun z hz =>
              ⟨fun h' => absurd h'.1 (not_lt.2 hz.2.1.le),
                fun _ h' => absurd (show d _ < z.1 ^ 2 from h') (not_lt.2 (hz.1.trans hz.2.2).le)⟩
      · obtain ⟨h₁, h₂⟩ := Φ.eventually_reverses he h
        exact ((h₁.and h₂).prod_inr _).mono fun z hz => ⟨fun h' => hz.1 h'.1, fun _ _ => hz.2⟩
      · obtain ⟨m, hm₁, hm₂⟩ := exists_between h
        exact (((continuous_pow 2).continuousAt.eventually (gt_mem_nhds hm₁)).prod_mk
          ((L.continuous_sqDist c i).continuousAt.eventually (lt_mem_nhds hm₂))).mono fun z hz =>
            ⟨fun h' => absurd h'.2 (not_lt.2 (hz.1.trans hz.2).le),
              fun h' => absurd h' (not_lt.2 ((hm₁.trans hz.2).le))⟩
  obtain ⟨R, hQ, hR⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi r))).exists
  have hfr : ∀ x : ℝ, Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := fun x => by
    rw [Int.fract]; push_cast; ring
  have hIcc : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  refine ⟨R, hR, fun i v hv => ?_, fun i u hu hp => ?_⟩
  · obtain ⟨u, hu, e⟩ := (hQ i _ (hIcc v)).1 (by
      simp only [hfr, sqDist, L.shadow_add_int]; exact hv)
    exact ⟨u, hu, e.trans (by rw [hfr, L.curve_add_int])⟩
  · obtain ⟨v, a, ha, e, hd⟩ := (hQ i _ (hIcc u)).2
      (by simp only [hfr, sqDist, L.shadow_add_int]; exact hu)
      (by simp only [hfr, L.shadow_add_int]; exact hp)
    refine ⟨v, a, ha, by rwa [hfr, L.curve_add_int] at e, ?_⟩
    have hper : (fun w => Φ.spaceMap (L.curve i (w + ((-⌊u⌋ : ℤ) : ℝ)))) =
        fun w => Φ.spaceMap (L.curve i w) := funext fun w => by rw [L.curve_add_int]
    have hshift : HasDerivAt (fun w : ℝ => w + ((-⌊u⌋ : ℤ) : ℝ)) 1 u :=
      (hasDerivAt_id u).add_const _
    have := (hfr u ▸ hd).scomp u hshift
    rw [one_smul] at this
    exact hper ▸ this

variable {Φ}

/-- A link that agrees with a picture in general position over the disc and is its reflection
outside is in general position. -/
theorem isGeneric_of_isReflected (hL : L.IsGeneric) {N : Link}
    (hag : L.AgreesOn N (roundDisc c r)) (href : Φ.IsReflected N) : N.IsGeneric := by
  -- outside, a point and the direction there come from inside
  have hback : ∀ m v, N.shadow m v ∉ roundDisc c r → ∃ (i : Fin L.numComponents) (s a : ℝ), L.shadow i s ∈ openRoundDisc c r ∧
      N.curve m v = Φ.spaceMap (L.curve i s) ∧ Φ.plane (L.shadow i s) = N.shadow m v ∧ a ≠ 0 ∧
      deriv (N.shadow m) v = a • fderiv ℝ Φ.plane (L.shadow i s) (deriv (L.shadow i) s) := by
    intro m v hout
    obtain ⟨i, s, hs, e⟩ := (href.mem_iff (N.curve m v) hout).1 (mem_iUnion.2 ⟨m, v, rfl⟩)
    obtain ⟨a, ha, hd⟩ := href.backwards i s hs m v e.symm
    have hd' := (Φ.differentiableAt_spaceMap_curve (le_of_lt (α := ℝ) hs)).hasDerivAt
    rw [hd] at hd'
    have h₁ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd').prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd'))
    have h₂ : HasDerivAt (fun w => Φ.plane (L.shadow i w))
        (fderiv ℝ Φ.plane (L.shadow i s) (deriv (L.shadow i) s)) s :=
      ((Φ.smoothAt i s (le_of_lt (α := ℝ) hs)).1.differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s
        (((L.contDiff_shadow_infty i).differentiable (by simp)) s).hasDerivAt
    have heq : fderiv ℝ Φ.plane (L.shadow i s) (deriv (L.shadow i) s) =
        a • deriv (N.shadow m) v := by
      refine (h₂.unique (h₁.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_))).trans
        (by rw [N.deriv_shadow]; simp)
      simp [spaceMap, Link.shadow]
    refine ⟨i, s, a⁻¹, hs, e.symm, ?_, inv_ne_zero ha.ne, ?_⟩
    · rw [← Φ.shadow_spaceMap_curve, e]; rfl
    · rw [heq, smul_smul, inv_mul_cancel₀ ha.ne, one_smul]
  refine ⟨fun m v => ?_, fun p q t hp hq ht hpq hpt => ?_, fun p q hp hq hne hpq => ?_⟩
  · by_cases hin : N.shadow m v ∈ roundDisc c r
    · obtain ⟨i, s, a, ha, -, hd⟩ := hag.symm.exists_deriv_shadow hin
      exact hd ▸ smul_ne_zero ha.ne' (hL.immersed i s)
    · obtain ⟨i, s, a, hs, -, -, ha, hd⟩ := hback m v hin
      exact hd ▸ smul_ne_zero ha (Φ.immersed i s hs)
  · -- the points of the plane read inside
    have hread : ∃ (f : ℝ × ℝ → Prop) (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        ∀ x : Fin N.numComponents × ℝ, N.shadow x.1 x.2 = N.shadow p.1 p.2 →
          ∃ i s, f (L.shadow i s) ∧ N.curve x.1 x.2 = G (L.curve i s) ∧
            ∀ j u, f (L.shadow j u) → L.shadow j u = L.shadow i s := by
      by_cases hin : N.shadow p.1 p.2 ∈ roundDisc c r
      · refine ⟨fun Q => Q = N.shadow p.1 p.2, id, fun x hx => ?_⟩
        obtain ⟨i, s, -, -, e, -⟩ := hag.symm.exists_deriv_shadow (hx ▸ hin)
        exact ⟨i, s, (congrArg (fun y => (y 0, y 1)) e).trans hx, e.symm,
          fun j u h => h.trans (((congrArg (fun y => (y 0, y 1)) e).trans hx).symm)⟩
      · refine ⟨fun Q => Q ∈ openRoundDisc c r ∧ Φ.plane Q = N.shadow p.1 p.2, Φ.spaceMap,
          fun x hx => ?_⟩
        obtain ⟨i, s, -, hs, e, hpl, -, -⟩ := hback x.1 x.2 (hx ▸ hin)
        exact ⟨i, s, ⟨hs, hpl.trans hx⟩, e,
          fun j u h => Φ.injOn j i u s h.1 hs (h.2.trans (hpl.trans hx).symm)⟩
    obtain ⟨f, G, hG⟩ := hread
    obtain ⟨i, s, hfp, ep, huniq⟩ := hG p rfl
    obtain ⟨j, u, hfq, eq, -⟩ := hG q hpq.symm
    obtain ⟨k, w, hft, et, -⟩ := hG t hpt.symm
    have hN : ∀ {i j : Fin L.numComponents} {s u : ℝ} {x y : Fin N.numComponents × ℝ},
        N.curve x.1 x.2 = G (L.curve i s) → N.curve y.1 y.2 = G (L.curve j u) →
        x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 → SameParam (i, s) (j, u) → x = y :=
      fun e e' hx hy h => N.eq_of_sameParam_of_mem hx hy (N.eq_imp _ _ _ _
        (e.trans ((congrArg G (L.curve_eq_of_sameParam h)).symm.trans e'.symm)))
    rcases hL.sameParam_or (p := (i, s)) (q := (j, u)) (r := (k, w)) (huniq j u hfq).symm
      (huniq k w hft).symm with h | h | h
    exacts [.inl (hN ep eq hp hq h), .inr (.inl (hN ep et hp ht h)),
      .inr (.inr (hN eq et hq ht h))]
  · have hLt : ∀ {i j : Fin L.numComponents} {s u : ℝ}, L.shadow i s = L.shadow j u →
        ¬SameParam (i, s) (j, u) →
        planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) u) ≠ 0 := fun {i j s u} h hn => by
      have hfr := fun x : Fin L.numComponents × ℝ => L.sameParam_fract' x
      have := hL.transverse (i, Int.fract s) (j, Int.fract u)
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        (fun e => hn ((hfr (i, s)).symm.trans (e ▸ hfr (j, u))))
        (by rw [← L.shadow_eq_of_sameParam (hfr (i, s)), ← L.shadow_eq_of_sameParam (hfr (j, u))]
            exact h)
      rwa [← L.deriv_shadow_eq_of_sameParam (hfr (i, s)),
        ← L.deriv_shadow_eq_of_sameParam (hfr (j, u))] at this
    have hsmul : ∀ (x y : ℝ) (u v : ℝ × ℝ),
        planeCross (x • u) (y • v) = x * y * planeCross u v := fun x y u v => by
      simp [planeCross]; ring
    by_cases hin : N.shadow p.1 p.2 ∈ roundDisc c r
    · obtain ⟨i, s, a, ha, e, hd⟩ := hag.symm.exists_deriv_shadow hin
      obtain ⟨j, u, a', ha', e', hd'⟩ := hag.symm.exists_deriv_shadow (hpq ▸ hin)
      rw [hd, hd', hsmul]
      refine mul_ne_zero (mul_ne_zero ha.ne' ha'.ne') (hLt ?_ fun h => hne ?_)
      · exact (congrArg (fun y => (y 0, y 1)) e).trans
          (hpq.trans (congrArg (fun y => (y 0, y 1)) e').symm)
      · exact N.eq_of_sameParam_of_mem hp hq (N.eq_imp _ _ _ _
          (e.symm.trans ((L.curve_eq_of_sameParam h).symm.trans e')))
    · obtain ⟨i, s, a, hs, e, hpl, ha, hd⟩ := hback p.1 p.2 hin
      obtain ⟨j, u, a', hu, e', hpl', ha', hd'⟩ := hback q.1 q.2 (hpq ▸ hin)
      have hsh : L.shadow i s = L.shadow j u :=
        Φ.injOn i j s u hs hu (hpl.trans (hpq.trans hpl'.symm))
      have hn : ¬SameParam (i, s) (j, u) := fun h => hne (N.eq_of_sameParam_of_mem hp hq
        (N.eq_imp _ _ _ _
          (e.trans ((congrArg Φ.spaceMap (L.curve_eq_of_sameParam h)).symm.trans e'.symm))))
      rw [hd, hd', hsmul, ← hsh]
      refine mul_ne_zero (mul_ne_zero ha ha') ?_
      have hanti : ∀ v w : ℝ × ℝ, planeCross v w = -planeCross w v := fun v w => by
        simp [planeCross]; ring
      rcases lt_or_gt_of_ne (hLt hsh hn) with h | h
      · have h' := Φ.reverses j i u s hu hsh.symm (by rw [hanti]; linarith)
        rw [← hsh, hanti] at h'
        linarith
      · exact (Φ.reverses i j s u hs hsh h).ne

variable (Φ)

/-- **The reflected link.** A picture over a disc and its reflection in the rim make a link. -/
theorem exists_reflected (hL : L.IsGeneric) (hr : 0 < r) {k : ℕ} {e : Fin k → PictureEnd}
    (he : L.IsRimList c r e) :
    ∃ N : Link, N.IsGeneric ∧ L.AgreesOn N (roundDisc c r) ∧ Φ.IsReflected N := by
  have hspeed : ∀ i s, L.sqDist c i s = r ^ 2 → L.radialSpeed c i s ≠ 0 := fun i s hs => by
    obtain ⟨j, hj⟩ := he.2.1 i s hs
    obtain ⟨i', s', hi', hne, -⟩ := he.1 j
    obtain ⟨rfl, n, rfl⟩ := L.eq_imp i' i s' s (hi'.trans hj)
    simpa [radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int] using hne
  obtain ⟨R, hrR, hreach, hnear⟩ := Φ.exists_collar hspeed
  let π : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun x => (x 0, x 1)
  have hπ : Continuous π := by fun_prop
  have hopenD : ∀ ρ : ℝ, IsOpen (openRoundDisc c ρ) := fun ρ =>
    isOpen_lt (by fun_prop) continuous_const
  have hclosedD : IsClosed (roundDisc c r) := isClosed_le (by fun_prop) continuous_const
  have hsubR : roundDisc c r ⊆ openRoundDisc c R := fun Q hQ =>
    show _ < R ^ 2 from lt_of_le_of_lt hQ (pow_lt_pow_left₀ hrR hr.le two_ne_zero)
  set K := L.image ∩ π ⁻¹' roundDisc c r
  have hK : IsCompact K := L.isCompact_image.inter_right (hclosedD.preimage hπ)
  have hFc : ContinuousOn Φ.spaceMap K := fun x hx => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx.1
    obtain ⟨h₁, h₂⟩ := Φ.smoothAt i s hx.2
    have hp : ContinuousAt (fun y => Φ.plane (π y)) (L.curve i s) :=
      ContinuousAt.comp (f := π) (g := Φ.plane) (show ContinuousAt Φ.plane (π (L.curve i s)) from
        h₁.continuousAt) hπ.continuousAt
    have hz : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => y 2 + Φ.rise (π y)) (L.curve i s) :=
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2).continuousAt.add
        (ContinuousAt.comp (f := π) (g := Φ.rise) (show ContinuousAt Φ.rise (π (L.curve i s)) from
          h₂.continuousAt) hπ.continuousAt)
    refine ContinuousAt.continuousWithinAt ((PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun j => ?_))
    fin_cases j
    exacts [hp.fst, hp.snd, hz]
  let γ : Fin L.numComponents ⊕ Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim L.curve fun i u => Φ.spaceMap (L.curve i (-u))
  let I : Fin L.numComponents ⊕ Fin L.numComponents → Set ℝ :=
    Sum.elim (fun i => L.shadow i ⁻¹' openRoundDisc c R)
      fun i => (fun u => L.shadow i (-u)) ⁻¹' openRoundDisc c r
  set S := ⋃ a, γ a '' I a
  have hmemR : ∀ x, π x ∈ openRoundDisc c R → (x ∈ S ↔ x ∈ L.image) := fun x hx => by
    constructor
    · intro hxS
      obtain ⟨i | i, t, ht, rfl⟩ := mem_iUnion.1 hxS
      · exact mem_iUnion.2 ⟨i, t, rfl⟩
      · obtain ⟨v, a, -, e, -⟩ := hnear i (-t) ht (Φ.shadow_spaceMap_curve i (-t) ▸ hx)
        exact mem_iUnion.2 ⟨i, v, e.symm⟩
    · intro hxL
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxL
      exact mem_iUnion.2 ⟨.inl i, t, hx, rfl⟩
  have hmemOut : ∀ x, π x ∉ roundDisc c r →
      (x ∈ S ↔ ∃ i s, L.shadow i s ∈ openRoundDisc c r ∧ Φ.spaceMap (L.curve i s) = x) :=
    fun x hx => by
    constructor
    · intro hxS
      obtain ⟨i | i, t, ht, rfl⟩ := mem_iUnion.1 hxS
      · obtain ⟨u, hu, e⟩ := hreach i t ⟨not_le.1 hx, ht⟩
        exact ⟨i, u, hu, e⟩
      · exact ⟨i, -t, ht, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact mem_iUnion.2 ⟨.inr i, -s, by simpa [I] using hs, by simp [γ]⟩
  have hSK : S = K ∪ Φ.spaceMap '' K := by
    refine subset_antisymm (fun x hx => ?_) (union_subset (fun x hx => (hmemR x (hsubR hx.2)).2 hx.1)
      ?_)
    · by_cases hin : π x ∈ roundDisc c r
      · exact .inl ⟨(hmemR x (hsubR hin)).1 hx, hin⟩
      · obtain ⟨i, s, hs, rfl⟩ := (hmemOut x hin).1 hx
        exact .inr ⟨_, ⟨mem_iUnion.2 ⟨i, s, rfl⟩, le_of_lt (α := ℝ) hs⟩, rfl⟩
    · rintro _ ⟨x, ⟨hxL, hxd⟩, rfl⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hxL
      by_cases hin : L.shadow i s ∈ openRoundDisc c r
      · exact mem_iUnion.2 ⟨.inr i, -s, by simpa [I] using hin, by simp [γ]⟩
      · rw [Φ.spaceMap_of_rim ⟨hxd, hin⟩]
        exact mem_iUnion.2 ⟨.inl i, s, hsubR hxd, rfl⟩
  have hderiv : ∀ i t, L.shadow i (-t) ∈ openRoundDisc c r → HasDerivAt (γ (.inr i))
      (-deriv (fun w => Φ.spaceMap (L.curve i w)) (-t)) t := fun i t ht => by
    have h := (Φ.differentiableAt_spaceMap_curve (le_of_lt (α := ℝ) ht)).hasDerivAt.scomp t
      (hasDerivAt_neg t)
    rw [neg_one_smul] at h
    exact h
  have hsame : ∀ i j s t, L.curve i s = L.curve j t →
      deriv (fun w => Φ.spaceMap (L.curve i w)) s = deriv (fun w => Φ.spaceMap (L.curve j w)) t :=
    fun i j s t e => by
    obtain ⟨rfl, n, rfl⟩ := L.eq_imp i j s t e
    rw [← deriv_comp_add_const (fun w => Φ.spaceMap (L.curve i w)) (n : ℝ) s]
    exact congrArg (fun f => deriv f s) (funext fun w => by rw [L.curve_add_int])
  have hcross : ∀ i j s t, L.shadow i s ∈ openRoundDisc c R →
      L.shadow j (-t) ∈ openRoundDisc c r → L.curve i s = γ (.inr j) t →
      ∃ a : ℝ, 0 < a ∧ deriv (γ (.inr j)) t = a • deriv (L.curve i) s := fun i j s t hs ht e => by
    obtain ⟨v, a, ha, e', hd⟩ := hnear j (-t) ht (by
      rw [← Φ.shadow_spaceMap_curve, show Φ.spaceMap (L.curve j (-t)) = L.curve i s from e.symm]
      exact hs)
    refine ⟨-a, neg_pos.2 ha, ?_⟩
    rw [(hderiv j t ht).deriv, hd.deriv, L.deriv_eq_of_curve_eq (e'.symm.trans e.symm), neg_smul]
  obtain ⟨N, hN, hdir⟩ := exists_of_openArcs (γ := γ) (I := I)
    (fun a => by
      rcases a with i | i
      exacts [(hopenD R).preimage (L.contDiff_shadow_infty i).continuous,
        (hopenD r).preimage ((L.contDiff_shadow_infty i).continuous.comp continuous_neg)])
    (fun a => by
      rcases a with i | i
      · exact (L.smooth i).contDiffOn
      · intro t ht
        refine ContDiffAt.contDiffWithinAt (ContDiffAt.comp t (g := fun w => Φ.spaceMap (L.curve i w))
          ?_ contDiffAt_id.neg)
        have h := Φ.smoothAt i (-t) (le_of_lt (α := ℝ) ht)
        have hsh : ContDiffAt ℝ ∞ (L.shadow i) (-t) := (L.contDiff_shadow_infty i).contDiffAt
        have hp := h.1.comp (-t) hsh
        refine contDiffAt_euclidean.2 fun j => ?_
        fin_cases j
        exacts [hp.fst, hp.snd,
          (contDiff_euclidean.1 (L.smooth i) 2).contDiffAt.add (h.2.comp (-t) hsh)])
    (fun a t ht => by
      rcases a with i | i
      · exact L.deriv_ne_zero i t
      · intro h0
        have hd := (hderiv i t ht).deriv
        rw [h0, zero_eq_neg] at hd
        refine Φ.immersed i (-t) ht ?_
        have h₁ := (Φ.differentiableAt_spaceMap_curve (le_of_lt (α := ℝ) ht)).hasDerivAt
        rw [hd] at h₁
        have h₂ : HasDerivAt (fun w => Φ.plane (L.shadow i w))
            (fderiv ℝ Φ.plane (L.shadow i (-t)) (deriv (L.shadow i) (-t))) (-t) :=
          ((Φ.smoothAt i _ (le_of_lt (α := ℝ) ht)).1.differentiableAt
            (by simp)).hasFDerivAt.comp_hasDerivAt _
            (((L.contDiff_shadow_infty i).differentiable (by simp)) _).hasDerivAt
        refine h₂.unique ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt
          (-t) h₁).prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt
          (-t) h₁)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_) |>.congr_deriv (by simp))
        simp [spaceMap, Link.shadow])
    (show IsCompact S from hSK.symm ▸ hK.union (hK.image_of_continuousOn hFc))
    (fun a J hJ hJI => by
      rcases a with i | i
      · obtain ⟨W, hW, hWL⟩ := L.exists_isOpen_inter_image i hJ
        refine ⟨W ∩ π ⁻¹' openRoundDisc c R, hW.inter ((hopenD R).preimage hπ),
          subset_antisymm ?_ ?_⟩
        · rintro x ⟨⟨hxW, hxR⟩, hx⟩
          exact hWL.subset ⟨hxW, (hmemR x hxR).1 hx⟩
        · rintro x ⟨s, hs, rfl⟩
          exact ⟨⟨(hWL.superset ⟨s, hs, rfl⟩).1, hJI hs⟩, mem_iUnion.2 ⟨.inl i, s, hJI hs, rfl⟩⟩
      · obtain ⟨W, hW, hWL⟩ := L.exists_isOpen_inter_image i (hJ.preimage continuous_neg)
        have hbad : IsClosed (Φ.spaceMap '' (K \ W)) :=
          ((hK.diff hW).image_of_continuousOn (hFc.mono sdiff_subset)).isClosed
        refine ⟨(π ⁻¹' roundDisc c r)ᶜ \ Φ.spaceMap '' (K \ W),
          ((hclosedD.preimage hπ).isOpen_compl).sdiff hbad, subset_antisymm ?_ ?_⟩
        · rintro x ⟨⟨hxo, hxb⟩, hx⟩
          obtain ⟨j, s, hs, rfl⟩ := (hmemOut x hxo).1 hx
          have hsW : L.curve j s ∈ W := by_contra fun hno => hxb
            ⟨_, ⟨⟨mem_iUnion.2 ⟨j, s, rfl⟩, le_of_lt (α := ℝ) hs⟩, hno⟩, rfl⟩
          obtain ⟨u, hu, e⟩ := hWL.subset ⟨hsW, mem_iUnion.2 ⟨j, s, rfl⟩⟩
          exact ⟨-u, hu, by simp [γ, e]⟩
        · rintro x ⟨t, ht, rfl⟩
          have hin : L.shadow i (-t) ∈ openRoundDisc c r := hJI ht
          refine ⟨⟨?_, ?_⟩, mem_iUnion.2 ⟨.inr i, t, hJI ht, rfl⟩⟩
          · show π (Φ.spaceMap (L.curve i (-t))) ∉ roundDisc c r
            rw [show π (Φ.spaceMap (L.curve i (-t))) = _ from Φ.shadow_spaceMap_curve i (-t)]
            exact Φ.notMem_disc i (-t) hin
          · rintro ⟨y, ⟨⟨hyL, hyd⟩, hyW⟩, hy⟩
            obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hyL
            refine hyW ?_
            rw [Φ.injOn_spaceMap hyd (le_of_lt (α := ℝ) hin) hy]
            exact (hWL.superset ⟨-t, by simpa using ht, rfl⟩).1)
    (fun a b s hs t ht e => by
      rcases a with i | i <;> rcases b with j | j
      · exact ⟨1, one_pos, by rw [one_smul]; exact L.deriv_eq_of_curve_eq e.symm⟩
      · exact hcross i j s t hs ht e
      · obtain ⟨a, ha, hd⟩ := hcross j i t s ht hs e.symm
        exact ⟨a⁻¹, inv_pos.2 ha, by
          show deriv (L.curve j) t = a⁻¹ • deriv (γ (.inr i)) s
          rw [hd, inv_smul_smul₀ ha.ne']⟩
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul, (hderiv i s hs).deriv, (hderiv j t ht).deriv,
          hsame _ _ _ _ (Φ.injOn_spaceMap (le_of_lt (α := ℝ) hs) (le_of_lt (α := ℝ) ht) e)])
  have hag : L.AgreesOn N (roundDisc c r) := ⟨fun x hx => by rw [hN]; exact hmemR x (hsubR hx),
    fun i s hs j t e => by
      obtain ⟨a, ha, hd⟩ := hdir j t (.inl i) s (hsubR hs) e
      exact ⟨a⁻¹, inv_pos.2 ha, by rw [hd]; exact (inv_smul_smul₀ ha.ne' _).symm⟩⟩
  have href : Φ.IsReflected N := ⟨fun x hx => by rw [hN]; exact hmemOut x hx,
    fun i s hs j t e => by
      obtain ⟨a, ha, hd⟩ := hdir j t (.inr i) (-s) (by simpa [I] using hs) (by simpa [γ] using e)
      rw [(hderiv i (-s) (by simpa using hs)).deriv, neg_neg] at hd
      refine ⟨-a⁻¹, by simpa using ha, ?_⟩
      rw [hd, smul_neg, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ ha.ne']⟩
  exact ⟨N, isGeneric_of_isReflected hL hag href, hag, href⟩

end Canon.Link.RimMirror

end
