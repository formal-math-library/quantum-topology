import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.CoreRotation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.NoReturn
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Parallel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Returns
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Transversal

/-!
# Carrying the image of a circle back to the circle

A map with an equivariant lift which fixes the points over the pinned neighbours of a circle
carries the circle to a curve which an isotopy fixing the pinned circles brings back to the
circle: a curve in position with fewest crossings has no return with a free end, so it meets the
necklace as the circle does.

## Main results

* `Canon.Necklace.exists_image_core_eq`: one more circle is carried to itself.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {N : Necklace F n}

omit [T2Space F] in
/-- A diffeomorphism fixing the fibre of a band at a turn carries the circle across that fibre. -/
theorem exists_coord_image (i : ZMod n) (g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {τ : ℝ}
    (hg : ∀ y, g (N.band i (τ, y)) = N.band i (τ, y)) :
    ∃ c : ℝ → ℝ × ℝ, ContinuousAt c τ ∧
      (∀ᶠ s in 𝓝 τ, g (N.band i (s, 0)) = N.band i (c s)) ∧ c τ = (τ, 0) ∧
      deriv (fun s => (c s).1) τ ≠ 0 := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := (N.isAnnularBand i).isLocalDiffeomorph (τ, 0)
  set w : ℝ × ℝ := (τ, 0)
  have hbc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (N.band i) := (N.isAnnularBand i).contMDiff
  have htgt : N.band i w ∈ Φ.target := hΦ hΦ0 ▸ Φ.map_source hΦ0
  have hleft : ∀ q ∈ Φ.source, Φ.symm (N.band i q) = q := fun q hq => by
    rw [hΦ hq]; exact Φ.left_inv hq
  have hright : ∀ x ∈ Φ.target, N.band i (Φ.symm x) = x := fun x hx => by
    exact (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
  -- the map and its inverse read in the band
  have read : ∀ u : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, u (N.band i w) = N.band i w →
      ContDiffAt ℝ ∞ (fun q => Φ.symm (u (N.band i q))) w ∧
        (fun q => Φ.symm (u (N.band i q))) w = w ∧
        ∀ᶠ q in 𝓝 w, N.band i (Φ.symm (u (N.band i q))) = u (N.band i q) := by
    intro u hu
    refine ⟨contMDiffAt_iff_contDiffAt.1 ?_, by simp only [hu, hleft w hΦ0], ?_⟩
    · exact ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
        (show u (N.band i w) ∈ Φ.target by rw [hu]; exact htgt))).comp w
        (u.contMDiff.comp hbc).contMDiffAt)
    · filter_upwards [(u.continuous.comp hbc.continuous).continuousAt.eventually_mem
        (Φ.open_target.mem_nhds (show u (N.band i w) ∈ Φ.target by rw [hu]; exact htgt))] with q hq
      exact hright _ hq
  obtain ⟨hψs, hψw, hψb⟩ := read g (hg 0)
  obtain ⟨hψ's, -, -⟩ := read g.symm ((congrArg g.symm (hg 0)).symm.trans (g.symm_apply_apply _))
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q => Φ.symm (g (N.band i q)) with hψ
  set ψ' : ℝ × ℝ → ℝ × ℝ := fun q => Φ.symm (g.symm (N.band i q))
  have hψc : Tendsto ψ (𝓝 w) (𝓝 w) := by
    simpa only [hψw] using hψs.continuousAt.tendsto
  have hinv : ψ' ∘ ψ =ᶠ[𝓝 w] id := by
    filter_upwards [hψb, Φ.open_source.mem_nhds hΦ0] with q hq hqs
    show Φ.symm (g.symm (N.band i (ψ q))) = q
    rw [hq, g.symm_apply_apply, hleft q hqs]
  have hD : ∀ v, fderiv ℝ ψ w v = 0 → v = 0 := fun v hv => by
    have h := hinv.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_comp w (hψw.symm ▸ hψ's.differentiableAt (by simp))
      (hψs.differentiableAt (by simp))] at h
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) h
    simpa [hv] using this.symm
  have hfib : fderiv ℝ ψ w (0, 1) = (0, 1) := by
    have hl : HasDerivAt (fun y : ℝ => (τ, y)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 τ).prodMk (hasDerivAt_id 0)
    have h1 : HasDerivAt (fun y : ℝ => ψ (τ, y)) (fderiv ℝ ψ w (0, 1)) 0 :=
      ((hψs.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hl
    refine h1.unique (hl.congr_of_eventuallyEq ?_)
    filter_upwards [hl.continuousAt.eventually_mem (Φ.open_source.mem_nhds hΦ0)] with y hy
    show Φ.symm (g (N.band i (τ, y))) = (τ, y)
    rw [hg, hleft _ hy]
  have hax : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ 0)
  refine ⟨fun s => ψ (s, 0), ?_, ?_, hψw, ?_⟩
  · exact hψs.continuousAt.comp (x := τ) (f := fun s : ℝ => (s, (0 : ℝ))) hax.continuousAt
  · filter_upwards [hax.continuousAt.eventually hψb] with s hs
    exact hs.symm
  · have h2 := (hψs.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun s => ψ (s, 0)) (fderiv ℝ ψ w (1, 0)) τ :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) τ h2 hax
    have h3 : HasDerivAt (fun s => (ψ (s, 0)).1) (fderiv ℝ ψ w (1, 0)).1 τ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h1
    rw [h3.deriv]
    intro h0
    set a := fderiv ℝ ψ w (1, 0)
    have := hD ((1, 0) - a.2 • (0, 1)) (by
      rw [map_sub, map_smul, hfib]
      show a - a.2 • ((0 : ℝ), (1 : ℝ)) = 0
      ext <;> simp [h0])
    simpa using congrArg Prod.fst this

/-- A circle crosses the neighbours among given circles at whole and half turns. -/
theorem band_mem_cores_iff {i : ZMod n} {J : Set (ZMod n)} (hi : i ∉ J) (s : ℝ) :
    N.band i (s, 0) ∈ N.cores J ↔
      ∃ c, (bif c then i + 1 else i - 1) ∈ J ∧ ∃ k : ℤ, s = (bif c then 1 / 2 else 0) + k := by
  simp only [cores, mem_iUnion₂, N.mem_band_iff]
  constructor
  · rintro ⟨j, hj, ⟨-, rfl⟩ | ⟨⟨k, rfl⟩, rfl⟩ | ⟨⟨k, rfl⟩, rfl⟩⟩
    exacts [absurd hj hi, ⟨false, hj, k, by simp⟩, ⟨true, hj, k, rfl⟩]
  · rintro ⟨c, hc, k, rfl⟩
    cases c
    · exact ⟨i - 1, hc, .inr (.inl ⟨⟨k, by simp⟩, rfl⟩)⟩
    · exact ⟨i + 1, hc, .inr (.inr ⟨⟨k, rfl⟩, rfl⟩)⟩

/-- The image of a circle under a diffeomorphism fixing its pinned neighbours has pins. -/
theorem hasPins_image {i : ZMod n} {J : Set (ZMod n)} (hi : i ∉ J) (g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hgJ : ∀ x, g x ∈ N.cores J → x ∈ N.cores J)
    (hfix : ∀ j ∈ J, (j = i - 1 ∨ j = i + 1) → ∀ x ∈ N.core j, g x = x)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : ∀ s, γ s = g (N.band i (s, 0))) : N.HasPins J γ := by
  intro t ht
  rw [← cores, hγ] at ht
  obtain ⟨c, hc, k, hk⟩ := (band_mem_cores_iff hi t).1 (hgJ _ ht)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, t = (m : ℝ) / 2 :=
    ⟨2 * k + bif c then 1 else 0, by rw [hk]; cases c <;> simp; ring⟩
  obtain ⟨φ, hφc, hφe, hφt, hφd⟩ := exists_coord_image i g (τ := t) fun y => hfix _ hc
    (by cases c <;> simp) _ (N.mem_band_iff.2 (by
      cases c
      · exact .inr (.inl ⟨⟨k, by simpa using hk⟩, rfl⟩)
      · exact .inr (.inr ⟨⟨k, hk⟩, rfl⟩)))
  refine ⟨i, hi, fun q => N.band i (1 * q.1 + (m : ℝ) / 2, 1 * q.2),
    ⟨1, 1, m, .inl rfl, .inl rfl, fun _ => rfl⟩, fun s => φ s - (t, 0),
    hφc.sub continuousAt_const, ?_, by simp [hφt], ?_⟩
  · filter_upwards [hφe] with s hs
    rw [hγ, hs]
    congr 1
    ext <;> simp [← hm]
  · simpa using hφd

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → F}

omit [T2Space F] in
/-- A line over a circle of a necklace, shifted along itself by a deck transformation. -/
theorem exists_line (N : Necklace F n) (hp : IsCoveringMap p) (hsurj : Surjective p)
    (i : ZMod n) :
    ∃ (C : ℝ → E) (d : E → E), Continuous C ∧ (∀ x, p (C x) = N.band i (x, 0)) ∧ Continuous d ∧
      (∀ z, p (d z) = p z) ∧ ∀ x, C (x + 1) = d (C x) := by
  obtain ⟨e₀, he₀⟩ := hsurj (N.band i (0, 0))
  have hcb : Continuous fun x : ℝ => N.band i (x, 0) :=
    (N.isAnnularBand i).contMDiff.continuous.comp (by fun_prop)
  obtain ⟨C, ⟨-, hC⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨_, hcb⟩ 0 e₀ he₀
  have hpC : ∀ x, p (C x) = N.band i (x, 0) := congrFun hC
  have hper : ∀ x : ℝ, N.band i (x + 1, 0) = N.band i (x, 0) := fun x => by
    simpa using (N.isAnnularBand i).apply_add_int x 0 1
  obtain ⟨d, hd, hpd, hd0⟩ := exists_deck hp (x := C 0) (y := C 1) (by
    rw [hpC, hpC, ← hper 0, zero_add])
  exact ⟨C, d, C.continuous, hpC, hd, hpd, congrFun <| hp.eq_of_comp_eq
    (C.continuous.comp (continuous_id.add continuous_const)) (hd.comp C.continuous)
    (funext fun x => (hpC _).trans ((hper x).trans ((hpC x).symm.trans (hpd _).symm))) 0
    (by show C (0 + 1) = d (C 0); rw [zero_add, hd0])⟩

/-- **A map with an equivariant lift which is the identity over the pinned neighbours of a circle
carries the circle, after an isotopy fixing the pinned circles, to itself.** -/
theorem exists_image_core_eq [IsManifold (𝓡 2) ∞ F] (N : Necklace F n)
    (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p) (hsurj : Surjective p)
    (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {F' : E → E} (hF : IsEquivariantLift p f F') (i : ZMod n)
    (J : Set (ZMod n)) (hi : i ∉ J) (hJ : ∀ j ∈ J, f '' N.core j = N.core j)
    (hfix : ∀ j ∈ J, (j = i - 1 ∨ j = i + 1) → ∀ z, p z ∈ N.core j → F' z = z) :
    ∃ h : F → F, IsSmoothlyIsotopicToId (𝓡 2) (⋃ j ∈ J, N.core j) h ∧
      (h ∘ f) '' N.core i = N.core i := by
  set P : Set F := N.cores J with hPdef
  have hfnbr : ∀ j ∈ J, (j = i - 1 ∨ j = i + 1) → ∀ x ∈ N.core j, f x = x := fun j hj hn x hx => by
    obtain ⟨z, rfl⟩ := hsurj x
    rw [← hF.proj_apply, hfix j hj hn z hx]
  have hfP : f '' P = P := by
    rw [hPdef, cores, image_iUnion₂]
    exact iUnion₂_congr hJ
  -- the isotopic maps fixing the pins, and the curves which they give
  have hgood : ∀ {h : F → F}, IsSmoothlyIsotopicToId (𝓡 2) P h → ∃ g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F,
      (∀ x, g x = h (f x)) ∧ (∀ x, g x ∈ P ↔ x ∈ P) ∧
        ∀ j ∈ J, (j = i - 1 ∨ j = i + 1) → ∀ x ∈ N.core j, g x = x := fun {h} hh => by
    obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
    obtain ⟨H, G, -, -, -, -, hP, -, h1⟩ := hh
    have hφP : ∀ x ∈ P, φ x = x := fun x hx => (h1 x).symm.trans (hP 1 x hx)
    refine ⟨f.trans φ, fun _ => rfl, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun j hj hn x hx => ?_⟩
    · obtain ⟨y, hy, hy'⟩ := hfP.symm ▸ hx
      have : f x = φ (f x) := φ.injective (hφP _ hx).symm
      rwa [← f.injective (hy'.trans this.symm)]
    · have hfx : f x ∈ P := hfP ▸ mem_image_of_mem f hx
      show φ (f x) ∈ P
      rwa [hφP _ hfx]
    · show φ (f x) = x
      rw [hfnbr j hj hn x hx, hφP x (mem_biUnion hj hx)]
  -- the image of the circle
  obtain ⟨β, hβ⟩ : ∃ β : SimpleClosedCurve (𝓡 2) F, ∀ s, β s = f (N.band i (s, 0)) := by
    set α := (N.isAnnularBand i).parallel 0
    refine ⟨{ toFun := f ∘ α.toFun
              contMDiff_toFun := f.contMDiff.comp α.contMDiff_toFun
              periodic := fun t => by simp [α.periodic t]
              injective_mod := fun a b h => α.injective_mod a b (f.injective h)
              immersion := fun t h0 => α.immersion t ?_ }, fun _ => rfl⟩
    rw [mfderiv_comp t (f.contMDiff.mdifferentiable (by simp) _)
      (α.contMDiff_toFun.mdifferentiable (by simp) t)] at h0
    exact (f.mfderivToContinuousLinearEquiv (by simp) _).map_eq_zero_iff.1 h0
  obtain ⟨g₀, hg₀, hg₀P, hg₀fix⟩ := hgood (IsSmoothlyIsotopicToId.id P)
  obtain ⟨γ₀, hγ₀, hpos₀⟩ := N.exists_reaches_isPosition o
    (hasPins_image hi g₀ (fun x => (hg₀P x).1) hg₀fix fun s => (hβ s).trans (hg₀ _).symm)
  -- a curve in position with fewest crossings
  obtain ⟨γ, hγr, hpos, hmin⟩ : ∃ γ, Reaches P β γ ∧ N.IsPosition P γ ∧
      ∀ δ, Reaches P β δ → N.IsPosition P δ → N.crossingCount P γ ≤ N.crossingCount P δ := by
    classical
    have hex : ∃ k, ∃ γ, Reaches P β γ ∧ N.IsPosition P γ ∧ N.crossingCount P γ = k :=
      ⟨_, γ₀, hγ₀, hpos₀, rfl⟩
    obtain ⟨γ, h1, h2, h3⟩ := Nat.find_spec hex
    exact ⟨γ, h1, h2, fun δ h4 h5 => h3 ▸ Nat.find_le ⟨δ, h4, h5, rfl⟩⟩
  obtain ⟨h, hh, hγh⟩ := hγr
  obtain ⟨g, hg, hgP, hgfix⟩ := hgood hh
  have hγg : ∀ s, γ s = g (N.band i (s, 0)) := fun s => by rw [hγh, hβ, hg]
  have hpins := hasPins_image hi g (fun x => (hgP x).1) hgfix hγg
  have hret : ∀ i' m t, N.IsReturn γ i' m t → γ (t 0) ∈ P ∧ γ (t (m + 1)) ∈ P :=
    fun i' m t hr => by
      by_contra hn
      obtain ⟨δ, hδ, hδpos, hlt⟩ := exists_fewer_of_return hpos hpins hr (not_and_or.1 hn)
      exact (hmin δ (Reaches.trans ⟨h, hh, hγh⟩ hδ) hδpos).not_gt hlt
  -- the lifts
  obtain ⟨K, hK, hKP⟩ := exists_isEquivariantLift_of_isotopic hp hh
  obtain ⟨C, d, hCc, hpC, hd, hpd, hCd⟩ := N.exists_line hp hsurj i
  have hKF := hK.comp hF
  obtain ⟨t, ht0, ht1, hev, htc⟩ := events_of_no_return (N := N) (P := P) (β := γ)
    (b := fun s => (K ∘ F') (C s)) hp (J := fun c => (bif c then i + 1 else i - 1) ∈ J)
    hCc hpC (hKF.continuous.comp hCc)
    (fun s => by rw [hKF.proj_apply, hpC, comp_apply, hγg, hg]) hd hpd hCd
    (fun s => by rw [hCd, hKF.comm d hd hpd]) hpos
    (fun s => by rw [hγg, hgP, hPdef, band_mem_cores_iff hi])
    (fun s hs => by
      rw [hγg, hgP, hPdef, band_mem_cores_iff hi] at hs
      obtain ⟨c, hc, k, rfl⟩ := hs
      have hm : p (C ((bif c then 1 / 2 else 0) + (k : ℝ))) ∈
          N.core (bif c then i + 1 else i - 1) := by
          rw [hpC, N.mem_band_iff]
          cases c
          · exact .inr (.inl ⟨⟨k, by simp⟩, rfl⟩)
          · exact .inr (.inr ⟨⟨k, rfl⟩, rfl⟩)
      show K (F' _) = _
      rw [hfix _ hc (by cases c <;> simp) _ hm, hKP _ (mem_biUnion hc hm)])
    hret
  obtain ⟨δ, ⟨h', hh', hδh'⟩, hrange⟩ := exists_reaches_core hi ht0 ht1 hev fun c => by
    by_cases hc : (bif c then i + 1 else i - 1) ∈ J
    · obtain ⟨φ, hφc, hφe, -, hφd⟩ := exists_coord_image i g
        (τ := bif c then 1 / 2 else 0) fun y => hgfix _ hc (by cases c <;> simp) _
          (N.mem_band_iff.2 (by
            cases c
            · exact .inr (.inl ⟨⟨0, Int.cast_zero.symm⟩, rfl⟩)
            · exact .inr (.inr ⟨⟨0, by simp⟩, rfl⟩)))
      refine .inr ⟨?_, φ, ?_, ?_, ?_⟩ <;> rw [(htc c).1 hc]
      · rw [hγg]
        refine hgfix _ hc (by cases c <;> simp) _ (N.mem_band_iff.2 ?_)
        cases c
        · exact .inr (.inl ⟨⟨0, Int.cast_zero.symm⟩, rfl⟩)
        · exact .inr (.inr ⟨⟨0, by simp⟩, rfl⟩)
      · exact hφc
      · filter_upwards [hφe] with s hs
        rw [hγg, hs]
      · exact hφd
    · exact .inl ⟨(htc c).2 hc, ((htc c).2 hc).notMem_cores hpins.exists_vertex⟩
  refine ⟨h' ∘ h, hh'.comp hh, Eq.trans ?_ hrange⟩
  ext x
  simp only [core, mem_image, mem_range, comp_apply]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, by rw [hδh', hγg, hg]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, by rw [hδh', hγg, hg]⟩

end Canon.Necklace

end
