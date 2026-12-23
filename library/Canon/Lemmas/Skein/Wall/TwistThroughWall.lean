/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CupNose
import Canon.Lemmas.Skein.Wall.CurlPassage
import Canon.Lemmas.Skein.Wall.ShearIsotopy
import Canon.Lemmas.Skein.Wall.ThinFreeBox
import Canon.Lemmas.Skein.Wall.WindowReparam

/-!
# A curl goes through the wall

A curl (`Skein.KRel.IsCurl`) is a vertical ribbon over a plane curve with one double point.  Two
germs of tangles which differ only along a window of a straight strand crossing the wall, where
one has the curl on the left of the wall and the other has the same curl on its right, have
thin bands which are equivalent under the moves of the wall presentation: the curl is carried
through the wall by shears along the first coordinate of a wall chart, applied to the thin
bands of one width.  Away from the two moments at which a turning point of the curl touches
the wall the shears are wall isotopies; at these two moments the thin bands change by a cup
move through the wall.

## Main results

* `Skein.KRel.IsCurl.thinWallEquiv_through`: the thin bands of the two germs are wall
  equivalent.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **A curl goes through the wall.**  Two germs of tangles which coincide off a window
`|x| ≤ L` of a straight horizontal strand crossing the wall at `x = 0`, and which are there the
same curl placed at `dL`, on the left of the wall, and at `dR`, on its right, have wall
equivalent thin bands; the box of the window contains no other point of the cores, and no other
wall point of the cores over the component of the wall through the chart has its height within
`H` of the height `z₀` of the strand.

The thin bands of the first germ, of one small width, are moved by the shears of
`Skein.KRel.IsCurl.exists_passage`: three paths of shears, each a wall isotopy
(`Skein.KRel.isWallIsotopic_xShear_thinBand`), joined by the two needles at the turning points
of the curl, each a cup move through the wall (`Skein.KRel.isWallCupMove_needle_thinBand`); the
last shear takes them onto the thin bands of the second germ
(`Skein.KRel.image_bandSystemSet_thinBand_of_window_reparam`). -/
theorem IsCurl.thinWallEquiv_through [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hcurl : IsCurl X Y Z sE sW ρ)
    {c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg₁ : IsTangleGerm I (I.boundary S) c₁ a₁) (hg₂ : IsTangleGerm I (I.boundary S) c₂ a₂)
    (hgood : IsCoreGood o W c₁ a₁)
    {k₀ : Fin n ⊕ Fin m} {s₀ ℓ L dL dR τ z₀ H η : ℝ} (hℓ : 0 < ℓ)
    (hτ : 0 < τ) (hZ : ∀ s, |Z s| ≤ η) (hηH : η < H)
    (hL₁ : -L < dL - 3) (hdL : dL + 2 < 0) (hdR : 2 < dR) (hL₂ : dR + 3 < L)
    (hwin : Icc (s₀ - ℓ * L) (s₀ + ℓ * L) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hex : IsExactAtWall W c₁ a₁ τ)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c₁ a₁ k s ∈ ψ '' {q | |q 0| ≤ L ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc (-L) L, SameParam k k₀ s (s₀ + ℓ * x))
    (hgap : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c₁ a₁ k s).1 ∈ W →
      (¬∃ x ∈ Icc (-L) L, SameParam k k₀ s (s₀ + ℓ * x)) →
      connectedComponentIn W (core c₁ a₁ k s).1 = connectedComponentIn W (e.symm 0) →
      (core c₁ a₁ k s).2 ∉ Icc (z₀ - H) (z₀ + H))
    (hoff : EqOffArc c₁ c₂ a₁ a₂ k₀ (s₀ - ℓ * L) (s₀ + ℓ * L))
    (h₁ : ∀ x ∈ Icc (-L) L, ∀ t, |t| ≤ τ →
      Sum.elim c₁ a₁ k₀ (s₀ + ℓ * x, t) = ψ (curlGerm X Y Z z₀ dL (x, t)))
    (h₂ : ∀ x ∈ Icc (-L) L, ∀ t, |t| ≤ τ →
      Sum.elim c₂ a₂ k₀ (s₀ + ℓ * x, t) = ψ (curlGerm X Y Z z₀ dR (x, t))) :
    ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  have hL0 : 0 < L := by linarith
  obtain ⟨R, H', δf, rf, w₁, hR, hH', hδf, hrf, hrρ, hw₁, hpass⟩ :=
    hcurl.exists_passage (z₀ := z₀) hZ hηH hL₁ hdL hdR hL₂
  -- the ends of the window
  have hend₁ : core c₁ a₁ k₀ (s₀ - ℓ * L) = ψ !₂[-L, 0, z₀] := by
    rw [core_eq_sumElim]
    have h := h₁ (-L) ⟨le_rfl, by linarith⟩ 0 (by simpa using hτ.le)
    rw [hcurl.curlGerm_of_two_le_abs z₀ dL (x := -L) (by rw [le_abs]; right; linarith) 0] at h
    rw [show s₀ - ℓ * L = s₀ + ℓ * -L by ring, h, add_zero]
  have hend₂ : core c₁ a₁ k₀ (s₀ + ℓ * L) = ψ !₂[L, 0, z₀] := by
    rw [core_eq_sumElim]
    have h := h₁ L ⟨by linarith, le_rfl⟩ 0 (by simpa using hτ.le)
    rw [hcurl.curlGerm_of_two_le_abs z₀ dL (x := L) (by rw [le_abs]; left; linarith) 0] at h
    rw [h, add_zero]
  obtain ⟨w₀, hw₀, htube⟩ := exists_pos_forall_thinBand_freeBox hE o hW hψ hg₁ hgood hτ hR hH'
    hex hend₁ hend₂ hfree hgap
  refine ⟨min w₁ (min w₀ τ), lt_min hw₁ (lt_min hw₀ hτ), fun w hw hww σ T T' hT hT' => ?_⟩
  have hww₁ : w ≤ w₁ := hww.trans (min_le_left _ _)
  have hww₀ : w ≤ w₀ := hww.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwτ : w ≤ τ := hww.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hp, hv, hiso, hoth⟩ := htube w hw hww₀
  obtain ⟨hη4, h6E, h6W, gI, gII, gIII, Φ, hgI, hgII, hgIII, hNE, hNW, hlegs, hI0, hII0, hII1,
    hflatE, hboxE, hgapE, hsubE, hflatW, hboxW, hgapW, hsubW, hΦm, hΦc, hΦ₁, hΦ₂, hfin⟩ :=
    hpass w hw hww₁
  -- the strand
  have hwt : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ τ := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    have h1 : |t| ≤ 1 := abs_le.2 ht
    nlinarith [abs_nonneg t]
  have hrib : ∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c₁ a₁ k₀ (s₀ + ℓ * x, w * t) =
        ψ !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t] :=
    fun x hx t ht => h₁ x hx (w * t) (hwt t ht)
  -- the diffeomorphisms
  obtain ⟨ΞI, hΞIs, hΞI, hΞIK, hΞIf⟩ := hψ.exists_diffeomorph_family_xShear hgI
  obtain ⟨ΞII, hΞIIs, hΞII, hΞIIK, hΞIIf⟩ := hψ.exists_diffeomorph_family_xShear hgII
  obtain ⟨ΞIII, hΞIIIs, hΞIII, hΞIIIK, hΞIIIf⟩ := hψ.exists_diffeomorph_family_xShear hgIII
  obtain ⟨ΞE, -, hΞE, hΞEK, -⟩ := hψ.exists_diffeomorph_family_xShear hNE
  obtain ⟨ΞW, -, hΞW, hΞWK, -⟩ := hψ.exists_diffeomorph_family_xShear hNW
  have hout : ∀ {x : S × ℝ} (K : Set (EuclideanSpace ℝ (Fin 3))), x ∉ range ψ → x ∉ ψ '' K :=
    fun K hx hx' => hx (image_subset_range ψ K hx')
  have hΞI0 : ∀ x, ΞI 0 x = x := by
    intro x
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [hΞI, show (fun q => gI (0, q)) = fun q => q 0 from funext hI0, xShear_proj_zero]
      rfl
    · exact hΞIK 0 x (hout _ hx)
  have hcompE : ∀ x, ΞE 0 (ΞI 1 x) = ΞII 0 x := by
    intro x
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [hΞI, hΞE, hΞII, show (fun q => gII (0, q)) = _ from funext hII0]
      rfl
    · rw [hΞIK 1 x (hout _ hx), hΞEK 0 x (hout _ hx), hΞIIK 0 x (hout _ hx)]
  have hcompW : ∀ x, ΞW 0 (ΞIII 0 x) = ΞII 1 x := by
    intro x
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [hΞIII, hΞW, hΞII, show (fun q => gII (1, q)) = _ from funext hII1]
      rfl
    · rw [hΞIIIK 0 x (hout _ hx), hΞWK 0 x (hout _ hx), hΞIIK 1 x (hout _ hx)]
  -- the points over the wall, in the chart
  have hwall : ∀ q : EuclideanSpace ℝ (Fin 3), (ψ q).1 ∈ W ↔ q 0 = 0 := by
    intro q
    rw [hψ.isFibreChart.proj q, hψ.symm_mem_wall_iff]
    simp
  -- the points of the thin bands off the window are fixed by the shears
  have hoffs : ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      (¬∃ x ∈ Icc (-L) L, SameParam k k₀ p.1 (s₀ + ℓ * x)) →
      Sum.elim (thinBand w c₁) (thinBand w a₁) k p ∉ ψ '' shearBox R z₀ H' :=
    fun k p hp1 hp2 hn hmem => by
      obtain ⟨x, hx, hs⟩ := hiso k p hp1 hp2 hmem
      exact hn ⟨x, Ioo_subset_Icc_self hx, hs⟩
  -- the three wall isotopies
  have hswi : ∀ g ∈ ({gI, gII, gIII} : Set (ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)),
      IsXShearFamily g (shearBox R z₀ H') →
      ∀ Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × S × ℝ => Ξ z.1 z.2) →
      (∀ v q, Ξ v (ψ q) = ψ (xShear (fun q => g (v, q)) q)) →
      (∀ v x, x ∉ ψ '' shearBox R z₀ H' → Ξ v x = x) →
      (∀ v x, x.1 ∈ I.boundary S → Ξ v x = x) →
      ∀ {T T' : StatedSurfaceTangle I S},
      T.1 = (bandSystemSet (fun i q => Ξ 0 (thinBand w c₁ i q))
          (fun j q => Ξ 0 (thinBand w a₁ j q)),
        bandEnds (fun j q => Ξ 0 (thinBand w a₁ j q)) σ) →
      T'.1 = (bandSystemSet (fun i q => Ξ 1 (thinBand w c₁ i q))
          (fun j q => Ξ 1 (thinBand w a₁ j q)),
        bandEnds (fun j q => Ξ 1 (thinBand w a₁ j q)) σ) →
      StatedTangle.IsWallIsotopic W T T' := by
    intro g hg hgK Ξ hΞs hΞ hΞK hfix T T' h0 h1
    obtain ⟨hz, hzero, hsep⟩ := hlegs g hg
    refine isWallIsotopic_xShear_thinBand hW hψ hw hp hv hℓ (x₁ := -L) (x₂ := L) (z₀ := z₀)
      (Xs := fun x => dL + X (x - dL)) (Ys := fun x => Y (x - dL)) (Zs := fun x => Z (x - dL))
      hrib hgK Ξ hΞs hΞ hΞK hfix hiso hz hzero hsep ?_ σ h0 h1
    intro v _ x _ _ k p hp1 hp2 hn hpW hcomp
    have h := hoth k p hp1 hp2 hn hpW hcomp
    have hZx := hZ (x - dL)
    have h3 := abs_add_le ((Sum.elim (thinBand w c₁) (thinBand w a₁) k p).2 - (z₀ + Z (x - dL)))
      (Z (x - dL))
    rw [show (Sum.elim (thinBand w c₁) (thinBand w a₁) k p).2 - (z₀ + Z (x - dL)) + Z (x - dL) =
      (Sum.elim (thinBand w c₁) (thinBand w a₁) k p).2 - z₀ by ring] at h3
    linarith
  -- the two cup moves
  have hcup : ∀ (sT xa : ℝ) (g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (v₀ : ℝ)
      (Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)),
      (∀ v q, Ξ v (ψ q) = ψ (xShear (fun q => g (v, q)) q)) →
      (∀ v x, x ∉ ψ '' shearBox R z₀ H' → Ξ v x = x) →
      (∀ v x, x.1 ∈ I.boundary S → Ξ v x = x) →
      ∀ ΞN : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      (∀ q, ΞN (ψ q) = ψ (xShear (needleProfile xa
        (fun y => deriv Z sT * (y - Y sT) / (2 * w * deriv Y sT)) (fun _ => 1)
        fun z => heightCut ((z - (z₀ + Z sT)) / (4 * w))) q)) →
      (∀ x, x ∉ range ψ → ΞN x = x) →
      xa ≠ 0 → deriv Y sT ≠ 0 → 0 < deriv Z sT → 6 * w ≤ deriv Z sT * rf →
      -2 < sT - ρ → sT + ρ < 2 →
      (∀ s, |s - sT| ≤ ρ →
        Y s = Y sT + deriv Y sT * (s - sT) ∧ Z s = Z sT + deriv Z sT * (s - sT)) →
      (∀ x, |x - (dL + sT)| ≤ rf → ∀ t ∈ Icc (-1 : ℝ) 1,
        g (v₀, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) = xa) →
      (∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
        |g (v₀, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t])| ≤ 3 * |xa| →
        |Y (x - dL) - Y sT| ≤ 6 * w * |deriv Y sT| / deriv Z sT → |x - (dL + sT)| < rf) →
      (∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
        g (v₀, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) = 0 →
        4 * w < |z₀ + Z (x - dL) + w * t - (z₀ + Z sT)|) →
      (∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 3 * |xa| →
        |q 1 - Y sT| ≤ 6 * w * |deriv Y sT| / deriv Z sT → |q 2 - (z₀ + Z sT)| ≤ 12 * w →
        q ∈ shearBox R z₀ H') →
      ∀ {T T' : StatedSurfaceTangle I S},
      T.1 = (bandSystemSet (fun i q => Ξ v₀ (thinBand w c₁ i q))
          (fun j q => Ξ v₀ (thinBand w a₁ j q)),
        bandEnds (fun j q => Ξ v₀ (thinBand w a₁ j q)) σ) →
      T'.1 = (bandSystemSet (fun i q => ΞN (Ξ v₀ (thinBand w c₁ i q)))
          (fun j q => ΞN (Ξ v₀ (thinBand w a₁ j q))),
        bandEnds (fun j q => ΞN (Ξ v₀ (thinBand w a₁ j q))) σ) →
      StatedTangle.IsWallCupMove o W T T' := by
    intro sT xa g v₀ Ξ hΞ hΞK hΞf ΞN hΞN hΞNr hxa hvy hmz h6 hz₁ hz₂ haff hflat hbox hgapc
      hsub T T' h0 h1
    have hgerm : IsTangleGerm I (I.boundary S) (fun i q => Ξ v₀ (c₁ i q))
        (fun j q => Ξ v₀ (a₁ j q)) := hg₁.comp_diffeomorph (Ξ v₀) (hΞf v₀)
    -- the points of the sheared thin bands
    have hpt : ∀ k (p : ℝ × ℝ),
        Sum.elim (thinBand w fun i q => Ξ v₀ (c₁ i q)) (thinBand w fun j q => Ξ v₀ (a₁ j q)) k p =
          Ξ v₀ (Sum.elim (thinBand w c₁) (thinBand w a₁) k p) := by
      intro k p
      cases k <;> rfl
    have hstr : ∀ k (p : ℝ × ℝ), ∀ x ∈ Icc (-L) L, p.2 ∈ Icc (-1 : ℝ) 1 →
        SameParam k k₀ p.1 (s₀ + ℓ * x) →
        Ξ v₀ (Sum.elim (thinBand w c₁) (thinBand w a₁) k p) =
          ψ !₂[g (v₀, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * p.2]),
            Y (x - dL), z₀ + Z (x - dL) + w * p.2] := by
      rintro k ⟨s, t⟩ x hx hp2 hsame
      rw [elim_thinBand_apply, hsame.sumElim_eq hg₁, hrib x hx t hp2, hΞ]
      rfl
    have hxL : ∀ x, |x - (dL + sT)| ≤ rf → x ∈ Icc (-L) L := by
      intro x hx
      rw [abs_le] at hx
      constructor <;> linarith [hx.1, hx.2]
    refine isWallCupMove_needle_thinBand hψ hgerm hw (k₀ := k₀) (s₀ := s₀) (ℓ := ℓ)
      (xc := dL + sT) (r := rf) (xa := xa) (yc := Y sT) (zc := z₀ + Z sT) (vy := deriv Y sT)
      (mz := deriv Z sT) hℓ hxa hvy hmz h6 ?_ ?_ ?_ ?_ ΞN hΞN hΞNr σ h0 h1
    · refine (Icc_subset_Icc ?_ ?_).trans hwin
      · have := mul_le_mul_of_nonneg_left (show -L ≤ dL + sT - rf by linarith) hℓ.le
        linarith
      · have := mul_le_mul_of_nonneg_left (show dL + sT + rf ≤ L by linarith) hℓ.le
        linarith
    · intro x hx t ht
      have hsum : Sum.elim (fun i q => Ξ v₀ (c₁ i q)) (fun j q => Ξ v₀ (a₁ j q)) k₀
          (s₀ + ℓ * x, w * t) = Ξ v₀ (Sum.elim c₁ a₁ k₀ (s₀ + ℓ * x, w * t)) := by
        cases k₀ <;> rfl
      obtain ⟨hY, hZ'⟩ := haff (x - dL) (by
        rw [show x - dL - sT = x - (dL + sT) by ring]
        linarith)
      have e1 : Y (x - dL) = Y sT + deriv Y sT * (x - (dL + sT)) := by rw [hY]; ring
      have e2 : z₀ + Z (x - dL) + w * t = z₀ + Z sT + deriv Z sT * (x - (dL + sT)) + w * t := by
        rw [hZ']; ring
      rw [hsum, hrib x (hxL x hx) t ht, hΞ]
      show ψ !₂[g (v₀, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]), Y (x - dL),
        z₀ + Z (x - dL) + w * t] = _
      rw [hflat x hx t ht, e1, e2]
    · intro k p hp1 hp2 hmem
      rw [hpt] at hmem
      by_cases hs : ∃ x ∈ Icc (-L) L, SameParam k k₀ p.1 (s₀ + ℓ * x)
      · obtain ⟨x, hx, hsame⟩ := hs
        refine ⟨x, ?_, hsame⟩
        rw [hstr k p x hx hp2 hsame] at hmem
        obtain ⟨q, hq, hqe⟩ := hmem
        have hq' := hψ.isFibreChart.injective hqe
        subst hq'
        exact hbox x hx p.2 hp2 hq.1 hq.2.1
      · have hnot := hoffs k p hp1 hp2 hs
        rw [hΞK v₀ _ hnot] at hmem
        obtain ⟨q, hq, hqe⟩ := hmem
        exact absurd ⟨q, hsub q hq.1 hq.2.1 hq.2.2, hqe⟩ hnot
    · intro k p hp1 hp2 hpW hcomp
      rw [hpt] at hpW hcomp ⊢
      by_cases hs : ∃ x ∈ Icc (-L) L, SameParam k k₀ p.1 (s₀ + ℓ * x)
      · obtain ⟨x, hx, hsame⟩ := hs
        rw [hstr k p x hx hp2 hsame] at hpW ⊢
        rw [hwall] at hpW
        rw [hψ.height]
        exact hgapc x hx p.2 hp2 hpW
      · have hnot := hoffs k p hp1 hp2 hs
        rw [hΞK v₀ _ hnot] at hpW hcomp ⊢
        have h := hoth k p hp1 hp2 hs hpW hcomp
        have hZx := hZ sT
        have h3 := abs_add_le ((Sum.elim (thinBand w c₁) (thinBand w a₁) k p).2 - (z₀ + Z sT))
          (Z sT)
        rw [show (Sum.elim (thinBand w c₁) (thinBand w a₁) k p).2 - (z₀ + Z sT) + Z sT =
          (Sum.elim (thinBand w c₁) (thinBand w a₁) k p).2 - z₀ by ring] at h3
        linarith
  -- the last shear takes the thin bands of the first germ onto those of the second
  have hℓL : 0 < ℓ * L := mul_pos hℓ hL0
  have hrep := image_bandSystemSet_thinBand_of_window_reparam hg₁ hg₂ (k₀ := k₀)
    (s₁ := s₀ - ℓ * L) (s₂ := s₀ + ℓ * L) (w := w) (by linarith) hwin hoff
    (φ := fun s => s₀ + ℓ * Φ ((s - s₀) / ℓ))
    (continuous_const.add (continuous_const.mul
      (hΦc.comp ((continuous_id.sub continuous_const).div_const ℓ)))).continuousOn
    (by
      show s₀ + ℓ * Φ ((s₀ - ℓ * L - s₀) / ℓ) = s₀ - ℓ * L
      rw [show (s₀ - ℓ * L - s₀) / ℓ = -L by rw [div_eq_iff hℓ.ne']; ring, hΦ₁]
      ring)
    (by
      show s₀ + ℓ * Φ ((s₀ + ℓ * L - s₀) / ℓ) = s₀ + ℓ * L
      rw [show (s₀ + ℓ * L - s₀) / ℓ = L by rw [div_eq_iff hℓ.ne']; ring, hΦ₂])
    (fun a _ b _ hab => by
      show s₀ + ℓ * Φ ((a - s₀) / ℓ) < s₀ + ℓ * Φ ((b - s₀) / ℓ)
      have h := hΦm (div_lt_div_of_pos_right (sub_lt_sub_right hab s₀) hℓ)
      have := mul_lt_mul_of_pos_left h hℓ
      linarith)
    (ΞIII 1)
    (by
      intro s hs t ht
      obtain ⟨x, rfl⟩ : ∃ x, s = s₀ + ℓ * x :=
        ⟨(s - s₀) / ℓ, by rw [mul_div_cancel₀ _ hℓ.ne']; ring⟩
      have hx : x ∈ Icc (-L) L := by
        constructor
        · have := hs.1
          by_contra hcon
          have := mul_lt_mul_of_pos_left (not_le.1 hcon) hℓ
          linarith
        · have := hs.2
          by_contra hcon
          have := mul_lt_mul_of_pos_left (not_le.1 hcon) hℓ
          linarith
      have hΦx : Φ x ∈ Icc (-L) L :=
        ⟨hΦ₁ ▸ hΦm.monotone hx.1, hΦ₂ ▸ hΦm.monotone hx.2⟩
      show ΞIII 1 (Sum.elim c₁ a₁ k₀ (s₀ + ℓ * x, w * t)) =
        Sum.elim c₂ a₂ k₀ (s₀ + ℓ * Φ ((s₀ + ℓ * x - s₀) / ℓ), w * t)
      rw [show (s₀ + ℓ * x - s₀) / ℓ = x by rw [div_eq_iff hℓ.ne']; ring,
        h₁ x hx (w * t) (hwt t ht), hΞIII, hfin x hx t ht]
      exact (h₂ (Φ x) hΦx (w * t) (hwt t ht)).symm)
    (by
      intro k s hs hn t ht
      have hmem :
          Sum.elim (thinBand w c₁) (thinBand w a₁) k (s, t) ∉ ψ '' shearBox R z₀ H' := by
        refine hoffs k (s, t) hs ht fun ⟨x, hx, hsame⟩ => hn ⟨s₀ + ℓ * x, ⟨?_, ?_⟩, hsame⟩
        · have := mul_le_mul_of_nonneg_left hx.1 hℓ.le
          linarith
        · have := mul_le_mul_of_nonneg_left hx.2 hℓ.le
          linarith
      rw [elim_thinBand_apply] at hmem
      exact hΞIIIK 1 _ hmem)
    σ
  have hlast : T'.1 = (bandSystemSet (fun i q => ΞIII 1 (thinBand w c₁ i q))
        (fun j q => ΞIII 1 (thinBand w a₁ j q)),
      bandEnds (fun j q => ΞIII 1 (thinBand w a₁ j q)) σ) := by
    have hb : bandSystemSet (fun i q => ΞIII 1 (thinBand w c₁ i q))
        (fun j q => ΞIII 1 (thinBand w a₁ j q)) =
        ΞIII 1 '' bandSystemSet (thinBand w c₁) (thinBand w a₁) :=
      TangleStack.bandSystemSet_comp (ΞIII 1) _ _
    have he : bandEnds (fun j q => ΞIII 1 (thinBand w a₁ j q)) σ = bandEnds (thinBand w a₁) σ :=
      bandEnds_comp_of_eq (ΞIII 1) (thinBand w a₁) σ fun j t ht s hs =>
        hΞIIIf 1 _ (hp.2.1 j t ht s hs).1
    rw [hT', hb, he, hrep.1, hrep.2]
  -- the chain
  have hpΘ : ∀ Θ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      (∀ x : S × ℝ, x.1 ∈ I.boundary S → Θ x = x) →
      IsTangleParam I (I.boundary S) (fun i q => Θ (thinBand w c₁ i q))
        fun j q => Θ (thinBand w a₁ j q) := fun Θ hΘ => hp.comp_diffeomorph Θ hΘ
  have hsI : StatedTangle.IsWallIsotopic W T
      (StatedTangle.ofParam (hpΘ (ΞI 1) (hΞIf 1)) σ) :=
    hswi gI (by simp) hgI ΞI hΞIs hΞI hΞIK hΞIf (by simp only [hΞI0]; exact hT) rfl
  have hsII : StatedTangle.IsWallIsotopic W (StatedTangle.ofParam (hpΘ (ΞII 0) (hΞIIf 0)) σ)
      (StatedTangle.ofParam (hpΘ (ΞII 1) (hΞIIf 1)) σ) :=
    hswi gII (by simp) hgII ΞII hΞIIs hΞII hΞIIK hΞIIf rfl rfl
  have hsIII : StatedTangle.IsWallIsotopic W (StatedTangle.ofParam (hpΘ (ΞIII 0) (hΞIIIf 0)) σ)
      T' :=
    hswi gIII (by simp) hgIII ΞIII hΞIIIs hΞIII hΞIIIK hΞIIIf rfl hlast
  have hcE : StatedTangle.IsWallCupMove o W (StatedTangle.ofParam (hpΘ (ΞI 1) (hΞIf 1)) σ)
      (StatedTangle.ofParam (hpΘ (ΞII 0) (hΞIIf 0)) σ) :=
    hcup sE (-δf) gI 1 ΞI hΞI hΞIK hΞIf (ΞE 0) (hΞE 0) (fun x hx => hΞEK 0 x (hout _ hx))
      (neg_ne_zero.2 hδf.ne') hcurl.deriv_snd_ne.1 hcurl.deriv_height_pos.1 h6E.le
      hcurl.zones.1 (by linarith [hcurl.zones.2.1, hcurl.zones.2.2, hcurl.radius_pos])
      hcurl.affine_fst hflatE hboxE hgapE hsubE rfl (by simp only [hcompE]; rfl)
  have hcW : StatedTangle.IsWallCupMove o W (StatedTangle.ofParam (hpΘ (ΞIII 0) (hΞIIIf 0)) σ)
      (StatedTangle.ofParam (hpΘ (ΞII 1) (hΞIIf 1)) σ) :=
    hcup sW δf gIII 0 ΞIII hΞIII hΞIIIK hΞIIIf (ΞW 0) (hΞW 0) (fun x hx => hΞWK 0 x (hout _ hx))
      hδf.ne' hcurl.deriv_snd_ne.2 hcurl.deriv_height_pos.2 h6W.le
      (by linarith [hcurl.zones.1, hcurl.zones.2.1, hcurl.radius_pos]) hcurl.zones.2.2
      hcurl.affine_snd hflatW hboxW hgapW hsubW rfl (by simp only [hcompW]; rfl)
  exact (wallEquiv_of_isWallIsotopic o hsI).trans
    ((wallEquiv_of_isWallCupMove hsI.isWallTransverse_right hsII.isWallTransverse_left hcE).trans
      ((wallEquiv_of_isWallIsotopic o hsII).trans
        ((wallEquiv_of_isWallCupMove hsIII.isWallTransverse_left hsII.isWallTransverse_right
          hcW).symm.trans (wallEquiv_of_isWallIsotopic o hsIII))))

end Skein.KRel
