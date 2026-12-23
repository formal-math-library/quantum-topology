import Canon.Lemmas.Skein.SLnCut.ExchangeSum
import Canon.Lemmas.Skein.SLnCut.SweepTheorem

/-!
# Exchanges of heights keep the sums over lifts

When two crossings of a level pass each other in height, the web is made straight at the level,
the two crossings are raised and lowered, and the level is pushed onto the wall.  The two sides
then differ by an exchange of heights of two strands at the cut, which keeps the sum over lifts.

## Main results

* `Skein.SLnCut.IsStraightWindow.moved_wallPush`: pushes of straight windows.
* `Skein.SLnCut.IsSweepWindow.exists_isExchangeInvariant`: exchanges keep the sums over lifts.
* `Surface.IsEdgeGluing.exists_isExchangeInvariant`: in the form used for the cut theorem.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle Relation

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WallTangle

section Window

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {nC nE : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {A : Set S} {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE}
  {t ρ k : ℝ} {N : Set (S × ℝ)} {r : Coords}

/-- **A push of a straight window** is a straight window at the pushed crossing. -/
theorem IsStraightWindow.moved_wallPush (hS : IsStraightWindow ψ c e κ t ρ N r k)
    (hw : IsSweepWindow o A ch ψ χ U Kc) {a : ℝ × ℝ}
    {Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΦ : ⇑Φ = wallPush ψ χ a) (hΦb : ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hU : ∀ s, |s| < ρ → r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ U) :
    IsStraightWindow ψ (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) κ t ρ (Φ '' N)
      (r + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (a.2 * r 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) k where
  window := by
    refine ⟨hS.window.lt_half, hS.window.inside, ?_, fun κ' u hu hmem => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
      have h1 : Φ x = x := Φ.injective (hΦb _ hb)
      rw [h1] at hb
      exact Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
        (hS.window.interior x hx) hb
    · obtain ⟨x, hx, hxu⟩ := hmem
      refine hS.window.only κ' u hu ?_
      rw [strandCurve_moved] at hxu
      rwa [← Φ.injective (hxu.trans (congrFun hΦ _).symm)]
  mem := ⟨ψ r, hS.mem, (congrFun hΦ _).trans
    (hw.wallPush_apply a (by simpa using hU 0 (by simpa using hS.pos)))⟩
  pos := hS.pos
  ne_zero := hS.ne_zero
  straight s hs := by
    rw [strandCurve_moved, hS.straight s hs, hw.tangentMap_wallPush_coordFrame a (hU s hs)]
    congr 1
    · ext i
      fin_cases i <;> simp
      ring
    · ext i
      fin_cases i <;> simp

end Window

section Web

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S₀] [T2Space S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- Two straight crossings of one height of a level exchange their heights without changing the
sum. -/
theorem IsSweepWindow.exists_forall_eq_of_straight (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hj : IsWallCut o₀ o pr A) (hn : 2 ≤ n)
    (htwist : IsTwistInvariant (n := n) pr A ψ (StatedSLnSkein.mk o₀ R v)) {w ε η₀ : ℝ}
    (hη₀ : 0 < η₀)
    (hd : ∀ η : ℝ, |η| < η₀ → ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ (w, ε + η) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hiff : ∀ η : ℝ, |η| < η₀ → ∀ z ∈ Kc,
      (wallPush ψ χ (w, ε + η) z).1 ∈ A ↔ ∃ x ∈ U, ψ x = z ∧ x 0 + w = 0)
    {L : Set Coords} (h : IsLevelWeb n ψ U Kc w L c e) (hfin : L.Finite)
    (hs : ∀ r ∈ L, ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ), (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧
      (strandCurve c e κ t).proj = ψ r ∧ IsStraightCrossing ψ (strandCurve c e κ) t)
    {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n} (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hst : W.states = webStates e s) {p q : Coords}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p 1 < q 1) (heq : levelHeight ε p = levelHeight ε q)
    (honly : ∀ r ∈ L, ∀ r' ∈ L, r ≠ r' → levelHeight ε r = levelHeight ε r' →
      (r = p ∧ r' = q) ∨ (r = q ∧ r' = p)) :
    ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : StatedSLnSkein n o₀ R v⦄,
      HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ R v) (w, ε - η) W m →
      HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ R v) (w, ε + η) W m' → m = m' := by
  have hc := hj.isCutMap
  have hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' →
      StatedSLnSkein.mk o₀ R v V = StatedSLnSkein.mk o₀ R v V' :=
    fun V V' hV => StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hV)
  have hF := hw.isWallChart.isFibreChart
  have hne : p ≠ q := fun h => hpq.ne (by rw [h])
  obtain ⟨κ, κ', t, t', ρ, ρ', k, k', N, N', hS, hS', hNo, hNo', hdis, hNK, hNK', ht, ht', hseg,
    hseg'⟩ := hw.exists_exchangeWindows h hs hp hq hne
  obtain ⟨B₁, hB₁, hpair⟩ := hw.exists_raisedPair hc hn hfun htwist hη₀ hd hiff h hfin hf hv hst
    hp hq hpq heq honly hS hS' hNo hNo' hdis hNK hNK' ht ht'
  -- the pushed web
  have hd0 := hd 0 (by simpa using hη₀)
  have hiff0 := hiff 0 (by simpa using hη₀)
  rw [add_zero] at hd0 hiff0
  obtain ⟨Φ, hΦ, hΦb⟩ := hd0
  set push : Coords → Coords := fun x => x + (w • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (ε * x 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) with hpush
  have hlev : ∀ x ∈ L, x ∈ U ∧ x 0 + w = 0 := fun x hx => by
    rw [← h.levelPoints_eq] at hx
    exact ⟨hx.1, hx.2.2⟩
  have hpush0 : ∀ x ∈ L, push x 0 = 0 := fun x hx => by simpa [push] using (hlev x hx).2
  have hpush1 : ∀ x, push x 1 = x 1 := fun x => by simp [push]
  have hpush2 : ∀ x, push x 2 = levelHeight ε x := fun x => by simp [push, levelHeight]
  have hP : IsExchangePosition n A ψ (moved (wallPush ψ χ (w, ε)) c)
      (moved (wallPush ψ χ (w, ε)) e) κ κ' t t' ρ ρ' (Φ '' N) (Φ '' N') (push p) (push q) k k'
      (push '' L) :=
    { isWebParam := by rw [← hΦ]; exact h.isWebParam.tangentMap_diffeomorph Φ hΦb
      fst := hS.moved_wallPush hw hΦ hΦb hseg
      snd := hS'.moved_wallPush hw hΦ hΦb hseg'
      isOpen := ⟨Φ.toHomeomorph.isOpenMap _ hNo, Φ.toHomeomorph.isOpenMap _ hNo'⟩
      disjoint := (disjoint_image_iff Φ.injective).2 hdis
      fst_zero := hpush0 p hp
      snd_zero := hpush0 q hq
      lt := by simpa [hpush1] using hpq
      height_eq := by simpa [hpush2] using heq
      finite := hfin.image _
      fst_mem := mem_image_of_mem _ hp
      snd_mem := mem_image_of_mem _ hq
      overWall := fun κ₁ u hu hA => by
        rw [strandCurve_moved] at hA ⊢
        have hmem : (strandCurve c e κ₁ u).proj ∈ Sigma.fst '' webFrames c e := by
          rcases κ₁ with i | j
          exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, u, rfl⟩),
            mem_fst_webFrames_iff.2 (.inr ⟨j, u, hu, rfl⟩)]
        obtain ⟨x, hxU, hxz, hx0⟩ := (hiff0 _ (interior_subset (h.subset hmem))).1 hA
        refine ⟨push x, mem_image_of_mem _ (h.levelPoints_eq ▸ ⟨hxU, hxz ▸ hmem, hx0⟩), ?_⟩
        show wallPush ψ χ (w, ε) (strandCurve c e κ₁ u).proj = ψ (push x)
        rw [← hxz, hw.wallPush_apply (w, ε) hxU]
      others := by
        rintro _ ⟨x, hx, rfl⟩ hxp hxq hh
        rw [hpush2, hpush2] at hh
        rcases honly x hx p hp (fun h => hxp (by rw [h])) hh with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hxp rfl, hxq rfl] }
  obtain ⟨B₂, hB₂, hsum⟩ := hP.finsum_lifts_eq hj (by omega) hw.isWallChart v
  have hB : 0 < min B₁ B₂ := lt_min hB₁ hB₂
  have hC₁ : min B₁ B₂ / 2 ∈ Ioo 0 B₁ :=
    ⟨half_pos hB, (half_lt_self hB).trans_le (min_le_left _ _)⟩
  have hC₂ : min B₁ B₂ / 2 ∈ Ioo 0 B₂ :=
    ⟨half_pos hB, (half_lt_self hB).trans_le (min_le_right _ _)⟩
  set C := min B₁ B₂ / 2
  obtain ⟨⟨hR, hN⟩, ⟨hR', hN'⟩, η, hη, hside⟩ := hpair C hC₁ C hC₁
  refine ⟨η, hη, fun m m' hm hm' => ?_⟩
  have hlam : 0 < C := hC₁.1
  have hg : ContDiff ℝ ∞ (heightShift C) := contDiff_heightShift
  have hg0 : heightShift C 0 = 0 := heightShift_zero
  have hg1 : deriv (heightShift C) 0 = 1 := deriv_heightShift_zero hlam.ne'
  have hgpos := deriv_heightShift_pos hlam.ne'
  have hu₀ : IsUprightLevel ψ L c e := h.isUprightLevel hw.isWallChart hs
  -- the raised segments stay in the window
  have hinU : ∀ {r : Coords} {k : ℝ} {N : Set (S × ℝ)}, k ≠ 0 → N ⊆ ψ '' U ∩ interior Kc →
      (∀ x v : ℝ, |x| ≤ 3 * C → |v| ≤ 1 →
        ψ (r + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          heightShift C v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ N) →
      ∀ τ : ℝ, |τ| ≤ 1 → ∀ s, |s| < 3 * C / |k| →
        r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          heightShift C (τ * raiseProfile (s * k / C)) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ U := by
    intro r k N hk hsub hmem τ hτ s hs
    refine hF.injective.mem_set_image.1 (hsub (hmem _ _ ?_ ?_)).1
    · rw [abs_mul]
      exact ((lt_div_iff₀ (abs_pos.2 hk)).1 hs).le
    · rw [abs_mul, abs_of_nonneg (raiseProfile_nonneg _)]
      exact mul_le_one₀ hτ (raiseProfile_nonneg _) (raiseProfile_le_one _)
  -- the two sides
  have key : ∀ b : Bool, ∃ W₁ : FramedWeb (𝓡∂ 2) S n,
      (IsWebParam n
          (raisedPairCircles ψ (moved (wallPush ψ χ (w, ε)) c) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1))
          (raisedPairEdges ψ (moved (wallPush ψ χ (w, ε)) e) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1)) ∧
        IsCrossingDrawing A
          (raisedPairCircles ψ (moved (wallPush ψ χ (w, ε)) c) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1))
          (raisedPairEdges ψ (moved (wallPush ψ χ (w, ε)) e) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1)) ∧
        W₁.frames = webFrames
          (raisedPairCircles ψ (moved (wallPush ψ χ (w, ε)) c) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1))
          (raisedPairEdges ψ (moved (wallPush ψ χ (w, ε)) e) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1)) ∧
        W₁.vertices = webVertices
          (raisedPairEdges ψ (moved (wallPush ψ χ (w, ε)) e) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1)) ∧
        W₁.states = webStates
          (raisedPairEdges ψ (moved (wallPush ψ χ (w, ε)) e) κ κ' t t' (push p) (push q) k k' C
            (heightShift C) (bif b then 1 else -1)) s) ∧
      ∑ᶠ V ∈ W₁.lifts pr, StatedSLnSkein.mk o₀ R v V = bif b then m' else m := by
    intro b
    set σ : ℝ := bif b then 1 else -1 with hσdef
    have hσ : |σ| = 1 := by cases b <;> simp [σ]
    have hσ' : |-σ| ≤ 1 := by rw [abs_neg, hσ]
    have hmσ : HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ R v) (w, ε + σ * η) W
        (bif b then m' else m) := by
      cases b
      · simpa [σ, sub_eq_add_neg] using hm
      · simpa [σ] using hm'
    obtain ⟨W₂, hf₂, hv₂, hs₂, -, hgood, hm₂⟩ := hside σ hσ
    have hu₁ := hS.isUprightLevel_raise hw hlam hR hg hg0 hg1 hgpos hN h hp hu₀ hσ'
    have h₁ := hS.isLevelWeb_raise hw hlam hR hg hg0 hg1 hgpos hN h ht hp hNK hσ'
    have hS₁ := hS.splice hw hlam hR hg hg0 hg1 hgpos hN h ht hp hσ' hS' hq hne.symm hdis
    have hq₁ : q ∈ insert (p + heightShift C (-σ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (L \ {p}) := mem_insert_of_mem _ ⟨hq, hne.symm⟩
    have hu₂ := hS₁.isUprightLevel_raise hw hlam hR' hg hg0 hg1 hgpos hN' h₁ hq₁ hu₁ hσ.le
    have h₂ := hS₁.isLevelWeb_raise hw hlam hR' hg hg0 hg1 hgpos hN' h₁ ht' hq₁ hNK' hσ.le
    obtain ⟨hpm, hT, W₁, hf₁, hv₁, hs₁, hsum₁⟩ := hw.exists_pushedWeb hc hn hfun (a := (w, ε))
      ⟨Φ, hΦ, hΦb⟩ hiff0 h₂ hu₂ hgood hf₂ hv₂ hs₂ (hm₂ _ hmσ)
    obtain ⟨e₁, e₂⟩ := hw.moved_raisedPair (c := c) (e := e) (κ := κ) (κ' := κ') (t := t)
      (t' := t') (g := heightShift C) (σ := σ) (w, ε)
      (fun s hs => hinU hS.ne_zero hNK hN _ hσ' s hs)
      (fun s hs => hinU hS'.ne_zero hNK' hN' _ hσ.le s hs)
    simp only [raisedPairCircles, raisedPairEdges] at e₁ e₂ ⊢
    rw [e₁, e₂] at hpm hT hf₁
    rw [e₂] at hv₁ hs₁
    exact ⟨W₁, ⟨hpm, hT.isCrossingDrawing, hf₁, hv₁, hs₁⟩, hsum₁⟩
  choose W₁ hW₁ hm₁ using key
  have := hsum C hC₂ C hC₂ W₁ s hW₁
  rw [hm₁ true, hm₁ false] at this
  exact this.symm

/-- **Exchanges of heights keep the sums over lifts** for small parameters. -/
theorem IsSweepWindow.exists_isExchangeInvariant (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hj : IsWallCut o₀ o pr A) (hn : 2 ≤ n)
    (htwist : IsTwistInvariant (n := n) pr A ψ (StatedSLnSkein.mk o₀ R v)) :
    ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      IsExchangeInvariant (n := n) pr A ψ χ U (StatedSLnSkein.mk o₀ R v) Kc T := by
  have hc := hj.isCutMap
  have hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' →
      StatedSLnSkein.mk o₀ R v V = StatedSLnSkein.mk o₀ R v V' :=
    fun V V' hV => StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hV)
  obtain ⟨r₀, hr₀, hfam⟩ := hw.exists_pos_forall_diffeomorph_family
  refine ⟨Metric.ball 0 r₀ ∩ {a | ∀ z ∈ Kc, (wallPush ψ χ a z).1 ∈ A ↔
    ∃ x ∈ U, ψ x = z ∧ x 0 + a.1 = 0},
    inter_mem (Metric.ball_mem_nhds _ hr₀) hw.eventually_fst_mem_iff, ?_⟩
  intro nC nE c e W hpW hf hv hK w ε η₀ hη₀ hT hgood p q hp hq hne heq honly
  have hd : ∀ η : ℝ, |η| < η₀ →
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ (w, ε + η) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x := by
    intro η hη
    obtain ⟨φ, -, hφ, hb⟩ := hfam _ (mem_ball_zero_iff.1 (hT η hη).1)
    exact ⟨φ 1, funext fun x => by rw [hφ, Real.smoothTransition.one, one_smul], hb 1⟩
  have hiff : ∀ η : ℝ, |η| < η₀ → ∀ z ∈ Kc,
      (wallPush ψ χ (w, ε + η) z).1 ∈ A ↔ ∃ x ∈ U, ψ x = z ∧ x 0 + w = 0 :=
    fun η hη => (hT η hη).2
  -- a parametrisation with states, and its level
  obtain ⟨nC', nE', c', e', s, hp', hf', hv', hs'⟩ := W.exists_param
  have hg' : ∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(w, ε + η)} c' e' :=
    fun η h0 hη => isSweepGood_congr hc (hd η hη) (hgood η h0 hη) hp' (hf'.symm.trans hf)
      (hv'.symm.trans hv)
  set L := levelPoints ψ U W.frames w with hLdef
  have hL : levelPoints ψ U (webFrames c' e') w = L := by rw [hLdef, hf']
  have hhalf : |η₀ / 2| < η₀ := by rw [abs_of_pos (half_pos hη₀)]; exact half_lt_self hη₀
  have hg₀ := hg' _ (half_pos hη₀).ne' hhalf
  have hfin : L.Finite :=
    hL ▸ hw.finite_levelPoints_of_isSweepGood (hd _ hhalf) (hiff _ hhalf) hg₀
  have h : IsLevelWeb n ψ U Kc w L c' e' := ⟨hp', hg₀.2.1,
    hw.notMem_sweepEvents_of_isSweepGood (hd _ hhalf) (hiff _ hhalf) hg₀, hL⟩
  set T₁ : Set (ℝ × ℝ) := {a | ∃ η : ℝ, η ≠ 0 ∧ |η| < η₀ ∧ a = (w, ε + η)}
  obtain ⟨c₂, e₂, hchain, h₂, hstr⟩ := hw.exists_straightCrossings h hfin (T := T₁) <| by
    rintro _ ⟨η, h0, hη, rfl⟩
    refine ⟨rfl, ?_, hiff η hη⟩
    rw [← hL]
    exact hw.injOn_levelHeight (hiff η hη) (hg' η h0 hη)
  obtain ⟨W', -, hf₂, hv₂, hs₂, hsum⟩ := hw.exists_hasSweepSum_of_chain hc hn hfun htwist
    (T := T₁) (by rintro _ ⟨η, -, hη, rfl⟩; exact hd η hη) hp' hf' hv' hs' hchain
  obtain ⟨η, hη, hmain⟩ : ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : StatedSLnSkein n o₀ R v⦄,
      HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ R v) (w, ε - η) W' m →
      HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ R v) (w, ε + η) W' m' → m = m' := by
    rcases lt_trichotomy (p 1) (q 1) with hlt | h1 | hlt
    · exact hw.exists_forall_eq_of_straight hj hn htwist hη₀ hd hiff h₂ hfin hstr hf₂ hv₂ hs₂
        hp hq hlt heq honly
    · refine absurd ?_ hne
      have h0 : p 0 = q 0 := by linarith [hp.2.2, hq.2.2]
      have h2 : p 2 = q 2 := by simpa [levelHeight, h1] using heq
      ext i
      fin_cases i <;> assumption
    · exact hw.exists_forall_eq_of_straight hj hn htwist hη₀ hd hiff h₂ hfin hstr hf₂ hv₂ hs₂
        hq hp hlt heq.symm fun r hr r' hr' hrr hh => (honly r hr r' hr' hrr hh).symm
  refine ⟨η, hη, fun m m' hm hm' => hmain (hsum _ ⟨-η, neg_ne_zero.2 hη.1.ne', ?_, by
    rw [sub_eq_add_neg]⟩ m hm) (hsum _ ⟨η, hη.1.ne', ?_, rfl⟩ m' hm')⟩
  · rw [abs_neg, abs_of_pos hη.1]
    exact hη.2
  · rw [abs_of_pos hη.1]
    exact hη.2

end Web

end Skein.SLnCut

namespace Surface.IsEdgeGluing

open Skein Skein.SLnCut Skein.Fibred

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S} {n : ℕ}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}

/-- **Exchanges keep the sums over lifts** at the seam of a gluing, in every window. -/
theorem exists_isExchangeInvariant (h : Surface.IsEdgeGluing o₀ o a b pr) (hn : 2 ≤ n)
    {R : Type*} [CommRing R] (v : Rˣ) (hw : IsSweepWindow o (pr '' a) ch ψ χ U Kc) :
    ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      IsExchangeInvariant (n := n) pr (pr '' a) ψ χ U (StatedSLnSkein.mk o₀ R v) Kc T := by
  have := h.t2Space
  have := h.t2Space_source
  exact hw.exists_isExchangeInvariant ⟨h.isCutMap, h.isWallCurve, h.2.2.2.2.1⟩ hn
    (isTwistInvariant_mk h.isCutMap h.2.2.2.2.1 hn hw.isWallChart v)

end Surface.IsEdgeGluing
