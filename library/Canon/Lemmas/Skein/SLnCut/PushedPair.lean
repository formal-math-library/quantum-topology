import Canon.Lemmas.Skein.SLnCut.ExchangePath
import Canon.Lemmas.Skein.SLnCut.SweepEnd

/-!
# A level pushed onto the wall

If the framing at all crossings of a level is upward, then the push of a good parameter of this
level gives a transverse drawing, and the sum at the parameter is the sum over the lifts of the
pushed web.  Pushes commute with raising crossings.

## Main definitions

* `Skein.SLnCut.IsUprightLevel`: upward framing at the crossings of a level.

## Main results

* `Skein.SLnCut.IsStraightWindow.isUprightLevel_raise`: raising keeps upward framings.
* `Skein.SLnCut.IsSweepWindow.exists_pushedWeb`: the pushed web and its sum.
* `Skein.SLnCut.IsSweepWindow.moved_raisedPair`: pushes of raised crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n nC nE : ℕ}
  {ψ : Coords → S × ℝ} {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {L : Set Coords}

/-- At the points `ψ x`, `x ∈ L`, the web has upward framing. -/
def IsUprightLevel (ψ : Coords → S × ℝ) (L : Set Coords)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  ∀ κ, ∀ t ∈ strandTimes κ, ∀ x ∈ L, (strandCurve c e κ t).proj = ψ x →
    ∃ r : ℝ, 0 < r ∧
      strandCurve c e κ t = coordFrame ψ x (r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The strands of a moved web are the moved strands. -/
theorem strandCurve_moved (f : S × ℝ → S × ℝ) (κ : Fin nC ⊕ Fin nE) (t : ℝ) :
    strandCurve (moved f c) (moved f e) κ t =
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (strandCurve c e κ t) := by
  cases κ <;> rfl

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {χ : Coords → ℝ} {U : Set Coords}
  {Kc : Set (S × ℝ)} {w ε : ℝ}

/-- Straight crossings have upward framing. -/
theorem IsLevelWeb.isUprightLevel [T2Space S] (hψ : IsWallChart o A ch ψ)
    (h : IsLevelWeb n ψ U Kc w L c e)
    (hs : ∀ r ∈ L, ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ), (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧
      (strandCurve c e κ t).proj = ψ r ∧ IsStraightCrossing ψ (strandCurve c e κ) t) :
    IsUprightLevel ψ L c e := by
  intro κ t ht x hx hκx
  have hlev : ∀ q ∈ L, q 0 + w = 0 := fun q hq => by
    rw [← h.levelPoints_eq] at hq
    exact hq.2.2
  obtain ⟨κ', t', ht', hκ', hsc⟩ := hs x hx
  obtain ⟨ρ, N, k, -, -, hS, -⟩ := hsc.exists_isStraightWindow h.isWebParam hκ' hψ ht' isOpen_univ
    (mem_univ _)
  obtain ⟨rfl, hlt⟩ := hS.window.only κ t ht (hκx ▸ hS.mem)
  have h0 : strandOffset κ t' t = 0 := hS.eq_zero_of_mem hψ.isFibreChart.injective (hlev x hx)
    hlev hlt ⟨x, hx, by rw [IsStrandWindow.curve_eq_add_offset h.isWebParam]; exact hκx.symm⟩
  refine ⟨1, one_pos, ?_⟩
  rw [← IsStrandWindow.curve_eq_add_offset h.isWebParam (t₀ := t') (t := t), h0,
    hS.straight 0 (by simpa using hS.pos), zero_mul, zero_smul, add_zero, one_smul]

variable {κ : Fin nC ⊕ Fin nE} {t₀ ρ : ℝ} {N : Set (S × ℝ)} {r : Coords} {k lam : ℝ} {g : ℝ → ℝ}

/-- **Raising keeps upward framings.** -/
theorem IsStraightWindow.isUprightLevel_raise (hS : IsStraightWindow ψ c e κ t₀ ρ N r k)
    (hw : IsSweepWindow o A ch ψ χ U Kc) (hlam : 0 < lam) (hlamρ : 3 * lam / |k| < ρ)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1) (hgpos : ∀ z, 0 < deriv g z)
    (hN : ∀ x v : ℝ, |x| ≤ 3 * lam → |v| ≤ 1 →
      ψ (r + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        g v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ N)
    (h : IsLevelWeb n ψ U Kc w L c e) (hr : r ∈ L) (hu : IsUprightLevel ψ L c e) {τ : ℝ}
    (hτ : |τ| ≤ 1) :
    IsUprightLevel ψ (insert (r + g τ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L \ {r}))
      (spliceCircles c κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ))
      (spliceEdges e κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ)) := by
  have hF := hw.isWallChart.isFibreChart
  have hlev : ∀ q ∈ L, q 0 + w = 0 := fun q hq => by
    rw [← h.levelPoints_eq] at hq
    exact hq.2.2
  have hG := hS.isStrandPatch_raise hw hlam hlamρ hg hg0 hg1 hgpos hN hτ
  intro κ' t ht x hx hκx
  have hxw : x 0 + w = 0 := by
    rcases hx with rfl | ⟨hx, -⟩
    · simpa using hlev r hr
    · exact hlev x hx
  rcases hG.splice_cases hS.window h.isWebParam κ' t with ⟨a, rfl, ha, -, heq⟩ | ⟨hne, heq⟩
  · rw [show _ = raisedStrand ψ r k lam g τ (t - a) from heq.self_of_nhds] at hκx ⊢
    have hq := hF.injective hκx
    have hs : t - a = 0 := by
      have h1 : x 0 = r 0 + (t - a) * k := by
        simpa using (congrArg (fun v : Coords => v 0) hq).symm
      have h2 : (t - a) * k = 0 := by linarith [hlev r hr]
      exact (mul_eq_zero.1 h2).resolve_right hS.ne_zero
    refine ⟨deriv g τ, hgpos τ, ?_⟩
    rw [← hq, hs]
    simp [raisedStrand, raiseProfile_eq_stageH,
      WallTangle.stageH_of_le (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
  · rw [heq.self_of_nhds] at hκx ⊢
    rcases hx with rfl | ⟨hx, -⟩
    · obtain ⟨rfl, hlt⟩ := hS.window.only κ' t ht (by
        rw [hκx]
        simpa using hN 0 τ (by simpa using (by linarith : (0 : ℝ) ≤ 3 * lam)) hτ)
      exact absurd hlt (not_lt.2 (hne rfl))
    · exact hu κ' t ht x hx hκx

namespace IsSweepWindow

variable [T2Space S] (hw : IsSweepWindow o A ch ψ χ U Kc)
include hw

/-- A push of a raised crossing is a raised crossing at the pushed point. -/
theorem tangentMap_wallPush_raisedStrand (a : ℝ × ℝ) {τ s : ℝ}
    (hU : r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      g (τ * raiseProfile (s * k / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ U) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (wallPush ψ χ a)
        (raisedStrand ψ r k lam g τ s) =
      raisedStrand ψ (r + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (a.2 * r 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) k lam g τ s := by
  rw [raisedStrand, raisedStrand, hw.tangentMap_wallPush_coordFrame a hU]
  congr 1
  · ext i
    fin_cases i <;> simp <;> ring
  · ext i
    fin_cases i <;> simp

/-- A push of a level with upward framings puts upward framings over the wall. -/
theorem exists_eq_of_moved {a : ℝ × ℝ}
    (hiff : ∀ p ∈ Kc, (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0)
    (h : IsLevelWeb n ψ U Kc a.1 L c e) (hu : IsUprightLevel ψ L c e) {κ : Fin nC ⊕ Fin nE}
    {t : ℝ} (ht : t ∈ strandTimes κ)
    (hA : (strandCurve (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) κ t).proj.1 ∈ A) :
    ∃ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (strandCurve (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) κ t).2 (0, r) := by
  rw [strandCurve_moved] at hA ⊢
  have hmem : (strandCurve c e κ t).proj ∈ Sigma.fst '' webFrames c e := by
    rcases κ with i | j
    exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩),
      mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩)]
  obtain ⟨q, hq, hqp, hq0⟩ := (hiff _ (interior_subset (h.subset hmem))).1 hA
  have hqL : q ∈ L := h.levelPoints_eq ▸ ⟨hq, hqp ▸ hmem, hq0⟩
  obtain ⟨r, hr, heq⟩ := hu κ t ht q hqL hqp.symm
  refine ⟨r, hr, ?_⟩
  rw [heq, hw.tangentMap_wallPush_coordFrame a hq]
  rw [show r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      (a.2 * (r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
    ext i
    fin_cases i <;> simp]
  exact coordFrame_single_two hw.isWallChart _ r

end IsSweepWindow

section Web

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {M : Type*} [AddCommMonoid M]
  {f : FramedWeb (𝓡∂ 2) S₀ n → M} {L : Set Coords}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **The pushed web.**  At a good parameter of a level with upward framings the push gives a
transverse drawing, and the sum at the parameter is the sum over the lifts of this web. -/
theorem IsSweepWindow.exists_pushedWeb (hw : IsSweepWindow o A ch ψ χ U Kc) (hj : IsCutMap pr A)
    (hn : 2 ≤ n) (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
    {a : ℝ × ℝ}
    (hd : ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hiff : ∀ p ∈ Kc, (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0)
    (h : IsLevelWeb n ψ U Kc a.1 L c e) (hu : IsUprightLevel ψ L c e)
    (hg : IsSweepGood n A ψ χ Kc {a} c e) {W : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hs : W.states = webStates e s) {m : M} (hm : HasSweepSum pr A ψ χ f a W m) :
    IsWebParam n (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) ∧
      IsTransverseDrawing A (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) ∧
      ∃ W₁ : FramedWeb (𝓡∂ 2) S n,
        W₁.frames = webFrames (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) ∧
        W₁.vertices = webVertices (moved (wallPush ψ χ a) e) ∧
        W₁.states = webStates (moved (wallPush ψ χ a) e) s ∧
        ∑ᶠ V ∈ W₁.lifts pr, f V = m := by
  obtain ⟨Φ, hΦ, hΦb⟩ := hd
  have hp := h.isWebParam
  set c' := moved (wallPush ψ χ a) c with hc'
  set e' := moved (wallPush ψ χ a) e with he'
  have hpm : IsWebParam n c' e' := by
    rw [hc', he', ← hΦ]
    exact hp.tangentMap_diffeomorph Φ hΦb
  obtain ⟨hend, hcirc, hedge, hheights⟩ := hg.2.2 a rfl
  have key : ∀ (v z : EuclideanSpace ℝ (Fin 2) × ℝ) (r : ℝ), 0 < r → z = (0, r) →
      ∃ b r : ℝ, 0 < r ∧ z = b • v + ((0 : EuclideanSpace ℝ (Fin 2)), r) := fun v z r hr hz =>
    ⟨0, r, hr, by rw [hz, zero_smul, zero_add]⟩
  have hT : IsTransverseDrawing A c' e' :=
    ⟨hend, fun i t ht => ⟨hcirc i t ht, by
      obtain ⟨r, hr, heq⟩ := hw.exists_eq_of_moved hiff h hu (κ := .inl i) (mem_univ t) ht
      exact key _ _ r hr heq⟩, fun j t ht htA => ⟨hedge j t ht htA, by
      obtain ⟨r, hr, heq⟩ := hw.exists_eq_of_moved hiff h hu (κ := .inr j) (Ioo_subset_Icc_self ht)
        htA
      exact key _ _ r hr heq⟩, hheights⟩
  have hfr : webFrames c' e' = tangentPairMap (wallPush ψ χ a) '' W.frames := by
    rw [hf, hc', he', ← hΦ]
    exact webFrames_moved hp Φ
  have hvx : webVertices e' = wallPush ψ χ a '' W.vertices := by
    rw [hv, he', ← hΦ]
    exact webVertices_moved Φ
  have hst : webStates e' s = fun k => wallPush ψ χ a '' W.states k := by
    rw [hs, he', ← hΦ]
    exact webStates_moved Φ s
  have hran : ∀ p ∈ Sigma.fst '' webFrames c' e', p.1 ∈ A → p ∈ range ψ := by
    intro p hp' hA
    rw [hfr] at hp'
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp'
    exact hw.wallPush_mem_range a (interior_subset (h.subset ⟨x, hf ▸ hx, rfl⟩)) hA
  let W₁ : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, c', e', s, hpm, rfl, rfl, rfl⟩
  obtain ⟨K, β, h0⟩ := exists_isTurning_zero hw.isWallChart hj.isClosed_wall hpm hT hran
  obtain ⟨W₂, -, hW₂⟩ := IsTurning.exists_turned hw.isWallChart (W := W₁) h0
  refine ⟨hpm, hT, W₁, rfl, rfl, rfl, ?_⟩
  rw [← hm (W₁ := W₁) hfr hvx (congrFun hst) h0 hW₂]
  exact finsum_lifts_eq_of_isTurned_zero hw.isWallChart hj hn hfun hpm rfl rfl rfl hT hran h0 hW₂

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- A push commutes with splices. -/
theorem strandCurve_moved_splice {f : S × ℝ → S × ℝ} {κ : Fin nC ⊕ Fin nE} {t₀ R : ℝ}
    {G G' : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hG : ∀ s, |s| < R →
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (G s) = G' s) :
    moved f (spliceCircles c κ t₀ R G) = spliceCircles (moved f c) κ t₀ R G' ∧
      moved f (spliceEdges e κ t₀ R G) = spliceEdges (moved f e) κ t₀ R G' := by
  constructor <;> funext i t
  · simp only [moved, spliceCircles]
    split_ifs with h
    · simp only [spliceCurve]
      split_ifs with h'
      exacts [hG _ h', rfl]
    · rfl
  · simp only [moved, spliceEdges]
    split_ifs with h
    · simp only [spliceCurve]
      split_ifs with h'
      exacts [hG _ h', rfl]
    · rfl

variable {κ κ' : Fin nC ⊕ Fin nE} {t t' : ℝ} {p q : Coords} {k k' lam : ℝ} {g : ℝ → ℝ} {σ : ℝ}

/-- **The push of a raised pair is the raised pair of the pushed web** at the pushed points. -/
theorem IsSweepWindow.moved_raisedPair (hw : IsSweepWindow o A ch ψ χ U Kc) (a : ℝ × ℝ)
    (hp : ∀ s, |s| < 3 * lam / |k| → p + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      g (-σ * raiseProfile (s * k / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ U)
    (hq : ∀ s, |s| < 3 * lam / |k'| → q + (s * k') • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      g (σ * raiseProfile (s * k' / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ U) :
    moved (wallPush ψ χ a) (raisedPairCircles ψ c κ κ' t t' p q k k' lam g σ) =
        raisedPairCircles ψ (moved (wallPush ψ χ a) c) κ κ' t t'
          (p + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (a.2 * p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
          (q + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (a.2 * q 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) k k' lam g σ ∧
      moved (wallPush ψ χ a) (raisedPairEdges ψ e κ κ' t t' p q k k' lam g σ) =
        raisedPairEdges ψ (moved (wallPush ψ χ a) e) κ κ' t t'
          (p + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (a.2 * p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
          (q + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (a.2 * q 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) k k' lam g σ := by
  constructor
  · unfold raisedPairCircles
    rw [(strandCurve_moved_splice (e := e) fun s hs =>
      hw.tangentMap_wallPush_raisedStrand a (hq s hs)).1,
      (strandCurve_moved_splice (e := e) fun s hs =>
      hw.tangentMap_wallPush_raisedStrand a (hp s hs)).1]
  · unfold raisedPairEdges
    rw [(strandCurve_moved_splice (c := c) fun s hs =>
      hw.tangentMap_wallPush_raisedStrand a (hq s hs)).2,
      (strandCurve_moved_splice (c := c) fun s hs =>
      hw.tangentMap_wallPush_raisedStrand a (hp s hs)).2]

end Web

end Skein.SLnCut
