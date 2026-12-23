import Canon.Lemmas.Skein.SLnCut.RaisedStrand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The two sides of an exchange of heights

Two straight crossings `p`, `q` of a level have one height `h + ε y`.  For a small change of `ε`
the higher one is raised and the lower one is lowered by a bounded change of heights, and then
the parameter slides back to `ε`.  So the sums at the two nearby parameters are the sums at
`(w, ε)` of two webs which differ by the heights of the two crossings.

## Main definitions

* `Skein.SLnCut.heightShift C`: a bounded odd change of heights with slope `1` at `0`.
* `Skein.SLnCut.raisedPairCircles`, `Skein.SLnCut.raisedPairEdges`: two crossings raised.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_exchangeWindows`: disjoint windows of two crossings.
* `Skein.SLnCut.IsSweepWindow.exists_raisedPair`: the two webs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Bundle Relation

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- The change of heights `z ↦ C arctan (z / C)`. -/
def heightShift (C z : ℝ) : ℝ :=
  C * Real.arctan (z / C)

variable {C : ℝ}

/-- The change of heights fixes height `0`. -/
theorem heightShift_zero : heightShift C 0 = 0 := by
  simp [heightShift]

/-- The change of heights is odd. -/
theorem heightShift_neg (z : ℝ) : heightShift C (-z) = -heightShift C z := by
  simp [heightShift, neg_div, Real.arctan_neg]

/-- The change of heights is smooth. -/
theorem contDiff_heightShift : ContDiff ℝ ∞ (heightShift C) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const C))

/-- The derivative of the change of heights. -/
theorem deriv_heightShift (hC : C ≠ 0) (z : ℝ) :
    deriv (heightShift C) z = 1 / (1 + (z / C) ^ 2) := by
  have h : HasDerivAt (heightShift C) (C * (1 / (1 + (z / C) ^ 2) * (1 / C))) z :=
    (((hasDerivAt_id' z).div_const C).arctan).const_mul C
  rw [h.deriv]
  field_simp

/-- The change of heights has positive derivative. -/
theorem deriv_heightShift_pos (hC : C ≠ 0) (z : ℝ) : 0 < deriv (heightShift C) z := by
  rw [deriv_heightShift hC]
  positivity

/-- The change of heights has slope `1` at `0`. -/
theorem deriv_heightShift_zero (hC : C ≠ 0) : deriv (heightShift C) 0 = 1 := by
  simp [deriv_heightShift hC]

/-- The change of heights is bounded by `C π / 2`. -/
theorem abs_heightShift_lt (hC : 0 < C) (z : ℝ) : |heightShift C z| < C * (π / 2) := by
  rw [heightShift, abs_mul, abs_of_pos hC]
  exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨(Real.arctan_mem_Ioo _).1, (Real.arctan_mem_Ioo _).2⟩) hC

/-- For positive bound the change of heights increases strictly. -/
theorem strictMono_heightShift (hC : 0 < C) : StrictMono (heightShift C) := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono (div_lt_div_of_pos_right h hC)) hC

/-- Non-negative heights have non-negative changed height. -/
theorem heightShift_nonneg (hC : 0 < C) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ heightShift C z :=
  heightShift_zero (C := C) ▸ (strictMono_heightShift hC).monotone hz

/-- With a unit `σ` the shift commutes with multiplication by `σ`. -/
theorem heightShift_mul_unit {σ : ℝ} (hσ : |σ| = 1) (z : ℝ) :
    heightShift C (σ * z) = σ * heightShift C z := by
  rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
  · simp
  · simp [heightShift_neg]

/-- The height of a point moved up by `v`. -/
theorem levelHeight_add_single (ε δ v : ℝ) (r : Coords) :
    levelHeight (ε + δ) (r + v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      levelHeight ε r + δ * r 1 + v := by
  simp [levelHeight]
  ring

/-- Two crossings of one height moved apart, the others being far from them in height, have all
heights different. -/
theorem injOn_levelHeight_pair {L : Set Coords} {p q : Coords} {ε δ a b G Y : ℝ}
    (hpq : p ≠ q) (heq : levelHeight ε p = levelHeight ε q)
    (hgap : ∀ r ∈ L, ∀ r' ∈ L, r ≠ r' → ¬(r = p ∧ r' = q) → ¬(r = q ∧ r' = p) →
      G ≤ |levelHeight ε r - levelHeight ε r'|)
    (hY : ∀ r ∈ L, |r 1| ≤ Y) (hp : p ∈ L) (hq : q ∈ L) (hG : 0 < G) (hδ : |δ| * Y ≤ G / 8)
    (ha : |a| ≤ G / 8) (hb : |b| ≤ G / 8) (hne : δ * (q 1 - p 1) + b - a ≠ 0) :
    InjOn (levelHeight (ε + δ)) (insert (q + b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (insert (p + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L \ {p}) \ {q})) := by
  classical
  set v : Coords → ℝ := fun r => if r = q then b else if r = p then a else 0
  have key : ∀ x ∈ insert (q + b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (insert (p + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L \ {p}) \ {q}),
      ∃ r ∈ L, x = r + v r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    rintro x (rfl | ⟨rfl | ⟨hx, hxp⟩, hxq⟩)
    · exact ⟨q, hq, by simp [v]⟩
    · exact ⟨p, hp, by simp [v, hpq]⟩
    · exact ⟨x, hx, by simp [v, show x ≠ q from hxq, show x ≠ p from hxp]⟩
  intro x hx x' hx' hxx
  obtain ⟨r, hr, rfl⟩ := key x hx
  obtain ⟨r', hr', rfl⟩ := key x' hx'
  rw [levelHeight_add_single, levelHeight_add_single] at hxx
  suffices r = r' by rw [this]
  by_contra hrr
  have hv : ∀ z, |v z| ≤ G / 8 := fun z => by
    simp only [v]
    split_ifs
    exacts [hb, ha, by simp; linarith]
  by_cases h1 : r = p ∧ r' = q
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [v, hrr, if_false, if_true] at hxx
    exact hne (by linarith)
  by_cases h2 : r = q ∧ r' = p
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [v, Ne.symm hrr, if_false, if_true] at hxx
    exact hne (by linarith)
  have h3 := hgap r hr r' hr' hrr h1 h2
  have h4 : ∀ z ∈ L, |δ * z 1| ≤ G / 8 := fun z hz => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hY z hz) (abs_nonneg δ)).trans hδ
  have h5 := h4 r hr
  have h6 := h4 r' hr'
  have h7 := hv r
  have h8 := hv r'
  rw [abs_le] at h5 h6 h7 h8
  rcases abs_cases (levelHeight ε r - levelHeight ε r') with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n nC nE : ℕ}

/-- The circles with two straight crossings raised, `p` by `-σ` and `q` by `σ`. -/
def raisedPairCircles (ψ : Coords → S × ℝ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (κ κ' : Fin nC ⊕ Fin nE) (t t' : ℝ) (p q : Coords) (k k' lam : ℝ) (g : ℝ → ℝ) (σ : ℝ) :
    Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  spliceCircles (spliceCircles c κ t (3 * lam / |k|) (raisedStrand ψ p k lam g (-σ)))
    κ' t' (3 * lam / |k'|) (raisedStrand ψ q k' lam g σ)

/-- The edges with two straight crossings raised, `p` by `-σ` and `q` by `σ`. -/
def raisedPairEdges (ψ : Coords → S × ℝ)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (κ κ' : Fin nC ⊕ Fin nE) (t t' : ℝ) (p q : Coords) (k k' lam : ℝ) (g : ℝ → ℝ) (σ : ℝ) :
    Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  spliceEdges (spliceEdges e κ t (3 * lam / |k|) (raisedStrand ψ p k lam g (-σ)))
    κ' t' (3 * lam / |k'|) (raisedStrand ψ q k' lam g σ)

section Web

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {M : Type*} [AddCommMonoid M]
  {f : FramedWeb (𝓡∂ 2) S₀ n → M} {w ε η₀ : ℝ} {L : Set Coords} {p q : Coords}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  (hw : IsSweepWindow o A ch ψ χ U Kc)
include hw

omit [T2Space S₀] [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- **Disjoint windows** of two straight crossings, in the window. -/
theorem IsSweepWindow.exists_exchangeWindows (h : IsLevelWeb n ψ U Kc w L c e)
    (hs : ∀ r ∈ L, ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ), (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧
      (strandCurve c e κ t).proj = ψ r ∧ IsStraightCrossing ψ (strandCurve c e κ) t)
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    ∃ (κ κ' : Fin nC ⊕ Fin nE) (t t' ρ ρ' k k' : ℝ) (N N' : Set (S × ℝ)),
      IsStraightWindow ψ c e κ t ρ N p k ∧ IsStraightWindow ψ c e κ' t' ρ' N' q k' ∧
      IsOpen N ∧ IsOpen N' ∧ Disjoint N N' ∧ N ⊆ ψ '' U ∩ interior Kc ∧
      N' ⊆ ψ '' U ∩ interior Kc ∧
      (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧ (∀ j, κ' = Sum.inr j → t' ∈ Ioo (0 : ℝ) 1) ∧
      (∀ s, |s| < ρ → p + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ U) ∧
      ∀ s, |s| < ρ' → q + (s * k') • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ U := by
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨O, O', hO, hO', hpO, hqO, hdis⟩ := t2_separation (hF.injective.ne hpq)
  have hbase : IsOpen (ψ '' U ∩ interior Kc) := hw.isOpen_image.inter isOpen_interior
  have hmem : ∀ r ∈ L, ψ r ∈ ψ '' U ∩ interior Kc := fun r hr => by
    rw [← h.levelPoints_eq] at hr
    exact ⟨mem_image_of_mem ψ hr.1, h.subset hr.2.1⟩
  obtain ⟨κ, t, ht, hκ, hsc⟩ := hs p hp
  obtain ⟨κ', t', ht', hκ', hsc'⟩ := hs q hq
  obtain ⟨ρ, N, k, hN, hNO, hS, hseg⟩ :=
      hsc.exists_isStraightWindow h.isWebParam hκ hw.isWallChart ht
    (hO.inter hbase) ⟨hpO, hmem p hp⟩
  obtain ⟨ρ', N', k', hN', hNO', hS', hseg'⟩ := hsc'.exists_isStraightWindow h.isWebParam hκ'
    hw.isWallChart ht' (hO'.inter hbase) ⟨hqO, hmem q hq⟩
  exact ⟨κ, κ', t, t', ρ, ρ', k, k', N, N', hS, hS', hN, hN',
    (hdis.mono inter_subset_left inter_subset_left).mono hNO hNO',
    hNO.trans inter_subset_right, hNO'.trans inter_subset_right, ht, ht',
    fun s hs => (hF.injective.mem_set_image).1 (hseg s hs).2.1,
    fun s hs => (hF.injective.mem_set_image).1 (hseg' s hs).2.1⟩

variable (hj : IsCutMap pr A) (hn : 2 ≤ n)
  (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
  (htwist : IsTwistInvariant pr A ψ f)
include hj hn hfun htwist

/-- **The webs on the two sides of an exchange.**  Two straight crossings of one height are
raised and lowered by small shifts; near `ε` on the side `σ` the sum of the web is the sum at
`(w, ε)` of the web with `q` raised by `σ` and `p` by `-σ`. -/
theorem IsSweepWindow.exists_raisedPair (hη₀ : 0 < η₀)
    (hd : ∀ η : ℝ, |η| < η₀ → ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ (w, ε + η) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hiff : ∀ η : ℝ, |η| < η₀ → ∀ z ∈ Kc,
      (wallPush ψ χ (w, ε + η) z).1 ∈ A ↔ ∃ x ∈ U, ψ x = z ∧ x 0 + w = 0)
    (h : IsLevelWeb n ψ U Kc w L c e) (hfin : L.Finite) {W : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hs : W.states = webStates e s) (hp : p ∈ L) (hq : q ∈ L) (hpq : p 1 < q 1)
    (heq : levelHeight ε p = levelHeight ε q)
    (honly : ∀ r ∈ L, ∀ r' ∈ L, r ≠ r' → levelHeight ε r = levelHeight ε r' →
      (r = p ∧ r' = q) ∨ (r = q ∧ r' = p))
    {κ κ' : Fin nC ⊕ Fin nE} {t t' ρ ρ' k k' : ℝ} {N N' : Set (S × ℝ)}
    (hS : IsStraightWindow ψ c e κ t ρ N p k) (hS' : IsStraightWindow ψ c e κ' t' ρ' N' q k')
    (hNo : IsOpen N) (hNo' : IsOpen N') (hdis : Disjoint N N')
    (hNK : N ⊆ ψ '' U ∩ interior Kc) (hNK' : N' ⊆ ψ '' U ∩ interior Kc)
    (ht : ∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1)
    (ht' : ∀ j, κ' = Sum.inr j → t' ∈ Ioo (0 : ℝ) 1) :
    ∃ B > 0, ∀ C ∈ Ioo 0 B, ∀ lam ∈ Ioo 0 B,
      (3 * lam / |k| < ρ ∧ ∀ x v : ℝ, |x| ≤ 3 * lam → |v| ≤ 1 →
        ψ (p + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          heightShift C v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ N) ∧
      (3 * lam / |k'| < ρ' ∧ ∀ x v : ℝ, |x| ≤ 3 * lam → |v| ≤ 1 →
        ψ (q + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          heightShift C v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ N') ∧
      ∃ η ∈ Ioo 0 η₀, ∀ σ : ℝ, |σ| = 1 →
      ∃ W₂ : FramedWeb (𝓡∂ 2) S n,
        W₂.frames = webFrames (raisedPairCircles ψ c κ κ' t t' p q k k' lam (heightShift C) σ)
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) σ) ∧
        W₂.vertices = webVertices (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) σ) ∧
        W₂.states =
          webStates (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) σ) s ∧
        IsLevelWeb n ψ U Kc w
          (insert (q + (σ * heightShift C 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
            (insert (p + (-σ * heightShift C 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
              (L \ {p}) \ {q}))
          (raisedPairCircles ψ c κ κ' t t' p q k k' lam (heightShift C) σ)
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) σ) ∧
        IsSweepGood n A ψ χ Kc {(w, ε)}
          (raisedPairCircles ψ c κ κ' t t' p q k k' lam (heightShift C) σ)
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) σ) ∧
        ∀ m : M, HasSweepSum pr A ψ χ f (w, ε + σ * η) W m →
          HasSweepSum pr A ψ χ f (w, ε) W₂ m := by
  have hF := hw.isWallChart.isFibreChart
  have hne : p ≠ q := fun h => hpq.ne (by rw [h])
  -- the gap, the size of the level and the size of the windows
  set D : Set ℝ := (fun z : Coords × Coords => levelHeight ε z.1 - levelHeight ε z.2) ''
    {z ∈ L ×ˢ L | z.1 ≠ z.2 ∧ ¬(z.1 = p ∧ z.2 = q) ∧ ¬(z.1 = q ∧ z.2 = p)}
  have hD : D.Finite := ((hfin.prod hfin).subset fun z hz => hz.1).image _
  have h0D : (0 : ℝ) ∉ D := by
    rintro ⟨⟨r, r'⟩, ⟨⟨hr, hr'⟩, hrr, h1, h2⟩, h0⟩
    exact (honly r hr r' hr' hrr (sub_eq_zero.1 h0)).elim h1 h2
  obtain ⟨G, hG, hball⟩ := Metric.mem_nhds_iff.1 (hD.isClosed.isOpen_compl.mem_nhds h0D)
  have hgap : ∀ r ∈ L, ∀ r' ∈ L, r ≠ r' → ¬(r = p ∧ r' = q) → ¬(r = q ∧ r' = p) →
      G ≤ |levelHeight ε r - levelHeight ε r'| := fun r hr r' hr' hrr h1 h2 => le_of_not_gt
    fun hlt => hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hlt)
      ⟨(r, r'), ⟨⟨hr, hr'⟩, hrr, h1, h2⟩, rfl⟩
  obtain ⟨Y, hY⟩ := (hfin.image fun r : Coords => |r 1|).bddAbove
  replace hY : ∀ r ∈ L, |r 1| ≤ Y := fun r hr => hY (mem_image_of_mem _ hr)
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY p hp)
  have hnhd : ∀ {r : Coords} {O : Set (S × ℝ)}, IsOpen O → ψ r ∈ O → ∃ ζ > 0, ∀ x v : ℝ,
      |x| ≤ ζ → |v| ≤ ζ → ψ (r + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ O := fun {r O} hO hr => by
    have hc : Continuous fun z : ℝ × ℝ => ψ (r + z.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        z.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
            hF.contMDiff.continuous.comp (by fun_prop)
    obtain ⟨ζ, hζ, hsub⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa using hr) : O ∈ 𝓝 _) (x := (0, 0)))
    refine ⟨ζ / 2, half_pos hζ, fun x v hx hv => hsub (a := ((x, v) : ℝ × ℝ)) ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ζ, hζ, hNζ⟩ := hnhd hNo hS.mem
  obtain ⟨ζ', hζ', hNζ'⟩ := hnhd hNo' hS'.mem
  set B := min (min (ζ / 3) (ζ' / 3)) (min (G / 24) (min (ρ * |k| / 3) (ρ' * |k'| / 3)))
  have hB : 0 < B := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (div_pos (mul_pos hS.pos (abs_pos.2 hS.ne_zero)) three_pos)
      (div_pos (mul_pos hS'.pos (abs_pos.2 hS'.ne_zero)) three_pos)))
  refine ⟨B, hB, fun C hC lam hlam => ?_⟩
  simp only [B, mem_Ioo, lt_min_iff] at hC hlam
  obtain ⟨hC0, ⟨hCζ, hCζ'⟩, hCG, -, -⟩ := hC
  obtain ⟨hlam0, ⟨hlζ, hlζ'⟩, -, hlρ, hlρ'⟩ := hlam
  set g := heightShift C with hg
  have hπ : C * (π / 2) ≤ 2 * C := by nlinarith [Real.pi_le_four]
  have hgb : ∀ z, |g z| ≤ 2 * C := fun z => (abs_heightShift_lt hC0 z).le.trans hπ
  have hN : ∀ x v : ℝ, |x| ≤ 3 * lam → |v| ≤ 1 →
      ψ (p + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        g v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ N := fun x v hx _ =>
    hNζ x _ (by linarith) ((hgb v).trans (by linarith))
  have hN' : ∀ x v : ℝ, |x| ≤ 3 * lam → |v| ≤ 1 →
      ψ (q + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        g v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ N' := fun x v hx _ =>
    hNζ' x _ (by linarith) ((hgb v).trans (by linarith))
  have hR : 3 * lam / |k| < ρ := by
    rw [div_lt_iff₀ (abs_pos.2 hS.ne_zero)]
    linarith
  have hR' : 3 * lam / |k'| < ρ' := by
    rw [div_lt_iff₀ (abs_pos.2 hS'.ne_zero)]
    linarith
  obtain ⟨η, hη, hηη, hηY⟩ : ∃ η, 0 < η ∧ η < η₀ ∧ η * Y ≤ G / 8 := by
    refine ⟨min (η₀ / 2) (G / 8 / (Y + 1)), lt_min (half_pos hη₀) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self hη₀), ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hY0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨⟨hR, hN⟩, ⟨hR', hN'⟩, η, ⟨hη, hηη⟩, fun σ hσ => ?_⟩
  have hσ' : |-σ| ≤ 1 := by rw [abs_neg, hσ]
  -- the heights stay different
  have hinj : ∀ u u' η' : ℝ, 0 ≤ u → 0 ≤ u' → 0 ≤ η' → η' ≤ η → 0 < η' + u + u' →
      InjOn (levelHeight (ε + σ * η'))
        (insert (q + g (u' * σ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (insert (p + g (u * -σ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L \ {p}) \ {q})) :=
              by
    intro u u' η' hu hu' hη' hη'η hpos
    refine injOn_levelHeight_pair hne heq hgap hY hp hq hG ?_ ((hgb _).trans (by linarith))
      ((hgb _).trans (by linarith)) ?_
    · rw [abs_mul, hσ, one_mul, abs_of_nonneg hη']
      exact (mul_le_mul_of_nonneg_right hη'η hY0).trans hηY
    · rw [hg, mul_comm u', mul_comm u, heightShift_mul_unit hσ, neg_mul, heightShift_neg,
        heightShift_mul_unit hσ]
      have h1 := heightShift_nonneg hC0 hu
      have h2 := heightShift_nonneg hC0 hu'
      have h3 : 0 < η' * (q 1 - p 1) + heightShift C u' + heightShift C u := by
        rcases hη'.lt_or_eq with h0 | rfl
        · have := mul_pos h0 (sub_pos.2 hpq)
          linarith
        rcases hu.lt_or_eq with h0 | rfl
        · have := heightShift_zero (C := C) ▸ strictMono_heightShift hC0 h0
          linarith
        · have := heightShift_zero (C := C) ▸
            strictMono_heightShift hC0 (show 0 < u' by linarith)
          linarith
      have : σ ≠ 0 := fun h0 => by simp [h0] at hσ
      rw [show σ * η' * (q 1 - p 1) + σ * heightShift C u' - -(σ * heightShift C u) =
        σ * (η' * (q 1 - p 1) + heightShift C u' + heightShift C u) by ring]
      exact mul_ne_zero this h3.ne'
  -- the two steps
  have hin : |σ * η| < η₀ := by rwa [abs_mul, hσ, one_mul, abs_of_pos hη]
  set T : Set (ℝ × ℝ) := {(w, ε + σ * η)}
  have hgz : g 0 = 0 := heightShift_zero
  have hg1 : deriv g 0 = 1 := deriv_heightShift_zero hC0.ne'
  have hgpos := deriv_heightShift_pos hC0.ne'
  have hstep₁ := hS.sweepStep_raise hw hlam0 hR contDiff_heightShift hgz hg1 hgpos hN h ht hp hNK
    (T := T) hσ' fun a ha => by
      rw [mem_singleton_iff.1 ha]
      refine ⟨rfl, hiff _ hin, fun u hu => ?_⟩
      have h1 := hinj u 0 η hu.1 le_rfl hη.le le_rfl (by linarith [hu.1])
      rwa [zero_mul, hgz, zero_smul, add_zero, insert_sdiff_singleton,
        insert_eq_of_mem (mem_insert_of_mem _ (show q ∈ L \ {p} from ⟨hq, hne.symm⟩))] at h1
  have h₁ := hS.isLevelWeb_raise hw hlam0 hR contDiff_heightShift hgz hg1 hgpos hN h ht hp hNK hσ'
  have hS₁ := hS.splice hw hlam0 hR contDiff_heightShift hgz hg1 hgpos hN h ht hp hσ' hS' hq
    hne.symm hdis
  have hq₁ : q ∈ insert (p + g (-σ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L \ {p}) :=
    mem_insert_of_mem _ ⟨hq, hne.symm⟩
  have hstep₂ := hS₁.sweepStep_raise hw hlam0 hR' contDiff_heightShift hgz hg1 hgpos hN' h₁ ht'
    hq₁ hNK' (T := T) hσ.le fun a ha => by
      rw [mem_singleton_iff.1 ha]
      refine ⟨rfl, hiff _ hin, fun u hu => ?_⟩
      have h1 := hinj 1 u η zero_le_one hu.1 hη.le le_rfl (by linarith [hu.1])
      rwa [one_mul] at h1
  have h₂ := hS₁.isLevelWeb_raise hw hlam0 hR' contDiff_heightShift hgz hg1 hgpos hN' h₁ ht'
    hq₁ hNK' hσ.le
  obtain ⟨W₂, hp₂, hf₂, hv₂, hs₂, hsum⟩ := hw.exists_hasSweepSum_of_chain hj hn hfun htwist
    (T := T) (fun a ha => by rw [mem_singleton_iff.1 ha]; exact hd _ hin) h.isWebParam hf hv hs
    ((ReflTransGen.single hstep₁).tail hstep₂)
  -- the parameter slides back
  have hgd : ∀ η' ∈ Icc 0 η, IsSweepGood n A ψ χ Kc {(w, ε + σ * η')}
      (raisedPairCircles ψ c κ κ' t t' p q k k' lam g σ)
      (raisedPairEdges ψ e κ κ' t t' p q k k' lam g σ) := fun η' hη' => by
    have hin' : |σ * η'| < η₀ := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg hη'.1]
      linarith [hη'.2]
    refine h₂.isSweepGood hw (hiff _ hin') ?_
    have h1 := hinj 1 1 η' zero_le_one zero_le_one hη'.1 hη'.2 (by linarith [hη'.1])
    rwa [one_mul, one_mul] at h1
  have hg0 := hgd 0 ⟨le_rfl, hη.le⟩
  rw [mul_zero, add_zero] at hg0
  refine ⟨W₂, hf₂, hv₂, hs₂, ?_, hg0, fun m hm => ?_⟩
  · have e1 : g σ = σ * g 1 := by
      rw [hg, ← heightShift_mul_unit hσ, mul_one]
    have e2 : g (-σ) = -σ * g 1 := by
      rw [hg, heightShift_neg, neg_mul]
      exact congrArg Neg.neg (by rw [← heightShift_mul_unit hσ, mul_one])
    rw [hg] at e1 e2
    have h₂' := h₂
    rw [e1, e2] at h₂'
    exact h₂'
  have hd0 := hd 0 (by simpa using hη₀)
  rw [add_zero] at hd0
  obtain ⟨m', hm', -⟩ := hw.existsUnique_hasSweepSum hj hn hfun htwist hd0 (W := W₂) hp₂ hf₂ hv₂
    hs₂ (hf₂ ▸ h₂.subset.trans interior_subset) (hg0.2.2 _ rfl)
  suffices hmm : m = m' by rwa [hmm]
  refine hw.hasSweepSum_eq_of_family hj hn hfun htwist
    (C := fun _ => raisedPairCircles ψ c κ κ' t t' p q k k' lam g σ)
    (D := fun _ => raisedPairEdges ψ e κ κ' t t' p q k k' lam g σ)
    (fun i => ⟨(contMDiffOn_univ.1 (hp₂.1 i).1.1).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 (hp₂.1 i).1.2.1).comp continuous_snd⟩)
    (fun j => ⟨(hp₂.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2,
      (hp₂.2.1 j).1.2.1.comp continuous_snd.continuousOn fun z hz => hz.2⟩)
    (b := fun u => (w, ε + σ * ((1 - u) * η)))
    (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul
      ((contDiff_const.sub contDiff_id).mul contDiff_const))))
    (fun u hu => hd _ ?_) (fun u hu => hgd _ ⟨mul_nonneg (sub_nonneg.2 hu.2) hη.le,
      mul_le_of_le_one_left hη.le (by linarith [hu.1])⟩)
    (W := W₂) (W' := W₂) (s := s) hf₂ hv₂ hs₂ hf₂ hv₂ hs₂ ?_ (by simpa using hm')
  · rw [abs_mul, hσ, one_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hη.le)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hη.le (by linarith [hu.1])) hηη
  · simpa using hsum _ rfl m hm

end Web

end Skein.SLnCut
