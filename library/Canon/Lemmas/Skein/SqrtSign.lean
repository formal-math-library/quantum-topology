/-
The sign of a framed link for a nowhere vanishing complex function on the ambient manifold.
-/
import Canon.Lemmas.Topology.SqrtSection
import Canon.Lemmas.Skein.AlgebraCharacters
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# The sign of a framed link for a function without zeros

Let `u` be a continuous complex function without zeros on a Hausdorff manifold `M`.  Along a
closed curve of `M` the function `u` either has a continuous square root or not, according to
the parity of the number of times that `u` winds around the origin along the curve.  The *sign*
of a framed link is `(-1) ^ k`, where `k` is the number of its components on which `u` has no
continuous square root.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The sign of a piece and of a framed link -/

/-- The sign of a subset `Y` for the complex function `u`: it is `1` if `u` has a continuous
square root on `Y` and `-1` otherwise. -/
def pieceSign (u : M → ℂ) (Y : Set M) : ℤ := by
  classical exact if HasSqrtOn u Y then 1 else -1

/-- The sign of a piece on which `u` has a continuous square root is `1`. -/
theorem pieceSign_of_hasSqrtOn {u : M → ℂ} {Y : Set M} (h : HasSqrtOn u Y) :
    pieceSign u Y = 1 := by
  classical exact if_pos h

/-- The sign of a piece on which `u` has no continuous square root is `-1`. -/
theorem pieceSign_of_not_hasSqrtOn {u : M → ℂ} {Y : Set M} (h : ¬ HasSqrtOn u Y) :
    pieceSign u Y = -1 := by
  classical exact if_neg h

/-- Pieces on which square roots exist together have the same sign. -/
theorem pieceSign_congr {u : M → ℂ} {Y Z : Set M} (h : HasSqrtOn u Y ↔ HasSqrtOn u Z) :
    pieceSign u Y = pieceSign u Z := by
  classical
  unfold pieceSign
  exact if_congr h rfl rfl

/-- Pieces of two spaces on which square roots of two functions exist together have the same
sign. -/
theorem pieceSign_eq_of_iff {M' : Type*} [TopologicalSpace M'] {u : M → ℂ} {u' : M' → ℂ}
    {Y : Set M} {Z : Set M'} (h : HasSqrtOn u Y ↔ HasSqrtOn u' Z) :
    pieceSign u Y = pieceSign u' Z := by
  classical
  unfold pieceSign
  exact if_congr h rfl rfl

/-- The sign of a piece whose square roots exist exactly when they exist on both or on neither
of two other pieces is the product of the signs of these. -/
theorem pieceSign_eq_mul {u : M → ℂ} {Y Z W : Set M}
    (h : HasSqrtOn u Y ↔ (HasSqrtOn u Z ↔ HasSqrtOn u W)) :
    pieceSign u Y = pieceSign u Z * pieceSign u W := by
  classical
  unfold pieceSign
  by_cases hZ : HasSqrtOn u Z <;> by_cases hW : HasSqrtOn u W <;> simp [h, hZ, hW]

/-- The sign of a framed link `L` for the complex function `u`: the product of the signs of its
bands, that is, `(-1) ^ k` where `k` is the number of components of `L` on which `u` has no
continuous square root. -/
def FramedLink.sqrtSign (u : M → ℂ) (L : FramedLink I M) : ℤ :=
  ∏ i : Fin L.exists_bands.choose, pieceSign u (band L.exists_bands.choose_spec.choose i)

variable [T2Space M] {u : M → ℂ}

/-- **The sign of a framed link is computed on any decomposition** into finitely many pairwise
disjoint connected closed pieces. -/
theorem FramedLink.sqrtSign_eq_prod (L : FramedLink I M) {ι : Type*} [Fintype ι]
    {C : ι → Set M} (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i))
    (hCd : Pairwise (Disjoint on C)) (h : (L : Set M) = ⋃ i, C i) :
    L.sqrtSign u = ∏ i, pieceSign u (C i) := by
  obtain ⟨hb, hL⟩ := L.exists_bands.choose_spec.choose_spec
  have hL' : (L : Set M) = bandSet L.exists_bands.choose_spec.choose := hL
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hC hCcl hCd
    (by rw [← bandSet_eq_iUnion, ← hL', h])
  unfold FramedLink.sqrtSign
  exact Fintype.prod_equiv e _ _ fun i => by rw [he i]

/-- The sign of a framed link is the product of the signs of the bands of any family sweeping it
out. -/
theorem FramedLink.sqrtSign_eq_prod_band (L : FramedLink I M) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) :
    L.sqrtSign u = ∏ i, pieceSign u (band b i) :=
  L.sqrtSign_eq_prod hb.isConnected_band (fun i => (hb.isCompact_band i).isClosed)
    hb.pairwise_disjoint_band (by rw [hL, bandSet_eq_iUnion])

/-- The sign of a framed link made of a family of pieces and one more piece. -/
theorem FramedLink.sqrtSign_eq_of_union (L : FramedLink I M) {ι : Type*} [Fintype ι]
    {C : ι → Set M} {W : Set M} (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i))
    (hCd : Pairwise (Disjoint on C)) (hW : IsConnected W) (hWcl : IsClosed W)
    (hCW : ∀ i, Disjoint (C i) W) (h : (L : Set M) = (⋃ i, C i) ∪ W) :
    L.sqrtSign u = (∏ i, pieceSign u (C i)) * pieceSign u W := by
  classical
  let D : Option ι → Set M := fun o => o.elim W C
  have hD : ∀ o, IsConnected (D o) := fun o => by cases o <;> simp [D, hW, hC]
  have hDcl : ∀ o, IsClosed (D o) := fun o => by cases o <;> simp [D, hWcl, hCcl]
  have hDd : Pairwise (Disjoint on D) := by
    intro o o' hne
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some j => exact (hCW j).symm
    | some i =>
      cases o' with
      | none => exact hCW i
      | some j => exact hCd fun hij => hne (congrArg some hij)
  have hU : (L : Set M) = ⋃ o, D o := by
    rw [h, iUnion_option, union_comm]
    rfl
  rw [L.sqrtSign_eq_prod hD hDcl hDd hU, Fintype.prod_option, mul_comm]
  rfl

/-- The sign of a framed link made of a family of pieces and two more pieces. -/
theorem FramedLink.sqrtSign_eq_of_union_union (L : FramedLink I M) {ι : Type*} [Fintype ι]
    {C : ι → Set M} {W W' : Set M} (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i))
    (hCd : Pairwise (Disjoint on C)) (hW : IsConnected W) (hWcl : IsClosed W)
    (hCW : ∀ i, Disjoint (C i) W) (hW' : IsConnected W') (hW'cl : IsClosed W')
    (hCW' : ∀ i, Disjoint (C i) W') (hWW' : Disjoint W W')
    (h : (L : Set M) = (⋃ i, C i) ∪ W ∪ W') :
    L.sqrtSign u = (∏ i, pieceSign u (C i)) * pieceSign u W * pieceSign u W' := by
  classical
  let D : Option ι → Set M := fun o => o.elim W C
  have hD : ∀ o, IsConnected (D o) := fun o => by cases o <;> simp [D, hW, hC]
  have hDcl : ∀ o, IsClosed (D o) := fun o => by cases o <;> simp [D, hWcl, hCcl]
  have hDd : Pairwise (Disjoint on D) := by
    intro o o' hne
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some j => exact (hCW j).symm
    | some i =>
      cases o' with
      | none => exact hCW i
      | some j => exact hCd fun hij => hne (congrArg some hij)
  have hDW' : ∀ o, Disjoint (D o) W' := fun o => by
    cases o with
    | none => exact hWW'
    | some i => exact hCW' i
  have hU : (L : Set M) = (⋃ o, D o) ∪ W' := by
    rw [h, iUnion_option]
    exact congrArg (· ∪ W') (union_comm _ _)
  rw [L.sqrtSign_eq_of_union hD hDcl hDd hW' hW'cl hDW' hU, Fintype.prod_option,
    mul_comm (pieceSign u (D none))]
  rfl


/-! ### Bands and isotopy -/

section Bands

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- The strip of parameters of a band is preconnected. -/
theorem isPreconnected_paramStrip : IsPreconnected (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
  isPreconnected_univ.prod isPreconnected_Icc

/-- **Square roots on a band.**  Let `S` be a continuous square root of `u` along the
parametrisation of a band.  Then `u` has a continuous square root on the band exactly when `S`
closes up after one turn. -/
theorem IsBandFamily.hasSqrtOn_band_iff (hb : IsBandFamily I b) (hne : ∀ x, u x ≠ 0) (i : Fin n)
    {S : ℝ × ℝ → ℂ} (hS : Continuous S) (hS2 : ∀ p, S p ^ 2 = u (b i p)) :
    HasSqrtOn u (band b i) ↔ S (1, 0) = S (0, 0) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ⟨mem_univ _, by norm_num, by norm_num⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ⟨mem_univ _, by norm_num, by norm_num⟩
  have h2 : IsSqrtOn (fun p => u (b i p)) S (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨hS.continuousOn, fun p _ => hS2 p⟩
  have hS0 : S (0, 0) ≠ 0 := h2.ne_zero h00 (hne _)
  have hper : b i (1, 0) = b i (0, 0) := by
    have := hb.2.1 i 0 0
    rwa [zero_add] at this
  constructor
  · rintro ⟨σ, hσc, hσ2⟩
    have h1 : IsSqrtOn (fun p => u (b i p)) (fun p => σ (b i p)) (univ ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨hσc.comp (hb.continuous i).continuousOn fun p hp => mem_image_of_mem _ hp,
        fun p hp => hσ2 _ (mem_image_of_mem _ hp)⟩
    obtain ⟨κ, hκ, hκe⟩ := h1.exists_sign h2 isPreconnected_paramStrip fun p _ => hne _
    have e0 : σ (b i (0, 0)) = κ * S (0, 0) := hκe h00
    have e1 : σ (b i (1, 0)) = κ * S (1, 0) := hκe h10
    have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
    rw [hper, e0] at e1
    exact (mul_left_cancel₀ hκ0 e1).symm
  · intro h01
    have h3 : IsSqrtOn (fun p => u (b i p)) (fun p => S (p.1 + 1, p.2))
        (univ ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨(hS.comp (by fun_prop)).continuousOn, fun p _ => by rw [hS2, hb.2.1 i p.1 p.2]⟩
    obtain ⟨κ, -, hκe⟩ := h3.exists_sign h2 isPreconnected_paramStrip fun p _ => hne _
    have e0 : S (0 + 1, 0) = κ * S (0, 0) := hκe h00
    rw [zero_add, h01] at e0
    have hκ1 : κ = 1 := by
      have : κ * S (0, 0) = 1 * S (0, 0) := by rw [← e0, one_mul]
      exact mul_right_cancel₀ hS0 this
    have hper1 : ∀ s t : ℝ, |t| ≤ 1 → S (s + 1, t) = S (s, t) := by
      intro s t ht
      have e : S (s + 1, t) = κ * S (s, t) :=
        hκe (⟨mem_univ _, abs_le.mp ht⟩ : (s, t) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)))
      rw [e, hκ1, one_mul]
    have hperk : ∀ (k : ℤ) (s t : ℝ), |t| ≤ 1 → S (s + k, t) = S (s, t) := by
      intro k s t ht
      have hp : Function.Periodic (fun s => S (s, t)) 1 := fun s => hper1 s t ht
      have := hp.int_mul k s
      rwa [mul_one] at this
    have key : ∀ p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)),
        S (invFunOn (b i) (univ ×ˢ Icc (-1 : ℝ) 1) (b i p)) = S p := by
      intro p hp
      obtain ⟨hq, hqp⟩ := invFunOn_pos (f := b i) (s := univ ×ˢ Icc (-1 : ℝ) 1) ⟨p, hp, rfl⟩
      set q := invFunOn (b i) (univ ×ˢ Icc (-1 : ℝ) 1) (b i p) with hqdef
      obtain ⟨-, h2', k, hk⟩ := hb.2.2.2.1 i i q.1 q.2 p.1 p.2 (abs_le.mpr hq.2)
        (abs_le.mpr hp.2) hqp
      have hpq : p = (q.1 + k, q.2) := Prod.ext hk h2'.symm
      rw [hpq, hperk k q.1 q.2 (abs_le.mpr hq.2)]
    refine ⟨fun x => S (invFunOn (b i) (univ ×ˢ Icc (-1 : ℝ) 1) x), ?_, ?_⟩
    · rw [hb.band_eq_image_Icc i]
      refine continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc)
        (hb.continuous i).continuousOn (hS.continuousOn.congr fun p hp => ?_)
      exact key p ⟨mem_univ _, hp.2⟩
    · rintro _ ⟨p, hp, rfl⟩
      change S (invFunOn (b i) (univ ×ˢ Icc (-1 : ℝ) 1) (b i p)) ^ 2 = u (b i p)
      rw [key p hp, hS2]

/-- Framed links joined by an isotopy of bands have the same sign. -/
theorem FramedLink.BandIsotopic.sqrtSign_eq (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    {L L' : FramedLink I M} (h : L.BandIsotopic L') : L.sqrtSign u = L'.sqrtSign u := by
  obtain ⟨n, F, hF, hFb, hL, hL'⟩ := h
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [L.sqrtSign_eq_prod_band (hFb 0 m0) hL, L'.sqrtSign_eq_prod_band (hFb 1 m1) hL']
  refine Finset.prod_congr rfl fun i _ => pieceSign_congr ?_
  have hFc : Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := (hF i).continuous
  obtain ⟨S, hS⟩ := exists_continuousMap_sq_eq
    ⟨fun p : ℝ × ℝ × ℝ => u (F p.1 i p.2), hu.comp hFc⟩ fun p => hne _
  have hS' : ∀ p : ℝ × ℝ × ℝ, S p ^ 2 = u (F p.1 i p.2) := hS
  have h2 : IsSqrtOn (fun p : ℝ × ℝ × ℝ => u (F p.1 i p.2)) S
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ⟨S.continuous.continuousOn, fun p _ => hS' p⟩
  have h3 : IsSqrtOn (fun p : ℝ × ℝ × ℝ => u (F p.1 i p.2))
      (fun p => S (p.1, p.2.1 + 1, p.2.2)) (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ⟨(S.continuous.comp (by fun_prop)).continuousOn, fun p hp => by
      rw [hS']
      exact congrArg u ((hFb p.1 hp.1).2.1 i p.2.1 p.2.2)⟩
  obtain ⟨κ, -, hκe⟩ := h3.exists_sign h2
    (isPreconnected_Icc.prod isPreconnected_paramStrip) fun p _ => hne _
  have key : ∀ v ∈ Icc (0 : ℝ) 1, S (v, 1, 0) = S (v, 0, 0) ↔ κ = 1 := by
    intro v hv
    have hm : ((v, 0, 0) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨hv, mem_univ _, by norm_num, by norm_num⟩
    have e0 : S (v, 0 + 1, 0) = κ * S (v, 0, 0) := hκe hm
    rw [zero_add] at e0
    have hS0 : S (v, 0, 0) ≠ 0 := h2.ne_zero hm (hne _)
    rw [e0]
    constructor
    · intro h
      have : κ * S (v, 0, 0) = 1 * S (v, 0, 0) := by rw [h, one_mul]
      exact mul_right_cancel₀ hS0 this
    · intro h
      rw [h, one_mul]
  rw [(hFb 0 m0).hasSqrtOn_band_iff hne i (S := fun p => S (0, p)) (S.continuous.comp (by fun_prop))
      (fun p => hS' (0, p)),
    (hFb 1 m1).hasSqrtOn_band_iff hne i (S := fun p => S (1, p)) (S.continuous.comp (by fun_prop))
      (fun p => hS' (1, p)), key 0 m0, key 1 m1]

/-- Isotopic framed links have the same sign. -/
theorem FramedLink.IsotopicB.sqrtSign_eq (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    {L L' : FramedLink I M} (h : L.IsotopicB L') : L.sqrtSign u = L'.sqrtSign u :=
  h.map_eq (f := FramedLink.sqrtSign u) fun _ _ h => h.sqrtSign_eq hu hne

end Bands

section Pieces

/-! ### Pieces with square roots -/

/-- The standard ball is compact. -/
theorem isCompact_standardBall : IsCompact standardBall := by
  have h : standardBall =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-3) 3) := by
    ext p
    constructor
    · intro h k _
      exact abs_le.mp (h k)
    · intro h k
      exact abs_le.mpr (h k (mem_univ k))
  rw [h]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- The standard ball is convex. -/
theorem convex_standardBall : Convex ℝ standardBall := by
  intro p hp q hq a c ha hc hac k
  have h1 := hp k
  have h2 := hq k
  rw [abs_le] at h1 h2 ⊢
  have e : (a • p + c • q) k = a * p k + c * q k := by simp
  rw [e]
  constructor <;> nlinarith

/-- On the image of the standard ball under a continuous map which is injective on it, a
nowhere vanishing continuous function has a continuous square root. -/
theorem hasSqrtOn_image_standardBall (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφc : Continuous φ) (hφ : InjOn φ standardBall) :
    HasSqrtOn u (φ '' standardBall) :=
  hasSqrtOn_image hu hφc (fun _ => hne _) isCompact_standardBall hφ

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- On a strip of a band shorter than a full turn, a nowhere vanishing continuous function has
a continuous square root. -/
theorem IsBandFamily.hasSqrtOn_strip (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (i : Fin n) {v w : ℝ} (hw : w < v + 1) :
    HasSqrtOn u (strip b i v w) := by
  refine hasSqrtOn_image hu (hb.continuous i) (fun _ => hne _)
    (isCompact_Icc.prod isCompact_Icc) ?_
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
  obtain ⟨-, rfl, k, hk⟩ := hb.2.2.2.1 i i s t s' t' (abs_le.mpr ht) (abs_le.mpr ht') h
  have h1 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
  have h2 : (-1 : ℝ) < k := by linarith [hs.2, hs'.1]
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, add_zero] at hk
  rw [hk]

omit [T2Space M] in
/-- A cross-section of a band is preconnected. -/
theorem IsBandFamily.isPreconnected_crossSection (hb : IsBandFamily I b) (i : Fin n) (v : ℝ) :
    IsPreconnected (crossSection b i v) :=
  (isPreconnected_singleton.prod isPreconnected_Icc).image _ (hb.continuous i).continuousOn

/-- **A strip as a handle.**  A strip of a band, shorter than a full turn, which meets a set `B`
exactly in its two end cross-sections is a handle on `B`. -/
theorem IsBandFamily.isHandle_strip (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (i : Fin n) {v w : ℝ} (hvw : v ≤ w) (hw : w < v + 1) {B : Set M}
    (hl : crossSection b i v ⊆ B) (hr : crossSection b i w ⊆ B)
    (hB : strip b i v w ∩ B ⊆ crossSection b i v ∪ crossSection b i w) :
    IsHandle u B (strip b i v w) (crossSection b i v) (crossSection b i w) where
  isClosed := (hb.isCompact_strip i v w).isClosed
  isPreconnected := (hb.isConnected_strip i hvw).isPreconnected
  hasSqrtOn := hb.hasSqrtOn_strip hu hne i hw
  ne_zero := fun y _ => hne y
  left_isPreconnected := hb.isPreconnected_crossSection i v
  left_nonempty := crossSection_nonempty b i v
  left_subset := fun _ hy => ⟨crossSection_subset_strip_left b i hvw hy, hl hy⟩
  right_isPreconnected := hb.isPreconnected_crossSection i w
  right_nonempty := crossSection_nonempty b i w
  right_subset := fun _ hy => ⟨crossSection_subset_strip_right b i hvw hy, hr hy⟩
  inter_subset := hB

/-! ### Two handles and a picture -/

section Handles

variable {ι : Type*} [Fintype ι] {K : ι → Set M} {B τ₁ τ₂ e₁ e₁' e₂ e₂' R₁ R₂ : Set M}

/-- **Each handle closed up by its own piece.**  Let a framed link consist of pieces `K j`
away from a set `B`, of two handles `τ₁`, `τ₂` on `B` and of two disjoint closed preconnected
parts `R₁`, `R₂` of `B`, where `R₁` contains both ends of `τ₁` and `R₂` both ends of `τ₂`.  Its
sign is the product of the signs of the `K j` and of the signs of `τ₁ ∪ B` and `τ₂ ∪ B`. -/
theorem FramedLink.sqrtSign_eq_of_handles_own (L : FramedLink I M)
    (hK : ∀ j, IsConnected (K j)) (hKcl : ∀ j, IsClosed (K j)) (hKd : Pairwise (Disjoint on K))
    (hB : HasSqrtOn u B) (hBc : IsClosed B) (hBp : IsPreconnected B) (hne : ∀ x, u x ≠ 0)
    (h₁ : IsHandle u B τ₁ e₁ e₁') (h₂ : IsHandle u B τ₂ e₂ e₂') (hττ : Disjoint τ₁ τ₂)
    (hKB : ∀ j, Disjoint (K j) B) (hKτ₁ : ∀ j, Disjoint (K j) τ₁)
    (hKτ₂ : ∀ j, Disjoint (K j) τ₂)
    (hR₁c : IsClosed R₁) (hR₁p : IsPreconnected R₁) (hR₁B : R₁ ⊆ B)
    (hR₂c : IsClosed R₂) (hR₂p : IsPreconnected R₂) (hR₂B : R₂ ⊆ B) (hRR : Disjoint R₁ R₂)
    (he₁ : e₁ ⊆ R₁) (he₁' : e₁' ⊆ R₁) (he₂ : e₂ ⊆ R₂) (he₂' : e₂' ⊆ R₂)
    (h : (L : Set M) = (⋃ j, K j) ∪ (τ₁ ∪ R₁) ∪ (τ₂ ∪ R₂)) :
    L.sqrtSign u =
      (∏ j, pieceSign u (K j)) * pieceSign u (τ₁ ∪ B) * pieceSign u (τ₂ ∪ B) := by
  obtain ⟨x₁, hx₁⟩ := h₁.left_nonempty
  obtain ⟨x₂, hx₂⟩ := h₂.left_nonempty
  have hW₁ : IsConnected (τ₁ ∪ R₁) :=
    IsConnected.union ⟨x₁, (h₁.left_subset hx₁).1, he₁ hx₁⟩
      ⟨⟨x₁, (h₁.left_subset hx₁).1⟩, h₁.isPreconnected⟩ ⟨⟨x₁, he₁ hx₁⟩, hR₁p⟩
  have hW₂ : IsConnected (τ₂ ∪ R₂) :=
    IsConnected.union ⟨x₂, (h₂.left_subset hx₂).1, he₂ hx₂⟩
      ⟨⟨x₂, (h₂.left_subset hx₂).1⟩, h₂.isPreconnected⟩ ⟨⟨x₂, he₂ hx₂⟩, hR₂p⟩
  have hKW₁ : ∀ j, Disjoint (K j) (τ₁ ∪ R₁) := fun j =>
    (hKτ₁ j).union_right ((hKB j).mono_right hR₁B)
  have hKW₂ : ∀ j, Disjoint (K j) (τ₂ ∪ R₂) := fun j =>
    (hKτ₂ j).union_right ((hKB j).mono_right hR₂B)
  have hWW : Disjoint (τ₁ ∪ R₁) (τ₂ ∪ R₂) := by
    rw [Set.disjoint_left]
    rintro y (hy | hy) (hy' | hy')
    · exact Set.disjoint_left.mp hττ hy hy'
    · rcases h₁.inter_subset ⟨hy, hR₂B hy'⟩ with h' | h'
      · exact Set.disjoint_left.mp hRR (he₁ h') hy'
      · exact Set.disjoint_left.mp hRR (he₁' h') hy'
    · rcases h₂.inter_subset ⟨hy', hR₁B hy⟩ with h' | h'
      · exact Set.disjoint_left.mp hRR hy (he₂ h')
      · exact Set.disjoint_left.mp hRR hy (he₂' h')
    · exact Set.disjoint_left.mp hRR hy hy'
  rw [L.sqrtSign_eq_of_union_union hK hKcl hKd hW₁ (h₁.isClosed.union hR₁c) hKW₁ hW₂
      (h₂.isClosed.union hR₂c) hKW₂ hWW h,
    pieceSign_congr (h₁.hasSqrtOn_union_iff hB hBc hBp (fun y _ => hne y) hR₁c hR₁p hR₁B he₁ he₁'),
    pieceSign_congr (h₂.hasSqrtOn_union_iff hB hBc hBp (fun y _ => hne y) hR₂c hR₂p hR₂B he₂ he₂')]

/-- **Two handles joined to each other.**  Let a framed link consist of pieces `K j` away from
a set `B`, of two handles `τ₁`, `τ₂` on `B` and of two disjoint closed preconnected parts `R₁`,
`R₂` of `B`, where `R₁` contains the first end of each handle and `R₂` the second end of each.
Its sign is the product of the signs of the `K j` and of the signs of `τ₁ ∪ B` and `τ₂ ∪ B`. -/
theorem FramedLink.sqrtSign_eq_of_handles_mixed (L : FramedLink I M)
    (hK : ∀ j, IsConnected (K j)) (hKcl : ∀ j, IsClosed (K j)) (hKd : Pairwise (Disjoint on K))
    (hB : HasSqrtOn u B) (hBc : IsClosed B) (hBp : IsPreconnected B) (hne : ∀ x, u x ≠ 0)
    (h₁ : IsHandle u B τ₁ e₁ e₁') (h₂ : IsHandle u B τ₂ e₂ e₂') (hττ : Disjoint τ₁ τ₂)
    (hKB : ∀ j, Disjoint (K j) B) (hKτ₁ : ∀ j, Disjoint (K j) τ₁)
    (hKτ₂ : ∀ j, Disjoint (K j) τ₂)
    (hR₁c : IsClosed R₁) (hR₁p : IsPreconnected R₁) (hR₁B : R₁ ⊆ B)
    (hR₂c : IsClosed R₂) (hR₂p : IsPreconnected R₂) (hR₂B : R₂ ⊆ B) (hRR : Disjoint R₁ R₂)
    (he₁ : e₁ ⊆ R₁) (he₂ : e₂ ⊆ R₁) (he₁' : e₁' ⊆ R₂) (he₂' : e₂' ⊆ R₂)
    (h : (L : Set M) = (⋃ j, K j) ∪ (τ₁ ∪ τ₂ ∪ R₁ ∪ R₂)) :
    L.sqrtSign u =
      (∏ j, pieceSign u (K j)) * pieceSign u (τ₁ ∪ B) * pieceSign u (τ₂ ∪ B) := by
  obtain ⟨x₁, hx₁⟩ := h₁.left_nonempty
  obtain ⟨x₂, hx₂⟩ := h₂.left_nonempty
  obtain ⟨y₂, hy₂⟩ := h₂.right_nonempty
  have hset : τ₁ ∪ τ₂ ∪ R₁ ∪ R₂ = τ₁ ∪ R₁ ∪ τ₂ ∪ R₂ := by
    rw [union_assoc τ₁ τ₂ R₁, union_comm τ₂ R₁, ← union_assoc τ₁ R₁ τ₂]
  have hW : IsConnected (τ₁ ∪ τ₂ ∪ R₁ ∪ R₂) := by
    rw [hset]
    exact FinitePieces.isConnected_union_chain
      ⟨⟨x₁, (h₁.left_subset hx₁).1⟩, h₁.isPreconnected⟩ ⟨⟨x₁, he₁ hx₁⟩, hR₁p⟩
      ⟨⟨x₂, (h₂.left_subset hx₂).1⟩, h₂.isPreconnected⟩ ⟨⟨y₂, he₂' hy₂⟩, hR₂p⟩
      ⟨x₁, (h₁.left_subset hx₁).1, he₁ hx₁⟩ ⟨x₂, he₂ hx₂, (h₂.left_subset hx₂).1⟩
      ⟨y₂, (h₂.right_subset hy₂).1, he₂' hy₂⟩
  have hWcl : IsClosed (τ₁ ∪ τ₂ ∪ R₁ ∪ R₂) :=
    ((h₁.isClosed.union h₂.isClosed).union hR₁c).union hR₂c
  have hKW : ∀ j, Disjoint (K j) (τ₁ ∪ τ₂ ∪ R₁ ∪ R₂) := fun j =>
    ((((hKτ₁ j).union_right (hKτ₂ j)).union_right ((hKB j).mono_right hR₁B)).union_right
      ((hKB j).mono_right hR₂B))
  rw [L.sqrtSign_eq_of_union hK hKcl hKd hW hWcl hKW h, mul_assoc,
    pieceSign_eq_mul (h₁.hasSqrtOn_union_union_iff h₂ hB hBc hBp (fun y _ => hne y) hττ hR₁c
      hR₁p hR₁B hR₂c hR₂p hR₂B hRR he₁ he₂ he₁' he₂')]

end Handles

/-! ### The links of a skein triple -/

section Triple

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {a₁ a₁' ε₁ a₂ a₂' ε₂ : ℝ}

omit [T2Space M] in
/-- A cross-section of a band is unchanged when its parameter is raised by one. -/
theorem IsBandFamily.crossSection_add_one (hb : IsBandFamily I b) (i : Fin n) (v : ℝ) :
    crossSection b i (v + 1) = crossSection b i v := by
  have := hb.crossSection_add_int i v 1
  rwa [Int.cast_one] at this

/-- **The two handles of a crossing of two components.**  If the two strands of a crossing lie
on two different bands, the rest of each of these bands is a handle on the ball of the
crossing, and outside the ball the link consists of these two handles and of the other bands. -/
theorem exists_handles_of_ne (hb : IsBandFamily I b) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hun : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) (hi : i₁ ≠ i₂) :
    IsHandle u (φ '' standardBall) (strip b i₁ a₁' (a₁ + 1)) (crossSection b i₁ a₁')
        (crossSection b i₁ a₁) ∧
      IsHandle u (φ '' standardBall) (strip b i₂ a₂' (a₂ + 1)) (crossSection b i₂ a₂')
        (crossSection b i₂ a₂) ∧
      bandSet b \ φ '' standardBall ⊆ (⋃ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, band b j) ∪
        (strip b i₁ a₁' (a₁ + 1) ∪ strip b i₂ a₂' (a₂ + 1)) := by
  have hP' := bandSet_inter_ball hP ho hun
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]; exact subset_iUnion _ j
  have hS₁B : strip b i₁ a₁ a₁' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inl hx : x ∈ strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have hS₂B : strip b i₂ a₂ a₂' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inr hx : x ∈ strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have h₁ := hb.isHandle_strip hu hne i₁ (v := a₁') (w := a₁ + 1) ho.2.2.1.le
    (by linarith [ho.2.1]) ((crossSection_subset_strip_right b i₁ ho.2.1.le).trans hS₁B)
    (by
      rw [hb.crossSection_add_one]
      exact (crossSection_subset_strip_left b i₁ ho.2.1.le).trans hS₁B)
    (by
      rintro x ⟨hx, hxB⟩
      have hxP : x ∈ bandSet b ∩ φ '' standardBall :=
        ⟨hsub i₁ (strip_subset_band _ _ _ _ hx), hxB⟩
      rw [hP'] at hxP
      rcases hxP with h | h
      · exact hb.strip_inter_strip_subset i₁ (u := a₁') (v := a₁ + 1) (a := a₁) (a' := a₁')
          (m := 0) (by simp) (by simp) ⟨hx, h⟩
      · exact absurd h (Set.disjoint_left.mp (hb.disjoint_strip_of_ne hi _ _ _ _) hx))
  have h₂ := hb.isHandle_strip hu hne i₂ (v := a₂') (w := a₂ + 1) hun.2.2.1.le
    (by linarith [hun.2.1]) ((crossSection_subset_strip_right b i₂ hun.2.1.le).trans hS₂B)
    (by
      rw [hb.crossSection_add_one]
      exact (crossSection_subset_strip_left b i₂ hun.2.1.le).trans hS₂B)
    (by
      rintro x ⟨hx, hxB⟩
      have hxP : x ∈ bandSet b ∩ φ '' standardBall :=
        ⟨hsub i₂ (strip_subset_band _ _ _ _ hx), hxB⟩
      rw [hP'] at hxP
      rcases hxP with h | h
      · exact absurd h (Set.disjoint_left.mp (hb.disjoint_strip_of_ne hi.symm _ _ _ _) hx)
      · exact hb.strip_inter_strip_subset i₂ (u := a₂') (v := a₂ + 1) (a := a₂) (a' := a₂')
          (m := 0) (by simp) (by simp) ⟨hx, h⟩)
  rw [hb.crossSection_add_one] at h₁ h₂
  refine ⟨h₁, h₂, ?_⟩
  rintro x ⟨hx, hxB⟩
  rw [bandSet_eq_iUnion] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  by_cases hj1 : j = i₁
  · subst hj1
    rw [hb.band_eq_strip j a₁, ← strip_union_strip b j ho.2.1.le ho.2.2.1.le] at hj
    rcases hj with hj | hj
    · exact absurd (hS₁B hj) hxB
    · exact Or.inr (Or.inl hj)
  by_cases hj2 : j = i₂
  · subst hj2
    rw [hb.band_eq_strip j a₂, ← strip_union_strip b j hun.2.1.le hun.2.2.1.le] at hj
    rcases hj with hj | hj
    · exact absurd (hS₂B hj) hxB
    · exact Or.inr (Or.inr hj)
  · exact Or.inl (mem_iUnion.mpr ⟨⟨j, hj1, hj2⟩, hj⟩)

/-- **The sign of a link at a crossing of two components.**  If the two strands of a crossing
lie on two different bands, the sign of the link is the product of the signs of the other bands
and of the signs of the two handles attached to the ball. -/
theorem sqrtSign_crossing_of_ne (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hun : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) (hi : i₁ ≠ i₂) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) :
    L.sqrtSign u = (∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, pieceSign u (band b j)) *
      pieceSign u (strip b i₁ a₁' (a₁ + 1) ∪ φ '' standardBall) *
      pieceSign u (strip b i₂ a₂' (a₂ + 1) ∪ φ '' standardBall) := by
  obtain ⟨h₁, h₂, -⟩ := exists_handles_of_ne hb hu hne hP ho hun hi
  have hP' := bandSet_inter_ball hP ho hun
  have hS₁B : strip b i₁ a₁ a₁' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inl hx : x ∈ strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have hS₂B : strip b i₂ a₂ a₂' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inr hx : x ∈ strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have e₁ : strip b i₁ a₁' (a₁ + 1) ∪ strip b i₁ a₁ a₁' = band b i₁ := by
    rw [union_comm, strip_union_strip b i₁ ho.2.1.le ho.2.2.1.le, ← hb.band_eq_strip]
  have e₂ : strip b i₂ a₂' (a₂ + 1) ∪ strip b i₂ a₂ a₂' = band b i₂ := by
    rw [union_comm, strip_union_strip b i₂ hun.2.1.le hun.2.2.1.le, ← hb.band_eq_strip]
  refine L.sqrtSign_eq_of_handles_own (K := fun j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} => band b j)
    (R₁ := strip b i₁ a₁ a₁') (R₂ := strip b i₂ a₂ a₂')
    (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
    (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h))
    (hasSqrtOn_image_standardBall hu hne hφc hφ) (isCompact_standardBall.image hφc).isClosed
    (convex_standardBall.isPreconnected.image _ hφc.continuousOn) hne h₁ h₂
    (hb.disjoint_strip_of_ne hi _ _ _ _) (fun j => disjoint_band_ball hb hP' j.2.1 j.2.2)
    (fun j => (hb.pairwise_disjoint_band j.2.1).mono_right (strip_subset_band _ _ _ _))
    (fun j => (hb.pairwise_disjoint_band j.2.2).mono_right (strip_subset_band _ _ _ _))
    (hb.isCompact_strip i₁ _ _).isClosed (hb.isConnected_strip i₁ ho.2.1.le).isPreconnected hS₁B
    (hb.isCompact_strip i₂ _ _).isClosed (hb.isConnected_strip i₂ hun.2.1.le).isPreconnected hS₂B
    (hb.disjoint_strip_of_ne hi _ _ _ _) (crossSection_subset_strip_right b i₁ ho.2.1.le)
    (crossSection_subset_strip_left b i₁ ho.2.1.le)
    (crossSection_subset_strip_right b i₂ hun.2.1.le)
    (crossSection_subset_strip_left b i₂ hun.2.1.le) ?_
  rw [e₁, e₂, hL, bandSet_eq_iUnion]
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hj1 : j = i₁
    · exact Or.inl (Or.inr (hj1 ▸ hj))
    by_cases hj2 : j = i₂
    · exact Or.inr (hj2 ▸ hj)
    · exact Or.inl (Or.inl ⟨⟨j, hj1, hj2⟩, hj⟩)
  · rintro ((⟨j, hj⟩ | hx) | hx)
    · exact ⟨j, hj⟩
    · exact ⟨i₁, hx⟩
    · exact ⟨i₂, hx⟩

/-- **The sign of a smoothing of a crossing of two components**, when the first band of the
smoothing leaves the upper strand at its forward end. -/
theorem sqrtSign_smoothing_of_ne_aux (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hun : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) (hi : i₁ ≠ i₂) {β : ℝ} (hβ : |β| = 1)
    (L' : FramedLink I M)
    (hin : (L' : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc ε₁ β ∪ φ '' smoothingArc (-ε₁) (-β))
    (hout : bandSet b \ φ '' standardBall = (L' : Set M) \ φ '' standardBall) :
    L'.sqrtSign u = (∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, pieceSign u (band b j)) *
      pieceSign u (strip b i₁ a₁' (a₁ + 1) ∪ φ '' standardBall) *
      pieceSign u (strip b i₂ a₂' (a₂ + 1) ∪ φ '' standardBall) := by
  obtain ⟨h₁, h₂, hcov⟩ := exists_handles_of_ne hb hu hne hP ho hun hi
  have hP' := bandSet_inter_ball hP ho hun
  have hε₁ : |ε₁| = 1 := ho.1
  have hε₁' : |-ε₁| = 1 := by rw [abs_neg]; exact hε₁
  have hε₂ : |ε₂| = 1 := hun.1
  have hβ' : |-β| = 1 := by rw [abs_neg]; exact hβ
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]; exact subset_iUnion _ j
  have hKB : ∀ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, Disjoint (band b j) (φ '' standardBall) :=
    fun j => disjoint_band_ball hb hP' j.2.1 j.2.2
  have e1 : crossSection b i₁ a₁' ⊆ φ '' smoothingArc ε₁ β := ho.over_right_subset hβ
  have e2 : crossSection b i₁ a₁ ⊆ φ '' smoothingArc (-ε₁) (-β) := ho.over_left_subset hβ'
  have hρ₁B : φ '' smoothingArc ε₁ β ⊆ φ '' standardBall :=
    image_mono (smoothingArc_subset_standardBall _ _)
  have hρ₂B : φ '' smoothingArc (-ε₁) (-β) ⊆ φ '' standardBall :=
    image_mono (smoothingArc_subset_standardBall _ _)
  -- the decomposition of the smoothing, given where the ends of the second handle lie
  have hdec : crossSection b i₂ a₂' ∪ crossSection b i₂ a₂ ⊆
      φ '' smoothingArc ε₁ β ∪ φ '' smoothingArc (-ε₁) (-β) →
      (L' : Set M) = (⋃ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, band b j) ∪
        (strip b i₁ a₁' (a₁ + 1) ∪ strip b i₂ a₂' (a₂ + 1) ∪ φ '' smoothingArc ε₁ β ∪
          φ '' smoothingArc (-ε₁) (-β)) := by
    intro hE2
    have := eq_union_of_outside (K := ⋃ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, band b j)
      (T := strip b i₁ a₁' (a₁ + 1) ∪ strip b i₂ a₂' (a₂ + 1)) hin hout
      (union_subset (iUnion_subset fun j => hsub j)
        (union_subset ((strip_subset_band _ _ _ _).trans (hsub i₁))
          ((strip_subset_band _ _ _ _).trans (hsub i₂)))) hcov
      (by
        rintro x ⟨hx | hx | hx, hxB⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          exact absurd hxB (Set.disjoint_left.mp (hKB j) hj)
        · rcases h₁.inter_subset ⟨hx, hxB⟩ with h | h
          · exact Or.inl (e1 h)
          · exact Or.inr (e2 h)
        · exact hE2 (h₂.inter_subset ⟨hx, hxB⟩))
    rw [this, union_assoc, ← union_assoc (strip b i₁ a₁' (a₁ + 1) ∪ strip b i₂ a₂' (a₂ + 1))]
  have common := fun (e₂ e₂' : Set M) (h₂' : IsHandle u (φ '' standardBall)
      (strip b i₂ a₂' (a₂ + 1)) e₂ e₂') (he₂ : e₂ ⊆ φ '' smoothingArc ε₁ β)
      (he₂' : e₂' ⊆ φ '' smoothingArc (-ε₁) (-β)) (hdec' : _) =>
    L'.sqrtSign_eq_of_handles_mixed
      (K := fun j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} => band b j)
      (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
      (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h))
      (hasSqrtOn_image_standardBall hu hne hφc hφ) (isCompact_standardBall.image hφc).isClosed
      (convex_standardBall.isPreconnected.image _ hφc.continuousOn) hne h₁ h₂'
      (hb.disjoint_strip_of_ne hi _ _ _ _) hKB
      (fun j => (hb.pairwise_disjoint_band j.2.1).mono_right (strip_subset_band _ _ _ _))
      (fun j => (hb.pairwise_disjoint_band j.2.2).mono_right (strip_subset_band _ _ _ _))
      (isClosed_image_smoothingArc hφc hε₁ hβ)
      (isConnected_image_smoothingArc hφc hε₁ hβ).isPreconnected hρ₁B
      (isClosed_image_smoothingArc hφc hε₁' hβ')
      (isConnected_image_smoothingArc hφc hε₁' hβ').isPreconnected hρ₂B
      (disjoint_image_smoothingArc hφ ε₁ β) e1 he₂ e2 he₂' hdec'
  rcases abs_eq_abs.mp (hβ.trans hε₂.symm) with h | h
  · have e3 : crossSection b i₂ a₂' ⊆ φ '' smoothingArc ε₁ β := by
      rw [h]; exact hun.under_right_subset hε₁
    have e4 : crossSection b i₂ a₂ ⊆ φ '' smoothingArc (-ε₁) (-β) := by
      rw [h]; exact hun.under_left_subset hε₁'
    exact common _ _ h₂ e3 e4
      (hdec (union_subset (e3.trans subset_union_left) (e4.trans subset_union_right)))
  · have e3 : crossSection b i₂ a₂ ⊆ φ '' smoothingArc ε₁ β := by
      rw [h]; exact hun.under_left_subset hε₁
    have e4 : crossSection b i₂ a₂' ⊆ φ '' smoothingArc (-ε₁) (-β) := by
      rw [h, neg_neg]; exact hun.under_right_subset hε₁'
    exact common _ _ h₂.symm e3 e4
      (hdec (union_subset (e4.trans subset_union_right) (e3.trans subset_union_left)))

/-- **The sign of a smoothing of a crossing of two components**, for either smoothing: the same
product as for the link with the crossing. -/
theorem sqrtSign_smoothing_of_ne (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hun : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) (hi : i₁ ≠ i₂) {α β : ℝ} (hα : |α| = 1)
    (hβ : |β| = 1) (L' : FramedLink I M)
    (hin : (L' : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β))
    (hout : bandSet b \ φ '' standardBall = (L' : Set M) \ φ '' standardBall) :
    L'.sqrtSign u = (∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, pieceSign u (band b j)) *
      pieceSign u (strip b i₁ a₁' (a₁ + 1) ∪ φ '' standardBall) *
      pieceSign u (strip b i₂ a₂' (a₂ + 1) ∪ φ '' standardBall) := by
  rcases abs_eq_abs.mp (hα.trans ho.1.symm) with hα' | hα'
  · rw [hα'] at hin
    exact sqrtSign_smoothing_of_ne_aux hb hu hne hφc hφ hP ho hun hi hβ L' hin hout
  · rw [hα', union_comm, neg_neg] at hin
    refine sqrtSign_smoothing_of_ne_aux hb hu hne hφc hφ hP ho hun hi (β := -β)
      (by rw [abs_neg]; exact hβ) L' ?_ hout
    rw [neg_neg]
    exact hin

/-- **The two handles of a self-crossing.**  If both strands of a crossing lie on the same band,
the rest of this band consists of two handles on the ball of the crossing, and outside the ball
the link consists of these two handles and of the other bands. -/
theorem exists_handles_of_eq (hb : IsBandFamily I b) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hun : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) :
    IsHandle u (φ '' standardBall) (strip b i a₁' a₂) (crossSection b i a₁')
        (crossSection b i a₂) ∧
      IsHandle u (φ '' standardBall) (strip b i a₂' (a₁ + 1)) (crossSection b i a₂')
        (crossSection b i a₁) ∧
      bandSet b \ φ '' standardBall ⊆ (⋃ j : {j : Fin n // j ≠ i}, band b j) ∪
        (strip b i a₁' a₂ ∪ strip b i a₂' (a₁ + 1)) ∧
      Disjoint (strip b i a₁' a₂) (strip b i a₂' (a₁ + 1)) := by
  have hP' := bandSet_inter_ball hP ho hun
  obtain ⟨hcov, hτ₁B, hτ₂B, hττ⟩ := outside_of_eq hb hP' ho.2.1 h1 hun.2.1 h2
  have hS₁B : strip b i a₁ a₁' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inl hx : x ∈ strip b i a₁ a₁' ∪ strip b i a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have hS₂B : strip b i a₂ a₂' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inr hx : x ∈ strip b i a₁ a₁' ∪ strip b i a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have h₁ := hb.isHandle_strip hu hne i (v := a₁') (w := a₂) h1.le
    (by linarith [ho.2.1, hun.2.1]) ((crossSection_subset_strip_right b i ho.2.1.le).trans hS₁B)
    ((crossSection_subset_strip_left b i hun.2.1.le).trans hS₂B) hτ₁B
  have h₂ := hb.isHandle_strip hu hne i (v := a₂') (w := a₁ + 1) h2.le
    (by linarith [ho.2.1, hun.2.1]) ((crossSection_subset_strip_right b i hun.2.1.le).trans hS₂B)
    (by
      rw [hb.crossSection_add_one]
      exact (crossSection_subset_strip_left b i ho.2.1.le).trans hS₁B)
    (by
      rw [hb.crossSection_add_one]
      exact hτ₂B)
  rw [hb.crossSection_add_one] at h₂
  exact ⟨h₁, h₂, hcov, hττ⟩

/-- **The sign of a link at a self-crossing.**  If both strands of a crossing lie on the same
band, the sign of the link is the product of the signs of the other bands and of the signs of
the two handles attached to the ball. -/
theorem sqrtSign_crossing_of_eq (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hun : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) (L : FramedLink I M) (hL : (L : Set M) = bandSet b) :
    L.sqrtSign u = (∏ j : {j : Fin n // j ≠ i}, pieceSign u (band b j)) *
      pieceSign u (strip b i a₁' a₂ ∪ φ '' standardBall) *
      pieceSign u (strip b i a₂' (a₁ + 1) ∪ φ '' standardBall) := by
  obtain ⟨h₁, h₂, -, hττ⟩ := exists_handles_of_eq hb hu hne hP ho hun h1 h2
  have hP' := bandSet_inter_ball hP ho hun
  have hS₁B : strip b i a₁ a₁' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inl hx : x ∈ strip b i a₁ a₁' ∪ strip b i a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have hS₂B : strip b i a₂ a₂' ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inr hx : x ∈ strip b i a₁ a₁' ∪ strip b i a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have eband : strip b i a₁' a₂ ∪ strip b i a₂' (a₁ + 1) ∪ strip b i a₁ a₁' ∪ strip b i a₂ a₂' =
      band b i := by
    have e1 : strip b i a₁ a₁' ∪ strip b i a₁' a₂ = strip b i a₁ a₂ :=
      strip_union_strip b i ho.2.1.le h1.le
    have e2 : strip b i a₁ a₂ ∪ strip b i a₂ a₂' = strip b i a₁ a₂' :=
      strip_union_strip b i (by linarith [ho.2.1]) hun.2.1.le
    have e3 : strip b i a₁ a₂' ∪ strip b i a₂' (a₁ + 1) = strip b i a₁ (a₁ + 1) :=
      strip_union_strip b i (by linarith [ho.2.1, hun.2.1]) h2.le
    rw [hb.band_eq_strip i a₁, ← e3, ← e2, ← e1]
    ext x
    simp only [mem_union]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr h))
  refine L.sqrtSign_eq_of_handles_mixed (K := fun j : {j : Fin n // j ≠ i} => band b j)
    (R₁ := strip b i a₁ a₁') (R₂ := strip b i a₂ a₂')
    (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
    (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h))
    (hasSqrtOn_image_standardBall hu hne hφc hφ) (isCompact_standardBall.image hφc).isClosed
    (convex_standardBall.isPreconnected.image _ hφc.continuousOn) hne h₁ h₂.symm hττ
    (fun j => disjoint_band_ball hb hP' j.2 j.2)
    (fun j => (hb.pairwise_disjoint_band j.2).mono_right (strip_subset_band _ _ _ _))
    (fun j => (hb.pairwise_disjoint_band j.2).mono_right (strip_subset_band _ _ _ _))
    (hb.isCompact_strip i _ _).isClosed (hb.isConnected_strip i ho.2.1.le).isPreconnected hS₁B
    (hb.isCompact_strip i _ _).isClosed (hb.isConnected_strip i hun.2.1.le).isPreconnected hS₂B
    (disjoint_strip_of_isStripPiece hφ ho hun) (crossSection_subset_strip_right b i ho.2.1.le)
    (crossSection_subset_strip_left b i ho.2.1.le)
    (crossSection_subset_strip_left b i hun.2.1.le)
    (crossSection_subset_strip_right b i hun.2.1.le) ?_
  rw [eband, hL, bandSet_eq_iUnion]
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · exact Or.inr (hji ▸ hj)
    · exact Or.inl ⟨⟨j, hji⟩, hj⟩
  · rintro (⟨j, hj⟩ | hx)
    · exact ⟨j, hj⟩
    · exact ⟨i, hx⟩

/-- The decomposition of a smoothing of a self-crossing into the other bands, the two handles
and the two bands of the smoothing, when these contain the ends of the handles. -/
theorem eq_union_smoothing_of_eq (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hun : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) {ρ₁ ρ₂ L' : Set M}
    (hE : crossSection b i a₁' ∪ crossSection b i a₂ ∪ crossSection b i a₂' ∪
      crossSection b i a₁ ⊆ ρ₁ ∪ ρ₂)
    (hin : L' ∩ φ '' standardBall = ρ₁ ∪ ρ₂)
    (hout : bandSet b \ φ '' standardBall = L' \ φ '' standardBall) :
    L' = (⋃ j : {j : Fin n // j ≠ i}, band b j) ∪
      (strip b i a₁' a₂ ∪ strip b i a₂' (a₁ + 1)) ∪ (ρ₁ ∪ ρ₂) := by
  obtain ⟨h₁, h₂, hcov, -⟩ := exists_handles_of_eq hb hu hne hP ho hun h1 h2
  have hP' := bandSet_inter_ball hP ho hun
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]; exact subset_iUnion _ j
  refine eq_union_of_outside (K := ⋃ j : {j : Fin n // j ≠ i}, band b j)
    (T := strip b i a₁' a₂ ∪ strip b i a₂' (a₁ + 1)) hin hout
    (union_subset (iUnion_subset fun j => hsub j)
      (union_subset ((strip_subset_band _ _ _ _).trans (hsub i))
        ((strip_subset_band _ _ _ _).trans (hsub i)))) hcov ?_
  rintro x ⟨hx | hx | hx, hxB⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact absurd hxB (Set.disjoint_left.mp (disjoint_band_ball hb hP' j.2 j.2) hj)
  · rcases h₁.inter_subset ⟨hx, hxB⟩ with h | h
    · exact hE (Or.inl (Or.inl (Or.inl h)))
    · exact hE (Or.inl (Or.inl (Or.inr h)))
  · rcases h₂.inter_subset ⟨hx, hxB⟩ with h | h
    · exact hE (Or.inl (Or.inr h))
    · exact hE (Or.inr h)

/-- **The sign of the smoothing of a self-crossing that keeps the band in one piece.** -/
theorem sqrtSign_smoothing_join_aux (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hun : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) (L' : FramedLink I M)
    (hin : (L' : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc ε₁ ε₂ ∪ φ '' smoothingArc (-ε₁) (-ε₂))
    (hout : bandSet b \ φ '' standardBall = (L' : Set M) \ φ '' standardBall) :
    L'.sqrtSign u = (∏ j : {j : Fin n // j ≠ i}, pieceSign u (band b j)) *
      pieceSign u (strip b i a₁' a₂ ∪ φ '' standardBall) *
      pieceSign u (strip b i a₂' (a₁ + 1) ∪ φ '' standardBall) := by
  obtain ⟨h₁, h₂, -, hττ⟩ := exists_handles_of_eq hb hu hne hP ho hun h1 h2
  have hP' := bandSet_inter_ball hP ho hun
  have hε₁ : |ε₁| = 1 := ho.1
  have hε₁' : |-ε₁| = 1 := by rw [abs_neg]; exact hε₁
  have hε₂ : |ε₂| = 1 := hun.1
  have hε₂' : |-ε₂| = 1 := by rw [abs_neg]; exact hε₂
  have e1 : crossSection b i a₁' ⊆ φ '' smoothingArc ε₁ ε₂ := ho.over_right_subset hε₂
  have e2 : crossSection b i a₂ ⊆ φ '' smoothingArc (-ε₁) (-ε₂) := hun.under_left_subset hε₁'
  have e3 : crossSection b i a₂' ⊆ φ '' smoothingArc ε₁ ε₂ := hun.under_right_subset hε₁
  have e4 : crossSection b i a₁ ⊆ φ '' smoothingArc (-ε₁) (-ε₂) := ho.over_left_subset hε₂'
  have hdec := eq_union_smoothing_of_eq hb hu hne hP ho hun h1 h2
    (union_subset (union_subset (union_subset (e1.trans subset_union_left)
      (e2.trans subset_union_right)) (e3.trans subset_union_left))
      (e4.trans subset_union_right)) hin hout
  refine L'.sqrtSign_eq_of_handles_mixed (K := fun j : {j : Fin n // j ≠ i} => band b j)
    (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
    (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h))
    (hasSqrtOn_image_standardBall hu hne hφc hφ) (isCompact_standardBall.image hφc).isClosed
    (convex_standardBall.isPreconnected.image _ hφc.continuousOn) hne h₁ h₂ hττ
    (fun j => disjoint_band_ball hb hP' j.2 j.2)
    (fun j => (hb.pairwise_disjoint_band j.2).mono_right (strip_subset_band _ _ _ _))
    (fun j => (hb.pairwise_disjoint_band j.2).mono_right (strip_subset_band _ _ _ _))
    (isClosed_image_smoothingArc hφc hε₁ hε₂)
    (isConnected_image_smoothingArc hφc hε₁ hε₂).isPreconnected
    (image_mono (smoothingArc_subset_standardBall _ _))
    (isClosed_image_smoothingArc hφc hε₁' hε₂')
    (isConnected_image_smoothingArc hφc hε₁' hε₂').isPreconnected
    (image_mono (smoothingArc_subset_standardBall _ _))
    (disjoint_image_smoothingArc hφ ε₁ ε₂) e1 e3 e2 e4 ?_
  rw [hdec, union_assoc, ← union_assoc (strip b i a₁' a₂ ∪ strip b i a₂' (a₁ + 1))]

/-- **The sign of the smoothing of a self-crossing that splits the band.** -/
theorem sqrtSign_smoothing_split_aux (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hun : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) (L' : FramedLink I M)
    (hin : (L' : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc ε₁ (-ε₂) ∪ φ '' smoothingArc (-ε₁) ε₂)
    (hout : bandSet b \ φ '' standardBall = (L' : Set M) \ φ '' standardBall) :
    L'.sqrtSign u = (∏ j : {j : Fin n // j ≠ i}, pieceSign u (band b j)) *
      pieceSign u (strip b i a₁' a₂ ∪ φ '' standardBall) *
      pieceSign u (strip b i a₂' (a₁ + 1) ∪ φ '' standardBall) := by
  obtain ⟨h₁, h₂, -, hττ⟩ := exists_handles_of_eq hb hu hne hP ho hun h1 h2
  have hP' := bandSet_inter_ball hP ho hun
  have hε₁ : |ε₁| = 1 := ho.1
  have hε₁' : |-ε₁| = 1 := by rw [abs_neg]; exact hε₁
  have hε₂ : |ε₂| = 1 := hun.1
  have hε₂' : |-ε₂| = 1 := by rw [abs_neg]; exact hε₂
  have e1 : crossSection b i a₁' ⊆ φ '' smoothingArc ε₁ (-ε₂) := ho.over_right_subset hε₂'
  have e2 : crossSection b i a₂ ⊆ φ '' smoothingArc ε₁ (-ε₂) := hun.under_left_subset hε₁
  have e3 : crossSection b i a₂' ⊆ φ '' smoothingArc (-ε₁) ε₂ := hun.under_right_subset hε₁'
  have e4 : crossSection b i a₁ ⊆ φ '' smoothingArc (-ε₁) ε₂ := ho.over_left_subset hε₂
  have hρρ : Disjoint (φ '' smoothingArc ε₁ (-ε₂)) (φ '' smoothingArc (-ε₁) ε₂) := by
    have := disjoint_image_smoothingArc hφ ε₁ (-ε₂)
    rwa [neg_neg] at this
  have hdec := eq_union_smoothing_of_eq hb hu hne hP ho hun h1 h2
    (union_subset (union_subset (union_subset (e1.trans subset_union_left)
      (e2.trans subset_union_left)) (e3.trans subset_union_right))
      (e4.trans subset_union_right)) hin hout
  refine L'.sqrtSign_eq_of_handles_own (K := fun j : {j : Fin n // j ≠ i} => band b j)
    (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
    (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h))
    (hasSqrtOn_image_standardBall hu hne hφc hφ) (isCompact_standardBall.image hφc).isClosed
    (convex_standardBall.isPreconnected.image _ hφc.continuousOn) hne h₁ h₂ hττ
    (fun j => disjoint_band_ball hb hP' j.2 j.2)
    (fun j => (hb.pairwise_disjoint_band j.2).mono_right (strip_subset_band _ _ _ _))
    (fun j => (hb.pairwise_disjoint_band j.2).mono_right (strip_subset_band _ _ _ _))
    (isClosed_image_smoothingArc hφc hε₁ hε₂')
    (isConnected_image_smoothingArc hφc hε₁ hε₂').isPreconnected
    (image_mono (smoothingArc_subset_standardBall _ _))
    (isClosed_image_smoothingArc hφc hε₁' hε₂)
    (isConnected_image_smoothingArc hφc hε₁' hε₂).isPreconnected
    (image_mono (smoothingArc_subset_standardBall _ _)) hρρ e1 e2 e3 e4 ?_
  rw [hdec, union_assoc, union_union_union_comm, ← union_assoc]

/-- **The sign of a smoothing of a self-crossing**, for either smoothing: the same product as
for the link with the crossing. -/
theorem sqrtSign_smoothing_of_eq (hb : IsBandFamily I b) (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hun : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (L' : FramedLink I M)
    (hin : (L' : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β))
    (hout : bandSet b \ φ '' standardBall = (L' : Set M) \ φ '' standardBall) :
    L'.sqrtSign u = (∏ j : {j : Fin n // j ≠ i}, pieceSign u (band b j)) *
      pieceSign u (strip b i a₁' a₂ ∪ φ '' standardBall) *
      pieceSign u (strip b i a₂' (a₁ + 1) ∪ φ '' standardBall) := by
  rcases abs_eq_abs.mp (hα.trans ho.1.symm) with hα' | hα' <;>
    rcases abs_eq_abs.mp (hβ.trans hun.1.symm) with hβ' | hβ' <;> rw [hα', hβ'] at hin
  · exact sqrtSign_smoothing_join_aux hb hu hne hφc hφ hP ho hun h1 h2 L' hin hout
  · rw [neg_neg] at hin
    exact sqrtSign_smoothing_split_aux hb hu hne hφc hφ hP ho hun h1 h2 L' hin hout
  · rw [union_comm, neg_neg] at hin
    exact sqrtSign_smoothing_split_aux hb hu hne hφc hφ hP ho hun h1 h2 L' hin hout
  · rw [union_comm, neg_neg, neg_neg] at hin
    exact sqrtSign_smoothing_join_aux hb hu hne hφc hφ hP ho hun h1 h2 L' hin hout

end Triple

end Pieces

/-! ### The skein relations -/

section Relations

variable [IsManifold I ∞ M]

/-- **The three links of a skein triple have the same sign.**  A crossing and its two smoothings
differ inside a ball, on which the function has a continuous square root; the parts of the
three links outside the ball are the same handles, and the sign only depends on them. -/
theorem IsSkeinTriple.sqrtSign_eq {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (hu : Continuous u) (hne : ∀ x, u x ≠ 0) (h : IsSkeinTriple o Lp L0 Li) :
    L0.sqrtSign u = Lp.sqrtSign u ∧ Li.sqrtSign u = Lp.sqrtSign u := by
  obtain ⟨φ, ⟨hφs, -, hφ⟩, ⟨n, b, hb, hLp, hov, hun⟩, hP, h0, hi, hout0, houti⟩ := h
  have hφc : Continuous φ := hφs.continuous
  obtain ⟨i₁, a₁, a₁', ε₁, ho⟩ := hov.exists_isStripPiece hb hφ overStrip_injective
    fun p hp => overStrip_mem_standardBall hp
  obtain ⟨i₂, a₂, a₂', ε₂, hu'⟩ := hun.exists_isStripPiece hb hφ underStrip_injective
    fun p hp => underStrip_mem_standardBall hp
  rw [hLp] at hP hout0 houti
  rw [zeroSmoothing_inter_standardBall, image_union] at h0
  rw [inftySmoothing_inter_standardBall, image_union] at hi
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h0' : (L0 : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc (-1) 1 ∪ φ '' smoothingArc (-(-1)) (-1) := by rw [neg_neg]; exact h0
  by_cases hne' : i₁ = i₂
  · subst hne'
    obtain ⟨k, hk1, hk2⟩ := exists_int_shift hb hφ ho hu'
    have hu'' := hu'.add_int hb k
    rw [sqrtSign_crossing_of_eq hb hu hne hφc hφ hP ho hu'' hk1 hk2 Lp hLp,
      sqrtSign_smoothing_of_eq hb hu hne hφc hφ hP ho hu'' hk1 hk2 h1' h1 L0 h0' hout0,
      sqrtSign_smoothing_of_eq hb hu hne hφc hφ hP ho hu'' hk1 hk2 h1 h1 Li hi houti]
    exact ⟨rfl, rfl⟩
  · rw [sqrtSign_crossing_of_ne hb hu hne hφc hφ hP ho hu' hne' Lp hLp,
      sqrtSign_smoothing_of_ne hb hu hne hφc hφ hP ho hu' hne' h1' h1 L0 h0' hout0,
      sqrtSign_smoothing_of_ne hb hu hne hφc hφ hP ho hu' hne' h1 h1 Li hi houti]
    exact ⟨rfl, rfl⟩

/-- **A trivial component does not change the sign**: a trivial framed knot lies in a ball, on
which the function has a continuous square root. -/
theorem IsTrivialUnion.sqrtSign_eq {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (hu : Continuous u) (hne : ∀ x, u x ≠ 0) (h : IsTrivialUnion o L L') :
    L'.sqrtSign u = L.sqrtSign u := by
  obtain ⟨φ, ⟨hφs, -, hφ⟩, hdisj, hL'⟩ := h
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hLc : (L : Set M) = bandSet b := hL
  have hW : IsConnected (φ '' standardAnnulus) :=
    isConnected_standardAnnulus.image _ hφs.continuous.continuousOn
  have hWcl : IsClosed (φ '' standardAnnulus) :=
    (isCompact_standardAnnulus.image hφs.continuous).isClosed
  have hCW : ∀ i, Disjoint (band b i) (φ '' standardAnnulus) := by
    intro i
    rw [Set.disjoint_left]
    intro x hx hx'
    have hxL : x ∈ (L : Set M) := by
      rw [hLc, bandSet_eq_iUnion]
      exact mem_iUnion.mpr ⟨i, hx⟩
    exact Set.disjoint_left.mp hdisj (image_mono standardAnnulus_subset_standardBall hx') hxL
  rw [L'.sqrtSign_eq_of_union hb.isConnected_band (fun i => (hb.isCompact_band i).isClosed)
      hb.pairwise_disjoint_band hW hWcl hCW (by rw [hL', hLc, bandSet_eq_iUnion]),
    L.sqrtSign_eq_prod_band hb hLc,
    pieceSign_of_hasSqrtOn ((hasSqrtOn_image_standardBall hu hne hφs.continuous hφ).mono
      (image_mono standardAnnulus_subset_standardBall)), mul_one]

end Relations

/-! ### The sign as a functional on the skein module -/

namespace SkeinModule

variable [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The sign functional of the Kauffman bracket skein module.**  If `A + A⁻¹ = 1` and `u` is a
continuous complex function without zeros on the Hausdorff oriented manifold `M`, the sign of
framed links for `u` respects isotopy and both skein relations: the three links of a skein
triple have the same sign and `1 = A + A⁻¹`, and a trivial component does not change the sign
and `1 = -(A² + A⁻²)`.  So it induces a linear map from the skein module to the ring of
coefficients. -/
def sqrtSignHom (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : SkeinModule o R A →ₗ[R] R :=
  lift o R A (fun L => ((L.sqrtSign u : ℤ) : R))
    (fun L L' h => by rw [h.sqrtSign_eq hu hne])
    (fun Lp L0 Li h => by
      obtain ⟨h0, hi⟩ := h.sqrtSign_eq hu hne
      rw [h0, hi, smul_eq_mul, smul_eq_mul, ← add_mul, hA, one_mul])
    (fun L L' h => by
      have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h.sqrtSign_eq hu hne, smul_eq_mul]
      linear_combination (((L.sqrtSign u : ℤ) : R) * ((A : R) + ((A⁻¹ : Rˣ) : R) + 1)) * hA -
        (2 * ((L.sqrtSign u : ℤ) : R)) * hab)

/-- The sign functional sends the class of a framed link to its sign. -/
theorem sqrtSignHom_mk (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (L : FramedLink I M) :
    sqrtSignHom o R A u hu hne hA (mk o R A L) = ((L.sqrtSign u : ℤ) : R) :=
  lift_mk o R A _ _ _ _ L

end SkeinModule

/-! ### The sign character of the skein algebra of a surface -/

section Surface

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]

omit [T2Space M] in
/-- The empty link has sign `1`. -/
theorem FramedLink.sqrtSign_empty [IsManifold I ∞ M] [T2Space M] (u : M → ℂ) :
    (∅ : FramedLink I M).sqrtSign u = 1 := by
  rw [(∅ : FramedLink I M).sqrtSign_eq_prod (C := fun i : Fin 0 => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (by simp)]
  simp

omit [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] in
/-- **The sign of a stack.**  For a function on a thickened surface `F × ℝ` which does not
depend on the height, the sign of a stack of two framed links is the product of their signs. -/
theorem FramedLink.sqrtSign_stack [T2Space F] {u₀ : F → ℂ}
    (L₁ L₂ : FramedLink (IF.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (L₁.stack L₂).sqrtSign (fun p => u₀ p.1) =
      L₁.sqrtSign (fun p => u₀ p.1) * L₂.sqrtSign (fun p => u₀ p.1) := by
  obtain ⟨n, b, hb, hL⟩ := L₁.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L₂.exists_bands
  have h1 : (L₁ : Set (F × ℝ)) = bandSet b := hL
  have h2 : (L₂ : Set (F × ℝ)) = bandSet b' := hL'
  rw [L₁.sqrtSign_eq_prod_band hb h1, L₂.sqrtSign_eq_prod_band hb' h2,
    (L₁.stack L₂).sqrtSign_eq_prod_band (hb.stack hb')
      (by rw [bandSet_stack, FramedLink.coe_stack, h1, h2]), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : band (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
        fun i p => ((b' i p).1, Height.down (b' i p).2)) (Fin.castAdd n' i) =
        Prod.map id Height.up '' band b i := by
      unfold band
      rw [Fin.append_left, image_image]
      rfl
    rw [e]
    exact pieceSign_congr (hasSqrtOn_image_iff
      (continuous_id.prodMap Height.contDiff_up.continuous).continuousOn
      (Function.Injective.prodMap injective_id Height.injective_up).injOn (hb.isCompact_band i)
      fun _ _ => rfl)
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : band (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
        fun i p => ((b' i p).1, Height.down (b' i p).2)) (Fin.natAdd n i) =
        Prod.map id Height.down '' band b' i := by
      unfold band
      rw [Fin.append_right, image_image]
      rfl
    rw [e]
    exact pieceSign_congr (hasSqrtOn_image_iff
      (continuous_id.prodMap Height.contDiff_down.continuous).continuousOn
      (Function.Injective.prodMap injective_id Height.injective_down).injOn
      (hb'.isCompact_band i) fun _ _ => rfl)

namespace SkeinAlgebra

variable [T2Space F] (o : Manifold.Orientation IF F) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The sign character of the skein algebra of a surface.**  Let `u₀` be a continuous complex
function without zeros on the Hausdorff surface `F`, and let `A + A⁻¹ = 1`.  The homomorphism of
algebras from the skein algebra of `F` to the ring of coefficients which sends the class of a
framed link to `(-1) ^ k`, where `k` is the number of components of the link along which `u₀`
has no continuous square root.  It is the augmentation twisted by the class of `u₀` modulo `2`,
and it is not constant on knots when `u₀` winds an odd number of times along some curve. -/
def sqrtSignChar (u₀ : F → ℂ) (hu₀ : Continuous u₀) (hne : ∀ x, u₀ x ≠ 0)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : SkeinAlgebra o R A →ₐ[R] R :=
  AlgHom.ofLinearMap
    (SkeinModule.sqrtSignHom (thickenedOrientation o) R A (fun p => u₀ p.1)
      (hu₀.comp continuous_fst) (fun p => hne p.1) hA)
    (by rw [one_def, SkeinModule.sqrtSignHom_mk, FramedLink.sqrtSign_empty, Int.cast_one])
    (map_mul_of_forall_mk o R A _ fun L₁ L₂ => by
      rw [mk_mul_mk, SkeinModule.sqrtSignHom_mk, SkeinModule.sqrtSignHom_mk,
        SkeinModule.sqrtSignHom_mk, FramedLink.sqrtSign_stack, Int.cast_mul])

/-- The sign character sends the class of a framed link to its sign. -/
theorem sqrtSignChar_mk (u₀ : F → ℂ) (hu₀ : Continuous u₀) (hne : ∀ x, u₀ x ≠ 0)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (L : FramedLink (IF.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    sqrtSignChar o R A u₀ hu₀ hne hA (SkeinModule.mk (thickenedOrientation o) R A L) =
      ((L.sqrtSign (fun p => u₀ p.1) : ℤ) : R) :=
  SkeinModule.sqrtSignHom_mk (thickenedOrientation o) R A (fun p => u₀ p.1)
    (hu₀.comp continuous_fst) (fun p => hne p.1) hA L

end SkeinAlgebra

end Surface

end Skein
