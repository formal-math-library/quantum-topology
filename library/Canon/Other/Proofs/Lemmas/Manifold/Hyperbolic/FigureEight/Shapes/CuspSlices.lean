import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.CuspDepth
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.CornerImages
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.LocalHomeomorph

/-!
# Developing maps on the slices of equal depth

Round a point high in the cusp the places of one edge from infinity hold all tiles, and two of
their points of one depth with developed images on one vertical line are equal: seen along the
edge the sectors separate the places, and in one place the twist at a fixed weight at infinity is
injective on the projective classes of the other weights. So the horizontal coordinate of the
developing map of any positive shapes is locally injective on each slice of equal depth.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsPositive.eq_of_sameRay`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.exists_nhds_slice`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

/-- Points on one line from an ideal point have matrices that agree up to a factor and a multiple
of the null form of that point. -/
theorem exists_smul_add_of_base_eq {g : SL(2, ℂ)} {p q : UpperHalfSpace3}
    (h : (g • p).base = (g • q).base) {v : Fin 2 → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hv : (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = s • ![1, 0]) :
    ∃ κ > (0 : ℝ), ∃ c : ℝ,
      p.toHermitian = κ • q.toHermitian + c • vecMulVec v (star v) := by
  set a := g • p with ha
  set b := g • q with hb
  set e : ℝ := (a.height ^ 2 - b.height ^ 2) / a.height with he
  have hab : a.toHermitian = (b.height / a.height) • b.toHermitian +
      e • vecMulVec ![1, 0] (star ![1, 0]) := by
    have h1 : (a.height : ℂ) ≠ 0 := by exact_mod_cast a.height_pos.ne'
    have h2 : (b.height : ℂ) ≠ 0 := by exact_mod_cast b.height_pos.ne'
    have hE : vecMulVec ![(1 : ℂ), 0] (star ![1, 0]) = !![1, 0; 0, 0] := by
      ext k l
      rw [vecMulVec_apply]
      fin_cases k <;> fin_cases l <;> simp
    rw [hE]
    ext k l
    fin_cases k <;> fin_cases l <;> simp [toHermitian, h, he] <;> field_simp <;> ring
  have hp : p = g⁻¹ • a := (inv_smul_smul g p).symm
  have hq : q = g⁻¹ • b := (inv_smul_smul g q).symm
  have hline : vecMulVec ((g⁻¹ : SL(2, ℂ)).1 *ᵥ ![1, 0]) (star ((g⁻¹ : SL(2, ℂ)).1 *ᵥ ![1, 0])) =
      (Complex.normSq s)⁻¹ • vecMulVec v (star v) := by
    have hgv : (g⁻¹ : SL(2, ℂ)).1 *ᵥ ![1, 0] = s⁻¹ • v := by
      rw [eq_inv_smul_iff₀ hs, ← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mulVec]
    rw [hgv]
    ext k l
    simp [vecMulVec_apply, Complex.normSq_eq_conj_mul_self, Complex.ofReal_inv]
    ring
  refine ⟨b.height / a.height, div_pos b.height_pos a.height_pos,
    e * (Complex.normSq s)⁻¹, ?_⟩
  conv_lhs => rw [hp]
  conv_rhs => rw [hq]
  rw [toHermitian_smul a g⁻¹, toHermitian_smul b g⁻¹, hab, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hline, smul_smul]

namespace FigureEight.Parameters

open EisensteinInt IdealTetrahedron
open scoped QuadraticAlgebra

variable {P : Parameters}

/-- Two points of places round an edge with one weight at an end of the edge, whose images lie on
one line from that end, are equal. -/
theorem IsPositive.eq_of_sameRay (hs : P.IsPositive) {c : Fin 2} {e : Fin 6 → Fin 4}
    (he : ∀ m, e m = (cycleEdge c m).1 ∨ e m = (cycleEdge c m).2) {v : Fin 2 → ℂ}
    (hv : ∀ m, ∃ s : ℂ, P.placeVector c m (e m) = s • v) {x y : UpperHalfSpace3} {n m : Fin 6}
    (hx : x ∈ tile (place c n)) (hy : y ∈ tile (place c m)) {r : ℝ}
    (hxr : ∀ k, x ∈ tile (place c k) → placeWeights c k x (e k) = r)
    (hyr : ∀ k, y ∈ tile (place c k) → placeWeights c k y (e k) = r)
    (h : ∃ κ > (0 : ℝ), ∃ t : ℝ, (P.developing x).toHermitian =
      κ • (P.developing y).toHermitian + t • vecMulVec v (star v)) : x = y := by
  have hP := hs.toIsRiley
  have hform : ∀ n m, x ∈ tile (place c n) → y ∈ tile (place c m) → ∃ κ > (0 : ℝ), ∃ t : ℝ,
      nullSum (P.placeVector c n) (P.twistedWeights c n x) =
        κ • nullSum (P.placeVector c m) (P.twistedWeights c m y) + t • vecMulVec v (star v) := by
    intro n m hn hm
    obtain ⟨a1, a2, ea⟩ := exists_developing_eq hP hn
    obtain ⟨b1, b2, eb⟩ := exists_developing_eq hP hm
    obtain ⟨κ, hκ, t, ht⟩ := h
    rw [ea, eb, toHermitian_formPoint (isHermitian_nullSum _ _) a1 a2,
      toHermitian_formPoint (isHermitian_nullSum _ _) b1 b2, smul_smul] at ht
    have h' := congrArg (fun K => √(nullSum (P.placeVector c n)
      (P.twistedWeights c n x)).det.re • K) ht
    simp only [smul_inv_smul₀ (Real.sqrt_pos.2 a2).ne', smul_add, smul_smul] at h'
    exact ⟨_, mul_pos (Real.sqrt_pos.2 a2) (mul_pos hκ (inv_pos.2 (Real.sqrt_pos.2 b2))), _, h'⟩
  have hne : ∀ k, ∃ s : ℂ, s ≠ 0 ∧ P.placeVector c k (e k) = s • v := fun k => by
    obtain ⟨s, hk⟩ := hv k
    refine ⟨s, fun h0 => (linearIndependent_nullForm hs c k).ne_zero (e k) ?_, hk⟩
    ext a b
    simp [hk, h0, vecMulVec_apply]
  have same : ∀ n, x ∈ tile (place c n) → y ∈ tile (place c n) → x = y := by
    intro n hn hm
    obtain ⟨κ, hκ, t, ht⟩ := hform n n hn hm
    obtain ⟨s, hs0, hse⟩ := hne n
    set w := P.twistedWeights c n x with hw
    set w' := P.twistedWeights c n y with hw'
    set t' := t * (Complex.normSq s)⁻¹ with ht'
    have hz : nullSum (P.placeVector c n)
        (fun k => w k - κ * w' k - Pi.single (M := fun _ => ℝ) (e n) t' k) = 0 := by
      have hsingle : nullSum (P.placeVector c n) (Pi.single (M := fun _ => ℝ) (e n) t') =
          t • vecMulVec v (star v) := by
        have hn2 : (Complex.normSq s : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hs0).ne'
        rw [nullSum, Finset.sum_eq_single_of_mem (e n) (Finset.mem_univ _) fun k _ hk => by
          simp [hk], Pi.single_eq_same, hse]
        ext a b
        simp [vecMulVec_apply, ht']
        rw [Complex.normSq_eq_conj_mul_self] at hn2 ⊢
        have hc : conj s ≠ 0 := (map_ne_zero _).2 hs0
        field_simp
      have hsub : ∀ f g : Fin 4 → ℝ, nullSum (P.placeVector c n) (fun k => f k - g k) =
          nullSum (P.placeVector c n) f - nullSum (P.placeVector c n) g := fun f g => by
        simp [nullSum, sub_smul]
      rw [hsub (fun k => w k - κ * w' k), hsub w, nullSum_smul_weights, hsingle, ht]
      abel
    have hcoef := Fintype.linearIndependent_iff.1 (linearIndependent_nullForm hs c n) _ hz
    obtain ⟨hu, hxu⟩ := weightsAt_of_mem hn
    obtain ⟨hu', hyu⟩ := weightsAt_of_mem hm
    rw [← hxu, ← hyu, eq_of_weightTwist_eq_mul (P.shift_neg (cycleTile n))
      hu.mem_stdSimplex hu'.mem_stdSimplex hκ fun k hk => ?_]
    have hke : k ≠ e n := fun h0 => hk (by
      rw [h0]
      exact (hxr n hn).trans (hyr n hm).symm)
    have := hcoef k
    simp [hke] at this
    exact sub_eq_zero.1 this
  obtain ⟨wx, zx⟩ := twistedWeights_spec (P := P) hx
  obtain ⟨wy, zy⟩ := twistedWeights_spec (P := P) hy
  obtain ⟨rx, hrx, planex⟩ := exists_planeImage hP c n
  obtain ⟨ry, hry, planey⟩ := exists_planeImage hP c m
  obtain ⟨κ, hκ, t, hMN⟩ := hform n m hx hy
  set α := P.twistedWeights c n x (backCusp c n) with hα
  set β := rx * P.twistedWeights c n x (frontCusp c n) with hβ
  set α' := κ * P.twistedWeights c m y (backCusp c m) with hα'
  set β' := κ * (ry * P.twistedWeights c m y (frontCusp c m)) with hβ'
  have hα0 : 0 ≤ α := wx.nonneg _
  have hβ0 : 0 ≤ β := mul_nonneg hrx.le (wx.nonneg _)
  have hα0' : 0 ≤ α' := mul_nonneg hκ.le (wy.nonneg _)
  have hβ0' : 0 ≤ β' := mul_nonneg hκ.le (mul_nonneg hry.le (wy.nonneg _))
  have hline : v 0 * conj (v 1) - P.edgeEnd c * (v 1 * conj (v 1)) = 0 := by
    obtain ⟨s, hs0, hse⟩ := hne n
    have hzero : P.transverse c (s • v) = 0 := by
      rw [← hse]
      rcases he n with h0 | h0 <;> rw [h0]
      exacts [(transverse_edge hP c n).1, (transverse_edge hP c n).2]
    rw [transverse_smul, mul_eq_zero, or_iff_right (by simpa using hs0)] at hzero
    rw [← hzero, transverse]
    ring
  have heq : (α : ℂ) * P.ray c n + (β : ℂ) * P.ray c (n + 1) =
      (α' : ℂ) * P.ray c m + (β' : ℂ) * P.ray c (m + 1) := by
    have e0 := planex (P.twistedWeights c n x)
    rw [hMN] at e0
    simp [vecMulVec_apply] at e0
    rw [hα, hβ, hα', hβ']
    have e1 := planey (P.twistedWeights c m y)
    push_cast at e1 ⊢
    linear_combination -e0 + (κ : ℂ) * e1 + (t : ℂ) * hline
  have backx : α = 0 → placeWeights c n x (backCusp c n) = 0 := (zx _).1
  have backy : α' = 0 → placeWeights c m y (backCusp c m) = 0 := fun h0 =>
    (zy _).1 ((mul_eq_zero.1 h0).resolve_left hκ.ne')
  have frontx : β = 0 → placeWeights c n x (frontCusp c n) = 0 := fun h0 =>
    (zx _).1 ((mul_eq_zero.1 h0).resolve_left hrx.ne')
  by_cases h1 : m = n
  · subst h1
    exact same _ hx hy
  by_cases h2 : m = n + 1
  · subst h2
    have hturn := hs.im_conj_ray_mul_pos c n
    have hturn' := hs.im_conj_ray_mul_pos c (n + 1)
    have e := congrArg (fun z => (conj (P.ray c (n + 1)) * z).im) heq
    simp at e hturn hturn'
    have hα1 : α = 0 := by nlinarith
    exact same _ (mem_place_next hx (backx hα1)).1 hy
  by_cases h3 : n = m + 1
  · subst h3
    have hturn := hs.im_conj_ray_mul_pos c m
    have hturn' := hs.im_conj_ray_mul_pos c (m + 1)
    have e := congrArg (fun z => (conj (P.ray c (m + 1)) * z).im) heq
    simp at e hturn hturn'
    have hα1 : α' = 0 := by nlinarith
    exact same _ hx (mem_place_next hy (backy hα1)).1
  · obtain ⟨hα1, hβ1⟩ := hs.eq_zero_of_sector_overlap h1 h2 h3 hα0 hβ0 hα0' hβ0' heq
    exact same _ (mem_place_of_edge hx (backx hα1) (frontx hβ1) m) hy

/-- The places of a cycle are distinct. -/
theorem cycleElt_injective : ∀ c m m', cycleTile m = cycleTile m' →
    cycleElt pairingMatrix c m = cycleElt pairingMatrix c m' ∨
      cycleElt pairingMatrix c m = -cycleElt pairingMatrix c m' → m = m' := by
  decide +kernel

/-- Round a point above height two, two points of one depth whose images under the developing map
of positive shapes have one horizontal coordinate are equal. -/
theorem exists_nhds_slice {x : UpperHalfSpace3} (hx : 2 < x.height) :
    ∃ U ∈ 𝓝 x, ∀ P : Parameters, P.IsPositive → ∀ y ∈ U, ∀ z ∈ U, depth y = depth z →
      (P.developing y).base = (P.developing z).base → y = z := by
  obtain ⟨n₀, j₀, i, a, u, hu, ha, -, -, hxu⟩ := exists_heavyCorner hx
  obtain ⟨l, hla, hl⟩ : ∃ l, l ≠ a ∧ u l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu.ne_one a ((Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun l _ hl =>
      hall l hl).symm.trans hu.sum_eq_one)
  obtain ⟨c, n, hn, hedge⟩ := exists_cycleEdge i a l (Ne.symm hla)
  subst hn
  have ha0 : u a ≠ 0 := by linarith
  obtain ⟨hk1, hl1⟩ : u (cycleEdge c n).1 ≠ 0 ∧ u (cycleEdge c n).2 ≠ 0 := by
    rcases hedge with h | h <;> simp [h, ha0, hl]
  -- the end of the edge at infinity
  obtain ⟨side, hside, hsa⟩ : ∃ side : Fin 4 × Fin 4 → Fin 4,
      (side = Prod.fst ∨ side = Prod.snd) ∧ side (cycleEdge c n) = a := by
    rcases hedge with h | h
    exacts [⟨_, Or.inl rfl, by simp [h]⟩, ⟨_, Or.inr rfl, by simp [h]⟩]
  set e : Fin 6 → Fin 4 := fun m => side (cycleEdge c m) with hedef
  have he : ∀ m, e m = (cycleEdge c m).1 ∨ e m = (cycleEdge c m).2 := fun m => by
    rcases hside with h | h <;> simp [hedef, h]
  set γ := toGroup (cuspShift n₀ j₀) * cornerWord groupPairing (cycleTile n) a with hγ
  set δ := γ * (cycleElt groupPairing c n)⁻¹ with hδ
  -- at the point all places of the cycle have weight above a half at that end
  have hxw : ∀ m, δ⁻¹ • x ∈ tile (place c m) → placeWeights c m (δ⁻¹ • x) (e m) = u a := by
    intro m hm
    obtain ⟨hu', hxm⟩ := weightsAt_of_mem hm
    have heq : (δ * cycleElt groupPairing c m) •
        develop (cycleTile m) (placeWeights c m (δ⁻¹ • x)) = γ • develop (cycleTile n) u := by
      rw [← hxu, mul_smul]
      exact (congrArg (δ • ·) hxm).trans (smul_inv_smul δ x)
    obtain ⟨m', hm', hmm, h1, h2⟩ := exists_cycleEdge_at γ _ hu hu' hk1 hl1 heq
    obtain rfl : m = m' := by
      refine (cycleElt_injective c m' m hm' ?_).symm
      have h3 : toGroup (cycleElt rileyPairing c m) = toGroup (cycleElt rileyPairing c m') := by
        rw [toGroup_cycleElt, toGroup_cycleElt]
        exact mul_left_cancel hmm
      simpa only [coe_cycleElt] using eq_or_eq_neg_of_toGroup_eq h3
    rw [← hsa]
    rcases hside with h | h <;> simp only [hedef, h]
    exacts [h1, h2]
  -- near the point
  set bad := fun m => tile (δ * cycleElt groupPairing c m, cycleTile m) ∩
    {y | weightsAt (cycleTile m) ((δ * cycleElt groupPairing c m)⁻¹ • y) (e m) ≤ 1 / 2}
  have hbad : ∀ m, IsClosed (bad m) := fun m =>
    (continuousOn_pi.1 (continuousOn_weightsAt (δ * cycleElt groupPairing c m, cycleTile m))
      (e m)).preimage_isClosed_of_isClosed (isClosed_tile _) isClosed_Iic
  have hshiftw : ∀ m y, y ∈ tile (δ * cycleElt groupPairing c m, cycleTile m) ↔
      δ⁻¹ • y ∈ tile (place c m) := fun m y => by
    simp only [tile, place, mem_image, mul_smul, eq_inv_smul_iff]
  have hweq : ∀ m y, weightsAt (cycleTile m) ((δ * cycleElt groupPairing c m)⁻¹ • y) =
      placeWeights c m (δ⁻¹ • y) := fun m y => by
    rw [placeWeights, _root_.mul_inv_rev, mul_smul]
  refine ⟨{y | ∀ t, y ∈ tile t → x ∈ tile t} ∩ (⋃ m, bad m)ᶜ,
    ((isOpen_tileStar x).inter (isClosed_iUnion_of_finite hbad).isOpen_compl).mem_nhds
      ⟨fun t ht => ht, fun hm => ?_⟩, fun P hP y hy z hz hd hb => ?_⟩
  · obtain ⟨m, hm1, hm2⟩ := mem_iUnion.1 hm
    rw [mem_ofPred_eq, hweq, hxw m ((hshiftw m x).1 hm1)] at hm2
    linarith
  have hR := hP.toIsRiley
  -- all tiles near the point are places of the cycle, and give the depth
  have key : ∀ y ∈ {y | ∀ t, y ∈ tile t → x ∈ tile t} ∩ (⋃ m, bad m)ᶜ,
      (∃ m, δ⁻¹ • y ∈ tile (place c m)) ∧ ∀ m, δ⁻¹ • y ∈ tile (place c m) →
        placeWeights c m (δ⁻¹ • y) (e m) = 1 - depth y := by
    rintro y ⟨hy, hyb⟩
    refine ⟨?_, fun m hm => ?_⟩
    · obtain ⟨⟨γ', j⟩, ht⟩ := exists_mem_tile y
      obtain ⟨u', hu', hx'⟩ := hy _ ht
      obtain ⟨m, hm, hm', -⟩ := exists_cycleEdge_at γ γ' hu hu' hk1 hl1 (hx'.trans hxu)
      exact ⟨m, (hshiftw m y).1 (by rw [hm, ← hm']; exact ht)⟩
    · obtain ⟨hw, hxm⟩ := weightsAt_of_mem hm
      have hlt : 1 / 2 < placeWeights c m (δ⁻¹ • y) (e m) := not_le.1 fun hle =>
        hyb (mem_iUnion.2 ⟨m, (hshiftw m y).2 hm, by rwa [mem_ofPred_eq, hweq]⟩)
      have := depth_eq_of_half_lt (δ * cycleElt groupPairing c m) (cycleTile m) hw hlt
      rw [mul_smul, show cycleElt groupPairing c m • develop (cycleTile m) _ = δ⁻¹ • y from hxm,
        smul_inv_smul] at this
      simp only [placeWeights, place] at this ⊢
      linarith
  obtain ⟨⟨m₁, hm₁⟩, hyw⟩ := key y hy
  obtain ⟨⟨m₂, hm₂⟩, hzw⟩ := key z hz
  -- the line at infinity of the positive shapes
  obtain ⟨v, hv⟩ : ∃ v, ∀ m, ∃ s : ℂ, P.placeVector c m (e m) = s • v := by
    rcases hside with h | h
    exacts [⟨_, fun m => by simp only [hedef, h]; exact (exists_placeVector_edge hR c m).1⟩,
      ⟨_, fun m => by simp only [hedef, h]; exact (exists_placeVector_edge hR c m).2⟩]
  obtain ⟨g₀, hg₀, hT⟩ := hR.exists_holonomy_cuspShift n₀ j₀
  set G := g₀ * cornerWord P.pairing (cycleTile n) a * (cycleElt P.pairing c n)⁻¹ with hG
  have hhol : P.holonomy δ = toIsometryEquiv G := by
    rw [hδ, hγ, map_mul, map_mul, map_inv, hT, hR.holonomy_cornerWord, holonomy_cycleElt hR,
      ← map_inv, ← map_mul, ← map_mul]
  obtain ⟨s, hs, hGv⟩ : ∃ s : ℂ, s ≠ 0 ∧
      (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = s • ![1, 0] := by
    obtain ⟨t, ht⟩ := hv n
    obtain ⟨c₀, hc₀, hcw⟩ := hR.exists_cornerWord_mulVec (cycleTile n) a
    have h00 : g₀ 0 0 ≠ 0 := fun h => by
      have := g₀.det_coe
      rw [Matrix.det_fin_two, h, hg₀] at this
      simp at this
    have hbig : (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ P.placeVector c n (e n) =
        (c₀ * g₀ 0 0) • ![1, 0] := by
      rw [hG, placeVector, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel_right, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
        show e n = a from hsa, hcw]
      ext k
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, hg₀, mul_comm]
    rw [ht, Matrix.mulVec_smul] at hbig
    have ht0 : t ≠ 0 := fun h0 => by
      have := congrFun hbig 0
      simp [h0, hc₀, h00] at this
    exact ⟨t⁻¹ * (c₀ * g₀ 0 0), mul_ne_zero (inv_ne_zero ht0) (mul_ne_zero hc₀ h00), by
      rw [mul_smul, ← hbig, inv_smul_smul₀ ht0]⟩
  have himg : ∀ y, P.developing y = G • P.developing (δ⁻¹ • y) := fun y => by
    conv_lhs => rw [← smul_inv_smul δ y, developing_smul hR, hhol]
    rfl
  rw [himg y, himg z] at hb
  exact MulAction.injective δ⁻¹ (hP.eq_of_sameRay he hv hm₁ hm₂ hyw
    (fun k hk => by rw [hzw k hk, hd]) (exists_smul_add_of_base_eq hb hs hGv))

end FigureEight.Parameters

end Canon.UpperHalfSpace3

end
