/-
The two-colouring of the complement of a normal curve of an ideal triangulation, glued from the
sign functions of the faces.
-/
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.NormalSign.FaceSign
import Canon.Lemmas.Surface.NormalSign.IntervalFlips

/-!
# The two-colouring of the complement of a normal curve

Let `C` be a normal curve of an ideal triangulation whose numbers on the edges come from corner
numbers `x`, the number on a side being the sum of the numbers at its two ends, and let `c` be a
colour of the faces, modulo `2`, such that across every glued side the colour of the face plus
the corner number at the glued corner is the same on the two sides.  Then the complement of `C`
has a two-colouring: a locally constant function with the values `1` and `-1` off `C` which
takes both values near every point of `C`.

Every face carries a sign function of its own, the product of the signs of the arcs of `C` in
that face (`Surface.IdealTriangulation.IsNormalSystem.exists_faceSign`), with the value
`(-1) ^ x f j` near the corner at the start of side `j`.  Along a glued side the two face signs,
each multiplied by the colour of its face, are step functions with the same jumps, the points of
`C` on the side, and they agree near one end by the hypothesis on `c`; so they agree on the side
(`Surface.eqOn_of_flips`).  The corrected face signs therefore glue to a function on the
surface, which is continuous off `C` because the surface carries the quotient topology of the
faces.

## Main results

* `Surface.IdealTriangulation.IsNormalCurve.exists_colouring`: the two-colouring of the
  complement of a normal curve with a coloured system of corner numbers.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

/-- Multiplying a function which takes the values `1` and `-1` on a set by a sign keeps both
values. -/
theorem exists_mul_eq_one_and_exists_mul_eq_neg_one {α : Type*} {A : Set α} {s : α → ℝ} {e : ℝ}
    (he : e = 1 ∨ e = -1) (h : (∃ u ∈ A, s u = 1) ∧ ∃ u ∈ A, s u = -1) :
    (∃ u ∈ A, e * s u = 1) ∧ ∃ u ∈ A, e * s u = -1 := by
  obtain ⟨⟨u, hu, h1⟩, v, hv, h2⟩ := h
  rcases he with rfl | rfl
  · exact ⟨⟨u, hu, by rw [h1, one_mul]⟩, v, hv, by rw [h2, one_mul]⟩
  · exact ⟨⟨v, hv, by rw [h2]; norm_num⟩, u, hu, by rw [h1]; norm_num⟩

/-- Two natural numbers with the same class modulo `2` give the same power of `-1`. -/
theorem neg_one_pow_eq_of_natCast_eq {p q : ℕ} (h : (p : ZMod 2) = q) :
    (-1 : ℝ) ^ p = (-1) ^ q := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := q),
    (ZMod.natCast_eq_natCast_iff' p q 2).1 h]

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- The two-colouring of the complement of a normal curve.  Let the numbers `k` of the normal
curve `C` on the edges come from corner numbers `x`, and let `c` colour the faces modulo `2` so
that `c f + x f j = c g + x g (l + 1)` whenever side `j` of `f` is glued to side `l` of `g`
(the start of the one is glued to the end of the other).  Then there is a function with the
values `1` and `-1` off `C`, continuous there, which takes both values in every neighbourhood of
every point of `C`. -/
theorem IsNormalCurve.exists_colouring [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {C : Set S} {k : E → ℤ} (hC : lam.IsNormalCurve C k)
    (x : F → Fin 3 → ℕ) (hk : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (c : F → ZMod 2)
    (hc : ∀ f j g l, (f, j) ≠ (g, l) → lam.side f j = lam.side g l →
      c f + x f j = c g + x g (l + 1)) :
    ∃ ε : S → ℝ, ContinuousOn ε Cᶜ ∧ (∀ p ∉ C, ε p = 1 ∨ ε p = -1) ∧
      ∀ p ∈ C, ∀ W ∈ 𝓝 p, (∃ q ∈ W \ C, ε q = 1) ∧ ∃ q ∈ W \ C, ε q = -1 := by
  obtain ⟨n, γ, hn, rfl, hkC⟩ := hC
  -- cut structures and face signs
  have hcs : ∀ i, ∃ (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ), lam.IsCutStructure (γ i) m t f a b y := fun i =>
    IsEdgeTransverse.exists_isCutStructure h (hn.contMDiff i) (hn.periodic i)
      (hn.isEdgeTransverse i) (hn.exists_mem_edgeSet i)
  choose m t f a b y hcs using hcs
  choose s N hs_cont hs_pm hs_both hN hs0 hs1 hs_flip using
    fun f' => hn.exists_faceSign hcs f'
  -- the corner numbers of the face signs are the given ones
  have hsum : ∀ f' j, N f' j + N f' (j + 1) = x f' j + x f' (j + 1) := by
    intro f' j
    have h1 := hN f' j
    rw [lam.ncard_sideParams] at h1
    have h2 := hkC (lam.side f' j)
    rw [hk f' j] at h2
    have h3 : ((N f' j + N f' (j + 1) : ℕ) : ℤ) = ((x f' j + x f' (j + 1) : ℕ) : ℤ) := by
      rw [← h1]
      push_cast
      linarith
    exact_mod_cast h3
  have hNx : ∀ f' j, N f' j = x f' j := by
    intro f' j
    have e0 := hsum f' 0
    have e1 := hsum f' 1
    have e2 := hsum f' 2
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h12 : (1 : Fin 3) + 1 = 2 := rfl
    have h20 : (2 : Fin 3) + 1 = 0 := rfl
    rw [h01] at e0
    rw [h12] at e1
    rw [h20] at e2
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hcontSide : ∀ j : Fin 3, Continuous (sideAt j) := fun j => by
    refine continuous_pi fun i => ?_
    simp only [sideAt]
    split_ifs <;> fun_prop
  have he : ∀ f' : F, (-1 : ℝ) ^ (c f').val = 1 ∨ (-1 : ℝ) ^ (c f').val = -1 := fun f' =>
    neg_one_pow_eq_or ℝ _
  have hmemP : ∀ (f' : F) (j : Fin 3) (u : ℝ), u ∈ lam.sideParams (⋃ i, range (γ i)) f' j ↔
      sideAt j u ∈ {x | ∃ hx : x ∈ idealTriangle,
        lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)} := fun f' j u => by
    rw [sideParams_eq_setOf_sideAt_mem]
    rfl
  -- the face signs, corrected by the colours of the faces, agree along every glued side
  have hglue : ∀ (f' g' : F) (j l : Fin 3), (f', j) ≠ (g', l) → lam.side f' j = lam.side g' l →
      ∀ u ∈ Ioo (0 : ℝ) 1 \ lam.sideParams (⋃ i, range (γ i)) f' j,
        (-1 : ℝ) ^ (c f').val * s f' (sideAt j u) =
          (-1 : ℝ) ^ (c g').val * s g' (sideAt l (1 - u)) := by
    intro f' g' j l hne hside
    have hmapf : ∀ u ∈ Ioo (0 : ℝ) 1 \ lam.sideParams (⋃ i, range (γ i)) f' j,
        sideAt j u ∈ idealTriangle \ {x | ∃ hx : x ∈ idealTriangle,
          lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)} := fun u hu =>
      ⟨sideAt_mem j hu.1.1 hu.1.2, fun hmem => hu.2 ((hmemP f' j u).2 hmem)⟩
    have hmapg : ∀ u ∈ Ioo (0 : ℝ) 1 \ lam.sideParams (⋃ i, range (γ i)) f' j,
        sideAt l (1 - u) ∈ idealTriangle \ {x | ∃ hx : x ∈ idealTriangle,
          lam.faceMap g' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)} := fun u hu => by
      have h0 : 0 < 1 - u := by linarith [hu.1.2]
      have h1 : 1 - u < 1 := by linarith [hu.1.1]
      exact ⟨sideAt_mem l h0 h1, fun hmem => hu.2 ((sideParams_opposite hne hside).1
        ((hmemP g' l (1 - u)).2 hmem))⟩
    refine eqOn_of_flips (f := fun u => (-1 : ℝ) ^ (c f').val * s f' (sideAt j u))
      (g := fun u => (-1 : ℝ) ^ (c g').val * s g' (sideAt l (1 - u)))
      (IsNormalSystem.finite_sideParams hcs f' j) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact continuousOn_const.mul ((hs_cont f').comp (hcontSide j).continuousOn hmapf)
    · exact continuousOn_const.mul ((hs_cont g').comp
        ((hcontSide l).comp (continuous_const.sub continuous_id)).continuousOn hmapg)
    · intro u hu
      rcases he f' with h1 | h1 <;> rcases hs_pm f' _ (hmapf u hu) with h2 | h2 <;>
        simp only [h1, h2] <;> norm_num
    · intro u hu
      rcases he g' with h1 | h1 <;> rcases hs_pm g' _ (hmapg u hu) with h2 | h2 <;>
        simp only [h1, h2] <;> norm_num
    · intro τ hτ W hW
      exact exists_mul_eq_one_and_exists_mul_eq_neg_one (he f') (hs_flip f' j τ hτ W hW)
    · intro τ hτ W hW
      have hτ' : 1 - τ ∈ lam.sideParams (⋃ i, range (γ i)) g' l :=
        (sideParams_opposite hne hside).2 hτ
      have hW' : (fun u : ℝ => 1 - u) ⁻¹' W ∈ 𝓝 (1 - τ) :=
        (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using hW)
      have key : ∀ v : ℝ,
          (∃ u ∈ (fun u : ℝ => 1 - u) ⁻¹' W ∩
            (Ioo 0 1 \ lam.sideParams (⋃ i, range (γ i)) g' l), s g' (sideAt l u) = v) →
          ∃ u ∈ W ∩ (Ioo 0 1 \ lam.sideParams (⋃ i, range (γ i)) f' j),
            s g' (sideAt l (1 - u)) = v := by
        rintro v ⟨u, ⟨huW, hu01, huP⟩, hu⟩
        refine ⟨1 - u, ⟨huW, ⟨by linarith [hu01.2], by linarith [hu01.1]⟩, fun hP => huP ?_⟩,
          by rw [sub_sub_cancel]; exact hu⟩
        have := (sideParams_opposite hne hside).2 hP
        rwa [sub_sub_cancel] at this
      obtain ⟨h1, h2⟩ := hs_flip g' l (1 - τ) hτ' _ hW'
      exact exists_mul_eq_one_and_exists_mul_eq_neg_one (he g') ⟨key 1 h1, key (-1) h2⟩
    · obtain ⟨δ₁, hδ₁, h1⟩ := hs0 f' j
      obtain ⟨δ₂, hδ₂, h2⟩ := hs1 g' l
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu => ?_⟩
      have hu1 : u ∈ Ioo 0 δ₁ := ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
      have hu2 : 1 - u ∈ Ioo (1 - δ₂) 1 :=
        ⟨by linarith [lt_of_lt_of_le hu.2 (min_le_right δ₁ δ₂)], by linarith [hu.1]⟩
      change (-1 : ℝ) ^ (c f').val * s f' (sideAt j u) =
        (-1 : ℝ) ^ (c g').val * s g' (sideAt l (1 - u))
      rw [h1 u hu1, h2 (1 - u) hu2, ← pow_add, ← pow_add, hNx, hNx]
      refine neg_one_pow_eq_of_natCast_eq ?_
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hc f' j g' l hne hside
  -- so they are well defined on the surface off the curve
  have hwd : ∀ (f' g' : F) (z w : idealTriangle), lam.faceMap f' z = lam.faceMap g' w →
      lam.faceMap f' z ∉ ⋃ i, range (γ i) →
      (-1 : ℝ) ^ (c f').val * s f' z = (-1 : ℝ) ^ (c g').val * s g' w := by
    intro f' g' z w heq hz
    rcases lam.faceMap_eq_faceMap_iff.1 heq with ⟨rfl, rfl⟩ | ⟨j, l, hne, hside, hzj, hwl, -, h2⟩
    · rfl
    · have hsp : lam.IsSidePoint f' j ((z : Fin 3 → ℝ) (j + 1)) (lam.faceMap f' z) :=
        ⟨z, hzj, rfl, rfl⟩
      have hw1 : (w : Fin 3 → ℝ) (l + 1) = 1 - (z : Fin 3 → ℝ) (j + 1) := by
        have hsum := idealTriangle_sum z.2 j
        have h2' : (w : Fin 3 → ℝ) (l + 1) = (z : Fin 3 → ℝ) j := h2
        have hzj' : (z : Fin 3 → ℝ) (j + 2) = 0 := hzj
        rw [h2']
        linarith
      have hzeq : (z : Fin 3 → ℝ) = sideAt j ((z : Fin 3 → ℝ) (j + 1)) := eq_sideAt z.2 hzj
      have hweq : (w : Fin 3 → ℝ) = sideAt l (1 - (z : Fin 3 → ℝ) (j + 1)) := by
        rw [← hw1]
        exact eq_sideAt w.2 hwl
      rw [hzeq, hweq]
      refine hglue f' g' j l hne hside _ ⟨⟨hsp.pos_lt_one.1, hsp.pos_lt_one.2⟩, ?_⟩
      rintro ⟨p, hp, hsp'⟩
      exact hz (hsp'.eq hsp ▸ hp)
  -- the curve is closed
  have := lam.t2Space
  have hclosed : IsClosed (⋃ i, range (γ i)) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← (hn.periodic i).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hn.contMDiff i).continuous).isClosed
  -- the colouring
  choose rf rx hr using lam.exists_faceMap_eq
  have hε : ∀ (f' : F) (z : idealTriangle), lam.faceMap f' z ∉ ⋃ i, range (γ i) →
      (-1 : ℝ) ^ (c (rf (lam.faceMap f' z))).val *
          s (rf (lam.faceMap f' z)) (rx (lam.faceMap f' z)) =
        (-1 : ℝ) ^ (c f').val * s f' z := fun f' z hz =>
    hwd _ f' _ z (hr _) (by rw [hr]; exact hz)
  have hoff : ∀ (f' : F) (z : idealTriangle), lam.faceMap f' z ∉ ⋃ i, range (γ i) →
      (z : Fin 3 → ℝ) ∈ idealTriangle \ {x | ∃ hx : x ∈ idealTriangle,
        lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)} := fun f' z hz =>
    ⟨z.2, fun ⟨_, hmem⟩ => hz hmem⟩
  refine ⟨fun p => (-1 : ℝ) ^ (c (rf p)).val * s (rf p) (rx p), ?_, ?_, ?_⟩
  · -- continuity off the curve, face by face
    rw [continuousOn_open_iff hclosed.isOpen_compl]
    intro V hV
    rw [lam.isOpen_iff_faceMap]
    intro f'
    have hO : IsOpen {z : idealTriangle | lam.faceMap f' z ∈ (⋃ i, range (γ i))ᶜ} :=
      hclosed.isOpen_compl.preimage (lam.continuous_faceMap f')
    have hg : ContinuousOn (fun z : idealTriangle => (-1 : ℝ) ^ (c f').val * s f' z)
        {z : idealTriangle | lam.faceMap f' z ∈ (⋃ i, range (γ i))ᶜ} :=
      continuousOn_const.mul ((hs_cont f').comp continuous_subtype_val.continuousOn
        fun z hz => hoff f' z hz)
    convert (continuousOn_open_iff hO).1 hg V hV using 1
    ext z
    constructor
    · rintro ⟨hz, hzV⟩
      refine ⟨hz, ?_⟩
      have := hε f' z hz
      simp only [mem_preimage] at hzV ⊢
      rwa [this] at hzV
    · rintro ⟨hz, hzV⟩
      refine ⟨hz, ?_⟩
      have := hε f' z hz
      simp only [mem_preimage] at hzV ⊢
      rwa [this]
  · -- the values
    intro p hp
    have hp' : lam.faceMap (rf p) (rx p) ∉ ⋃ i, range (γ i) := by rw [hr]; exact hp
    rcases he (rf p) with h1 | h1 <;> rcases hs_pm (rf p) _ (hoff _ _ hp') with h2 | h2 <;>
      simp only [h1, h2] <;> norm_num
  · -- both colours near every point of the curve
    intro p hp W hW
    have hz : ((rx p : idealTriangle) : Fin 3 → ℝ) ∈ {x | ∃ hx : x ∈ idealTriangle,
        lam.faceMap (rf p) ⟨x, hx⟩ ∈ ⋃ i, range (γ i)} := ⟨(rx p).2, by rw [hr]; exact hp⟩
    have hW' : lam.faceMap (rf p) ⁻¹' W ∈ 𝓝 (rx p) :=
      (lam.continuous_faceMap (rf p)).continuousAt.preimage_mem_nhds (by rw [hr]; exact hW)
    obtain ⟨T, hT, hTW⟩ := (mem_nhds_subtype _ _ _).1 hW'
    have key : ∀ v : ℝ,
        (∃ x ∈ T ∩ (idealTriangle \ {x | ∃ hx : x ∈ idealTriangle,
          lam.faceMap (rf p) ⟨x, hx⟩ ∈ ⋃ i, range (γ i)}),
          (-1 : ℝ) ^ (c (rf p)).val * s (rf p) x = v) →
        ∃ q ∈ W \ ⋃ i, range (γ i), (-1 : ℝ) ^ (c (rf q)).val * s (rf q) (rx q) = v := by
      rintro v ⟨x, ⟨hxT, hx, hxZ⟩, hxv⟩
      have hq : lam.faceMap (rf p) ⟨x, hx⟩ ∉ ⋃ i, range (γ i) := fun hmem => hxZ ⟨hx, hmem⟩
      exact ⟨lam.faceMap (rf p) ⟨x, hx⟩, ⟨hTW hxT, hq⟩, (hε (rf p) ⟨x, hx⟩ hq).trans hxv⟩
    obtain ⟨h1, h2⟩ := exists_mul_eq_one_and_exists_mul_eq_neg_one (he (rf p))
      (hs_both (rf p) _ hz T hT)
    exact ⟨key 1 h1, key (-1) h2⟩

end IdealTriangulation

end Surface
