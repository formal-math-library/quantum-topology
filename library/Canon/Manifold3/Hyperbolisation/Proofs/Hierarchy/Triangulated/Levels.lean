/-
Flat levels in general position.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels
import Canon.Manifold3.Hierarchy.Proofs.First.EdgeSides
import Canon.Manifold3.Hierarchy.Proofs.StageSound.FlatHalf
import Canon.Manifold3.Hierarchy.Proofs.WitnessImage
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.FlatPolyhedra

/-!
# Flat levels in general position

The collar of a flat surface has a signed level that is affine on each tetrahedron near each disc.
All levels strictly within the band give parallel surfaces, with the same cut manifold.  All but
finitely many of them cross each of finitely many given segments, each inside a tetrahedron, at
finitely many inner points, passing from one side to the other.

## Main results

* `Manifold3.Hyperbolisation.exists_levelCut`.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Geometry NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open TetrahedralGluing NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

namespace Manifold3.Hyperbolisation

/-- A homeomorphism of the line fixed outside the band moves the band of a collar. -/
theorem exists_homeomorph_push {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}
    (hS : IsCompact S) {c : S × ℝ → M} (hc : IsOpenEmbedding c) (ψ : ℝ ≃ₜ ℝ)
    (hψ : ∀ s, 1 ≤ |s| → ψ s = s) :
    ∃ Θ : M ≃ₜ M, ∀ y s, Θ (c (y, s)) = c (y, ψ s) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let push : (ℝ ≃ₜ ℝ) → M → M := fun φ => extend c (fun p => c (p.1, φ p.2)) id
  have hpush : ∀ φ y s, push φ (c (y, s)) = c (y, φ s) := fun φ y s =>
    hc.injective.extend_apply _ _ _
  have hcont : ∀ φ : ℝ ≃ₜ ℝ, (∀ s, 1 ≤ |s| → φ s = s) → Continuous (push φ) := fun φ hφ => by
    have hband : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
      rw [show {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext; simp]
      exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hr : x ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      refine hc.continuousAt_iff.1 ?_
      rw [show push φ ∘ c = fun p => c (p.1, φ p.2) from funext fun p => hpush φ p.1 p.2]
      exact (hc.continuous.comp
        (continuous_fst.prodMk (φ.continuous.comp continuous_snd))).continuousAt
    · refine continuousAt_id.congr (Filter.eventuallyEq_of_mem
        (hband.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hr ⟨p, e⟩) fun z hz => ?_)
      by_cases hzr : z ∈ range c
      · obtain ⟨⟨y, s⟩, rfl⟩ := hzr
        rw [hpush, hφ s]
        · rfl
        · by_contra! hlt
          exact hz ⟨(y, s), ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩, rfl⟩
      · exact (extend_apply' (f := c) (fun p => c (p.1, φ p.2)) id z hzr).symm
  have hinv : ∀ φ φ' : ℝ ≃ₜ ℝ, (∀ s, φ (φ' s) = s) → ∀ x, push φ (push φ' x) = x := by
    intro φ φ' h x
    by_cases hr : x ∈ range c
    · obtain ⟨⟨y, s⟩, rfl⟩ := hr
      rw [hpush, hpush, h]
    · have e : ∀ φ : ℝ ≃ₜ ℝ, push φ x = x := fun φ =>
        extend_apply' (f := c) (fun p => c (p.1, φ p.2)) id x hr
      rw [e, e]
  have hψ' : ∀ s, 1 ≤ |s| → ψ.symm s = s := fun s hs => by
    rw [← hψ s hs, ψ.symm_apply_apply, hψ s hs]
  exact ⟨⟨⟨push ψ, push ψ.symm, hinv _ _ ψ.symm_apply_apply, hinv _ _ ψ.apply_symm_apply⟩,
    hcont ψ hψ, hcont ψ.symm hψ'⟩, hpush ψ⟩

/-- A tent moves the middle of the band to any level inside it. -/
theorem exists_homeomorph_tent {a : ℝ} (ha : |a| < 1) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = a ∧ StrictMono ψ ∧ ∀ s, 1 ≤ |s| → ψ s = s := by
  let f : ℝ → ℝ := fun s => s + a * max 0 (1 - |s|)
  have hf : StrictMono f := fun s t hst => by
    have h1 : |max 0 (1 - |s|) - max 0 (1 - |t|)| ≤ t - s := by
      rw [max_comm 0 (1 - |s|), max_comm 0 (1 - |t|)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left]
      exact (abs_abs_sub_abs_le_abs_sub t s).trans_eq (abs_of_pos (sub_pos.2 hst))
    have h2 : |a * (max 0 (1 - |s|) - max 0 (1 - |t|))| < t - s := by
      rw [abs_mul]
      rcases eq_or_ne (max 0 (1 - |s|) - max 0 (1 - |t|)) 0 with h | h
      · rw [h, abs_zero, mul_zero]
        exact sub_pos.2 hst
      · exact (mul_lt_of_lt_one_left (abs_pos.2 h) ha).trans_le h1
    show s + a * _ < t + a * _
    linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
  have hout : ∀ s, 1 ≤ |s| → f s = s := fun s hs => by
    simp [f, max_eq_left (by linarith : 1 - |s| ≤ 0)]
  have hsurj : Surjective f := fun y => by
    have hle : -(|y| + 1) ≤ |y| + 1 := by linarith [abs_nonneg y]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle
      (show ContinuousOn f _ from (by fun_prop : Continuous f).continuousOn)
      (show y ∈ Icc (f (-(|y| + 1))) (f (|y| + 1)) by
        rw [hout _ (by rw [abs_neg, abs_of_nonneg] <;> linarith [abs_nonneg y]),
          hout _ (by rw [abs_of_nonneg] <;> linarith [abs_nonneg y])]
        constructor <;> linarith [le_abs_self y, neg_abs_le y])
    exact ⟨s, hs⟩
  exact ⟨(hf.orderIsoOfSurjective f hsurj).toHomeomorph, by simp [f], hf, hout⟩

section Collar

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- **The signed collar of a flat surface**: the level of the collar near each disc is affine. -/
theorem exists_signedCollar (hd : IsTetrahedronList d)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool}
    (hν : IsEdgeSideChoice V x ν) :
    ∃ (c : flatSet V x × ℝ → tetrahedraSpace d) (h : ℝ → ℝ)
      (s : Fin (tetraList d).length → Fin 7 → ℕ → ℝ),
      IsOpenEmbedding c ∧ (∀ y, c (y, 0) = y) ∧
      Continuous h ∧ StrictMono h ∧ h 0 = 0 ∧ h (-1) = -(1 / 4) ∧ h 1 = 1 / 4 ∧
      (∀ t k j, s t k j = 1 ∨ s t k j = -1) ∧
      ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ (t : Fin (tetraList d).length)
        (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d),
        placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
          (p ∈ c '' {q | h q.2 ∈ R} ↔ ∃ k j, j < x (t, k.castLE (by norm_num)) ∧
            s t k j * (discLevel x t k v - (j + 1)) ∈ R) := by
  classical
  obtain ⟨V₀, hlab₀, -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hlab t b).symm.trans (hlab₀ t b))
  obtain ⟨g, z, μ, i, hz, hμ, hi, hzx, hrange, hplace⟩ := exists_flatHalf hspace hM hx hν
  have hη : (0 : ℝ) < 3 / 8 := by norm_num
  obtain ⟨hC, hCr, hC0⟩ := hz.isOpenEmbedding_flatCollar hμ hη (by norm_num)
  have hpoint : ∀ p : tetrahedraSpace d, ∃ (t : Fin (tetraList d).length)
      (v : stdSimplex ℝ (Fin 4)), placeMap V t v = (p : Fin (d.1 + 1) → ℝ) := fun p => by
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
    exact ⟨t, v, hv⟩
  have hS : flatSet V x = i ⁻¹' flatSurface z g := by
    ext p
    obtain ⟨t, v, hv⟩ := hpoint p
    rw [mem_preimage, ← hz.flatSlab_singleton,
      mem_flatSlab_iff_of_placeMap hz hzx hplace (by simp) (by simp) hv]
    exact ⟨fun ⟨u, w, hw, hu⟩ => (hx.mem_flatBand_iff (by simp) (by simp) (hv.trans hu.symm)).1 hw,
      fun h => ⟨t, v, h, hv⟩⟩
  have hmemS : ∀ y : flatSet V x, i y ∈ flatSurface z g := fun y => hS.subset y.2
  let double : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ 2 two_ne_zero
  have hkeep : ∀ q : flatSet V x × ℝ, ∃ p,
      i p = flatCollar g z μ (3 / 8) (⟨i q.1, hmemS q.1⟩, double q.2) := fun q => by
    refine mem_range.1 ?_
    rw [hrange]
    exact (flatShift_mem_range_iff hz hμ (hmemS q.1)
      ((abs_collarHeight_lt hη _).trans (by norm_num))).2 (hrange.subset (mem_range_self _))
  choose c hc using hkeep
  set incl : flatSet V x × ℝ → flatSurface z g × ℝ := fun q => (⟨i q.1, hmemS q.1⟩, double q.2)
  have hincl : IsEmbedding incl := IsEmbedding.prodMap
    ((hi.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmemS) double.isEmbedding
  have hcemb : IsEmbedding c := (hi.isEmbedding.of_comp_iff (f := c)).1 (by
    rw [show i ∘ c = flatCollar g z μ (3 / 8) ∘ incl from funext hc]
    exact hC.isEmbedding.comp hincl)
  have hcrange : range c = i ⁻¹' range (flatCollar g z μ (3 / 8)) := by
    refine Subset.antisymm ?_ fun p ⟨⟨w, r⟩, e⟩ => ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, (hc q).symm⟩
    · obtain ⟨p₀, hp₀⟩ : (w : g.space) ∈ range i := by
        rw [hrange]
        refine (flatShift_mem_range_iff hz hμ w.2
          ((abs_collarHeight_lt hη r).trans (by norm_num))).1 ?_
        rw [← hrange, show flatShift g z μ (collarHeight (3 / 8) r) w = i p from e]
        exact mem_range_self _
      refine ⟨(⟨p₀, hS.superset (show i p₀ ∈ _ from hp₀.symm ▸ w.2)⟩, double.symm r),
        hi.injective ?_⟩
      rw [hc, ← e]
      exact congrArg (flatCollar g z μ (3 / 8)) (Prod.ext (Subtype.ext hp₀)
        (double.apply_symm_apply r))
  let h : ℝ → ℝ := fun r => collarHeight (3 / 8) (double r)
  let s : Fin (tetraList d).length → Fin 7 → ℕ → ℝ := fun t k j =>
    signedBy (μ (Fin.castAdd _ t, k.castLE (by norm_num), j)) 1
  have hs : ∀ t k j (r : ℝ),
      s t k j * r = signedBy (μ (Fin.castAdd _ t, k.castLE (by norm_num), j)) r := fun t k j r => by
    simp only [s, signedBy]
    split_ifs <;> ring
  have hh : ∀ r : ℝ, h r = 3 / 8 * (2 * r / (1 + |2 * r|)) := fun r => by
    simp [h, double, collarHeight_eq]
  refine ⟨c, h, s, ⟨hcemb, hcrange ▸ hC.isOpen_range.preimage hi.continuous⟩,
    fun y => hi.injective ?_, ?_, ?_, by simp [hh], by rw [hh]; norm_num, by rw [hh]; norm_num,
    fun t k j => ?_, fun R hR t v p hp => ?_⟩
  · rw [hc, show double (y, (0 : ℝ)).2 = 0 by simp [double]]
    exact hC0 _
  · exact (isEmbedding_collarHeight hη).continuous.comp double.continuous
  · exact fun a b hab => mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono
      (show double a < double b by simpa [double] using hab)) hη
  · simp only [s, signedBy]
    split_ifs <;> simp
  · have hip := hplace t v p hp
    have hoff : ∀ w r, flatOffset g z μ (flatCollar g z μ (3 / 8) (w, r)) =
        collarHeight (3 / 8) r := fun w r =>
      ((hz.flatShift_spec hμ (η := 0) (by norm_num) (z := (w : g.space))
        (by simpa [flatSlab, flatBand] using hz.flatSlab_singleton.superset w.2)).2.2 _
          ((abs_collarHeight_lt hη r).trans (by norm_num))).1
    have hnear : ∀ k j, j < x (t, k.castLE (by norm_num)) →
        |discLevel x t k v - (j + 1)| < 1 / 2 →
        flatOffset g z μ (i p) = s t k j * (discLevel x t k v - (j + 1)) := fun k j hj hv => by
      rw [hip, hz.flatOffset_toSpace hμ (k := k) (j := j) (by rwa [hzx])
        (by rwa [discLevel_congr (hzx t)]), hs, discLevel_congr (hzx t)]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hband : v ∈ flatBand x t {r | |r| < 3 / 8} := by
        refine (mem_flatSlab_iff_of_placeMap hz hzx hplace (fun r hr => ?_) (fun r hr => ?_) hp).1 ?_
        · show |-r| < 3 / 8
          rwa [abs_neg]
        · exact (show |r| < 3 / 8 from hr).trans (by norm_num)
        · rw [← hCr, hc]
          exact mem_range_self _
      obtain ⟨k, j, hj, hv⟩ := hband
      refine ⟨k, j, hj, ?_⟩
      rw [← hnear k j hj ((show _ < (3 / 8 : ℝ) from hv).trans (by norm_num)), hc, hoff]
      exact hq
    · rintro ⟨k, j, hj, hv⟩
      have habs : |discLevel x t k v - (j + 1)| ≤ 1 / 4 := by
        have h1 : |s t k j * (discLevel x t k v - (j + 1))| ≤ 1 / 4 := abs_le.2 (hR hv)
        rwa [hs, abs_signedBy] at h1
      obtain ⟨q, rfl⟩ : p ∈ range c := by
        rw [hcrange, mem_preimage, hCr, mem_flatSlab_iff_of_placeMap hz hzx hplace
          (R := {r | |r| < 3 / 8}) (fun r hr =>
          show |-r| < 3 / 8 by rwa [abs_neg]) (fun r hr =>
          (show |r| < 3 / 8 from hr).trans (by norm_num)) hp]
        exact ⟨k, j, hj, show |_| < (3 / 8 : ℝ) from habs.trans_lt (by norm_num)⟩
      refine ⟨q, ?_, rfl⟩
      show h q.2 ∈ R
      rw [show h q.2 = flatOffset g z μ (i (c q)) by rw [hc, hoff],
        hnear k j hj (habs.trans_lt (by norm_num))]
      exact hv

/-- **A level in general position** gives a parallel surface with the same cut manifold, whose
upper half band is a polyhedron and which crosses given segments; a compact part of the surface
moves inside a compact set fixed beforehand, near to it. -/
theorem exists_levelCut (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) (hw : IsTopologicalHaken.IsWitness (flatSet V x))
    (hconn : IsConnected (flatSet V x)) {Z W : Set (tetrahedraSpace d)} (hZ : IsCompact Z)
    (hZS : Z ⊆ flatSet V x) (hW : IsOpen W) (hZW : Z ⊆ W) :
    ∃ K ⊆ W, IsCompact K ∧ ∀ σs : Finset ((Fin (d.1 + 1) → ℝ) × (Fin (d.1 + 1) → ℝ)),
      (∀ σ ∈ σs, ∃ t, σ.1 ∈ placeMap V t '' stdSimplex ℝ (Fin 4) ∧
        σ.2 ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) →
    ∃ (S : Set (tetrahedraSpace d)) (c : S × ℝ → tetrahedraSpace d),
      (∃ Θ : tetrahedraSpace d ≃ₜ tetrahedraSpace d, S = Θ '' flatSet V x ∧ MapsTo Θ Z K) ∧
      IsTopologicalHaken.IsWitness S ∧ IsConnected S ∧ IsCompact S ∧ IsOpenEmbedding c ∧
      (∀ y : S, c (y, 0) = y) ∧
      SimplicialComplex.IsCompactPolyhedron (Subtype.val '' S) ∧
      SimplicialComplex.IsCompactPolyhedron (Subtype.val '' (c '' {p | p.2 ∈ Icc (0 : ℝ) 1})) ∧
      Subtype.val '' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = cutComplement V x ∧
      ∀ σ ∈ σs, (segment ℝ σ.1 σ.2 ∩ Subtype.val '' S).Finite ∧
        σ.1 ∉ Subtype.val '' S ∧ σ.2 ∉ Subtype.val '' S ∧
        ∀ z ∈ segment ℝ σ.1 σ.2 ∩ Subtype.val '' S,
          z ∈ closure (segment ℝ σ.1 σ.2 ∩
            (Subtype.val '' (c '' {p | p.2 ∈ Icc (0 : ℝ) 1}) \ Subtype.val '' S)) ∧
          z ∈ closure (segment ℝ σ.1 σ.2 \ Subtype.val '' (c '' {p | p.2 ∈ Icc (0 : ℝ) 1})) := by
  classical
  have hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) := .ofOther hX.1
  have := hM.2.1
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have hS₀ : IsCompact (flatSet V x) := hw.1.2.1.isCompact
  obtain ⟨ν, hν⟩ := exists_isEdgeSideChoice_of_isTwoSided hd hlab hx hw.2.1
  obtain ⟨c₀, h, s, hc₀, hc₀0, hcont, hmono, hh0, hhneg, hhpos, hs, hmem⟩ :=
    exists_signedCollar hd hM hlab hx hν
  obtain ⟨V₀, hlab₀, -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hlab t b).symm.trans (hlab₀ t b))
  -- a thin band about the part stays in the open set
  obtain ⟨O, I, -, hI, hZO, h0I, hOI⟩ := generalized_tube_lemma
    (Subtype.isCompact_iff.2 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hZS]) :
      IsCompact (Subtype.val ⁻¹' Z : Set (flatSet V x)))
    isCompact_singleton (hW.preimage hc₀.continuous) (by
      rintro ⟨y, u⟩ ⟨hy, rfl : u = 0⟩
      exact mem_preimage.2 (hc₀0 y ▸ hZW hy))
  obtain ⟨η, hη, hηI⟩ := Metric.isOpen_iff.1 hI 0 (h0I rfl)
  set ε := min (η / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (half_pos hη) one_pos
  refine ⟨c₀ '' ((Subtype.val ⁻¹' Z) ×ˢ Icc (-ε) ε), ?_, ?_, fun σs hσ => ?_⟩
  · rintro _ ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
    refine hOI (mk_mem_prod (hZO hy) (hηI ?_))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith [abs_le.2 hu, min_le_left (η / 2) 1]
  · exact ((Subtype.isCompact_iff.2 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hZS]) :
      IsCompact (Subtype.val ⁻¹' Z : Set (flatSet V x))).prod isCompact_Icc).image hc₀.continuous
  -- finitely many levels are bad
  choose τ hτ using fun σ : σs => hσ σ.1 σ.2
  choose α hα using fun σ : σs => (hτ σ).1
  choose β hβ using fun σ : σs => (hτ σ).2
  let bad : Set ℝ := ⋃ σ : σs, ⋃ k : Fin 7,
    ⋃ j ∈ Finset.range (x (τ σ, k.castLE (by norm_num))),
      {s (τ σ) k j * (discLevel x (τ σ) k (α σ) - (j + 1)),
        s (τ σ) k j * (discLevel x (τ σ) k (β σ) - (j + 1))}
  have hbad : bad.Finite := finite_iUnion fun σ => finite_iUnion fun k =>
    (Finset.range _).finite_toSet.biUnion fun j _ => (finite_singleton _).insert _
  obtain ⟨r, hrε, hrbad⟩ :=
    ((Ioo_infinite (hmono (show -ε < ε by linarith))).sdiff hbad).nonempty
  obtain ⟨a, haε, har⟩ := intermediate_value_Ioo (by linarith : -ε ≤ ε) hcont.continuousOn hrε
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hr : r ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
    rw [← hhneg, ← hhpos]
    exact ⟨(hmono.monotone (by linarith)).trans_lt hrε.1,
      hrε.2.trans_le (hmono.monotone hε1)⟩
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [haε.1], by linarith [haε.2]⟩
  obtain ⟨ψ, hψ0, hψmono, hψout⟩ := exists_homeomorph_tent (abs_lt.2 ha)
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_push hS₀ hc₀ ψ hψout
  let S : Set (tetrahedraSpace d) := Θ '' flatSet V x
  let κ : S ≃ₜ flatSet V x := (Θ.image _).symm
  let c : S × ℝ → tetrahedraSpace d := fun q => Θ (c₀ (κ q.1, q.2))
  have hψ1 : ψ 1 = 1 := hψout 1 (by norm_num)
  have hψ1' : ψ (-1) = -1 := hψout (-1) (by norm_num)
  have himage : ∀ J : Set ℝ, c '' {p | p.2 ∈ J} = c₀ '' {q | q.2 ∈ ψ '' J} := fun J => by
    ext p
    constructor
    · rintro ⟨⟨y, u⟩, hu, rfl⟩
      exact ⟨(κ y, ψ u), mem_image_of_mem _ hu, (hΘ _ _).symm⟩
    · rintro ⟨⟨y, _⟩, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨(κ.symm y, u), hu, ?_⟩
      show Θ (c₀ (κ (κ.symm y), u)) = _
      rw [κ.apply_symm_apply, hΘ]
  have hψIcc : ψ '' Icc 0 1 = {u | h u ∈ Icc r (1 / 4)} := by
    ext u
    rw [← har, ← hψ0, ← hhpos, mem_ofPred_eq, mem_Icc, hmono.le_iff_le, hmono.le_iff_le]
    refine ⟨?_, fun hu => ⟨ψ.symm u, ?_, ψ.apply_symm_apply u⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hψmono.monotone hv.1, (hψmono.monotone hv.2).trans_eq hψ1⟩
    · rw [mem_Icc, ← hψmono.le_iff_le, ← hψmono.le_iff_le (a := ψ.symm u), ψ.apply_symm_apply,
        hψ1]
      exact hu
  have hSeq : S = c₀ '' {q | h q.2 ∈ ({r} : Set ℝ)} := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(⟨y, hy⟩, a), har, ?_⟩
      have e := hΘ ⟨y, hy⟩ 0
      rw [hc₀0, hψ0] at e
      exact e.symm
    · rintro ⟨⟨y, u⟩, hu, rfl⟩
      obtain rfl : u = a := hmono.injective (hu.trans har.symm)
      refine ⟨y, y.2, ?_⟩
      have e := hΘ y 0
      rwa [hc₀0, hψ0] at e
  have hHeq : c '' {p | p.2 ∈ Icc (0 : ℝ) 1} = c₀ '' {q | h q.2 ∈ Icc r (1 / 4)} := by
    rw [himage, hψIcc]
    rfl
  have hlevels : ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), Subtype.val '' (c₀ '' {q | h q.2 ∈ R}) =
      ⋃ t, placeMap V t '' {y | y ∈ stdSimplex ℝ (Fin 4) ∧
        ∃ k j, j < x (t, k.castLE (by norm_num)) ∧
          s t k j * (discLevel x t k y - (j + 1)) ∈ R} := by
    intro R hR
    ext w
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
      exact ⟨t, v, ⟨v.2, (hmem R hR t v p hv).1 hp⟩, hv⟩
    · rintro ⟨t, v, ⟨hv, hk⟩, rfl⟩
      exact ⟨⟨placeMap V t v, hspace ▸ mem_iUnion.2 ⟨t, ⟨v, hv⟩, mem_univ _, rfl⟩⟩,
        (hmem R hR t ⟨v, hv⟩ _ rfl).2 hk, rfl⟩
  have hrI : r ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := Ioo_subset_Icc_self hr
  have hpoly : ∀ lo, lo ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → ∀ hi ∈ Icc lo (1 / 4),
      SimplicialComplex.IsCompactPolyhedron
        (Subtype.val '' (c₀ '' {q | h q.2 ∈ Icc lo hi})) := fun lo hlo hi hhi => by
    rw [hlevels _ (Icc_subset_Icc hlo.1 hhi.2)]
    let lo' : Fin (tetraList d).length → Fin 7 → ℕ → ℝ := fun t k j =>
      if s t k j = 1 then (j + 1 + lo) else (j + 1 - hi)
    let hi' : Fin (tetraList d).length → Fin 7 → ℕ → ℝ := fun t k j =>
      if s t k j = 1 then (j + 1 + hi) else (j + 1 - lo)
    convert isCompactPolyhedron_levels V x lo' hi' using 1
    refine iUnion_congr fun t => congrArg _ (Set.ext fun y => and_congr_right fun _ =>
      exists_congr fun k => exists_congr fun j => and_congr_right fun _ => ?_)
    rcases hs t k j with e | e <;>
      simp only [lo', hi', e, if_true, one_mul, neg_mul, mem_Icc,
        if_neg (show ¬ (-1 : ℝ) = 1 by norm_num)] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨S, c, ⟨Θ, rfl, fun z hz => ?_⟩, isWitness_image_of_isOpenEmbedding hw Θ.isOpenEmbedding
    Θ.isClosedEmbedding.isClosed_range hM, hconn.image _ Θ.continuous.continuousOn,
    hS₀.image Θ.continuous, Θ.isOpenEmbedding.comp
      (hc₀.comp (κ.isOpenEmbedding.prodMap IsOpenEmbedding.id)), fun y => ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(⟨z, hZS hz⟩, a), ⟨hz, Ioo_subset_Icc_self haε⟩, ?_⟩
    have e := hΘ ⟨z, hZS hz⟩ 0
    rw [hc₀0, hψ0] at e
    exact e.symm
  · show Θ (c₀ (κ y, 0)) = y
    rw [hc₀0]
    exact congrArg Subtype.val ((Θ.image _).apply_symm_apply y)
  · rw [hSeq, show ({r} : Set ℝ) = Icc r r from (Icc_self r).symm]
    exact hpoly r hrI r ⟨le_rfl, hrI.2⟩
  · rw [hHeq]
    exact hpoly r hrI _ ⟨hrI.2, le_rfl⟩
  · have hIoo : ψ '' Ioo (-1) 1 = {u | h u ∈ Ioo (-(1 / 4)) (1 / 4)} := by
      ext u
      rw [← hhneg, ← hhpos, mem_ofPred_eq, mem_Ioo, hmono.lt_iff_lt, hmono.lt_iff_lt]
      refine ⟨?_, fun hu => ⟨ψ.symm u, ?_, ψ.apply_symm_apply u⟩⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hψ1'.symm.trans_lt (hψmono hv.1), (hψmono hv.2).trans_eq hψ1⟩
      · rw [mem_Ioo, ← hψmono.lt_iff_lt, ← hψmono.lt_iff_lt (a := ψ.symm u), ψ.apply_symm_apply,
          hψ1, hψ1']
        exact hu
    rw [himage, hIoo]
    have hband : ∀ (t : Fin (tetraList d).length) (v : stdSimplex ℝ (Fin 4)),
        (∃ k j, j < x (t, k.castLE (by norm_num)) ∧
          s t k j * (discLevel x t k v - (j + 1)) ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) ↔
        v ∈ flatBand x t {r | |r| < 1 / 4} := fun t v => by
      refine exists_congr fun k => exists_congr fun j => and_congr_right fun _ => ?_
      rcases hs t k j with e | e <;> simp only [e, mem_Ioo, mem_ofPred_eq, abs_lt, one_mul,
        neg_mul] <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    ext w
    simp only [cutComplement, mem_iUnion, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
      refine ⟨t, v, fun hb => hp ?_, hv⟩
      exact (hmem _ Ioo_subset_Icc_self t v p hv).2 ((hband t v).2 hb)
    · rintro ⟨t, v, hv, rfl⟩
      refine ⟨⟨placeMap V t v, hspace ▸ mem_iUnion.2 ⟨t, v, mem_univ _, rfl⟩⟩, fun hp => hv ?_,
        rfl⟩
      exact (hband t v).1 ((hmem _ Ioo_subset_Icc_self t v _ rfl).1 hp)
  intro σ hσm
  rw [congrArg (Subtype.val '' ·) hSeq, congrArg (Subtype.val '' ·) hHeq]
  obtain ⟨σ, rfl⟩ : ∃ σ' : σs, σ'.1 = σ := ⟨⟨σ, hσm⟩, rfl⟩
  set t := τ σ
  let P : ℝ → (Fin 4 → ℝ) := fun θ => (1 - θ) • α σ + θ • β σ
  have hP : ∀ θ ∈ Icc (0 : ℝ) 1, P θ ∈ stdSimplex ℝ (Fin 4) := fun θ hθ =>
    convex_stdSimplex ℝ _ (hα σ).1 (hβ σ).1 (by linarith [hθ.2]) hθ.1 (by ring)
  have hseg : segment ℝ σ.1.1 σ.1.2 = placeMap V t '' (P '' Icc 0 1) := by
    rw [← segment_eq_image, ← (hα σ).2, ← (hβ σ).2]
    exact (image_segment ℝ (placeMap V t).toAffineMap _ _).symm
  let lev : Fin 7 → ℕ → ℝ → ℝ := fun k j θ => s t k j * (discLevel x t k (P θ) - (j + 1))
  have hlev : ∀ k j θ, lev k j θ = lev k j 0 + θ * (lev k j 1 - lev k j 0) := fun k j θ => by
    simp only [lev, discLevel_eq_sum, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero,
      sub_self, zero_mul, one_mul, zero_add, add_zero]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hmemT : ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ θ ∈ Icc (0 : ℝ) 1,
      (placeMap V t (P θ) ∈ Subtype.val '' (c₀ '' {q | h q.2 ∈ R}) ↔
        ∃ k j, j < x (t, k.castLE (by norm_num)) ∧ lev k j θ ∈ R) := fun R hR θ hθ => by
    have hin : placeMap V t (P θ) ∈ tetrahedraSpace d :=
      hspace ▸ mem_iUnion.2 ⟨t, ⟨P θ, hP θ hθ⟩, mem_univ _, rfl⟩
    refine Iff.trans ⟨fun ⟨p, hp, e⟩ => ?_, fun h => ⟨⟨_, hin⟩, h, rfl⟩⟩
      (hmem R hR t ⟨P θ, hP θ hθ⟩ ⟨_, hin⟩ rfl)
    rwa [show (⟨_, hin⟩ : tetrahedraSpace d) = p from Subtype.ext e.symm]
  have hrsub : ({r} : Set ℝ) ⊆ Icc (-(1 / 4) : ℝ) (1 / 4) := singleton_subset_iff.2 hrI
  have hends : ∀ k j, j < x (t, k.castLE (by norm_num)) → lev k j 0 ≠ r ∧ lev k j 1 ≠ r := by
    intro k j hj
    have hb : lev k j 0 ∈ bad ∧ lev k j 1 ∈ bad := by
      constructor <;>
        refine mem_iUnion.2 ⟨σ, mem_iUnion.2 ⟨k, mem_biUnion (Finset.mem_range.2 hj) ?_⟩⟩ <;>
        simp [lev, P, t]
    exact ⟨fun e => hrbad (e ▸ hb.1), fun e => hrbad (e ▸ hb.2)⟩
  have huniq : ∀ k j k' j' θ, θ ∈ Icc (0 : ℝ) 1 → j < x (t, k.castLE (by norm_num)) →
      j' < x (t, k'.castLE (by norm_num)) → |lev k j θ| < 1 / 2 → |lev k' j' θ| < 1 / 2 →
      k = k' ∧ j = j' := fun k j k' j' θ hθ hj hj' h1 h2 => by
    refine hx.numbers.eq_of_near hj hj' (y := ⟨P θ, hP θ hθ⟩) ?_ ?_
    · show |discLevel x t k (P θ) - (j + 1)| < 1 / 2
      rcases hs t k j with e | e <;> simpa [lev, e, abs_sub_comm] using h1
    · show |discLevel x t k' (P θ) - (j' + 1)| < 1 / 2
      rcases hs t k' j' with e | e <;> simpa [lev, e, abs_sub_comm] using h2
  have hhit : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ k j, j < x (t, k.castLE (by norm_num)) → lev k j θ = r →
      lev k j 1 - lev k j 0 ≠ 0 ∧ θ = (r - lev k j 0) / (lev k j 1 - lev k j 0) := by
    intro θ _ k j hj e
    rw [hlev] at e
    have hne : lev k j 1 - lev k j 0 ≠ 0 := fun h0 => (hends k j hj).1 (by rwa [h0, mul_zero,
      add_zero] at e)
    exact ⟨hne, by rw [eq_div_iff hne]; linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((finite_iUnion fun k : Fin 7 => (Finset.range
      (x (t, k.castLE (by norm_num)))).finite_toSet.image fun j : ℕ =>
        placeMap V t (P ((r - lev k j 0) / (lev k j 1 - lev k j 0))))).subset ?_
    rintro z ⟨hz, hzS⟩
    obtain ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ := hseg.subset hz
    obtain ⟨k, j, hj, e⟩ := (hmemT _ hrsub θ hθ).1 hzS
    exact mem_iUnion.2 ⟨k, j, Finset.mem_range.2 hj,
      congrArg (fun u => placeMap V t (P u)) (hhit θ hθ k j hj e).2.symm⟩
  · intro hz
    rw [← (hα σ).2, show α σ = P 0 by simp [P]] at hz
    obtain ⟨k, j, hj, e⟩ := (hmemT _ hrsub 0 (left_mem_Icc.2 zero_le_one)).1 hz
    exact (hends k j hj).1 e
  · intro hz
    rw [← (hβ σ).2, show β σ = P 1 by simp [P]] at hz
    obtain ⟨k, j, hj, e⟩ := (hmemT _ hrsub 1 (right_mem_Icc.2 zero_le_one)).1 hz
    exact (hends k j hj).2 e
  rintro z ⟨hz, hzS⟩
  obtain ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ := hseg.subset hz
  obtain ⟨k, j, hj, e : lev k j θ = r⟩ := (hmemT _ hrsub θ hθ).1 hzS
  obtain ⟨hne, -⟩ := hhit θ hθ k j hj e
  set D := lev k j 1 - lev k j 0
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 fun e0 => (hends k j hj).1 (e0 ▸ e)
  have hθ1 : θ < 1 := lt_of_le_of_ne hθ.2 fun e1 => (hends k j hj).2 (e1 ▸ e)
  obtain ⟨hr1, hr2⟩ : -(1 / 4) < r ∧ r < 1 / 4 := hr
  set F : ℝ → (Fin (d.1 + 1) → ℝ) := fun e' => placeMap V t (P (θ + e' / D))
  have hF : Continuous F := by
    refine (placeMap V t).continuous_of_finiteDimensional.comp ?_
    fun_prop
  -- moving the level by `e'` stays on the segment for small `e'`
  have hev : ∀ᶠ e' in 𝓝 (0 : ℝ), θ + e' / D ∈ Ioo (0 : ℝ) 1 ∧
      r + e' ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
    refine Filter.Eventually.and ?_ ?_ <;>
      refine ContinuousAt.preimage_mem_nhds (by fun_prop) (isOpen_Ioo.mem_nhds ?_)
    · simp [hθ0, hθ1]
    · simpa using And.intro hr1 hr2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hval : ∀ e', lev k j (θ + e' / D) = r + e' := fun e' => by
    rw [hlev, ← e, hlev k j θ]
    field_simp
    ring
  have honly : ∀ e', |e'| < ε → ∀ k' j', j' < x (t, k'.castLE (by norm_num)) →
      lev k' j' (θ + e' / D) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → lev k' j' (θ + e' / D) = r + e' := by
    intro e' he' k' j' hj' hin
    obtain ⟨h1, h2⟩ := hball (by rwa [Real.dist_eq, sub_zero])
    obtain ⟨rfl, rfl⟩ := huniq k j k' j' _ (Ioo_subset_Icc_self h1) hj hj'
      (by rw [hval]; exact (abs_lt.2 h2).trans (by norm_num))
      ((abs_le.2 hin).trans_lt (by norm_num))
    exact hval e'
  have hF0 : placeMap V t (P θ) = F 0 := by simp [F]
  have hin : ∀ e', |e'| < ε → θ + e' / D ∈ Icc (0 : ℝ) 1 ∧ F e' ∈ segment ℝ σ.1.1 σ.1.2 :=
    fun e' he' => by
      have h1 := Ioo_subset_Icc_self (hball (by rwa [Real.dist_eq, sub_zero])).1
      exact ⟨h1, hseg.superset ⟨_, ⟨_, h1, rfl⟩, rfl⟩⟩
  rw [hF0]
  refine ⟨map_mem_closure hF (s := Ioo 0 ε) ?_ fun e' he' => ?_,
    map_mem_closure hF (s := Ioo (-ε) 0) ?_ fun e' he' => ?_⟩
  · rw [closure_Ioo hε.ne]
    exact left_mem_Icc.2 hε.le
  · have habs : |e'| < ε := abs_lt.2 ⟨by linarith [he'.1], he'.2⟩
    obtain ⟨hθ', hseg'⟩ := hin e' habs
    refine ⟨hseg', (hmemT _ (Icc_subset_Icc hrI.1 le_rfl) _ hθ').2 ⟨k, j, hj, ?_⟩, fun hS => ?_⟩
    · rw [hval]
      exact ⟨by linarith [he'.1], ((hball (by rwa [Real.dist_eq, sub_zero])).2).2.le⟩
    · obtain ⟨k', j', hj', e2⟩ := (hmemT _ hrsub _ hθ').1 hS
      have := honly e' habs k' j' hj' (hrsub e2)
      rw [show lev k' j' _ = r from e2] at this
      linarith [he'.1]
  · rw [closure_Ioo (neg_lt_zero.2 hε).ne]
    exact right_mem_Icc.2 (neg_nonpos.2 hε.le)
  · have habs : |e'| < ε := abs_lt.2 ⟨he'.1, by linarith [he'.2]⟩
    obtain ⟨hθ', hseg'⟩ := hin e' habs
    refine ⟨hseg', fun hH => ?_⟩
    obtain ⟨k', j', hj', e2⟩ := (hmemT _ (Icc_subset_Icc hrI.1 le_rfl) _ hθ').1 hH
    have := honly e' habs k' j' hj' (Icc_subset_Icc hrI.1 le_rfl e2)
    linarith [e2.1, he'.2]

end Collar

end Manifold3.Hyperbolisation
