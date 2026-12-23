/-
Normal sections of surfaces and currents.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SeamSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SectionSize
import Canon.Lemmas.SeibergWitten.VortexSurface.ExistsTransverse
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalSectionExists
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules

/-!
# The normal section of a surface

Let `σ` be the section of a surface, such as a current, in the product of the line with a closed
three-manifold. Where the zeros of `σ` are simple, they have a normal section. It is a multiple of
`σ` where `σ` is not small, and a holomorphic multiple in the flat tubes where ends with many sheets
begin.

## Main results

* `SeibergWitten.VortexEnd.IsSheetedEnd.exists_eq_sheetPolynomial`: ends with many sheets.
* `SeibergWitten.VortexEnd.exists_isSeam_biUnion`: changes in several tubes.
* `SeibergWitten.VortexEnd.IsSurfaceSection.exists_isNormalSection_isSeam`: **the normal section of
  a surface**.
-/

open Complex Filter Manifold Polynomial SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}

private theorem image_subset (T : LinearTube e) {d d' : ℝ} (h : d ≤ d') : T.image d ⊆ T.image d' :=
  image_mono fun p (hp : ‖p.2‖ < d) => hp.trans_le h

/-- The points of a tube at a distance of the core. -/
private theorem norm_lt_of_mem_image {T : LinearTube e} {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) {d : ℝ}
    (hd : d ≤ T.radius) (h : T p ∈ T.image d) : ‖p.2‖ < d := by
  obtain ⟨p', hp', h⟩ := h
  rw [← ((T.eq_iff p' p (lt_of_lt_of_le hp' hd) hp).1 h).1]
  exact hp'

/-- **The tubes where ends with many sheets begin** are compact sets in disjoint open sets where the
zeros are simple. The second index is the sign of the time. -/
private theorem exists_seamParts [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (k m m' : ι → ℕ) {S l r r' : ℝ} (hS : 1 < S) (hl : 0 < 2 * S + l) (hr : r' < r)
    (hrT : ∀ i, r < (T i).radius) {s : Set (ι × ℝ)}
    (hs : s = {j | j.2 = -1 ∧ 1 < m j.1 ∨ j.2 = 1 ∧ 1 < m' j.1}) :
    ∃ U K : ι × ℝ → Set (ℝ × Y), s.PairwiseDisjoint U ∧
      seamRegion T k m m' S l r ⊆ ⋃ j ∈ s, K j ∧ ∀ j ∈ s,
        (IsOpen (U j) ∧ IsCompact (K j) ∧ K j ⊆ U j) ∧
        U j ⊆ simpleRegion T k m m' (S + l + 1) r' (2 / 5) ∧
        ∀ x ∈ U j, j.2 * x.1 ∈ Ioo (S - 1) (S + l + 1) ∧
          x.2 ∈ (T j.1).image ((T j.1).radius / 7) := by
  have hR (i : ι) := (T i).radius_pos
  have hI (i : ι) {d d' : ℝ} (h : d < d') : T i '' {p | ‖p.2‖ ≤ d} ⊆ (T i).image d' :=
    image_mono fun p (hp : ‖p.2‖ ≤ d) => hp.trans_lt h
  have hj {j : ι × ℝ} (hj : j ∈ s) : j.2 = -1 ∨ j.2 = 1 := by
    rw [hs] at hj
    exact hj.imp And.left And.left
  let U (j : ι × ℝ) : Set (ℝ × Y) := {x | j.2 * x.1 ∈ Ioo (S - 1) (S + l + 1) ∧
    x.2 ∈ (T j.1).image ((T j.1).radius / 7) ∧ (1 < k j.1 → x.2 ∉ T j.1 '' {p | ‖p.2‖ ≤ r'})}
  let K (j : ι × ℝ) : Set (ℝ × Y) := {x | j.2 * x.1 ∈ Icc S (S + l) ∧
    x.2 ∈ T j.1 '' {p | ‖p.2‖ ≤ (T j.1).radius / 8} ∧ (1 < k j.1 → x.2 ∉ (T j.1).image r)}
  have hUR (j : ι × ℝ) (x : ℝ × Y) (hx : x ∈ U j) : x.2 ∈ (T j.1).image (T j.1).radius :=
    image_subset _ (by linarith [hR j.1]) hx.2.1
  refine ⟨U, K, fun j h j' h' hne => disjoint_left.2 fun x hx hx' => ?_, ?_, fun j h =>
    ⟨⟨?_, ?_, ?_⟩, fun x hx i => ⟨fun hi h1 => ?_, fun _ h1 => ?_, fun _ h1 => ?_⟩,
      fun x hx => ⟨hx.1, hx.2.1⟩⟩⟩
  · by_cases h1 : j.1 = j'.1
    · have h2 := hx.1.1
      have h3 := hx'.1.1
      rcases hj h with h4 | h4 <;> rcases hj h' with h5 | h5
      · exact hne (Prod.ext h1 (h4.trans h5.symm))
      · rw [h4] at h2
        rw [h5] at h3
        linarith
      · rw [h4] at h2
        rw [h5] at h3
        linarith
      · exact hne (Prod.ext h1 (h4.trans h5.symm))
    · exact disjoint_left.1 (hd h1) (hUR j x hx) (hUR j' x hx')
  · rintro x ⟨i, p, h1, hp, hp', h⟩
    have h2 (ς : ℝ) (h : ς * x.1 ∈ Icc S (S + l)) : x ∈ K (i, ς) := by
      refine ⟨h, ⟨p, hp, h1.symm⟩, fun hi h => (hp' hi).not_gt ?_⟩
      rw [h1] at h
      exact norm_lt_of_mem_image (by linarith [hR i]) (hrT i).le h
    rw [hs]
    rcases h with ⟨hi, h⟩ | ⟨hi, h⟩
    · exact mem_biUnion (Or.inl ⟨rfl, hi⟩) (h2 (-1) ⟨by linarith [h.2], by linarith [h.1]⟩)
    · exact mem_biUnion (Or.inr ⟨rfl, hi⟩) (h2 1 (by rwa [one_mul]))
  · have h1 : IsOpen {y | 1 < k j.1 → y ∉ T j.1 '' {p | ‖p.2‖ ≤ r'}} := by
      by_cases hi : 1 < k j.1
      · simp only [hi, true_imp_iff]
        exact ((T j.1).isClosed_image_le (hr.trans (hrT j.1))).isOpen_compl
      · simp [hi]
    exact (isOpen_Ioo.preimage (continuous_const.mul continuous_fst)).inter
      ((((T j.1).isOpen_image he (by linarith [hR j.1])).inter h1).preimage continuous_snd)
  · have h1 : IsClosed {y | 1 < k j.1 → y ∉ (T j.1).image r} := by
      by_cases hi : 1 < k j.1
      · simp only [hi, true_imp_iff]
        exact ((T j.1).isOpen_image he (hrT j.1).le).isClosed_compl
      · simp [hi]
    refine ((isCompact_Icc (a := -(S + l)) (b := S + l)).prod isCompact_univ).of_isClosed_subset
      ((isClosed_Icc.preimage (continuous_const.mul continuous_fst)).inter
        ((((T j.1).isClosed_image_le (by linarith [hR j.1])).inter h1).preimage continuous_snd))
      fun x hx => ⟨?_, trivial⟩
    have h2 := hx.1
    rcases hj h with h3 | h3 <;> rw [h3] at h2 <;> constructor <;> linarith [h2.1, h2.2]
  · exact fun x hx => ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      hI j.1 (by linarith [hR j.1]) hx.2.1, fun hi h => hx.2.2 hi (hI j.1 hr h)⟩
  · by_cases hij : j.1 = i
    · subst hij
      obtain ⟨p, hp, h1⟩ := h1
      exact hx.2.2 hi ⟨p, (le_of_lt hp : ‖p.2‖ ≤ r'), h1⟩
    · exact disjoint_left.1 (hd hij) (hUR j x hx) (image_subset _ (hr.trans (hrT i)).le h1)
  all_goals
    have h2 := hx.1
    rcases hj h with h3 | h3 <;> rw [h3] at h2 <;> linarith [h2.1, h2.2]

/-- **Where an end with many sheets begins** the section is given near the core by polynomials with
holomorphic coefficients. -/
theorem IsSheetedEnd.exists_eq_sheetPolynomial {m : ι → ℕ} {ν : ι → ℝ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (h : IsSheetedEnd T ν ς a σ) {i : ι} (hi : 1 < m i) :
    ∃ S₀ k : ℝ, ∀ s p, S₀ < ς * s → ‖p.2‖ < (T i).radius / 6 →
      DifferentiableAt ℂ (fun x : ℂ × ℂ => (sheetPolynomial 1 (a i) (ς * x.1)).eval x.2)
        (flatPoint (ν i) 1 s p) ∧
      σ s (T i p) = orbitSpinor (exp (k * p.1 * I) *
        (sheetPolynomial 1 (a i) (ς * ⟨s, p.1⟩)).eval (exp (-(ν i * p.1 * I)) * p.2)) := by
  have hς1 (s : ℝ) : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  obtain ⟨c, n, S, h⟩ := h
  obtain ⟨-, ha, h1⟩ := h i
  replace ha := ha hi
  refine ⟨S, 2 * Real.pi * n i / (T i).period + m i * ν i, fun s p hs hp => ⟨?_, ?_⟩⟩
  · refine (hasFDerivAt_eval_sheetPolynomial fun j => ?_).differentiableAt
    refine (ha.isSheets.differentiableOn j).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds ?_)
    simpa [flatPoint] using hs
  · have h1 := h1 (ς * s) p hs (by linarith [(T i).radius_pos])
    have h2 : (ς * ⟨s, p.1⟩ : ℂ) = ⟨ς * s, ς * p.1⟩ := by
      apply Complex.ext <;> simp
    have h3 : (T i).cutoff (2 * p.2) = 1 := (T i).cutoff_eq_one (by
      rw [norm_mul, Complex.norm_two]
      linarith)
    rw [hς1] at h1
    rw [h1, h2, ha.eval_eq _ _ _ hs, endPolynomial, h3, one_smul, ← mul_assoc, ← exp_add]
    congr 3
    push_cast
    ring

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {b₀ : Y → Fin 3 → ℝ} [T2Space Y]
  [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn hn1

/-- **Normal sections in several flat tubes** can be changed on compact sets so that they are
holomorphic multiples of a given holomorphic section there. -/
theorem exists_isSeam_biUnion
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {J : Type*} {T : J → LinearTube e} {ν k : J → ℝ}
    {R : J → ℂ → ℂ[X]} {c : ℝ} (hc : 0 < c) {Ω : Set (ℝ × Y)} {σ σ' P B : ℝ → Y → ℍ[ℝ]}
    {q : ℝ → Y → ℂ} (hσ' : IsNormalSection he u v Ω σ' P B)
    (hp : IsPositiveMultiple Ω c σ σ') (hq : IsSeam he u Ω ∅ c σ σ' P B q) {s : Set J}
    (hs : s.Finite) {U K : J → Set (ℝ × Y)} (hd : s.PairwiseDisjoint U)
    (hU : ∀ j ∈ s, IsOpen (U j) ∧ U j ⊆ Ω ∧ IsCompact (K j) ∧ K j ⊆ U j)
    (hT : ∀ j ∈ s, (∀ t, (T j).IsAdapted he u (v t) b₀) ∧
      (∀ t, (T j).rotation t = ν j ∧ (T j).shear t = 0) ∧
      (∀ x ∈ U j, x.2 ∈ (T j).image (T j).radius) ∧ ∀ t p, ‖p.2‖ < (T j).radius → (t, T j p) ∈ U j →
        DifferentiableAt ℂ (fun x : ℂ × ℂ => (R j x.1).eval x.2) (flatPoint (ν j) 1 t p) ∧
        σ t (T j p) = orbitSpinor (exp (k j * p.1 * I) *
          (R j ⟨t, p.1⟩).eval (exp (-(ν j * p.1 * I)) * p.2))) :
    ∃ (σ'' P' B' : ℝ → Y → ℍ[ℝ]) (q' : ℝ → Y → ℂ),
      IsNormalSection he u v Ω σ'' P' B' ∧ IsPositiveMultiple Ω c σ σ'' ∧
      (∀ t y, (∀ j ∈ s, (t, y) ∉ U j) → σ'' t y = σ' t y ∧ P' t y = P t y ∧ B' t y = B t y) ∧
      IsSeam he u Ω (⋃ j ∈ s, K j) c σ σ'' P' B' q' := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨σ', P, B, q, hσ', hp, fun _ _ _ => ⟨rfl, rfl, rfl⟩, by simpa using hq⟩
  | @insert j s' hj _ ih =>
    have hs' {i : J} (hi : i ∈ s') : i ∈ insert j s' := mem_insert_of_mem j hi
    obtain ⟨σ₁, P₁, B₁, q₁, h1, h2, h3, h4⟩ := ih (hd.subset fun _ => hs')
      (fun i hi => hU i (hs' hi)) fun i hi => hT i (hs' hi)
    obtain ⟨h5, h6, h7, h8⟩ := hU j (mem_insert j s')
    obtain ⟨h9, h10, h11, h12⟩ := hT j (mem_insert j s')
    have h13 : U j ⊆ Ω \ ⋃ i ∈ s', K i := fun x hx => ⟨h6 hx, fun h => by
      obtain ⟨i, hi, h14⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hd (mem_insert j s') (hs' hi) (ne_of_mem_of_not_mem hi hj).symm) hx
        ((hU i (hs' hi)).2.2.2 h14)⟩
    obtain ⟨σ₂, P₂, B₂, q₂, h14, h15, h16, h17⟩ :=
      exists_isSeam_union hn hn1 hv hv1 h9 h10 hc h1 h2 h4 h5 h13 h7 h8 h11 h12
    refine ⟨σ₂, P₂, B₂, q₂, h14, h15, fun t y h => ?_, ?_⟩
    · obtain ⟨h18, h19, h20, -⟩ := h16 t y (h j (mem_insert j s'))
      obtain ⟨h21, h22, h23⟩ := h3 t y fun i hi => h i (hs' hi)
      exact ⟨h18.trans h21, h19.trans h22, h20.trans h23⟩
    · rwa [biUnion_insert, union_comm]

variable [Finite ι]
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀) {k m m' : ι → ℕ} {ν : ι → ℝ} {V V' : Set Y}
  (hV : IsClosed V) (hVT : ∀ i, Disjoint V ((T i).image (T i).radius)) {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ)

include hd hT hV hVT h

/-- **The normal section of a surface**, where it is simple, is a holomorphic multiple of a given
section where ends with many sheets begin. -/
theorem IsSurfaceSection.exists_isNormalSection_isSeam (hV' : IsOpen V') (hVV' : V ⊆ V') (l : ℝ) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r ε : ℝ, 0 < r → r ≤ r₀ → 0 < ε →
      let Ω := simpleRegion T k m m' (S + l) r (2 / 5) \ {p | p.2 ∈ V'}
      ∃ (σ' P B : ℝ → Y → ℍ[ℝ]) (w w' : Fin 3 → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y)
        (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (q : ℝ → Y → ℂ),
        IsTransverseSection he u v σ' ∧ IsNormalSection he u v Ω σ' P B ∧
        IsRetraction e σ' d foot R ∧
        (∀ j, HasEnd e (w j) (fun s => ![σ', P, B] j (-s)) ∧ HasEnd e (w' j) (![σ', P, B] j)) ∧
        IsPositiveMultiple Ω ε σ σ' ∧
        IsSeam he u Ω (seamRegion T k m m' S l r) ε σ σ' P B q := by
  have hv := h.isSteady_field
  have hv1 := h.dotProduct_self
  have hR (i : ι) := (T i).radius_pos
  obtain ⟨S₀, hS₀⟩ := h.exists_isTransverseSection hn hd hT hVT
  -- a cut-off function near the set `V`
  obtain ⟨V₁, hV₁⟩ : ∃ V₁, V₁ = V' \ ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 6} := ⟨_, rfl⟩
  have hV₁o : IsOpen V₁ := hV₁ ▸ hV'.sdiff (isClosed_iUnion_of_finite fun i =>
    (T i).isClosed_image_le (by linarith [hR i]))
  obtain ⟨ψ, hψ1, hψ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := (⊤ : ℕ∞))
    hV (t := V₁) (by
      rw [hV₁o.interior_eq, hV₁]
      refine fun y hy => ⟨hVV' hy, fun h1 => ?_⟩
      obtain ⟨i, p, hp, h1⟩ := mem_iUnion.1 h1
      exact disjoint_left.1 (hVT i) hy ⟨p, lt_of_le_of_lt (show ‖p.2‖ ≤ (T i).radius / 6 from hp)
        (by linarith [hR i]), h1⟩)
  -- the ends with many sheets
  obtain ⟨s, hs⟩ : ∃ s : Set (ι × ℝ), s = {j | j.2 = -1 ∧ 1 < m j.1 ∨ j.2 = 1 ∧ 1 < m' j.1} :=
    ⟨_, rfl⟩
  have hsf : s.Finite := by
    refine (finite_univ.prod (toFinite ({-1, 1} : Set ℝ))).subset fun j hj => ⟨trivial, ?_⟩
    rw [hs] at hj
    exact hj.imp And.left And.left
  have h1 (j : ι × ℝ) (hj : j ∈ s) : ∃ (S₂ κ : ℝ) (Q : ℂ → ℂ[X]), ∀ t p, S₂ < j.2 * t →
      ‖p.2‖ < (T j.1).radius / 6 →
      DifferentiableAt ℂ (fun x : ℂ × ℂ => (Q x.1).eval x.2) (flatPoint (ν j.1) 1 t p) ∧
        σ t (T j.1 p) = orbitSpinor (exp (κ * p.1 * I) *
          (Q ⟨t, p.1⟩).eval (exp (-(ν j.1 * p.1 * I)) * p.2)) := by
    obtain ⟨i, ς⟩ := j
    rw [hs] at hj
    rcases hj with ⟨rfl : ς = -1, hi⟩ | ⟨rfl : ς = 1, hi⟩
    · obtain ⟨S₂, κ, h⟩ := h.isSheetedEnd_left.exists_eq_sheetPolynomial (.inr rfl) hi
      exact ⟨S₂, κ, fun b => sheetPolynomial 1 (a i) ((-1 : ℝ) * b), h⟩
    · obtain ⟨S₂, κ, h⟩ := h.isSheetedEnd_right.exists_eq_sheetPolynomial (.inl rfl) hi
      exact ⟨S₂, κ, fun b => sheetPolynomial 1 (a' i) ((1 : ℝ) * b), h⟩
  choose! S₂ κ Q h1 using h1
  obtain ⟨S₃, hS₃⟩ := (hsf.image S₂).bddAbove
  refine ⟨|l| + |S₀| + |S₃| + 2, fun S hS => ?_⟩
  obtain ⟨r₁, hr₁, h2⟩ := hS₀ (S + l + 2) (by
    linarith [neg_abs_le l, le_abs_self S₀, abs_nonneg S₃])
  obtain ⟨r₀, hr₀, hr₀1, hr₀T⟩ : ∃ r₀ > 0, r₀ ≤ r₁ ∧ ∀ i, r₀ < (T i).radius := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ r₁ ∧ ∀ i, r < (T i).radius :=
      ((eventually_le_nhds hr₁).and (eventually_all.2 fun i =>
        eventually_lt_nhds (hR i))).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h).exists
  refine ⟨r₀, hr₀, fun r ε hr hr' hε => ?_⟩
  obtain ⟨σ₁, h3, hσ₁, h4⟩ := h2 (r / 2) (half_pos hr) (by linarith)
  obtain ⟨w₁, w₁', h5, h6⟩ := hσ₁.exists_hasEnd he
  obtain ⟨χ₁, hχ₁, hχ01, hχ1, hχ0⟩ := exists_simpleRegion_cutoff he k m m' (T := T)
    (by linarith : S + l + 1 < S + l + 2) (by linarith : r / 2 < 3 / 4 * r)
    (fun i => by linarith [hr₀T i]) (by norm_num : (1 / 3 : ℝ) < 2 / 5) (by norm_num)
  obtain ⟨χ, hχe⟩ : ∃ χ : ℝ → Y → ℝ, χ = fun t y => χ₁ t y * (1 - ψ y) := ⟨_, rfl⟩
  have hχ : HasBoundedDerivs e χ := hχe ▸ (hχ₁.prodMk he (hasBoundedDerivs_const he
    ψ.contMDiff)).comp he (Φ := fun p : ℝ × ℝ => p.1 * (1 - p.2)) (by fun_prop)
  have hχ' {p : ℝ × Y} (hp : χ p.1 p.2 ≠ 0) : 0 < χ₁ p.1 p.2 ∧ p.2 ∉ V := by
    rw [hχe] at hp
    refine ⟨(hχ01 p.1 p.2).1.lt_of_ne' (left_ne_zero_of_mul hp), fun h1 => hp ?_⟩
    have h2 : ∀ᶠ y in 𝓝 p.2, ψ y = 1 := nhds_le_nhdsSet h1 hψ1
    simp [h2.self_of_nhds]
  have h7 (p : ℝ × Y) (hp : χ p.1 p.2 ≠ 0) : ∀ᶠ q in 𝓝 p, σ₁ q.1 q.2 = σ q.1 q.2 :=
    (hχ.contMDiff.continuous.continuousAt.eventually_ne hp).mono fun q hq => h4 q (hχ0 q (hχ' hq).1)
  obtain ⟨σ₂, P, B, w, w', h8, h9, h10, h11⟩ := h3.exists_isNormalSection hn hn1 hv hv1 hχ.contMDiff
    hχ.exists_norm_le (fun t y ht h0 b => by
      have h8 := h7 (t, y) ht
      have h9 := (h.isMovingSectionAt (t, y) (hχ' ht).2).defect_eq_zero
        (fun i p hp => (hT i t).field_eq p hp) (fun i t' hi h => ?_)
        (h8.self_of_nhds.symm.trans h0) b
      · rwa [defect, ← pathDeriv_congr h8] at h9
      · exact (hχ0 (t, y) (hχ' ht).1 i).1 hi ⟨(t', 0), by simpa using half_pos hr, h.symm⟩)
    h5 h6 (half_pos hε)
  obtain ⟨q, hq⟩ := h11.exists_isSeam (he := he) (u := u) (half_pos hε) (half_lt_self hε)
    ⟨h3.contMDiff, h3.exists_norm_le⟩ ⟨h8.contMDiff, h8.exists_norm_le⟩ P B
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (ℝ × Y), Ω = {p | χ p.1 p.2 = 1} := ⟨_, rfl⟩
  rw [← hΩ] at h9
  have hΩσ (p : ℝ × Y) (hp : p ∈ Ω) : σ p.1 p.2 = σ₁ p.1 p.2 := by
    rw [hΩ] at hp
    exact (h7 p (hp.trans_ne one_ne_zero)).self_of_nhds.symm
  -- the parts of the tubes where the section changes
  have hS' : 0 < 2 * S + l ∧ 1 < S := by
    constructor <;> linarith [neg_abs_le l, abs_nonneg l, abs_nonneg S₀, abs_nonneg S₃]
  obtain ⟨U, K, hUd, hK, hU⟩ := exists_seamParts he hd k m m' hS'.2 hS'.1
    (by linarith : 3 / 4 * r < r) (fun i => hr'.trans_lt (hr₀T i)) hs
  have hΩ1 {p : ℝ × Y} (hp : χ₁ p.1 p.2 = 1) (h1 : p.2 ∉ V₁) : p ∈ Ω := by
    rw [hΩ]
    change χ p.1 p.2 = 1
    rw [hχe]
    simp [hp, hψ0 _ h1]
  have hUΩ (j : ι × ℝ) (hj : j ∈ s) : U j ⊆ Ω := fun x hx =>
    hΩ1 (hχ1 x ((hU j hj).2.1 hx)) fun h1 => by
      obtain ⟨p, hp, h12⟩ := ((hU j hj).2.2 x hx).2
      rw [hV₁] at h1
      exact h1.2 (mem_iUnion.2 ⟨j.1, p, (show ‖p.2‖ < (T j.1).radius / 7 from hp).le.trans
        (by linarith [hR j.1]), h12⟩)
  have hUσ (j : ι × ℝ) (hj : j ∈ s) : (∀ t, (T j.1).IsAdapted he u (v t) b₀) ∧
      (∀ t, (T j.1).rotation t = ν j.1 ∧ (T j.1).shear t = 0) ∧
      (∀ x ∈ U j, x.2 ∈ (T j.1).image (T j.1).radius) ∧ ∀ t p, ‖p.2‖ < (T j.1).radius →
        (t, T j.1 p) ∈ U j →
        DifferentiableAt ℂ (fun x : ℂ × ℂ => (Q j x.1).eval x.2) (flatPoint (ν j.1) 1 t p) ∧
        σ t (T j.1 p) = orbitSpinor (exp (κ j * p.1 * I) *
          (Q j ⟨t, p.1⟩).eval (exp (-(ν j.1 * p.1 * I)) * p.2)) := by
    have h12 := (hU j hj).2.2
    refine ⟨hT j.1, h.rotation_eq j.1 ?_, fun x hx =>
      image_subset _ (by linarith [hR j.1]) (h12 x hx).2, fun t p hp hpU => h1 j hj t p ?_ ?_⟩
    · rw [hs] at hj
      exact hj.imp And.right And.right
    · linarith [hS₃ (mem_image_of_mem S₂ hj), le_abs_self S₃, (h12 _ hpU).1.1, abs_nonneg l,
        abs_nonneg S₀]
    · linarith [norm_lt_of_mem_image hp (by linarith [hR j.1]) (h12 _ hpU).2, hR j.1]
  obtain ⟨σ₃, P₃, B₃, q₃, h12, h13, h14, h15⟩ := exists_isSeam_biUnion hn hn1 hv.contMDiff hv1 hε h9
    (h11.mono (subset_univ Ω) (half_le_self hε.le) hΩσ) (hq.mono (subset_univ Ω) subset_rfl hΩσ) hsf
    (T := fun j => T j.1) (ν := fun j => ν j.1) (k := κ) (R := Q) (U := U) (K := K) (b₀ := b₀) hUd
    (fun j hj => ⟨(hU j hj).1.1, hUΩ j hj, (hU j hj).1.2⟩) hUσ
  have h16 (p : ℝ × Y) (hp : p ∉ Ω) : σ₃ p.1 p.2 = σ₂ p.1 p.2 :=
    (h14 p.1 p.2 fun j hj h => hp (hUΩ j hj h)).1
  have h17 := h8.congr_compl h12
    (hΩ ▸ isClosed_eq hχ.contMDiff.continuous continuous_const) h16
  obtain ⟨d, foot, F, h18⟩ := h17.exists_isRetraction hn hn1 hv.toHasBoundedDerivs hv1
  have h19 : simpleRegion T k m m' (S + l) r (2 / 5) \ {p | p.2 ∈ V'} ⊆ Ω := fun p hp => by
    refine hΩ1 (hχ1 p fun i => ⟨fun hi h => (hp.1 i).1 hi (image_subset _ (by linarith) h),
      fun hi h => (hp.1 i).2.1 hi (by linarith), fun hi h => (hp.1 i).2.2 hi (by linarith)⟩)
        fun h => hp.2 ?_
    rw [hV₁] at h
    exact h.1
  have h20 (ς : ℝ) (hς : ς = 1 ∨ ς = -1) (t : ℝ) (ht : S + |l| + 1 ≤ t) (y : Y) (j : Fin 3) :
      ![σ₃, P₃, B₃] j (ς * t) y = ![σ₂, P, B] j (ς * t) y := by
    obtain ⟨h20, h21, h22⟩ := h14 (ς * t) y fun i hi h => by
      have h21 := ((hU i hi).2.2 _ h).1
      rw [hs] at hi
      rcases hi with ⟨h16, -⟩ | ⟨h16, -⟩ <;> rw [h16] at h21 <;> rcases hς with rfl | rfl <;>
        linarith [h21.1, h21.2, le_abs_self l, abs_nonneg l]
    fin_cases j
    exacts [h20, h21, h22]
  have h21 {σ P B : ℝ → Y → ℍ[ℝ]} (h : IsNormalSection he u v Ω σ P B) (j : Fin 3) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => ![σ, P, B] j p.1 p.2 := by
    fin_cases j
    exacts [h.contMDiff, h.contMDiff_form, h.contMDiff_spinor]
  have h22 {f : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f (-p.1) p.2 :=
    hf.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨σ₃, P₃, B₃, w, w', d, foot, F, q₃, h17, h12.mono h19, h18, fun j =>
    ⟨(h10 j).1.congr_of_le he (h22 (h21 h9 j)) (h22 (h21 h12 j)) (R := S + |l| + 1)
      fun t ht y => ?_,
      (h10 j).2.congr_of_le he (h21 h9 j) (h21 h12 j) (R := S + |l| + 1) fun t ht y => ?_⟩,
    h13.mono h19 le_rfl fun _ _ => rfl, h15.mono h19 hK fun _ _ => rfl⟩
  · simpa only [neg_one_mul] using h20 (-1) (.inr rfl) t ht y j
  · simpa only [one_mul] using h20 1 (.inl rfl) t ht y j

end SeibergWitten.VortexEnd
