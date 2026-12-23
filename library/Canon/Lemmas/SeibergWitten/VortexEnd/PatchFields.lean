/-
The fields near a current where it is not simple.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.JoinedField
import Canon.Lemmas.SeibergWitten.VortexEnd.RestSection
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePatch

/-!
# The fields on the patches of a current

Where a current has multiplicities we replace the explicit field of its normal section by fields in
tubes about closed orbits. We choose them for all orbits and ends at the same time. The field that
defines the current may move, but not in the tubes.

## Main results

* `SeibergWitten.VortexEnd.exists_patchFields`: the fields on the patches.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

section Near

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {κ ν ρ δ δ' δ₀ K K' : ℝ}
  {R R' : Set (ℝ × ℝ × ℂ)} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}

/-- Fields that are close to fields near a solution in a tube. -/
theorem IsNearTubeField.congr (h : IsNearTubeField he u T κ ν ρ δ K R P g A φ) (hδ : δ + δ₀ ≤ δ')
    (hK : K ≤ K') (hR : ∀ s p, (s, p) ∈ R' → (s, p) ∈ R ∧ ‖A' s (T p) - A s (T p)‖ ≤ δ₀ ∧
      ‖φ' s (T p) - φ s (T p)‖ ≤ δ₀) : IsNearTubeField he u T κ ν ρ δ' K' R' P g A' φ' := by
  obtain ⟨k, θ, hk, hkP, hθ, hθK, h⟩ := h
  refine ⟨k, θ, hk.trans hK, hkP, hθ, fun l hl s y => (hθK l hl s y).trans hK, fun s p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR s p hp
  obtain ⟨h4, h5⟩ := h s p h1
  have h6 := norm_add_le_of_le h2 h4
  have h7 := norm_add_le_of_le h3 h5
  rw [sub_add_sub_cancel] at h6 h7
  exact ⟨by linarith, by linarith⟩

end Near

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {b₀ : Y → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) {S₁ : ℝ}
  (ha : ∀ i, (1 < m i → IsSheets (T i).period (-1 * ν i * (T i).period) S₁ (a i)) ∧
    (1 < m' i → IsSheets (T i).period (1 * ν i * (T i).period) S₁ (a' i)) ∧
    (1 < k i → 1 < m i ∧ 1 < m' i ∧ HasCoreSheets (k i) S₁ (a i) ∧ HasCoreSheets (k i) S₁ (a' i)))
  {l : ℝ} (hl : 0 ≤ l) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f) {ε : ℝ} (hε : 0 < ε)

include hn hn1 hv hv1 hT hd hν ha hl hκ hf hε

/-- **Fields on the patches** about closed orbits. -/
theorem exists_patchFields : ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ {r : ℝ} {Ω : Set (ℝ × Y)}
      {σ P B : ℝ → Y → ℍ[ℝ]}, 0 < r → r ≤ r₀ → IsNormalSection he u v Ω σ P B →
      (∀ i s (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 4 * (T i).radius →
        (s, T i p) ∈ simpleRegion T k m m' (S - 2 + (l + 4)) (3 / 4 * r) (2 / 5) →
          (s, T i p) ∈ Ω) → (∀ j, IsSteady e (![σ, P, B] j)) →
      IsFitted he u T k m m' ν (S - 2) (l + 4) (3 / 4 * r) a a' σ P B →
      ∃ K : ℝ, ∀ τ : ℝ, 0 < τ → ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
        ∃ A φ : {i // 1 < k i} ⊕ {i // 1 < m i} ⊕ {i // 1 < m' i} → ℝ → Y → ℍ[ℝ],
          let D := patch T k m m' (S + l + 1) (S - 1) (2 * r) (2 / 3)
          (∀ i hi, ∃ g, IsNearPotential κ ρ (T i).period (-ν i * (T i).period) S ε
              (sheetPolynomial ρ (a i)) g ∧ IsEndVortex κ ρ S (sheetPolynomial ρ (a i)) g ∧
            IsNearTubeField he u (T i) κ (ν i) ρ (C / ρ) K
              {q | q.1 < -S ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}
              (fun b => sheetPolynomial ρ (a i) (-b)) (fun b => g (-b)) (A (.inr (.inl ⟨i, hi⟩)))
              (φ (.inr (.inl ⟨i, hi⟩)))) ∧
          (∀ i hi, ∃ g, IsNearPotential κ ρ (T i).period (ν i * (T i).period) S ε
              (sheetPolynomial ρ (a' i)) g ∧ IsEndVortex κ ρ S (sheetPolynomial ρ (a' i)) g ∧
            IsNearTubeField he u (T i) κ (ν i) ρ (C / ρ) K
              {q | S < q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius} (sheetPolynomial ρ (a' i)) g
              (A (.inr (.inr ⟨i, hi⟩))) (φ (.inr (.inr ⟨i, hi⟩)))) ∧
          (∀ i hi, IsNearTubeField he u (T i) κ (ν i) ρ (C / ρ) K
            {q | |q.1| < S + l ∧ ‖q.2.2‖ < 2 * r} (fun _ => X ^ k i)
            (fun _ => potential κ (X ^ k i)) (A (.inl ⟨i, hi⟩)) (φ (.inl ⟨i, hi⟩))) ∧
          (∀ j, IsPatchField he u (fun t y => (2 * κ * ρ ^ 2) • v t y - b₀ y) C ρ (ρ ^ τ) (D j)
            (A j) (φ j)) ∧
          (∀ j, ∀ p ∈ D j ∩ simpleRegion T k m m' (S + l) r (1 / 2),
            ‖A j p.1 p.2 - vortexForm he u v f ρ P σ p.1 p.2‖ ≤ C / ρ ∧
              ‖φ j p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ C / ρ) ∧
          ∀ i j, ∀ p ∈ D i ∩ D j, ‖A i p.1 p.2 - A j p.1 p.2‖ ≤ C / ρ ∧
            ‖φ i p.1 p.2 - φ j p.1 p.2‖ ≤ C / ρ := by
  have hv0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (v 0) :=
    hv.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- the ends on both sides
  let E := {i // 1 < m i} ⊕ {i // 1 < m' i}
  have : Finite E := inferInstanceAs (Finite ({i // 1 < m i} ⊕ {i // 1 < m' i}))
  let t : E → ι := Sum.elim Subtype.val Subtype.val
  let ς : E → ℝ := Sum.elim (fun _ => -1) fun _ => 1
  let n : E → ℕ := Sum.elim (fun i => m i) fun i => m' i
  let b (x : E) : Fin (n x) → ℂ → ℂ := match x with
    | .inl i => a i
    | .inr i => a' i
  have hς (x : E) : ς x = 1 ∨ ς x = -1 := by
    rcases x with i | i
    exacts [.inr rfl, .inl rfl]
  have hE (x : E) := IsSheets.exists_endPatch hn hn1 hv0 (hv1 0) (hT (t x) 0) hκ (ν := ν (t x)) (by
    rcases x with i | i
    exacts [hν i (.inl i.2), hν i (.inr i.2)]) hf (hς x) (S₁ := S₁) (k := k (t x)) (a := b x) (by
      rcases x with i | i
      exacts [(ha i).1 i.2, (ha i).2.1 i.2]) hε hl fun hk => by
        rcases x with i | i
        exacts [((ha i).2.2 hk).2.2.1, ((ha i).2.2 hk).2.2.2]
  choose SE hE using hE
  obtain ⟨S₂, hS₂⟩ := Finite.exists_le SE
  refine ⟨max 2 S₂, fun S hS => ?_⟩
  obtain ⟨hS, hSE⟩ := max_le_iff.1 hS
  choose rE hrE hE using fun x => hE x S ((hS₂ x).trans hSE)
  obtain ⟨r₁, hr₁⟩ := Finite.exists_ge fun x => (⟨rE x, hrE x⟩ : {x : ℝ // 0 < x})
  obtain ⟨r₂, hr₂⟩ := Finite.exists_ge fun i => (⟨(T i).radius / 8, by
    have := (T i).radius_pos; positivity⟩ : {x : ℝ // 0 < x})
  refine ⟨min r₁ r₂, lt_min r₁.2 r₂.2, ?_⟩
  intro r Ω σ P B hr hr' hσ hΩ hs hF
  obtain ⟨hrr₁, hrr₂⟩ := le_min_iff.1 hr'
  have hrT (i : ι) : 8 * r ≤ (T i).radius := by
    have h1 : (r₂ : ℝ) ≤ (T i).radius / 8 := hr₂ i
    linarith
  -- in the tubes the field rests
  obtain ⟨σ', P', B', hσ', hs', hnear⟩ := hσ.exists_rest (T := T) (w := v 0) (a := 3 / 4)
    (by norm_num) fun i t p hp => ((hT i t).field_eq p hp).trans ((hT i 0).field_eq p hp).symm
  choose w w' hw using fun j => (hs' j (hs j)).exists_hasEnd he
  -- the sections in the tubes
  obtain ⟨c₀, hc₀, hlarge⟩ := hF.exists_large
  obtain ⟨σ₀, hσ₀, hsec⟩ := hF.exists_section
  choose! jC θC hfC hθC using fun i => (hsec i).2.2
  have hsecE (x : E) : ∃ L j θ h, IsTubeSection he u (T (t x)) (ν (t x)) (ς x) j (b x) L σ₀ θ h ∧
      ∀ s p, S - 2 ≤ ς x * s → ‖p.2‖ ≤ 3 / 4 * (T (t x)).radius →
        ς x * s ≤ S + l + 2 ∨ 2 / 5 * (T (t x)).radius ≤ ‖p.2‖ → (s, p) ∈ L := by
    rcases x with i | i
    · obtain ⟨j, θ, h, h1⟩ := (hsec i).1 i.2
      exact ⟨_, j, θ, h, h1, fun s p (h2 : S - 2 ≤ -1 * s) h3 h4 => ⟨by linarith, h3,
        h4.imp_left fun (h : -1 * s ≤ S + l + 2) => by linarith⟩⟩
    · obtain ⟨j, θ, h, h1⟩ := (hsec i).2.1 i.2
      exact ⟨_, j, θ, h, h1, fun s p (h2 : S - 2 ≤ 1 * s) h3 h4 => ⟨by linarith, h3,
        h4.imp_left fun (h : 1 * s ≤ S + l + 2) => by linarith⟩⟩
  choose LE jE θE hfE hθE hLE using hsecE
  have hlargeE (x : E) (s : ℝ) (p : ℝ × ℂ) (hs : S - 2 ≤ ς x * s) :=
    hlarge (t x) s p (by
      rcases x with i | i
      · exact .inl ⟨i.2, by linarith [show S - 2 ≤ -1 * s from hs]⟩
      · exact .inr ⟨i.2, by linarith [show S - 2 ≤ 1 * s from hs]⟩)
  have hmem {i : ι} {s : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius)
      (h1 : 1 < k i → 3 / 4 * r ≤ ‖p.2‖) (h2 : |s| ≤ S + l + 2 ∨ 2 / 5 * (T i).radius ≤ ‖p.2‖) :
      (s, T i p) ∈ simpleRegion T k m m' (S - 2 + (l + 4)) (3 / 4 * r) (2 / 5) := by
    refine (mem_simpleRegion_iff hd hp (fun j => by linarith [hrT j]) (by norm_num)).2
      ⟨h1, fun _ h => h2.resolve_left fun h3 => ?_, fun _ h => h2.resolve_left fun h3 => ?_⟩
    · linarith [neg_abs_le s]
    · linarith [le_abs_self s]
  have hE1 (x : E) := hE x (L' := {q | |q.1| ≤ S - 2 + (l + 4) ∧ ‖q.2.2‖ ≤ 4 * (3 / 4 * r)}) hr
    (hrr₁.trans (hr₁ x)) hc₀ hσ' hw (hθE x) (fun s p h1 h2 h3 => ⟨hLE x s p h1 h2 h3, fun h4 => by
      have h5 := hmem (i := t x) (s := s) (by linarith [(T (t x)).radius_pos]) h4
        (h3.imp_left fun h => by
          rcases hς x with h6 | h6 <;> rw [h6] at h h1 <;> rw [abs_le] <;> constructor <;>
            linarith)
      have h6 := hnear (t x) s p h2
      obtain ⟨h7, h8, h9⟩ := h6.self_of_nhds
      rw [h7, h9, pathDirac_congr h8 (h6.mono fun q hq => hq.1)]
      exact ⟨⟨hΩ _ _ _ h2 h5, t x, p, h2, rfl⟩, hσ₀ _ h5, hlargeE x s p h1 h2 h5⟩⟩)
    fun hk => ⟨hθC (t x) hk, fun s p h1 h2 => ⟨by linarith, by linarith⟩⟩
  have hC1 (i : {i // 1 < k i}) := (hθC i i.2).exists_corePatch hn hn1 hv0 (hv1 0) (hT i 0)
    hκ (hν i (.inl ((ha i).2.2 i.2).1)) hf (S := S + l) hr (by linarith [hrT i]) hσ'
    fun s p h1 h2 h3 => ⟨⟨by linarith, by linarith⟩, by
      have h4 : ‖p.2‖ ≤ 3 / 4 * (T i).radius := by linarith [hrT i]
      have h5 := hmem (i := i) (s := s) (by linarith [hrT i]) (fun _ => h2) (.inl h1)
      exact ⟨⟨hΩ _ _ _ h4 h5, i, p, h4, rfl⟩,
        (hσ₀ _ h5).trans (hnear i s p h4).self_of_nhds.1.symm⟩⟩
  choose KE hE using hE1
  choose KC CC ρC hC using hC1
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le KE
  obtain ⟨K₂, hK₂⟩ := Finite.exists_le KC
  obtain ⟨C₂, hC₂⟩ := Finite.exists_le CC
  obtain ⟨ρ₂, hρ₂⟩ := Finite.exists_le ρC
  refine ⟨max K₁ K₂, fun τ hτ => ?_⟩
  choose CE ρE hE using fun x => hE x τ hτ
  obtain ⟨C₁, hC₁⟩ := Finite.exists_le CE
  obtain ⟨ρ₁, hρ₁⟩ := Finite.exists_le ρE
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_ge_atTop
    (max ρ₁ ρ₂)).and ((tendsto_rpow_atTop hτ).eventually_ge_atTop (S + l + 1))))
  refine ⟨max 0 (max C₁ C₂), ρ₀, fun ρ hρ => ?_⟩
  obtain ⟨hρ1, h12, hρτ⟩ := hρ₀ ρ hρ
  obtain ⟨h1, h2⟩ := max_le_iff.1 h12
  choose g AE φE hg hg' hnE hcE hE using fun x => hE x ρ ((hρ₁ x).trans h1)
  choose AC φC hnC hC using fun i => hC i ρ ((hρ₂ i).trans h2)
  set C := max 0 (max C₁ C₂)
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hCρ {x : ℝ} (hx : x ≤ C) : x / ρ ≤ C / ρ := div_le_div_of_nonneg_right hx hρ0.le
  have hCE (x : E) : CE x ≤ C := (hC₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCC (i : {i // 1 < k i}) : CC i ≤ C :=
    (hC₂ i).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC0 : 0 ≤ C / ρ := div_nonneg (le_max_left _ _) hρ0.le
  have hnE (x : E) := (hnE x).congr (δ₀ := 0) (δ' := C / ρ) (K' := max K₁ K₂) (A' := AE x)
    (φ' := φE x) (by linarith [hCρ (hCE x)]) ((hK₁ _).trans (le_max_left _ _))
    fun s p hp => ⟨hp, by simp, by simp⟩
  refine ⟨Sum.elim AC AE, Sum.elim φC φE,
    fun i hi => ⟨g (.inl ⟨i, hi⟩), ?_, hg' (.inl ⟨i, hi⟩), ?_⟩,
    fun i hi => ⟨g (.inr ⟨i, hi⟩), ?_, hg' (.inr ⟨i, hi⟩), ?_⟩, fun i hi => ?_, ?_⟩
  · exact neg_one_mul (ν i) ▸ hg (.inl ⟨i, hi⟩)
  · have h3 := hnE (.inl ⟨i, hi⟩)
    dsimp only [ς, t, b, n, Sum.elim_inl] at h3
    simpa [lt_neg] using h3
  · exact one_mul (ν i) ▸ hg (.inr ⟨i, hi⟩)
  · have h3 := hnE (.inr ⟨i, hi⟩)
    dsimp only [ς, t, b, n, Sum.elim_inr] at h3
    simpa using h3
  · exact (hnC ⟨i, hi⟩).congr (δ₀ := 0) (by simpa using hC0) ((hK₂ _).trans (le_max_right _ _))
      fun s p hp => ⟨hp, by simp, by simp⟩
  -- comparison
  let D := patch T k m m' (S + l + 1) (S - 1) (2 * r) (2 / 3)
  have htube {i j : ι} {y : Y} {a b : ℝ} (hi : y ∈ (T i).image a) (hj : y ∈ (T j).image b)
      (ha : a ≤ (T i).radius) (hb : b ≤ (T j).radius) : i = j := by
    by_contra hij
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨q, hq, h⟩ := hj
    exact disjoint_left.1 (hd hij) ⟨p, lt_of_lt_of_le hp ha, rfl⟩ ⟨q, lt_of_lt_of_le hq hb, h⟩
  have hr0 (i : ι) : 2 * r ≤ (T i).radius ∧ 2 / 3 * (T i).radius ≤ (T i).radius :=
    ⟨by linarith [hrT i], by linarith [hrT i]⟩
  have hDE (x : E) (p : ℝ × Y) (hp : p ∈ D (.inr x)) :
      S - 1 < ς x * p.1 ∧ p.2 ∈ (T (t x)).image (2 / 3 * (T (t x)).radius) := by
    rcases x with i | i
    · exact ⟨show S - 1 < -1 * p.1 by linarith [hp.1], hp.2⟩
    · exact ⟨show S - 1 < 1 * p.1 by linarith [hp.1], hp.2⟩
  have hEE (x x' : E) (p : ℝ × Y) (hp : p ∈ D (.inr x)) (hp' : p ∈ D (.inr x')) : x = x' := by
    have h3 : t x = t x' := htube (hDE x p hp).2 (hDE x' p hp').2 (hr0 _).2 (hr0 _).2
    rcases x with i | i <;> rcases x' with i' | i'
    · exact congrArg Sum.inl (Subtype.ext h3)
    · linarith [hp.1, hp'.1]
    · linarith [hp.1, hp'.1]
    · exact congrArg Sum.inr (Subtype.ext h3)
  have hEC (x : E) (i : {i // 1 < k i}) (p : ℝ × Y) (hp : p ∈ D (.inr x)) (hi : p ∈ D (.inl i)) :
      ‖AE x p.1 p.2 - AC i p.1 p.2‖ ≤ C / ρ ∧ ‖φE x p.1 p.2 - φC i p.1 p.2‖ ≤ C / ρ := by
    obtain ⟨hs, q, hq, hqp⟩ := hDE x p hp
    obtain ⟨i, hk⟩ := i
    obtain rfl : t x = i := htube ⟨q, hq, hqp⟩ hi.2 (hr0 _).2 (hr0 _).1
    have hq2 : ‖q.2‖ < 2 * r :=
      ((T (t x)).apply_mem_image (lt_of_lt_of_le hq (hr0 _).2) (hr0 _).1).1 (hqp ▸ hi.2)
    have hs' : ς x * p.1 < S + l + 1 := by
      refine (le_abs_self _).trans_lt ?_
      rw [abs_mul, show |ς x| = 1 by rcases hς x with h | h <;> simp [h], one_mul]
      exact hi.1
    obtain ⟨h3, h4⟩ := (hE x p.1 q hs hq).2.2.2.2.2 hk hs' hq2
    obtain ⟨h5, h6⟩ := (hC ⟨t x, hk⟩ p.1 q hi.1 hq2).2.2.1
    rw [← hqp, h5, h6]
    exact ⟨h3.trans (hCρ (hCE x)), h4.trans (hCρ (hCE x))⟩
  have hdist {i : ι} {s : ℝ} {p : ℝ × ℂ} {A φ : ℍ[ℝ]} {c : ℝ} (hp : ‖p.2‖ < 2 / 3 * (T i).radius)
      (hc : c ≤ C) (h : ‖A - vortexForm he u (fun _ => v 0) f ρ P' σ' s (T i p)‖ ≤ c / ρ ∧
        ‖φ - vortexSpinor κ f ρ σ' B' s (T i p)‖ ≤ c / ρ) :
      ‖A - vortexForm he u v f ρ P σ s (T i p)‖ ≤ C / ρ ∧
        ‖φ - vortexSpinor κ f ρ σ B s (T i p)‖ ≤ C / ρ := by
    have h3 := hnear i s p (by linarith [(T i).radius_pos])
    obtain ⟨h4, h5, h6⟩ := h3.self_of_nhds
    have h7 : v 0 (T i p) = v s (T i p) := by
      rw [(hT i 0).field_eq, (hT i s).field_eq] <;> linarith [(T i).radius_pos]
    rw [vortexForm_congr f ρ h7 h5 (h3.mono fun q hq => hq.1), vortexSpinor, h4, h6] at h
    exact h.imp (hCρ hc).trans' (hCρ hc).trans'
  have herr {i : ι} {s : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (A φ : ℝ → Y → ℍ[ℝ]) :
      pathError he u (fun t y => (2 * κ * ρ ^ 2) • v t y - b₀ y) A φ s (T i p) =
        pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v 0 y - b₀ y) A φ s (T i p) := by
    simp only [pathError, (hT i 0).field_eq p hp, (hT i s).field_eq p hp]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | x)
    · have hρC : CC i * ρ ≤ C * ρ := mul_le_mul_of_nonneg_right (hCC i) hρ0.le
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun ς' hς' p hp h => ?_⟩ <;>
        obtain ⟨hs, q, hq, hqp⟩ := hp
      · exact (Prod.ext rfl hqp : (p.1, T i q) = p) ▸
          ⟨(hC i p.1 q hs hq).1, (hC i p.1 q hs hq).2.1⟩
      · exact hqp ▸ (hC i p.1 q hs hq).2.2.2.1.imp hρC.trans' hρC.trans'
      · rw [← hqp, herr (lt_of_lt_of_le hq (hr0 _).1)]
        exact (norm_eq_zero.2 (hC i p.1 q hs hq).2.2.2.2.1).trans_le hC0
      · have h9 : ς' * p.1 ≤ |p.1| := by
          rcases hς' with rfl | rfl
          exacts [(one_mul _).trans_le (le_abs_self _), (neg_one_mul _).trans_le (neg_le_abs _)]
        linarith [show |p.1| < S + l + 1 from hs]
    · have hρC : CE x * ρ ≤ C * ρ := mul_le_mul_of_nonneg_right (hCE x) hρ0.le
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun ς' hς' p hp h => ?_⟩ <;>
        obtain ⟨hs, q, hq, hqp⟩ := hDE x p hp
      · exact (Prod.ext rfl hqp : (p.1, T (t x) q) = p) ▸
          ⟨(hE x p.1 q hs hq).1, (hE x p.1 q hs hq).2.1⟩
      · exact hqp ▸ (hE x p.1 q hs hq).2.2.1.imp hρC.trans' hρC.trans'
      · rw [← hqp, herr (lt_of_lt_of_le hq (hr0 _).2)]
        exact (hE x p.1 q hs hq).2.2.2.1.trans (hCρ (hCE x))
      · obtain rfl : ς x = ς' := by
          rcases hς x with h10 | h10 <;> rcases hς' with rfl | rfl <;> rw [h10] at hs ⊢ <;> linarith
        exact hqp ▸ hcE x p.1 q h (lt_of_lt_of_le hq (hr0 _).2)
  · rintro (i | x) p ⟨hp, h⟩
    · obtain ⟨hs, q, hq, hqp⟩ := hp
      have h3 := (hC i p.1 q hs hq).2.2.2.2.2 (le_of_not_gt fun h9 => (h i).1 i.2 ⟨q, h9, hqp⟩)
      rw [← hqp]
      exact hdist (by linarith [hrT i, show ‖q.2‖ < 2 * r from hq]) (hCC i) h3
    · obtain ⟨hs, q, hq, hqp⟩ := hDE x p hp
      have h3 := (hE x p.1 q hs hq).2.2.2.2.1
        (fun hk => le_of_not_gt fun h10 => (h (t x)).1 hk ⟨q, h10, hqp⟩)
        (or_iff_not_imp_left.2 fun h10 => le_of_not_gt fun h11 => by
          rcases x with i | i
          · exact (h i).2.1 i.2 (by linarith [show ¬ -1 * p.1 ≤ S + l from h10]) ⟨q, h11, hqp⟩
          · exact (h i).2.2 i.2 (by linarith [show ¬ 1 * p.1 ≤ S + l from h10]) ⟨q, h11, hqp⟩)
      rw [← hqp]
      exact hdist hq (hCE x) h3
  · rintro (i | x) (i' | x') p ⟨hp, hp'⟩
    · obtain rfl : i = i' := Subtype.ext (htube hp.2 hp'.2 (hr0 _).1 (hr0 _).1)
      simpa using hC0
    · exact (hEC x' i p hp' hp).imp (norm_sub_rev _ _).trans_le (norm_sub_rev _ _).trans_le
    · exact hEC x i' p hp hp'
    · obtain rfl := hEE x x' p hp hp'
      simpa using hC0

end SeibergWitten.VortexEnd
