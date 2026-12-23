/-
The fibres of maps from `S¹ × Σ_g` to the circle in the class of the projection.
-/
import Canon.Lemmas.ContinuousLog.CircleLift
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Topology.CircleBundle
import Canon.Surface.Basic.Witnesses.Genus
import Canon.Topology.FibersOverCircle

/-!
# Surfaces dual to the projection class of `S¹ × Σ_g`

Let `Σ_g` be the closed orientable surface of genus `g` and let `f : S¹ × Σ_g → S¹` be a map
in the class of the projection to the circle.  If a fibre `f⁻¹(p)` has a product neighbourhood
and is a compact surface, then one of its components is a closed surface of genus at least `g`
(`Surface.exists_le_genus_of_fibre`).  Hence the fibre has complexity at least `2 g - 2`, which
is the lower bound for the Thurston norm of the projection class.

The proof lifts `f` to a real function `F` on `ℝ × Σ_g` that tends to `±∞` at the two ends,
so that the level set `F = r₀` over `p` separates the ends.  Winding once around the circle
across the part of a neighbourhood of the level set that lies over one component defines a
class in `H¹(ℝ × Σ_g; ℤ) = [ℝ × Σ_g, S¹]` which is trivial, and the logarithms of these maps
show that one component alone separates the ends (`Circle.exists_separating_lift`).  The first
cohomology of `Σ_g` injects into that of a separating level set
(`Circle.exists_lift_of_separating`), so the component has first Betti number at least `2 g`.
It has no boundary circle, by invariance of domain, as it has a product neighbourhood in a
3-manifold without boundary.

## Main results

* `Surface.exists_piece_of_fibre`: a component of the fibre carries the first cohomology.
* `Surface.IsOfType.boundaryCount_eq_zero_of_isOpenEmbedding`: a compact surface with a product
  neighbourhood in a 3-manifold without boundary has no boundary circle.
* `Surface.exists_le_genus_of_fibre`: the fibre has a closed component of genus at least `g`.
-/

open Real

open scoped BigOperators

namespace Surface

section Piece

variable {X : Type*} [TopologicalSpace X]

/-- **A component of a fibre that carries the first cohomology.** Let `f` be a map from
`S¹ × X` to the circle that is the projection times the exponential of a real function, so that
it lies in the class of the projection, and let its fibre over `p` have a product
neighbourhood and be cut into finitely many open pieces.  Then for one of the pieces `C j` the
map `C j → X`, the restriction of the projection to `X` composed with the parametrisation of
the fibre by the product structure, is injective on first cohomology: a map `u : X → S¹` has a
real logarithm as soon as its pull-back to `C j` has one. -/
theorem exists_piece_of_fibre [CompactSpace X] [ConnectedSpace X] [NormalSpace (ℝ × X)]
    (f : C(Circle × X, Circle)) (L : C(Circle × X, ℝ)) (hL : ∀ x, f x = x.1 * Circle.exp (L x))
    {U : Set Circle} (hU : IsOpen U) {p : Circle} (hp : p ∈ U)
    (e : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥(f ⁻¹' {p})) (he : ∀ x, ((e x).1 : Circle) = f x)
    {ι : Type*} [Fintype ι] (C : ι → Set ↥(f ⁻¹' {p})) (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = Set.univ) :
    ∃ j, ∀ u : C(X, Circle),
      (∃ v : C(↥(C j), ℝ), ∀ c : ↥(C j),
        Circle.exp (v c) = u ((e.symm (⟨p, hp⟩, (c : ↥(f ⁻¹' {p})))) : Circle × X).2) →
      ∃ w : C(X, ℝ), ∀ y, Circle.exp (w y) = u y := by
  classical
  have hpi := Real.pi_pos
  -- a bound for `L`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |L x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp L.continuous)).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, Circle.exp r₀ = p := ⟨Complex.arg p, Circle.exp_arg p⟩
  -- an arc around `p` inside `U`
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ t : ℝ, |t - r₀| < 2 * ε → Circle.exp t ∈ U := by
    have hopen' : IsOpen (Circle.exp ⁻¹' U) := hU.preimage Circle.exp.continuous
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen' r₀ (by
      show Circle.exp r₀ ∈ U
      rw [hr₀]
      exact hp)
    refine ⟨δ / 2, by positivity, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  -- the covering `ℝ × X → S¹ × X` and the real logarithm `F` of the pull-back of `f`
  let q : C(ℝ × X, Circle × X) :=
    ⟨fun a => (Circle.exp a.1, a.2), (Circle.exp.continuous.comp continuous_fst).prodMk
      continuous_snd⟩
  let F : C(ℝ × X, ℝ) := ⟨fun a => a.1 + L (q a), by fun_prop⟩
  have hF : ∀ a, Circle.exp (F a) = f (q a) := fun a => by
    show Circle.exp (a.1 + L (q a)) = f (q a)
    rw [Circle.exp_add, hL (q a)]
    rfl
  have hFbd : ∀ a : ℝ × X, |F a - a.1| ≤ M := fun a => by
    show |a.1 + L (q a) - a.1| ≤ M
    rw [add_sub_cancel_left]
    exact hM _
  -- a function that climbs from `0` to `2π` across the level `F = r₀`
  let B : C(ℝ × X, ℝ) :=
    ⟨fun a => max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)), by fun_prop⟩
  have hB0 : ∀ a, F a - r₀ < -ε → B a = 0 := by
    intro a ha
    have h1 : (F a - r₀) * (π / ε) + π < 0 := by
      have h2 : (F a - r₀) * (π / ε) < -ε * (π / ε) :=
        mul_lt_mul_of_pos_right ha (by positivity)
      have h3 : -ε * (π / ε) = -π := by field_simp
      linarith
    show max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)) = 0
    rw [min_eq_right (by linarith), max_eq_left h1.le]
  have hB2 : ∀ a, ε < F a - r₀ → B a = 2 * π := by
    intro a ha
    have h1 : 2 * π < (F a - r₀) * (π / ε) + π := by
      have h2 : ε * (π / ε) < (F a - r₀) * (π / ε) :=
        mul_lt_mul_of_pos_right ha (by positivity)
      have h3 : ε * (π / ε) = π := by field_simp
      linarith
    show max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)) = 2 * π
    rw [min_eq_left h1.le, max_eq_right (by positivity)]
  have hBexp : ∀ a, ε < |F a - r₀| → Circle.exp (B a) = 1 := by
    intro a ha
    rcases lt_abs.1 ha with h | h
    · rw [hB2 a h, Circle.exp_two_pi]
    · rw [hB0 a (by linarith), Circle.exp_zero]
  have hBpi : ∀ a, Circle.exp (B a) = Circle.exp π → F a = r₀ := by
    intro a ha
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ha
    have hB_nonneg : 0 ≤ B a := le_max_left _ _
    have hB_le : B a ≤ 2 * π := max_le (by positivity) (min_le_left _ _)
    have hm0 : m = 0 := by
      have h1 : 0 ≤ π * (1 + 2 * (m : ℝ)) := by linarith
      have h2 : 0 ≤ π * (1 - 2 * (m : ℝ)) := by linarith
      have h3 : (0 : ℝ) ≤ 1 + 2 * (m : ℝ) := nonneg_of_mul_nonneg_right h1 hpi
      have h4 : (0 : ℝ) ≤ 1 - 2 * (m : ℝ) := nonneg_of_mul_nonneg_right h2 hpi
      have h5 : (0 : ℤ) ≤ 1 + 2 * m := by exact_mod_cast h3
      have h6 : (0 : ℤ) ≤ 1 - 2 * m := by exact_mod_cast h4
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    -- so the clamp is not active
    have h5 : (F a - r₀) * (π / ε) + π = π := by
      have h6 : max 0 (min (2 * π) ((F a - r₀) * (π / ε) + π)) = π := hm
      rcases le_total (2 * π) ((F a - r₀) * (π / ε) + π) with h7 | h7
      · rw [min_eq_left h7, max_eq_right (by positivity)] at h6
        linarith
      · rw [min_eq_right h7] at h6
        rcases le_total ((F a - r₀) * (π / ε) + π) 0 with h8 | h8
        · rw [max_eq_left h8] at h6
          linarith
        · rwa [max_eq_right h8] at h6
    have h9 : (F a - r₀) * (π / ε) = 0 := by linarith
    rcases mul_eq_zero.1 h9 with h10 | h10
    · linarith
    · exact absurd h10 (by positivity)
  -- points near the level lie over `U`
  have hqU : ∀ a, |F a - r₀| < 2 * ε → q a ∈ f ⁻¹' U := fun a ha => by
    show f (q a) ∈ U
    rw [← hF a]
    exact hεU _ ha
  -- the regions over the pieces
  let R : ι → Set (ℝ × X) := fun j =>
    {a | ∃ h : |F a - r₀| < 2 * ε, (e ⟨q a, hqU a h⟩).2 ∈ C j}
  have hWopen : IsOpen {a : ℝ × X | |F a - r₀| < 2 * ε} :=
    isOpen_lt (continuous_abs.comp (F.continuous.sub continuous_const)) continuous_const
  have hRopen : ∀ j, IsOpen (R j) := by
    intro j
    have hσ : Continuous fun b : {a : ℝ × X | |F a - r₀| < 2 * ε} =>
        (e ⟨q b.1, hqU b.1 b.2⟩).2 :=
      continuous_snd.comp (e.continuous.comp
        (Continuous.subtype_mk (q.continuous.comp continuous_subtype_val) _))
    have hRj : R j = Subtype.val '' ((fun b : {a : ℝ × X | |F a - r₀| < 2 * ε} =>
        (e ⟨q b.1, hqU b.1 b.2⟩).2) ⁻¹' C j) := by
      ext a
      constructor
      · rintro ⟨h, hc⟩
        exact ⟨⟨a, h⟩, hc, rfl⟩
      · rintro ⟨⟨a', h'⟩, hc, rfl⟩
        exact ⟨h', hc⟩
    rw [hRj]
    exact hWopen.isOpenMap_subtype_val _ ((hopen j).preimage hσ)
  have hRdisj : ∀ i j a, a ∈ R i → a ∈ R j → i = j := by
    rintro i j a ⟨h, hi⟩ ⟨h', hj⟩
    by_contra hij
    exact Set.disjoint_left.1 (hdisj hij) hi hj
  have hRcover : ∀ a, |F a - r₀| < 2 * ε → ∃ j, a ∈ R j := by
    intro a h
    have hmem : (e ⟨q a, hqU a h⟩).2 ∈ ⋃ j, C j := hcover ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hmem
    exact ⟨j, h, hj⟩
  -- the maps that wind once across the region over one piece
  have hγcont : ∀ j, Continuous fun a => if a ∈ R j then Circle.exp (B a) else 1 := by
    intro j
    refine continuous_iff_continuousAt.2 fun a => ?_
    by_cases ha : a ∈ R j
    · exact (Circle.exp.continuous.comp B.continuous).continuousAt.congr
        (Filter.eventuallyEq_of_mem ((hRopen j).mem_nhds ha) fun b hb => (if_pos hb).symm)
    · by_cases hW : |F a - r₀| < 2 * ε
      · obtain ⟨i, hi⟩ := hRcover a hW
        refine (continuousAt_const (y := (1 : Circle))).congr
          (Filter.eventuallyEq_of_mem ((hRopen i).mem_nhds hi) fun b hb => ?_)
        exact (if_neg fun hbj => ha ((hRdisj i j b hb hbj) ▸ hi)).symm
      · have hopenW' : IsOpen {b : ℝ × X | ε < |F b - r₀|} :=
          isOpen_lt continuous_const (continuous_abs.comp (F.continuous.sub continuous_const))
        refine (continuousAt_const (y := (1 : Circle))).congr
          (Filter.eventuallyEq_of_mem (hopenW'.mem_nhds (by
            show ε < |F a - r₀|
            linarith [not_lt.1 hW])) fun b hb => ?_)
        by_cases hbR : b ∈ R j
        · rw [if_pos hbR, hBexp b hb]
        · rw [if_neg hbR]
  let γ : ι → C(ℝ × X, Circle) := fun j =>
    ⟨fun a => if a ∈ R j then Circle.exp (B a) else 1, hγcont j⟩
  have hprod : ∀ a, ∏ j, γ j a = Circle.exp (B a) := by
    intro a
    show ∏ j, (if a ∈ R j then Circle.exp (B a) else 1) = Circle.exp (B a)
    by_cases hW : |F a - r₀| < 2 * ε
    · obtain ⟨i, hi⟩ := hRcover a hW
      rw [Finset.prod_eq_single i (fun j _ hji => if_neg fun hj => hji (hRdisj j i a hj hi))
        (fun h => absurd (Finset.mem_univ i) h)]
      exact if_pos hi
    · rw [Finset.prod_eq_one fun j _ => if_neg fun hj : a ∈ R j => hW hj.fst]
      exact (hBexp a (by linarith [not_lt.1 hW])).symm
  -- two slices far away on the two sides of the level
  have hs1 : ∀ y : X, F (r₀ - ε - M - 1, y) - r₀ < -ε := fun y => by
    have := abs_le.1 (hFbd (r₀ - ε - M - 1, y))
    linarith [this.2]
  have hs2 : ∀ y : X, ε < F (r₀ + ε + M + 1, y) - r₀ := fun y => by
    have := abs_le.1 (hFbd (r₀ + ε + M + 1, y))
    linarith [this.1]
  obtain ⟨j, G, t₁, t₂, hneg, hpos, hval⟩ := Circle.exists_separating_lift γ B hprod
    (s₁ := r₀ - ε - M - 1) (s₂ := r₀ + ε + M + 1)
    (fun j y => by
      show (if _ ∈ R j then Circle.exp (B _) else 1) = 1
      rw [hB0 _ (hs1 y), Circle.exp_zero, ite_self])
    (fun j y => by
      show (if _ ∈ R j then Circle.exp (B _) else 1) = 1
      rw [hB2 _ (hs2 y), Circle.exp_two_pi, ite_self])
    (fun y => hB0 _ (hs1 y)) (fun y => hB2 _ (hs2 y))
  -- on the separating level set we are on the piece `C j` of the fibre
  have hne : Circle.exp π ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans Circle.exp_zero.symm)
    have h1 : (2 : ℝ) * m = 1 := by nlinarith
    have h2 : (2 : ℤ) * m = 1 := by exact_mod_cast h1
    omega
  have hQR : ∀ a, G a = 0 → a ∈ R j := by
    intro a ha
    by_contra hR
    have h1 : γ j a = 1 := if_neg hR
    exact hne ((hval a ha).symm.trans h1)
  have hQF : ∀ a, G a = 0 → F a = r₀ := by
    intro a ha
    have h1 : γ j a = Circle.exp (B a) := if_pos (hQR a ha)
    exact hBpi a (h1.symm.trans (hval a ha))
  have hQW : ∀ a, G a = 0 → |F a - r₀| < 2 * ε := fun a ha => by
    rw [hQF a ha, sub_self, abs_zero]
    positivity
  have hQC : ∀ a (ha : G a = 0), (e ⟨q a, hqU a (hQW a ha)⟩).2 ∈ C j := fun a ha => by
    obtain ⟨h, hc⟩ := hQR a ha
    exact hc
  refine ⟨j, fun u => ?_⟩
  rintro ⟨v, hv⟩
  let τ : C(↥(G ⁻¹' {0}), ↥(C j)) :=
    ⟨fun a => ⟨(e ⟨q a.1, hqU a.1 (hQW a.1 a.2)⟩).2, hQC a.1 a.2⟩,
      Continuous.subtype_mk (continuous_snd.comp (e.continuous.comp
        (Continuous.subtype_mk (q.continuous.comp continuous_subtype_val) _))) _⟩
  refine Circle.exists_lift_of_separating G hneg hpos u (v.comp τ) fun a => ?_
  show Circle.exp (v (τ a)) = u a.1.2
  rw [hv (τ a)]
  -- the parametrisation of the fibre brings the point back
  have hfq : f (q a.1) = p := by rw [← hF a.1, hQF a.1 a.2, hr₀]
  have h1 : e ⟨q a.1, hqU a.1 (hQW a.1 a.2)⟩ =
      (⟨p, hp⟩, (e ⟨q a.1, hqU a.1 (hQW a.1 a.2)⟩).2) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [he]
    exact hfq
  have h2 : e.symm (⟨p, hp⟩, ((τ a : ↥(C j)) : ↥(f ⁻¹' {p}))) =
      ⟨q a.1, hqU a.1 (hQW a.1 a.2)⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact h1.symm
  rw [h2]
  rfl

end Piece

/-- The product of the circle and the standard surface of genus `g` is locally homeomorphic to
the three-dimensional space `ℝ × ℝ²`. -/
theorem exists_chart_circle_prod_standard (g : ℕ) (y : Circle × standard g) :
    ∃ ψ : OpenPartialHomeomorph (Circle × standard g) (ℝ × EuclideanSpace ℝ (Fin 2)),
      y ∈ ψ.source := by
  obtain ⟨ψ₂, hψ₂⟩ := StandardModel.exists_chart g y.2
  obtain ⟨s, hs⟩ := Circle.isAddQuotientCoveringMap_exp.surjective y.1
  obtain ⟨ψ₁, hψ₁, hexp⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph s
  refine ⟨ψ₁.symm.prod ψ₂, ?_⟩
  have h1 : y.1 ∈ ψ₁.target := by
    rw [← hs, hexp]
    exact ψ₁.map_source hψ₁
  exact ⟨h1, hψ₂⟩

/-- **A surface with a product neighbourhood in a 3-manifold without boundary has no boundary.**
If `S` is a compact surface of genus `g` with `n` boundary circles and the product `U × S`, for
a nonempty subset `U` of the circle, embeds as an open set into a space `N` that is locally
homeomorphic to `ℝ × ℝ²`, then `n = 0`. -/
theorem IsOfType.boundaryCount_eq_zero_of_isOpenEmbedding {S : Type*} [TopologicalSpace S]
    {g n : ℕ} (h : IsOfType S g n 0) {U : Set Circle} (hU : U.Nonempty) {N : Type*}
    [TopologicalSpace N]
    (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (ℝ × EuclideanSpace ℝ (Fin 2)), x ∈ φ.source)
    (j : ↥U × S → N) (hj : Topology.IsOpenEmbedding j) : n = 0 := by
  obtain ⟨s₀⟩ := h.nonempty
  obtain ⟨D, P, hD, -, -, hP, ⟨hS⟩⟩ := h
  obtain ⟨t₀, ht₀⟩ := hU
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  -- the inclusion of `U × S` into `S¹ × Σ_g` is a continuous injection of 3-manifolds
  let ι : ↥U × S → Circle × standard g := fun x => ((x.1 : Circle), ((hS x.2 : _) : standard g))
  have hιc : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp (hS.continuous.comp continuous_snd))
  have hιi : Function.Injective ι := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ hh
    have h1 : (t : Circle) = t' := congrArg Prod.fst hh
    have h2 : ((hS s : _) : standard g) = hS s' := congrArg Prod.snd hh
    exact Prod.ext (Subtype.ext h1) (hS.injective (Subtype.ext h2))
  have hsrc : ∀ x : ↥U × S, ∃ φ : OpenPartialHomeomorph (↥U × S)
      (ℝ × EuclideanSpace ℝ (Fin 2)), x ∈ φ.source := by
    intro x
    obtain ⟨φ, hφ⟩ := hN (j x)
    have : Nonempty (↥U × S) := ⟨x⟩
    exact ⟨(hj.toOpenPartialHomeomorph j).trans φ, ⟨Set.mem_univ x, hφ⟩⟩
  have hopenmap : IsOpenMap ι :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := ℝ × EuclideanSpace ℝ (Fin 2))
      (F := ℝ × EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id
      hsrc (exists_chart_circle_prod_standard g) hιc hιi
  -- so the part of `Σ_g` outside the discs is open; it is closed and not empty
  have hKopen : IsOpen ((⋃ i, D i '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := by
    have h1 : ((⋃ i, D i '' Metric.ball 0 1) ∪
        ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
        (fun y : standard g => ((t₀ : Circle), y)) ⁻¹' (Set.range ι) := by
      ext y
      constructor
      · intro hy
        exact ⟨(⟨t₀, ht₀⟩, hS.symm ⟨y, hy⟩), by simp [ι]⟩
      · rintro ⟨⟨t, s⟩, hts⟩
        have h2 : ((hS s : _) : standard g) = y := congrArg Prod.snd hts
        rw [← h2]
        exact (hS s).2
    rw [h1]
    exact hopenmap.isOpen_range.preimage (by fun_prop)
  have hKclosed : IsClosed ((⋃ i, D i '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := by
    refine IsOpen.isClosed_compl ?_
    rw [Finset.coe_empty, Set.union_empty]
    exact isOpen_iUnion fun i => (hD i).isOpenMap _ Metric.isOpen_ball
  have : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  have huniv := IsClopen.eq_univ ⟨hKclosed, hKopen⟩ ⟨_, (hS s₀).2⟩
  -- hence there is no disc
  by_contra hn
  have hmem : D ⟨0, Nat.pos_of_ne_zero hn⟩ 0 ∈ ((⋃ i, D i '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := huniv ▸ Set.mem_univ _
  exact hmem (Or.inl (Set.mem_iUnion.2 ⟨_, 0, Metric.mem_ball_self one_pos, rfl⟩))

/-- **The fibre of a map `S¹ × Σ_g → S¹` in the class of the projection.** Let `f` be a map
from `S¹ × Σ_g` to the circle that induces on fundamental groups the same homomorphism to `ℤ`
as the projection to the circle, and let the fibre of `f` over `p` have a product neighbourhood
and be a compact surface with components `C j` of genus `gs j` with `ns j` boundary circles.
Then one of the components is a closed surface of genus at least `g`. -/
theorem exists_le_genus_of_fibre (g : ℕ) (f : C(Circle × standard g, Circle))
    (x₀ : Circle × standard g)
    (hf : ∀ γ : FundamentalGroup (Circle × standard g) x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) =
        Circle.windingNumber x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ γ))
    {U : Set Circle} (hU : IsOpen U) {p : Circle} (hp : p ∈ U)
    (e : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥(f ⁻¹' {p})) (he : ∀ x, ((e x).1 : Circle) = f x)
    {k : ℕ} (C : Fin k → Set ↥(f ⁻¹' {p})) (gs ns : Fin k → ℕ) (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = Set.univ)
    (htype : ∀ j, IsOfType (C j) (gs j) (ns j) 0) :
    ∃ j, ns j = 0 ∧ g ≤ gs j := by
  -- the topology of `S¹ × Σ_g`
  have hcompact : CompactSpace (standard g) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  have hpcS : PathConnectedSpace (standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
  have hlpcS : LocallyPathConnectedSpace (standard g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (standard g)
  have hpcC : PathConnectedSpace Circle := by
    rw [pathConnectedSpace_iff_univ,
      ← Set.range_eq_univ.2 Circle.isAddQuotientCoveringMap_exp.surjective]
    exact isPathConnected_range Circle.exp.continuous
  have hlpcC : LocallyPathConnectedSpace Circle := Circle.locallyPathConnectedSpace
  -- `f` is the projection times an exponential
  obtain ⟨L, hL⟩ := Circle.exists_lift_div_of_fundamentalGroupEquiv_map_eq f
    (ContinuousMap.fst : C(Circle × standard g, Circle)) x₀ (fun γ => by
      have h := hf γ
      rwa [show Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) =
          Circle.fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) from
          Circle.ofAdd_round_monodromy_exp _ _,
        show Circle.windingNumber x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ γ) =
          Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ γ) from
          Circle.ofAdd_round_monodromy_exp _ _] at h)
  -- a component that carries the first cohomology of `Σ_g`
  obtain ⟨j, hj⟩ := exists_piece_of_fibre f L hL hU hp e he C hopen hdisj hcover
  -- it has no boundary
  have hemb : Topology.IsOpenEmbedding fun x : ↥U × ↥(C j) =>
      ((e.symm (x.1, (x.2 : ↥(f ⁻¹' {p}))) : ↥(f ⁻¹' U)) : Circle × standard g) :=
    (hU.preimage f.continuous).isOpenEmbedding_subtypeVal.comp
      (e.symm.isOpenEmbedding.comp
        (Topology.IsOpenEmbedding.id.prodMap (hopen j).isOpenEmbedding_subtypeVal))
  have hn : ns j = 0 := (htype j).boundaryCount_eq_zero_of_isOpenEmbedding ⟨p, hp⟩
    (exists_chart_circle_prod_standard g) _ hemb
  refine ⟨j, hn, ?_⟩
  -- compare the ranks of the first cohomology groups
  have htype0 : IsOfType (C j) (gs j) 0 0 := hn ▸ htype j
  obtain ⟨hS⟩ := htype0.nonempty_homeomorph_standard
  obtain ⟨V, hV⟩ : ∃ V : Fin g ⊕ Fin g → standard g → ℂ, ContinuousLog.IsLogBasis V :=
    ⟨_, ContinuousLog.isLogBasis_double (isHoleData_standard g)⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin (gs j) ⊕ Fin (gs j) → standard (gs j) → ℂ,
      ContinuousLog.IsLogBasis W :=
    ⟨_, ContinuousLog.isLogBasis_double (isHoleData_standard (gs j))⟩
  have hcard := hV.card_le_of_circle_injective (hW.comp_homeomorph hS)
    ⟨fun c : ↥(C j) => ((e.symm (⟨p, hp⟩, (c : ↥(f ⁻¹' {p}))) : ↥(f ⁻¹' U)) :
      Circle × standard g).2, by fun_prop⟩ hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

end Surface
