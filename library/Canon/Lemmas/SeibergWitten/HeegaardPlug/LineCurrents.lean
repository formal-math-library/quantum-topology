/-
The currents of exact solutions that follow a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurrents
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartPages

/-!
# Currents of lines that follow a disc

Exact solutions follow a holomorphic disc and have the same clocks as solutions whose zeros tend to
its surface. Then the zeros of their limits lie on this surface, too. If the solutions are moved to
early or late times, these zeros lie on the lines of the ends.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_vanishesOn_zeros`: the limits.
* `SeibergWitten.HeegaardPlug.exists_forall_vanishesOn_surface`: also those of moved solutions.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Function Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}

/-- **Near the left edge** the points of a disc lie in disjoint collars. -/
private theorem exists_collars_left [RiemannSurface S] (hb : CurveFamily.IsCurveFamily b)
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u) {w δ₀ : ℝ}
    (hw : 0 < w) (hδ₀ : 0 < δ₀) {P : Fin g → ℂ → S} (hP : ∀ j, IsCollar (range (b j)) w δ₀ (P j))
    {ε' : ℝ} (hε' : 0 < ε') : ∃ ε₁ ∈ Ioc 0 δ₀, ε₁ ≤ ε' ∧
      Pairwise (Disjoint on fun j => P j '' {z | |z.im| < ε₁}) ∧
      ∃ s₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ μ ∈ Ioo 0 ε, ∀ ζ : ℂ, ζ.re ∈ Ioo ε s₁ →
        narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ ∈
          SymmetricProductSpace.mk '' univ.pi fun j => P j '' {z | |z.im| < ε₁} := by
  obtain ⟨ε₁, hd, hε₁⟩ := ((eventually_pairwise_disjoint_collar hP hw hδ₀
    (fun i => isCompact_range (hb.continuous i)) hb.disjoint).and
      (Ioo_mem_nhdsGT (lt_min hδ₀ hε'))).exists
  have hε₂ := lt_min_iff.1 hε₁.2
  let W := SymmetricProductSpace.mk '' univ.pi fun j => P j '' {z | |z.im| < ε₁}
  have hP' (j) := (hP j).mono hε₂.1.le
  have hW : IsOpen W := SymmetricProductSpace.isOpenMap_mk _
    (isOpen_set_pi finite_univ fun j _ => (hP' j).isOpen_image)
  have hbW {z : SymmetricProductSpace S g} (hz : z ∈ torus fun j => range (b j)) : W ∈ 𝓝 z := by
    refine hW.mem_nhds ?_
    obtain ⟨p, hp, rfl⟩ := hz
    refine ⟨p, fun j _ => (hP' j).subset.trans (image_mono fun z (hz : z.im = 0) => ?_) (hp j), rfl⟩
    simpa [hz] using hε₁.1
  have hxy := FloerAnalysis.mem_inter_of_isWhitneyDisk hu
  obtain ⟨s, hs, h1⟩ := exists_forall_narrowDisc_mem_of_lt hu (.inl rfl) (hbW hxy.1.2)
    (hbW hxy.2.2) fun t => hbW (StripDisc.stripForm_mem_of_zero hu t)
  refine ⟨ε₁, ⟨hε₁.1, hε₂.1.le⟩, hε₂.2.le, hd, min s (1 / 2), by positivity,
    fun ε hε μ hμ ζ hζ => ?_⟩
  have hζ' := lt_min_iff.1 hζ.2
  exact h1 ε hε μ hμ ζ ⟨hζ.1, by linarith [hζ'.2, hε.2]⟩
    (by rw [sub_zero, abs_of_pos (hε.1.trans hζ.1)]; exact hζ'.1)

/-- The times of the clocks of a disc are not near the edges of the strip. -/
private theorem exists_forall_mem_of_mem_tsupport {q : ℂ → SymmetricProductSpace S g} {K : Set S}
    {m : ℕ} (Cl : Fin m → StripClock q K) : ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, ∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      ∀ i, ∀ x ∈ tsupport (Cl i).re,
        (1 - 2 * ε + 2 * μ) * x + (ε - μ) ∈ Ioo ε (1 - ε) := by
  have h1 (i : Fin m) : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x ∈ tsupport (Cl i).re, x ∈ Ioo μ (1 - μ) := by
    have h2 := (Cl i).isStripClock.tsupport_subset
    refine (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (h2.trans Ioo_subset_Icc_self)).eventually_forall_of_forall_eventually fun x hx => ?_
    have h3 : IsOpen {p : ℝ × ℝ | p.2 ∈ Ioo p.1 (1 - p.1)} :=
      (isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))
    exact h3.mem_nhds (by simpa using h2 hx)
  obtain ⟨μ₀, hμ₀, h2⟩ := ((eventually_all.2 h1).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨μ₀ / 2, half_pos h2, fun μ hμ ε hε i x hx => ?_⟩
  have h3 := hμ₀ i x hx
  have h4 : 1 / 2 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  constructor <;> nlinarith [h3.1, h3.2, hμ.1, hμ.2]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (ht : (F 0).HasTime)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
include hD hF hw hA hd hd1 hqT ht hshort

/-- **The limit currents** of lines that follow a disc vanish off its surface, if they have the same
clocks as lines with this property. -/
theorem exists_forall_vanishesOn_zeros {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : J} {m : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (D : RegularDisc p a b (c.symm 0) (q x) (q y) u m)
    {Cl : Fin m → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hCl : D.AreClocks Cl) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ)
    (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun {_ _ _ _ _} η N =>
        ∀ (K : ℝ) (v : (y : M) → TangentSpace (𝓡 3) y) (G : Fin 2 → ExactField o) (k : Fin 2 → ℕ)
          (δ' η' : ℝ) (R : N.RigidSurface K κ ℓ C₁ η (fun ζ => stripForm u (ζ.re, ζ.im)) v (G 0)
            (G 1) (q x) (k 0) (k 1) m δ' η'), R.HasClocks Cl → direction N.isFrame v = d →
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
            (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, D.isWhitneyDisk⟩) ((k 1 : ℤ) - k 0) →
          ∀ (r : ℕ → ℝ) (z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M),
          (∀ j, R.IsFollowedBy ε₀ c₀ D₀ q C₀ V u (x, k 0) (y, k 1) r (z j)) →
          (∀ i j, curvatureMean N.isFrame v (R.weight j) (R.test j) (z 0 i) =
            curvatureMean N.isFrame v (R.weight j) (R.test j) (z 1 i)) →
          (∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
            HasZeroLimit N.isFrame v D₀ r (fun i => R.perturbation (r i)) σ (z 1)) →
          ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (U : Ultrafilter ℕ)
            (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
            (Λ : PathForm M →ₗ[ℝ] ℝ), (U : Filter ℕ) ≤ atTop →
            (∀ i, IsZeroForm N.isFrame v (R.perturbation (r (φ (ψ i)))) (z 0 (φ (ψ i))) (τ i)) →
            TendsToCurrent N.frame (fun t => (R.field t).field) U τ Λ →
            IsPositiveCurrent N.frame (fun t => (R.field t).field) Λ →
              VanishesOn (fun t => (R.field t).field) Λ R.zerosᶜ := by
  have hδ₀ := hA.pos
  obtain ⟨ε₁, hε₁, hlim⟩ := exists_forall_exists_limit hD hF hA hd hd1 hqT hshort D.isWhitneyDisk
    D.isHolomorphicDisk C₀
  obtain ⟨μ₀, hμ₀, hclock⟩ := exists_forall_mem_of_mem_tsupport Cl
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine c₀ D₀ hc₀ => ?_⟩
  filter_upwards [exists_forall_vanishesOn_compl hD hF ht hw hA D hCl hκ hℓ C₁ D.isWhitneyDisk]
    with ρ hS
  filter_upwards [hS] with δ₁ ⟨O, hO, ε', hε', s₁, hs₁, Z, hZ, hZF, hZu, hS⟩
  obtain ⟨ε₂, hε₂, hε₂', hdisj, s₃, hs₃, hnarrow⟩ := exists_collars_left hD.isCurveFamily_upper
    D.isWhitneyDisk hw hδ₀ (fun j => hA.isCollar (.inr j)) hε'
  obtain ⟨s₂, hs₂, hlim⟩ := hlim O hO ε₂ hε₂
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_between
    (lt_min (lt_min hs₁ hs₂) (lt_min hs₃ (one_half_pos (α := ℝ))))
  simp only [lt_min_iff] at hs₀'
  obtain ⟨V, hV, hlim⟩ := hlim s₀ ⟨hs₀, hs₀'.1.2⟩ Z hZ hZF hZu ε₀ hε₀ hfine c₀ D₀ hc₀
  have hprod : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
      (F 0).page q ∉ A n := hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1
  refine ⟨V, hV, ((hS s₀ ⟨hs₀, hs₀'.1.1⟩).and (holdsInBalls_of_eventually (hlim.and
    ((hA.toIsShrinking.eventually_disjoint_inner hF hD hshort hprod).and
      (hA.tendsto.eventually_lt_const (lt_min hs₀ (show (0 : ℝ) < 1 / 4 by norm_num)))))
    (f := fun n => min μ₀ (ε n)) fun n => lt_min hμ₀ (hA.pos_left n))).mono ?_⟩
  rintro n d' H μ B' η N - ⟨hS, ⟨hlim, hdis, hεn⟩, hd', hB', hμ⟩
  intro K v G k δ' η' R hRC hdir hk r z hz hm hzero φ hφ
  have hεn' := lt_min_iff.1 hεn
  have hμ' := lt_min_iff.1 hμ.2
  have hε : ε n ∈ Ioo 0 (1 / 4) := ⟨hA.pos_left n, hεn'.2⟩
  choose E Q hQ hQr hQp using fun l => (hz l).exists_followDisc
  obtain ⟨ψ, hψ, h⟩ := hlim k E Q hk (fun l => hdir ▸ hQ l) φ hφ 0 0 _ (.inl ⟨rfl, rfl, rfl⟩)
  choose h1 N' B₁ E' U hL hU hZ' hp using h
  have hpath (l i) : (((Q l).comp (hφ.comp hψ)).shift ((0 : ℕ → ℝ) ∘ ψ)).path i =
      scaledPath (r (φ (ψ i))) (z l (φ (ψ i))) :=
    funext fun t => (congrFun (hQp l (φ (ψ i))) (t + 0)).trans (by rw [add_zero])
  -- the pages of the start lines
  have hU1 (ζ : ℂ) (hζ : ζ.re ∈ Ioo (ε n) (1 - ε n)) :
      U 1 ζ = narrowDisc (ε n) μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ := by
    refine R.eq_narrowDisc D.isHolomorphicDisk (hA.isClosed n) hB' hε ⟨hμ.1, hμ'.2⟩ hzero
      hdis.subset_compl_right (h1 1) (hφ.comp hψ)
      (fun i => ⟨congrFun (hQr 1) (φ (ψ i)), hpath 1 i⟩) (hL 1) hdisj ?_
      ⟨hεn'.1, hs₀'.2.2⟩ (fun ζ hζ => (hU 1 ζ hζ).1) (fun ζ hζ => ⟨(hU 1 ζ ⟨hζ.1, by
        linarith [hζ.2, hs₀'.2.2, hε.2]⟩).2.2.1 hζ.2, hnarrow _ hε _ ⟨hμ.1, hμ'.2⟩ ζ
          ⟨hζ.1, hζ.2.trans hs₀'.2.1⟩⟩) ζ hζ
    rintro j ⟨z, hz, h⟩
    exact hA.notMem (.inr j) z (hz.trans_le hε₂.2) (h ▸ ⟨0, by simp, rfl⟩)
  have hclocks (i : Fin m) := R.integral_clock_eq hD hRC (hA.isClosed n) (hdir ▸ hd1) hε hμ.1
    (Q := fun l => ((Q l).comp (hφ.comp hψ)).shift ((0 : ℕ → ℝ) ∘ ψ)) (fun l => (hQ l).direction_eq)
    h1 (r := r ∘ φ ∘ ψ) (z := fun l i => z l (φ (ψ i))) hpath (fun i j => hm (φ (ψ i)) j) hL
    (U := U 0) (fun ζ hζ p hp => ⟨(hU 0 ζ hζ).1.2 p hp, hU1 ζ hζ ▸ (hU 1 ζ hζ).1.2 p hp⟩) i
    (hclock μ ⟨hμ.1, hμ'.1⟩ (ε n) hε i)
  have hcol (l : Fin g → Fin g ⊕ Fin g) :
      SymmetricProductSpace.mk '' univ.pi (fun j => P (l j) '' {z | |z.im| < ε₂}) ⊆
        SymmetricProductSpace.mk '' univ.pi fun j => P (l j) '' {z | |z.im| < ε'} :=
    image_mono (pi_mono fun j _ => image_mono fun z hz => lt_of_lt_of_le hz hε₂')
  refine ⟨ψ, hψ, fun U₀ τ Λ hU₀ hτ hΛ hΛp => ?_⟩
  have h5 := (hS K R.edge R.field (G 0) (G 1) R.isEdge (by
      have h6 := R.isGuided
      rwa [funext R.curve_eq, funext R.guide_eq] at h6) R.isMovingField _ _ _ _ _ _ (U 0)
    hdis.subset_compl_right (h1 0) (hL 0) (fun ζ hζ => ⟨(hU 0 ζ hζ).1, (hU 0 ζ hζ).2.1,
      fun h => hcol _ ((hU 0 ζ hζ).2.2.1 h), fun h => hcol _ ((hU 0 ζ hζ).2.2.2 h)⟩)
    hclocks U₀ τ Λ inferInstance hU₀ ?_ hΛ hΛp (hZ' 0) {p | k 0 ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2}
    (fun p ⟨_, t, ht⟩ ⟨h, t', _, hw⟩ => exp_ne_zero _
      (hw.symm.trans (((F n).winding_eq_zero_iff _).2 ⟨t, ht.symm⟩)))
    fun p hp' hpU hpZ => hp 0 p hp' hpU fun h t ht => hpZ ⟨h, t, ht⟩).2
  · refine h5.mono (compl_subset_compl.2 ?_)
    rw [← funext R.curve_eq]
    exact union_subset_union_right _ fun p hp => .inr hp
  · have hr (i : ℕ) : (Q 0).strength i = r i := congrFun (hQr 0) i
    refine R.eventually_eq_form (hA.isClosed n) hB' hμ.1 (hdir ▸ hd) (hdir ▸ hd1)
      (Q := ((Q 0).comp (hφ.comp hψ)).shift ((0 : ℕ → ℝ) ∘ ψ)) (hQ 0).direction_eq (h1 0)
      (z := fun i => z 0 (φ (ψ i))) (fun i => (hpath 0 i).trans (by rw [← hr]; rfl)) (s := 0)
      (fun i => ?_) hU₀
    simp only [Pi.zero_apply, add_zero]
    exact (hr _).symm ▸ hτ i

/-- **The limit currents** of exact lines that follow a disc vanish off its surface, and those of
moved lines off the surfaces of its ends. -/
theorem exists_forall_vanishesOn_surface {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : J} {m : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (D : RegularDisc p a b (c.symm 0) (q x) (q y) u m)
    {Cl : Fin m → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hCl : D.AreClocks Cl)
    (h0 : ∀ j, Nonempty (RegularDisc p a b (c.symm 0) (q j) (q j) (.const _ (q j)) 0)) {κ ℓ : ℝ}
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n _ _ _ _} η N =>
        ∀ (K : ℝ) (v : (y : M) → TangentSpace (𝓡 3) y) (G : Fin 2 → ExactField o) (k : Fin 2 → ℕ)
          (δ' η' : ℝ) (R : N.RigidSurface K κ ℓ C₁ η (fun ζ => stripForm u (ζ.re, ζ.im)) v (G 0)
            (G 1) (q x) (k 0) (k 1) m δ' η'), R.HasClocks Cl → direction N.isFrame v = d →
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
            (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, D.isWhitneyDisk⟩) ((k 1 : ℤ) - k 0) →
          ∀ (r : ℕ → ℝ) (z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M),
          (∀ j, R.IsFollowedBy ε₀ c₀ D₀ q C₀ V u (x, k 0) (y, k 1) r (z j)) →
          (∀ i j, curvatureMean N.isFrame v (R.weight j) (R.test j) (z 0 i) =
            curvatureMean N.isFrame v (R.weight j) (R.test j) (z 1 i)) →
          (∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
            HasZeroLimit N.isFrame v D₀ r (fun i => R.perturbation (r i)) σ (z 1)) →
          ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ) (F₀ : ℝ → M → Fin 3 → ℝ) (Z : Set (ℝ × M)), StrictMono φ →
          (s = 0 ∧ F₀ = (fun t => (R.field t).field) ∧ Z = R.zeros ∨
            ∃ i : Fin 2, Tendsto s atTop (![atBot, atTop] i) ∧ F₀ = (fun _ => (G i).field) ∧
            ∃ x' : Fin g ⊕ Fin g → ℝ,
              (∀ j, Tendsto (fun s => R.edge j (s, 0)) (![atBot, atTop] i) (𝓝 (x' j : ℂ))) ∧
              Z = N.surface (fun _ => q (![x, y] i)) (fun j => (N.guide j fun _ => x' j).curve) ∪
                {p | N.field p.2 = 0 ∨ k i ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2}) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (U : Ultrafilter ℕ)
            (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
            (Λ : PathForm M →ₗ[ℝ] ℝ), (U : Filter ℕ) ≤ atTop →
            (∀ i, IsZeroForm N.isFrame v (fun t => R.perturbation (r (φ (ψ i))) (t + s (ψ i)))
              (fun t => z 0 (φ (ψ i)) (t + s (ψ i))) (τ i)) →
            TendsToCurrent N.frame F₀ U τ Λ → IsPositiveCurrent N.frame F₀ Λ →
              VanishesOn F₀ Λ Zᶜ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_vanishesOn_zeros hD hF hw hA hd hd1 hqT ht hshort D hCl hκ
    hℓ C₁ C₀
  choose ε₂ hε₂ h2 using fun i : Fin 2 => exists_forall_vanishesOn_end hD hF hw hA hd hd1 hqT ht
    hshort D.isWhitneyDisk D.isHolomorphicDisk i (h0 _).some hκ hℓ C₁ C₀
  refine ⟨min ε₁ (min (ε₂ 0) (ε₂ 1)), lt_min hε₁ (lt_min (hε₂ 0) (hε₂ 1)),
    fun ε₀ hε₀ hfine c₀ D₀ hc₀ => ?_⟩
  simp only [lt_min_iff] at hε₀
  filter_upwards [h1 ε₀ hε₀.1 hfine c₀ D₀ hc₀, h2 0 ε₀ hε₀.2.1 hfine c₀ D₀ hc₀,
    h2 1 ε₀ hε₀.2.2 hfine c₀ D₀ hc₀] with ρ h1 h2 h3
  filter_upwards [h1, h2, h3] with δ₁ ⟨V₁, hV₁, h1⟩ ⟨V₂, hV₂, h2⟩ ⟨V₃, hV₃, h3⟩
  refine ⟨V₁ ∩ (V₂ ∩ V₃), inter_mem hV₁ (inter_mem hV₂ hV₃),
    (h1.and (h2.and h3)).mono fun η N _ ⟨h1, h2, h3⟩ => ?_⟩
  intro K v G k δ' η' R hRC hdir hk r z hz hm hzero s φ F₀ Z hφ hs
  obtain ⟨rfl, rfl, rfl⟩ | ⟨i, hs, rfl, x', hx', rfl⟩ := hs
  · simpa only [Pi.zero_apply, add_zero] using h1 K v G k δ' η' R hRC hdir hk r z
      (fun j => (hz j).mono inter_subset_left) hm hzero φ hφ
  · obtain ⟨ψ, hψ, h4⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (U : Ultrafilter ℕ)
        (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
        (Λ : PathForm M →ₗ[ℝ] ℝ), (U : Filter ℕ) ≤ atTop →
        (∀ i, IsZeroForm N.isFrame v (fun t => R.perturbation (r (φ (ψ i))) (t + s (ψ i)))
          (fun t => z 0 (φ (ψ i)) (t + s (ψ i))) (τ i)) →
        TendsToCurrent N.frame (fun _ => (G i).field) U τ Λ →
        IsPositiveCurrent N.frame (fun _ => (G i).field) Λ →
          VanishesOn (fun _ => (G i).field) Λ (N.surface (fun _ => q (![x, y] i))
            (fun j => (N.guide j fun _ => x' j).curve) ∪
              {p | k i ≠ 0 ∧ ∃ t, (F _).short (t, 0) = p.2})ᶜ := by
      fin_cases i
      · exact h2 K v G k m δ' η' R hdir hk r (z 0)
          ((hz 0).mono (inter_subset_right.trans inter_subset_left)) s φ x' hφ hs hx'
      · exact h3 K v G k m δ' η' R hdir hk r (z 0)
          ((hz 0).mono (inter_subset_right.trans inter_subset_right)) s φ x' hφ hs hx'
    exact ⟨ψ, hψ, fun U τ Λ hU hτ hΛ hΛp => (h4 U τ Λ hU hτ hΛ hΛp).mono
      (compl_subset_compl.2 (union_subset_union_right _ fun p hp => .inr hp))⟩

end SeibergWitten.HeegaardPlug
