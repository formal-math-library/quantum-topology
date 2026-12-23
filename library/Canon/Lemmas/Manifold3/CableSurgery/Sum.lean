/-
The reducible surgery on a cable knot is a connected sum.
-/
import Canon.Lemmas.Manifold3.CableSurgery.Transfer
import Canon.Lemmas.Manifold3.CableSurgery.Tube
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist.Basic
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Sum

/-!
# The reducible surgery on a cable knot

Let `C` be the `(p, q)` curve on the boundary torus of a zero-framed tube `T` of a knot `K`.
Surgery of coefficient `p q` on `C` is the connected sum of the surgery of coefficient `q / p` on
the unknot and the surgery of coefficient `p / q` on `K` (Gordon).  The model of the surgery on the
torus knot inside the solid torus is carried into the tube, and one exceptional fibre is replaced
by the part of the sphere outside the tube.

## Main results

* `Manifold3.CableSurgery.exists_isConnectedSum`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Manifold3.TorusKnotSum Knot

noncomputable section

namespace Manifold3.CableSurgery

/-- The gluing data of a surgery along one knot, with a prescribed completion of the slope. -/
theorem exists_knot_data {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {τ : Knot.Tube L}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q r s : ℤ}
    (h : IsOrientedDehnSurgery oY τ (fun _ => p) (fun _ => q) oM) (hdet : s * p - q * r = 1) :
    ∃ (g : Y → M) (k : ℝ × ℂ → M),
      (∀ y ∈ L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ oY.PreservesAt oM g y) ∧
      InjOn g (L.complement : Set Y) ∧ ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM k ∧
      (∀ m, (∃ y ∈ L.complement, g y = m) ∨ ∃ t, k (t, 0) = m) ∧
      (∀ t a θ : ℝ, g (τ 0 ((q : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((a : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
          k (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) ∧
      (∀ t t' : ℝ, k (t, 0) = k (t', 0) → ∃ m : ℤ, t - t' = m * (2 * Real.pi)) ∧
      ∀ t, ∀ y ∈ L.complement, g y ≠ k (t, 0) := by
  have : T2Space M := h.1
  obtain ⟨g, k, hg, hgi, hks, hko, hc, hgl, hki, hav⟩ :=
    h.exists_data_of_det (r := fun _ => r) (s := fun _ => s) fun _ => hdet
  exact ⟨g, k 0, hg, hgi, hks 0, hko 0,
    fun m => (hc m).imp_right fun ⟨i, t, ht⟩ => ⟨t, by rwa [Subsingleton.elim i 0] at ht⟩,
    hgl 0, fun t t' e => (hki 0 0 t t' 0 0 e).2.2, hav 0⟩

variable {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u v r s : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A composition of two oriented local diffeomorphisms is one. -/
theorem regular_comp {N P : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {oN : Manifold.Orientation (𝓡 3) N} {oP : Manifold.Orientation (𝓡 3) P} {f : M → N}
    {g : N → P} {x : M}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧ oM.PreservesAt oN f x)
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f x) ∧ oN.PreservesAt oP g (f x)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g ∘ f) x ∧ oM.PreservesAt oP (g ∘ f) x :=
  ⟨hf.1.comp (K := 𝓡 3) (P := P) hg.1, hg.2.comp hf.2
    (hg.1.contMDiffAt.mdifferentiableAt (by simp)) (hf.1.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The points read into the model of the surgered knot lie off the knot. -/
theorem point_mem_complement_torusKnot (h : Int.gcd s r = 1) (huv : u * r + v * s = 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ knotDomain) (hx0 : sndCoord x ≠ 0) :
    fstCoord (point u v r s (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1))) ≠ 0 ∧
      point u v r s (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1)) ∈
        (Knot.torusKnot s r h).complement := by
  obtain ⟨w1, w2⟩ := (mem_knotDomain_iff hx0).1 hx
  have d2 : planeCoord x + 1 ≠ 0 := fun h0 => w2 (eq_neg_of_add_eq_zero_left h0)
  have hne : (planeCoord x - 1) / (planeCoord x + 1) ≠ 0 := div_ne_zero (sub_ne_zero.2 w1) d2
  refine ⟨point_fst_ne_zero hx0 hne, mem_complement_torusKnot h huv (Or.inr (Or.inr ?_))⟩
  rw [orbitCoord_point huv hx0 hne, Ne, div_eq_one_iff_eq d2]
  exact fun e => two_ne_zero (α := ℂ) (by linear_combination -e)

/-- **The model of the surgery on the cable.** -/
theorem exists_cableModel (T : Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) {p q : ℤ}
    (h : Int.gcd p q = 1) (huv : u * q + v * p = 1) (hC : T.IsTorusCurve p q C) (TC : Tube C)
    (hTC : TC.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) TC ![p * q] ![1] oM) :
    ∃ gC LM : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      (∀ y ∈ C.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gC y ∧
        (Manifold.sphereOrientation 3).PreservesAt oM gC y) ∧
      InjOn gC (C.complement : Set _) ∧
      (∀ x ∈ knotDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LM x ∧
        (Manifold.sphereOrientation 3).PreservesAt oM LM x) ∧
      InjOn LM knotDomain ∧
      (∀ x ∈ knotDomain, sndCoord x ≠ 0 → LM x =
        gC (intoTube T (point u v q p (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1))))) ∧
      (∀ y, sndCoord y = 0 → intoTube T y ∈ C.complement) ∧
      (∀ x ∈ knotDomain, ∀ y, sndCoord y = 0 → LM x ≠ gC (intoTube T y)) ∧
      (∀ x ∈ knotDomain, ∀ y ∈ C.complement, y ∉ range (T 0) → LM x ≠ gC y) ∧
      ∀ m, (∃ x ∈ knotDomain, LM x = m) ∨ (∃ y, sndCoord y = 0 ∧ gC (intoTube T y) = m) ∨
        ∃ y ∈ (range (T 0))ᶜ, gC y = m := by
  have hv : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  have : T2Space M := hM.1
  obtain ⟨τ, hτ, hτo, hτlk⟩ := exists_cableTube T hT hT' h huv hC
  have h1 : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (TC.twist fun _ => p * q)
      (fun _ => 0) (fun _ => 1) oM := by
    refine IsOrientedDehnSurgery.twist (k := fun _ => p * q) (p := fun _ => 0) (q := fun _ => 1) ?_
    rw [hv, hv] at hM
    simpa using hM
  obtain ⟨Θ, hΘ, hTT⟩ := τ.exists_diffeomorph_of_sphereLinkingNumber_eq
    (TC.twist fun _ => p * q) hτo h1.2.1 fun i => by
      rw [hτlk, Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hM.2.1,
        (TC.abelianization_parallel_eq_one_iff i (TC.parallelLoop i) fun _ => rfl).1 (hTC i)]
      ring
  obtain ⟨gC, kC, hgC, hgCi, hkCs, hkCo, hcC, hglC, hkiC, havC⟩ := exists_knot_data
    (h1.of_eqOn_closedBall hτo Θ hΘ hTT) (r := -1) (s := 0) (by norm_num)
  -- the model of the surgery on the torus knot
  obtain ⟨N, tN, cN, mN, oN, hN⟩ := exists_isOrientedDehnSurgery_sphere (sumTube h huv)
    (preservesOrientation_sumTube h huv) (p := fun _ => 0) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  have := hN.1
  obtain ⟨g, k, hg, hgi, hks, hko, hc, hgl, hki, hav⟩ :=
    exists_knot_data hN (r := -1) (s := 0) (by norm_num)
  obtain ⟨LN, hL₁, hL₂, hL₃, hL₄, hL₅⟩ := exists_knotModel h huv hg hgi hks hko hc
    (fun t a θ => by
      have := hgl t a θ
      simpa [sumTube_apply] using this) hki hav
  set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {y | fstCoord y ≠ 0} with hW_def
  have hWo : IsOpen W := isOpen_ne_fun continuous_fstCoord continuous_const
  have hι : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (intoTube T) x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) (intoTube T) x :=
    fun x hx => ⟨(isLocalDiffeomorphAt_intoTube T hx).1, (isLocalDiffeomorphAt_intoTube T hx).2 hT'⟩
  have hιi : InjOn (intoTube T) W := injOn_intoTube T
  have hιT : ∀ x ∈ W, intoTube T x ∈ range (T 0) := fun x hx =>
    image_intoTube T ▸ mem_image_of_mem _ hx
  have hmemN : ∀ z, sumTube h huv 0 z ∈ W := fun z =>
    point_fst_ne_zero (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero z)
  have hcomC : ∀ z, intoTube T (sumTube h huv 0 z) = τ 0 z := fun z => (hτ z).symm
  obtain ⟨Φ, hΦg, hΦk, hΦd, hΦi⟩ := exists_transfer hWo hι hιi hmemN hcomC hg hgi hks hko hgl hki
    hav hgC hgCi hkCs hkCo hglC hkiC havC
  have hcN : ∀ x ∈ W, intoTube T x ∈ C.complement ↔ x ∈ (Knot.torusKnot p q h).complement :=
    fun x hx => mem_complement_iff_of_comp hιi hmemN hcomC hx
  set LM : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M := Φ ∘ LN with hLM_def
  have hLND : ∀ x ∈ knotDomain, LN x ∈ g '' (W ∩ (Knot.torusKnot p q h).complement) ∪
      range fun t => k (t, 0) := by
    intro x hx
    rcases hc (LN x) with ⟨y, hy, e⟩ | ht
    · exact Or.inl ⟨y, ⟨fun hy0 => hL₄ x hx y (Or.inl hy0) e.symm, hy⟩, e⟩
    · exact Or.inr ht
  have hM₁ : ∀ x ∈ knotDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LM x ∧
      (Manifold.sphereOrientation 3).PreservesAt oM LM x := fun x hx =>
    regular_comp (hL₁ x hx) (hΦd _ (hLND x hx))
  have hM₂ : InjOn LM knotDomain := fun x hx y hy e =>
    hL₂ hx hy (hΦi (hLND x hx) (hLND y hy) e)
  -- the points of the outside of the tube and of the fibre inside avoid the model
  have hMout : ∀ x ∈ knotDomain, ∀ y, y ∈ C.complement → y ∉ range (T 0) → LM x ≠ gC y := by
    intro x hx y hy hyT e
    rcases hLND x hx with ⟨y', ⟨hy'W, hy'⟩, e'⟩ | ⟨t, e'⟩ <;>
      rw [hLM_def, Function.comp_apply, ← e'] at e
    · rw [hΦg y' hy'W hy'] at e
      exact hyT (hgCi ((hcN y' hy'W).2 hy') hy e ▸ hιT y' hy'W)
    · rw [hΦk] at e
      exact havC t y hy e.symm
  have hax : ∀ y, sndCoord y = 0 → y ∈ W ∧ y ∈ (Knot.torusKnot p q h).complement := fun y hy =>
    ⟨fstCoord_ne_zero_of_sndCoord hy, mem_complement_torusKnot h huv (Or.inr (Or.inl hy))⟩
  have hMin : ∀ x ∈ knotDomain, ∀ y, sndCoord y = 0 → LM x ≠ gC (intoTube T y) := by
    intro x hx y hy e
    rw [hLM_def, Function.comp_apply, ← hΦg y (hax y hy).1 (hax y hy).2] at e
    exact hL₄ x hx y (Or.inr hy) (hΦi (hLND x hx) (Or.inl ⟨y, hax y hy, rfl⟩) e)
  refine ⟨gC, LM, fun y hy => ⟨isLocalDiffeomorphAt_of_preservesAt C.complement.isOpen hgC hy,
    (hgC y hy).2⟩, hgCi, hM₁, hM₂, fun x hx hx0 => ?_,
    fun y hy => (hcN y (hax y hy).1).2 (hax y hy).2, hMin, fun x hx y hy => hMout x hx y hy,
    fun m => ?_⟩
  · obtain ⟨w, hw⟩ := point_mem_complement_torusKnot h huv hx hx0
    rw [hLM_def, Function.comp_apply, hL₃ x hx hx0, hΦg _ w hw]
  · rcases hcC m with ⟨y, hy, rfl⟩ | ⟨t, rfl⟩
    · by_cases hyT : y ∈ range (T 0)
      · obtain ⟨y', hy', rfl⟩ := (image_intoTube T).symm ▸ hyT
        have hy'N := (hcN y' hy').1 hy
        rcases hL₅ (g y') with ⟨x, hx, e⟩ | ⟨z, hz, e⟩
        · exact Or.inl ⟨x, hx, by rw [hLM_def, Function.comp_apply, e, hΦg y' hy' hy'N]⟩
        · obtain rfl := hgi (mem_complement_torusKnot h huv (by tauto)) hy'N e
          exact Or.inr (Or.inl ⟨z, hz.resolve_left hy', rfl⟩)
      · exact Or.inr (Or.inr ⟨y, hyT, rfl⟩)
    · rcases hL₅ (k (t, 0)) with ⟨x, hx, e⟩ | ⟨z, hz, e⟩
      · exact Or.inl ⟨x, hx, by rw [hLM_def, Function.comp_apply, e, hΦk]⟩
      · exact absurd e (hav t _ (mem_complement_torusKnot h huv (by tauto)))

/-- **The summand of the knot.**  The surgery of coefficient `p / q` along `T` is the model
sphere completed by the outside of the tube. -/
theorem exists_knotSummand (T : Tube K)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) {p q : ℤ}
    (huv' : v * p + u * q = 1) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) B)
      (_ : IsManifold (𝓡 3) ∞ B) (oB : Manifold.Orientation (𝓡 3) B)
      (LB gK : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → B),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oB ∧
      (∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LB x ∧
        (Manifold.sphereOrientation 3).PreservesAt oB LB x) ∧
      InjOn LB axisDomain ∧
      (∀ y₀, sndCoord y₀ = 0 → ∀ᶠ y in 𝓝 y₀, sndCoord y ≠ 0 →
        LB (planePoint ((1 + orbitCoord p q y) / (1 - orbitCoord p q y)) (fibreCoord v u y)) =
          gK (intoTube T (swapSphere y))) ∧
      (∀ y ∈ (range (T 0))ᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gK y ∧
        (Manifold.sphereOrientation 3).PreservesAt oB gK y) ∧
      InjOn gK (range (T 0))ᶜ ∧
      (∀ x ∈ axisDomain, ∀ y, y ∈ (range (T 0))ᶜ → LB x ≠ gK y) ∧
      ∀ b, (∃ x ∈ axisDomain, LB x = b) ∨ ∃ y, y ∈ (range (T 0))ᶜ ∧ gK y = b := by
  set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {y | fstCoord y ≠ 0} with hW_def
  have hWo : IsOpen W := isOpen_ne_fun continuous_fstCoord continuous_const
  have hι : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (intoTube T) x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) (intoTube T) x :=
    fun x hx => ⟨(isLocalDiffeomorphAt_intoTube T hx).1, (isLocalDiffeomorphAt_intoTube T hx).2 hT'⟩
  have hιi : InjOn (intoTube T) W := injOn_intoTube T
  have hιT : ∀ x ∈ W, intoTube T x ∈ range (T 0) := fun x hx =>
    image_intoTube T ▸ mem_image_of_mem _ hx
  have hpq : ∀ _ : Fin 1, IsCoprime p q := fun _ => ⟨v, u, huv'⟩
  obtain ⟨G, tG, cG, mG, oG, hG⟩ := exists_isOrientedDehnSurgery_sphere (SphereTube.tube 0)
    (SphereTube.preservesOrientation_tube 0) (p := fun _ => p) (q := fun _ => q) hpq
  have := hG.1
  obtain ⟨g₀, k₀, hg₀, hg₀i, hks₀, hko₀, hc₀, hgl₀, hki₀, hav₀⟩ :=
    exists_knot_data hG (r := -u) (s := v) (by linarith)
  obtain ⟨LG, d₁, d₂, d₃, -, -, d₆, d₇⟩ := exists_summandModel huv' hg₀ hg₀i hks₀ hko₀ hc₀
    hgl₀ hki₀ hav₀
  obtain ⟨B, tB, cB, mB, oB, hB⟩ := exists_isOrientedDehnSurgery_sphere T hT'
    (p := fun _ => p) (q := fun _ => q) hpq
  have := hB.1
  obtain ⟨gK, kK, hgK, hgKi, hksK, hkoK, hcK, hglK, hkiK, havK⟩ :=
    exists_knot_data hB (r := -u) (s := v) (by linarith)
  have hmemG : ∀ z, SphereTube.tube 0 0 z ∈ W := fstCoord_tubeMap_ne_zero
  have hcomK : ∀ z, intoTube T (SphereTube.tube 0 0 z) = T 0 z := intoTube_tubeMap T
  obtain ⟨Ψ, hΨg, hΨk, hΨd, hΨi⟩ := exists_transfer hWo hι hιi hmemG hcomK hg₀ hg₀i hks₀ hko₀
    hgl₀ hki₀ hav₀ hgK hgKi hksK hkoK hglK hkiK havK
  have hcG : ∀ x ∈ W, intoTube T x ∈ K.complement ↔ x ∈ SphereTube.greatCircle.complement :=
    fun x hx => mem_complement_iff_of_comp hιi hmemG hcomK hx
  have hGD : ∀ x ∈ axisDomain, LG x ∈ g₀ '' (W ∩ SphereTube.greatCircle.complement) ∪
      range fun t => k₀ (t, 0) := by
    intro x hx
    rcases hc₀ (LG x) with ⟨y, hy, e⟩ | ht
    · refine Or.inl ⟨y, ⟨fun hy0 => ?_, hy⟩, e⟩
      refine d₆ x hx (swapSphere y) (by rwa [(swapSphere_apply y).2]) ?_
      rw [swapSphere_swapSphere, e]
    · exact Or.inr ht
  set LB := Ψ ∘ LG with hLB_def
  have b₁ : ∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LB x ∧
      (Manifold.sphereOrientation 3).PreservesAt oB LB x := fun x hx =>
    regular_comp (d₁ x hx) (hΨd _ (hGD x hx))
  have b₂ : InjOn LB axisDomain := fun x hx y hy e => d₂ hx hy (hΨi (hGD x hx) (hGD y hy) e)
  -- the exceptional set of this side
  set Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (range (T 0))ᶜ with hZ_def
  have hZK : ∀ y ∈ Z, y ∈ K.complement := fun y hy =>
    (Knot.Link.mem_complement _ _).2 fun i t e => hy ⟨(t, 0), by
      rw [T.core, ← Subsingleton.elim i 0]
      exact e⟩
  have b₆ : ∀ x ∈ axisDomain, ∀ y, y ∈ Z → LB x ≠ gK y := by
    intro x hx y hy e
    rcases hGD x hx with ⟨y', ⟨hy'W, hy'⟩, e'⟩ | ⟨t, e'⟩ <;>
      rw [hLB_def, Function.comp_apply, ← e'] at e
    · rw [hΨg y' hy'W hy'] at e
      exact hy (hgKi ((hcG y' hy'W).2 hy') (hZK y hy) e ▸ hιT y' hy'W)
    · rw [hΨk] at e
      exact havK t y (hZK y hy) e.symm
  have b₇ : ∀ b, (∃ x ∈ axisDomain, LB x = b) ∨ ∃ y, y ∈ Z ∧ gK y = b := by
    intro b
    rcases hcK b with ⟨y, hy, rfl⟩ | ⟨t, rfl⟩
    · by_cases hyT : y ∈ range (T 0)
      · obtain ⟨y', hy', rfl⟩ := (image_intoTube T).symm ▸ hyT
        have hy'G := (hcG y' hy').1 hy
        rcases d₇ (g₀ y') with ⟨x, hx, e⟩ | ⟨z, hz, e⟩
        · exact Or.inl ⟨x, hx, by rw [hLB_def, Function.comp_apply, e, hΨg y' hy' hy'G]⟩
        · have hz' : fstCoord (swapSphere z) = 0 := by rwa [(swapSphere_apply z).1]
          have hzG : swapSphere z ∈ SphereTube.greatCircle.complement :=
            (mem_complement_greatCircle _).2 (by
              rw [(swapSphere_apply z).2]; exact fstCoord_ne_zero_of_sndCoord hz)
          exact absurd (hg₀i hzG hy'G e ▸ hz') hy'
      · exact Or.inr ⟨y, hyT, rfl⟩
    · rcases d₇ (k₀ (t, 0)) with ⟨x, hx, e⟩ | ⟨z, hz, e⟩
      · exact Or.inl ⟨x, hx, by rw [hLB_def, Function.comp_apply, e, hΨk]⟩
      · exact absurd e (hav₀ t _ ((mem_complement_greatCircle _).2 (by
          rw [(swapSphere_apply z).2]; exact fstCoord_ne_zero_of_sndCoord hz)))
  refine ⟨B, tB, cB, mB, oB, LB, gK, hB, b₁, b₂, fun y₀ hy₀ => ?_,
    fun y hy => ⟨isLocalDiffeomorphAt_of_preservesAt K.complement.isOpen hgK (hZK y hy),
      (hgK y (hZK y hy)).2⟩, hgKi.mono hZK, b₆, b₇⟩
  filter_upwards [d₃ y₀ hy₀, (isOpen_ne_fun continuous_fstCoord continuous_const).mem_nhds
    (fstCoord_ne_zero_of_sndCoord hy₀)] with y hy hy1
  intro hy2
  rw [hLB_def, Function.comp_apply, hy hy2, hΨg _ (show fstCoord (swapSphere y) ≠ 0 by
    rwa [(swapSphere_apply y).1]) ((mem_complement_greatCircle _).2 (by
    rwa [(swapSphere_apply y).2]))]

/-- **The reducible surgery on a cable.**  With `C` the curve of type `(p, q)` on the boundary
torus of the zero-framed tube `T` of `K`, the surgery of coefficient `p q` on `C` is a connected
sum of the surgeries of coefficient `q / p` on the unknot and `p / q` on `K`. -/
theorem exists_isConnectedSum (T : Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) {p q : ℤ}
    (hC : T.IsTorusCurve p q C) (TC : Tube C) (hTC : TC.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) TC ![p * q] ![1] oM)
    (U : Tube Knot.unknot.toSphere) (hU : U.IsZeroFramed)
    (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A)
      (_ : IsManifold (𝓡 3) ∞ A) (oA : Manifold.Orientation (𝓡 3) A)
      (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) B)
      (_ : IsManifold (𝓡 3) ∞ B) (oB : Manifold.Orientation (𝓡 3) B),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![q] ![p] oA ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oB ∧
      IsConnectedSum oA oB oM := by
  have hpq : IsCoprime p q := by
    by_contra hc
    exact T.not_torus_of_not_isCoprime 0 1 hc C fun t => by rw [hC t, one_mul]
  obtain ⟨v, u, hvu⟩ := hpq
  have h : Int.gcd p q = 1 := Int.isCoprime_iff_gcd_eq_one.1 ⟨v, u, hvu⟩
  have huv : u * q + v * p = 1 := by linarith
  have huv' : v * p + u * q = 1 := by linarith
  have hv : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  obtain ⟨gC, LM, hgCreg, hgCi, hM₁, hM₂, hMg, haxC, hMin, hMout, hcov⟩ :=
    exists_cableModel T hT hT' h huv hC TC hTC hM
  obtain ⟨A, tA, cA, mA, oA, LA, gA, hA, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := exists_summand huv
    Surgery.Unknot.greatCircle_eq_unknot_toSphere.symm U
    (fun i => (U.abelianization_parallel_eq_one_iff i (U.parallelLoop i) fun _ => rfl).1 (hU i))
    hU'
  obtain ⟨B, tB, cB, mB, oB, LB, gK, hB, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ :=
    exists_knotSummand T hT' huv'
  have hax : ∀ y, sndCoord y = 0 → fstCoord y ≠ 0 := fun y => fstCoord_ne_zero_of_sndCoord
  obtain ⟨jA, jA₁, jA₂, jA₃, jA₄⟩ := exists_side (gM := gC ∘ intoTube T) (LM := LM) huv
    a₁ a₂ a₃ a₄ a₅ a₆ a₇ hM₁ hM₂ hMg
    (fun y hy => regular_comp ⟨(isLocalDiffeomorphAt_intoTube T (hax y hy)).1,
      (isLocalDiffeomorphAt_intoTube T (hax y hy)).2 hT'⟩ (hgCreg _ (haxC y hy)))
    (fun y hy y' hy' e =>
      injOn_intoTube T (hax y hy) (hax y' hy') (hgCi (haxC y hy) (haxC y' hy') e))
    hMin
  set Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (range (T 0))ᶜ
  have hZC : ∀ y ∈ Z, y ∈ C.complement := fun y hy =>
    (Knot.Link.mem_complement _ _).2 fun i t e => hy ⟨_, by
      rw [← hC, ← Subsingleton.elim i 0]
      exact e⟩
  have hcompat : ∀ y₀, y₀ ∈ Z → ∀ᶠ y in 𝓝 y₀, y ∉ Z →
      ∃ x ∈ axisDomain, 1 / 2 ≤ lat x ∧ LB x = gK y ∧ (LM ∘ halfTurnSphere) x = gC y := by
    intro y₀ hy₀
    set S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      {y' | fstCoord y' ≠ 0 → ∃ x ∈ axisDomain, 1 / 2 ≤ lat x ∧ LB x = gK (intoTube T y') ∧
        LM (halfTurnSphere x) = gC (intoTube T y')}
    have hS : ∀ y', fstCoord y' = 0 → y' ∈ interior S := by
      intro y' hy'
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [((regular_sphereEquiv det_swapPairs y').1.contMDiffAt.continuousAt :
        ContinuousAt swapSphere y').eventually (eventually_exists_lat (u := v) (v := u) (r := p)
          (s := q) (LA := LB) (gA := gK ∘ intoTube T ∘ swapSphere) (LM := LM ∘ halfTurnSphere)
          (gM := gC ∘ intoTube T ∘ swapSphere) huv' b₃
          (fun x hx hx0 => knotModel_halfTurn (g := gC ∘ intoTube T) hMg hx hx0)
          (y₀ := swapSphere y') (by rwa [(swapSphere_apply y').2]))] with y hy hy0
      change sndCoord (swapSphere y) ≠ 0 → ∃ x ∈ axisDomain, 1 / 2 ≤ lat x ∧
        LB x = gK (intoTube T (swapSphere (swapSphere y))) ∧
        LM (halfTurnSphere x) = gC (intoTube T (swapSphere (swapSphere y))) at hy
      rw [swapSphere_swapSphere] at hy
      exact hy (by rwa [(swapSphere_apply y).2])
    filter_upwards [eventually_exists_intoTube_eq T isOpen_interior hS hy₀] with y hy hyZ
    obtain ⟨y', hy'S, hy'W, rfl⟩ := hy (not_not.1 hyZ)
    exact interior_subset hy'S hy'W
  have hτ' : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ halfTurnSphere x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) halfTurnSphere x :=
    regular_sphereEquiv det_halfTurnPlane
  obtain ⟨jB, jB₁, jB₂, jB₃, jB₄⟩ := exists_side_of_germ (Z := Z) (gA := gK) (gM := gC)
    (LM := LM ∘ halfTurnSphere) b₁ b₂ hcompat
    b₄ b₅ b₆ b₇
    (fun x hx => regular_comp (hτ' x) (hM₁ _ (halfTurnSphere_mem_knotDomain hx)))
    (fun x hx y hy e => by
      rw [← halfTurnSphere_halfTurnSphere x, hM₂ (halfTurnSphere_mem_knotDomain hx)
        (halfTurnSphere_mem_knotDomain hy) e, halfTurnSphere_halfTurnSphere])
    (fun y hy => hgCreg y (hZC y hy)) (hgCi.mono hZC)
    (fun x hx y hy => hMout _ (halfTurnSphere_mem_knotDomain hx) y (hZC y hy) hy)
  refine ⟨A, tA, cA, mA, oA, B, tB, cB, mB, oB, hA, ?_,
    isConnectedSum_of_sides a₁ a₂ b₁ b₂ hM₂ jA₁ jA₂ jA₃ jA₄ jB₁ jB₂ jB₃ jB₄ ?_ ?_ ?_ hcov⟩
  · rw [hv, hv]
    exact hB
  · rintro x hx ⟨y, hy, e⟩
    exact hMin x hx y hy e.symm
  · rintro x hx ⟨y, hy, e⟩
    exact hMout x hx y (hZC y hy) hy e.symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    exact hy' (hgCi (hZC y' hy') (haxC y hy) e ▸ image_intoTube T ▸
      mem_image_of_mem _ (hax y hy))

end Manifold3.CableSurgery

end
