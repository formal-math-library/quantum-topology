/-
Functions of loop systems without loops around the punctures: a basis with leading exponents.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.LeadingQuotient
import Canon.Lemmas.Skein.RogerYang.Independence.SliceMap
import Canon.Lemmas.Skein.RogerYang.Independence.TraceExponent
import Canon.Lemmas.Skein.ChebyshevFrobenius.CharacterHom

/-!
# A basis of loop functions with leading exponents

Let `F` be a punctured surface with a smooth ideal triangulation and `Φ` a map of the skein
algebra at `A = -1` to functions which is `2` at the loops around the punctures, with kernel in
the radical of these relations, and which sends systems of disjoint simple closed curves to
products of values of the curves up to sign.  Then the functions of the systems without loops
around punctures are independent, and they have additive exponents in an ordered group, for which
products have exponents at most the sum and squares exactly the double.

## Main results

* `Skein.RogerYang.exists_loopBasis`: the functions and their exponents.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

noncomputable section

namespace Skein

variable {F : Type u} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The class of the union of a family of pairwise disjoint smooth essential curves is the
monomial of a diagram with positive integers, made of some of these curves. -/
theorem ThreadedDiagram.exists_monomial_eq_curveClass_iUnion (o : Manifold.Orientation (𝓡∂ 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) {m : ℕ} {C : Fin m → Set F}
    (hC : ∀ i, IsSmoothSimpleClosedCurve (C i) ∧ ¬ BoundsSmoothDisk (C i))
    (hd : Pairwise (Function.onFun Disjoint C)) :
    ∃ d : {d : ThreadedDiagram F // ∀ i, 1 ≤ d.colour i},
      d.1.monomial o R A = curveClass o R A (⋃ i, C i) ∧
      ∀ l, ∃ a, Set.range (d.1.curves l) = C a := by
  obtain ⟨N, e, k, hdis, hann, hk, hcl⟩ := exists_primitive_family_of_iUnion o R A hC hd
  obtain ⟨w, h, hw⟩ := exists_of_family (fun i => hC (e i)) hdis hann k
  obtain ⟨n, K, hi, hdi, ha, k'⟩ := w
  obtain rfl : n = N := h
  have hw' : ∀ i, Set.range (K i) = C (e i) ∧ k' i = k i := hw
  refine ⟨⟨⟨n, K, hi, hdi, ha, k'⟩, fun i => ?_⟩, ?_, fun l => ⟨e l, (hw' l).1⟩⟩
  · change 1 ≤ k' i
    rw [(hw' i).2]
    exact hk i
  · rw [hcl]
    change (List.ofFn fun i => curveClass o R A (Set.range (K i)) ^ k' i).prod = _
    simp only [hw']

namespace RogerYang

/-- A circle parametrises the curves of a family of disjoint smooth simple closed curves. -/
theorem exists_circle_family {m : ℕ} {C : Fin m → Set F}
    (hC : ∀ i, IsSmoothSimpleClosedCurve (C i)) (hd : Pairwise (Function.onFun Disjoint C)) :
    ∃ γ : Fin m → C(Circle, F), (∀ i, Function.Injective (γ i)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ i (Circle.exp t)) ∧
      (∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0) ∧
      Pairwise (Function.onFun Disjoint fun i => range (γ i)) ∧ ∀ i, range (γ i) = C i := by
  choose γ h₁ h₂ h₃ _ h₄ using fun i => isSmoothSimpleClosedCurve_iff_exists_circle.1 (hC i)
  exact ⟨γ, h₁, h₂, h₃, fun i j hij => by simpa only [Function.onFun, h₄] using hd hij, h₄⟩

variable [BoundarylessManifold (𝓡∂ 2) F] {Δ : Type v} {E : Type t} [Fintype Δ] [Fintype E]
  {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : F → Sbar}

/-- **The loop functions and their exponents.**  From a map `Φ` of the skein algebra at `-1` to
functions: independent functions indexed by exponents, closed under products with exponents at
most the sum and squares exactly the double, each the product of the values of some disjoint
curves up to sign; and an additive exponent of curves such that every system of disjoint
essential curves without loops around punctures has, up to sign, the function of the sum of the
exponents of its curves, which determines the system up to isotopy. -/
theorem exists_loopBasis (o : Manifold.Orientation (𝓡∂ 2) F) (lam : IdealTriangulation F Δ E)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hS : IsPuncturedSurface ι g s) (hgs : ¬ (g = 0 ∧ s ≤ 2))
    (γV : ↥(Set.range ι)ᶜ → C(Circle, F))
    (hγV : ∀ v, IsSmoothSimpleClosedCurve (range (γV v)) ∧
      IsPeripheralLoopAround (Set.range ι)ᶜ (v : Sbar) (ι '' range (γV v)))
    {X : Type*} (len : C(Circle, F) → X → ℂ)
    (hΦ : ∃ Φ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] (X → ℂ),
      (∀ v, Φ (curveClass o ℂ (-1) (range (γV v))) = 2) ∧
      (∀ a, Φ a = 0 → ∃ m, a ^ m ∈
        puncturesTwo o fun v => curveClass o ℂ (-1) (range (γV v))) ∧
      ∀ (n : ℕ) (γ : Fin n → C(Circle, F)), (∀ i, Function.Injective (γ i)) →
        (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ i (Circle.exp t)) →
        (∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0) →
        Pairwise (Function.onFun Disjoint fun i => range (γ i)) →
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
          ∀ x, Φ (curveClass o ℂ (-1) (⋃ i, range (γ i))) x = σ * ∏ i, len (γ i) x) :
    ∃ (N : ℕ) (S : Set (Lex (Fin N → ℤ))) (φ : S → X → ℂ) (kc : Set F → Lex (Fin N → ℤ)),
      LinearIndependent ℂ φ ∧
      (∀ e e' : S, φ e * φ e' ∈ Submodule.span ℂ
        (φ '' {d | (d : Lex (Fin N → ℤ)) ≤ (e : Lex (Fin N → ℤ)) + (e' : Lex (Fin N → ℤ))})) ∧
      (∀ e : S, ∃ d : S, (d : Lex (Fin N → ℤ)) = (e : Lex (Fin N → ℤ)) + (e : Lex (Fin N → ℤ)) ∧
        ∃ z : ℂ, z ≠ 0 ∧ φ e * φ e - z • φ d ∈ Submodule.span ℂ
          (φ '' {t | (t : Lex (Fin N → ℤ)) < (d : Lex (Fin N → ℤ))})) ∧
      (∀ e, ∃ (m : ℕ) (γ : Fin m → C(Circle, F)) (σ : ℂ), (∀ i, Function.Injective (γ i)) ∧
        φ e = fun x => σ * ∏ i, len (γ i) x) ∧
      (∀ (m : ℕ) (C : Fin m → Set F),
        (∀ i, IsSmoothSimpleClosedCurve (C i) ∧ ¬ BoundsSmoothDisk (C i) ∧
          ∀ v, ¬ IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' C i)) →
        Pairwise (Function.onFun Disjoint C) →
        ∃ e : S, (e : Lex (Fin N → ℤ)) = ∑ i, kc (C i) ∧
          ∀ γ : Fin m → C(Circle, F), (∀ i, Function.Injective (γ i)) →
            (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ i (Circle.exp t)) →
            (∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0) →
            (∀ i, range (γ i) = C i) →
            ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ x, φ e x = σ * ∏ i, len (γ i) x) ∧
      (∀ (m m' : ℕ) (C : Fin m → Set F) (C' : Fin m' → Set F),
        (∀ i, IsSmoothSimpleClosedCurve (C i) ∧ ¬ BoundsSmoothDisk (C i)) →
        Pairwise (Function.onFun Disjoint C) →
        (∀ i, IsSmoothSimpleClosedCurve (C' i) ∧ ¬ BoundsSmoothDisk (C' i)) →
        Pairwise (Function.onFun Disjoint C') →
        ∑ i, kc (C i) = ∑ i, kc (C' i) → SmoothIsotopic (⋃ i, C i) (⋃ i, C' i)) ∧
      (∀ C C' : Set F, IsSmoothMulticurve C → SmoothIsotopic C C' → kc C = kc C') ∧
      ∀ C : Set F, IsSmoothSimpleClosedCurve C → ¬ BoundsSmoothDisk C → 0 < kc C := by
  classical
  have : ConnectedSpace F := hS.isOfType.connectedSpace
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  let : Fintype ↥(Set.range ι)ᶜ := hS.2.2.1.fintype
  have hgs' : (Set.range ι)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2) := fun _ => hgs
  -- the parameter with `w⁻² = -1`
  let w : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hA : w⁻¹ ^ 2 = (-1 : ℂˣ) := Units.ext (by simp [w])
  have hΦ' : ∀ A : ℂˣ, A = -1 → ∃ Φ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] (X → ℂ),
      (∀ v, Φ (curveClass o ℂ A (range (γV v))) = 2) ∧
      (∀ a, Φ a = 0 → ∃ m, a ^ m ∈ Ideal.span
        (range fun v => curveClass o ℂ A (range (γV v)) - 2)) ∧
      (∀ x y : SkeinModule (thickenedOrientation o) ℂ A, x * y = y * x) ∧
      ∀ (n : ℕ) (γ : Fin n → C(Circle, F)), (∀ i, Function.Injective (γ i)) →
        (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ i (Circle.exp t)) →
        (∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0) →
        Pairwise (Function.onFun Disjoint fun i => range (γ i)) →
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
          ∀ x, Φ (curveClass o ℂ A (⋃ i, range (γ i))) x = σ * ∏ i, len (γ i) x := by
    rintro A rfl
    obtain ⟨Φ, h1, h2, h3⟩ := hΦ
    exact ⟨Φ, h1, h2, KCF.mul_comm_of_neg_one (by simp) o, h3⟩
  obtain ⟨Φ, hΦ2, hΦker, hcomm, hval⟩ := hΦ' _ hA
  let P : ↥(Set.range ι)ᶜ → Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ (w⁻¹ ^ 2)) :=
    fun v => ⟨curveClass o ℂ (w⁻¹ ^ 2) (range (γV v)),
      Subalgebra.mem_center_iff.2 fun y => hcomm y _⟩
  obtain ⟨b, Free, N, κ, r, hb, hFree, hκ, hmul, hr, hr', hpow₀, hκ0, hrP, hrJ⟩ :=
    ThreadedDiagram.exists_peripheralExponent o w lam h hS hgs' P
      (fun v => ⟨_, (hγV v).1, (hγV v).2, rfl⟩) 2
  obtain ⟨β, hβ⟩ := exists_basis_curveClass_smoothMulticurveClass o ℂ (w⁻¹ ^ 2)
  have hiso : ∀ {C C' : Set F} (hC : IsSmoothMulticurve C) (hC' : IsSmoothMulticurve C'),
      curveClass o ℂ (w⁻¹ ^ 2) C = curveClass o ℂ (w⁻¹ ^ 2) C' ↔ SmoothIsotopic C C' := by
    intro C C' hC hC'
    rw [← SmoothMulticurveClass.mk_eq_mk_iff hC hC', ← hβ _ _ ⟨hC, rfl⟩, ← hβ _ _ ⟨hC', rfl⟩]
    exact β.injective.eq_iff
  -- the map `r` is the quotient by the relations
  have hΦr : ∀ x, Φ (r x) = Φ x := fun x => by
    have hle : (⨆ v, LinearMap.range
        (LinearMap.mulLeft ℂ (P v : SkeinModule (thickenedOrientation o) ℂ (w⁻¹ ^ 2)) -
          (2 : ℂ) • LinearMap.id)) ≤ LinearMap.ker Φ.toLinearMap := by
      refine iSup_le fun v => ?_
      rintro _ ⟨y, rfl⟩
      funext x
      simp [P, hΦ2, Algebra.smul_def, map_ofNat]
    have h0 : Φ (x - r x) = 0 := LinearMap.mem_ker.1 (hle (hrJ x))
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hker : ∀ x, Φ x = 0 → ∃ m : ℕ, 0 < m ∧ r (x ^ m) = 0 := fun x hx => by
    obtain ⟨m, hm⟩ := hΦker x hx
    refine ⟨m + 1, m.succ_pos, ?_⟩
    have key : ∀ y ∈ Ideal.span (range fun v => curveClass o ℂ (w⁻¹ ^ 2) (range (γV v)) - 2),
        ∀ c, r (c * y) = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        intro c
        rw [mul_sub, hcomm c (curveClass o ℂ (w⁻¹ ^ 2) (range (γV v))), map_sub,
          show curveClass o ℂ (w⁻¹ ^ 2) (range (γV v)) * c =
            (P v : SkeinModule (thickenedOrientation o) ℂ (w⁻¹ ^ 2)) * c from rfl, hrP,
          show c * 2 = (2 : ℂ) • c by rw [Algebra.smul_def, map_ofNat, hcomm], map_smul, sub_self]
      | zero => intro c; rw [mul_zero, map_zero]
      | add y z _ _ hy hz => intro c; rw [mul_add, map_add, hy, hz, add_zero]
      | smul a y _ hy => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hy _
    rw [pow_succ' x m]
    exact key _ hm x
  have hpow : ∀ q ∈ Free, ∀ e (n : ℕ), 0 < n → κ e = n • κ q → e ∈ Free := fun q hq e n _ he => by
    obtain ⟨e', he', he''⟩ := hpow₀ q hq n
    rwa [hκ (he.trans he''.symm)]
  obtain ⟨hind, hprod⟩ := linearIndependent_and_exists_mul_eq (b := b) (κ := κ)
    (fun c d => hmul c d) hκ hr hr' hpow Φ hΦr hker
  -- exponents of curve systems
  let kc : Set F → Lex (Fin N → ℤ) := fun C =>
    if hq : ∃ q, b q = curveClass o ℂ (w⁻¹ ^ 2) C then κ hq.choose else 0
  have hkc : ∀ C q, b q = curveClass o ℂ (w⁻¹ ^ 2) C → kc C = κ q := fun C q hq => by
    have hex : ∃ q, b q = curveClass o ℂ (w⁻¹ ^ 2) C := ⟨q, hq⟩
    simp only [kc, dif_pos hex]
    rw [b.injective (hex.choose_spec.trans hq.symm)]
  have hmc : ∀ C, IsSmoothMulticurve C → ∃ q, b q = curveClass o ℂ (w⁻¹ ^ 2) C := fun C hC => by
    obtain ⟨d, hd, hm⟩ := ThreadedDiagram.exists_monomial_eq_curveClass o ℂ (w⁻¹ ^ 2) hC
    exact ⟨Quot.mk _ ⟨d, hd⟩, by rw [hb]; exact hm⟩
  have hadd : ∀ c d q, b c * b d = b q → κ q = κ c + κ d := fun c d q hcd => by
    obtain ⟨e, z, hz, he, hx⟩ := hmul c d
    by_contra hne
    have hqe : q ≠ e := fun hqe => hne (hqe ▸ he)
    rw [hcd, Module.Basis.mem_span_image] at hx
    exact absurd (hx (a := e) (by simp [hqe.symm, hz])) he.ge.not_gt
  have hone : ∀ q, b q = 1 → κ q = 0 := fun q hq =>
    (add_eq_left.1 (hadd q q q (by rw [hq, mul_one])).symm)
  have hsum : ∀ (m : ℕ) (C : Fin m → Set F),
      (∀ i, IsSmoothSimpleClosedCurve (C i) ∧ ¬ BoundsSmoothDisk (C i)) →
      Pairwise (Function.onFun Disjoint C) → ∀ q, b q = curveClass o ℂ (w⁻¹ ^ 2) (⋃ i, C i) →
        κ q = ∑ i, kc (C i) := by
    intro m
    induction m with
    | zero =>
      intro C hC hd q hq
      rw [curveClass_iUnion o ℂ _ (fun i => i.elim0) hd] at hq
      rw [Fin.sum_univ_zero]
      exact hone q (by simpa using hq)
    | succ m ih =>
      intro C hC hd q hq
      have hd' : Pairwise (Function.onFun Disjoint fun i : Fin m => C i.succ) :=
        fun i j hij => hd fun e => hij (Fin.succ_injective m e)
      obtain ⟨q₀, hq₀⟩ := hmc _ ((hC 0).1.isSmoothMulticurve (hC 0).2)
      obtain ⟨q', hq'⟩ := hmc (⋃ i : Fin m, C i.succ) ⟨m, _, fun i => hC i.succ, hd', rfl⟩
      rw [curveClass_iUnion o ℂ _ (fun i => (hC i).1) hd, List.ofFn_succ, List.prod_cons,
        ← curveClass_iUnion o ℂ _ (fun i : Fin m => (hC i.succ).1) hd', ← hq', ← hq₀] at hq
      rw [Fin.sum_univ_succ, hadd q₀ q' q hq.symm, hkc _ q₀ hq₀,
        ih _ (fun i => hC i.succ) hd' q' hq']
  -- systems without loops around punctures are free
  have hfree : ∀ (m : ℕ) (C : Fin m → Set F),
      (∀ i, IsSmoothSimpleClosedCurve (C i) ∧ ¬ BoundsSmoothDisk (C i) ∧
        ∀ v, ¬ IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' C i)) →
      Pairwise (Function.onFun Disjoint C) →
      ∃ q ∈ Free, b q = curveClass o ℂ (w⁻¹ ^ 2) (⋃ i, C i) := by
    intro m C hC hd
    obtain ⟨d, hd₁, hd₂⟩ := ThreadedDiagram.exists_monomial_eq_curveClass_iUnion o ℂ (w⁻¹ ^ 2)
      (fun i => ⟨(hC i).1, (hC i).2.1⟩) hd
    refine ⟨Quot.mk _ d, (hFree d).2 fun l v hv => ?_, by rw [hb]; exact hd₁⟩
    obtain ⟨a, ha⟩ := hd₂ l
    have hv' : curveClass o ℂ (w⁻¹ ^ 2) (range (γV v)) = curveClass o ℂ (w⁻¹ ^ 2) (C a) :=
      hv.trans (congrArg (curveClass o ℂ _) ha)
    have hnd : ¬ BoundsSmoothDisk (range (γV v)) := fun hb' =>
      hS.not_boundsDisk hgs (hγV v).2 hb'.boundsDisk
    obtain ⟨Ψ, hΨ1, hΨ0, hΨC⟩ := (hiso ((hγV v).1.isSmoothMulticurve hnd)
      ((hC a).1.isSmoothMulticurve (hC a).2.1)).1 hv'
    exact (hC a).2.2 v.1 (hΨC ▸
      (hγV v).2.image_isotopy hS.2.1 hS.2.2.1 Ψ.toHomeomorph hΨ1 hΨ0)
  -- the functions
  have hpre : ∀ e : ↥(κ '' Free), ∃ q : Free, κ q = e.1 := by
    rintro ⟨_, q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩
  choose pre hpre using hpre
  let φ : ↥(κ '' Free) → X → ℂ := fun e => Φ (b (pre e))
  have hφ : ∀ q ∈ Free, ∀ he : κ q ∈ κ '' Free, φ ⟨κ q, he⟩ = Φ (b q) := fun q _ he => by
    show Φ (b _) = _
    rw [hκ (hpre ⟨κ q, he⟩)]
  refine ⟨N, κ '' Free, φ, kc, hind.comp pre (fun e e' he => Subtype.ext ?_), fun e e' => ?_,
    fun e => ?_, fun e => ?_, fun m C hC hd => ?_, fun m m' C C' hC hd hC' hd' he => ?_,
    fun C C' hC hCC => ?_, fun C hC hnd => ?_⟩
  · rw [← hpre e, ← hpre e', he]
  · obtain ⟨z, hz, -, hzeq⟩ := hprod (pre e) (pre e')
    show Φ (b (pre e)) * Φ (b (pre e')) ∈ _
    rw [hzeq]
    refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨hqF, hle⟩ := hz q hq
    refine ⟨⟨κ q, mem_image_of_mem κ hqF⟩, ?_, hφ q hqF _⟩
    rw [hpre, hpre] at hle
    exact hle
  · obtain ⟨f, hf, hf'⟩ := hpow₀ _ (pre e).2 2
    have hf2 : κ f = κ (pre e) + κ (pre e) := hf'.trans (two_nsmul _)
    obtain ⟨z, hz, hz0, hzeq⟩ := hprod (pre e) (pre e)
    have hfe : κ f = e.1 + e.1 := by rw [hf2, hpre]
    refine ⟨⟨κ f, mem_image_of_mem κ hf⟩, hfe, z f, hz0 f hf hf2, ?_⟩
    show Φ (b (pre e)) * Φ (b (pre e)) - _ ∈ _
    rw [hzeq, hφ f hf, Finsupp.sum, ← Finset.add_sum_erase _ _
      (Finsupp.mem_support_iff.2 (hz0 f hf hf2)), add_sub_cancel_left]
    refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨hne, hq'⟩ := Finset.mem_erase.1 hq
    obtain ⟨hqF, hle⟩ := hz q hq'
    exact ⟨⟨κ q, mem_image_of_mem κ hqF⟩, lt_of_le_of_ne (hle.trans hf2.ge) fun he => hne (hκ he), hφ q hqF _⟩
  · obtain ⟨d, hd⟩ := Quot.exists_rep (pre e).1
    obtain ⟨bd, -, -, hmc', hcl⟩ :=
      ThreadedDiagram.exists_pushoff_monomial o ℂ (w⁻¹ ^ 2) d.1
    obtain ⟨m, C, hC, hdis, hC'⟩ := hmc'
    obtain ⟨γ, h₁, h₂, h₃, h₄, h₅⟩ := exists_circle_family (fun i => (hC i).1) hdis
    obtain ⟨σ, -, hσ⟩ := hval m γ h₁ h₂ h₃ h₄
    refine ⟨m, γ, σ, h₁, funext fun x => ?_⟩
    rw [← hσ x, iUnion_congr h₅, ← hC', hcl, ← hb, hd]
  · obtain ⟨q, hqF, hq⟩ := hfree m C hC hd
    refine ⟨⟨κ q, mem_image_of_mem κ hqF⟩, hsum m C (fun i => ⟨(hC i).1, (hC i).2.1⟩) hd q hq,
      fun γ h₁ h₂ h₃ h₅ => ?_⟩
    obtain ⟨σ, hσ, hσv⟩ := hval m γ h₁ h₂ h₃
      (fun i j hij => by simpa only [Function.onFun, h₅] using hd hij)
    refine ⟨σ, hσ, fun x => ?_⟩
    rw [hφ q hqF, hq, ← hσv x, iUnion_congr h₅]
  · have hCm : IsSmoothMulticurve (⋃ i, C i) := ⟨m, C, hC, hd, rfl⟩
    have hCm' : IsSmoothMulticurve (⋃ i, C' i) := ⟨m', C', hC', hd', rfl⟩
    obtain ⟨q, hq⟩ := hmc _ hCm
    obtain ⟨q', hq'⟩ := hmc _ hCm'
    rw [← hsum m C hC hd q hq, ← hsum m' C' hC' hd' q' hq'] at he
    exact (hiso hCm hCm').1 (by rw [← hq, ← hq', hκ he])
  · obtain ⟨q, hq⟩ := hmc C hC
    rw [hkc C q hq, hkc C' q (hq.trans ((hiso hC (hCC.isSmoothMulticurve hC)).2 hCC))]
  · obtain ⟨q, hq⟩ := hmc C (hC.isSmoothMulticurve hnd)
    obtain ⟨q₀, hq₀⟩ := hmc ∅ isSmoothMulticurve_empty
    rw [hkc C q hq]
    refine lt_of_le_of_ne (hκ0 q) fun he => ?_
    have hq₁ : b q₀ = 1 := by
      have h1 := curveClass_iUnion o ℂ (w⁻¹ ^ 2) (c := fun i : Fin 0 => (∅ : Set F))
        (fun i => i.elim0) (fun i => i.elim0)
      rw [iUnion_of_empty] at h1
      rw [hq₀, h1]
      simp
    obtain ⟨Ψ, -, -, hΨ⟩ := (hiso (hC.isSmoothMulticurve hnd) isSmoothMulticurve_empty).1
      (by rw [← hq, ← hq₀, hκ (he.symm.trans (hone q₀ hq₁).symm)])
    rw [image_eq_empty] at hΨ
    exact hC.isConnected.nonempty.ne_empty hΨ

end RogerYang

end Skein
