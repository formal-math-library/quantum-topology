/-
Signed numbers of coincidences: changes inside a ball, and stability.
-/
import Canon.Lemmas.Published5.Coincidence.Sign
import Canon.Lemmas.Manifold.IntersectionStability

/-!
# Counting coincidences

The signed number of coincidences of `f` and `g` does not change when `f` is changed inside a ball
which both maps send into one chart, as long as all coincidences have signs; and it does not change
when `g` moves a little.

## Main results

* `Published5.finsum_coincidenceSign_eq_of_eqOn_compl`: a change inside a ball.
* `Published5.eventually_coincidence`: stability.
-/

open scoped Manifold ContDiff Topology
open Module Function Filter Set Metric Manifold

noncomputable section

namespace Published5

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oX : Manifold.Orientation IX X} {oN : Manifold.Orientation IN N} {f f' g : X → N}

/-- A coincidence has no sign where the two maps differ. -/
theorem coincidenceSign_of_ne {x : X} (h : f x ≠ g x) : coincidenceSign oX oN f g x = 0 :=
  intersectionSign_of_ne fun e => h (congrArg Prod.snd e)

section Ball

variable {ψ : EX → X} {χ : EN → N} {V K : Set EX} {c : EX} {ρ : ℝ}

/-- **A change inside a ball**: two maps which agree off the image of a compact part of a
parametrised ball, and send the closed ball into a chart, have there the same signed number of
coincidences with a third map. -/
theorem finsum_coincidenceSign_eq_of_eqOn_compl (L : EN ≃L[ℝ] EX) (hf : ContMDiff IX IN ∞ f)
    (hf' : ContMDiff IX IN ∞ f') (hg : ContMDiff IX IN ∞ g)
    (hρV : closedBall c ρ ⊆ V) (hψ : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, EX) IX ∞ ψ z)
    (hψi : InjOn ψ V) (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) (heq : ∀ x ∉ ψ '' K, f' x = f x)
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EN) IN ∞ χ) (hχi : Injective χ)
    (hO : MapsTo (fun z => f (ψ z)) (closedBall c ρ) (range χ))
    (hO' : MapsTo (fun z => f' (ψ z)) (closedBall c ρ) (range χ))
    (hOg : MapsTo (fun z => g (ψ z)) (closedBall c ρ) (range χ))
    (hsphere : ∀ z ∈ sphere c ρ, f (ψ z) ≠ g (ψ z))
    (hreg : ∀ z ∈ ball c ρ, f (ψ z) = g (ψ z) → coincidenceSign oX oN f g (ψ z) ≠ 0)
    (hreg' : ∀ z ∈ ball c ρ, f' (ψ z) = g (ψ z) → coincidenceSign oX oN f' g (ψ z) ≠ 0) :
    ∑ᶠ x ∈ ψ '' ball c ρ, coincidenceSign oX oN f g x =
      ∑ᶠ x ∈ ψ '' ball c ρ, coincidenceSign oX oN f' g x := by
  have hρ := ball_subset_closedBall (x := c) (ε := ρ)
  obtain ⟨σ, hσ, hsign⟩ := exists_coincidenceSign_eq oX oN hχ hχi (convex_ball c ρ).isPreconnected
    (fun z hz => hψ z (hρV (hρ hz))) L
  let F : (X → N) → EX → EX := fun k z => L (invFun χ (k (ψ z)) - invFun χ (g (ψ z)))
  have hκ : ∀ y ∈ range χ, χ (invFun χ y) = y := fun y hy => invFun_eq hy
  have hF0 : ∀ k : X → N, ∀ z, k (ψ z) ∈ range χ → g (ψ z) ∈ range χ →
      (F k z = 0 ↔ k (ψ z) = g (ψ z)) := fun k z h1 h2 => by
    rw [L.map_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => by rw [← hκ _ h1, h, hκ _ h2], fun h => by rw [h]⟩
  have hcount : ∀ k : X → N, ContMDiff IX IN ∞ k →
      MapsTo (fun z => k (ψ z)) (closedBall c ρ) (range χ) →
      ∑ᶠ x ∈ ψ '' ball c ρ, coincidenceSign oX oN k g x =
        σ * ∑ᶠ z ∈ ball c ρ ∩ F k ⁻¹' {0}, (SignType.sign (fderiv ℝ (F k) z).det : ℤ) := by
    intro k hk hkO
    rw [finsum_mem_image (hψi.mono (hρ.trans hρV)), mul_finsum_mem]
    refine (finsum_mem_inter_support_eq' _ _ _ fun z hz => ?_).trans
      (finsum_mem_congr rfl fun z hz => ?_)
    · have he : k (ψ z) = g (ψ z) := by_contra fun h => hz (coincidenceSign_of_ne h)
      exact ⟨fun h => ⟨h, (hF0 k z (hkO (hρ h)) (hOg (hρ h))).2 he⟩, fun h => h.1⟩
    · have hz' := hρ hz.1
      exact hsign k g z hz.1 (hk.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
        ((hF0 k z (hkO hz') (hOg hz')).1 hz.2) (hkO hz')
  have hdet : ∀ k : X → N, ContMDiff IX IN ∞ k →
      MapsTo (fun z => k (ψ z)) (closedBall c ρ) (range χ) →
      (∀ z ∈ ball c ρ, k (ψ z) = g (ψ z) → coincidenceSign oX oN k g (ψ z) ≠ 0) →
      ∀ z ∈ ball c ρ, F k z = 0 → (fderiv ℝ (F k) z).det ≠ 0 := by
    intro k hk hkO hkr z hz hz0 h0
    have he := (hF0 k z (hkO (hρ hz)) (hOg (hρ hz))).1 hz0
    refine hkr z hz he ?_
    rw [hsign k g z hz (hk.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) he
      (hkO (hρ hz)), h0, sign_zero]
    simp
  -- the differences are smooth near the closed ball
  let W : Set EX := V ∩ (fun z => f (ψ z)) ⁻¹' range χ ∩ (fun z => f' (ψ z)) ⁻¹' range χ ∩
    (fun z => g (ψ z)) ⁻¹' range χ
  have hFs : ∀ k : X → N, ContMDiff IX IN ∞ k → (∀ z ∈ W, k (ψ z) ∈ range χ) →
      ContDiffOn ℝ ∞ (F k) W := by
    intro k hk hkW z hz
    have h : ∀ l : X → N, ContMDiff IX IN ∞ l → l (ψ z) ∈ range χ →
        ContDiffAt ℝ ∞ (fun z => invFun χ (l (ψ z))) z := fun l hl hlz =>
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_invFun_of_isLocalDiffeomorph hχ hχi hlz).comp z
        ((hl _).comp z (hψ z hz.1.1.1).contMDiffAt))
    exact (L.contDiff.contDiffAt.comp z ((h k hk (hkW z hz)).sub (h g hg hz.2))).contDiffWithinAt
  rw [hcount f hf hO, hcount f' hf' hO']
  congr 1
  refine Degree.finsum_sign_det_eq_of_eqOn_closedBall (V := W)
    (fun z hz => ⟨⟨⟨hρV hz, hO hz⟩, hO' hz⟩, hOg hz⟩) (hFs f hf fun z hz => hz.1.1.2)
    (hFs f' hf' fun z hz => hz.1.2) hK hKρ (fun z hz hzK => ?_) (fun z hz h0 => ?_)
    (hdet f hf hO hreg) (hdet f' hf' hO' hreg')
  · have : f' (ψ z) = f (ψ z) := heq _ fun ⟨y, hy, hye⟩ =>
      hzK (hψi (hρV (hρ (hKρ hy))) (hρV hz) hye ▸ hy)
    simp only [F, this]
  · have hz' := sphere_subset_closedBall hz
    exact hsphere z hz ((hF0 f z (hO hz') (hOg hz')).1 h0)

end Ball

section Stability

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {Q : P → X → N}
  {p₀ : P} {C : Set X}

/-- **Stability of coincidences**: if the coincidences in a compact set of a map with a member of a
family are interior points of the set and have signs, then the same holds for the nearby members,
with the same signed number. -/
theorem eventually_coincidence [IX.Boundaryless] [T2Space X] [T2Space N]
    (hdim : finrank ℝ EX = finrank ℝ EN) (hf : ContMDiff IX IN 1 f)
    (hQ : ContMDiff (𝓘(ℝ, P).prod IX) IN 1 (uncurry Q)) (hC : IsCompact C)
    (h₀ : ∀ x ∈ C, f x = Q p₀ x → x ∈ interior C ∧ coincidenceSign oX oN f (Q p₀) x ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, (∀ x ∈ C, f x = Q p x →
      x ∈ interior C ∧ coincidenceSign oX oN f (Q p) x ≠ 0) ∧ {x ∈ C | f x = Q p x}.Finite ∧
        ∑ᶠ x ∈ C, coincidenceSign oX oN f (Q p) x = ∑ᶠ x ∈ C, coincidenceSign oX oN f (Q p₀) x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) IX
  have hdim' : finrank ℝ EX + finrank ℝ EX = finrank ℝ (EX × EN) := by rw [finrank_prod, hdim]
  have hQc : Continuous fun z : P × X => Q z.1 z.2 := hQ.continuous
  have hclosed : IsClosed {x : X | f x = Q p₀ x} :=
    isClosed_eq hf.continuous (hQc.comp (continuous_const.prodMk continuous_id))
  obtain ⟨K, hK, hK₀, hKC⟩ := exists_compact_between (hC.inter_right hclosed) isOpen_interior
    (show C ∩ {x : X | f x = Q p₀ x} ⊆ interior C from fun x hx => (h₀ x hx.1 hx.2).1)
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ C \ interior K, f x ≠ Q p x :=
    (hC.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx =>
      (isOpen_ne_fun (hf.continuous.comp continuous_snd) hQc).mem_nhds
        (show (p₀, x) ∈ {z : P × X | f z.2 ≠ Q z.1 z.2} from fun h => hx.2 (hK₀ ⟨hx.1, h⟩))
  have hin : ∀ p, (∀ x ∈ C \ interior K, f x ≠ Q p x) → ∀ x ∈ C, f x = Q p x → x ∈ K :=
    fun p hp x hx h => interior_subset (by_contra fun hxK => hp x ⟨hx, hxK⟩ h)
  let S : P → X × X → ℤ := fun p y =>
    intersectionSign oX oX (oX.prod oN) (fun x => (x, f x)) (fun x => (x, Q p x)) y.1 y.2
  have hsum : ∀ p, (∀ x ∈ C \ interior K, f x ≠ Q p x) →
      ∑ᶠ y ∈ interior C ×ˢ interior C, S p y = ∑ᶠ x ∈ C, coincidenceSign oX oN f (Q p) x := by
    intro p hp
    refine (finsum_mem_inter_support_eq' (S p) (interior C ×ˢ interior C)
      ((fun x => (x, x)) '' C) fun y hy => ?_).trans
        (finsum_mem_image fun x _ x' _ h => congrArg Prod.fst h)
    obtain ⟨x, x'⟩ := y
    have he := (intersectionSign_ne_zero_iff.1 hy).1
    obtain rfl : x = x' := congrArg Prod.fst he
    refine ⟨fun h => ⟨x, interior_subset h.1, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    obtain rfl : z = x := congrArg Prod.fst hzx
    have := hKC (hin p hp z hz (congrArg Prod.snd he))
    exact ⟨this, this⟩
  have key := eventually_transverse_finite_finsum_eq (p₀ := p₀) (f := fun x => (x, f x))
    (G := fun p x => (x, Q p x)) (contMDiff_id.prodMk hf) (contMDiff_snd.prodMk hQ) hdim'
    (isOpen_interior.prod isOpen_interior) (hK.prod hK) (prod_mono hKC hKC)
    (hnear.mono fun p hp y hy he => by
      have h1 : y.1 = y.2 := congrArg Prod.fst he
      have h2 : f y.1 = Q p y.2 := congrArg Prod.snd he
      have := hin p hp y.2 (interior_subset hy.2) (h1 ▸ h2)
      exact ⟨h1 ▸ this, this⟩)
    (fun y hy he => by
      obtain ⟨x, x'⟩ := y
      obtain rfl : x = x' := congrArg Prod.fst he
      exact (intersectionSign_ne_zero_iff.1
        (h₀ x (interior_subset hy.1) (congrArg Prod.snd he)).2).2.2) oX oX (oX.prod oN)
  filter_upwards [key, hnear] with p hp hpn
  refine ⟨fun x hx he => ?_, ?_, ?_⟩
  · have hxC := hKC (hin p hpn x hx he)
    exact ⟨hxC, (surjective_sumDeriv_iff_intersectionSign_ne_zero (f := fun x => (x, f x))
      (g := fun x => (x, Q p x)) (a := x) (b := x) oX oX (oX.prod oN) hdim'
      (Prod.ext rfl he)).1 (hp.1 (x, x) ⟨hxC, hxC⟩ (Prod.ext rfl he))⟩
  · refine (hp.2.1.image Prod.fst).subset fun x hx => ⟨(x, x), ?_, rfl⟩
    have hxC := hKC (hin p hpn x hx.1 hx.2)
    exact ⟨⟨hxC, hxC⟩, Prod.ext rfl hx.2⟩
  · rw [← hsum p hpn, ← hsum p₀ hnear.self_of_nhds]
    exact hp.2.2

end Stability

end Published5
