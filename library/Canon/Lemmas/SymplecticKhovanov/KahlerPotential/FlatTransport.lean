/-
Transport for a Kähler potential and flat transport differ by Moser's maps and a flow.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.LocalExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.MoserPath
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Isotopy
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Rescaled

/-!
# Transport for a Kähler potential and flat transport

Moser's maps turn the form of a Kähler potential on the members of a family into the flat one.  Maps
between members that are exact for the potential become maps that are exact for the flat form, and
if they belong to a path that begins with the identity, they are flat parallel transport followed by
a Hamiltonian flow.  This applies to the rescaled transport of the potential.

## Main results

* `KahlerPotential.exists_flow_of_exact`
* `KahlerPotential.exists_flow_of_isRescaledTransport`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set Topology
open SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace KahlerPotential

/-- Maps that pull one-forms back to multiples of each other, up to differentials, are composed. -/
theorem exact_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → E}
    {k k' : E → ℝ} {α α' α'' : E → E → ℝ} {c c' : ℝ} {y v : E} (hf : DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ f' (f y)) (hk : DifferentiableAt ℝ k y)
    (hk' : DifferentiableAt ℝ k' (f y))
    (h : c * α' (f y) (fderiv ℝ f y v) - α y v = fderiv ℝ k y v)
    (h' : c' * α'' (f' (f y)) (fderiv ℝ f' (f y) (fderiv ℝ f y v)) - α' (f y) (fderiv ℝ f y v) =
      fderiv ℝ k' (f y) (fderiv ℝ f y v)) :
    c * c' * α'' (f' (f y)) (fderiv ℝ (fun z => f' (f z)) y v) - α y v =
      fderiv ℝ (fun z => k z + c * k' (f z)) y v := by
  have h1 : HasFDerivAt (fun z => k z + c * k' (f z)) _ y :=
    hk.hasFDerivAt.add ((hk'.hasFDerivAt.comp y hf.hasFDerivAt).const_mul c)
  rw [h1.fderiv, fderiv_fun_comp y hf' hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  linear_combination h + c * h'

variable {B W : Type*} {E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  {Φ : E → ℝ} {β : ℝ → B} {g g' : ℝ → E → E} {θ : ℝ → ℝ → ℝ → E → E}

/-- **Maps that are exact for a potential are, between Moser maps, flat transport and a flow.**  The
diffeomorphisms `F r` lead from the first member of the family to that over `β r`, and on a compact
set they begin with the identity and change the form of the potential by differentials. -/
theorem exists_flow_of_exact (h : IsTameFamily G O) (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O)
    (hg : IsMoserFamily G β (Icc 0 1) 1 (fun _ => Φ) g g')
    (hθ : Transport.IsEvolution G (fun p : ℝ × ℝ => β p.2) (fun _ => 0) (Icc 0 1) (Icc 0 1) θ)
    {F F' : ℝ → E → E} {κ : ℝ → E → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hF' : ContDiff ℝ ∞ (uncurry F')) (hκ : ContDiff ℝ ∞ (uncurry κ))
    (hFF : ∀ r y, F' r (F r y) = y) (hFF' : ∀ r y, F r (F' r y) = y)
    (hFY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (F r) (level G (β 0)) (level G (β r)))
    (hFY' : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (F' r) (level G (β r)) (level G (β 0))) {K : Set E}
    (hK : IsCompact K) (hKY : K ⊆ level G (β 0)) (hF0 : ∀ y ∈ K, F 0 y = y)
    (hex : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ∀ v, slope G (β 0, y) v = 0 →
      liouvilleForm Φ (F r y) (fderiv ℝ (F r) y v) - liouvilleForm Φ y v = fderiv ℝ (κ r) y v) :
    ∃ H Θ, EmbeddedKahler.IsHamiltonianFlow (level G (β 1)) H Θ ∧
      ∀ y, g 0 y ∈ K → Θ 1 (θ 0 0 1 y) = g' 1 (F 1 (g 0 y)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨k, hk, hgk⟩ := hg.exact
  obtain ⟨l, hl, hθl⟩ := hθ.exists_primitive contDiff_const ordConnected_Icc
  -- the maps
  let f : ℝ → E → E := fun r y => θ 0 r 1 (g' r (F r (g 0 y)))
  let f' : ℝ → E → E := fun r z => g' 0 (F' r (g r (θ 0 1 r z)))
  have c0 : ∀ {g : ℝ → E → E}, ContDiff ℝ ∞ (uncurry g) → ContDiff ℝ ∞ fun p : ℝ × E => g 0 p.2 :=
    fun hg => hg.comp (contDiff_const.prodMk contDiff_snd)
  have c0' : ∀ {g : ℝ → E → ℝ}, ContDiff ℝ ∞ (uncurry g) → ContDiff ℝ ∞ fun p : ℝ × E => g 0 p.2 :=
    fun hg => hg.comp (contDiff_const.prodMk contDiff_snd)
  have hu1 : ContDiff ℝ ∞ fun p : ℝ × E => F p.1 (g 0 p.2) :=
    hF.comp (contDiff_fst.prodMk (c0 hg.contDiff))
  have hu2 : ContDiff ℝ ∞ fun p : ℝ × E => g' p.1 (F p.1 (g 0 p.2)) :=
    hg.contDiff_inverse.comp (contDiff_fst.prodMk hu1)
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    hθ.contDiff.comp (f := fun p : ℝ × E => ((0 : ℝ), p.1, (1 : ℝ), g' p.1 (F p.1 (g 0 p.2))))
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk hu2)))
  have hf' : ContDiff ℝ ∞ (uncurry f') := by
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E => θ 0 1 p.1 p.2 :=
      hθ.contDiff.comp (f := fun p : ℝ × E => ((0 : ℝ), (1 : ℝ), p.1, p.2)) (by fun_prop)
    exact (c0 hg.contDiff_inverse).comp (contDiff_fst.prodMk
      (hF'.comp (contDiff_fst.prodMk (hg.contDiff.comp (contDiff_fst.prodMk h2)))))
  -- the function whose differential is the change of the form
  let N : ℝ → E → ℝ := fun r y => k 0 y + κ r (g 0 y) + -k r (g' r (F r (g 0 y))) +
    l 0 r 1 (g' r (F r (g 0 y)))
  have hN : ContDiff ℝ ∞ (uncurry N) :=
    (((c0' hk).add (hκ.comp (contDiff_fst.prodMk (c0 hg.contDiff)))).add
      (hk.comp (contDiff_fst.prodMk hu2)).neg).add
      (hl.comp (f := fun p : ℝ × E => ((0 : ℝ), p.1, (1 : ℝ), g' p.1 (F p.1 (g 0 p.2))))
        (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk hu2))))
  have hY := h.isRegularFibre (hβO 0 h0)
  have hff : ∀ r y, f' r (f r y) = y := fun r y => by
    simp only [f, f', hθ.comp, hθ.self, hg.right_inverse, hFF, hg.left_inverse]
  have hff' : ∀ r y, f r (f' r y) = y := fun r y => by
    simp only [f, f', hθ.comp, hθ.self, hg.right_inverse, hFF', hg.left_inverse]
  have hfY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f r) (level G (β 0)) (level G (β 1)) := fun r hr y hy =>
    hθ.mem 0 h0 r hr 1 h1 _ (hg.mapsTo_inverse r hr (hFY r hr (hg.mapsTo 0 h0 hy)))
  have hfY' : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f' r) (level G (β 1)) (level G (β 0)) := fun r hr y hy =>
    hg.mapsTo_inverse 0 h0 (hFY' r hr (hg.mapsTo r hr (hθ.mem 0 h0 1 h1 r hr y hy)))
  obtain ⟨H, Θ, hΘ, hΘf⟩ := hY.exists_flow_of_exact_on (h.isRegularFibre (hβO 1 h1))
    (c := EmbeddedKahler.liouvilleForm) hf hf' hN hff hff' hfY hfY'
    (hK.image (differentiable_of_uncurry hg.contDiff_inverse 0).continuous)
    ((image_mono hKY).trans (hg.mapsTo_inverse 0 h0).image_subset) <| by
    rintro r hr _ ⟨z, hz, rfl⟩ v hv
    set y := g' 0 z with hy
    have hgz : g 0 y = z := hg.right_inverse 0 z
    have hyY : y ∈ level G (β 0) := hg.mapsTo_inverse 0 h0 (hKY hz)
    have hr' := h.isRegularFibre (hβO r hr)
    have hgd := differentiable_of_uncurry hg.contDiff
    have hgd' := differentiable_of_uncurry hg.contDiff_inverse
    have hFd := differentiable_of_uncurry hF
    have hkd := differentiable_of_uncurry hk
    have hld : Differentiable ℝ (l 0 r 1) :=
      (hl.comp (f := fun y : E => ((0 : ℝ), r, (1 : ℝ), y)) (by fun_prop)).differentiable (by simp)
    have hθd : Differentiable ℝ (θ 0 r 1) := (hθ.contDiff.comp
      (f := fun y : E => ((0 : ℝ), r, (1 : ℝ), y)) (by fun_prop)).differentiable (by simp)
    -- the four maps
    have e1 : 1 * liouvilleForm Φ (g 0 y) (fderiv ℝ (g 0) y v) -
        EmbeddedKahler.liouvilleForm y v = fderiv ℝ (k 0) y v := by
      have h2 := hgk 0 h0 y hyY v hv
      rw [one_mul] at h2 ⊢
      rw [sub_eq_iff_eq_add']
      exact h2
    have t1 := hY.fderiv_map_eq_zero hY (hgd 0 y)
      (eventually_nhdsWithin_of_forall (hg.mapsTo 0 h0)) hyY hv
    have e2 := exact_comp (hgd 0 y) (hFd r _) (hkd 0 y) (differentiable_of_uncurry hκ r _) e1
      (c' := 1) (α'' := liouvilleForm Φ) (by
        rw [one_mul, hgz]
        rw [hgz] at t1
        exact hex r hr z hz _ t1)
    have m2 : MapsTo (fun y => F r (g 0 y)) (level G (β 0)) (level G (β r)) :=
      (hFY r hr).comp (hg.mapsTo 0 h0)
    have d2 : Differentiable ℝ fun y => F r (g 0 y) := (hFd r).comp (hgd 0)
    have m3 : MapsTo (fun y => g' r (F r (g 0 y))) (level G (β 0)) (level G (β r)) :=
      (hg.mapsTo_inverse r hr).comp m2
    have d3 : Differentiable ℝ fun y => g' r (F r (g 0 y)) := (hgd' r).comp d2
    have t3 := hY.fderiv_map_eq_zero hr' (d3 y) (eventually_nhdsWithin_of_forall m3) hyY hv
    have d3' : Differentiable ℝ fun z => -k r (g' r z) := ((hkd r).comp (hgd' r)).neg
    have d2' := (hkd 0).add (((differentiable_of_uncurry hκ r).comp (hgd 0)).const_mul 1)
    have e3 := exact_comp (d2 y) (hgd' r _) (d2' y) (d3' _) e2 (c' := 1)
      (α'' := EmbeddedKahler.liouvilleForm) (by
        have h2 := hgk r hr _ (m3 hyY) (fderiv ℝ (g' r) (F r (g 0 y))
          (fderiv ℝ (fun y => F r (g 0 y)) y v)) (by
            rw [fderiv_fun_comp y (hgd' r _) (d2 y)] at t3
            exact t3)
        have h3 : HasFDerivAt (fun z => -k r (g' r z)) _ (F r (g 0 y)) :=
          ((hkd r _).hasFDerivAt.comp _ (hgd' r _).hasFDerivAt).neg
        rw [fderiv_fderiv_of_leftInverse (hgd r) (hgd' r) (hg.right_inverse r),
          hg.right_inverse] at h2
        rw [h3.fderiv]
        simp only [neg_apply, ContinuousLinearMap.comp_apply]
        rw [sub_eq_iff_eq_add', ← sub_eq_add_neg, eq_sub_iff_add_eq]
        exact h2.symm)
    have e4 := exact_comp (d3 y) (hθd _) (d2'.add ((d3'.comp d2).const_mul (1 * 1)) y) (hld _) e3
      (c' := 1) (α'' := EmbeddedKahler.liouvilleForm) (by
        have h2 := hθl 0 h0 r hr 1 h1 _ (m3 hyY) _ t3
        rw [zero_mul, Real.exp_zero] at h2
        exact h2)
    simp only [one_mul] at e4
    exact e4
  refine ⟨H, Θ, hΘ, fun y hy => ?_⟩
  have h2 := hΘf y ⟨g 0 y, hy, hg.left_inverse 0 y⟩ 1 h1
  simp only [f, hF0 _ hy, hg.left_inverse, hθ.self] at h2
  exact h2

variable [FiniteDimensional ℝ B]

/-- **Rescaled transport is flat transport and a flow.**  Between Moser's maps the rescaled
transport for a potential is flat transport without rescaling, which takes each point to the end of
its line, followed by a Hamiltonian flow of compact support. -/
theorem exists_flow_of_isRescaledTransport (h : IsTameFamily G O) (hβ : ContDiff ℝ ∞ β)
    (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) (hc : ∀ a, IsCompact {y | Φ y ≤ a}) {C : ℝ}
    (hC : ∀ y v, 0 ≤ Φ y + C ∧ fderiv ℝ Φ y v ^ 2 ≤ (Φ y + C) * levi Φ y v)
    (hg : IsMoserFamily G β (Icc 0 1) 1 (fun _ => Φ) g g') {T : E → E}
    (hT : ∀ y ∈ level G (β 0), ∃ u, EmbeddedKahler.IsTransportLine (fun s => level G (β s)) 0 u
      (Icc 0 1) ∧ u 0 = y ∧ u 1 = T y) {c τ : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport Φ (fun s => level G (β s)) c τ U) :
    ∃ H Θ, EmbeddedKahler.IsHamiltonianFlow (level G (β 1)) H Θ ∧
      ∀ y ∈ level G (β 0), Φ (g 0 y) ≤ c → Θ 1 (T y) = g' 1 (U (g 0 y) (1 + τ)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦ := hU.isKahlerPotential
  have hΦQ : ContDiff ℝ ∞ (uncurry fun _ : ℝ => Φ) := hΦ.contDiff.comp contDiff_snd
  have hτ := hU.rescaling_pos
  have h1τ : (1 : ℝ) ∈ Icc 1 (1 + τ) := left_mem_Icc.2 (by linarith)
  have hmul : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, r * s ∈ Icc (0 : ℝ) 1 := fun r hr s hs =>
    ⟨mul_nonneg hr.1 hs.1, mul_le_one₀ hr.2 hs.1 hs.2⟩
  have hmO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, β (r * s) ∈ O := fun r hr s hs =>
    hβO _ (hmul r hr s hs)
  have hmτ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + r * τ ∈ Icc 1 (1 + τ) := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  -- transport along the beginning of the path, and the Liouville flow
  have hcQ : ∀ a, IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ Φ p.2 ≤ a} := fun a =>
    isCompact_Icc.prod (hc a)
  obtain ⟨φ, hφ⟩ := exists_isEvolution (b := fun p : ℝ × ℝ => β (p.1 * p.2)) (Φ := fun _ => Φ)
    (σ := fun r : ℝ => r * τ) (S := Icc 0 1) (J := Icc 0 1) h
    (hβ.comp (contDiff_fst.mul contDiff_snd)) (by fun_prop) hΦQ (fun _ _ => hΦ) isCompact_Icc
    isCompact_Icc ordConnected_Icc hmO (hcQ c)
  obtain ⟨l, hl⟩ := exists_isEvolution (b := fun p : ℝ × ℝ => β (p.1 * 1)) (Φ := fun _ => Φ)
    (σ := fun _ : ℝ => -1) (S := Icc 0 1) (J := Icc 1 (1 + τ)) h
    (hβ.comp (contDiff_fst.mul contDiff_const)) contDiff_const hΦQ (fun _ _ => hΦ) isCompact_Icc
    isCompact_Icc ordConnected_Icc (fun r hr _ _ => hmO r hr 1 h1)
    (hcQ ((c + C + 1) * Real.exp (2 * τ) - C))
  have hUφ : ∀ y ∈ level G (β 0), Φ y ≤ c →
      (∀ t ∈ Icc (0 : ℝ) 1, U y t = φ 1 0 t y ∧ Φ (U y t) ≤ c) ∧
        U y (1 + τ) = l 1 1 (1 + τ) (φ 1 0 1 y) := fun y hy hyc => by
    have h2 := hφ.eq_of_isRescaledTransport hl h h1 (hmO 1 h1) hC le_rfl (U := U) (y := y)
      (by rw [one_mul, sub_add_cancel]) (by rw [one_mul]) (by simpa only [one_mul] using hU)
      (by rwa [one_mul]) hyc
    rw [one_mul] at h2
    exact ⟨h2.1, (h2.2 _ (right_mem_Icc.2 (by linarith))).1⟩
  have hφU : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (β 0), Φ y ≤ c → ∀ t ∈ Icc (0 : ℝ) 1,
      φ r 0 t y = U y (r * t) := fun r hr y hy hyc t ht => by
    have h2 := hφ.unique r hr 0 1 Subset.rfl (fun t => U y (r * t)) (fun s hs => by
      obtain ⟨h3, V, hV, hVo⟩ := hU.isTransportLine y hy hyc (r * s) (hmul r hr s hs)
      refine ⟨h3, r • V, (hV.scomp s ((hasDerivWithinAt_id s _).const_mul r)
        (hmul r hr)).congr_deriv (by rw [mul_one]), fun w hw => ?_⟩
      rw [kahlerForm_smul_left (contDiff_infty.1 hΦ.contDiff 2), mul_assoc, ← mul_add, hVo w hw,
        mul_zero]) (fun s hs => ((hUφ y hy hyc).1 _ (hmul r hr s hs)).2) t ht
    simp only [mul_zero] at h2
    rw [h2, hU.start y hy hyc]
  -- the maps, and the functions by which they change the form
  obtain ⟨k, hk, hφk⟩ := hφ.exists_primitive h (by fun_prop) hΦQ ordConnected_Icc hmO
  obtain ⟨m, hm, hlm⟩ := hl.exists_primitive h contDiff_const hΦQ ordConnected_Icc
    fun r hr _ _ => hmO r hr 1 h1
  have hφY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (φ r 0 1) (level G (β 0)) (level G (β (r * 1))) :=
    fun r hr y hy => hφ.mem r hr 0 h0 1 h1 y (by rwa [mul_zero])
  have hφ1 : ContDiff ℝ ∞ fun p : ℝ × E => φ p.1 0 1 p.2 :=
    hφ.contDiff.comp (f := fun p : ℝ × E => (p.1, 0, 1, p.2)) (by fun_prop)
  have hl1 : ContDiff ℝ ∞ fun p : ℝ × E => l p.1 (1 + p.1 * τ) 1 p.2 :=
    hl.contDiff.comp (f := fun p : ℝ × E => (p.1, 1 + p.1 * τ, 1, p.2)) (by fun_prop)
  have hex : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (β 0) ∩ {y | Φ y ≤ c}, ∀ v,
      slope G (β 0, y) v = 0 → liouvilleForm Φ (l r 1 (1 + r * τ) (φ r 0 1 y))
        (fderiv ℝ (fun y => l r 1 (1 + r * τ) (φ r 0 1 y)) y v) - liouvilleForm Φ y v =
          fderiv ℝ (fun y => k r 0 1 y + Real.exp (r * τ * (1 - 0)) *
            m r 1 (1 + r * τ) (φ r 0 1 y)) y v := fun r hr y hy v hv => by
    have hyr : y ∈ level G (β (r * 0)) := by rw [mul_zero]; exact hy.1
    have e := exact_comp (hφ.differentiable r 0 1 y) (hl.differentiable r 1 (1 + r * τ) _)
      ((hk.comp (f := fun y : E => (r, 0, 1, y)) (by fun_prop)).differentiable (by simp) y)
      ((hm.comp (f := fun y : E => (r, 1, 1 + r * τ, y)) (by fun_prop)).differentiable (by simp) _)
      (hφk r hr 0 h0 1 h1 y hyr (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hφU r hr y hy.1 hy.2 t ht]
        exact ((hUφ y hy.1 hy.2).1 _ (hmul r hr t ht)).2) v (by rw [mul_zero]; exact hv))
      (hlm r hr 1 h1τ _ (hmτ r hr) _ (hφY r hr hy.1) (fun t ht => by
        rw [uIcc_of_le (hmτ r hr).1] at ht
        refine hl.liouville_le (b := fun r => β (r * 1)) (c := c) h hr (hmO r hr 1 h1) hΦ hC
          (by linarith) Subset.rfl (by rw [add_sub_cancel_left, sub_add_cancel]) (hφY r hr hy.1) ?_
          ⟨ht.1, ht.2.trans (hmτ r hr).2⟩
        rw [hφU r hr y hy.1 hy.2 1 h1]
        exact ((hUφ y hy.1 hy.2).1 _ (hmul r hr 1 h1)).2) _
        ((h.isRegularFibre (hβO 0 h0)).fderiv_map_eq_zero (h.isRegularFibre (hmO r hr 1 h1))
          (hφ.differentiable r 0 1 y) (eventually_nhdsWithin_of_forall (hφY r hr)) hy.1 hv))
    rw [← Real.exp_add, show r * τ * (1 - 0) + -1 * (1 + r * τ - 1) = 0 by ring, Real.exp_zero,
      one_mul] at e
    exact e
  obtain ⟨θ, hθ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hβO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => 0)
    contDiff_const ordConnected_Icc fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨H, Θ, hΘ, hΘU⟩ := exists_flow_of_exact h hβO hg hθ
    (F := fun r y => l r 1 (1 + r * τ) (φ r 0 1 y)) (F' := fun r y => φ r 1 0 (l r (1 + r * τ) 1 y))
    (hl.contDiff.comp (f := fun p : ℝ × E => (p.1, 1, 1 + p.1 * τ, φ p.1 0 1 p.2)) (by fun_prop))
    (hφ.contDiff.comp (f := fun p : ℝ × E => (p.1, 1, 0, l p.1 (1 + p.1 * τ) 1 p.2))
      (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hl1))))
    ((hk.comp (f := fun p : ℝ × E => (p.1, 0, 1, p.2)) (by fun_prop)).add
      (ContDiff.mul (by fun_prop) (hm.comp
        (f := fun p : ℝ × E => (p.1, 1, 1 + p.1 * τ, φ p.1 0 1 p.2)) (by fun_prop))))
    (fun r y => by simp only [hl.comp, hl.self, hφ.comp, hφ.self])
    (fun r y => by simp only [hl.comp, hl.self, hφ.comp, hφ.self])
    (fun r hr y hy => by
      simpa only [mul_one] using hl.mem r hr 1 h1τ _ (hmτ r hr) _ (hφY r hr hy))
    (fun r hr y hy => by
      simpa only [mul_zero] using hφ.mem r hr 1 h1 0 h0 _ (hl.mem r hr _ (hmτ r hr) 1 h1τ y
        (by rwa [mul_one])))
    ((hc c).inter_left (h.isRegularFibre (hβO 0 h0)).isClosed) inter_subset_left (fun y hy => by
      rw [zero_mul, add_zero, hl.self, hφU 0 h0 y hy.1 hy.2 1 h1, zero_mul,
        hU.start y hy.1 hy.2]) hex
  refine ⟨H, Θ, hΘ, fun y hy hyc => ?_⟩
  obtain ⟨u, hu, rfl, hu1⟩ := hT y hy
  have hgy := hg.mapsTo 0 h0 hy
  rw [← hu1, hθ.unique 0 h0 0 1 Subset.rfl u ((h.isTransportLine_iff hβO).1 hu) 1 h1,
    hΘU _ ⟨hgy, hyc⟩, (hUφ _ hgy hyc).2, one_mul]

end KahlerPotential
