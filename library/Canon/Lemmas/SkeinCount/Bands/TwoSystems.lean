/-
Lemmas only: two systems of bands with the same centre circles.
-/
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Geometry.SkeinCount.Winding
import Canon.Lemmas.SkeinCount.Bands.SolidTorus

/-!
# Two systems of bands

* `Skein.SolidTorus.exists_core_reparam`: two systems of cores, the first inside the second and
  meeting each circle of it, run the same way, differ by a bijection and increasing changes of
  parameter.
* `Skein.SolidTorus.mk_eq_mk_of_cores`: if moreover the fields across the cores are joined by
  segments off the direction of the core, the two families of bands have one class.
* `Skein.SolidTorus.mk_eq_of_framed`: in particular when both are framed by one field.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.SolidTorus

/-- The velocity of the core of a band in the lift, carried down by the cover. -/
theorem mfderiv_core_eq {b : ℝ × ℝ → Circle × ℂ} {g : ℝ × ℝ → ℝ × ℂ} (hg : ContDiff ℝ ∞ g)
    (hgb : ∀ p, cover (g p) = b p) (s : ℝ) :
    (show EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) b (s, 0) (1, 0)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g (s, 0))
        (deriv (fun x => g (x, 0)) s) := by
  have h := mfderiv_cover_comp (hg.differentiable (by simp) (s, 0)) ((1 : ℝ), (0 : ℝ))
  rw [show (fun q => cover (g q)) = b from funext hgb] at h
  let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g (s, 0))
  exact h.trans (congrArg D (hasDerivAt_fst_of_contDiff hg s 0).deriv.symm)

/-- A continuous parameter which expresses one core through another one with the same direction
is smooth and increasing. -/
theorem contDiffAt_core_parameter {g g' : ℝ × ℝ → ℝ × ℂ} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') {φ : ℝ → ℝ} (hφc : Continuous φ) {γ : ℝ × ℂ}
    (hφ : ∀ s, g (s, 0) + γ = g' (φ s, 0)) {s₀ : ℝ}
    (h0 : deriv (fun x => g' (x, 0)) (φ s₀) ≠ 0)
    (hvel : ∃ r : ℝ, 0 < r ∧
      deriv (fun x => g (x, 0)) s₀ = r • deriv (fun x => g' (x, 0)) (φ s₀)) :
    ContDiffAt ℝ ∞ φ s₀ ∧ 0 < deriv φ s₀ := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) h0
  obtain ⟨r, hr, hgr⟩ := hvel
  have hv : ∀ (f : ℝ × ℝ → ℝ × ℂ), ContDiff ℝ ∞ f → ∀ x,
      HasDerivAt (fun x => f (x, 0)) (deriv (fun x => f (x, 0)) x) x := fun f hf x =>
    (hasDerivAt_fst_of_contDiff hf x 0).differentiableAt.hasDerivAt
  set y : ℝ → ℝ := fun x => ℓ (g' (x, 0))
  have hy : ContDiffAt ℝ ∞ y (φ s₀) :=
    (ℓ.contDiff.comp (hg'.comp (contDiff_id.prodMk contDiff_const))).contDiffAt
  have hy' : HasDerivAt y 1 (φ s₀) := hℓ ▸ ℓ.hasFDerivAt.comp_hasDerivAt _ (hv g' hg' _)
  have hyf := hy'.hasFDerivAt_equiv one_ne_zero
  have hx : HasDerivAt (fun s => y (φ s)) r s₀ := by
    simp only [y, ← hφ]
    refine (ℓ.hasFDerivAt.comp_hasDerivAt s₀ ((hv g hg s₀).add_const γ)).congr_deriv ?_
    rw [hgr, map_smul, hℓ, smul_eq_mul, mul_one]
  have hxs : ContDiffAt ℝ ∞ (fun s => y (φ s)) s₀ := by
    simp only [y, ← hφ]
    exact (ℓ.contDiff.comp
      ((hg.comp (contDiff_id.prodMk contDiff_const)).add contDiff_const)).contDiffAt
  have hev := hφc.continuousAt.eventually
    (hy.hasStrictFDerivAt' hyf (by simp)).eventually_left_inverse
  have hφs : ContDiffAt ℝ ∞ φ s₀ :=
    (((hy.to_localInverse hyf (by simp)).comp s₀ hxs).congr_of_eventuallyEq
      (hev.mono fun s h => h.symm) :)
  refine ⟨hφs, ?_⟩
  have := (hy'.comp s₀ (hφs.differentiableAt (by simp)).hasDerivAt).unique hx
  rw [one_mul] at this
  exact this ▸ hr

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → Circle × ℂ} {b' : Fin n' → ℝ × ℝ → Circle × ℂ}

/-- A core read through the circle. -/
theorem exists_core_circle (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b) (i : Fin n) :
    ∃ e : Circle → Circle × ℂ, Continuous e ∧ Injective e ∧
      ∀ s, e (Circle.exp (2 * π * s)) = b i (s, 0) := by
  set c : ℝ → Circle × ℂ := fun t => b i (t / (2 * π), 0) with hc
  have hp : Periodic c (2 * π) := fun t => by
    simp only [hc, add_div, div_self (by positivity : (2 * π) ≠ 0)]
    exact hb.2.1 i _ 0
  have hcs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ c :=
    (hb.1 i).comp ((contDiff_id.div_const _).prodMk contDiff_const).contMDiff
  refine ⟨Manifold.circleDescent c, (Manifold.contMDiff_circleDescent hcs hp).continuous,
    fun z w h => ?_, fun s => ?_⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [Manifold.circleDescent_exp hp, Manifold.circleDescent_exp hp] at h
    obtain ⟨-, -, m, hm⟩ := hb.2.2.2.1 i i _ 0 _ 0 (by simp) (by simp) h.symm
    refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
    field_simp at hm
    linarith
  · rw [Manifold.circleDescent_exp hp, hc]
    simp

/-- Two systems of cores, the first inside the second and meeting each of its circles, with the
same directions, differ by a bijection and increasing changes of parameter. -/
theorem exists_core_reparam (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b)
    (hb' : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b')
    (hsub : ∀ i s, ∃ j s', b i (s, 0) = b' j (s', 0))
    (hhit : ∀ j, ∃ i s s', b i (s, 0) = b' j (s', 0))
    (hvel : ∀ i s j s', b i (s, 0) = b' j (s', 0) → ∃ r : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (1, 0)) =
        r • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (s', 0) (1, 0))) :
    ∃ (σ : Fin n ≃ Fin n') (φ : Fin n → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i x, φ i (x + 1) = φ i x + 1) ∧ (∀ i x, 0 < deriv (φ i) x) ∧
      ∀ i s, b' (σ i) (φ i s, 0) = b i (s, 0) := by
  classical
  have hpi : (0 : ℝ) < 2 * π := by positivity
  choose e hec hei he using exists_core_circle hb'
  have hrange : ∀ j z, ∃ s', b' j (s', 0) = e j z := fun j z => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    exact ⟨x / (2 * π), by rw [← he, mul_div_cancel₀ _ hpi.ne']⟩
  choose g hg hgb using fun i => exists_lift (hb.1 i)
  choose g' hg' hgb' using fun j => exists_lift (hb'.1 j)
  have key : ∀ i, ∃ (j : Fin n') (φ : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ (∀ x, φ (x + 1) = φ x + 1) ∧
      (∀ x, 0 < deriv φ x) ∧ ∀ s, b' j (φ s, 0) = b i (s, 0) := by
    intro i
    have hbc : Continuous fun s => b i (s, 0) :=
      (hb.1 i).continuous.comp (continuous_id.prodMk continuous_const)
    -- the circle carrying the core
    let T : Fin n' → Set ℝ := fun j => (fun s => b i (s, 0)) ⁻¹' range (e j)
    have hcov : ∀ s, ∃ j, s ∈ T j := fun s => by
      obtain ⟨j, s', h⟩ := hsub i s
      exact ⟨j, Circle.exp (2 * π * s'), (he j s').trans h.symm⟩
    have hdis : ∀ j j' s, s ∈ T j → s ∈ T j' → j = j' := by
      rintro j j' s ⟨z, hz⟩ ⟨w, hw⟩
      obtain ⟨x, hx⟩ := hrange j z
      obtain ⟨y, hy⟩ := hrange j' w
      exact (hb'.2.2.2.1 j j' x 0 y 0 (by simp) (by simp)
        (hx.trans (hz.trans (hw.symm.trans hy.symm)))).1
    have hcl : ∀ j, IsClosed (T j) := fun j =>
      (isCompact_range (hec j)).isClosed.preimage hbc
    obtain ⟨j, hj⟩ := hcov 0
    have hT : T j = univ := by
      refine IsClopen.eq_univ ⟨hcl j, ?_⟩ ⟨0, hj⟩
      have : T j = (⋃ k ∈ ({j}ᶜ : Finset (Fin n')), T k)ᶜ := by
        ext s
        simp only [Finset.mem_compl, Finset.mem_singleton, mem_compl_iff, mem_iUnion, exists_prop,
          not_exists, not_and]
        refine ⟨fun h k hkj h' => hkj (hdis k j s h' h), fun h => ?_⟩
        obtain ⟨k, hk⟩ := hcov s
        by_cases hkj : k = j
        · exact hkj ▸ hk
        · exact absurd hk (h k hkj)
      rw [this]
      exact (isClosed_biUnion_finset fun k _ => hcl k).isOpen_compl
    have hmem : ∀ s, b i (s, 0) ∈ range (e j) := fun s => hT.ge (mem_univ s)
    let ψ := ((hec j).isClosedEmbedding (hei j)).isEmbedding.toHomeomorph
    let h : ℝ → Circle := fun s => ψ.symm ⟨b i (s, 0), hmem s⟩
    have hh : ∀ s, e j (h s) = b i (s, 0) := fun s =>
      congrArg Subtype.val (ψ.apply_symm_apply ⟨b i (s, 0), hmem s⟩)
    obtain ⟨G, hG, hGh⟩ := Skein.exists_lift h (ψ.symm.continuous.comp (hbc.subtype_mk _))
    let φ : ℝ → ℝ := fun s => G s / (2 * π)
    have hφc : Continuous φ := hG.div_const _
    have hφ : ∀ s, b' j (φ s, 0) = b i (s, 0) := fun s => by
      rw [← he, show 2 * π * φ s = G s from mul_div_cancel₀ _ hpi.ne', hGh, hh]
    -- the lifts differ by a deck translation
    have hπ := isLatticeCover_cover
    have hmemd : ∀ s, g' j (φ s, 0) - g i (s, 0) ∈ deck := fun s =>
      (hπ.2.2.2 _ _).1 (by rw [hgb', hgb, hφ])
    have hshift : ∀ s, g i (s, 0) + (g' j (φ 0, 0) - g i (0, 0)) = g' j (φ s, 0) := fun s => by
      have h := hπ.eq_of_forall_sub_mem (g := fun s => g' j (φ s, 0) - g i (s, 0))
        (((hg' j).continuous.comp (hφc.prodMk continuous_const)).sub
          ((hg i).continuous.comp (continuous_id.prodMk continuous_const))) hmemd 0 s
      rw [h, add_sub_cancel]
    have hloc : ∀ s, ContDiffAt ℝ ∞ φ s ∧ 0 < deriv φ s := fun s => by
      refine contDiffAt_core_parameter (hg i) (hg' j) hφc hshift ?_ ?_
      · intro h0
        have := mfderiv_core_eq (hg' j) (hgb' j) (φ s)
        let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
          mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g' j (φ s, 0))
        have hz := (injective_iff_map_eq_zero _).1 (hb'.2.2.1 j (φ s) 0 (by simp)) ((1 : ℝ), (0 : ℝ))
          (this.trans ((congrArg D h0).trans (map_zero D)))
        exact one_ne_zero (congrArg Prod.fst hz)
      · obtain ⟨r, hr, hrv⟩ := hvel i s j (φ s) (hφ s).symm
        rw [mfderiv_core_eq (hg i) (hgb i), mfderiv_core_eq (hg' j) (hgb' j)] at hrv
        refine ⟨r, hr, (bijective_mfderiv_cover (g i (s, 0))).1 ?_⟩
        -- the differential of the cover is the same at the two lifts
        have hper : (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g' j (φ s, 0))) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g i (s, 0)) :=
          mfderiv_cover_eq_of_sub_mem (hmemd s)
        exact hrv.trans ((congrArg (fun D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ =>
          r • D (deriv (fun x => g' j (x, 0)) (φ s))) hper).trans (map_smul (show (ℝ × ℂ) →L[ℝ]
            EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover
              (g i (s, 0))) r _).symm)
    have hmono : StrictMono φ := strictMono_of_deriv_pos fun s => (hloc s).2
    refine ⟨j, φ, contDiff_iff_contDiffAt.2 fun s => (hloc s).1, fun x => ?_,
      fun s => (hloc s).2, hφ⟩
    -- the growth over a period
    have hint : ∀ s, ∃ c : ℤ, φ (s + 1) - φ s = c := fun s => by
      obtain ⟨-, -, c, hc⟩ := hb'.2.2.2.1 j j (φ s) 0 (φ (s + 1)) 0 (by simp) (by simp)
        ((hφ s).trans ((hb.2.1 i s 0).symm.trans (hφ (s + 1)).symm))
      exact ⟨c, by linarith⟩
    choose c hc using hint
    have hcst : ∀ s, c s = c 0 := fun s => by
      have hcc : Continuous c := by
        rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
        have : (Int.cast ∘ c : ℝ → ℝ) = fun s => φ (s + 1) - φ s := funext fun s => (hc s).symm
        rw [this]
        fun_prop
      exact PreconnectedSpace.constant inferInstance hcc
    have hpos : 0 < c 0 := by
      have : (0 : ℝ) < c 0 := by
        rw [← hc]
        linarith [hmono (show (0 : ℝ) < 0 + 1 by norm_num)]
      exact_mod_cast this
    have hone : c 0 = 1 := by
      by_contra hne
      have h2 : (2 : ℝ) ≤ c 0 := by exact_mod_cast (by omega : (2 : ℤ) ≤ c 0)
      obtain ⟨s, hs, hsφ⟩ := intermediate_value_Ioo zero_le_one hφc.continuousOn
        (show φ 0 + 1 ∈ Ioo (φ 0) (φ 1) from ⟨by linarith, by
          have := hc 0
          rw [zero_add] at this
          linarith⟩)
      have : b i (s, 0) = b i (0, 0) := by
        rw [← hφ s, hsφ, hb'.2.1, hφ]
      obtain ⟨-, -, d, hd⟩ := hb.2.2.2.1 i i 0 0 s 0 (by simp) (by simp) this.symm
      have h3 : (0 : ℝ) < d ∧ (d : ℝ) < 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      norm_cast at h3
      omega
    have := hc x
    rw [hcst x, hone] at this
    push_cast at this
    linarith
  choose σ φ hφs hφ1 hφd hφ using key
  have hsurjφ : ∀ i t, ∃ s, φ i s = t := fun i =>
    SmoothReparam.surjective_of_add_one (hφs i).continuous (hφ1 i)
  have hinj : Injective σ := fun i i' h => by
    obtain ⟨s, hs⟩ := hsurjφ i' (φ i 0)
    have : b i' (s, 0) = b i (0, 0) := by rw [← hφ i' s, hs, ← h, hφ i 0]
    exact (hb.2.2.2.1 i' i s 0 0 0 (by simp) (by simp) this).1.symm
  have hsur : Surjective σ := fun j => by
    obtain ⟨i, s, s', h⟩ := hhit j
    exact ⟨i, (hb'.2.2.2.1 (σ i) j (φ i s) 0 s' 0 (by simp) (by simp) ((hφ i s).trans h)).1⟩
  exact ⟨Equiv.ofBijective σ ⟨hinj, hsur⟩, φ, hφs, hφ1, hφd, hφ⟩

/-- **Two systems with one class.**  If the cores of the first family lie in those of the second,
meet each of them and run the same way, and the fields across the cores at common points are
joined by segments off the direction of the core, the two families of bands have one class. -/
theorem mk_eq_mk_of_cores (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b)
    (hb' : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b')
    (hsub : ∀ i s, ∃ j s', b i (s, 0) = b' j (s', 0))
    (hhit : ∀ j, ∃ i s s', b i (s, 0) = b' j (s', 0))
    (hvel : ∀ i s j s', b i (s, 0) = b' j (s', 0) → ∃ r : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (1, 0)) =
        r • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (s', 0) (1, 0)))
    (hfield : ∀ i s j s', b i (s, 0) = b' j (s', 0) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ q : ℝ,
      (1 - u) • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (0, 1)) +
        u • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (s', 0) (0, 1)) ≠
        q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (1, 0))) :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb' := by
  obtain ⟨σ, φ, hφ, hφ1, hφd, hbb⟩ := exists_core_reparam hb hb' hsub hhit hvel
  have hb₁ : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun i => b' (σ i) := hb'.reindex σ.injective
  refine Quotient.sound ?_
  refine (isotopic_of_core_eq hb (hb₁.comp_lengthwise hφ hφ1 hφd) (fun i s => hbb i s)
    fun i s u hu q => ?_).trans
      ((OrientedFramedLink.isotopic_comp_lengthwise hb₁ hφ hφ1 hφd).symm.trans
        (OrientedFramedLink.isotopic_reindex hb' σ hb₁))
  refine fun h => hfield i s (σ i) (φ i s) (hbb i s).symm u hu q (Eq.trans ?_ h)
  rw [mfderiv_comp_lengthwise_snd (hb'.1 (σ i)) (hφ i)]

/-- **Two systems framed by one field.**  Two families of bands with the same centre circles, run
the same way, have one class when across the cores both are positive multiples of one field modulo
the core direction. -/
theorem mk_eq_of_framed (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b)
    (hb' : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b')
    (hsub : ∀ i s, ∃ j s', b i (s, 0) = b' j (s', 0))
    (hhit : ∀ j, ∃ i s s', b i (s, 0) = b' j (s', 0))
    (hvel : ∀ i s j s', b i (s, 0) = b' j (s', 0) → ∃ r : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (1, 0)) =
        r • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (s', 0) (1, 0)))
    (ξ : Circle × ℂ → EuclideanSpace ℝ (Fin 1) × ℂ)
    (hframe : ∀ i s, ∃ r q : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (0, 1)) =
        r • ξ (b i (s, 0)) + q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (1, 0)))
    (hframe' : ∀ j s, ∃ r q : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (s, 0) (0, 1)) =
        r • ξ (b' j (s, 0)) + q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (s, 0) (1, 0))) :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb' := by
  refine mk_eq_mk_of_cores hb hb' hsub hhit hvel fun i s j s' heq t ht q hq => ?_
  obtain ⟨r, a, hr, e⟩ := hframe i s
  obtain ⟨r', a', hr', e'⟩ := hframe' j s'
  obtain ⟨ρ, hρ, hv⟩ := hvel i s j s' heq
  set D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0)
  set D' : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (s', 0)
  replace e : D (0, 1) = r • ξ (b i (s, 0)) + a • D (1, 0) := e
  replace e' : D' (0, 1) = r' • ξ (b i (s, 0)) + a' • D' (1, 0) := heq ▸ e'
  replace hv : D' (1, 0) = ρ⁻¹ • D (1, 0) := by
    rw [show D (1, 0) = ρ • D' (1, 0) from hv, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  replace hq : (1 - t) • D (0, 1) + t • D' (0, 1) = q • D (1, 0) := hq
  rw [e', hv, e] at hq
  set R := (1 - t) * r + t * r'
  have hR : 0 < R := by
    rcases ht.2.eq_or_lt with h | h
    · simp only [R, h]
      linarith
    · simp only [R]
      nlinarith [ht.1]
  set Q := q - (1 - t) * a - t * a' * ρ⁻¹
  have hx : R • ξ (b i (s, 0)) = Q • D (1, 0) := by linear_combination (norm := module) hq
  have h0 : D ((-(r * Q / R + a), 1) : ℝ × ℝ) = 0 := by
    rw [show ((-(r * Q / R + a), 1) : ℝ × ℝ) = -(r * Q / R + a) • ((1 : ℝ), (0 : ℝ)) +
        ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul, e,
      show r • ξ (b i (s, 0)) = (r / R) • Q • D (1, 0) by
        rw [← hx, smul_smul, div_mul_cancel₀ _ hR.ne'], smul_smul]
    module
  exact one_ne_zero
    (congrArg Prod.snd ((injective_iff_map_eq_zero D).1 (hb.2.2.1 i s 0 (by simp)) _ h0))

end Skein.SolidTorus
