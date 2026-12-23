/-
Framed oriented links with the same directed cores and the same tangent planes are isotopic.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.SameSides
import Canon.Lemmas.Skein.OrientedBandReparam
import Canon.Lemmas.Skein.Wall.FramingFlip

/-!
# The sides of the bands decide the framed oriented link

A framed oriented link in an oriented three-manifold is determined up to isotopy by the core points
of its bands, the directions of the cores and the tangent planes of the bands at these points.

## Main results

* `Skein.OrientedFramedLink.isotopic_of_core_eq`: bands with the same parametrised cores.
* `Skein.OrientedLinkClass.mk_eq_of_sides`: bands with the same set of core points.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}

/-- A family of bands is isotopic to that with some of the bands turned over. -/
theorem OrientedFramedLink.isotopic_comp_sign {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {η : Fin n → ℝ} (hη : ∀ i, η i = 1 ∨ η i = -1)
    (hb' : IsBandFamily I fun i p => b i (p.1, η i * p.2)) :
    Isotopic (⟨n, fun i p => b i (p.1, η i * p.2), hb'⟩ : OrientedFramedLink I M) ⟨n, b, hb⟩ :=
  Relation.EqvGen.rel _ _ ⟨fun _ i p => b i (p.1, η i * p.2), Equiv.refl _, η,
    fun i => (hb'.1 i).comp contDiff_snd.contMDiff, fun _ _ => hb',
    fun i => by rcases hη i with h | h <;> simp [h], rfl, fun i s t => rfl⟩

variable [IsManifold I ∞ M] [T2Space M]

/-- **Bands with the same cores and the same tangent planes there** are isotopic, in an oriented
three-manifold. -/
theorem OrientedFramedLink.isotopic_of_core_eq (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hside : ∀ i s, ∃ x y : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0) (0, 1) =
      x • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (1, 0) +
        y • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (0, 1)) :
    Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, b', hb'⟩ := by
  choose ε hε h using FurtherNotions.KirbyIsotopy.exists_family_of_core_eq o hE hb.isBandGerm
    hb'.isBandGerm hcore hside
  obtain ⟨δ, hδ, hδε⟩ := NormalBand.exists_pos_forall_le ε hε
  have hw : 0 < min δ 1 := lt_min hδ one_pos
  have hw1 : min δ 1 ≤ 1 := min_le_right _ _
  choose Φ η hη hΦ hp hc hd h0 h1 using fun i => h i (min δ 1) hw ((min_le_left _ _).trans (hδε i))
  have hs : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => Φ i (u, q) := fun u i =>
    (hΦ i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have e0 : ∀ i s t, |t| ≤ 1 → Φ i (0, s, t) = thinBand (min δ 1) b i (s, t) := fun i s t ht => by
    rw [h0 i s t ht, thinBand_apply]
  have e1 : ∀ i s t, |t| ≤ 1 → Φ i (1, s, t) = thinBand (min δ 1) b' i (s, η i * t) :=
    fun i s t ht => (h1 i s t ht).trans (thinBand_apply _ b' i s _).symm
  have hη' : ∀ i, |η i| = 1 := fun i => by rcases hη i with h | h <;> simp [h]
  have hb₁ := (hb'.thinBand hw hw1).comp_sign hη
  have f0 := (hb.thinBand hw hw1).of_eqOn_strip (hs 0) (fun i => hp i 0) e0
  have f1 := hb₁.of_eqOn_strip (hs 1) (fun i => hp i 1) e1
  have hiso := isotopic_of_isBandGerm_family (Φ := fun u i q => Φ i (u, q)) hΦ
    (fun u hu => ⟨hs u, fun i => hp i u, fun i => hd i u hu, fun i j s s' h =>
      hb.isBandGerm.2.2.2.1 i j s s' ((hc i u s).symm.trans (h.trans (hc j u s'))),
      fun i s => Eq.mpr (congrArg _ (hc i u s)) (hb.isBandGerm.2.2.2.2 i s)⟩) f0 f1
  exact (isotopic_thinBand hb hw hw1).trans ((isotopic_of_eqOn_strip _ f0 e0).trans
    (hiso.trans ((isotopic_of_eqOn_strip hb₁ f1 e1).symm.trans
      ((isotopic_comp_sign (hb'.thinBand hw hw1) hη hb₁).trans
        (isotopic_thinBand hb' hw hw1).symm))))

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- An increasing change of the parameter of a circle has degree one. -/
theorem add_one_of_strictMono {θ : ℝ → ℝ} (hc : Continuous θ) (hm : StrictMono θ)
    (hper : ∀ s, ∃ k : ℤ, θ (s + 1) = θ s + k)
    (hinj : ∀ s s', (∃ k : ℤ, θ s' = θ s + k) → ∃ k : ℤ, s' = s + k) (s : ℝ) :
    θ (s + 1) = θ s + 1 := by
  obtain ⟨k, hk⟩ := hper s
  have hk0 : (0 : ℝ) < k := by linarith [hm (lt_add_one s)]
  have hk1 : (k : ℝ) < 2 := by
    by_contra h
    obtain ⟨s', hs', hθ⟩ := intermediate_value_Ioo (lt_add_one s).le hc.continuousOn
      (show θ s + 1 ∈ Ioo (θ s) (θ (s + 1)) from ⟨lt_add_one _, by linarith⟩)
    obtain ⟨m, rfl⟩ := hinj s s' ⟨1, by simpa using hθ⟩
    have h1 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    norm_cast at h1
    omega
  norm_cast at hk0 hk1
  rw [hk, show k = 1 by omega, Int.cast_one]

/-- **The directed cores and the sides of the bands decide the framed oriented link**: bands with
the same core points, run the same way, and the same tangent planes there have one class, in an
oriented three-manifold. -/
theorem OrientedLinkClass.mk_eq_of_sides (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore : (⋃ i, range fun s => b i (s, 0)) = ⋃ j, range fun s => b' j (s, 0))
    (hside : ∀ i j s s', b i (s, 0) = b' j (s', 0) → ∃ r x y : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' j) (s', 0) (1, 0) =
        r • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (1, 0) ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' j) (s', 0) (0, 1) =
        x • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (1, 0) +
          y • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (0, 1)) :
    mk b hb = mk b' hb' := by
  have hc := Fibred.isCoreSystem_of_isBandFamily hb
  have hc' := Fibred.isCoreSystem_of_isBandFamily hb'
  obtain ⟨τ, θ, hθ, hθ', hcomp, -⟩ := hc.exists_reparam hc' hcore
  have hcP : ∀ i (k : ℤ) s, b i (s + k, 0) = b i (s, 0) := fun i k s =>
    apply_add_int_of_periodic (hb.2.1 i) k s 0
  -- the differential in the new parameters
  have hD (j : Fin n') (s : ℝ) (v : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => b (τ j) (θ j p.1, p.2)) (s, 0) v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (b (τ j)) (θ j s, 0) (deriv (θ j) s * v.1, v.2) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => (θ j p.1, p.2))
        ((deriv (θ j) s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s, 0) :=
      ((((hθ j).differentiable (by simp) s).hasDerivAt).comp_hasFDerivAt ((s, 0) : ℝ × ℝ)
        hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => b (τ j) (θ j p.1, p.2)) (s, 0)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b (τ j)) (θ j s, 0)).comp ((deriv (θ j) s •
          ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
      (((hb.1 (τ j)).mdifferentiable (by simp) (θ j s, 0)).hasMFDerivAt).comp (s, 0) h1.hasMFDerivAt
    rw [h2.mfderiv]
    rfl
  have hb₁ (j : Fin n') : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => b (τ j) (θ j p.1, p.2) :=
    (hb.1 (τ j)).comp (((hθ j).comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have hpos (j : Fin n') (s : ℝ) : 0 < deriv (θ j) s := by
    obtain ⟨r, -, -, hr, h, -⟩ := hside (τ j) j (θ j s) s (hcomp j s).symm
    have h1 := KRel.mfderiv_apply_eq_of_core_eq ((hb'.1 j).mdifferentiable (by simp) (s, 0))
      ((hb₁ j).mdifferentiable (by simp) (s, 0)) fun s => (hcomp j s).symm
    have h2 := (hD j s (1, 0)).symm.trans (h1.trans h)
    have h3 : ∀ D : ℝ × ℝ →L[ℝ] E, Injective D → D (deriv (θ j) s * 1, 0) = r • D (1, 0) →
        deriv (θ j) s = r := fun D hD h => by
      rw [← map_smul] at h
      simpa using congrArg Prod.fst (hD h)
    exact (h3 _ (hb.isBandGerm.2.2.1 (τ j) (θ j s)) h2).symm ▸ hr
  have hone (j : Fin n') := add_one_of_strictMono (hθ j).continuous
    (strictMono_of_deriv_pos (hpos j)) (fun s => (hc.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1))
      ((hcomp j s).symm.trans ((hc'.2.1 j s).symm.trans (hcomp j (s + 1))))).2) fun s s' ⟨k, hk⟩ =>
        (hc'.2.2.2.1 j j s s' ((hcomp j s).trans (Eq.trans (by rw [hk, hcP]) (hcomp j s').symm))).2
  have hτ : IsBandFamily I fun j => b (τ j) := hb.reindex τ.injective
  refine Quotient.sound ?_
  refine ((OrientedFramedLink.isotopic_reindex hb τ hτ).symm.trans
    (OrientedFramedLink.isotopic_comp_lengthwise hτ hθ hone hpos)).trans
      (OrientedFramedLink.isotopic_of_core_eq o hE _ hb' (fun j s => hcomp j s) fun j s => ?_)
  obtain ⟨r, x, y, hr, -, h⟩ := hside (τ j) j (θ j s) s (hcomp j s).symm
  have h3 : ∀ D : ℝ × ℝ →L[ℝ] E, x • D (1, 0) + y • D (0, 1) =
      (x / deriv (θ j) s) • D (deriv (θ j) s * 1, 0) + y • D (deriv (θ j) s * 0, 1) := fun D => by
    have e : ((deriv (θ j) s * 1, 0) : ℝ × ℝ) = deriv (θ j) s • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [e, map_smul, smul_smul, div_mul_cancel₀ _ (hθ' j s), mul_zero]
  refine ⟨x / deriv (θ j) s, y, ?_⟩
  rw [hD, hD]
  exact h.trans (h3 _)

end Skein
