/-
Threading along vertical bands: products, and images under maps respecting the vertical lines.
-/
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.ThreadIsotopy
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Threading along vertical bands: products and images

In the skein algebra of a surface `F`, the product of two threadings is the threading along the
two families of bands put together, as soon as the first family lies above the second wherever
both lie over the same point of `F`.

A map `Θ : F × ℝ → F' × ℝ` of thickened surfaces of the form `Θ (p, h) = (Φ p, z p + σ h)` sends
the vertical lines to vertical lines.  If it is smooth, injective and orientation-preserving and
`σ` has positive derivative, it carries a vertical band of constant height over a curve `γ` to a
band with the same threadings as a vertical band over the curve `Φ ∘ γ`, with the heights
`z ∘ γ` shifted by a constant.

## Main results

* `Skein.IsBandFamily.append_of_above`, `Skein.thread_append_of_above`: two families of bands,
  the first above the second, form one family, and the threading along it is the product of the
  two threadings.
* `Skein.isBandFamily_verticalBand_map`: the vertical bands over the image curves form a family
  of bands.
* `Skein.SkeinModule.map_thread_verticalBand`: the image of a threading along vertical bands of
  constant heights under the homomorphism induced by `Θ`.
-/

open scoped Manifold ContDiff
open Set Polynomial

namespace Skein

section Above

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- Two families of bands in a thickened surface form together a family of bands, as soon as
the first lies above the second wherever both lie over the same point of the surface. -/
theorem IsBandFamily.append_of_above {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (habove : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → (b i (s, t)).1 = (b' j (s', t')).1 →
      (b' j (s', t')).2 < (b i (s, t)).2) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Fin.append b b') := by
  refine hb.append hb' (Set.disjoint_left.2 ?_)
  rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', h⟩
  have h1 := habove i j s t s' t' ht ht' (congrArg Prod.fst h).symm
  rw [h] at h1
  exact lt_irrefl _ h1

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- **The product of two threadings, one above the other.**  Let `b` and `b'` be two families of
bands in a thickened surface such that, whenever a point of a band of `b` and a point of a band
of `b'` lie over the same point of the surface, the first is the higher one.  Then threading
polynomials along the two families put together gives the product, in the skein algebra, of the
threading along `b` and the threading along `b'`. -/
theorem thread_append_of_above {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (habove : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → (b i (s, t)).1 = (b' j (s', t')).1 →
      (b' j (s', t')).2 < (b i (s, t)).2) (P : Fin n → R[X]) (Q : Fin n' → R[X]) :
    threadFamily (thickenedOrientation o) A (Fin.append P Q) (Fin.append b b') =
      threadFamily (thickenedOrientation o) A P b * threadFamily (thickenedOrientation o) A Q b' := by
  have hbb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Fin.append b b') := hb.append_of_above hb' habove
  rw [thread_eq_threadSum, thread_eq_threadSum, thread_eq_threadSum, ← threadSum_append_mul]
  congr 1
  funext k
  refine (SkeinAlgebra.mk_mul_mk_of_above o R A ?_ ?_).symm
  · intro p hp q hq hpq
    obtain ⟨i, s, t, ht, rfl⟩ := coe_cable_subset b _ hp
    obtain ⟨j, s', t', ht', rfl⟩ := coe_cable_subset b' _ hq
    exact habove i j s t s' t' ht ht' hpq
  · rw [coe_cable_eq_bandSet_cableBands hbb, coe_cable_eq_bandSet_cableBands hb,
      coe_cable_eq_bandSet_cableBands hb', bandSet_cableBands_append]

end Above

section Velocity

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F']
  [ChartedSpace H' F']

/-- If a map of the plane into a thickened surface of the form `q ↦ (c q.1, g q)` has injective
differential at a point, the curve `c` has nonzero velocity there. -/
theorem mfderiv_ne_zero_of_injective_mfderiv_prodMk {c : ℝ → F'} {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I' c p.1) (hg : DifferentiableAt ℝ g p)
    (hinj : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I'.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (c q.1, g q)) p)) :
    mfderiv 𝓘(ℝ, ℝ) I' c p.1 ≠ 0 := by
  intro h0
  have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) p :=
    (contMDiff_iff_contDiff.2 contDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I' (fun q : ℝ × ℝ => c q.1) p := hc.comp p hfst
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p := hg.mdifferentiableAt
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) (I'.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (c q.1, g q)) p = _ :=
    mfderiv_prodMk h1 h2
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I' (fun q : ℝ × ℝ => c q.1) p = 0 := by
    have := mfderiv_comp p hc hfst
    rw [h0] at this
    exact this.trans (ContinuousLinearMap.zero_comp _)
  rw [key, e1] at hinj
  set ℓ : ℝ × ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p with hℓ
  have hker : ∀ v : ℝ × ℝ, ℓ v = 0 → v = 0 := by
    intro v hv
    refine hinj ?_
    show ((0 : ℝ × ℝ →L[ℝ] E').prod ℓ) v = ((0 : ℝ × ℝ →L[ℝ] E').prod ℓ) 0
    rw [map_zero]
    exact Prod.ext rfl hv
  have h3 : ℓ (ℓ (0, 1), -ℓ (1, 0)) = 0 := by
    have e : ((ℓ (0, 1), -ℓ (1, 0)) : ℝ × ℝ) =
        ℓ (0, 1) • ((1, 0) : ℝ × ℝ) + (-ℓ (1, 0)) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h4 := hker _ h3
  have h5 : ℓ (1, 0) = 0 := by
    have := congrArg Prod.snd h4
    simpa using this
  have h6 := hker _ h5
  exact one_ne_zero (congrArg Prod.fst h6)

end Velocity

section Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']

variable {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}
  {Θ : F × ℝ → F' × ℝ} {Φ : F → F'} {z : F → ℝ} {σ : ℝ → ℝ}

/-- **The image of vertical bands under a map respecting the vertical lines is a family of
vertical bands.**  Let `Θ (p, h) = (Φ p, z p + σ h)` be a smooth, injective,
orientation-preserving map of thickened surfaces, with `σ` smooth of positive derivative.  If
the vertical bands of constant heights `m i` and half-heights `r i` over curves `γ i` form a
family of bands, so do the vertical bands over the curves `Φ ∘ γ i` at the heights `z ∘ γ i`
plus the midpoint of `σ (m i - r i)` and `σ (m i + r i)`, with half the distance of these two
numbers as half-heights: they are the images under `Θ` of the given bands. -/
theorem isBandFamily_verticalBand_map
    (hΘ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Θ) (hinj : Function.Injective Θ)
    (ho : (thickenedOrientation o).Preserves (thickenedOrientation o') Θ)
    (hform : ∀ p h, Θ (p, h) = (Φ p, z p + σ h)) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ h, 0 < deriv σ h) {n : ℕ} {γ : Fin n → ℝ → F} {m r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (fun _ => m i) (r i)) :
    IsBandFamily (I'.prod 𝓘(ℝ, ℝ)) fun i =>
      verticalBand (fun s => Φ (γ i s))
        (fun s => z (γ i s) + (σ (m i + r i) + σ (m i - r i)) / 2)
        ((σ (m i + r i) - σ (m i - r i)) / 2) := by
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hρ : ∀ i, 0 < (σ (m i + r i) - σ (m i - r i)) / 2 := fun i =>
    half_pos (sub_pos.2 (hmono (by linarith [hr i])))
  -- the image bands
  have hΘb := hb.comp_of_preserves hΘ hinj ho
  have himage : ∀ i (p : ℝ × ℝ), Θ (verticalBand (γ i) (fun _ => m i) (r i) p) =
      (Φ (γ i p.1), z (γ i p.1) + σ (m i + r i * p.2)) := fun i p => by
    rw [verticalBand_apply, hform]
  -- every height of an image band is attained
  have hex : ∀ i (τ : ℝ), |τ| ≤ 1 → ∃ t : ℝ, |t| ≤ 1 ∧
      σ (m i + r i * t) = (σ (m i + r i) + σ (m i - r i)) / 2 +
        (σ (m i + r i) - σ (m i - r i)) / 2 * τ := by
    intro i τ hτ
    rw [abs_le] at hτ
    have hcont : ContinuousOn (fun t : ℝ => σ (m i + r i * t)) (Icc (-1) 1) :=
      (hσ.continuous.comp (by fun_prop)).continuousOn
    have hmem : (σ (m i + r i) + σ (m i - r i)) / 2 +
        (σ (m i + r i) - σ (m i - r i)) / 2 * τ ∈
        Icc ((fun t : ℝ => σ (m i + r i * t)) (-1)) ((fun t : ℝ => σ (m i + r i * t)) 1) := by
      have e1 : m i + r i * (-1) = m i - r i := by ring
      have e2 : m i + r i * 1 = m i + r i := by ring
      simp only [e1, e2]
      have := hρ i
      constructor <;> nlinarith [hτ.1, hτ.2]
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont hmem
    exact ⟨t, abs_le.2 ht, hte⟩
  have hpoint : ∀ i s (τ : ℝ), |τ| ≤ 1 → ∃ t : ℝ, |t| ≤ 1 ∧
      verticalBand (fun s => Φ (γ i s))
        (fun s => z (γ i s) + (σ (m i + r i) + σ (m i - r i)) / 2)
        ((σ (m i + r i) - σ (m i - r i)) / 2) (s, τ) =
      Θ (verticalBand (γ i) (fun _ => m i) (r i) (s, t)) := by
    intro i s τ hτ
    obtain ⟨t, ht, hte⟩ := hex i τ hτ
    refine ⟨t, ht, ?_⟩
    rw [himage, verticalBand_apply]
    exact Prod.ext rfl (by simp only [hte]; ring)
  -- smoothness
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) := fun i =>
    contMDiff_fst.comp ((hb.1 i).comp
      (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, (0 : ℝ))))
  have hΘ0 : ContMDiff I (I'.prod 𝓘(ℝ, ℝ)) ∞ fun p : F => Θ (p, 0) :=
    hΘ.comp (contMDiff_id.prodMk contMDiff_const)
  have hΦ : ContMDiff I I' ∞ Φ := by
    have e : Φ = fun p => (Θ (p, 0)).1 := funext fun p => by rw [hform]
    rw [e]
    exact contMDiff_fst.comp hΘ0
  have hz : ContMDiff I 𝓘(ℝ, ℝ) ∞ z := by
    have e : z = fun p => (Θ (p, 0)).2 - σ 0 := funext fun p => by rw [hform]; ring
    rw [e]
    have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun p : F => (Θ (p, 0)).2 := contMDiff_snd.comp hΘ0
    exact (contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun y : ℝ => y - σ 0).comp h1
  have hγ' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ fun s => Φ (γ i s) := fun i => hΦ.comp (hγ i)
  have hzγ : ∀ i, ContDiff ℝ ∞ fun s => z (γ i s) := fun i =>
    contMDiff_iff_contDiff.1 (hz.comp (hγ i))
  have hh' : ∀ i, ContDiff ℝ ∞
      fun s => z (γ i s) + (σ (m i + r i) + σ (m i - r i)) / 2 := fun i =>
    (hzγ i).add contDiff_const
  have hper : ∀ i, Function.Periodic (γ i) 1 := fun i s =>
    congrArg Prod.fst (hb.2.1 i s 0)
  refine ⟨fun i => contMDiff_verticalBand (hγ' i) (hh' i) _,
    fun i s t => verticalBand_add_period (fun s => by simp only [hper i s])
      (fun s => by simp only [hper i s]) _ s t,
    fun i s t _ => mfderiv_verticalBand_injective (hρ i).ne'
      ((hγ' i).mdifferentiableAt (by simp)) ((hh' i).differentiable (by simp) _) ?_,
    fun i j s τ s' τ' hτ hτ' heq => ?_, fun i s τ hτ => ?_⟩
  · -- the image curve is immersed
    have e : (fun p : ℝ × ℝ => Θ (verticalBand (γ i) (fun _ => m i) (r i) p)) =
        fun q : ℝ × ℝ => (Φ (γ i q.1), z (γ i q.1) + σ (m i + r i * q.2)) :=
      funext fun p => himage i p
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I'.prod 𝓘(ℝ, ℝ))
        (fun q : ℝ × ℝ => (Φ (γ i q.1), z (γ i q.1) + σ (m i + r i * q.2))) (s, 0)) := by
      rw [← e]
      exact hΘb.2.2.1 i s 0 (by simp)
    refine mfderiv_ne_zero_of_injective_mfderiv_prodMk (p := (s, 0))
      ((hγ' i).mdifferentiableAt (by simp)) ?_ h1
    exact (((hzγ i).comp contDiff_fst).add
      (hσ.comp (by fun_prop))).differentiable (by simp) _
  · obtain ⟨t, ht, h1⟩ := hpoint i s τ hτ
    obtain ⟨t', ht', h2⟩ := hpoint j s' τ' hτ'
    obtain ⟨rfl, rfl, k, hk⟩ := hΘb.2.2.2.1 i j s t s' t' ht ht' (h1.symm.trans (heq.trans h2))
    refine ⟨rfl, ?_, k, hk⟩
    have h3 := congrArg Prod.snd heq
    simp only [verticalBand_apply] at h3
    have h4 : γ i s' = γ i s := by
      rw [hk]
      simpa using (hper i).int_mul k s
    rw [h4] at h3
    exact mul_left_cancel₀ (hρ i).ne' (add_left_cancel h3)
  · obtain ⟨t, ht, h1⟩ := hpoint i s τ hτ
    show (I'.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (verticalBand _ _ _ (s, τ))
    rw [h1]
    exact hΘb.2.2.2.2 i s t ht

variable {R : Type*} [CommRing R] {A : Rˣ} [T2Space F] [T2Space F']

/-- **Threading along the image of vertical bands under a map respecting the vertical lines.**
Let `Θ (p, h) = (Φ p, z p + σ h)` be a smooth, injective, orientation-preserving map of thickened
surfaces, with `σ` smooth of positive derivative.  The homomorphism of skein modules induced by
`Θ` sends the threading of polynomials along the vertical bands of constant heights `m i` and
half-heights `r i` over curves `γ i` to the threading of the same polynomials along the vertical
bands over the curves `Φ ∘ γ i`, at the heights `z ∘ γ i` plus the midpoint of `σ (m i - r i)`
and `σ (m i + r i)`, with half the distance of these two numbers as half-heights. -/
theorem SkeinModule.map_thread_verticalBand
    (hΘ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Θ) (hinj : Function.Injective Θ)
    (ho : (thickenedOrientation o).Preserves (thickenedOrientation o') Θ)
    (hform : ∀ p h, Θ (p, h) = (Φ p, z p + σ h)) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ h, 0 < deriv σ h) {n : ℕ} {γ : Fin n → ℝ → F} {m r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (fun _ => m i) (r i))
    (P : Fin n → R[X]) :
    SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A Θ
        (threadFamily (thickenedOrientation o) A P
          fun i => verticalBand (γ i) (fun _ => m i) (r i)) =
      threadFamily (thickenedOrientation o') A P fun i =>
        verticalBand (fun s => Φ (γ i s))
          (fun s => z (γ i s) + (σ (m i + r i) + σ (m i - r i)) / 2)
          ((σ (m i + r i) - σ (m i - r i)) / 2) := by
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hρ : ∀ i, 0 < (σ (m i + r i) - σ (m i - r i)) / 2 := fun i =>
    half_pos (sub_pos.2 (hmono (by linarith [hr i])))
  have hb' := isBandFamily_verticalBand_map hΘ hinj ho hform hσ hσ' hr hb
  set ψ : Fin n → ℝ × ℝ → ℝ := fun i p =>
    (σ (m i + r i * p.2) - (σ (m i + r i) + σ (m i - r i)) / 2) /
      ((σ (m i + r i) - σ (m i - r i)) / 2) with hψdef
  have himage : (fun i p => Θ (verticalBand (γ i) (fun _ => m i) (r i) p)) =
      fun i (p : ℝ × ℝ) => verticalBand (fun s => Φ (γ i s))
        (fun s => z (γ i s) + (σ (m i + r i) + σ (m i - r i)) / 2)
        ((σ (m i + r i) - σ (m i - r i)) / 2) (p.1, ψ i p) := by
    funext i p
    rw [verticalBand_apply, hform, verticalBand_apply]
    refine Prod.ext rfl ?_
    simp only [hψdef]
    have hne : σ (m i + r i) - σ (m i - r i) ≠ 0 := fun h => (hρ i).ne' (by rw [h]; simp)
    field_simp
    ring
  rw [SkeinModule.map_thread_comp hΘ hinj ho P hb, himage]
  refine thread_comp_fibre (thickenedOrientation o') A hb' (fun i => ?_) (fun i s t => rfl)
    (fun i s t ht => ?_) (fun i s t _ => ?_) P
  · exact ((hσ.comp (by fun_prop)).sub contDiff_const).div_const _
  · rw [abs_le] at ht
    have h1 : σ (m i - r i) ≤ σ (m i + r i * t) :=
      hmono.monotone (by nlinarith [hr i, ht.1])
    have h2 : σ (m i + r i * t) ≤ σ (m i + r i) :=
      hmono.monotone (by nlinarith [hr i, ht.2])
    simp only [hψdef]
    rw [abs_le, le_div_iff₀ (hρ i), div_le_iff₀ (hρ i)]
    constructor <;> linarith
  · have hdiff : DifferentiableAt ℝ (ψ i) (s, t) := by
      have : ContDiff ℝ ∞ (ψ i) := ((hσ.comp (by fun_prop)).sub contDiff_const).div_const _
      exact this.differentiable (by simp) _
    have h1 : HasDerivAt (fun τ : ℝ => ψ i (s, τ)) (fderiv ℝ (ψ i) (s, t) (0, 1)) t := by
      have h0 : HasDerivAt (fun τ : ℝ => (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
        HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
      exact hdiff.hasFDerivAt.comp_hasDerivAt t h0
    have h2 : HasDerivAt (fun τ : ℝ => ψ i (s, τ))
        (deriv σ (m i + r i * t) * r i / ((σ (m i + r i) - σ (m i - r i)) / 2)) t := by
      have hσd : HasDerivAt σ (deriv σ (m i + r i * t)) (m i + r i * t) :=
        (hσ.differentiable (by simp) _).hasDerivAt
      have hin : HasDerivAt (fun τ : ℝ => m i + r i * τ) (r i) t := by
        simpa using ((hasDerivAt_id t).const_mul (r i)).const_add (m i)
      exact ((hσd.comp t hin).sub_const _).div_const _
    rw [h1.unique h2]
    exact div_pos (mul_pos (hσ' _) (hr i)) (hρ i)

end Fibred

end Skein
