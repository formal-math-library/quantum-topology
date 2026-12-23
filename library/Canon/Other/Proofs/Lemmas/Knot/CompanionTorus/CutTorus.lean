import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandTube
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve

/-!
# Cutting a torus along a compressing disc

A thick disc that meets a bicollared torus in the band about its rim gives an open band on the
torus. When a homeomorphism of the torus straightens that band, as one always does if the rim is
essential on the torus, the torus bounds a solid torus in which the disc is a meridian disc.

## Main results

* `Canon.exists_rim_band`
* `Canon.exists_tube_of_straightened_rim`
* `Canon.exists_tube_of_thickDisc`
-/

noncomputable section

open Set Metric Topology Function Real

namespace Canon

variable {e : Torus × ℝ → SphereThree} {d : ℂ × ℝ → SphereThree}

/-- The band in which a thick disc meets a torus, as an open band on the torus. -/
theorem exists_rim_band (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) :
    ∃ J : Circle × Ioo (-1 : ℝ) 1 → Torus, IsOpenEmbedding J ∧
      ∀ (z : Circle) (t : Ioo (-1 : ℝ) 1), e (J (z, t), 0) = d ((z : ℂ), (t : ℝ)) := by
  have hmem : ∀ q : Circle × Ioo (-1 : ℝ) 1,
      d ((q.1 : ℂ), (q.2 : ℝ)) ∈ range fun x => e (x, 0) :=
    fun q => (hmeet _).2 (Circle.norm_coe _)
  choose J hJ using hmem
  have hi : IsEmbedding fun x : Torus => e (x, 0) :=
    he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  refine ⟨J, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun q q' h => ?_)
    (fun V hV => ?_), fun z t => hJ (z, t)⟩
  · rw [hi.continuous_iff, show (fun x => e (x, 0)) ∘ J = fun q => d ((q.1 : ℂ), (q.2 : ℝ)) from
      funext hJ]
    exact hd.continuous.comp (by fun_prop)
  · have h' := congrArg (fun x => e (x, 0)) h
    simp only [hJ] at h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective h')
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · obtain ⟨W, hW, rfl⟩ :=
      ((IsInducing.subtypeVal (t := sphere (0 : ℂ) 1)).prodMap
        (IsInducing.subtypeVal (t := Ioo (-1 : ℝ) 1))).isOpen_iff.1 hV
    have hW' : IsOpen (W ∩ univ ×ˢ Ioo (-1 : ℝ) 1) := hW.inter (isOpen_univ.prod isOpen_Ioo)
    convert (hd.isOpenMap _ hW').preimage hi.continuous using 1
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨hq, trivial, q.2.2⟩, (hJ q).symm⟩
    · rintro ⟨⟨w, s⟩, ⟨hw, -, hs⟩, hx⟩
      have hw1 : ‖w‖ = 1 := (hmeet (w, s)).1 ⟨x, hx.symm⟩
      exact ⟨(⟨w, mem_sphere_zero_iff_norm.2 hw1⟩, ⟨s, hs⟩), hw,
        hi.injective ((hJ _).trans hx)⟩

/-- A torus whose rim band with a thick disc is straightened by a homeomorphism of the torus
bounds a solid torus in which the disc is a meridian disc. -/
theorem exists_tube_of_straightened_rim (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1)
    {J : Circle × Ioo (-1 : ℝ) 1 → Torus}
    (hJ : ∀ (z : Circle) (t : Ioo (-1 : ℝ) 1), e (J (z, t), 0) = d ((z : ℂ), (t : ℝ)))
    (ψ : Torus ≃ₜ Torus) (θ : Circle ≃ₜ Circle) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hψ : ∀ (z : Circle) (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| ≤ a →
      ψ (J (θ z, t)) = (z, Circle.exp (2 * π * t))) :
    ∃ σ : SolidTorus → SphereThree, IsTube σ ∧
      σ '' range SolidTorus.boundaryMap = range (fun x => e (x, 0)) ∧
      σ '' ({1} ×ˢ univ) = (fun w => d (w, 0)) '' closedBall 0 1 := by
  let g : Torus ≃ₜ Torus := (Homeomorph.prodComm Circle Circle).trans
    ((θ.symm.prodCongr (Homeomorph.refl Circle)).trans ψ.symm)
  have h2π : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  obtain ⟨σ, hσ, hσb, hσd⟩ := exists_tube_of_band he
    (hd.comp ((Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ _ h2π.ne')).isOpenEmbedding)
    (fun p => hmeet _) g (a := 2 * π * a) (by positivity) fun z s hs => by
      have hs' : |(2 * π)⁻¹ * s| ≤ a := by
        rw [abs_mul, abs_of_pos h2π, inv_mul_le_iff₀ (by positivity)]
        exact hs
      have h := hψ (θ.symm z) ⟨(2 * π)⁻¹ * s,
        abs_lt.1 (hs'.trans_lt ha1) |>.1, abs_lt.1 (hs'.trans_lt ha1) |>.2⟩ hs'
      rw [θ.apply_symm_apply, mul_inv_cancel_left₀ (by positivity : (2 : ℝ) * π ≠ 0)] at h
      show d ((z : ℂ), (2 * π)⁻¹ * s) = e (g (Circle.exp s, z), 0)
      rw [show g (Circle.exp s, z) = J (z, ⟨_, _⟩) from ψ.symm_apply_eq.2 h.symm, hJ]
  refine ⟨σ, hσ, ?_, ?_⟩
  · rw [← range_comp, show σ ∘ SolidTorus.boundaryMap = (fun x => e (x, 0)) ∘ g from funext hσb,
      g.surjective.range_comp]
  · ext y
    constructor
    · rintro ⟨⟨u, w⟩, ⟨hu, -⟩, rfl⟩
      obtain rfl := mem_singleton_iff.1 hu
      exact ⟨w, w.2, ((hσd w).trans (by simp)).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(1, ⟨w, hw⟩), ⟨rfl, trivial⟩, (hσd ⟨w, hw⟩).trans (by simp)⟩

/-- The solid torus theorem: a bicollared torus in the three-sphere with a thick disc whose rim is
essential on it bounds a solid torus in which the disc is a meridian disc. -/
theorem exists_tube_of_thickDisc (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) (δ : C(Circle, Torus))
    (hδ : ∀ z, e (δ z, 0) = d ((z : ℂ), 0)) (hess : ¬ δ.Nullhomotopic) :
    ∃ σ : SolidTorus → SphereThree, IsTube σ ∧
      σ '' range SolidTorus.boundaryMap = range (fun x => e (x, 0)) ∧
      σ '' ({1} ×ˢ univ) = (fun w => d (w, 0)) '' closedBall 0 1 := by
  obtain ⟨J, hJo, hJ⟩ := exists_rim_band he hd hmeet
  obtain ⟨ψ, θ, hψ⟩ := exists_homeomorph_band hJo (δ := δ)
    (fun z => congrArg Prod.fst (he.injective ((hδ z).trans (hJ z ⟨0, by norm_num⟩).symm)))
    hess (a := 1 / 4) (by norm_num) (by norm_num)
  exact exists_tube_of_straightened_rim he hd hmeet hJ ψ θ (by norm_num) (by norm_num) hψ

end Canon

end
