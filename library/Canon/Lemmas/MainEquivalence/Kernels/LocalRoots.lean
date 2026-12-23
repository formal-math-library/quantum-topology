import Canon.Lemmas.LanglandsSpectral.HK.SquareRootLocalIso
import Canon.Lemmas.MainEquivalence.Kernels.AffineSpaceRoots

/-!
# Square roots over affine spaces, locally on the base

Square roots of a line are étale locally isomorphic, and they are constant along affine spaces. So
two square roots of a line over an affine space are isomorphic over an étale neighbourhood of each
point of its base.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_of_mvPolynomial`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Z : ClassicalPrestack k} {L : StackLine Z}
  {A σ : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [Finite σ]

/-- **Two square roots of a line over an affine space** agree smooth locally on its base. -/
theorem exists_hom_of_mvPolynomial {P Q : SquareRootPoint L} (χ : P.point ⟶ Q.point)
    (e : CommAlgCat.of k (MvPolynomial σ A) ≅ Z.p.obj Q.point) (p : PrimeSpectrum A) :
    ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (g : A →ₐ[k] B) (R : SquareRootPoint L)
      (d : CommAlgCat.of k (MvPolynomial σ B) ≅ Z.p.obj R.point) (m : P ⟶ R) (n : Q ⟶ R),
      g.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap g.toRingHom) ∧
        m.point = χ ≫ n.point ∧ e.hom ≫ Z.p.map n.point =
          CommAlgCat.ofHom (MvPolynomial.mapAlgHom g) ≫ d.hom := by
  let z (S : Type u) [CommRing S] [Algebra k S] :
      CommAlgCat.of k (MvPolynomial σ S) ⟶ CommAlgCat.of k S :=
    CommAlgCat.ofHom ((MvPolynomial.aeval (R := S) (0 : σ → S)).restrictScalars k)
  obtain ⟨N, hN, s, hs, p₀, hp₀⟩ := exists_squareRootPoint_push P χ
  let P' : SquareRootPoint L := ⟨Q.point, N, hN, s, hs⟩
  obtain ⟨Q₀, q, e₀, hq⟩ := Q.exists_lift_iso (e.inv ≫ z A)
  obtain ⟨Q₂, μ, n₂, hn₂, hμ, p', hp⟩ := exists_etale_hom_squareRootPoint
    (IsUnit.mk0 (2 : k) two_ne_zero) (P := P') (Q := Q₀) q.point
    (PrimeSpectrum.comap e₀.inv.hom.toRingHom p)
  let B := Z.p.obj Q₂.point
  let g : A →ₐ[k] B := (e₀.hom ≫ Z.p.map μ.point).hom
  have he₀ : Function.Bijective e₀.hom.hom.toRingHom := ConcreteCategory.bijective_of_isIso e₀.hom
  have hg : g.toRingHom.Smooth :=
    (RingHom.Smooth.of_bijective he₀).comp
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hμ).2
  have hB : Algebra.Smooth k B := RingHom.smooth_algebraMap.1
    (g.comp_algebraMap ▸ (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k A›).comp hg)
  obtain ⟨R, n, d, hn⟩ := Q.exists_lift_iso (e.inv ≫ CommAlgCat.ofHom (MvPolynomial.mapAlgHom g))
  obtain ⟨N₁, hN₁, s₁, hs₁, p₂, hp₂⟩ := exists_squareRootPoint_push P' n.point
  let P'' : SquareRootPoint L := ⟨R.point, N₁, hN₁, s₁, hs₁⟩
  have hz : CommAlgCat.ofHom (MvPolynomial.mapAlgHom g) ≫ z B = z A ≫ e₀.hom ≫ Z.p.map μ.point := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun f => (MvPolynomial.aeval_zero _).trans ?_)
    exact (MvPolynomial.constantCoeff_map g.toRingHom f).trans
      (congrArg g (MvPolynomial.aeval_zero f).symm)
  have h : Z.p.map (q.point ≫ μ.point) = Z.p.map n.point ≫ d.inv ≫ z B := by
    rw [Z.p.map_comp, hq, hn]
    simp [hz]
  obtain ⟨χ₁, hχ₁, hχ₁'⟩ := (squareRootGerbe L).exists_factor n (q ≫ μ) (d.inv ≫ z B) h
  obtain ⟨χ₂, hχ₂, hχ₂'⟩ := (squareRootGerbe L).exists_factor p₂ n₂ (d.inv ≫ z B)
    ((congrArg Z.p.map hn₂).trans (h.trans (congrArg (Z.p.map · ≫ d.inv ≫ z B) hp₂.symm)))
  have hχ : χ₁.point = χ₂.point := Z.hom_ext_of_factor n.point (hχ₁.trans hχ₂.symm)
    ((congrArg (·.point) hχ₁').trans (hn₂.symm.trans
      ((congrArg (·.point) hχ₂').symm.trans (congrArg (· ≫ χ₂.point) hp₂))))
  obtain ⟨f, hf⟩ := exists_hom_of_aeval_zero (P := P'') (Q := R) d (Iso.refl _) χ₂ χ₁
    ((congrArg (d.hom ≫ ·) ((Category.comp_id _).trans hχ₂)).trans (d.hom_inv_id_assoc _))
    (𝟙 _) inferInstance (𝟙 Q₂) (inferInstanceAs (IsIso (𝟙 Q₂.point)))
    ((Category.id_comp _).trans (hχ.trans (Category.comp_id _).symm))
  refine ⟨B, hB, g, R, d, p₀ ≫ p₂ ≫ f, n, hg, ⟨p', ?_⟩, ?_, ?_⟩
  · refine (congrArg (PrimeSpectrum.comap e₀.hom.hom.toRingHom) hp).trans ?_
    exact congrArg (fun f : CommAlgCat.of k A ⟶ CommAlgCat.of k A =>
      PrimeSpectrum.comap f.hom.toRingHom p) e₀.hom_inv_id
  · exact congrArg₂ (· ≫ ·) hp₀ ((congrArg₂ (· ≫ ·) hp₂ hf).trans (Category.comp_id _))
  · rw [hn, Category.assoc, Iso.hom_inv_id_assoc]

end SatakeTheory.MainEquivalence
