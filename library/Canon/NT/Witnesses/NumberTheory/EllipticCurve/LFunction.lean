import Canon.NumberTheory.EllipticCurve.LFunction
import Canon.NumberTheory.EllipticCurve.LFunction.Sanity
import Mathlib.AlgebraicGeometry.ValuativeCriterion

open CategoryTheory Limits

namespace NT.Witnesses.NumberTheory.EllipticCurve.LFunction

open AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

/-- Every proper `ℤ_p`-scheme with a `ℚ_p`-point has a section extending it. -/
theorem exists_section (X : Scheme) (π : X ⟶ Spec (.of ℤ_[p])) [IsProper π]
    (i : Spec (.of ℚ_[p]) ⟶ X)
    (hi : i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) :
    ∃ σ : Spec (.of ℤ_[p]) ⟶ X, σ ≫ π = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])) ≫ σ = i := by
  have hE : ValuativeCriterion.Existence π := by
    have : UniversallyClosed π := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at this
    exact this.1
  obtain ⟨⟨l, h1, h2⟩⟩ := hE ⟨ℤ_[p], ℚ_[p], i, 𝟙 _, ⟨by simpa using hi⟩⟩
  exact ⟨l, h2, h1⟩

/-- A section of a separated morphism is a closed immersion. -/
theorem isClosedImmersion_of_section {X Y : Scheme} (π : X ⟶ Y) [IsSeparated π] (σ : Y ⟶ X)
    (h : σ ≫ π = 𝟙 Y) : IsClosedImmersion σ := by
  have : IsIso (σ ≫ π) := by rw [h]; infer_instance
  rw [← pullback.lift_snd (𝟙 Y) σ (Category.id_comp (σ ≫ π))]
  infer_instance

/-- A section of a flat separated `ℤ_p`-scheme whose generic fibre is a single point is
surjective. -/
theorem section_surjective (X : Scheme) (π : X ⟶ Spec (.of ℤ_[p])) [Flat π] [IsSeparated π]
    [Subsingleton
      (pullback (C := Scheme) π (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))))]
    (σ : Spec (.of ℤ_[p]) ⟶ X) (hσ : σ ≫ π = 𝟙 _) : Function.Surjective σ.base := by
  intro z
  set fQ := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
  let q : Spec (.of ℚ_[p]) := default
  have hη : fQ.base q ⤳ π.base z := by
    refine (PrimeSpectrum.le_iff_specializes (R := ℤ_[p]) (fQ.base q) (π.base z)).mp ?_
    show Ideal.comap (algebraMap ℤ_[p] ℚ_[p]) q.asIdeal ≤ _
    rw [@Ideal.eq_bot_of_prime _ _ q.asIdeal q.isPrime, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective ℤ_[p] ℚ_[p])]
    exact bot_le
  obtain ⟨z', hz'z, hz'⟩ := Flat.generalizingMap π hη
  have hσπ : π.base (σ.base (fQ.base q)) = fQ.base q := by
    rw [← Scheme.Hom.comp_apply, hσ]; rfl
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' q hz'
  obtain ⟨w', hw', -⟩ := Scheme.Pullback.exists_preimage_pullback _ q hσπ
  have hz' : z' = σ.base (fQ.base q) := by rw [← hw, ← hw', Subsingleton.elim w w']
  have := isClosedImmersion_of_section π σ hσ
  exact hz'z.mem_closed σ.isClosedEmbedding.isClosed_range (hz' ▸ ⟨_, rfl⟩)

/-- Under the hypotheses of `section_surjective`, every morphism from the spectrum of a
field factors through the section. -/
theorem eq_comp_section (X : Scheme) (π : X ⟶ Spec (.of ℤ_[p])) [Flat π] [IsSeparated π]
    [Subsingleton
      (pullback (C := Scheme) π (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))))]
    (σ : Spec (.of ℤ_[p]) ⟶ X) (hσ : σ ≫ π = 𝟙 _) (F : Type) [Field F] (a : Spec (.of F) ⟶ X) :
    a = (a ≫ π) ≫ σ := by
  have := isClosedImmersion_of_section π σ hσ
  have : Surjective σ := ⟨section_surjective p X π σ hσ⟩
  have : IsIso (pullback.snd σ a) := isIso_of_isClosedImmersion_of_surjective _
  have ha : a = (inv (pullback.snd σ a) ≫ pullback.fst σ a) ≫ σ := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  conv_rhs => rw [ha]
  rw [Category.assoc _ σ π, hσ, Category.comp_id, ← ha]

/-- A smooth proper `ℤ_p`-model `𝒞` of the point `Spec ℚ_p` has exactly one `F`-point over
`𝔽_p` on its special fibre, for every field `F` over `𝔽_p`. -/
theorem card_hom_reduction_point (𝒞 : Over (Spec (.of ℤ_[p]))) [Smooth 𝒞.hom] [IsProper 𝒞.hom]
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))).obj 𝒞 ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[p])))).obj
        (Over.mk (𝟙 (Spec (.of ℚ)))))
    (F : Type) [Field F] [Algebra (ZMod p) F] :
    Nat.card (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) F))) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))))).obj 𝒞) = 1 := by
  set fQ := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
  set gQ := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[p]))
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  have : Subsingleton (pullback (C := Scheme) 𝒞.hom fQ) :=
    (e.hom.left ≫ pullback.snd (𝟙 (Spec (.of ℚ))) gQ).homeomorph.injective.subsingleton
  let i : Spec (.of ℚ_[p]) ⟶ 𝒞.left :=
    pullback.lift gQ (𝟙 _) (by simp) ≫ e.inv.left ≫ pullback.fst 𝒞.hom fQ
  have hi : i ≫ 𝒞.hom = fQ := by
    have hw := Over.w e.inv
    dsimp at hw
    simp only [i, Category.assoc, pullback.condition, reassoc_of% hw]
    erw [pullback.lift_snd_assoc, Category.id_comp]
  obtain ⟨σ, hσ, -⟩ := exists_section p 𝒞.left 𝒞.hom i hi
  rw [← Nat.card_congr ((Over.mapPullbackAdj _).homEquiv _ _)]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun u v ↦ ?_⟩, ⟨Over.homMk (Over.hom _ ≫ σ) ?_⟩⟩
  · ext1
    rw [eq_comp_section p 𝒞.left 𝒞.hom σ hσ F u.left,
      eq_comp_section p 𝒞.left 𝒞.hom σ hσ F v.left, Over.w u, Over.w v]
  · simp [hσ]

/-- A `k`-scheme with exactly one `𝔽_{qⁿ}`-point for every `n ≥ 1` has
`Z(X, t) = 1/(1 - t)`. -/
theorem zetaSeries_mul_one_sub_X_of_card {k : Type} [Field k] [Finite k]
    (X : Over (Spec (.of k))) (hX : ∀ n, finiteFieldPointCount X (n + 1) = 1) :
    zetaSeries X * (1 - PowerSeries.X) = 1 := by
  rw [zetaSeries, PowerSeries.zetaOfCounts]
  apply PowerSeries.exp_subst_mul_eq_one
  · simp
  · have : (PowerSeries.mk fun n ↦ ((finiteFieldPointCount X (n + 1) : ℕ) : ℚ)) =
        PowerSeries.mk fun _ ↦ 1 := by
      ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hX, Nat.cast_one]
    rw [this, PowerSeries.mk_one_mul_one_sub_X]; simp

/-- Degenerate case (not a curve): the Hasse–Weil factors of the point `Spec ℚ`:
`P_p(T) = 1 - pT` at every prime, so that `ζ_p(s) = (1 - p^{-s})⁻¹` and `ζ(Spec ℚ, s)` is
Riemann's `ζ(s)` (`HasseWeilFactors.zeta_of_numerator_point`). The law `good` is proved for
every prime and every smooth proper `ℤ_p`-model (the one `reductionAt` chooses): such a model has
a section (valuative criterion), which is a surjective closed immersion (flatness), so its
special fibre has exactly one `𝔽_{pⁿ}`-point for every `n ≥ 1`. A zero-dimensional `ℚ`-scheme.
Catalogue: nt-con-zeta-function-of-a-curve-over-a-number-field. -/
noncomputable def hasseWeilFactorsPoint : HasseWeilFactors (Over.mk (𝟙 (Spec (.of ℚ)))) where
  numerator p := 1 - Polynomial.C (p : ℤ) * Polynomial.X
  coeff_zero p := by simp
  good p := by
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    intro h
    obtain ⟨hsm, hpr, ⟨e⟩⟩ := h.choose_spec
    have hX : ∀ n, finiteFieldPointCount (reductionAt _ p h) (n + 1) = 1 := by
      intro n
      simp only [finiteFieldPointCount, Nat.add_one_ne_zero, ↓reduceDIte]
      exact card_hom_reduction_point p h.choose e _
    rw [← mul_assoc, zetaSeries_mul_one_sub_X_of_card _ hX, one_mul]
    simp
    exact map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) _

end NT.Witnesses.NumberTheory.EllipticCurve.LFunction
