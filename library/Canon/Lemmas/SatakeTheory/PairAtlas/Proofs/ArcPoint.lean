import Canon.Lemmas.LanglandsStatement.Whittaker.TransitionAtlas
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcAtlas
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcResidues
import Canon.Lemmas.SatakeTheory.ArcOrbits.PolynomialLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopBundles
import Canon.Lemmas.SatakeTheory.PairAtlas.CoordinateValues

/-!
# Arcs at a point are an atlas of the bundles with fixed torus bundle

A torus bundle has the transition `t s ^ ν` on two charts, where `s` is a coordinate at a point and
the root lines of the transition `t` have no first cohomology. Then the changes of the bundle of `t`
by the translates of `s ^ ν` by arcs are an atlas of `Bun_{N,F}`.

## Main results

* `SatakeTheory.HeckeSlices.exists_arcPoint`
-/

noncomputable section

universe u

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.SchemeTorsor LanglandsStatement
open ClassicalLanglands ClassicalLanglands.CurveBridge Module
open scoped LaurentPolynomial MonObj

namespace SatakeTheory.HeckeSlices

/-- Laurent polynomials over an algebra map to an algebra with a unit. -/
private theorem exists_algHom {k A S : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [CommRing S] [Algebra k S] (f : A →ₐ[k] S) (x : Sˣ) :
    ∃ φ : A[T;T⁻¹] →ₐ[k] S, (∀ a, φ (LaurentPolynomial.C a) = f a) ∧
      ∀ n, φ (LaurentPolynomial.T n) = (x ^ n : Sˣ) :=
  ⟨{ LaurentPolynomial.eval₂ (f : A →+* S) x with
      commutes' := fun c ↦ (LaurentPolynomial.eval₂_C _ _ _).trans (f.commutes c) },
    LaurentPolynomial.eval₂_C _ _, LaurentPolynomial.eval₂_T _ _⟩

/-- Laurent polynomials as Laurent series. -/
private theorem exists_toLaurentSeries (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    ∃ ψ : A[T;T⁻¹] →ₐ[k] LaurentSeries A, (∀ a, ψ (LaurentPolynomial.C a) = HahnSeries.C a) ∧
      ψ (LaurentPolynomial.T 1) = HahnSeries.single 1 1 := by
  let f : A →ₐ[k] LaurentSeries A := { HahnSeries.C with
    commutes' := fun c ↦ by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
      rfl }
  obtain ⟨ψ, h₀, h₁⟩ := exists_algHom f
    ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by simp, by simp⟩
  exact ⟨ψ, h₀, (h₁ 1).trans (by simp)⟩

section Transition

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {X : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup X} {R₀ R₁ R A : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts Λ X F R₀ R₁ R a₀ a₁)

/-- The transition of the group torsor of a torsor with a transition in the radical. -/
private theorem transition_group {g : Points k (H ⧸ P.radical) (R ⊗[k] A)}
    {E : SchemeTorsor P.borelGroup (X ⊗ affineBase A)} {v : E.tot ⟶ F.tot}
    {x₀ : (c.frame A).piece₀ ⟶ E.tot} {x₁ : (c.frame A).piece₁ ⟶ E.tot}
    (hE : (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion E v x₀ x₁
      (radicalPoint ((chartFunctor R).obj A) g))
    {G : SchemeTorsor P.ambientGroup (X ⊗ affineBase A)} {w : E.tot ⟶ G.tot}
    (hw : InducesGroupTorsor (𝟙 _) E G w) :
    affineMap ((chartMap a₁).app A) ≫ x₁ ≫ w = lift (affineMap ((chartMap a₀).app A) ≫ x₀ ≫ w)
      (algHomEquivSpec (pointHom (subgroupPoints P.radical g *
        torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
          ((Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A).toMonoidHom.comp c.point)))) ≫
        G.act := by
  have h₁ {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ E.tot) (b : S ⟶ P.borelGroup) :
      (lift x b ≫ E.act) ≫ w = lift (x ≫ w) (b ≫ P.borelInclusion) ≫ G.act := by
    rw [Category.assoc, hw.equivariant, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  refine (Category.assoc _ _ _).symm.trans ((hE.transition =≫ w).trans ((h₁ _ _).trans ?_))
  refine congrArg (· ≫ G.act) (congrArg₂ CartesianMonoidalCategory.lift (Category.assoc _ _ _) ?_)
  change ((radicalPoint ((chartFunctor R).obj A) g ≫ P.radicalInclusion) *
    ((affineMap (chartLeft R A) ≫ charPoint c.point) ≫ P.torusInclusion)) ≫ P.borelInclusion = _
  rw [affineMap_charPoint, MonObj.mul_comp, Category.assoc, Category.assoc,
    radicalPoint_borelInclusion, charPoint_borelInclusion, ← map_mul]
  rfl

end Transition

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H] {x : specOver (.of k k) ⟶ X} (D : PointedCover x)
  [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : IsReductive k H) {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  (c : TwoCharts Λ X F D.R₀ D.R₁ D.R D.a₀ D.a₁) (hc₀ : c.chart₀ = chartι D.isAffineOpen₀)
  (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

include hG hc₀ hc₁ in
/-- **Arcs at a point are an atlas of `Bun_{N,F}`.** -/
theorem exists_arcPoint {t : Multiplicative Λ →* D.R} {ν : Λ →+ ℤ} (hν : P.IsDominant ν)
    (ht : c.point = t * D.power ν)
    (h₁ : ∀ β ∈ P.positiveRoots, Function.Surjective
      (lineDifference D.a₀ D.a₁ (t (Multiplicative.ofAdd β))))
    {E₁ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k k))}
    {σ : DiscFrame D.isAffineOpen₁ D.isCoordinate D.le_preimage E₁}
    (hσ : HasTransition D σ (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t)) :
    ∃ (n : ℕ) (y : BunUnipotentPoint P.toBorelTorus X F)
      (u : Points k (H ⧸ P.radical) (PowerSeries y.borel.algebra)),
      Nonempty (y.borel.algebra ≅ .of k (MvPolynomial (Fin n) k)) ∧
      IsUniversalArc P.radicalGrading ν u ∧
      IsLoopBundle σ y.groupPoint (P.arcLoop ν u) ∧
      (∀ b : BunUnipotentPoint P.toBorelTorus X F,
        ∃ (c : BunUnipotentPoint P.toBorelTorus X F) (m₁ : b ⟶ c) (m₀ : y ⟶ c)
          (x : Fin (∑ᶠ β : P.positiveRoots, finrank k (LinearMap.ker
            (lineDifference D.a₀ D.a₁ (t (Multiplicative.ofAdd β.1))))) → c.borel.algebra),
          IsFreeExtension m₁.borel.map x ∧
            ∀ {z : BunUnipotentPoint P.toBorelTorus X F} (f₁ : b ⟶ z) (f₀ : y ⟶ z),
              ∃! t : c ⟶ z, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      ∀ (ψ) (l : P.simpleRoots → Module.Dual k D.R) (a : P.simpleRoots → H ⧸ P.radical),
        (∀ α, a α ∈ P.radicalGrading α.1) → D.ReadsCoordinates c ψ l a →
          lineValue ψ y = ∑ᶠ α : P.simpleRoots, ∑ j ∈ Finset.range (ν α.1).toNat,
            l α (t (Multiplicative.ofAdd α.1) * D.a₁ D.coordinate ^ j) •
              PowerSeries.coeff j (pointHom u (a α)) := by
  classical
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := D.nonempty_inf
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  let _ := HasDerivedCategory.standard X.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨deg, hA, hdeg, hsimple⟩ := P.exists_isPositiveGrading_height hG
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k) P.radicalGrading
  have := G.finite hA
  have := Fintype.ofFinite I
  have hbij := P.bijOn_degree hG hA G
  have hmem (i) : G.degree i ∈ P.positiveRoots := hbij.mapsTo (Set.mem_univ i)
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  obtain ⟨δ, hδ⟩ := BunUnipotent.TwoCharts.exists_characterDegree D.isAffineOpen₀ D.isAffineOpen₁
    h₀₁ D.sup_eq_top c hc₀ hc₁
  have hfin (i) : FiniteDimensional k (LinearMap.ker (lineDifference D.a₀ D.a₁
    (c.point (Multiplicative.ofAdd (G.degree i))))) := (hδ (G.degree i)).2.2.1
  have hpos (i) : 0 ≤ ν (G.degree i) := hν _ (hmem i)
  have ht' (i) : c.point (Multiplicative.ofAdd (G.degree i)) =
      t (Multiplicative.ofAdd (G.degree i)) * D.a₁ D.coordinate ^ (ν (G.degree i)).toNat := by
    rw [ht, MonoidHom.mul_apply, D.power_apply_of_nonneg (hpos i)]
  let e := Fintype.equivFin (Σ i, Fin (ν (G.degree i)).toNat)
  have hN := P.isAtlas_arcs G hA D.a₀ D.a₁ (s := D.coordinate) D.exists_dvd_sub D.not_isUnit
    D.isLeftRegular ht' (fun i ↦ h₁ _ (hmem i)) e
  have := flat_borelGroup_hom (P := P.toBorelTorus)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P.toBorelTorus)
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  let A₀ : CommAlgCat.{u} k := .of k (MvPolynomial (Fin (Fintype.card
    (Σ i, Fin (ν (G.degree i)).toNat))) k)
  let g : Points k (H ⧸ P.radical) (D.R ⊗[k] A₀) :=
    (G.pointsEquiv (R := D.R ⊗[k] A₀) hA).symm fun i ↦ ∑ j : Fin (ν (G.degree i)).toNat,
      (t (Multiplicative.ofAdd (G.degree i)) * D.a₁ D.coordinate ^ j.1) ⊗ₜ[k]
        MvPolynomial.X (e ⟨i, j⟩)
  obtain ⟨E, v, x₀, x₁, hE⟩ := SchemeTorsor.TwoPieceFrame.exists_isTransition
    (torusInclusion_borelProjection hρ) (radicalInclusion_borelProjection hρ) (c.frame A₀)
    (radicalPoint ((chartFunctor D.R).obj A₀) g)
  have hv : InducesTorusTorsor (fst X _) E F v :=
    (inducesTorusTorsor_iff hinj hρ).mpr ⟨hE.proj, hE.equivariant⟩
  obtain ⟨G', w, hw⟩ := BunUnipotentPoint.exists_inducedGroupTorsor hA hinj hρ c ⟨A₀, E⟩ hv
  let u : Points k (H ⧸ P.radical) (PowerSeries A₀) := (G.pointsEquiv hA).symm fun i ↦
    ∑ s, PowerSeries.monomial s.1 (MvPolynomial.X (e ⟨i, s⟩))
  refine ⟨_, ⟨⟨A₀, E⟩, v, hv, G', w, hw⟩, u, ⟨Iso.refl _⟩, G.isUniversalArc hA e, ?_, fun b ↦ ?_,
    fun ψ l a ha hψ ↦ ?_⟩
  · obtain ⟨h, hh, hφ⟩ := exists_polynomialLoop (P := P.toBorelTorus) G hA (A := A₀)
      fun x ↦ MvPolynomial.X (e x)
    have hs := D.isUnit_coordinate
    let i₀ : D.R →ₐ[k] D.R ⊗[k] A₀ := Algebra.TensorProduct.includeLeft
    obtain ⟨φ, hφ₀, hφ₁⟩ := exists_algHom (k := k) (A := A₀) (S := D.R ⊗[k] A₀)
      Algebra.TensorProduct.includeRight (Units.map i₀ hs.unit)
    obtain ⟨ψ, hψ₀, hψ₁⟩ := exists_toLaurentSeries k A₀
    have hφT : φ (LaurentPolynomial.T 1) = i₀ (D.a₁ D.coordinate) := (hφ₁ 1).trans (by simp)
    have h₁ := hσ A₀ h φ hφ₀ hφT ψ hψ₀ hψ₁ G' (x₀ ≫ w) (x₁ ≫ w) ?_ ?_ ?_
    · rwa [hh ψ hψ₀ hψ₁] at h₁
    · rw [Category.assoc, hw.comp_proj, Category.comp_id, hE.lift₀_proj]
      exact congrArg (chartIncl · A₀) hc₀
    · rw [Category.assoc, hw.comp_proj, Category.comp_id, hE.lift₁_proj]
      exact congrArg (chartIncl · A₀) hc₁
    · refine (transition_group c hE hw).trans (congrArg
        (fun p ↦ CartesianMonoidalCategory.lift _ (algHomEquivSpec (pointHom p)) ≫ G'.act) ?_)
      rw [pointsMap_torusPoint]
      refine Eq.trans ?_ (hφ φ ((i₀ : D.R →* D.R ⊗[k] A₀).comp t)
        ((i₀ : D.R →* D.R ⊗[k] A₀).comp c.point) _ hφT fun χ ↦ ?_).symm
      · refine congrArg (subgroupPoints P.radical · * _) (congrArg (G.pointsEquiv hA).symm
          (funext fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_))
        rw [hφ₀]
        simp [i₀]
      · rw [hφ₁, ht]
        exact (map_mul i₀ _ _).trans (congrArg _ (congrArg Units.val
          (map_zpow (Units.map i₀.toMonoidHom) hs.unit _)))
  · have h := BunUnipotentPoint.exists_coproduct_of_isAtlas hA hinj hρ c hN hv hw hE b
    rwa [← finsum_eq_sum_of_fintype, finsum_eq_of_bijective (g := fun β : P.positiveRoots ↦
      finrank k (LinearMap.ker (lineDifference D.a₀ D.a₁ (t (Multiplicative.ofAdd β.1)))))
      (fun i ↦ ⟨G.degree i, hmem i⟩) ⟨fun i j h ↦ hbij.injOn trivial trivial
        (congrArg Subtype.val h), fun β ↦ (hbij.surjOn β.2).imp fun i hi ↦ Subtype.ext hi.2⟩
        fun i ↦ rfl] at h
  · refine (hψ hρ hE hv hw).trans (finsum_congr fun α ↦ ?_)
    obtain ⟨i, -, hi⟩ := hbij.surjOn (P.simpleRoots_subset α.2)
    have hmin (j) : 2 ≤ deg (G.degree j) := by
      have := hdeg _ (hmem j)
      omega
    have hi₂ := (hsimple _ (hmem i)).2 (hi ▸ α.2)
    obtain ⟨z, hz⟩ := G.exists_smul_elem_eq hA (fun x y h ↦ hbij.injOn trivial trivial h)
      (by rw [hi₂]; norm_num) (fun j ↦ hi₂ ▸ hmin j) (hi ▸ ha α)
    have hg : pointHom g (a α) = z • ∑ j : Fin (ν (G.degree i)).toNat,
        (t (Multiplicative.ofAdd (G.degree i)) * D.a₁ D.coordinate ^ j.1) ⊗ₜ[k]
          MvPolynomial.X (e ⟨i, j⟩) := by
      rw [← hz, map_smul]
      exact congrArg (z • ·) (congrFun (G.coord_pointsEquiv_symm hA _) i)
    have hu (j : Fin (ν (G.degree i)).toNat) : PowerSeries.coeff j.1 (pointHom u (a α)) =
        z • (MvPolynomial.X (e ⟨i, j⟩) : A₀) := by
      have h : pointHom u (G.elem i) = _ := congrFun (G.coord_pointsEquiv_symm hA _) i
      have h' : PowerSeries.coeff j.1 (∑ s : Fin (ν (G.degree i)).toNat,
          PowerSeries.monomial s.1 (MvPolynomial.X (e ⟨i, s⟩) : A₀)) =
            MvPolynomial.X (e ⟨i, j⟩) := by
        rw [map_sum, Finset.sum_eq_single j (fun s _ hs ↦ ?_) (by simp)]
        · exact PowerSeries.coeff_monomial_same _ _
        · exact PowerSeries.coeff_monomial .. |>.trans (if_neg fun h ↦ hs (Fin.ext h.symm))
      rw [← hz, map_smul, h]
      exact congrArg (fun y : A₀ ↦ z • y) h'
    rw [hg, ← hi, Finset.sum_range, map_smul, map_smul, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_comm]
    exact congrArg _ (hu j).symm

end SatakeTheory.HeckeSlices
