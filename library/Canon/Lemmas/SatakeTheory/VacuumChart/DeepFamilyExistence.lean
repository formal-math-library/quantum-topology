import Canon.Lemmas.SatakeTheory.VacuumChart.DeepFamilyNear
import Canon.Lemmas.SatakeTheory.VacuumChart.FamilyChart
import Canon.Lemmas.SatakeTheory.VacuumChart.NearbyRows
import Canon.Lemmas.SatakeTheory.VacuumChart.PicardChart
import Canon.Lemmas.SatakeTheory.VacuumChart.RootRows

/-!
# Deep families through given torsors

Every torsor of the torus on a curve with line bundles of large degrees at the positive roots is a
member of a deep family: its torsors of the torus are a family over a smooth domain whose members
are different, and the rows are a basis of the first cohomology of the weights near the given point.

## Main result

* `SatakeTheory.CoarseFunctor.exists_deepFamily`: **deep torsors of a torus lie in a deep family**.
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry
open HopfAlgebra (PointDerivation adjointCoact antipode BorelTorus IsReductive)
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open ClassicalLanglands.Picard.TwoChartCurve (Bundle)
open LanglandsSpectral (FamilyAlong chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

/-- Functions of weight zero on a family with variables of positive weights are functions on the
base. -/
theorem eq_C_of_mem_functionWeight {k H B : Type u} [Field k] [Infinite k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [IsDomain B] [Algebra k B] {C : TwoChartCurve k} {m : ℕ}
    {E : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
    {a : Scaling (X := chartFamilies H C) (w := ⟨.of k (MvPolynomial (Fin m) B), E⟩)}
    {ν : Fin m → ℤ} (hν : ∀ i, 0 < ν i) (hX : ∀ i, MvPolynomial.X i ∈ a.functionWeight (ν i))
    (hC : ∀ x : B, MvPolynomial.C x ∈ a.functionWeight 0) {f : MvPolynomial (Fin m) B}
    (hf : f ∈ a.functionWeight 0) : f = .C (MvPolynomial.constantCoeff f) := by
  let w : ChartFamily H C := ⟨.of k (MvPolynomial (Fin m) B), E⟩
  refine MvPolynomial.eq_C_of_forall_scale (k := k) hν fun t ↦ ?_
  let t' : ((chartFamilies H C).p.obj w)ˣ :=
    (Units.map (algebraMap k (MvPolynomial (Fin m) B)) t : (MvPolynomial (Fin m) B)ˣ)
  have ht (n : ℤ) : (↑(t' ^ n) : (chartFamilies H C).p.obj w) =
      algebraMap k (MvPolynomial (Fin m) B) ↑(t ^ n) := congrArg Units.val (map_zpow (Units.map
        (algebraMap k (MvPolynomial (Fin m) B) : k →* MvPolynomial (Fin m) B)) t n).symm
  have h : (MvPolynomial.aeval fun i ↦ (↑(t ^ ν i) : k) • MvPolynomial.X i :
      MvPolynomial (Fin m) B →ₐ[B] _).toRingHom = (a.smul t' (𝟙 w)).base.hom.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b ↦ ?_) fun i ↦ ?_
    · refine Eq.trans ?_ (hC b t' (𝟙 w)).symm
      rw [zpow_zero, Units.val_one, one_mul]
      exact MvPolynomial.aeval_C _ _
    · refine Eq.trans ?_ ((hX i t' (𝟙 w)).trans (congrArg (· * _) (ht _))).symm
      exact (MvPolynomial.aeval_X _ _).trans (Algebra.smul_def _ _)
  refine (DFunLike.congr_fun h f).trans ((hf t' (𝟙 w)).trans ?_)
  rw [zpow_zero, Units.val_one, one_mul]
  rfl

section Curve

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] (hG : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) {P : BorelTorus k H Λ} {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- **Deep torsors of a torus lie in a deep family.** -/
theorem exists_deepFamily (U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k)
    (hU₀ : ∀ α ∈ P.positiveRoots,
      (Bundle.trivial C.toTwoChartCurve k).h1 + 1 < (characterBundle U₀ α).euler) :
    ∃ (D : DeepFamily C.toTwoChartCurve P hd) (z : D.Base →ₐ[k] k),
      Nonempty (TwoChartTorsor.Hom z D.torus U₀) := by
  have hdm := FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hd
  have hdc := hdm.transpose_antipode
  obtain ⟨⟨N, cm, σ, hcm, hσ, -, htop⟩, -, ⟨μ, hμ⟩, -⟩ := hG.exists_representation
  obtain ⟨B, _, _, _, m₀, c, z, U, u, hB, hz, hu, hinj⟩ := exists_injective_torusChart C U₀
  obtain ⟨l, hl, hmaps⟩ := exists_degree U
  obtain ⟨T, ⟨r⟩⟩ := LanglandsSpectral.exists_familyAlong
    (P.torus : H →ₐc[k] AddMonoidAlgebra k Λ) hσ hcm hμ htop U
  obtain ⟨T₀, ⟨r₀⟩⟩ := LanglandsSpectral.exists_familyAlong
    (P.torus : H →ₐc[k] AddMonoidAlgebra k Λ) hσ hcm hμ htop U₀
  obtain ⟨p, hp⟩ := r.exists_hom r₀ hσ hcm hμ htop u
  have hpos (α) (hα : α ∈ P.positiveRoots) : 0 < l α := by
    have h₁ := hl k z U₀ ⟨u⟩ α
    have h₂ := hU₀ α hα
    have h₃ := (Bundle.trivial C.toTwoChartCurve k).euler_eq
    rw [Bundle.h0_trivial] at h₃
    omega
  obtain ⟨s, χ, v₀, hχ, hv₀, hbasis⟩ := exists_weightBasis r₀ hdc fun ψ ↦ -ψ ∈ P.positiveRoots
  have hz' : Function.Surjective z := fun x ↦ ⟨algebraMap k B x, z.commutes x⟩
  choose v hv hpv using fun i ↦ exists_mem_weightRows (TwoChartTorsor.surjective_map_id hz' _) hdc
    (f := p.homOverlap) (u := u.homOverlap) hp.comp (hv₀ i)
  have hχ₀ (i) : χ i ≠ 0 := fun h ↦ (hχ i).1 (neg_eq_zero.2 h)
  have hspan (ψ : Λ) (hψ : -ψ ∈ P.positiveRoots) (w) (hw : w ∈ weightRows r₀.hom _ ψ) :
      ∃ a : Fin s → k, w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₀.cech _ 0) :=
    ⟨(hbasis ψ hψ w hw).choose, by simpa only [hpv] using (hbasis ψ hψ w hw).choose_spec.1.2⟩
  obtain ⟨E, ⟨i⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin s) B))
  choose ξ hξ using fun l ↦ exists_nilpotentDerivation i.homOverlap
    (weightDerivation r hd (hχ₀ l) (hv l))
  obtain ⟨a, haX, haC, hac, -⟩ := exists_scaling_twist r hd hσ hcm hμ htop hχ₀ hv i hξ
  obtain ⟨f, hf, hf₀, hf₁⟩ := exists_mem_smoothIdeal_twist hG hd hz r r₀ hp hu hχ₀ hv
    (fun ψ hψ w hw ↦ by
      by_cases hw₀ : weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ = ⊥
      · rw [hw₀, Submodule.mem_bot] at hw
        exact ⟨0, by simp [hw]⟩
      · obtain h | h | h := mem_positiveRoots_of_weightRows_ne_bot hG r₀.hom hd hw₀
        · exact absurd h hψ
        · obtain ⟨α, rfl⟩ : ∃ α, ψ = -α := ⟨-ψ, (neg_neg ψ).symm⟩
          obtain ⟨ε, l, hl⟩ := exists_isWeightLine_of_mem_roots hG hd (P := P)
            (.inr (P.positiveRoots_subset h))
          have h₁ := hU₀ _ h
          refine ⟨0, ?_⟩
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
          exact hl.mem_range_cech_of_h1_eq_zero hdm r₀
            (Bundle.h1_eq_zero_of_lt_euler (by omega)) hw
        · exact hspan ψ h w hw) i hξ (s := fun _ : Unit ↦ a (-l)) (fun _ _ ↦ hac _ _)
      (fun _ i ↦ ⟨_, haX _ i⟩) fun _ ↦ haC _
  obtain ⟨g₁, hg₁, hg⟩ := exists_forall_sub_sum_mem hdc r r₀ hp hv (q := fun ψ ↦
    -ψ ∈ P.positiveRoots) hspan
  have hfC := eq_C_of_mem_functionWeight (fun i ↦ (hpos _ (hχ i)).trans_eq (map_neg l _))
    (haX _) (haC _) (hf₀ ())
  have hf₂ : z (MvPolynomial.constantCoeff f) = 1 := by
    have h : Ideal.span (Set.range (fun i ↦ .C (c.coord i)) ∪ Set.range MvPolynomial.X) ≤
        RingHom.ker (z.toRingHom.comp (MvPolynomial.constantCoeff (σ := Fin s))) := by
      refine Ideal.span_le.2 ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · simpa using (hz ▸ Ideal.subset_span ⟨i, rfl⟩ : c.coord i ∈ RingHom.ker z)
      · simp
    simpa [sub_eq_zero] using h hf₁
  obtain ⟨D, z', φ, hφ, ⟨h⟩⟩ := exists_deepFamily_of_mem_smoothIdeal hG hd c hinj hpos hmaps r hχ
    hχ₀ hv (g := g₁ * MvPolynomial.constantCoeff f) (z := z)
    (by simp [hg₁, hf₂]) (fun φ hφ T₁ U₁ r₁ p₁ u₁ h₁ ψ hψ ↦ by
      obtain ⟨α, rfl⟩ : ∃ α, ψ = -α := ⟨-ψ, (neg_neg ψ).symm⟩
      obtain ⟨ε, l', hl'⟩ := exists_isWeightLine_of_mem_roots hG hd (P := P) (α := α)
        (.inl (neg_neg α ▸ P.positiveRoots_subset hψ))
      have key (φ : B →ₐ[k] k) (V) (hV : Nonempty (TwoChartTorsor.Hom φ U V)) :
          ((characterBundle V (-α)).h1 : ℤ) =
            l α - (Bundle.trivial C.toTwoChartCurve k).euler := by
        have h₁ := hl k φ V hV (-α)
        have h₂ := hpos _ hψ
        have h₃ := (characterBundle V (-α)).euler_eq
        have h₄ : (characterBundle V (-α)).h0 = 0 := by
          by_contra h
          have h₅ := Bundle.euler_trivial_le h
          rw [map_neg] at h₁
          rw [neg_neg] at h₂
          omega
        rw [map_neg] at h₁
        omega
      have h₀ := hl'.existsUnique_iff_card hdm r₀ hv₀ fun w hw ↦
        (hbasis _ hψ w hw).exists.imp fun _ h ↦ h.2
      refine (hl'.existsUnique_iff_card hdm r₁ (fun i ↦
        map_mem_weightRows (u := u₁.homOverlap) h₁.comp (hv i))
        (hg φ ?_ r₁ p₁ u₁ h₁ _ hψ)).2 ((h₀.1 (hbasis _ hψ)).trans ?_)
      · exact left_ne_zero_of_mul (map_mul φ _ _ ▸ hφ)
      · exact Nat.cast_injective (R := ℤ) ((key z U₀ ⟨u⟩).trans (key φ U₁ ⟨u₁⟩).symm)) i hξ (by
        rw [map_mul, ← hfC]
        exact Ideal.mul_mem_left _ _ hf)
  obtain ⟨q, -⟩ := h.exists_factor (χ := z') (χ' := z) hφ.symm u
  exact ⟨D, z', ⟨q⟩⟩

end Curve

end SatakeTheory.CoarseFunctor
