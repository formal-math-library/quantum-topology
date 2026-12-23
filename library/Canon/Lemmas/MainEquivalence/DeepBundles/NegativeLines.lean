import Canon.Lemmas.MainEquivalence.DeepBundles.InverseMaps
import Canon.Lemmas.MainEquivalence.DeepBundles.LineOrders
import Canon.Lemmas.MainEquivalence.DeepBundles.PointMembers
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalPointNear
import Canon.Lemmas.MainEquivalence.PrincipalSteps.ReducedCohomology
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.MainEquivalence.Transversality.RationalPoints
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# Lines of negative degree over a bundle for a torus

Over the ground field a sum of lines of negative degree has no global sections. So if the lines of
the roots outside a Levi subgroup have negative degree on a bundle for the maximal torus, then the
coordinates of the radical of the parabolic subgroup have no sections on it.

## Main results

* `MainEquivalence.sections_eq_bot_of_hasFibreDegree`: sums of lines of negative degree.
* `MainEquivalence.sections_matrix_eq_bot`: the coordinates of a radical.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry AlgebraicSet ClassicalLanglands ClassicalLanglands.BunG CurveField
open HopfAlgebra LanglandsTheory.BunPicard LanglandsSpectral PositiveGradedBialgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open ClassicalLanglands.BunG.TwoChartTorsor (RationalPoint)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.MainEquivalence (isFunctionField_ofOverlap)
open SatakeTheory.Parabolic

namespace MainEquivalence

attribute [local instance] finiteType_addMonoidAlgebra

variable {k Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- **Lines of negative degree** of a torsor under a split torus have no sections. -/
theorem sections_eq_bot_of_forall_ord {F : Type u} [Field F] [Algebra k F] [IsCurveField k F]
    {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
    {W : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} {d : Λ →+ ℤ}
    (hd : ∀ (s : W.RationalPoint ψ) (t : Place k F → Multiplicative Λ →* F),
      {x | t x ≠ 1}.Finite → (∀ x, (s.act (torusPoint (AlgHom.id k _) (t x))).IsRegularAt x) →
        ∀ χ, ∑ᶠ x, ord x (t x (.ofAdd χ)) = -d χ) {n : ℕ}
    {c : Fin n → Fin n → AddMonoidAlgebra k Λ} {χ : Fin n → Λ}
    (hc : ∀ i j, c i j = if i = j then .single (-χ i) 1 else 0) (hχ : ∀ i, d (χ i) < 0) :
    W.sections c 0 = ⊥ := by
  classical
  have := connectedSpace_addMonoidAlgebra k Λ
  have := smooth_of_charZero (k := k) (H := AddMonoidAlgebra k Λ)
  obtain ⟨s, g, hg⟩ := TwoChartTorsor.exists_rationalPoint_forall_isRegularAt hψ
    (isReductive_addMonoidAlgebra k Λ) W
  let g' (x) : Points k (AddMonoidAlgebra k Λ) F := if s.IsRegularAt x then 1 else g x
  have hg' (x) : (s.act (g' x)).IsRegularAt x := by
    by_cases hx : s.IsRegularAt x
    · rwa [show g' x = 1 from if_pos hx, RationalPoint.IsRegularAt,
        show (s.act 1).eval = s.eval from W.P.act_one _]
    · rw [show g' x = g x from if_neg hx]
      exact hg x
  let t (x) : Multiplicative Λ →* F := (pointHom (g' x) : AddMonoidAlgebra k Λ →* F).comp
    (AddMonoidAlgebra.of k Λ)
  have ht (x) : torusPoint (AlgHom.id k _) (t x) = g' x :=
    Points.toAlgHom_injective (AddMonoidAlgebra.algHom_ext (fun χ ↦
      (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul k _)) (Subsingleton.elim _ _))
  have hfin : {x | t x ≠ 1}.Finite := s.finite_setOf_not_isRegularAt.subset fun x hx h ↦ hx <| by
    refine MonoidHom.ext fun χ ↦ ?_
    change pointHom (g' x) (AddMonoidAlgebra.of k Λ χ) = 1
    rw [show g' x = 1 from if_pos h, pointHom_one]
    simp
  have hc' : FDComod.IsComatrix (k := k) c := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [hc]
      split_ifs with h
      · subst h
        refine Eq.trans (by simp [hc]) (Finset.sum_eq_single i (fun l _ hl ↦ ?_) (by simp)).symm
        rw [hc, if_neg hl.symm, zero_tmul]
      · rw [map_zero]
        refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
        rw [hc, hc]
        split_ifs <;> simp_all
    · rw [hc]
      split_ifs <;> simp
  refine TwoChartTorsor.sections_eq_bot_of_triangular (deg := fun _ ↦ 0) hψ hc' hg'
    (fun x p q h ↦ .inl (by_contra fun hpq ↦ h (by rw [hc, if_neg hpq, map_zero]))) fun p ↦ ?_
  have h := hd s t hfin (fun x ↦ (ht x).symm ▸ hg' x) (-χ p)
  have h' (x) : pointHom (g' x) (c p p) = t x (.ofAdd (-χ p)) := by
    rw [hc, if_pos rfl]
    rfl
  simp only [h']
  rw [h, map_neg, zero_mul, neg_neg, zero_add]
  exact hχ p

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {P : BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- A weight of the Lie algebra is a positive root if a dominant cocharacter is positive on it. -/
theorem mem_positiveRoots_of_isHomogeneous (hH : IsReductive k H) (hl : P.IsDominant l)
    {ξ : PointDerivation k H} (h₀ : ξ ≠ 0) {y : Λ} (h : IsHomogeneous (innerAction P.torus) ξ y)
    (hy : 0 < l y) : y ∈ P.positiveRoots := by
  obtain ⟨ι, _, D, b, R, hD, -, -, _, -, -, -, -, -, hb⟩ := P.exists_cellDatum hH
  rw [← hD] at h
  obtain rfl | ⟨i, rfl⟩ := D.eq_zero_or_exists_root_eq h₀ h
  · exact absurd (map_zero l) hy.ne'
  · refine hb.ge ⟨i, by_contra fun hi ↦ ?_, rfl⟩
    have h' := hl _ (hb.ge ⟨_, (RootPairing.Base.IsPos.neg_iff_not b i).2 hi, rfl⟩)
    change 0 ≤ l (D.P.root (D.P.reflectionPerm i i)) at h'
    rw [D.P.root_reflectionPerm, D.P.reflection_apply_self, map_neg] at h'
    omega

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)]

/-- **Lines of negative degree** of a bundle for a split torus have no sections. -/
theorem sections_eq_bot_of_hasFibreDegree
    {V : BunPoint X ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (.of k)))}
    (hk : Function.Bijective (algebraMap k V.algebra)) {d : Λ →+ ℤ}
    (hd : ∀ χ, HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) (d χ)) {n : ℕ}
    {c : Fin n → Fin n → AddMonoidAlgebra k Λ} {χ : Fin n → Λ}
    (hc : ∀ i j, c i j = if i = j then .single (-χ i) 1 else 0) (hχ : ∀ i, d (χ i) < 0) :
    (restriction C V).family.sections c 0 = ⊥ := by
  have h₁ := exists_algHom_bijective hk
  obtain ⟨f, hf⟩ := h₁
  have h₂ := (restriction C V).family.exists_hom f
  obtain ⟨W, ⟨w⟩⟩ := h₂
  have hψ := isFunctionField_ofOverlap C
  exact w.sections_eq_bot hf.1 (sections_eq_bot_of_forall_ord hψ
    (fun s t ht hs χ ↦ finsum_ord_eq_of_hasFibreDegree hψ w (hd χ) ht hs) hc hχ)

variable [Algebra.FiniteType k H]

/-- **The coordinates of the radical of a parabolic subgroup** have no sections on a bundle for the
maximal torus if the lines of the roots outside the Levi subgroup have negative degree. -/
theorem sections_matrix_eq_bot (hH : IsReductive k H) (hl : P.IsDominant l)
    {V : BunPoint X P.torusGroup} (hk : Function.Bijective (algebraMap k V.algebra)) {d : Λ →+ ℤ}
    (hd : ∀ χ, HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) (d χ))
    (hα : ∀ α ∈ P.positiveRoots, 0 < l α → d α < 0)
    (𝒞 : TwistedCoordinates (inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal (innerAction P.torus) l)) (leviHom (innerAction P.torus) l))
    (e : 𝒞.Level) : (restriction C V).family.sections
      (fun i j ↦ (leviBorelTorus hH P l).torus (𝒞.matrix e i j)) 0 = ⊥ := by
  classical
  have h₁ := exists_homogeneous_basis (innerAction P.torus)
  obtain ⟨n, b, y, hb⟩ := h₁
  have h₂ : ∃ c : Fin n → Fin n → H, ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j :=
    ⟨_, FDComod.coact_basis (adjointComodule k H) b⟩
  obtain ⟨c, hc⟩ := h₂
  have h₃ : ∃ (m : ℕ) (s : Fin m → Fin n), Function.Injective s ∧
      ∀ i, i ∈ Set.range s ↔ 0 < l (y i) :=
    ⟨_, _, Subtype.val_injective.comp (Fintype.equivFin {i // 0 < l (y i)}).symm.injective,
      fun i ↦ ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((Fintype.equivFin _).symm j).2,
        fun h ↦ ⟨Fintype.equivFin _ ⟨i, h⟩, by simp⟩⟩⟩
  obtain ⟨m, s, hs, hr⟩ := h₃
  let Q := leviBorelTorus hH P l
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_finiteType.1 inferInstance
  let V' : BunPoint X (leviGroup (innerAction P.torus) l) :=
    (inducedFunctor X (groupMap Q.torus)).obj V
  have h₄ : Nonempty (FamilyAlong Q.torus (restriction C V').family (restriction C V).family) :=
    nonempty_familyAlong_inducedFunctor (restriction C V) (restriction C V')
  obtain ⟨r⟩ := h₄
  refine (r.sections_eq_bot_iff (𝒞.isComatrix e)).2 ?_
  refine 𝒞.sections_eq_bot (eq_one_of_mapTwisted_eq hb hc hs hr ?_) e
  refine (r.sections_eq_bot_iff ?_).1 ?_
  · have hcm : FDComod.IsComatrix (k := k) c :=
      FDComod.eq_coeff (adjointComodule k H) b hc ▸ FDComod.isComatrix_coeff _ _
    exact hcm.transpose_antipode.map_of_injective (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) l)) hs fun p q hq ↦ Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span ⟨_, by
          have h₁ := (hr (s p)).1 ⟨p, rfl⟩
          have h₂ := mt (hr q).2 hq
          rw [map_sub]
          omega, antipode_mem_grading _ (mem_grading_sub hb hc q (s p))⟩)
  · refine sections_eq_bot_of_hasFibreDegree C hk hd (χ := y ∘ s) (fun i j ↦ ?_) fun i ↦ ?_
    · change P.torus (antipode k (c (s j) (s i))) = _
      rw [map_antipode, apply_coeff hb hc]
      rcases eq_or_ne i j with rfl | hij
      · simp [AddMonoidAlgebra.antipode_single]
      · rw [if_neg (hs.ne hij.symm), if_neg hij, map_zero]
    · exact hα _ (mem_positiveRoots_of_isHomogeneous hH hl (b.ne_zero _) (hb _) ((hr _).1 ⟨i, rfl⟩))
        ((hr _).1 ⟨i, rfl⟩)

end MainEquivalence

end
