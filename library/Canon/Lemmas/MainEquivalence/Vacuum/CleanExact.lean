import Canon.Lemmas.MainEquivalence.Vacuum.CleanGrowth

/-!
# Exactness and non-vanishing for a clean intersection

Let the operators of weighted coordinates meet the characteristic variety of a module along an
affine space with coordinates `ξ_j`, for `j` in a set `J` of coordinates of weight at most zero.
Then their Koszul complex has cohomology in one degree only, and this is not zero if and only if the
origin of the affine space lies in the characteristic variety.

## Main results

* `WeightedCoordinates.IsClean.exactAt_koszulComplex`
* `WeightedCoordinates.IsClean.exactAt_neg_card_iff`
-/

noncomputable section

open Koszul

namespace DifferentialFrame.WeightedCoordinates

section Ring

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} {J : Finset (Fin n)} {M : Type*}
  [AddCommGroup M] [Module D M]

theorem IsClean.of_injective [IsNoetherianRing R] (hM : W.IsClean J M) {N : Type*} [AddCommGroup N]
    [Module D N] (f : N →ₗ[D] M) (hf : Function.Injective f) : W.IsClean J N :=
  ⟨hM.weight_nonpos, fun P hP => hM.partnerSymbol_mem P
    (characteristicPrimes_subset_of_injective f hf hP), fun P hP => hM.symbol_mem P
      (characteristicPrimes_subset_of_injective f hf hP)⟩

theorem IsClean.of_surjective (hM : W.IsClean J M) {N : Type*} [AddCommGroup N] [Module D N]
    (f : M →ₗ[D] N) (hf : Function.Surjective f) : W.IsClean J N :=
  ⟨hM.weight_nonpos, fun P hP => hM.partnerSymbol_mem P
    (characteristicPrimes_subset_of_surjective f hf hP), fun P hP => hM.symbol_mem P
      (characteristicPrimes_subset_of_surjective f hf hP)⟩

variable [Module A M] [IsScalarTower A D M]

/-- A Koszul complex is exact if those of the finitely generated submodules are. -/
theorem exactAt_koszulComplex_of_finite {m : ℤ} (h : ∀ (N : Submodule D M) [Module.Finite D N],
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd N i))
      W.ofHom_toEnd_comm).ExactAt m) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).ExactAt m := by
  refine (exactAt_koszulComplex_iff _ _ rfl).2 fun a ha => ?_
  let N := Submodule.span D (Set.range a)
  have : Module.Finite D N := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range a))
  obtain ⟨ha, ha'⟩ := mem_cocycles.1 ha
  let b (t : Finset (Fin n)) : N := ⟨a t, Submodule.subset_span ⟨t, rfl⟩⟩
  obtain ⟨c, hc⟩ := (exactAt_koszulComplex_iff _ _ rfl).1 (h N) b (mem_cocycles.2
    ⟨funext fun t => Subtype.ext ((congrFun (deriv_comp N.subtype b) t).symm.trans (congrFun ha t)),
      fun t ht => Subtype.ext (ha' t ht)⟩)
  exact ⟨fun t => N.subtype (c t), (deriv_comp N.subtype c).trans (by rw [hc]; rfl)⟩

/-- The Koszul complex of a submodule is exact if those of the module and, one degree below, of the
quotient are. -/
theorem exactAt_koszulComplex_submodule (N : Submodule D M) {m : ℤ}
    (hM : (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).ExactAt m)
    (hN : (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd (M ⧸ N) i))
      W.ofHom_toEnd_comm).ExactAt (m - 1)) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd N i))
      W.ofHom_toEnd_comm).ExactAt m := by
  refine (exactAt_koszulComplex_iff _ _ rfl).2 fun a ha => ?_
  obtain ⟨ha, ha'⟩ := mem_cocycles.1 ha
  obtain ⟨c, hc⟩ := (exactAt_koszulComplex_iff _ _ rfl).1 hM (fun t => N.subtype (a t))
    (mem_cocycles.2 ⟨(deriv_comp N.subtype a).trans (by rw [ha]; rfl),
      fun t ht => by rw [ha' t ht]; rfl⟩)
  have h1 : deriv (W.toEnd M) (component (R := A) (m + n - 1) c) = fun t => N.subtype (a t) := by
    rw [deriv_component, sub_add_cancel, hc, component_eq_self]
    exact fun t ht => by rw [ha' t ht]; rfl
  obtain ⟨e, he⟩ := (exactAt_koszulComplex_iff _ _ rfl).1 hN
    (fun t => N.mkQ (component (R := A) (m + n - 1) c t)) (mem_cocycles.2
      ⟨(deriv_comp N.mkQ _).trans (by
        rw [h1]
        exact funext fun t => (Submodule.Quotient.mk_eq_zero N).2 (a t).2), fun t ht => by
          rw [component_apply, if_neg (by omega), map_zero]⟩)
  choose e' he' using fun t => N.mkQ_surjective (e t)
  obtain rfl : (fun t => N.mkQ (e' t)) = e := funext he'
  rw [deriv_comp] at he
  have h2 (t : Finset (Fin n)) :
      component (R := A) (m + n - 1) c t - deriv (W.toEnd M) e' t ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact (congrFun he t).symm
  refine ⟨fun t => ⟨_, h2 t⟩, funext fun t => Subtype.ext ?_⟩
  refine (congrFun (deriv_comp N.subtype fun t => ⟨_, h2 t⟩) t).symm.trans ?_
  have h3 := map_sub (deriv (W.toEnd M)) (component (R := A) (m + n - 1) c) (deriv (W.toEnd M) e')
  rw [deriv_deriv (W.commute_toEnd M), sub_zero, h1] at h3
  exact congrFun h3 t

end Ring

section Field

variable {K R D : Type*} [Field K] [CommRing R] [Ring D] [Algebra K R] [Algebra K D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates K} {J : Finset (Fin n)}
  {M : Type*} [AddCommGroup M] [Module K M] [Module D M] [IsScalarTower K D M]
  [Algebra ℚ K] [Module ℚ M] [IsNoetherianRing R]

/-- **Exactness**: the cohomology lives in one degree. -/
theorem IsClean.exactAt_koszulComplex (hM : W.IsClean J M)
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) {m : ℤ} (hm : m ≠ -J.card) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).ExactAt m := by
  have := algebraRat.charZero K
  refine exactAt_koszulComplex_of_finite fun N _ => ?_
  let : Module ℚ N := Module.compHom N ((algebraMap K D).comp (algebraMap ℚ K))
  obtain ⟨ι, hι⟩ := (hM.of_injective N.subtype N.injective_subtype).exists_embedding
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  exact hι.subsingleton_homology_of_finite (iSup_eigenspace_submodule N hE) hm

/-- **Non-vanishing**: the cohomology is zero if and only if the origin is not in the characteristic
variety. -/
theorem IsClean.exactAt_neg_card_iff [Algebra.FiniteType K R] (hΦ : Φ.IsCoordinate K)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    (hM : W.IsClean J M) (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).ExactAt (-J.card) ↔
      ∀ P ∈ Φ.characteristicPrimes M, P.asIdeal ≠ W.origin := by
  have := algebraRat.charZero K
  constructor
  · rintro h P ⟨N, G, hG, hP⟩ hPW
    have := hG.finite
    let : Module ℚ N := Module.compHom N ((algebraMap K D).comp (algebraMap ℚ K))
    let : Module ℚ (M ⧸ N) := Module.compHom (M ⧸ N) ((algebraMap K D).comp (algebraMap ℚ K))
    obtain ⟨ι, hι⟩ := (hM.of_injective N.subtype N.injective_subtype).exists_embedding
    refine hι.not_subsingleton_homology_of_finite hΦ hreg hdim (iSup_eigenspace_submodule N hE)
      (hG.characteristicPrimes_eq ▸ hP) hPW ?_
    rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology]
    exact exactAt_koszulComplex_submodule N h ((hM.of_surjective N.mkQ
      N.mkQ_surjective).exactAt_koszulComplex (iSup_eigenspace_quotient N hE) (by omega))
  · refine fun h => exactAt_koszulComplex_of_finite fun N _ => ?_
    let : Module ℚ N := Module.compHom N ((algebraMap K D).comp (algebraMap ℚ K))
    obtain ⟨ι, hι⟩ := (hM.of_injective N.subtype N.injective_subtype).exists_embedding
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
    exact hι.subsingleton_homology_of_forall_ne (iSup_eigenspace_submodule N hE) (fun P hP =>
      h P (characteristicPrimes_subset_of_injective N.subtype N.injective_subtype hP)) _

end Field

end DifferentialFrame.WeightedCoordinates

end
