import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Canon.Lemmas.RingTheory.RegularLocal.Syzygy
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Regular local rings are factorial

A regular local ring all of whose localisations at primes are regular (which is so for the local
rings of smooth algebras) is factorial. The proof is the one of Auslander and Buchsbaum as
simplified by Kaplansky: for a parameter `x` the ring `R[1/x]` is locally factorial by induction, so
a prime of height one in it is projective; it has a finite free resolution by the syzygy theorem, so
is stably free, hence principal, and Nagata's criterion concludes.

## Main results

* `Ideal.isPrincipal_of_prod_equiv`: a stably free ideal of a domain is principal.
* `Ideal.projective_of_locally_principal`: a locally principal ideal of a domain is projective.
* `IsRegularLocalRing.uniqueFactorizationMonoid`: the theorem.
* `Algebra.Smooth.isRegularRing`, `Algebra.Smooth.uniqueFactorizationMonoid_atPrime`: smooth
  algebras over a field.
-/

universe u

open IsLocalRing

namespace Ideal

variable {S : Type*} [CommRing S] [IsDomain S]

/-- A stably free ideal of a domain is principal: it is spanned by the determinant of the
isomorphism. -/
theorem isPrincipal_of_prod_equiv {P : Ideal S} {p q : ℕ}
    (e : (P × (Fin p → S)) ≃ₗ[S] (Fin q → S)) : P.IsPrincipal := by
  classical
  rcases eq_or_ne P ⊥ with rfl | hP
  · exact bot_isPrincipal
  obtain ⟨a, ha, ha0⟩ := P.ne_bot_iff.1 hP
  let out : (P × (Fin p → S)) →ₗ[S] (Option (Fin p) → S) :=
    LinearMap.pi fun o => o.elim (P.subtype ∘ₗ LinearMap.fst S P _)
      fun i => LinearMap.proj i ∘ₗ LinearMap.snd S P _
  have hout : Function.Injective out := fun v w h =>
    Prod.ext (Subtype.ext (congrFun h none)) (funext fun i => congrFun h (some i))
  let back : P → (Option (Fin p) → S) →ₗ[S] P × (Fin p → S) := fun b =>
    (LinearMap.toSpanSingleton S P b ∘ₗ LinearMap.proj none).prod
      (LinearMap.pi fun i => LinearMap.proj (some i))
  have hback : Function.Injective (back ⟨a, ha⟩) := fun v w h => funext fun o => by
    cases o with
    | none => exact mul_right_cancel₀ ha0 (congrArg (fun z => ((Prod.fst z : P) : S)) h)
    | some i => exact congrFun (congrArg Prod.snd h) i
  have hq : Fintype.card (Fin q) = Fintype.card (Option (Fin p)) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := out ∘ₗ e.symm.toLinearMap)
      (hout.comp e.symm.injective)
    have h2 := LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap ∘ₗ back ⟨a, ha⟩)
      (e.injective.comp hback)
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h1 h2
    exact le_antisymm h1 h2
  let e' := (LinearEquiv.funCongrLeft S S (Fintype.equivOfCardEq hq)).trans e.symm
  let f : (Option (Fin p) → S) →ₗ[S] (Option (Fin p) → S) := out ∘ₗ e'.toLinearMap
  have hmem : LinearMap.det f ∈ P := by
    rw [← LinearMap.det_toMatrix', Matrix.det_apply']
    refine P.sum_mem fun σ _ => P.mul_mem_left _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm none))]
    refine P.mul_mem_right _ ?_
    rw [Equiv.apply_symm_apply, LinearMap.toMatrix'_apply]
    exact (e' (Pi.single (σ.symm none) 1)).1.2
  refine ⟨LinearMap.det f, le_antisymm (fun b hb => ?_) ((span_singleton_le_iff_mem _).2 hmem)⟩
  have hcomp : f ∘ₗ e'.symm.toLinearMap ∘ₗ back ⟨b, hb⟩ =
      Matrix.toLin' (Matrix.diagonal fun o : Option (Fin p) => o.elim b fun _ => 1) := by
    refine LinearMap.ext fun v => funext fun o => ?_
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    cases o with
    | none => exact mul_comm _ _
    | some i => exact (one_mul _).symm
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_toLin', Matrix.det_diagonal,
    Fintype.prod_option] at hdet
  simp only [Option.elim_none, Option.elim_some, Finset.prod_const_one, mul_one] at hdet
  exact mem_span_singleton'.2 ⟨_, (mul_comm _ _).trans hdet⟩

/-- A finitely generated ideal of a domain which is principal near every maximal ideal is
projective. -/
theorem projective_of_locally_principal {P : Ideal S}
    (h : ∀ m : Ideal S, m.IsMaximal → ∃ s ∉ m, ∃ g ∈ P, ∀ b ∈ P, s * b ∈ span {g}) :
    Module.Projective S P := by
  classical
  let J : Set S := {s | ∃ g ∈ P, ∀ b ∈ P, s * b ∈ span {g}}
  have hJ : span J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hne
    obtain ⟨s, hs, g, hg, hb⟩ := h m hm
    exact hs (hle (subset_span ⟨g, hg, hb⟩))
  obtain ⟨T, hTJ, hT⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : S) ∈ span J from hJ ▸ Submodule.mem_top)
  obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hT
  choose g hg hgb using fun s : T => hTJ s.2
  have hex : ∀ s : T, ∃ φ : P →ₗ[S] S, ∀ b : P, φ b * g s = (s : S) * b := fun s => by
    rcases eq_or_ne (g s) 0 with h0 | h0
    · refine ⟨0, fun b => ?_⟩
      have := hgb s b b.2
      rw [h0, span_singleton_zero, mem_bot] at this
      rw [this, h0, mul_zero]
    · choose c hc using fun b : P => mem_span_singleton'.1 (hgb s b b.2)
      refine ⟨{ toFun := c
                map_add' := fun x y => mul_right_cancel₀ h0 ?_
                map_smul' := fun t x => mul_right_cancel₀ h0 ?_ }, hc⟩
      · rw [add_mul, hc, hc, hc, Submodule.coe_add, mul_add]
      · rw [RingHom.id_apply, smul_eq_mul, mul_assoc, hc, hc, Submodule.coe_smul, smul_eq_mul,
          mul_left_comm]
  choose φ hφ using hex
  refine Module.Projective.of_split (LinearMap.pi φ)
    (Fintype.linearCombination S fun s : T => r s • (⟨g s, hg s⟩ : P))
    (LinearMap.ext fun b => Subtype.ext ?_)
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, Fintype.linearCombination_apply,
    LinearMap.id_apply, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
  calc ∑ s : T, φ s b * (r s * g s) = ∑ s : T, (r s * s) * (b : S) :=
        Finset.sum_congr rfl fun s _ => by rw [mul_left_comm, hφ, mul_assoc]
    _ = b := by
      rw [← Finset.sum_mul, Finset.univ_eq_attach, Finset.sum_attach T fun s => r s * s]
      simp only [smul_eq_mul] at hr
      rw [hr, one_mul]

/-- A prime ideal of height one is principal near a prime ideal whose local ring is factorial. -/
theorem exists_mul_mem_span_singleton {T : Type*} [IsNoetherianRing S] [CommRing T] [IsDomain T]
    [Algebra S T] (m : Ideal S) [m.IsPrime] [IsLocalization.AtPrime T m]
    [UniqueFactorizationMonoid T] {P : Ideal S} [P.IsPrime] (hP : P.height = 1) (hPm : P ≤ m) :
    ∃ s ∉ m, ∃ g ∈ P, ∀ b ∈ P, s * b ∈ span {g} := by
  have hdisj : Disjoint (m.primeCompl : Set S) (P : Set S) :=
    Set.disjoint_left.2 fun s hs hsP => hs (hPm hsP)
  have : (P.map (algebraMap S T)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl T P inferInstance hdisj
  obtain ⟨g, hg⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (p := P.map (algebraMap S T))
    ((IsLocalization.height_map_of_disjoint m.primeCompl P hdisj).trans hP))
  obtain ⟨⟨⟨g', hg'⟩, u⟩, hu⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl T).1
    (hg ▸ Submodule.mem_span_singleton_self g : g ∈ P.map (algebraMap S T))
  have hgen : ∀ b ∈ P, ∃ s : S, s ∉ m ∧ s * b ∈ span {g'} := by
    intro b hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hg ▸ mem_map_of_mem _ hb : algebraMap S T b ∈ Submodule.span T {g})
    obtain ⟨⟨d, v⟩, hv⟩ := IsLocalization.surj m.primeCompl c
    refine ⟨u * v, (m.primeCompl).mul_mem u.2 v.2, mem_span_singleton'.2 ⟨d, ?_⟩⟩
    refine IsLocalization.injective T m.primeCompl_le_nonZeroDivisors ?_
    simp only [map_mul, ← hv, ← hc, smul_eq_mul] at hu ⊢
    linear_combination (-(c * algebraMap S T v)) * hu
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian P
  choose s hs hsb using fun b : t => hgen b (ht ▸ Submodule.subset_span b.2)
  refine ⟨∏ b, s b, (m.primeCompl).prod_mem fun b _ => hs b, g', hg', fun b hb => ?_⟩
  suffices P ≤ Submodule.comap (LinearMap.mulLeft S (∏ b, s b)) (span {g'}) from this hb
  rw [← ht, Submodule.span_le]
  intro b hb
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ ⟨b, hb⟩)
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, hc, mul_comm (s _) c,
    mul_assoc]
  exact mul_mem_left _ c (hsb ⟨b, hb⟩)

end Ideal

namespace Module.SyzygiesFree

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- If a submodule of a free module has free syzygies of some order and spans a projective module
over a localisation, then this module is stably free. -/
theorem exists_prod_equiv {M : Submonoid R} (hM : M ≤ nonZeroDivisors R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] {n a : ℕ} {N : Submodule R (Fin a → R)}
    (h : SyzygiesFree R n N)
    (hproj : Module.Projective S
      (Submodule.span S ((fun v i => algebraMap R S (v i)) '' (N : Set (Fin a → R))))) :
    ∃ p q, Nonempty ((Submodule.span S ((fun v i => algebraMap R S (v i)) ''
      (N : Set (Fin a → R))) × (Fin p → S)) ≃ₗ[S] (Fin q → S)) := by
  classical
  have hinj : Function.Injective (algebraMap R S) := IsLocalization.injective S hM
  induction n generalizing a with
  | zero =>
    have : Module.Free R N := h
    let b := Module.finBasis R N
    let Φ : (Fin (Module.finrank R N) → S) →ₗ[S] (Fin a → S) :=
      Fintype.linearCombination S fun j i => algebraMap R S ((b j : Fin a → R) i)
    have hΦ : ∀ c : Fin (Module.finrank R N) → R, Φ (fun j => algebraMap R S (c j)) =
        fun i => algebraMap R S ((∑ j, c j • b j : N).1 i) := fun c => funext fun i => by
      simp [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Algebra.smul_def]
    have hrange : LinearMap.range Φ =
        Submodule.span S ((fun v i => algebraMap R S (v i)) '' (N : Set (Fin a → R))) := by
      rw [Fintype.range_linearCombination]
      refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨j, rfl⟩
        exact ⟨b j, (b j).2, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        rw [← Fintype.range_linearCombination, SetLike.mem_coe, LinearMap.mem_range]
        exact ⟨fun j => algebraMap R S (b.repr ⟨v, hv⟩ j), by rw [hΦ, b.sum_repr]⟩
    have hΦinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun c hc => by
      obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite M c
      choose c' hc' using hd
      have hc0 : (∑ j, c' j • b j : N) = 0 := Subtype.ext <| funext fun i => hinj <| by
        have h1 := congrFun (congrArg Φ (funext hc' : (fun j => algebraMap R S (c' j)) = _)) i
        rw [hΦ] at h1
        have h2 : Φ (fun j => (d : R) • c j) = (d : R) • Φ c := Φ.map_smul_of_tower (d : R) c
        rw [h2, hc, smul_zero] at h1
        simpa using h1
      funext j
      have hj := Fintype.linearIndependent_iff.1 b.linearIndependent c' hc0 j
      have h1 := hc' j
      rw [hj, map_zero, Algebra.smul_def] at h1
      exact ((IsLocalization.map_units S d).mul_right_eq_zero).1 h1.symm
    exact ⟨0, _, ⟨LinearEquiv.prodUnique ≪≫ₗ LinearEquiv.ofEq _ _ hrange.symm ≪≫ₗ
      (LinearEquiv.ofInjective Φ hΦinj).symm⟩⟩
  | succ n ih =>
    obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R N
    let Φ : (Fin k → S) →ₗ[S] (Fin a → S) :=
      Fintype.linearCombination S fun j i => algebraMap R S ((π (Pi.single j 1) : Fin a → R) i)
    have hΦ : ∀ c, Φ (fun j => algebraMap R S (c j)) = fun i => algebraMap R S ((π c).1 i) :=
      fun c => funext fun i => by
        conv_rhs => rw [← (Pi.basisFun R (Fin k)).sum_repr c, map_sum]
        simp [Φ, Fintype.linearCombination_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _
    have hrange : LinearMap.range Φ =
        Submodule.span S ((fun v i => algebraMap R S (v i)) '' (N : Set (Fin a → R))) := by
      rw [Fintype.range_linearCombination]
      refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨j, rfl⟩
        exact ⟨π (Pi.single j 1), (π (Pi.single j 1)).2, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨c, hc⟩ := hπ ⟨v, hv⟩
        rw [← Fintype.range_linearCombination, SetLike.mem_coe, LinearMap.mem_range]
        exact ⟨fun j => algebraMap R S (c j), by rw [hΦ, hc]⟩
    have hker : Submodule.span S ((fun v i => algebraMap R S (v i)) ''
        (LinearMap.ker π : Set (Fin k → R))) = LinearMap.ker Φ := by
      refine le_antisymm (Submodule.span_le.2 ?_) fun c hc => ?_
      · rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ, LinearMap.mem_ker.1 hv]
        simp; rfl
      · obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite M c
        choose c' hc' using hd
        have hdc : (fun j => algebraMap R S (c' j)) = algebraMap R S d • c :=
          funext fun j => by rw [hc', Algebra.smul_def]; rfl
        have hπc : π c' = 0 := Subtype.ext <| funext fun i => hinj <| by
          have h1 := congrFun (congrArg Φ hdc) i
          rw [hΦ, map_smul, LinearMap.mem_ker.1 hc, smul_zero] at h1
          simpa using h1
        refine (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units S d)).1 ?_
        rw [← hdc]
        exact Submodule.subset_span ⟨c', hπc, rfl⟩
    rw [← hrange] at hproj ⊢
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Φ.rangeRestrict LinearMap.id
      Φ.surjective_rangeRestrict
    let ψ : (Fin k → S) →ₗ[S] LinearMap.ker Φ :=
      (LinearMap.id - σ ∘ₗ Φ.rangeRestrict).codRestrict _ fun c => by
        simpa [sub_eq_zero] using (congrArg Subtype.val (LinearMap.congr_fun hσ
          (Φ.rangeRestrict c))).symm
    have hψ : ψ ∘ₗ (LinearMap.ker Φ).subtype = LinearMap.id := by
      refine LinearMap.ext fun c => Subtype.ext ?_
      have : Φ.rangeRestrict c.1 = 0 := Subtype.ext c.2
      simp [ψ, this]
    have : Module.Projective S (LinearMap.ker Φ) :=
      Module.Projective.of_split (LinearMap.ker Φ).subtype ψ hψ
    obtain ⟨p, q, ⟨e⟩⟩ := ih (h k π hπ) (hker ▸ this)
    let split : (LinearMap.ker Φ × LinearMap.range Φ) ≃ₗ[S] (Fin k → S) :=
      LinearEquiv.ofLinearMap ((LinearMap.ker Φ).subtype.coprod σ) (ψ.prod Φ.rangeRestrict)
        (LinearMap.ext fun c => by simp [ψ])
        (LinearMap.ext fun c => by
          have h1 : Φ.rangeRestrict c.1.1 = 0 := Subtype.ext c.1.2
          have h2 : Φ.rangeRestrict (σ c.2) = c.2 := LinearMap.congr_fun hσ c.2
          refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [ψ, h1, h2])
    exact ⟨q, k + p, ⟨(LinearEquiv.refl S _).prodCongr
      (e.symm ≪≫ₗ (LinearEquiv.ofEq _ _ hker).prodCongr (LinearEquiv.refl S _)) ≪≫ₗ
      (LinearEquiv.prodAssoc S _ _ _).symm ≪≫ₗ
      ((LinearEquiv.prodComm S _ _ ≪≫ₗ split).prodCongr (LinearEquiv.refl S _)) ≪≫ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin p) S S).symm ≪≫ₗ
      LinearEquiv.funCongrLeft S S finSumFinEquiv.symm⟩⟩

end Module.SyzygiesFree

/-- A localisation of a regular ring is regular. -/
theorem IsRegularRing.of_isLocalization {R : Type*} [CommRing R] [IsRegularRing R]
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsRegularRing S := by
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  refine isRegularRing_iff.2 fun p hp => ?_
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime p) p
  have := isRegularRing_iff.1 ‹IsRegularRing R› (p.comap (algebraMap R S))
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (p.comap (algebraMap R S)).primeCompl (Localization.AtPrime (p.comap (algebraMap R S)))
    (Localization.AtPrime p)).toRingEquiv

namespace IsRegularLocalRing

/-- **A regular local ring with regular localisations is factorial.** -/
theorem uniqueFactorizationMonoid (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [IsRegularRing R] [IsDomain R] : UniqueFactorizationMonoid R := by
  suffices h : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsRegularRing R]
      [IsDomain R], (maximalIdeal R).spanFinrank = n → UniqueFactorizationMonoid R from
    h _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R _ _ _ _ hn
  rcases eq_or_ne (maximalIdeal R) ⊥ with hbot | hbot
  · let _ := (isField_iff_maximalIdeal_eq.2 hbot).toField
    infer_instance
  obtain ⟨x, hx, hx2⟩ : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 :=
    SetLike.not_le_iff_exists.1 fun h => hbot <|
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
        (maximalIdeal R).fg_of_isNoetherianRing (by rwa [smul_eq_mul, ← pow_two])
        (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have hprime : Prime x := by
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    have := (quotient_span_singleton_of_notMem_sq hx hx2).1
    have := IsRegularLocalRing.isDomain (R ⧸ Ideal.span {x})
    exact (Ideal.span_singleton_prime hx0).1 ((Ideal.Quotient.isDomain_iff_prime _).1 this)
  let S := Localization.Away x
  rw [UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime hprime S]
  have hM : Submonoid.powers x ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hprime.ne_zero
  have : IsDomain S := IsLocalization.Away.isDomain S hprime.ne_zero
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
  have : IsRegularRing S := IsRegularRing.of_isLocalization (Submonoid.powers x) S
  rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
  intro P _ hP
  -- `P` is locally principal, by induction
  have hloc : ∀ m : Ideal S, m.IsMaximal → ∃ s ∉ m, ∃ g ∈ P, ∀ b ∈ P, s * b ∈ Ideal.span {g} := by
    intro m hm
    by_cases hPm : P ≤ m
    · let T := Localization.AtPrime m
      have : IsRegularLocalRing T := isRegularRing_iff.1 inferInstance m
      have : IsRegularRing T := IsRegularRing.of_isLocalization m.primeCompl T
      have : IsDomain T := IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
      have hlt : (maximalIdeal T).spanFinrank < n := by
        have h1 : ((maximalIdeal T).spanFinrank : WithBot ℕ∞) =
            (m.comap (algebraMap R S)).height := by
          rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
            IsLocalization.AtPrime.ringKrullDim_eq_height m T,
            ← IsLocalization.height_under (Submonoid.powers x), Ideal.under_def]
        have h2 : m.comap (algebraMap R S) < maximalIdeal R := by
          refine lt_of_le_of_ne (le_maximalIdeal (Ideal.comap_ne_top _ hm.ne_top)) fun h => ?_
          exact hm.ne_top (m.eq_top_of_isUnit_mem (show algebraMap R S x ∈ m from
            Ideal.mem_comap.1 (h ▸ hx)) (IsLocalization.Away.algebraMap_isUnit x))
        have h3 := Ideal.height_strict_mono_of_isPrime h2
        have h4 : ((maximalIdeal R).height : WithBot ℕ∞) = (n : ℕ) := by
          rw [maximalIdeal_height_eq_ringKrullDim, ← IsRegularLocalRing.spanFinrank_maximalIdeal,
            hn]
        have h3' := WithBot.coe_lt_coe.2 h3
        rw [← h1, h4] at h3'
        exact_mod_cast h3'
      have := ih _ hlt T rfl
      exact Ideal.exists_mul_mem_span_singleton (T := T) m hP hPm
    · obtain ⟨g, hg, hgm⟩ := SetLike.not_le_iff_exists.1 hPm
      exact ⟨g, hgm, g, hg, fun b _ =>
        Ideal.mem_span_singleton'.2 ⟨b, mul_comm _ _⟩⟩
  have := Ideal.projective_of_locally_principal hloc
  -- `P` is spanned by an ideal of `R`, whose syzygies are free
  let N : Submodule R (Fin 1 → R) :=
    Submodule.comap (LinearMap.proj 0 : (Fin 1 → R) →ₗ[R] R) (P.comap (algebraMap R S))
  let e : (Fin 1 → S) ≃ₗ[S] S := LinearEquiv.funUnique (Fin 1) S S
  have hspan : Submodule.span S ((fun v i => algebraMap R S (v i)) '' (N : Set (Fin 1 → R))) =
      Submodule.comap e.toLinearMap P := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact hv
    · obtain ⟨⟨r, d⟩, hr⟩ := IsLocalization.surj (Submonoid.powers x) (w 0)
      have hrP : algebraMap R S r ∈ P := hr ▸ P.mul_mem_right _ hw
      refine (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units S d)).1 ?_
      refine Submodule.subset_span ⟨fun _ => r, hrP, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul]
      dsimp only at hr ⊢
      rw [← hr, mul_comm]
  let eP : Submodule.span S ((fun v i => algebraMap R S (v i)) '' (N : Set (Fin 1 → R))) ≃ₗ[S] P :=
    (e.submoduleMap _).trans (LinearEquiv.ofEq _ _ (by
      rw [hspan, Submodule.map_comap_eq_of_surjective e.surjective]))
  obtain ⟨p, q, ⟨E⟩⟩ := Module.SyzygiesFree.exists_prod_equiv hM S
    (IsRegularLocalRing.syzygiesFree R N) (Module.Projective.of_equiv eP.symm)
  exact Ideal.isPrincipal_of_prod_equiv ((eP.symm.prodCongr (LinearEquiv.refl S _)).trans E)

end IsRegularLocalRing

namespace Algebra.Smooth

variable (k : Type*) [Field k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A]

include k in
/-- A smooth algebra over a field is a regular ring. -/
theorem isRegularRing : IsRegularRing A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine isRegularRing_iff.2 fun p hp => ?_
  exact Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨p, hp⟩
    (by rw [Algebra.smoothLocus_eq_univ_iff.2 inferInstance]; trivial)

include k in
/-- The local rings of a smooth algebra over a field are factorial. -/
theorem uniqueFactorizationMonoid_atPrime (p : Ideal A) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] :
    UniqueFactorizationMonoid (Localization.AtPrime p) := by
  have := isRegularRing k A
  have : IsRegularLocalRing (Localization.AtPrime p) := isRegularRing_iff.1 this p
  have : IsRegularRing (Localization.AtPrime p) := IsRegularRing.of_isLocalization p.primeCompl _
  exact IsRegularLocalRing.uniqueFactorizationMonoid (Localization.AtPrime p)

end Algebra.Smooth
