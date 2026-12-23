/-
A commutative Hopf algebra inside a finitely generated domain is finitely generated.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Finite generation of a Hopf algebra inside a finitely generated domain

Let `H` be a commutative Hopf algebra over a field embedded in a finitely generated domain `R`.
As `R ⊗ R` is Noetherian, a finitely generated Hopf subalgebra `A` already gives all the
differences `h ⊗ 1 - 1 ⊗ h`, so every element of `H` is a fraction of elements of `A`.  The
denominators of the elements of a coideal form an ideal of `A` that is stable under the coproduct,
so it contains `1` and `H = A`.

## Main results

* `ShortProofs.GoodLocus.exists_fg_closed`.
* `ShortProofs.GoodLocus.finiteType_of_injective`.
-/

noncomputable section

open TensorProduct Coalgebra HopfAlgebra

namespace ShortProofs.GoodLocus

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Every element lies in a finite-dimensional left coideal. -/
theorem exists_finite_coideal (h : H) :
    ∃ W : Submodule k H, FiniteDimensional k W ∧ h ∈ W ∧
      ∀ w ∈ W, comul w ∈ LinearMap.range (W.subtype.lTensor H) := by
  classical
  let b := Module.Basis.ofVectorSpace k H
  set y := equivFinsuppOfBasisLeft b (comul h) with hy
  have hΔ : comul (R := k) h = ∑ i ∈ y.support, b i ⊗ₜ[k] y i := by
    conv_lhs => rw [← (equivFinsuppOfBasisLeft b).symm_apply_apply (comul h), ← hy,
      equivFinsuppOfBasisLeft_symm_apply]
    rfl
  set W := Submodule.span k (y '' (y.support : Set _)) with hW
  have hyW : ∀ i ∈ y.support, y i ∈ W := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  refine ⟨W, FiniteDimensional.span_of_finite k ((Finset.finite_toSet _).image _), ?_, ?_⟩
  · have h1 := congrArg (fun z => TensorProduct.lid k H (counit.rTensor H z)) hΔ
    simp only [rTensor_counit_comul, map_sum, LinearMap.rTensor_tmul, lid_tmul, one_smul] at h1
    rw [h1]
    exact W.sum_mem fun i hi => W.smul_mem _ (hyW i hi)
  · intro w hw
    suffices W ≤ (LinearMap.range (W.subtype.lTensor H)).comap (comul (R := k)) from this hw
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have h1 := congrArg (fun z => (b.coord j).rTensor (H ⊗[k] H) z) (coassoc_apply (R := k) h)
    have h2 := congrArg (fun z => TensorProduct.lid k (H ⊗[k] H) z) h1
    simp only [hΔ, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, lid_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self] at h2
    have h3 : ∑ i ∈ y.support, Finsupp.single i (1 : k) j • comul (R := k) (y i) =
        comul (R := k) (y j) := by
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [Finsupp.single_eq_of_ne (Ne.symm hij),
        zero_smul]) (fun hn => absurd hj hn), Finsupp.single_eq_same, one_smul]
    rw [h3] at h2
    rw [SetLike.mem_coe, Submodule.mem_comap, ← h2]
    refine Submodule.sum_mem _ fun i hi => ?_
    have key : ∀ z : H ⊗[k] H, TensorProduct.lid k (H ⊗[k] H)
        ((b.coord j).rTensor (H ⊗[k] H) (TensorProduct.assoc k H H H (z ⊗ₜ[k] y i))) ∈
          LinearMap.range (W.subtype.lTensor H) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        rw [add_tmul, map_add, map_add, map_add]
        exact Submodule.add_mem _ hu hv
      | tmul u v =>
        rw [assoc_tmul, LinearMap.rTensor_tmul, lid_tmul]
        exact Submodule.smul_mem _ _ ⟨v ⊗ₜ[k] ⟨y i, hyW i hi⟩, rfl⟩
    exact key _

/-- Every element is a combination of the entries of a finite square array that the coproduct
multiplies as matrices. -/
theorem exists_comul_matrix (h : H) :
    ∃ (n : ℕ) (c : Fin n → Fin n → H), h ∈ Submodule.span k (Set.range fun p : Fin n × Fin n =>
      c p.1 p.2) ∧ ∀ i j, comul (R := k) (c i j) = ∑ l, c i l ⊗ₜ[k] c l j := by
  classical
  obtain ⟨W, hWfin, hW, hΔ⟩ := exists_finite_coideal (k := k) h
  let b := Module.finBasis k W
  choose t ht using fun i => hΔ (b i : H) (b i).2
  let c : Fin _ → Fin _ → H := fun i j => equivFinsuppOfBasisRight b (t i) j
  have hb : ∀ i, comul (R := k) (b i : H) = ∑ j, c i j ⊗ₜ[k] (b j : H) := fun i => by
    rw [← ht i]
    conv_lhs => rw [← (equivFinsuppOfBasisRight b).symm_apply_apply (t i),
      equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [c, map_sum]
  refine ⟨_, c, ?_, fun i j => ?_⟩
  · have hbi : ∀ i, (b i : H) ∈ Submodule.span k (Set.range fun p : _ × _ => c p.1 p.2) := by
      intro i
      have h1 := congrArg (fun z => TensorProduct.rid k H (counit.lTensor H z)) (hb i)
      simp only [lTensor_counit_comul, map_sum, LinearMap.lTensor_tmul, rid_tmul, one_smul] at h1
      rw [h1]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(i, j), rfl⟩)
    have h1 : h = ∑ i, b.repr ⟨h, hW⟩ i • (b i : H) := by
      have h2 := congrArg W.subtype (b.sum_repr ⟨h, hW⟩)
      rw [map_sum] at h2
      exact h2.symm
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbi i)
  · obtain ⟨ω, hω⟩ := LinearMap.exists_extend (b.coord j)
    have hωb : ∀ l, ω (b l : H) = if l = j then 1 else 0 := fun l => by
      rw [show ω (b l : H) = (ω ∘ₗ W.subtype) (b l) from rfl, hω, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
    let T : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      ((TensorProduct.rid k H).toLinearMap ∘ₗ ω.lTensor H).lTensor H
    have h1 := congrArg T (coassoc_apply (R := k) (b i : H))
    have hkey : ∀ (z : H ⊗[k] H) (w : H),
        T (TensorProduct.assoc k H H H (z ⊗ₜ[k] w)) = ω w • z := fun z w => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [add_tmul, map_add, map_add, hu, hv, smul_add]
      | tmul u v => simp [T, smul_tmul', tmul_smul]
    simp only [hb, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hkey, hωb,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [T, map_sum, hωb]

/-- **A finite set lies in a finitely generated Hopf subalgebra.** -/
theorem exists_fg_closed (s : Finset H) :
    ∃ A : Subalgebra k H, A.FG ∧ (∀ h ∈ s, h ∈ A) ∧
      (∀ a ∈ A, comul a ∈ (Algebra.TensorProduct.map A.val A.val).range) ∧
      ∀ a ∈ A, antipode k a ∈ A := by
  classical
  choose n c hc hΔ using exists_comul_matrix (k := k) (H := H)
  let S : Set H := ⋃ h ∈ s, (Set.range fun p : Fin (n h) × Fin (n h) => c h p.1 p.2) ∪
    Set.range fun p : Fin (n h) × Fin (n h) => antipode k (c h p.1 p.2)
  let A := Algebra.adjoin k S
  have hS : ∀ h ∈ s, ∀ i j, c h i j ∈ A ∧ antipode k (c h i j) ∈ A := fun h hh i j =>
    ⟨Algebra.subset_adjoin (Set.mem_biUnion hh (Or.inl ⟨(i, j), rfl⟩)),
      Algebra.subset_adjoin (Set.mem_biUnion hh (Or.inr ⟨(i, j), rfl⟩))⟩
  refine ⟨A, Subalgebra.fg_def.2 ⟨S, Set.Finite.biUnion s.finite_toSet fun h _ =>
    (Set.finite_range _).union (Set.finite_range _), rfl⟩, fun h hh => ?_, ?_, ?_⟩
  · exact (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact (hS h hh p.1 p.2).1) :
      Submodule.span k (Set.range fun p : Fin (n h) × Fin (n h) => c h p.1 p.2) ≤
        Subalgebra.toSubmodule A) (hc h)
  · intro a ha
    suffices A ≤ (Algebra.TensorProduct.map A.val A.val).range.comap
      (Bialgebra.comulAlgHom k H) from this ha
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨h, hh, hx⟩ := Set.mem_iUnion₂.1 hx
    change comul x ∈ (Algebra.TensorProduct.map A.val A.val).range
    have hmk : ∀ u v : H, u ∈ A → v ∈ A →
        u ⊗ₜ[k] v ∈ (Algebra.TensorProduct.map A.val A.val).range :=
      fun u v hu hv => ⟨(⟨u, hu⟩ : A) ⊗ₜ[k] (⟨v, hv⟩ : A), rfl⟩
    rcases hx with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · rw [hΔ]
      exact sum_mem fun l _ => hmk _ _ (hS h hh i l).1 (hS h hh l j).1
    · rw [Hopf.comul_antipode_eq_sum _ _ _ (hΔ h i j)]
      exact sum_mem fun l _ => hmk _ _ (hS h hh l j).2 (hS h hh i l).2
  · intro a ha
    suffices A ≤ A.comap (antipodeAlgHom k H) from this ha
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨h, hh, hx⟩ := Set.mem_iUnion₂.1 hx
    change antipode k x ∈ A
    rcases hx with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · exact (hS h hh i j).2
    · rw [Hopf.antipode_antipode_of_comm]
      exact (hS h hh i j).1

/-- The antipode undoes the first leg of the coproduct: `∑ (S w₁ ⊗ 1) Δ w₂ = 1 ⊗ w`. -/
theorem antipode_comul_galois (w : H) :
    TensorProduct.lift ((LinearMap.mul k (H ⊗[k] H)).compl₁₂
      ((TensorProduct.mk k H H).flip 1 ∘ₗ antipode k) comul) (comul w) = (1 : H) ⊗ₜ[k] w := by
  set P : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).rTensor H
  have hP : ∀ z : H ⊗[k] H, TensorProduct.lift ((LinearMap.mul k (H ⊗[k] H)).compl₁₂
      ((TensorProduct.mk k H H).flip 1 ∘ₗ antipode k) comul) z =
        P ((TensorProduct.assoc k H H H).symm (comul.lTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      rw [lift.tmul, LinearMap.lTensor_tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
      generalize comul (R := k) y = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [mul_add, tmul_add, map_add, map_add, hu, hv]
      | tmul p q => simp [P]
  rw [hP, coassoc_symm_apply]
  have h1 : P (comul.rTensor H (comul w)) =
      ((Algebra.linearMap k H) ∘ₗ counit).rTensor H (comul w) := by
    rw [show P (comul.rTensor H (comul w)) = (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H ∘ₗ
      comul).rTensor H (comul w) by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.comp_assoc]]
    rw [mul_antipode_rTensor_comul]
  rw [h1, LinearMap.rTensor_comp, LinearMap.comp_apply, rTensor_counit_comul,
    LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra k R]

/-- An element with the same two images in `R ⊗ R`, modulo those of `A`, is a fraction of
elements of `A`. -/
theorem exists_mul_mem (ι : H →ₐ[k] R) (hι : Function.Injective ι) (A : Subalgebra k H) {h : H}
    (hh : ι h ⊗ₜ[k] 1 - 1 ⊗ₜ[k] ι h ∈
      Ideal.span ((fun a => ι a ⊗ₜ[k] (1 : R) - 1 ⊗ₜ[k] ι a) '' (A : Set H))) :
    ∃ b ∈ A, b ≠ 0 ∧ b * h ∈ A := by
  classical
  let K := FractionRing R
  let j : H →ₐ[k] K := (IsScalarTower.toAlgHom k R K).comp ι
  have hj : Function.Injective j := (IsFractionRing.injective R K).comp hι
  let L := IntermediateField.adjoin k (j '' (A : Set H))
  let Φ : R ⊗[k] R →ₐ[k] K ⊗[L] K :=
    Algebra.TensorProduct.lift
      (((Algebra.TensorProduct.includeLeft : K →ₐ[L] K ⊗[L] K).restrictScalars k).comp
        (IsScalarTower.toAlgHom k R K))
      (((Algebra.TensorProduct.includeRight : K →ₐ[L] K ⊗[L] K).restrictScalars k).comp
        (IsScalarTower.toAlgHom k R K)) fun _ _ => Commute.all _ _
  have hΦ : ∀ x : H, Φ (ι x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] ι x) = j x ⊗ₜ[L] 1 - 1 ⊗ₜ[L] j x := fun x => by
    simp [Φ, j]
  have hker : Ideal.span ((fun a => ι a ⊗ₜ[k] (1 : R) - 1 ⊗ₜ[k] ι a) '' (A : Set H)) ≤
      RingHom.ker Φ.toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ,
      sub_eq_zero]
    let l : L := ⟨j a, IntermediateField.subset_adjoin k _ ⟨a, ha, rfl⟩⟩
    have h1 : j a = l • (1 : K) := (mul_one _).symm
    rw [h1, smul_tmul]
  have h0 : j h ⊗ₜ[L] 1 - 1 ⊗ₜ[L] j h = 0 := by
    rw [← hΦ]
    exact hker hh
  have hmem : j h ∈ L := by
    by_contra hn
    have hn' : j h ∉ Submodule.span L {(1 : K)} := fun hs => by
      obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 hs
      exact hn (by rw [← hl, show l • (1 : K) = (l : K) * 1 from rfl, mul_one]; exact l.2)
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn' inferInstance
    have h1 : φ 1 = 0 := by
      have h2 : φ 1 ∈ (Submodule.span L {(1 : K)}).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rwa [hφ0, Submodule.mem_bot] at h2
    have h2 := congrArg (fun z => TensorProduct.lid L K (φ.rTensor K z)) h0
    simp [h1] at h2
    exact hφ h2
  obtain ⟨r, hr, t, ht, hrt⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
  rw [← AlgHom.map_adjoin, Algebra.adjoin_eq] at hr ht
  obtain ⟨a, ha, rfl⟩ := hr
  obtain ⟨b, hb, rfl⟩ := ht
  change j h = j a / j b at hrt
  have : Nontrivial H := ι.toRingHom.domain_nontrivial
  by_cases hb0 : b = 0
  · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
    have h3 : h = 0 := hj (by rw [map_zero, hrt, hb0, map_zero, div_zero])
    rw [h3, mul_zero]
    exact zero_mem _
  · refine ⟨b, hb, hb0, ?_⟩
    have h3 : b * h = a := hj (by
      rw [map_mul, hrt, mul_div_cancel₀ _ ((map_ne_zero_iff j hj).2 hb0)])
    rwa [h3]

/-- **A commutative Hopf algebra inside a finitely generated domain is finitely generated.** -/
theorem finiteType_of_injective [Algebra.FiniteType k R] (ι : H →ₐ[k] R)
    (hι : Function.Injective ι) : Algebra.FiniteType k H := by
  classical
  have hft : Algebra.FiniteType k (R ⊗[k] R) :=
    Algebra.FiniteType.trans (S := R) ‹_› (Algebra.FiniteType.baseChange R)
  have hN : IsNoetherianRing (R ⊗[k] R) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨s', hs', hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset
      (Set.range fun a : H => ι a ⊗ₜ[k] (1 : R) - 1 ⊗ₜ[k] ι a)).1
      (IsNoetherian.noetherian (Ideal.span _ : Ideal (R ⊗[k] R)))
  choose pre hpre using fun p : s' => hs' p.2
  obtain ⟨A, hA, hAs, hAΔ, hAS⟩ := exists_fg_closed (k := k) (Finset.univ.image pre)
  have hdiff : ∀ h : H, ι h ⊗ₜ[k] 1 - 1 ⊗ₜ[k] ι h ∈
      Ideal.span ((fun a => ι a ⊗ₜ[k] (1 : R) - 1 ⊗ₜ[k] ι a) '' (A : Set H)) := fun h => by
    refine Ideal.span_mono (s := (s' : Set (R ⊗[k] R))) (fun p hp => ?_) ?_
    · exact ⟨pre ⟨p, hp⟩, hAs _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hpre _⟩
    · change _ ∈ Submodule.span _ _
      rw [← hspan]
      exact Submodule.subset_span ⟨h, rfl⟩
  suffices hall : ∀ h : H, h ∈ A by
    exact ⟨by rw [show (⊤ : Subalgebra k H) = A from (eq_top_iff.2 fun h _ => hall h).symm]
              exact hA⟩
  intro h
  obtain ⟨W, hWfin, hW, hΔ⟩ := exists_finite_coideal (k := k) h
  let b := Module.finBasis k W
  choose d hdA hd0 hdm using fun i => exists_mul_mem ι hι A (hdiff (b i : H))
  -- the denominators of the coideal
  let J : Submodule k H :=
    { carrier := {a | a ∈ A ∧ ∀ w ∈ W, a * w ∈ A}
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, fun w hw => by
        rw [add_mul]; exact add_mem (hx.2 w hw) (hy.2 w hw)⟩
      zero_mem' := ⟨zero_mem _, fun w _ => by rw [zero_mul]; exact zero_mem _⟩
      smul_mem' := fun r x hx => ⟨A.smul_mem hx.1 r, fun w hw => by
        rw [smul_mul_assoc]; exact A.smul_mem (hx.2 w hw) r⟩ }
  have hJmul : ∀ a ∈ A, ∀ x ∈ J, a * x ∈ J := fun a ha x hx =>
    ⟨mul_mem ha hx.1, fun w hw => by rw [mul_assoc]; exact mul_mem ha (hx.2 w hw)⟩
  have hprod : ∏ i, d i ∈ J ∧ (∏ i, d i) ≠ 0 := by
    have : IsDomain H := Function.Injective.isDomain ι hι
    refine ⟨⟨prod_mem fun i _ => hdA i, fun w hw => ?_⟩, Finset.prod_ne_zero_iff.2 fun i _ => hd0 i⟩
    rw [show w = ((⟨w, hw⟩ : W) : H) from rfl, ← b.sum_repr ⟨w, hw⟩]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.mul_sum, mul_smul_comm]
    refine sum_mem fun i _ => A.smul_mem ?_ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_right_comm]
    exact mul_mem (hdm i) (prod_mem fun l _ => hdA l)
  -- the denominators are stable under the coproduct
  have hJΔ : ∀ x ∈ J, ∃ (t : Finset (Module.Free.ChooseBasisIndex k A)) (e : _ → H),
      (∀ i, e i ∈ J) ∧ comul (R := k) x =
        ∑ i ∈ t, (Module.Free.chooseBasis k A i : H) ⊗ₜ[k] e i := by
    intro x hx
    obtain ⟨z, hz⟩ := hAΔ x hx.1
    let B := Module.Free.chooseBasis k A
    set f := equivFinsuppOfBasisLeft B z with hf
    have hzf : comul (R := k) x = ∑ i ∈ f.support, (B i : H) ⊗ₜ[k] (f i : H) := by
      rw [← hz, ← (equivFinsuppOfBasisLeft B).symm_apply_apply z, ← hf,
        equivFinsuppOfBasisLeft_symm_apply]
      simp [Finsupp.sum]
    refine ⟨f.support, fun i => (f i : H), fun i => ⟨(f i).2, fun w hw => ?_⟩, hzf⟩
    -- `∑ x₁ ⊗ x₂ w` lies in `H ⊗ A`
    let Q := (Algebra.TensorProduct.map (AlgHom.id k H) A.val).range
    have hQ : comul x * ((1 : H) ⊗ₜ[k] w) ∈ Q := by
      obtain ⟨u, hu⟩ := hΔ w hw
      rw [← antipode_comul_galois w, ← hu]
      clear hu
      induction u using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero, mul_zero]
        exact zero_mem _
      | add u v hu hv =>
        simp only [map_add, mul_add]
        exact add_mem hu hv
      | tmul p q =>
        have h1 : (antipode k p) ⊗ₜ[k] (1 : H) ∈ Q := ⟨antipode k p ⊗ₜ[k] (1 : A), rfl⟩
        have h2 : comul (R := k) (x * q) ∈ Q := by
          obtain ⟨u, hu⟩ := hAΔ _ (hx.2 q q.2)
          rw [← hu]
          clear hu
          induction u using TensorProduct.induction_on with
          | zero => simp only [map_zero]; exact zero_mem _
          | add u v hu hv => simp only [map_add]; exact add_mem hu hv
          | tmul p q => exact ⟨(p : H) ⊗ₜ[k] q, rfl⟩
        rw [LinearMap.lTensor_tmul, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, mul_left_comm,
          Submodule.subtype_apply, ← Bialgebra.comul_mul]
        exact mul_mem h1 h2
    obtain ⟨ω, hω⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule A) (B.coord i)
    have hωB : ∀ l, ω (B l : H) = if l = i then 1 else 0 := fun l => by
      rw [show ω (B l : H) = (ω ∘ₗ (Subalgebra.toSubmodule A).subtype) (B l) from rfl, hω,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have h1 : TensorProduct.lid k H (ω.rTensor H (comul x * ((1 : H) ⊗ₜ[k] w))) =
        (f i : H) * w := by
      rw [hzf, Finset.sum_mul]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum, LinearMap.rTensor_tmul,
        lid_tmul, hωB, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finsupp.mem_support_iff]
      split_ifs with hi
      · rfl
      · rw [not_not] at hi
        simp [hi]
    rw [← h1]
    obtain ⟨u, hu⟩ := hQ
    rw [← hu]
    clear hu
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact zero_mem _
    | add u v hu hv => simp only [map_add]; exact add_mem hu hv
    | tmul p q => simp [A.smul_mem q.2]
  -- hence they contain `1`
  have hone : (1 : H) ∈ J := by
    by_contra hn
    have hε : ∀ x ∈ J, counit (R := k) x = 0 := fun x hx => by
      by_contra hne
      obtain ⟨t, e, he, hΔx⟩ := hJΔ x hx
      have h1 := congrArg (fun z => LinearMap.mul' k H ((antipode k).rTensor H z)) hΔx
      simp only [mul_antipode_rTensor_comul_apply, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, Algebra.algebraMap_eq_smul_one] at h1
      refine hn ((Submodule.smul_mem_iff J hne).1 ?_)
      rw [h1]
      exact J.sum_mem fun i _ => hJmul _ (hAS _ (Subtype.prop _)) _ (he i)
    obtain ⟨t, e, he, hΔx⟩ := hJΔ _ hprod.1
    have h1 := congrArg (fun z => TensorProduct.rid k H (counit.lTensor H z)) hΔx
    simp only [lTensor_counit_comul, map_sum, LinearMap.lTensor_tmul, rid_tmul, one_smul,
      hε _ (he _), zero_smul, Finset.sum_const_zero] at h1
    exact hprod.2 h1
  simpa using hone.2 h hW

end ShortProofs.GoodLocus

end
