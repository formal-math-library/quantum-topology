/-
Homomorphisms from the quantum group of a covering group.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCharacters
import Canon.Lemmas.QuantumGroup.DCK.LatticeRelations
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.StatementNotions.GenusOne.CentralExtension
import Canon.Lemmas.StatementNotions.GenusOne.CentralFractions
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix

/-!
# Homomorphisms from the quantum group of a covering group

Let `M` be the weights of a covering group of `G` whose degree is prime to the odd order `l` of `q`.
A homomorphism from a subalgebra of the even part of the quantum group of `G` whose fractions with
denominators `K_(2 x)` are the even part, and the values of the central elements `K_(l y)` for `y`
in `M` determine a homomorphism from the quantum group of the covering group.

## Main result

* `StatementNotions.GenusOne.existsUnique_algHom_of_evenPart`
-/

open Multiplicative QuantumGroup
open scoped Pointwise

noncomputable section

namespace StatementNotions.GenusOne

/-- The torus elements whose weight is a multiple of the order of the parameter are central. -/
theorem commute_K_orderOf_smul {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    {R : LatticeDatum C Λ} {q : ℂˣ} (x : Λ) (u : Uq.latticeSpecialization ℂ R q) :
    Commute (Uq.latticeSpecialization.K ℂ R q (orderOf q • x)) u := by
  have h1 (i : I) : q ^ R.pairing i (orderOf q • x) = 1 := by
    rw [map_nsmul, ← natCast_zsmul, smul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow]
  have h : u ∈ Subalgebra.centralizer ℂ {Uq.latticeSpecialization.K ℂ R q (orderOf q • x)} := by
    refine Algebra.adjoin_le ?_
      (Uq.latticeSpecialization.adjoin_eq_top.ge (Algebra.mem_top (x := u)))
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩)
    · rintro _ rfl
      rw [Uq.latticeSpecialization.K_mul_E, h1, Units.val_one, one_smul]
    · rintro _ rfl
      rw [Uq.latticeSpecialization.K_mul_F, zpow_neg, h1, inv_one, Units.val_one, one_smul]
    · rintro _ rfl
      rw [Uq.latticeSpecialization.K_mul_K, Uq.latticeSpecialization.K_mul_K, add_comm]
  exact h _ rfl

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- Every weight is a difference of dominant weights. -/
theorem exists_dominant_add (y : Λ) :
    ∃ x : Λ, (∀ i, 0 ≤ G.coroot i x) ∧ ∀ i, 0 ≤ G.coroot i (x + y) := by
  classical
  have h (i) : G.coroot i (∑ j, (∑ᶠ β ∈ G.cartan.positiveRoots, β) j • G.root j) = 2 := by
    rw [map_sum]
    have h := congrFun G.isFiniteType.toWeight_finsum_positiveRoots i
    rw [CartanDatum.toWeight_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [map_zsmul, G.coroot_root, smul_eq_mul]
  set r := ∑ j, (∑ᶠ β ∈ G.cartan.positiveRoots, β) j • G.root j
  refine ⟨(∑ i, |G.coroot i y|) • r, fun i => ?_, fun i => ?_⟩
  · rw [map_zsmul, h]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) zero_le_two
  · rw [map_add, map_zsmul, h, smul_eq_mul]
    have h1 := Finset.single_le_sum (f := fun i => |G.coroot i y|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := neg_abs_le (G.coroot i y)
    have h3 := abs_nonneg (G.coroot i y)
    linarith

/-- **Homomorphisms from the quantum group of a covering.** -/
theorem existsUnique_algHom_of_evenPart (hq : Odd (orderOf q)) {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] {R : LatticeDatum G.cartan M} {f : Λ →+ M} (hf : Function.Injective f)
    (hroot : ∀ i, f (G.weightDatum.root i) = R.root i)
    (hpair : ∀ i x, R.pairing i (f x) = G.weightDatum.pairing i x) {N : ℕ} (hN0 : 0 < N)
    (hN : N.Coprime (orderOf q)) (hM : ∀ y, N • y ∈ f.range) {L B : Type*} [Ring L] [Algebra ℂ L]
    [Ring B] [Algebra ℂ B] {φ : L →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hφ : Function.Injective φ) (hφE : ∀ a, φ a ∈ evenPart G q)
    (hφK : ∀ x, (∀ i, 0 ≤ G.coroot i x) → Uq.latticeSpecialization.K ℂ _ q (2 • x) ∈ φ.range)
    (hE : ∀ u ∈ evenPart G q, ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧
      Uq.latticeSpecialization.K ℂ _ q (2 • x) * u ∈ φ.range)
    (j : L →ₐ[ℂ] B) (χ : Multiplicative M →* B) (hχ : ∀ y a, Commute (χ y) (j a))
    (hj : ∀ x, (∀ i, 0 ≤ G.coroot i x) → ∀ a,
      φ a = Uq.latticeSpecialization.K ℂ _ q (orderOf q • 2 • x) → j a = χ (ofAdd (f (2 • x)))) :
    ∃! F : Uq.latticeSpecialization ℂ R q →ₐ[ℂ] B,
      (∀ a, F (Uq.latticeSpecialization.map f hroot hpair (φ a)) = j a) ∧
      ∀ y, F (Uq.latticeSpecialization.K ℂ R q (orderOf q • y)) = χ (ofAdd y) := by
  -- the extension to the even part
  let S : Submonoid L :=
    { carrier := {a | ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧
        φ a = Uq.latticeSpecialization.K ℂ _ q (orderOf q • 2 • x)}
      one_mem' := ⟨0, fun i => (map_zero _).ge, by
        rw [map_one, smul_zero, smul_zero, Uq.latticeSpecialization.K_zero]⟩
      mul_mem' := by
        rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
        exact ⟨x + y, fun i => by rw [map_add]; exact add_nonneg (hx i) (hy i), by
          rw [map_mul, ha, hb, Uq.latticeSpecialization.K_mul_K, smul_add, smul_add]⟩ }
  have hS : ∀ s ∈ S, ∀ u, Commute (φ s) u := by
    rintro s ⟨x, -, hs⟩
    rw [hs]
    exact commute_K_orderOf_smul _
  have hjS : ∀ s ∈ S, IsUnit (j s) := by
    rintro s ⟨x, hx, hs⟩
    rw [hj x hx s hs]
    exact (Group.isUnit _).map χ
  have hSK (x : Λ) (hx : ∀ i, 0 ≤ G.coroot i x) :
      ∃ s ∈ S, φ s = Uq.latticeSpecialization.K ℂ _ q (orderOf q • 2 • x) := by
    obtain ⟨s, hs⟩ := hφK (orderOf q • x) fun i => by
      rw [map_nsmul]
      exact nsmul_nonneg (hx i) _
    have hs : φ s = _ := hs.trans (by rw [smul_comm])
    exact ⟨s, ⟨x, hx, hs⟩, hs⟩
  have hE' : ∀ u ∈ evenPart G q, ∃ s ∈ S, φ s * u ∈ φ.range := by
    intro u hu
    obtain ⟨x, hx, hxu⟩ := hE u hu
    obtain ⟨s, hs, hs'⟩ := hSK x hx
    refine ⟨s, hs, ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, orderOf q = n + 1 := ⟨orderOf q - 1, by have := hq.pos; omega⟩
    have h1 := φ.range.mul_mem (hφK (n • x) fun i => by
      rw [map_nsmul]
      exact nsmul_nonneg (hx i) _) hxu
    rwa [← mul_assoc, Uq.latticeSpecialization.K_mul_K, ← smul_add, ← succ_nsmul, ← hn, smul_comm,
      ← hs'] at h1
  obtain ⟨f₀, hf₀, hf₀'⟩ := existsUnique_algHom_of_denominators hφ S hS hφE hE' j hjS
  have hf₀χ (y) (u : evenPart G q) : Commute (χ y) (f₀ u) := by
    obtain ⟨s, hs, a, ha⟩ := hE' u u.2
    have ha : φ a = φ s * u := ha
    have h : j s * f₀ u = j a := by
      rw [← hf₀, ← hf₀, ← map_mul]
      exact congrArg f₀ (Subtype.ext ha.symm)
    refine (hjS s hs).mul_left_cancel ?_
    rw [← mul_assoc, ← (hχ y s).eq, mul_assoc, h, (hχ y a).eq, ← h, mul_assoc]
  have hf₀K (x : Λ) (hx : Uq.latticeSpecialization.K ℂ _ q (orderOf q • 2 • x) ∈ evenPart G q) :
      f₀ ⟨_, hx⟩ = χ (ofAdd (f (2 • x))) := by
    obtain ⟨y, hy, hyx⟩ := exists_dominant_add (G := G) x
    obtain ⟨s, hs, hs'⟩ := hSK y hy
    obtain ⟨t, ht, ht'⟩ := hSK _ hyx
    refine (hjS s hs).mul_left_cancel ?_
    rw [hj y hy s hs', ← map_mul, ← ofAdd_add, ← map_add, ← smul_add, ← hj _ hyx t ht', ← hf₀,
      ← hj y hy s hs', ← hf₀, ← map_mul]
    refine congrArg f₀ (Subtype.ext ?_)
    change φ s * _ = φ t
    rw [hs', ht', Uq.latticeSpecialization.K_mul_K, ← smul_add, ← smul_add]
  -- the extension to the covering group
  have hι := Uq.latticeSpecialization.map_injective (k := ℂ) (ζ := q) f hroot hpair hf
  set ι := Uq.latticeSpecialization.map (k := ℂ) (ζ := q) f hroot hpair
  let e := (evenPart G q).equivMapOfInjective ι hι
  let z : Multiplicative M →* Uq.latticeSpecialization ℂ R q :=
    { toFun := fun y => Uq.latticeSpecialization.K ℂ R q (orderOf q • y.toAdd)
      map_one' := by rw [toAdd_one, smul_zero, Uq.latticeSpecialization.K_zero]
      map_mul' := fun x y => by rw [toAdd_mul, smul_add, Uq.latticeSpecialization.K_mul_K] }
  let D : AddSubgroup M := (f.comp (nsmulAddMonoidHom 2)).range
  have hK (x : Λ) : Uq.latticeSpecialization.K ℂ _ q (2 • x) ∈ evenPart G q :=
    Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩)
  have hK' (x : Λ) : Uq.latticeSpecialization.K ℂ R q (f (2 • x)) ∈ (evenPart G q).map ι :=
    ⟨_, hK x, Uq.latticeSpecialization.map_K f hroot hpair _⟩
  have hD : ∀ x ∈ D, z (ofAdd x) ∈ (evenPart G q).map ι := by
    rintro _ ⟨x, rfl⟩
    have h := hK' (orderOf q • x)
    rwa [smul_comm, map_nsmul] at h
  obtain ⟨a, b, hab⟩ : IsCoprime (orderOf q : ℤ) (2 * N : ℕ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_right.2 hq).mul_right hN.symm)
  have hMD (y : M) : ∃ x : Λ, y = orderOf q • a • y + f (2 • x) := by
    obtain ⟨x, hx⟩ := hM (b • y)
    refine ⟨x, ?_⟩
    have h := congrArg (· • y) hab
    simp only [one_smul] at h
    have hx : f x = N • b • y := hx
    rw [map_nsmul, hx]
    nth_rewrite 1 [← h]
    push_cast
    module
  have hDf (x : Λ) : ((f (2 • x) : M) : M ⧸ D) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
  have : Finite (M ⧸ D) := by
    have := Module.Finite.of_surjective (QuotientAddGroup.mk' D).toIntLinearMap
      (QuotientAddGroup.mk'_surjective D)
    refine Module.finite_of_fg_torsion (M ⧸ D) fun {y} => ?_
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨x, hx⟩ := hM y
    have hx : f x = N • y := hx
    refine ⟨⟨(2 * N : ℕ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    refine (natCast_zsmul _ _).trans ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, ?_⟩)
    rw [AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, map_nsmul, hx]
    exact (mul_smul 2 N y).symm
  have hspan (u : Uq.latticeSpecialization ℂ R q) :
      u ∈ Submodule.span ℂ {u | ∃ x, ∃ b ∈ (evenPart G q).map ι, z (ofAdd x) * b = u} := by
    set T := {u | ∃ x, ∃ b ∈ (evenPart G q).map ι, z (ofAdd x) * b = u}
    have hT (x) : Uq.latticeSpecialization.K ℂ R q x ∈ T := by
      obtain ⟨y, hy⟩ := hMD x
      refine ⟨a • x, _, hK' y, ?_⟩
      nth_rewrite 2 [hy]
      exact Uq.latticeSpecialization.K_mul_K _ _
    have hA {b} (hb : b ∈ (evenPart G q).map ι) : b ∈ T := ⟨0, b, hb, by
      rw [ofAdd_zero, map_one, one_mul]⟩
    have hTT : T * T ⊆ T := by
      rintro _ ⟨_, ⟨x, b, hb, rfl⟩, _, ⟨y, c, hc, rfl⟩, rfl⟩
      refine ⟨x + y, b * c, mul_mem hb hc, ?_⟩
      rw [ofAdd_add, map_mul]
      exact (commute_K_orderOf_smul y b).mul_mul_mul_comm _ _
    have hmul (x y) (hx : x ∈ Submodule.span ℂ T) (hy : y ∈ Submodule.span ℂ T) :
        x * y ∈ Submodule.span ℂ T :=
      Submodule.span_mono hTT (Submodule.span_mul_span ℂ T T ▸ Submodule.mul_mem_mul hx hy)
    refine Algebra.adjoin_le
      (S := (Submodule.span ℂ T).toSubalgebra (Submodule.subset_span (hA (one_mem _))) hmul) ?_
      (Uq.latticeSpecialization.adjoin_eq_top.ge (Algebra.mem_top (x := u)))
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩)
    · have h := hmul _ _ (Submodule.subset_span (hA ⟨_, Algebra.subset_adjoin
        (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩)) (Submodule.subset_span (hT (R.root i)))
      have hr : f (-G.root i) = -R.root i := (map_neg f _).trans (congrArg Neg.neg (hroot i))
      change ι (_ * _) * _ ∈ _ at h
      rwa [map_mul, Uq.latticeSpecialization.map_E, Uq.latticeSpecialization.map_K, mul_assoc, hr,
        Uq.latticeSpecialization.K_mul_K, neg_add_cancel, Uq.latticeSpecialization.K_zero,
        mul_one] at h
    · exact Submodule.subset_span (hA ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)),
        Uq.latticeSpecialization.map_F f hroot hpair i⟩)
    · exact Submodule.subset_span (hT y)
  have hσ (ε : AddChar (M ⧸ D) ℂ) : ∃ σ : Uq.latticeSpecialization ℂ R q →ₗ[ℂ] _, ∀ x,
      ∀ b ∈ (evenPart G q).map ι, σ (z (ofAdd x) * b) = ε x • (z (ofAdd x) * b) := by
    let ε' : Multiplicative M →* ℂˣ := (ε.toMonoidHom.comp (AddMonoidHom.toMultiplicative
      ((QuotientAddGroup.mk' D).comp (zsmulAddGroupHom a)))).toHomUnits
    have hε' (x : M) : (ε' (ofAdd x) : ℂ) = ε (a • x : M) := rfl
    have hεD (x : Λ) : ε' (ofAdd (f (2 • x))) = 1 := Units.ext <| by
      rw [hε', ← map_zsmul, smul_comm, hDf, AddChar.map_zero_eq_one]
      rfl
    obtain ⟨Ψ, hE, hF, hK⟩ := Uq.latticeSpecialization.exists_algHom_character (R := R) (ζ := q) ε'
      fun i => by
        rw [← map_pow, ← hroot, ← ofAdd_nsmul, ← map_nsmul]
        exact hεD _
    refine ⟨Ψ.toLinearMap, fun x b hb => ?_⟩
    have hb : Ψ b = b := by
      obtain ⟨u, hu, rfl⟩ := hb
      refine Algebra.adjoin_le (S := AlgHom.equalizer (Ψ.comp ι) ι) ?_ hu
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩)
      · change Ψ (ι _) = ι _
        rw [Uq.latticeSpecialization.map_F, hF]
      · have hr : f (-G.root i) = -R.root i := (map_neg f _).trans (congrArg Neg.neg (hroot i))
        change Ψ (ι (_ * _)) = ι (_ * _)
        rw [map_mul, Uq.latticeSpecialization.map_E, Uq.latticeSpecialization.map_K, map_mul, hE,
          hK, smul_mul_smul_comm, hr, ← Units.val_mul, ← map_mul, ← ofAdd_add, add_neg_cancel,
          ofAdd_zero, map_one, Units.val_one, one_smul]
      · change Ψ (ι _) = ι _
        rw [Uq.latticeSpecialization.map_K, hK, hεD, Units.val_one, one_smul]
    have hz : Ψ (z (ofAdd x)) = ε x • z (ofAdd x) := by
      obtain ⟨y, hy⟩ := hMD x
      have h : ((a • orderOf q • x : M) : M ⧸ D) = x := by
        conv_rhs => rw [hy, QuotientAddGroup.mk_add, hDf, add_zero, smul_comm]
      exact (hK _).trans (congrArg (fun c => ε c • z (ofAdd x)) h)
    change Ψ (z (ofAdd x) * b) = _
    rw [map_mul, hb, hz, smul_mul_assoc]
  obtain ⟨F, ⟨hF, hFz⟩, hF'⟩ := existsUnique_algHom_of_central
    (fun x => commute_K_orderOf_smul x.toAdd) hD hspan hσ (f₀.comp e.symm.toAlgHom) χ
    (fun x a => hf₀χ x _) fun x hx => by
      obtain ⟨x, rfl⟩ := hx
      have h : Uq.latticeSpecialization.K ℂ _ q (orderOf q • 2 • x) ∈ evenPart G q :=
        smul_comm 2 (orderOf q) x ▸ hK (orderOf q • x)
      refine (congrArg f₀ (e.symm_apply_eq.2 (Subtype.ext ?_))).trans (hf₀K x h)
      exact ((Uq.latticeSpecialization.map_K f hroot hpair _).trans (by rw [map_nsmul]; rfl)).symm
  refine ⟨F, ⟨fun a => ?_, fun y => hFz (ofAdd y)⟩,
    fun F' hF'' => hF' F' ⟨fun a => ?_, fun y => hF''.2 y.toAdd⟩⟩
  · refine (hF (e ⟨φ a, hφE a⟩)).trans ((congrArg f₀ (e.symm_apply_apply _)).trans (hf₀ a))
  · obtain ⟨a, rfl⟩ := e.surjective a
    refine Eq.trans ?_ (congrArg f₀ (e.symm_apply_apply a)).symm
    exact DFunLike.congr_fun (hf₀' ((F'.comp ι).comp (evenPart G q).val) hF''.1) a

end StatementNotions.GenusOne

end
