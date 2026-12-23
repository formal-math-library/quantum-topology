import Canon.Other.Proofs.Category.SplitGrothendieckGroup
import Canon.Other.Proofs.Lemmas.Category.RigidFamily
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The split Grothendieck group of a category spanned by a rigid family

Over a principal ideal domain, if idempotents split and every object is a retract of a finite sum
of members of a rigid family, the classes of the members form a basis of the split Grothendieck
group. The coefficient of a member in the class of an object is the rank of the pairing between
the maps from the member to the object and back. If a self-equivalence shifts the members freely,
the group has no torsion over Laurent polynomials.

## Main definitions

* `CategoryTheory.IsRigidFamily.pairingRank`: the coefficient of a member.
* `CategoryTheory.IsRigidFamily.k0Basis`: the basis.

## Main results

* `CategoryTheory.IsRigidFamily.eq_zero_of_laurentAction_eq_zero`: there is no torsion.
-/

noncomputable section

open CategoryTheory Limits
open Canon

namespace CategoryTheory

universe v u w

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {κ : Type w}

/-- Every object is a retract of a finite sum of members of the family. -/
def IsRetractSpanning (Y : κ → C) : Prop :=
  ∀ M : C, ∃ (ι : Type) (_ : Fintype ι) (s : ι → κ) (u : ∀ i, M ⟶ Y (s i))
    (v : ∀ i, Y (s i) ⟶ M), ∑ i, u i ≫ v i = 𝟙 M

namespace IsRigidFamily

variable {Y : κ → C} {δ : κ → ℤ}

variable (R) in
/-- The image of the pairing between the maps from `A` to `M` and those back. -/
abbrev pairingImage (A M : C) : Submodule R ((M ⟶ A) →ₗ[R] (A ⟶ A)) :=
  LinearMap.range (Linear.comp A M A)

/-- The endomorphisms of a member are a free module of rank one. -/
def endEquiv (h : IsRigidFamily R Y δ) (p : κ) : R ≃ₗ[R] (Y p ⟶ Y p) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (𝟙 (Y p)))
    ⟨(injective_iff_map_eq_zero _).2 fun c hc => h.smul_id_eq_zero p c hc,
      fun f => (h.end_eq_smul p f).imp fun _ e => e.symm⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- The image of the pairing of a member with a retract of a sum of members is finite and free. -/
lemma finite_free_pairingImage (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) (p : κ)
    (M : C) : Module.Finite R (pairingImage R (Y p) M) ∧ Module.Free R (pairingImage R (Y p) M) :=
        by
  classical
  obtain ⟨ι, _, s, u, v, huv⟩ := hY M
  have : Module.Free R (Y p ⟶ Y p) := Module.Free.of_equiv (h.endEquiv p)
  have : Module.Finite R (Y p ⟶ Y p) := Module.Finite.equiv (h.endEquiv p)
  let J := {i // s i = p}
  let Ψ : pairingImage R (Y p) M →ₗ[R] (J → (Y p ⟶ Y p)) :=
    (LinearMap.pi fun i : J => LinearMap.applyₗ (u i ≫ eqToHom (congrArg Y i.2))).comp
      (Submodule.subtype _)
  have hΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨_, f, rfl⟩ hf
    refine Subtype.ext (LinearMap.ext fun g => ?_)
    show f ≫ g = 0
    rw [← Category.id_comp g, ← huv, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : s i = p
    · have h0 : f ≫ u i ≫ eqToHom (congrArg Y hi) = 0 := congrFun hf ⟨i, hi⟩
      simpa using congrArg (· ≫ eqToHom (congrArg Y hi.symm) ≫ v i ≫ g) h0
    · simpa using h.comp_eq_zero (fun e => hi e.symm) (f ≫ u i) (v i ≫ g)
  have : Module.Finite R (pairingImage R (Y p) M) := Module.Finite.of_injective Ψ hΨ
  exact ⟨this, Module.Free.of_equiv (LinearEquiv.ofInjective Ψ hΨ).symm⟩

/-- The coefficient of a member in the class of an object: the rank of the pairing between the
maps from the member and back. -/
def pairingRank (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) (p : κ) : SplitK0 C →+ ℤ :=
  SplitK0.lift (fun M => (Module.finrank R (pairingImage R (Y p) M) : ℤ))
    (fun M N e => congrArg Nat.cast <| by
      let φ := (Linear.comp (S := R) (Y p) N (Y p)).rangeRestrict.comp
        (Linear.rightComp R (Y p) e.hom)
      have hφ : Function.Surjective φ := by
        rintro ⟨_, f, rfl⟩
        exact ⟨f ≫ e.inv, Subtype.ext (by simp [φ])⟩
      have hker : LinearMap.ker φ = LinearMap.ker (Linear.comp (S := R) (Y p) M (Y p)) := by
        ext f
        simp only [LinearMap.mem_ker, Subtype.ext_iff]
        refine ⟨fun hf => LinearMap.ext fun g => ?_, fun hf => LinearMap.ext fun g => ?_⟩
        · simpa [φ] using LinearMap.congr_fun hf (e.inv ≫ g)
        · simpa [φ] using LinearMap.congr_fun hf (e.hom ≫ g)
      rw [← (φ.quotKerEquivOfSurjective hφ).finrank_eq,
        ← (Linear.comp (S := R) (Y p) M (Y p)).quotKerEquivRange.finrank_eq, hker])
    fun M N b hb => by
      obtain ⟨hM, hM'⟩ := h.finite_free_pairingImage hY p M
      obtain ⟨hN, hN'⟩ := h.finite_free_pairingImage hY p N
      let φ : (Y p ⟶ b.pt) →ₗ[R] pairingImage R (Y p) M × pairingImage R (Y p) N :=
        ((Linear.comp (S := R) (Y p) M (Y p)).rangeRestrict.comp
            (Linear.rightComp R (Y p) b.fst)).prod
          ((Linear.comp (S := R) (Y p) N (Y p)).rangeRestrict.comp
            (Linear.rightComp R (Y p) b.snd))
      have hφ : Function.Surjective φ := by
        rintro ⟨⟨_, f, rfl⟩, ⟨_, g, rfl⟩⟩
        exact ⟨f ≫ b.inl + g ≫ b.inr, Prod.ext (Subtype.ext (LinearMap.ext fun x => by simp [φ]))
          (Subtype.ext (LinearMap.ext fun x => by simp [φ]))⟩
      have hker : LinearMap.ker φ = LinearMap.ker (Linear.comp (S := R) (Y p) b.pt (Y p)) := by
        ext f
        simp only [LinearMap.mem_ker, Prod.ext_iff, Subtype.ext_iff]
        refine ⟨fun hf => LinearMap.ext fun g => ?_, fun hf => ⟨LinearMap.ext fun g => ?_,
          LinearMap.ext fun g => ?_⟩⟩
        · show f ≫ g = 0
          rw [← Category.id_comp g, ← IsBilimit.binary_total hb, Preadditive.add_comp,
            Preadditive.comp_add, Category.assoc, Category.assoc,
            show f ≫ b.fst ≫ b.inl ≫ g = 0 by
              simpa [φ] using LinearMap.congr_fun hf.1 (b.inl ≫ g),
            show f ≫ b.snd ≫ b.inr ≫ g = 0 by
              simpa [φ] using LinearMap.congr_fun hf.2 (b.inr ≫ g),
            add_zero]
        · simpa [φ] using LinearMap.congr_fun hf (b.fst ≫ g)
        · simpa [φ] using LinearMap.congr_fun hf (b.snd ≫ g)
      rw [← (Linear.comp (S := R) (Y p) b.pt (Y p)).quotKerEquivRange.finrank_eq, ← hker,
        (φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_prod, Nat.cast_add]

lemma pairingRank_self (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) (p : κ) :
    h.pairingRank hY p (SplitK0.of (Y p)) = 1 := by
  have hinj : Function.Injective (Linear.comp (S := R) (Y p) (Y p) (Y p)) := fun f g e => by
    simpa using LinearMap.congr_fun e (𝟙 (Y p))
  rw [pairingRank, SplitK0.lift_of, ← ((h.endEquiv p).trans
    (LinearEquiv.ofInjective _ hinj)).finrank_eq, Module.finrank_self, Nat.cast_one]

lemma pairingRank_of_ne (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) {p q : κ}
    (hpq : p ≠ q) : h.pairingRank hY p (SplitK0.of (Y q)) = 0 := by
  have h0 : Linear.comp (S := R) (Y p) (Y q) (Y p) = 0 :=
    LinearMap.ext₂ fun f g => h.comp_eq_zero hpq f g
  rw [pairingRank, SplitK0.lift_of, pairingImage, h0, LinearMap.range_zero]
  exact_mod_cast finrank_bot R _

lemma pairingRank_nonneg (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) (p : κ) (M : C) :
    0 ≤ h.pairingRank hY p (SplitK0.of M) := by
  rw [pairingRank, SplitK0.lift_of]
  exact Int.natCast_nonneg _

variable [IsIdempotentComplete C]

/-- The classes of the members span. -/
lemma of_mem_span (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) (M : C) :
    SplitK0.of M ∈ Submodule.span ℤ (Set.range fun p => SplitK0.of (Y p)) := by
  classical
  obtain ⟨ι, _, s, u, v, huv⟩ := hY M
  let f : SplitK0 C →+ ℤ := ∑ p ∈ Finset.univ.image s, h.pairingRank hY p
  have hf : ∀ N, 0 ≤ f (SplitK0.of N) := fun N => by
    simpa [f] using Finset.sum_nonneg fun p _ => h.pairingRank_nonneg hY p N
  suffices ∀ (d : ℕ) (M : C) (u : ∀ i, M ⟶ Y (s i)) (v : ∀ i, Y (s i) ⟶ M),
      ∑ i, u i ≫ v i = 𝟙 M → f (SplitK0.of M) ≤ d →
        SplitK0.of M ∈ Submodule.span ℤ (Set.range fun p => SplitK0.of (Y p)) from
    this _ M u v huv (le_of_eq (Int.toNat_of_nonneg (hf M)).symm)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro M u v huv hd
    by_cases hM : IsZero M
    · have h2 : SplitK0.of M = SplitK0.of M + SplitK0.of M :=
        SplitK0.of_bicone
          { pt := M, fst := 0, snd := 0, inl := 0, inr := 0
            inl_fst := hM.eq_of_src _ _, inl_snd := hM.eq_of_src _ _
            inr_fst := hM.eq_of_src _ _, inr_snd := hM.eq_of_src _ _ }
          (isBinaryBilimitOfTotal _ (hM.eq_of_src _ _))
      rw [add_eq_left.1 h2.symm]
      exact zero_mem _
    obtain ⟨p, a, b, hab⟩ := h.exists_retraction huv hM
    obtain ⟨Z, i, r, hir, htot, hai, hib⟩ := exists_complement a b hab
    have hsum : SplitK0.of M = SplitK0.of (Y p) + SplitK0.of Z :=
      SplitK0.of_bicone
        { pt := M, fst := b, snd := r, inl := a, inr := i
          inl_fst := hab, inl_snd := hai, inr_fst := hib, inr_snd := hir }
        (isBinaryBilimitOfTotal _ htot)
    have hp : p ∈ Finset.univ.image s := by
      by_contra hp
      refine h.not_isZero p ((IsZero.iff_id_eq_zero _).2 ?_)
      rw [← hab, ← Category.id_comp b, ← huv, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      simpa using h.comp_eq_zero (fun e => hp (Finset.mem_image.2 ⟨j, Finset.mem_univ j, e.symm⟩))
        (a ≫ u j) (v j ≫ b)
    have h1 : f (SplitK0.of (Y p)) = 1 := by
      rw [show f (SplitK0.of (Y p)) = ∑ q ∈ Finset.univ.image s,
          h.pairingRank hY q (SplitK0.of (Y p)) by simp [f],
        Finset.sum_eq_single p (fun q _ hq => h.pairingRank_of_ne hY hq) (absurd hp ·),
        h.pairingRank_self]
    have h0 := hf Z
    rw [hsum, map_add, h1] at hd
    rw [hsum]
    refine add_mem (Submodule.subset_span ⟨p, rfl⟩) ?_
    refine ih (d - 1) (by omega) Z (fun j => i ≫ u j) (fun j => v j ≫ r) ?_ (by omega)
    conv_rhs => rw [← hir, ← Category.id_comp r, ← huv, Preadditive.sum_comp, Preadditive.comp_sum]
    simp

/-- The classes of the members form a basis. -/
def k0Basis (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) :
    Module.Basis κ ℤ (SplitK0 C) :=
  Module.Basis.mk (v := fun p => SplitK0.of (Y p))
    (by
      classical
      rw [linearIndependent_iff']
      intro t g hg p hp
      have := congrArg (h.pairingRank hY p) hg
      rw [map_sum, map_zero, Finset.sum_eq_single p (fun q _ hq => by
        rw [map_zsmul, h.pairingRank_of_ne hY hq.symm, smul_zero]) (absurd hp ·),
        map_zsmul, h.pairingRank_self] at this
      simpa using this)
    (by
      rintro x -
      induction x using QuotientAddGroup.induction_on with
      | H x =>
        induction x using FreeAbelianGroup.induction_on with
        | zero => exact zero_mem _
        | of M => exact h.of_mem_span hY M
        | neg M hM => exact neg_mem hM
        | add x y hx hy => exact add_mem hx hy)

lemma k0Basis_apply (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y) (p : κ) :
    h.k0Basis hY p = SplitK0.of (Y p) :=
  Module.Basis.mk_apply ..

section Shift

variable {ι : Type w} {Y : ι × ℤ → C} {δ : ι × ℤ → ℤ}

/-- If a self-equivalence shifts the members freely, Laurent polynomials act without torsion. -/
theorem eq_zero_of_laurentAction_eq_zero (h : IsRigidFamily R Y δ) (hY : IsRetractSpanning Y)
    (e : C ≌ C) [e.functor.Additive]
    (he : ∀ i t, Nonempty (e.functor.obj (Y (i, t)) ≅ Y (i, t + 1)))
    {c : LaurentPolynomial ℤ} (hc : c ≠ 0) {x : SplitK0 C}
    (hx : SplitK0.laurentAction e c x = 0) : x = 0 := by
  let b : Module.Basis (ι × ℤ) ℤ (ι →₀ LaurentPolynomial ℤ) :=
    (Finsupp.basis fun _ => AddMonoidAlgebra.basis ℤ ℤ).reindex (Equiv.sigmaEquivProd ι ℤ)
  let Ψ := ((h.k0Basis hY).equiv b (Equiv.refl _)).toAddEquiv
  have hΨ : ∀ i t, Ψ (SplitK0.of (Y (i, t))) = Finsupp.single i (LaurentPolynomial.T t) := by
    intro i t
    rw [← h.k0Basis_apply hY]
    simp [Ψ, b, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]
  let act : LaurentPolynomial ℤ →+* AddMonoid.End (SplitK0 C) :=
    { toFun := fun d => Ψ.symm.toAddMonoidHom.comp
        ((DistribSMul.toAddMonoidHom _ d).comp Ψ.toAddMonoidHom)
      map_one' := AddMonoidHom.ext fun y => by
        show Ψ.symm ((1 : LaurentPolynomial ℤ) • Ψ y) = y
        simp
      map_mul' := fun d d' => AddMonoidHom.ext fun y => by
        show Ψ.symm ((d * d') • Ψ y) = Ψ.symm (d • Ψ (Ψ.symm (d' • Ψ y)))
        simp [mul_smul]
      map_zero' := AddMonoidHom.ext fun y => by
        show Ψ.symm ((0 : LaurentPolynomial ℤ) • Ψ y) = 0
        simp
      map_add' := fun d d' => AddMonoidHom.ext fun y => by
        show Ψ.symm ((d + d') • Ψ y) = Ψ.symm (d • Ψ y) + Ψ.symm (d' • Ψ y)
        simp [add_smul] }
  have hact : SplitK0.laurentAction e = act := by
    refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext_mint ?_)
    show SplitK0.laurentAction e (LaurentPolynomial.T 1) = act (LaurentPolynomial.T 1)
    have hb : ∀ p, SplitK0.laurentAction e (LaurentPolynomial.T 1) (h.k0Basis hY p) =
        act (LaurentPolynomial.T 1) (h.k0Basis hY p) := by
      rintro ⟨i, t⟩
      rw [h.k0Basis_apply, SplitK0.laurentAction_T, zpow_one]
      show SplitK0.map e.functor (SplitK0.of (Y (i, t))) =
        Ψ.symm ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • Ψ (SplitK0.of (Y (i, t))))
      rw [SplitK0.map_of, SplitK0.of_eq_of_iso (he i t).some, hΨ, Finsupp.smul_single, smul_eq_mul,
        ← LaurentPolynomial.T_add, add_comm, AddEquiv.eq_symm_apply, hΨ]
    have := (h.k0Basis hY).ext
      (f₁ := (SplitK0.laurentAction e (LaurentPolynomial.T 1) :
        SplitK0 C →+ SplitK0 C).toIntLinearMap)
      (f₂ := (act (LaurentPolynomial.T 1) : SplitK0 C →+ SplitK0 C).toIntLinearMap) hb
    exact AddMonoidHom.ext fun y => LinearMap.congr_fun this y
  rw [hact] at hx
  have hcx : c • Ψ x = 0 := Ψ.symm.injective (hx.trans (map_zero Ψ.symm).symm)
  exact Ψ.injective (((smul_eq_zero.1 hcx).resolve_left hc).trans (map_zero Ψ).symm)

end Shift

end IsRigidFamily

end CategoryTheory

end
