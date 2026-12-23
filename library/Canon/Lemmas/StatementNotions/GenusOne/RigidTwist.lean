/-
The twist of the functions near a commuting pair of points of an affine group.
-/
import Canon.Lemmas.RingTheory.CompleteLocalRing
import Canon.Lemmas.StatementNotions.GenusOne.FormalPoints
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# The twist of the functions near a commuting pair

Let `x` and `y` be the tautological points with values in the completion of the functions at a
commuting pair, and `p u` their commutator, with `u = 1` at the pair.  If the factors are rigid,
there is an automorphism of the completion that takes `x` to its conjugate by `u y`.  It is trivial
modulo the ideal of its values at `x`, and this ideal contains the relations of commuting pairs.

## Main definitions

* `StatementNotions.GenusOne.IsRigid`: rigid factors of the commutator.

## Main results

* `StatementNotions.GenusOne.exists_twist_of_isRigid`: the automorphism.
-/

open AffineGroup ChainFactorization.ClassicalCharacterVariety
open scoped commutatorElement

noncomputable section

namespace StatementNotions.GenusOne

/-- The left factor of a commutator whose second element commutes up to the right factor. -/
theorem eq_of_mul_eq_commutatorElement {Γ : Type*} [Group Γ] {p u x y : Γ} (h : p * u = ⁅x, y⁆)
    (hxy : Commute x (u * y)) : p = x * u⁻¹ * x⁻¹ := by
  rw [eq_mul_inv_of_mul_eq h, commutatorElement_def]
  have h1 : u * y * x⁻¹ = x⁻¹ * (u * y) := hxy.inv_left.eq.symm
  calc x * y * x⁻¹ * y⁻¹ * u⁻¹ = x * u⁻¹ * (u * y * x⁻¹) * (u * y)⁻¹ := by group
    _ = x * u⁻¹ * x⁻¹ := by rw [h1]; group

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {χ : FramedRing H 1 →ₐ[ℂ] ℂ}

/-- A property of the two loops. -/
theorem forall_loops {q : Loops 1 → Prop} (h0 : q (.inl 0)) (h1 : q (.inr 0)) (i) : q i := by
  rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> assumption

variable (χ) in
/-- The moment map is the commutator of the tautological points. -/
theorem commutatorElement_formalPoint_hom (f : H) :
    ⁅formalPoint χ (.inl 0), formalPoint χ (.inr 0)⁆.hom f =
      algebraMap _ (FormalRing χ) (momentMap H 1 f) := by
  have h1 : commutatorProduct (universalPoint H 1) =
      ⁅universalPoint H 1 (.inl 0), universalPoint H 1 (.inr 0)⁆ := by simp [commutatorProduct]
  rw [momentMap, h1]
  exact congrArg (fun p ↦ p.hom f) (map_commutatorElement
    (Points.map (IsScalarTower.toAlgHom ℂ (FramedRing H 1) (FormalRing χ))) _ _).symm

/-- Two factors `p` and `u` of the commutator are *rigid* if `u = 1` whenever `u = 1` modulo a small
ideal and `p` is the conjugate of the inverse of `u` by the first tautological point. -/
def IsRigid (u p : Points ℂ H (FormalRing χ)) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra ℂ T] (π : FormalRing χ →ₐ[ℂ] T) (m J : Ideal T), J ≤ m →
    m * J = ⊥ →
    (∀ f, (Points.map π (formalPoint χ (.inl 0))).hom f -
      algebraMap ℂ T (χ ((universalPoint H 1 (.inl 0)).hom f)) ∈ m) →
    (∀ f, (Points.map π u).hom f - algebraMap ℂ T (Coalgebra.counit f) ∈ J) →
    Points.map π p = Points.map π (formalPoint χ (.inl 0)) * (Points.map π u)⁻¹ *
      (Points.map π (formalPoint χ (.inl 0)))⁻¹ → Points.map π u = 1

variable [IsNoetherianRing (FramedRing H 1)] {u p : Points ℂ H (FormalRing χ)}

section Residue

variable {e : FormalRing χ →ₐ[ℂ] ℂ}
  (he : ∀ i, Points.map e (formalPoint χ i) = Points.map χ (universalPoint H 1 i))
  (huniq : ∀ e' : FormalRing χ →ₐ[ℂ] ℂ, e' = e)

include he huniq

/-- The change of the second point by a rigid factor is an automorphism. -/
theorem bijective_of_isRigid
    (hxy : Commute (Points.map e (formalPoint χ (.inl 0))) (Points.map e (formalPoint χ (.inr 0))))
    (hup : IsRigid u p) (h : p * u = ⁅formalPoint χ (.inl 0), formalPoint χ (.inr 0)⁆)
    (hu : Points.map e u = 1) {α : FormalRing χ →ₐ[ℂ] FormalRing χ}
    (hαx : Points.map α (formalPoint χ (.inl 0)) = formalPoint χ (.inl 0))
    (hαy : Points.map α (formalPoint χ (.inr 0)) = u * formalPoint χ (.inr 0)) :
    Function.Bijective α := AdicCompletion.bijective_of_dualNumber fun t ht ↦ by
  let ι := Algebra.ofId ℂ (DualNumber ℂ)
  let m := TrivSqZeroExt.kerIdeal ℂ ℂ
  have hm : m ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq ℂ ℂ
  have hfst (F : FormalRing χ →ₐ[ℂ] DualNumber ℂ) (s) : (F s).fst = e s :=
    DFunLike.congr_fun (huniq ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp F)) s
  have htα : t.comp α = ι.comp e := AlgHom.ext fun s ↦ TrivSqZeroExt.ext (hfst _ s) (ht s)
  have hx1 : Points.map t (formalPoint χ (.inl 0)) =
      Points.map ι (Points.map e (formalPoint χ (.inl 0))) := by
    rw [← Points.map_comp, ← htα, Points.map_comp, hαx]
  have hy1 : Points.map t u * Points.map t (formalPoint χ (.inr 0)) =
      Points.map ι (Points.map e (formalPoint χ (.inr 0))) := by
    rw [← map_mul, ← hαy, ← Points.map_comp, htα, Points.map_comp]
  have hsub {s} {z : ℂ} (hz : e s = z) : t s - algebraMap ℂ (DualNumber ℂ) z ∈ m :=
    sub_eq_zero.2 ((hfst t s).trans hz)
  have hu2 : Points.map t u = 1 := hup _ t m m le_rfl (by rw [← pow_two, hm])
    (fun f ↦ hsub (congrArg (fun p ↦ p.hom f) (he _)))
    (fun f ↦ hsub (congrArg (fun p ↦ p.hom f) hu))
    (eq_of_mul_eq_commutatorElement (by rw [← map_mul, h, map_commutatorElement]) (by
      rw [hx1, hy1]
      exact hxy.map _))
  have : IsAdicComplete m (DualNumber ℂ) := .of_pow_eq_bot _ hm
  have h2 : t = ι.comp e := formalRing_algHom_ext he m (fun s hs ↦ (hfst t s).trans hs)
    (forall_loops hx1 (by rw [← one_mul (Points.map t _), ← hu2]; exact hy1))
  intro s
  rw [h2]
  rfl

variable [IsNoetherianRing (FormalRing χ)] [IsLocalRing (FormalRing χ)]

/-- An endomorphism that fixes the second point is trivial modulo the ideal of its values at the
first point. -/
theorem map_sub_mem_span {c : FormalRing χ →ₐ[ℂ] FormalRing χ}
    (hc : Points.map c (formalPoint χ (.inr 0)) = formalPoint χ (.inr 0)) (s : FormalRing χ) :
    c s - s ∈ Ideal.span (Set.range fun f ↦
      c ((formalPoint χ (.inl 0)).hom f) - (formalPoint χ (.inl 0)).hom f) := by
  set J := Ideal.span (Set.range fun f ↦
    c ((formalPoint χ (.inl 0)).hom f) - (formalPoint χ (.inl 0)).hom f)
  refine mem_of_forall_mem_sup_pow (RingHom.ker_ne_top e) fun n ↦ ?_
  let K := J ⊔ RingHom.ker e ^ n
  let I := (RingHom.ker e).map (Ideal.Quotient.mk K)
  have : IsAdicComplete I (FormalRing χ ⧸ K) :=
    .of_pow_eq_bot _ (n := n) (by rw [← Ideal.map_pow, Ideal.map_mk_eq_bot_of_le le_sup_right])
  refine Ideal.Quotient.eq.1 (DFunLike.congr_fun (formalRing_algHom_ext he I
    (F := (Ideal.Quotient.mkₐ ℂ K).comp c) (F' := Ideal.Quotient.mkₐ ℂ K)
    (fun s hs ↦ Ideal.mem_map_of_mem _ ((DFunLike.congr_fun (huniq (e.comp c)) s).trans hs))
    (forall_loops (Points.ext fun f ↦ Ideal.Quotient.eq.2
      (le_sup_left (a := J) (Ideal.subset_span ⟨f, rfl⟩))) ?_)) s)
  rw [Points.map_comp]
  exact congrArg _ hc

omit huniq [IsNoetherianRing (FramedRing H 1)] in
/-- Modulo an ideal for which the first point commutes with the second up to a rigid factor, this
factor is one, and the commutator is trivial. -/
theorem map_relationIdeal_le (hup : IsRigid u p)
    (h : p * u = ⁅formalPoint χ (.inl 0), formalPoint χ (.inr 0)⁆) (hu : Points.map e u = 1)
    {J : Ideal (FormalRing χ)} (hJ : J ≤ RingHom.ker e)
    (hcomm : ∀ K, J ≤ K → Commute (Points.map (Ideal.Quotient.mkₐ ℂ K) (formalPoint χ (.inl 0)))
      (Points.map (Ideal.Quotient.mkₐ ℂ K) u *
        Points.map (Ideal.Quotient.mkₐ ℂ K) (formalPoint χ (.inr 0)))) :
    (relationIdeal H 1).map (algebraMap _ (FormalRing χ)) ≤ J := by
  have hsub {s} {z : ℂ} (hz : e s = z) : s - algebraMap ℂ _ z ∈ RingHom.ker e := by
    rw [RingHom.sub_mem_ker_iff]
    exact hz.trans (e.commutes z).symm
  have hun (n : ℕ) : ∀ f, u.hom f - algebraMap ℂ _ (Coalgebra.counit f) ∈
      J ⊔ RingHom.ker e ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain rfl | hn := eq_or_ne n 0
      · rw [zero_add, pow_one]
        exact fun f ↦ le_sup_right (a := J) (hsub (congrArg (fun p ↦ p.hom f) hu))
      let K := J ⊔ RingHom.ker e ^ (n + 1)
      have h1 : Points.map (Ideal.Quotient.mkₐ ℂ K) u = 1 := by
        refine hup _ _ ((RingHom.ker e).map (Ideal.Quotient.mk K))
          ((J ⊔ RingHom.ker e ^ n).map (Ideal.Quotient.mk K))
          (Ideal.map_mono (sup_le hJ (Ideal.pow_le_self hn))) ?_
          (fun f ↦ Ideal.mem_map_of_mem (Ideal.Quotient.mk K)
            (hsub (congrArg (fun p ↦ p.hom f) (he _))))
          (fun f ↦ Ideal.mem_map_of_mem (Ideal.Quotient.mk K) (ih f))
          (eq_of_mul_eq_commutatorElement (by rw [← map_mul, h, map_commutatorElement])
            (hcomm K le_sup_left))
        rw [← Ideal.map_mul, Ideal.mul_sup, ← pow_succ']
        exact Ideal.map_mk_eq_bot_of_le (sup_le_sup_right Ideal.mul_le_right _)
      exact fun f ↦ Ideal.Quotient.eq.1 (congrArg (fun p ↦ p.hom f) h1)
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ ⟨f, rfl⟩
  have h1 : Points.map (Ideal.Quotient.mkₐ ℂ J) u = 1 := Points.ext fun f ↦
    Ideal.Quotient.eq.2 (mem_of_forall_mem_sup_pow (RingHom.ker_ne_top e) fun n ↦ hun n f)
  have h2 := hcomm J le_rfl
  rw [h1, one_mul, ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at h2
  rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, ← commutatorElement_formalPoint_hom]
  exact Ideal.Quotient.eq.1 (congrArg (fun p ↦ p.hom f) h2)

end Residue

/-- **The twist of the functions near a commuting pair**, for rigid factors `p` and `u` of the
commutator. -/
theorem exists_twist_of_isRigid (hχ : relationIdeal H 1 ≤ RingHom.ker χ) (hup : IsRigid u p)
    (h : p * u = ⁅formalPoint χ (.inl 0), formalPoint χ (.inr 0)⁆)
    (hu : ∀ f, u.hom f - algebraMap ℂ _ (Coalgebra.counit f) ∈
      (RingHom.ker χ).map (algebraMap (FramedRing H 1) (FormalRing χ))) :
    ∃ ψ : FormalRing χ ≃ₐ[ℂ] FormalRing χ,
      Points.map ψ.toAlgHom (formalPoint χ (.inl 0)) = u * formalPoint χ (.inr 0) *
        formalPoint χ (.inl 0) * (u * formalPoint χ (.inr 0))⁻¹ ∧
      (∀ s, ψ s - s ∈ Ideal.span (Set.range fun f ↦
        ψ ((formalPoint χ (.inl 0)).hom f) - (formalPoint χ (.inl 0)).hom f)) ∧
      (relationIdeal H 1).map (algebraMap _ (FormalRing χ)) ≤ Ideal.span (Set.range fun f ↦
        ψ ((formalPoint χ (.inl 0)).hom f) - (formalPoint χ (.inl 0)).hom f) := by
  obtain ⟨hN, hL, e, he, hker, hc, huniq⟩ := exists_residue χ
  have hu1 : Points.map e u = 1 := Points.ext fun f ↦ by
    have h1 := hu f
    rw [← hker, RingHom.sub_mem_ker_iff] at h1
    exact h1.trans (e.commutes _)
  have hxy : Commute (Points.map e (formalPoint χ (.inl 0)))
      (Points.map e (formalPoint χ (.inr 0))) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    refine Points.ext fun f ↦ ?_
    have h1 := Ideal.mem_map_of_mem (algebraMap _ (FormalRing χ))
      (hχ (Ideal.subset_span ⟨f, rfl⟩))
    rw [← hker, map_sub, RingHom.sub_mem_ker_iff, ← commutatorElement_formalPoint_hom] at h1
    exact h1.trans (e.commutes _)
  generalize hx : formalPoint χ (.inl 0) = x at *
  generalize hy : formalPoint χ (.inr 0) = y at *
  have hE {a b : Points ℂ H (FormalRing χ)} (ha : Points.map e a = Points.map e x)
      (hb : Points.map e b = Points.map e y) :
      ∃ F : FormalRing χ →ₐ[ℂ] FormalRing χ, Points.map F x = a ∧ Points.map F y = b := by
    obtain ⟨F, hF⟩ := exists_map_formalPoint (e := e) (x := Sum.elim (fun _ ↦ a) fun _ ↦ b)
      (forall_loops (ha.trans (hx ▸ he _)) (hb.trans (hy ▸ he _)))
    exact ⟨F, hx ▸ hF (.inl 0), hy ▸ hF (.inr 0)⟩
  have hU {F F' : FormalRing χ →ₐ[ℂ] FormalRing χ} (h0 : Points.map F x = Points.map F' x)
      (h1 : Points.map F y = Points.map F' y) : F = F' :=
    formalRing_algHom_ext he (RingHom.ker e)
      (fun s hs ↦ (DFunLike.congr_fun (huniq (e.comp F)) s).trans hs)
      (forall_loops (hx.symm ▸ h0) (hy.symm ▸ h1))
  obtain ⟨α, hαx, hαy⟩ := hE (a := x) (b := u * y) rfl (by rw [map_mul, hu1, one_mul])
  obtain ⟨c, hcx, hcy⟩ := hE (a := y * x * y⁻¹) (b := y)
    (by rw [map_mul, map_mul, hxy.eq.symm, map_inv, mul_inv_cancel_right]) rfl
  obtain ⟨c', hcx', hcy'⟩ := hE (a := y⁻¹ * x * y) (b := y)
    (by rw [map_mul, map_mul, map_inv, mul_assoc, hxy.eq, inv_mul_cancel_left]) rfl
  have hc1 : c.comp c' = AlgHom.id ℂ _ :=
    hU (by rw [Points.map_comp, hcx', map_mul, map_mul, map_inv, hcx, hcy, Points.map_id]; group)
      (by rw [Points.map_comp, hcy', hcy, Points.map_id])
  have hc2 : c'.comp c = AlgHom.id ℂ _ :=
    hU (by rw [Points.map_comp, hcx, map_mul, map_mul, map_inv, hcx', hcy', Points.map_id]; group)
      (by rw [Points.map_comp, hcy, hcy', Points.map_id])
  subst hx hy
  have hα := bijective_of_isRigid he huniq hxy hup h hu1 hαx hαy
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FormalRing χ ≃ₐ[ℂ] FormalRing χ, ∀ s, ψ (α s) = α (c s) :=
    ⟨((AlgEquiv.ofBijective α hα).symm.trans (.ofAlgHom c c' hc1 hc2)).trans (.ofBijective α hα),
      fun s ↦ congrArg (fun s ↦ α (c s)) ((AlgEquiv.ofBijective α hα).symm_apply_apply s)⟩
  have hψx (f : H) : ψ ((formalPoint χ (.inl 0)).hom f) =
      α (c ((formalPoint χ (.inl 0)).hom f)) := by
    rw [← hψ]
    exact congrArg (fun p ↦ ψ (p.hom f)) hαx.symm
  have hψx' : Points.map ψ.toAlgHom (formalPoint χ (.inl 0)) = u * formalPoint χ (.inr 0) *
      formalPoint χ (.inl 0) * (u * formalPoint χ (.inr 0))⁻¹ := by
    rw [show Points.map ψ.toAlgHom (formalPoint χ (.inl 0)) = Points.map α (Points.map c
      (formalPoint χ (.inl 0))) from Points.ext hψx, hcx, map_mul, map_mul, map_inv, hαx, hαy]
  refine ⟨ψ, hψx', fun s ↦ ?_, map_relationIdeal_le he hup h hu1 (Ideal.span_le.2 ?_) fun K hK ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hα.2 s
    rw [hψ, ← map_sub]
    refine (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_) : Ideal.map α _ ≤ _)
      (Ideal.mem_map_of_mem α (map_sub_mem_span he huniq hcy s))
    rintro _ ⟨f, rfl⟩
    refine Ideal.subset_span ⟨f, ?_⟩
    change ψ _ - _ = α (_ - _)
    rw [hψx, map_sub]
    exact congrArg (fun p ↦ α (c ((formalPoint χ (.inl 0)).hom f)) - p.hom f) hαx.symm
  · rintro _ ⟨f, rfl⟩
    rw [SetLike.mem_coe, RingHom.sub_mem_ker_iff]
    exact DFunLike.congr_fun (huniq (e.comp ψ.toAlgHom)) _
  · have h1 : Points.map (Ideal.Quotient.mkₐ ℂ K) (u * formalPoint χ (.inr 0) *
        formalPoint χ (.inl 0) * (u * formalPoint χ (.inr 0))⁻¹) =
        Points.map (Ideal.Quotient.mkₐ ℂ K) (formalPoint χ (.inl 0)) := by
      rw [← hψx']
      exact Points.ext fun f ↦ Ideal.Quotient.eq.2 (hK (Ideal.subset_span ⟨f, rfl⟩))
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, map_mul, map_mul] at h1
    exact h1.symm

end StatementNotions.GenusOne

end
