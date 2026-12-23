import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Summands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TwistMaps
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack

/-!
# The action of the Frobenius automorphism on constant sheaves

The Frobenius automorphism acts on a constant sheaf of rank one by a unit. The sheaf determines the
unit, even up to isogeny and on an open substack, if there are charts on which the Frobenius
automorphism acts.

## Main results

* `WebsterWilliamson.QuotientStack.eq_of_comp_eq_smul`,
  `WebsterWilliamson.QuotientStack.eq_of_isSummandUpTo_restriction`
-/

open CategoryTheory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {Z : Set (SemiInvariant S)} {ℓ : ℕ} [Fact ℓ.Prime] {O : Type}
  [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] {u v : Oˣ}
  {N : ℕ}

/-- If a constant sheaf of rank one on an open substack is a direct summand of another one up to a
power of `ℓ`, then the Frobenius automorphism acts in the same way. -/
theorem eq_of_isSummandUpTo_restriction {c : SemiInvariant S}
    (hc : ∀ m, ∃ (p : Chart S F) (f : p ⟶ p), p.level = m ∧ f.power = 1 ∧
      IsUnit (c.value p.point) ∧ _root_.IsConnected (p.locus Z))
    (h : IsSummandUpTo ℓ
      ((restriction F O c.openPart).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))
      ((restriction F O c.openPart).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) Z))) :
    u = v := by
  choose p f hp hf hcp hp' using hc
  let q (m : ℕ) : (openSubstack F c.openPart).FullSubcategory := ⟨p m, hcp m⟩
  let X (m : ℕ) := LocallyConstant ((p m).locus Z) ((adicQuotients ℓ O).obj (.op (p m).level))
  let s (m : ℕ) : X m :=
    .const _ (Submodule.Quotient.mk 1 : O ⧸ Ideal.span {(ℓ : O)} ^ (p m).level)
  let E (t : Oˣ) := (restriction F O c.openPart).obj
    (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ t) Z)
  have (m : ℕ) : ConnectedSpace ((p m).locus Z) := Subtype.connectedSpace (hp' m)
  have hs (m : ℕ) (t : Oˣ) (s : X m) :
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ t) Z).obj.map (f m).op s =
        (t : O) • s := LocallyConstant.ext fun P ↦ by
    refine (valueMap_scalarAut t (f m) (s (Chart.locusMap Z (f m) P))).trans ?_
    rw [hf, zpow_one, s.apply_eq_of_preconnectedSpace (Chart.locusMap Z (f m) P) P,
      Subsingleton.elim (homOfLE (f m).level_le) (𝟙 _), op_id, (adicQuotients ℓ O).map_id]
    rfl
  let ev (m : ℕ) : (E u ⟶ E u) →+ X m := (DistribSMul.toAddMonoidHom (X m) ((u : O) - v)).comp
    { toFun φ := (φ.hom.app (.op (q m))).hom (s m)
      map_zero' := rfl
      map_add' _ _ := rfl }
  obtain ⟨N, hN⟩ := h (⨅ m, (ev m).ker) fun φ ψ ↦ AddSubgroup.mem_iInf.2 fun m ↦ by
    let φ' : X m →ₗ[O] X m := (φ.hom.app (.op (q m))).hom
    let ψ' : X m →ₗ[O] X m := (ψ.hom.app (.op (q m))).hom
    have h₁ : φ' ((locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z).obj.map
        (f m).op (s m)) = (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) Z).obj.map
          (f m).op (φ' (s m)) :=
      congr($(φ.hom.naturality (ObjectProperty.homMk (f m) : q m ⟶ q m).op) (s m))
    rw [hs, hs, map_smul, ← sub_eq_zero, ← sub_smul] at h₁
    exact (map_smul ψ' _ _).symm.trans ((congrArg ψ' h₁).trans (map_zero ψ'))
  have key (m : ℕ) : ((u : O) - v) * ℓ ^ N ∈ Ideal.span {(ℓ : O)} ^ m := by
    have h₂ : ℓ ^ N • ((u : O) - v) • s m = 0 :=
      ((ev m).map_nsmul _ _).symm.trans (AddSubgroup.mem_iInf.1 hN m)
    obtain ⟨P⟩ := (inferInstance : Nonempty ((p m).locus Z))
    have h₃ : (Submodule.Quotient.mk ((ℓ ^ N : ℕ) * (((u : O) - v) * 1)) :
        O ⧸ Ideal.span {(ℓ : O)} ^ (p m).level) = 0 :=
      LocallyConstant.congr_fun ((Nat.cast_smul_eq_nsmul O _ _).trans h₂) P
    rwa [mul_one, mul_comm, Nat.cast_pow, Submodule.Quotient.mk_eq_zero, hp] at h₃
  have : IsNoetherianRing O := .of_finite ℤ_[ℓ] O
  have h₀ := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {(ℓ : O)})
    fun h ↦ not_isUnit_natCast ℓ O (Ideal.span_singleton_eq_top.1 h)
  have h₁ := (Submodule.mem_bot O).1 (h₀ ▸ (Submodule.mem_iInf _).2 key)
  exact Units.ext (sub_eq_zero.1 ((mul_eq_zero.1 h₁).resolve_right
    (pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero))))

/-- Isogenous constant sheaves of rank one have the same action of the Frobenius automorphism. -/
theorem eq_of_comp_eq_smul (hS : ∀ m, ∃ (p : Chart S F) (f : p ⟶ p), p.level = m ∧ f.power = 1 ∧
      _root_.IsConnected (p.locus Z))
    {φ : locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z ⟶
      locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) Z}
    {ψ} (h : φ ≫ ψ = ℓ ^ N • 𝟙 _) : u = v := by
  let c : SemiInvariant S :=
    ⟨fun _ _ _ _ ↦ 1, fun _ _ _ _ _ _ f _ ↦ map_one f, fun _ _ _ _ _ ↦ .refl _⟩
  refine eq_of_isSummandUpTo_restriction (ℓ := ℓ) (c := c) (fun m ↦ ?_)
    (IsSummandUpTo.map (fun N' hN ↦ ⟨N, h ▸ hN φ ψ⟩) _)
  obtain ⟨p, f, hp, hf, h⟩ := hS m
  exact ⟨p, f, hp, hf, isUnit_one, h⟩

end WebsterWilliamson.QuotientStack
