import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Étale base change of charts

An étale morphism of charts of a quotient stack has pullbacks along all morphisms, and these are
given by the tensor product of the algebras of functions.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack.Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p q r s : Chart S F}

/-- A commutative square of charts is a base change, if the functions form a pushout. -/
def IsBaseChange (h' : s ⟶ p) (f' : s ⟶ q) (f : p ⟶ r) (h : q ⟶ r) : Prop :=
  h' ≫ f = f' ≫ h ∧ ∀ (B : Type) [CommRing B] [Algebra k B] (a : p.ring →ₐ[k] B)
    (b : q.ring →ₐ[k] B), a.comp f.algHom = b.comp h.algHom →
      ∃! c : s.ring →ₐ[k] B, c.comp h'.algHom = a ∧ c.comp f'.algHom = b

theorem IsBaseChange.existsUnique {h' : s ⟶ p} {f' : s ⟶ q} {f : p ⟶ r} {h : q ⟶ r}
    (H : IsBaseChange h' f' f h) (hh' : IsEtale h') (hh : IsEtale h) {t : Chart S F} (a : t ⟶ p)
    (b : t ⟶ q) (w : a ≫ f = b ≫ h) : ∃! c : t ⟶ s, c ≫ h' = a ∧ c ≫ f' = b := by
  obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := H.2 t.ring a.algHom b.algHom (congrArg Hom.algHom w)
  have hw : mapGroup h'.algHom f.translation * h'.translation =
      mapGroup f'.algHom h.translation * f'.translation := congrArg Hom.translation H.1
  have hw' : mapGroup a.algHom f.translation * a.translation =
      mapGroup b.algHom h.translation * b.translation := congrArg Hom.translation w
  have hp : f.power = f'.power := by
    have : h'.power + f.power = f'.power + h.power := congrArg Hom.power H.1
    rwa [hh'.power_eq, hh.power_eq, zero_add, add_zero] at this
  have hp' : a.power + f.power = b.power := by
    have : a.power + f.power = b.power + h.power := congrArg Hom.power w
    rwa [hh.power_eq, add_zero] at this
  refine ⟨.mk c a.power (fun x => ?_) ((mapGroup c h'.translation)⁻¹ * a.translation) ?_
    (a.level_le.trans_eq hh'.level_eq.symm), ⟨?_, ?_⟩, ?_⟩
  · have h₁ := h'.algHom_frobenius ((frobenius k F ^ a.power) x)
    rw [hh'.power_eq, zpow_zero, AlgEquiv.one_apply] at h₁
    rw [← h₁, ← AlgHom.comp_apply, hc₁, a.algHom_frobenius]
  · rw [mul_smul, a.translation_smul, ← hc₁, mapPoint_comp, ← h'.translation_smul, mapPoint_smul,
      inv_smul_smul]
  · refine Hom.ext hc₁ ?_ ?_
    · exact (congrArg (a.power + ·) hh'.power_eq).trans (add_zero _)
    · exact mul_inv_cancel_left _ _
  · refine Hom.ext hc₂ ?_ ?_
    · exact (congrArg (a.power + ·) hp.symm).trans hp'
    · have h₃ := congrArg (mapGroup c) hw
      rw [map_mul, map_mul, ← mapGroup_comp, ← mapGroup_comp, hc₁, hc₂] at h₃
      change mapGroup c f'.translation * ((mapGroup c h'.translation)⁻¹ * a.translation) = _
      rw [← mul_right_inj (mapGroup b.algHom h.translation), ← mul_assoc, ← h₃, mul_assoc,
        mul_inv_cancel_left, hw']
  · rintro d ⟨hd₁, hd₂⟩
    have e : d.algHom = c := hc d.algHom ⟨congrArg Hom.algHom hd₁, congrArg Hom.algHom hd₂⟩
    have h₃ : d.power + h'.power = a.power := congrArg Hom.power hd₁
    have h₄ : mapGroup d.algHom h'.translation * d.translation = a.translation :=
      congrArg Hom.translation hd₁
    rw [hh'.power_eq, add_zero] at h₃
    exact Hom.ext e h₃ (eq_inv_mul_of_mul_eq (e ▸ h₄))

/-- The base change of an étale morphism. -/
theorem IsEtale.exists_isBaseChange (f : p ⟶ r) {h : q ⟶ r} (hh : IsEtale h) :
    ∃ (s : Chart S F) (h' : s ⟶ p) (f' : s ⟶ q), IsEtale h' ∧ IsBaseChange h' f' f h := by
  let : Algebra r.ring p.ring := f.algHom.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  have : Algebra.Etale r.ring q.ring := hh.etale
  let s := p.ofEtale (p.ring ⊗[r.ring] q.ring)
  let i : p.ring →ₐ[k] s.ring := IsScalarTower.toAlgHom k _ _
  have e (c : r.ring) : (Algebra.TensorProduct.includeRight (R := r.ring) (A := p.ring)).toRingHom
      (h.algHom c) = i (f.algHom c) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm
  let j : q.ring →ₐ[k] s.ring :=
    ⟨(Algebra.TensorProduct.includeRight (R := r.ring)).toRingHom, fun c ↦ by
      rw [← h.algHom.commutes, ← i.commutes, ← f.algHom.commutes]
      exact e _⟩
  have e' : j.comp h.algHom = i.comp f.algHom := AlgHom.ext e
  refine ⟨s, p.ofEtaleMap _, .mk j f.power (fun c ↦ ?_) ((mapGroup j h.translation)⁻¹ *
    mapGroup i f.translation) ?_ ?_, isEtale_ofEtaleMap _ _, ?_, ?_⟩
  · have h₁ := h.algHom_frobenius ((frobenius k F ^ f.power) c)
    rw [hh.power_eq, zpow_zero, AlgEquiv.one_apply] at h₁
    rw [← h₁]
    refine (e _).trans ?_
    rw [f.algHom_frobenius]
    exact (IsScalarTower.algebraMap_apply F p.ring s.ring c).symm
  · change _ • mapPoint i p.point = _
    rw [mul_smul, ← mapPoint_smul, f.translation_smul, ← mapPoint_comp, ← e', mapPoint_comp,
      ← h.translation_smul, mapPoint_smul, inv_smul_smul]
  · exact f.level_le.trans_eq hh.level_eq.symm
  · refine Hom.ext e'.symm ?_ ?_
    · exact (zero_add _).trans ((congrArg (f.power + ·) hh.power_eq).trans (add_zero _)).symm
    · exact (mul_one _).trans (mul_inv_cancel_left _ _).symm
  · intro B _ _ a b hab
    let : Algebra r.ring B := (a.comp f.algHom).toRingHom.toAlgebra
    let a' : p.ring →ₐ[r.ring] B := ⟨a.toRingHom, fun _ => rfl⟩
    let b' : q.ring →ₐ[r.ring] B := ⟨b.toRingHom, fun x => (congr($hab x)).symm⟩
    let c : p.ring ⊗[r.ring] q.ring →ₐ[r.ring] B := Algebra.TensorProduct.productMap a' b'
    have hc (x : p.ring) : c (x ⊗ₜ 1) = a x := by simp [c, a']
    have hc' (x : q.ring) : c (1 ⊗ₜ x) = b x := by simp [c, b']
    refine ⟨⟨c.toRingHom, fun x => (hc (algebraMap k p.ring x)).trans (a.commutes x)⟩,
      ⟨AlgHom.ext hc, AlgHom.ext hc'⟩, ?_⟩
    rintro d ⟨hd, hd'⟩
    refine AlgHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero d).trans (map_zero c).symm
    | add x y hx hy => exact (map_add d x y).trans ((congr_arg₂ _ hx hy).trans (map_add c x y).symm)
    | tmul x y =>
      have h₁ : (x ⊗ₜ[r.ring] y : p.ring ⊗[r.ring] q.ring) = x ⊗ₜ 1 * 1 ⊗ₜ y := by simp
      rw [h₁]
      refine (map_mul d _ _).trans (Eq.trans ?_ (map_mul c _ _).symm)
      exact congr_arg₂ _ (congr($hd x).trans (hc x).symm) (congr($hd' y).trans (hc' y).symm)

/-- Étale base changes are pullbacks. -/
theorem IsBaseChange.isPullback {h' : s ⟶ p} {f' : s ⟶ q} {f : p ⟶ r} {h : q ⟶ r}
    (H : IsBaseChange h' f' f h) (hh' : IsEtale h') (hh : IsEtale h) : IsPullback h' f' f h := by
  choose c hc hc' using fun (t : PullbackCone f h) =>
    H.existsUnique hh' hh t.fst t.snd t.condition
  exact ⟨⟨H.1⟩, ⟨PullbackCone.IsLimit.mk _ c (fun t => (hc t).1) (fun t => (hc t).2)
    fun t m h₁ h₂ => hc' t m ⟨h₁, h₂⟩⟩⟩

end WebsterWilliamson.QuotientStack.Chart
