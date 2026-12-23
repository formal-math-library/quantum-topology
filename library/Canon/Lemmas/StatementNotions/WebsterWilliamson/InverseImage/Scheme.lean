import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap
import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Smooth schemes over the source and the target of a smooth map

A smooth scheme over the source of a smooth map of quotient stacks is a smooth scheme over the
target. This functor is continuous and cocontinuous, since the étale schemes over an object of the
lisse-étale site do not depend on the quotient stack.

## Main definitions

* `WebsterWilliamson.QuotientStack.lisseMap hφ F`: the functor.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

namespace LisseEtale

variable {p q r s : LisseEtale S F} {h' : s ⟶ p} {f' : s ⟶ q} {f : p ⟶ r} {h : q ⟶ r}

/-- A commutative square of schemes is a base change, if the functions form a pushout. -/
def IsBaseChange (h' : s ⟶ p) (f' : s ⟶ q) (f : p ⟶ r) (h : q ⟶ r) : Prop :=
  h' ≫ f = f' ≫ h ∧ ∀ (B : Type) [CommRing B] [Algebra k B] (a : p.ring →ₐ[k] B)
    (b : q.ring →ₐ[k] B), a.comp f.algHom = b.comp h.algHom →
      ∃! c : s.ring →ₐ[k] B, c.comp h'.algHom = a ∧ c.comp f'.algHom = b

/-- Base changes are pullbacks. -/
theorem IsBaseChange.isPullback (H : IsBaseChange h' f' f h) : IsPullback h' f' f h := by
  have key (t : PullbackCone f h) : ∃! c : t.pt ⟶ s, c ≫ h' = t.fst ∧ c ≫ f' = t.snd := by
    obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := H.2 t.pt.ring t.fst.algHom t.snd.algHom
      (congrArg Hom.algHom t.condition)
    have hw : mapGroup h'.algHom f.translation * h'.translation =
        mapGroup f'.algHom h.translation * f'.translation := congrArg Hom.translation H.1
    have hw' : mapGroup t.fst.algHom f.translation * t.fst.translation =
        mapGroup t.snd.algHom h.translation * t.snd.translation :=
      congrArg Hom.translation t.condition
    refine ⟨.mk c ?_ ((mapGroup c h'.translation)⁻¹ * t.fst.translation) ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [← h'.comp_structureMap, ← AlgHom.comp_assoc, hc₁, t.fst.comp_structureMap]
    · rw [mul_smul, t.fst.translation_smul, ← hc₁, mapPoint_comp, ← h'.translation_smul,
        mapPoint_smul, inv_smul_smul]
    · exact Hom.ext hc₁ (mul_inv_cancel_left _ _)
    · refine Hom.ext hc₂ ?_
      have h₃ := congrArg (mapGroup c) hw
      rw [map_mul, map_mul, ← mapGroup_comp, ← mapGroup_comp, hc₁, hc₂] at h₃
      change mapGroup c f'.translation * ((mapGroup c h'.translation)⁻¹ * t.fst.translation) = _
      rw [← mul_right_inj (mapGroup t.snd.algHom h.translation), ← mul_assoc, ← h₃, mul_assoc,
        mul_inv_cancel_left, hw']
    · rintro d ⟨hd₁, hd₂⟩
      have e : d.algHom = c := hc d.algHom ⟨congrArg Hom.algHom hd₁, congrArg Hom.algHom hd₂⟩
      have h₄ : mapGroup d.algHom h'.translation * d.translation = t.fst.translation :=
        congrArg Hom.translation hd₁
      exact Hom.ext e (eq_inv_mul_of_mul_eq (e ▸ h₄))
  choose c hc hc' using key
  exact ⟨⟨H.1⟩, ⟨PullbackCone.IsLimit.mk _ c (fun t ↦ (hc t).1) (fun t ↦ (hc t).2)
    fun t m h₁ h₂ ↦ hc' t m ⟨h₁, h₂⟩⟩⟩

/-- The base change of an étale morphism. -/
theorem IsEtale.exists_isBaseChange (f : p ⟶ r) (hh : IsEtale h) :
    ∃ (s : LisseEtale S F) (h' : s ⟶ p) (f' : s ⟶ q), IsEtale h' ∧ IsBaseChange h' f' f h := by
  let : Algebra r.ring p.ring := f.algHom.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  have : IsScalarTower k r.ring p.ring := .of_algebraMap_eq fun c ↦ (f.algHom.commutes c).symm
  have : Algebra.Etale r.ring q.ring := hh
  let s := p.ofEtale (p.ring ⊗[r.ring] q.ring)
  let i : p.ring →ₐ[k] s.ring := IsScalarTower.toAlgHom k p.ring (p.ring ⊗[r.ring] q.ring)
  have e (c : r.ring) : (Algebra.TensorProduct.includeRight (R := r.ring) (A := p.ring)).toRingHom
      (h.algHom c) = i (f.algHom c) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm
  let j : q.ring →ₐ[k] s.ring :=
    ⟨(Algebra.TensorProduct.includeRight (R := r.ring)).toRingHom, fun c ↦ by
      rw [← h.algHom.commutes, ← i.commutes, ← f.algHom.commutes]
      exact e _⟩
  have e' : j.comp h.algHom = i.comp f.algHom := AlgHom.ext e
  refine ⟨s, p.ofEtaleMap _, .mk j ?_ ((mapGroup j h.translation)⁻¹ * mapGroup i f.translation) ?_,
    isEtale_ofEtaleMap _ _, ?_, ?_⟩
  · rw [← h.comp_structureMap, ← AlgHom.comp_assoc, e', AlgHom.comp_assoc, f.comp_structureMap]
    rfl
  · change _ • mapPoint i p.point = _
    rw [mul_smul, ← mapPoint_smul, f.translation_smul, ← mapPoint_comp, ← e', mapPoint_comp,
      ← h.translation_smul, mapPoint_smul, inv_smul_smul]
  · exact Hom.ext e'.symm ((mul_one _).trans (mul_inv_cancel_left _ _).symm)
  · intro B _ _ a b hab
    let : Algebra r.ring B := (a.comp f.algHom).toRingHom.toAlgebra
    let a' : p.ring →ₐ[r.ring] B := ⟨a.toRingHom, fun _ ↦ rfl⟩
    let b' : q.ring →ₐ[r.ring] B := ⟨b.toRingHom, fun x ↦ (congr($hab x)).symm⟩
    let c : p.ring ⊗[r.ring] q.ring →ₐ[r.ring] B := Algebra.TensorProduct.productMap a' b'
    have hc (x : p.ring) : c (x ⊗ₜ 1) = a x := by simp [c, a']
    have hc' (x : q.ring) : c (1 ⊗ₜ x) = b x := by simp [c, b']
    refine ⟨⟨c.toRingHom, fun x ↦ (hc (algebraMap k p.ring x)).trans (a.commutes x)⟩,
      ⟨AlgHom.ext hc, AlgHom.ext hc'⟩, ?_⟩
    rintro d ⟨hd, hd'⟩
    refine AlgHom.ext fun x ↦ ?_
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero d).trans (map_zero c).symm
    | add x y hx hy => exact (map_add d x y).trans ((congr_arg₂ _ hx hy).trans (map_add c x y).symm)
    | tmul x y =>
      have h₁ : (x ⊗ₜ[r.ring] y : p.ring ⊗[r.ring] q.ring) = x ⊗ₜ 1 * 1 ⊗ₜ y := by simp
      rw [h₁]
      refine (map_mul d _ _).trans (Eq.trans ?_ (map_mul c _ _).symm)
      exact congr_arg₂ _ (congr($hd x).trans (hc x).symm) (congr($hd' y).trans (hc' y).symm)

end LisseEtale

open LisseEtale

variable {φ : Map S T} (hφ : φ.IsSmooth)

variable (F) in
/-- Smooth schemes over the source of a smooth map, as smooth schemes over the target. -/
def lisseMap : LisseEtale S F ⥤ LisseEtale T F where
  obj p := ⟨⟨p.ring, p.structureMap, φ.onPoints p.point⟩, p.finiteType, hφ p.isSmooth⟩
  map f := .mk f.algHom f.comp_structureMap (φ.onGroup _ f.translation)
    ((φ.onPoints_smul ..).symm.trans ((congrArg _ f.translation_smul).trans
      (φ.onPoints_mapPoint ..)))
  map_id _ := Hom.ext rfl (map_one (φ.onGroup _))
  map_comp _ _ := Hom.ext rfl ((map_mul (φ.onGroup _) _ _).trans
    (congrArg (· * _) (φ.onGroup_mapGroup ..)))

theorem LisseEtale.IsEtale.lisseMap {p q : LisseEtale S F} {f : p ⟶ q} (hf : IsEtale f) :
    IsEtale ((lisseMap F hφ).map f) := hf

theorem LisseEtale.IsBaseChange.lisseMap {p q r s : LisseEtale S F} {h' : s ⟶ p} {f' : s ⟶ q}
    {f : p ⟶ r} {h : q ⟶ r} (H : IsBaseChange h' f' f h) :
    IsBaseChange ((lisseMap F hφ).map h') ((lisseMap F hφ).map f') ((lisseMap F hφ).map f)
      ((lisseMap F hφ).map h) :=
  ⟨by rw [← Functor.map_comp, ← Functor.map_comp, H.1], H.2⟩

theorem coverPreserving_lisseMap :
    CoverPreserving (lisseEtaleTopology S F) (lisseEtaleTopology T F) (lisseMap F hφ) where
  cover_preserve hR P := by
    obtain ⟨q, f, hf, hf', hP⟩ := hR P
    exact ⟨_, _, Sieve.image_mem_functorPushforward _ _ hf, hf'.lisseMap hφ, hP⟩

instance isContinuous_lisseMap :
    (lisseMap F hφ).IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology T F) where
  op_comp_isSheaf_of_types G X R hR := by
    have hG := (isSheaf_iff_isSheaf_of_type _ _).1 G.2
    let E : Presieve X := fun Y g ↦ R g ∧ IsEtale g
    have : E.HasPairwisePullbacks := ⟨fun {Y Z} f hf g hg ↦ by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact H.isPullback.hasPullback⟩
    have : (lisseMap F hφ).PreservesPairwisePullbacks E := ⟨fun Y Z f g _ hg ↦ by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact preservesLimit_of_preserves_limit_cone H.isPullback.isLimit
        ((isLimitMapConePullbackConeEquiv _ H.1).symm (H.lisseMap hφ).isPullback.isLimit)⟩
    have hE : Sieve.generate E ∈ lisseEtaleTopology S F X := fun P ↦ by
      obtain ⟨q, f, h₁, h₂, h₃⟩ := hR P
      exact ⟨q, f, Sieve.le_generate E q f ⟨h₁, h₂⟩, h₂, h₃⟩
    refine Presieve.isSheafFor_subsieve_aux _ (S := Sieve.generate E)
      ((Sieve.generate_le_iff _ _).2 fun _ _ h ↦ h.1) ?_ fun Y f _ ↦ ?_
    · rw [← Presieve.isSheafFor_iff_generate,
        Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
        Presieve.isSheafFor_iff_generate, Sieve.generate_map_eq_functorPushforward]
      exact hG _ ((coverPreserving_lisseMap hφ).cover_preserve hE)
    · intro x y₁ y₂ hy₁ hy₂
      apply (hG.isSeparated _ ((coverPreserving_lisseMap hφ).cover_preserve
        ((lisseEtaleTopology S F).pullback_stable f hE))).ext
      rintro Y _ ⟨Z, g, h, hg, rfl⟩
      simpa using! congrArg _ ((hy₁ g hg).trans (hy₂ g hg).symm)

end WebsterWilliamson.QuotientStack
