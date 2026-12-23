import Canon.Lemmas.MainEquivalence.Separated.Coproduct
import Canon.MainEquivalence.SliceFamily

/-!
# A slice family with the invariant parameter inverted

Where `s` is invertible, the members of a slice family over `R[a, b]`, `a b = s`, are moved by `a`
from those with `a = 1`. So the family over `R[1 / s]` with `a = 1` is a retract of the localised
family, and points of the torus act trivially on it.

## Main results

* `MainEquivalence.SliceFamily.exists_summand`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace ClassicalLanglands.LocalSystemPoint

/-- Maps from an inverse image of a family are determined by their maps of algebras and by their
composites with the map from the family. -/
private theorem hom_ext_of_comp {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {A B C : LocalSystemPoint X G} (m : A ⟶ B) {χ χ' : B ⟶ C}
    (h : m ≫ χ = m ≫ χ') (halg : ∀ b, χ.toBunHom.map.hom b = χ'.toBunHom.map.hom b) : χ = χ' :=
  (existsUnique_factor m (m ≫ χ') χ'.toBunHom.map rfl).unique
    ⟨CommAlgCat.hom_ext (AlgHom.ext halg), h⟩ ⟨rfl, rfl⟩

end ClassicalLanglands.LocalSystemPoint

namespace MainEquivalence.SliceFamily

/-- Points of the multiplicative group are determined by the value of the standard character. -/
private theorem hom_ext_one {M : Type*} [Monoid M] {t t' : Multiplicative (ULift.{u} ℤ) →* M}
    (h : t (.ofAdd ⟨1⟩) = t' (.ofAdd ⟨1⟩)) : t = t' := by
  let i : Multiplicative ℤ →* Multiplicative (ULift.{u} ℤ) :=
    AddEquiv.ulift.symm.toAddMonoidHom.toMultiplicative
  exact MonoidHom.ext fun x => DFunLike.congr_fun (MonoidHom.ext_mint (f := t.comp i)
    (g := t'.comp i) h) (.ofAdd x.toAdd.down)

/-- Maps of algebras extend to a localisation. -/
private theorem exists_lift_away {k A P : Type*} [CommRing k] [CommRing A] [CommRing P]
    [Algebra k A] [Algebra k P] {x : A} (f : A →ₐ[k] P) (hf : IsUnit (f x)) :
    ∃ χ : Localization.Away x →ₐ[k] P, ∀ a, χ (algebraMap _ _ a) = f a :=
  ⟨IsLocalization.Away.liftAlgHom x hf, IsLocalization.Away.lift_eq (g := f.toRingHom) x hf⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {R : Type u} [CommRing R] [Algebra k R]
  {s : R} (S : SliceFamily H X s)
  (g : Multiplicative (ULift.{u} ℤ) →* S.family.toBunPoint.algebra)

/-- With `s` inverted, the family over `R[a, b]` is that with `a = 1`, moved by `a`.
So the latter is a retract of it on which the points of the torus do nothing. -/
theorem exists_summand :
    ∃ (τ ρ : LocalSystemPoint X _) (l : S.family ⟶ τ) (γ : τ ⟶ τ) (i : ρ ⟶ τ) (r : τ ⟶ ρ),
      S.move g (𝟙 _) ≫ l = l ≫ γ ∧ i ≫ r = 𝟙 ρ ∧ i ≫ γ = i ∧
      (∀ x, (l ≫ r ≫ i).toBunHom.map.hom (S.param x) = l.toBunHom.map.hom (S.param x)) ∧
      (letI := l.toBunHom.map.hom.toRingHom.toAlgebra;
        IsLocalization.Away (S.param s) τ.toBunPoint.algebra) ∧
      (letI := ((l ≫ r).toBunHom.map.hom.comp S.param).toRingHom.toAlgebra;
        IsLocalization.Away s ρ.toBunPoint.algebra) := by
  let B' := Localization.Away (S.param s)
  obtain ⟨τ, e, l, hl⟩ := S.family.exists_lift_equiv (Algebra.algHom k _ B')
  -- the parameter `a` is invertible
  have hu : IsUnit (l.toBunHom.map.hom S.pos) := by
    refine isUnit_of_mul_isUnit_left (y := l.toBunHom.map.hom S.neg) ?_
    rw [← map_mul, S.pos_mul_neg, ← isUnit_map_iff e, hl]
    exact IsLocalization.Away.algebraMap_isUnit (S.param s)
  obtain ⟨v, hv⟩ := hu
  let t : Multiplicative (ULift.{u} ℤ) →* τ.toBunPoint.algebra :=
    { toFun := fun n => ↑(v ^ (-n.toAdd.down))
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        exact neg_add _ _ }
  have ht : t (.ofAdd ⟨1⟩) * l.toBunHom.map.hom S.pos = 1 := by
    rw [← hv]
    exact (Units.val_mul _ _).symm.trans (by simp)
  have ht' : t (.ofAdd ⟨-1⟩) = l.toBunHom.map.hom S.pos := hv ▸ by simp [t]
  let ψ : Localization.Away s →ₐ[k] B' := IsLocalization.Away.mapₐ _ _ S.param s
  have hψ : Function.Injective ψ :=
    IsLocalization.Away.mapₐ_injective_of_injective s S.param_injective
  have hψ' (r : R) : ψ (algebraMap _ _ r) = algebraMap _ _ (S.param r) := by
    rw [IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  let f : S.family.toBunPoint.algebra →ₐ[k] B' := e.toAlgHom.comp (S.move t l).toBunHom.map.hom
  have hf (r : R) : f (S.param r) = ψ (algebraMap _ _ r) :=
    (congrArg e (S.move_param t l r)).trans ((hl _).trans (hψ' r).symm)
  have hfψ (x) : f x ∈ ψ.range := by
    obtain ⟨P, rfl⟩ := S.exists_eq x
    induction P using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap _ _ r, by rw [MvPolynomial.eval₂_C]; exact (hf r).symm⟩
    | add P Q hP hQ =>
      rw [MvPolynomial.eval₂_add, map_add]
      exact add_mem hP hQ
    | mul_X P i hP =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
      refine mul_mem hP ?_
      cases i
      · refine ⟨algebraMap _ _ s, ?_⟩
        refine Eq.trans ?_ (congrArg e (S.move_neg t l)).symm
        rw [ht', ← map_mul, S.pos_mul_neg, hl]
        exact hψ' s
      · exact ⟨1, (map_one ψ).trans ((congrArg e ((S.move_pos t l).trans ht)).trans
          (map_one e)).symm⟩
  let φ : S.family.toBunPoint.algebra →ₐ[k] Localization.Away s :=
    (AlgEquiv.ofInjective ψ hψ).symm.toAlgHom.comp (f.codRestrict ψ.range hfψ)
  have hφ (x) : ψ (φ x) = f x :=
    congrArg Subtype.val ((AlgEquiv.ofInjective ψ hψ).apply_symm_apply ⟨f x, hfψ x⟩)
  have hφ' (r : R) : φ (S.param r) = algebraMap _ _ r := hψ ((hφ _).trans (hf r))
  obtain ⟨ρ, e', m, hm⟩ := S.family.exists_lift_equiv φ
  obtain ⟨i, hi, him⟩ := LocalSystemPoint.exists_comp_eq m (S.move t l) e' e ψ fun x => by
    rw [hm, hφ]
    rfl
  obtain ⟨χ, hχ⟩ := exists_lift_away (x := S.param s) φ (by
    rw [hφ']
    exact IsLocalization.Away.algebraMap_isUnit s)
  obtain ⟨r, hr, hlr⟩ := LocalSystemPoint.exists_comp_eq l m e e' χ fun x => by
    rw [hm, hl]
    exact (hχ x).symm
  obtain ⟨θ, hθ⟩ := exists_lift_away (x := S.param s)
    ((Algebra.algHom k _ B').comp (S.move g (𝟙 _)).toBunHom.map.hom) (by
      refine (congrArg (fun x => IsUnit (algebraMap _ B' x)) (S.move_param g (𝟙 _) s)).mpr ?_
      exact IsLocalization.Away.algebraMap_isUnit (S.param s))
  obtain ⟨γ, hγ, hlγ⟩ := LocalSystemPoint.exists_comp_eq l (S.move g (𝟙 _) ≫ l) e e θ fun x => by
    rw [hl]
    exact (hl _).trans (hθ x).symm
  refine ⟨τ, ρ, l, γ, i, r, hlγ.symm, ?_, ?_, fun x => ?_, ?_, ?_⟩
  · refine LocalSystemPoint.hom_ext_of_comp m ?_ fun b => e'.injective ?_
    · rw [← Category.assoc, him, S.move_comp, hlr, Category.comp_id]
      refine Eq.trans ?_ (S.one_move m)
      congr 1
      refine hom_ext_one ?_
      have h : m.toBunHom.map.hom S.pos = 1 := by
        refine e'.injective (hψ ?_)
        rw [hm, hφ, map_one, map_one]
        exact (congrArg e ((S.move_pos t l).trans ht)).trans (map_one e)
      have h' := congrArg r.toBunHom.map.hom ht
      rw [map_mul, map_one] at h'
      refine Eq.trans ?_ h'
      refine (mul_one _).symm.trans (congrArg _ (h.symm.trans ?_))
      rw [← hlr]
      rfl
    · refine (hr _).trans ((congrArg χ (hi b)).trans ?_)
      refine DFunLike.congr_fun (IsLocalization.algHom_ext (.powers s) (f := χ.comp ψ)
        (g := .id k _) (AlgHom.ext fun r => ?_)) (e' b)
      exact (congrArg χ (hψ' r)).trans ((hχ _).trans (hφ' r))
  · refine LocalSystemPoint.hom_ext_of_comp m ?_ fun b => e.injective ?_
    · rw [← Category.assoc, him, S.move_comp, hlγ, S.move_comp, ← S.mul_move]
      congr 1
      refine hom_ext_one (v.isUnit.mul_right_cancel ?_)
      have h := (congrArg γ.toBunHom.map.hom ht).trans (map_one _)
      rw [map_mul] at h
      refine Eq.trans ?_ (h.trans (hv ▸ ht).symm)
      refine (mul_assoc _ _ _).trans (congrArg _ ?_)
      rw [hv]
      refine (map_mul l.toBunHom.map.hom _ _).symm.trans ?_
      refine (congrArg l.toBunHom.map.hom (S.move_pos g (𝟙 _)).symm).trans ?_
      exact congrArg (fun f : S.family ⟶ τ => f.toBunHom.map.hom S.pos) hlγ.symm
    · refine (hγ _).trans ((congrArg θ (hi b)).trans (Eq.trans ?_ (hi b).symm))
      refine DFunLike.congr_fun (IsLocalization.algHom_ext (.powers s) (f := θ.comp ψ)
        (g := ψ) (AlgHom.ext fun r => ?_)) (e' b)
      refine (congrArg θ (hψ' r)).trans ((hθ _).trans (Eq.trans ?_ (hψ' r).symm))
      exact congrArg (algebraMap _ B') (S.move_param g (𝟙 _) r)
  · rw [← Category.assoc, hlr, him]
    exact S.move_param t l x
  · let _ := l.toBunHom.map.hom.toRingHom.toAlgebra
    exact IsLocalization.isLocalization_of_algEquiv (S := B') _
      (AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) fun x => e.symm_apply_eq.2 (hl x).symm)
  · let _ := ((l ≫ r).toBunHom.map.hom.comp S.param).toRingHom.toAlgebra
    refine IsLocalization.isLocalization_of_algEquiv (S := Localization.Away s) _
      (AlgEquiv.ofRingEquiv (f := e'.symm.toRingEquiv) fun x => e'.symm_apply_eq.2 ?_)
    refine (hφ' x).symm.trans ((hm _).symm.trans ?_)
    rw [← hlr]
    rfl

end MainEquivalence.SliceFamily
