import Canon.Lemmas.MainEquivalence.ProjectiveLine.ComplementMaps
import Canon.Lemmas.MainEquivalence.ProjectiveLine.HorizontalGenerator

/-!
# Maps between objects pulled back to a punctured line

Sections that are pulled back to the product with a punctured line are the horizontal ones, and
their multiples by the inverse of the coordinate are a complement of the derivatives. So the maps
between pulled back objects are the sum of the maps that are pulled back and of those of the
preceding degree.

## Main definition

* `CategoryTheory.IsPuncturedPullback`: the property of sections.

## Main result

* `CategoryTheory.IsFreeGenerator.exists_bijective_coprod`: the maps.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

open Category Limits Pretriangulated

/-- An additive map whose image contains the kernel of `d`, and whose multiple by `s` is bijective
to the cokernel of `d`. -/
structure IsPuncturedPullback {E M N : Type*} [Ring E] [AddCommGroup M] [AddCommGroup N]
    [Module E N] (d s : E) (u : M →+ N) : Prop where
  exists_eq (y : N) (hy : d • y = 0) : ∃ m, u m = y
  exists_add (y : N) : ∃ m z, s • u m + d • z = y
  eq_zero (m : M) (z : N) (h : s • u m = d • z) : m = 0

namespace IsPuncturedPullback

variable {E M N : Type*} [Ring E] [AddCommGroup M] [AddCommGroup N] [Module E N] {d s : E}
  {u : M →+ N} (h : IsPuncturedPullback d s u)

include h

theorem eq_zero_of_apply_eq_zero {m : M} (hm : u m = 0) : m = 0 :=
  h.eq_zero m 0 (by rw [hm, smul_zero, smul_zero])

/-- Isomorphic modules. -/
theorem comp {N' : Type*} [AddCommGroup N'] [Module E N'] {g : N →ₗ[E] N'}
    (hg : Function.Bijective g) : IsPuncturedPullback d s (g.toAddMonoidHom.comp u) where
  exists_eq y hy := by
    obtain ⟨y, rfl⟩ := hg.2 y
    obtain ⟨m, rfl⟩ := h.exists_eq y (hg.1 (by rw [map_smul, hy, map_zero]))
    exact ⟨m, rfl⟩
  exists_add y := by
    obtain ⟨y, rfl⟩ := hg.2 y
    obtain ⟨m, z, rfl⟩ := h.exists_add y
    refine ⟨m, g z, ?_⟩
    rw [map_add, map_smul, map_smul]
    rfl
  eq_zero m z hm := by
    obtain ⟨z, rfl⟩ := hg.2 z
    refine h.eq_zero m z (hg.1 ?_)
    rw [map_smul, map_smul]
    exact hm

end IsPuncturedPullback

universe w w'

variable {k A C C' D E : Type*} [Field k] [Ring A] [Algebra k A] [Category* C] [Category* C']
  [Ring D] [Algebra k D] [Ring E] [Algebra k E] [HasShift C ℤ] [HasShift C' ℤ] [Preadditive C]
  [Preadditive C'] [Linear k C] [Linear k C'] [(shiftFunctor C (1 : ℤ)).Additive]
  [(shiftFunctor C (1 : ℤ)).Linear k] [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C'] {Q : C ⥤ C'} [Q.Additive] [Q.Linear k] [Q.CommShift ℤ]
  {H : C ⥤ ModuleCat.{w} D} [H.Additive] [H.Linear k] {H' : C' ⥤ ModuleCat.{w'} E} [H'.Additive]
  [H'.Linear k] {V : C} {e : H.obj V} {V' : C'} {e' : H'.obj V'}

namespace IsFreeGenerator

/-- **Maps between objects pulled back to a punctured line** are the sum of those that are pulled
back and of those of the preceding degree. -/
theorem exists_bijective_coprod (h : IsFreeGenerator H e) (h' : IsFreeGenerator H' e')
    (u : ∀ M : C, H.obj M →+ H'.obj (Q.obj M))
    (hu : ∀ {M M' : C} (f : M ⟶ M') m, (H'.map (Q.map f)).hom (u M m) = u M' ((H.map f).hom m))
    {φ : D →ₐ[k] E} {d s : E} {δ : Q.obj V ⟶ V'⟦(1 : ℤ)⟧}
    (T : IsDerivationTriangle φ (h'.action (k := k)) (Q.mapRight (h.action (k := k))) d
      (h'.lift (u V e)) δ) (hs : ∀ P, φ P * s = s * φ P)
    (hd : ∀ M, IsPuncturedPullback d s (u M)) {N : C} (β : A →ₐ[k] End N) :
    ∃ i : ActionHom (h.action (k := k)) β →ₗ[A ⊗[k] D] ActionHom (Q.mapRight (h.action (k := k)))
        ((Q.mapEndAlgHom _).comp (((shiftFunctor C (1 : ℤ)).mapEndAlgHom N).comp β)),
      Function.Bijective ((ActionHom.map Q (h.action (k := k))
        (((shiftFunctor C (1 : ℤ)).mapEndAlgHom N).comp β)).coprod i) := by
  let q := h'.lift (u V e)
  let ρ := h'.action (k := k)
  have hv {M : C} (y : V ⟶ M) : (H'.map (q ≫ Q.map y)).hom e' = u M ((H.map y).hom e) := by
    rw [H'.map_comp, ← hu]
    exact congrArg (H'.map (Q.map y)).hom (h'.map_lift _)
  have hP {M : C'} (P : E) (x : V' ⟶ M) :
      (H'.map ((ρ P).unop ≫ x)).hom e' = P • (H'.map x).hom e' := by
    rw [H'.map_comp, ← map_smul]
    exact congrArg (H'.map x).hom (h'.map_action P)
  have h0 {M : C} {y : V ⟶ M} (hy : (H.map y).hom e = 0) : y = 0 :=
    h.hom_ext (hy.trans (by rw [H.map_zero]; rfl))
  -- the properties of sections in terms of maps
  have h₁ {M : C} (f : V' ⟶ Q.obj M) (hf : (ρ d).unop ≫ f = 0) : ∃ y : V ⟶ M, q ≫ Q.map y = f := by
    obtain ⟨m, hm⟩ := (hd M).exists_eq ((H'.map f).hom e') (by rw [← hP, hf, H'.map_zero]; rfl)
    exact ⟨h.lift m, h'.hom_ext (by rw [hv, h.map_lift, hm])⟩
  have h₂ {M : C} (f : V' ⟶ Q.obj M) :
      ∃ (y : V ⟶ M) (w : V' ⟶ Q.obj M), (ρ s).unop ≫ q ≫ Q.map y + (ρ d).unop ≫ w = f := by
    obtain ⟨m, z, hm⟩ := (hd M).exists_add ((H'.map f).hom e')
    refine ⟨h.lift m, h'.lift z, h'.hom_ext ?_⟩
    rw [← hm, H'.map_add]
    change (H'.map _).hom e' + (H'.map _).hom e' = _
    rw [hP, hP, hv, h.map_lift, h'.map_lift]
  have h₃ {M : C} {y : V ⟶ M} {w : V' ⟶ Q.obj M}
      (hw : (ρ s).unop ≫ q ≫ Q.map y = (ρ d).unop ≫ w) : y = 0 :=
    h0 ((hd M).eq_zero _ ((H'.map w).hom e') (by rw [← hv, ← hP, ← hP, hw]))
  have h₄ {M : C} {y : V ⟶ M} (hy : q ≫ Q.map y = 0) : y = 0 :=
    h₃ (w := 0) (by rw [hy, comp_zero, comp_zero])
  let β' := ((shiftFunctor C (1 : ℤ)).mapEndAlgHom N).comp β
  let g : ActionHom (h.action (k := k)) β →ₗ[A ⊗[k] D] ActionHom (ρ.comp φ)
      ((Q.mapEndAlgHom N).comp β) :=
    (ActionHom.smulEnd _ _ s hs).comp ((T.horizontal _).comp (ActionHom.map Q _ β))
  let j := ((Q.commShiftIso (1 : ℤ)).app N).symm
  have hj (a : A) : (Q.map (β a))⟦(1 : ℤ)⟧' ≫ j.hom = j.hom ≫ Q.map ((β a)⟦(1 : ℤ)⟧' ) :=
    Q.commShiftIso_inv_naturality (β a) (1 : ℤ)
  let c := T.connecting (α := (Q.mapEndAlgHom _).comp β) (α' := (Q.mapEndAlgHom _).comp β') j hj
  have hc := T.exact_smulEnd_connecting (α := (Q.mapEndAlgHom _).comp β)
    (α' := (Q.mapEndAlgHom _).comp β') j hj
  have hc' := T.exact_connecting_horizontal (α := (Q.mapEndAlgHom _).comp β)
    (α' := (Q.mapEndAlgHom _).comp β') j hj
  have hq := T.exact_horizontal_smulEnd (α := (Q.mapEndAlgHom _).comp β')
  refine ⟨c.comp g, (injective_iff_map_eq_zero _).2 fun ⟨y, x⟩ hx => ?_, fun f => ?_⟩
  · rw [LinearMap.coprod_apply] at hx
    have h1 := congrArg (T.horizontal _) hx
    rw [map_add, map_zero, LinearMap.comp_apply, hc'.apply_apply_eq_zero, add_zero] at h1
    obtain rfl : y = 0 := h₄ h1
    rw [map_zero, zero_add] at hx
    obtain ⟨w, hw⟩ := (hc _).1 hx
    obtain rfl : x = 0 := h₃ hw.symm
    rfl
  · obtain ⟨y, hy⟩ := h₁ _ (hq.apply_apply_eq_zero f)
    obtain ⟨x, hx⟩ := (hc' (f - ActionHom.map Q _ β' y)).1 (by
      rw [map_sub, sub_eq_zero]
      exact hy.symm)
    obtain ⟨x, w, rfl⟩ := h₂ x
    have h5 : c (g x) = f - ActionHom.map Q _ β' y :=
      ((c.map_add _ _).trans ((congrArg (_ + ·) (hc.apply_apply_eq_zero w)).trans
        (add_zero _))).symm.trans hx
    exact ⟨(y, x), (congrArg (_ + ·) h5).trans (add_sub_cancel _ _)⟩

end IsFreeGenerator

end CategoryTheory

end
