import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.MainEquivalence.ShiftedProducts

/-!
# Restriction of products that depend on a degree

Let `j` be an injective map of bialgebras, so that the representations of the first are some of
those of the second.  Products of the latter that depend on a degree in a group `Γ` restrict to
products of the former that depend on an integer, if the degrees of these are multiples of an
element of `Γ`.

## Main result

* `MainEquivalence.ShiftedProducts.exists_restriction`
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra Functor.LaxMonoidal FDComod

noncomputable section

namespace MainEquivalence

/-- **Products that depend on a degree restrict** to representations whose degrees are multiples of
one of them. -/
theorem ShiftedProducts.exists_restriction {k A A' : Type u} {Γ : Type} [Field k] [CommRing A]
    [Bialgebra k A] [AddCommGroup Γ] [CommRing A'] [Bialgebra k A'] {j : A' →ₐc[k] A}
    (hj : Function.Injective j) {ψ : A →ₐc[k] AddMonoidAlgebra k Γ}
    {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ} {l : Γ}
    (hζ : ∀ (M : FDComod k A') (x : ℤ), weightSpace ζ M x =
      weightSpace ψ ((corestrict j.toCoalgHom).obj M) (x • l))
    (E : ShiftedProducts fun v (V : FDComod k A) => weightSpace ψ V v = ⊤) (b : Γ) :
    ∃ E' : ShiftedProducts fun (x : ℤ) (V : FDComod k A') => weightSpace ζ V x = ⊤,
      ∀ n V W, μ (corestrict j.toCoalgHom) V W ≫ (corestrict j.toCoalgHom).map (E'.iso n V W).hom =
        (E.iso (b + n • l) _ _).hom ≫ μ (corestrict j.toCoalgHom) V W := by
  let J := corestrict j.toCoalgHom
  have : J.Full := LanglandsSatake.full_corestrict _ hj
  have : J.Faithful := LanglandsSatake.faithful_corestrict _
  let e (n : ℤ) (V W : FDComod k A') : V ⊗ W ≅ V ⊗ W := J.preimageIso
    ((Functor.Monoidal.μIso J V W).symm ≪≫ E.iso (b + n • l) _ _ ≪≫ Functor.Monoidal.μIso J V W)
  have he (n V W) : μ J V W ≫ J.map (e n V W).hom = (E.iso (b + n • l) _ _).hom ≫ μ J V W := by
    simp [e]
  refine ⟨⟨e, fun n {V V' W W'} f g => J.map_injective ?_, fun n {v V} hV W W' =>
    J.map_injective ?_⟩, he⟩
  · rw [← cancel_epi (μ J V W), J.map_comp, J.map_comp, reassoc_of% he, ← μ_natural_assoc, he,
      ← μ_natural, reassoc_of% E.natural]
  · have ha := E.assoc (b + n • l) ((hζ V v).symm.trans hV) (J.obj W) (J.obj W')
    have hl := E.natural (b + n • l) (μ J V W) (𝟙 (J.obj W'))
    have hr := E.natural (b + n • l) (𝟙 (J.obj V)) (μ J W W')
    have hα : J.obj V ◁ μ J W W' ≫ μ J V (W ⊗ W') ≫ J.map (α_ V W W').inv =
        (α_ _ _ _).inv ≫ μ J V W ▷ J.obj W' ≫ μ J (V ⊗ W) W' := by simp
    rw [tensorHom_id] at hl
    rw [id_tensorHom] at hr
    rw [show b + n • l + v • l = b + (n + v) • l by rw [add_smul, add_assoc]] at ha
    rw [← cancel_epi (μ J V W ▷ J.obj W' ≫ μ J (V ⊗ W) W')]
    simp only [J.map_comp, Category.assoc]
    rw [reassoc_of% he, reassoc_of% hl, ← μ_natural_left, ← comp_whiskerRight_assoc, he,
      comp_whiskerRight_assoc, reassoc_of% ha, associativity_assoc, reassoc_of% he, reassoc_of% hr,
      ← μ_natural_right_assoc, ← whiskerLeft_comp_assoc, he, whiskerLeft_comp_assoc, hα]

end MainEquivalence

end
