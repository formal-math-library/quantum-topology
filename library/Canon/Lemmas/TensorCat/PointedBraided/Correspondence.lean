import Canon.Lemmas.TensorCat.PointedBraided.Realisation

/-!
# From skeletal models to the classification by quadratic forms

* `TensorCat.IsBraidedEquivalence.diag_eq_of_fix`: a skeletal model `Vec_G^(ω,c)` of a category
  with group of simple objects `x` has `c g g` equal to the self-braiding scalar of `x g`.
* `TensorCat.isBraidedEquivalent_iff_exists_mulEquiv_of_models`: for two categories with skeletal
  models, braided equivalence is the same as an isomorphism of groups preserving the
  self-braiding scalars.
-/

universe u v v₁ u₁ v₂ u₂ w w'

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

variable {k : Type u} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {G : Type w} [CommGroup G] [Finite G] {x : G → C} {q : G → kˣ}

/-- If a braided equivalence `F : C ⥤ Vec_G^(ω,c)` takes each `x g` to `δ_g`, then the scalar
`c g g` is the self-braiding scalar of `x g`. -/
theorem IsBraidedEquivalence.diag_eq_of_fix {ζ : mulAbelianCocycles₃ G kˣ}
    {F : C ⥤ VecG k (mulAbelianCocycles₃.toCocycle ζ)} [F.Braided]
    (hF : IsBraidedEquivalence k F) (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g))
    (hfix : ∀ g, Nonempty (F.obj (x g) ≅ VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g))
    (g : G) : ζ.1.2 g g = q g := by
  have hy := VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ)
  obtain ⟨e, he, hs⟩ := hF.exists_mulEquiv_braiding_self hx hy hq
    (r := fun g => ζ.1.2 g g) (VecG.braiding_single_self ζ)
  have hg : e g = g := hy.eq_of_iso ((he g).some.symm ≪≫ (hfix g).some)
  exact (congrArg (fun t => ζ.1.2 t t) hg).symm.trans (hs g)

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {H : Type w'} [CommGroup H] [Finite H] {y : H → D} {r : H → kˣ}

/-- Two categories that have skeletal models matching their groups of simple objects are braided
equivalent exactly when some isomorphism of these groups preserves the self-braiding scalars. -/
theorem isBraidedEquivalent_iff_exists_mulEquiv_of_models
    (hx : IsGroupOfSimples x) (hy : IsGroupOfSimples y)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g))
    (hr : ∀ h, (β_ (y h) (y h)).hom = (r h : k) • 𝟙 (y h ⊗ y h))
    {ζ : mulAbelianCocycles₃ G kˣ} {F : C ⥤ VecG k (mulAbelianCocycles₃.toCocycle ζ)} [F.Braided]
    (hF : IsBraidedEquivalence k F)
    (hFfix : ∀ g, Nonempty (F.obj (x g) ≅ VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g))
    {ζ' : mulAbelianCocycles₃ H kˣ} {F' : D ⥤ VecG k (mulAbelianCocycles₃.toCocycle ζ')}
    [F'.Braided] (hF' : IsBraidedEquivalence k F')
    (hFfix' : ∀ h, Nonempty (F'.obj (y h) ≅ VecG.single k (mulAbelianCocycles₃.toCocycle ζ') h)) :
    IsBraidedEquivalent k C D ↔ ∃ e : G ≃* H, ∀ g, r (e g) = q g := by
  refine ⟨fun ⟨E, hB, hE⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨e, -, he⟩ :=
      IsBraidedEquivalence.exists_mulEquiv_braiding_self (F := E) hE hx hy hq hr
    exact ⟨e, he⟩
  · have h₁ : IsBraidedEquivalent k C (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
      ⟨F, inferInstance, hF⟩
    have h₂ : IsBraidedEquivalent k D (VecG k (mulAbelianCocycles₃.toCocycle ζ')) :=
      ⟨F', inferInstance, hF'⟩
    refine (h₁.trans (VecG.isBraidedEquivalent_of_diag_eq e fun g => ?_)).trans h₂.symm
    rw [hF'.diag_eq_of_fix hy hr hFfix', hF.diag_eq_of_fix hx hq hFfix, he]

end TensorCat

namespace QuadraticMap

/-- An isometry of quadratic forms with multiplicative values is the same as an isomorphism of
the groups, written multiplicatively, that preserves the values. -/
theorem nonempty_isometryEquiv_iff_exists_mulEquiv {A B M : Type*} [AddCommGroup A]
    [AddCommGroup B] [CommGroup M] (Q : QuadraticMap ℤ A (Additive M))
    (Q' : QuadraticMap ℤ B (Additive M)) :
    Nonempty (Q.IsometryEquiv Q') ↔ ∃ e : Multiplicative A ≃* Multiplicative B,
      ∀ g, (Q' (e g).toAdd).toMul = (Q g.toAdd).toMul := by
  refine ⟨fun ⟨φ⟩ => ⟨φ.toLinearEquiv.toAddEquiv.toMultiplicative,
    fun g => congrArg Additive.toMul (φ.map_app g.toAdd)⟩, fun ⟨e, he⟩ => ?_⟩
  exact ⟨⟨(AddEquiv.toMultiplicative.symm e).toIntLinearEquiv,
    fun a => Additive.toMul.injective (he (Multiplicative.ofAdd a))⟩⟩

end QuadraticMap
