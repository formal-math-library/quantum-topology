import Canon.LanglandsStatement.PerverseCrystal

/-!
# Rational points along maps of prestacks

A map of prestacks in groupoids that is injective on isomorphism classes of rational points keeps
the points with finitely many maps to each rational point.

## Main results

* `SatakeTheory.exists_hom_of_hom_obj`: morphisms from images are images;
* `SatakeTheory.hasFiniteRationalFibres_obj`: finite rational fibres are kept.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] {P' P : ClassicalPrestack k}
  (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- A morphism from the image of a point is, up to isomorphism, the image of a morphism. -/
theorem exists_hom_of_hom_obj {a : P'.obj} {b : P.obj} (ψ : Φ.obj a ⟶ b) :
    ∃ (b' : P'.obj) (m : a ⟶ b') (j : Φ.obj b' ≅ b), Φ.map m ≫ j.hom = ψ := by
  obtain ⟨b', m, hm⟩ := P'.exists_lift a (eqToHom (Φ.w_obj a).symm ≫ P.p.map ψ)
  have hb : P'.p.obj b' = P.p.obj b :=
    IsHomLift.codomain_eq P'.p (eqToHom (Φ.w_obj a).symm ≫ P.p.map ψ) m
  obtain ⟨χ, ⟨hχ, hmχ⟩, -⟩ := P.existsUnique_factor (Φ.map m) ψ
    (eqToHom ((Φ.w_obj b').trans hb)) (by
      have e : P.p.map (Φ.map m) = eqToHom (Φ.w_obj a) ≫ P'.p.map m ≫ eqToHom (Φ.w_obj b').symm :=
        CategoryTheory.Functor.congr_hom Φ.w m
      rw [e, IsHomLift.fac' P'.p (eqToHom (Φ.w_obj a).symm ≫ P.p.map ψ) m]
      simp)
  have : IsIso (P.p.map χ) := hχ ▸ inferInstance
  have := P.isStronglyCocartesian χ
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso P.p (P.p.map χ) χ
  exact ⟨b', m, asIso χ, hmχ⟩

/-- **Maps that are injective on rational points keep finite rational fibres.** -/
theorem hasFiniteRationalFibres_obj
    (hΦ : ∀ b b' : P'.obj, Nonempty (P'.p.obj b ≅ CommAlgCat.of k k) →
      Nonempty (Φ.obj b ≅ Φ.obj b') → Nonempty (b ≅ b'))
    {a : P'.obj} (ha : HasFiniteRationalFibres P' a) : HasFiniteRationalFibres P (Φ.obj a) := by
  intro c ⟨e⟩
  obtain h | ⟨⟨f₀, ψ₀, h₀⟩⟩ := isEmpty_or_nonempty
    {f : P.p.obj (Φ.obj a) ⟶ P.p.obj c // ∃ φ : Φ.obj a ⟶ c, P.p.map φ = f}
  · infer_instance
  obtain ⟨b₀, m₀, j₀, -⟩ := exists_hom_of_hom_obj Φ ψ₀
  have e₀ : P'.p.obj b₀ ≅ CommAlgCat.of k k :=
    eqToIso (Φ.w_obj b₀).symm ≪≫ P.p.mapIso j₀ ≪≫ e
  have := ha b₀ ⟨e₀⟩
  have key : ∀ s : {f : P.p.obj (Φ.obj a) ⟶ P.p.obj c // ∃ φ : Φ.obj a ⟶ c, P.p.map φ = f},
      ∃ g : {f : P'.p.obj a ⟶ P'.p.obj b₀ // ∃ φ : a ⟶ b₀, P'.p.map φ = f},
        s.1 = eqToHom (Φ.w_obj a) ≫ g.1 ≫ e₀.hom ≫ e.inv := by
    rintro ⟨_, ψ, rfl⟩
    obtain ⟨b, m, j, rfl⟩ := exists_hom_of_hom_obj Φ ψ
    have eb : P'.p.obj b ≅ CommAlgCat.of k k :=
      eqToIso (Φ.w_obj b).symm ≪≫ P.p.mapIso j ≪≫ e
    obtain ⟨i⟩ := hΦ b b₀ ⟨eb⟩ ⟨j ≪≫ j₀.symm⟩
    refine ⟨⟨_, m ≫ i.hom, rfl⟩, ?_⟩
    have hm : P.p.map (Φ.map m) = eqToHom (Φ.w_obj a) ≫ P'.p.map m ≫ eqToHom (Φ.w_obj b).symm :=
      CategoryTheory.Functor.congr_hom Φ.w m
    have hj : eqToHom (Φ.w_obj b).symm ≫ P.p.map j.hom = P'.p.map i.hom ≫ e₀.hom ≫ e.inv :=
      (cancel_epi eb.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))
    change P.p.map (Φ.map m ≫ j.hom) = _ ≫ P'.p.map (m ≫ i.hom) ≫ _
    rw [P.p.map_comp, P'.p.map_comp, hm]
    simp only [Category.assoc, hj]
  choose g hg using key
  exact Finite.of_injective g fun s s' h => Subtype.ext (by rw [hg, hg, h])

end SatakeTheory
