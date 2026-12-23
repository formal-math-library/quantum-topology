import Canon.Lemmas.MainEquivalence.HighestParts.DegreeTransformations
import Canon.Lemmas.MainEquivalence.Kernels.PulledValues
import Canon.Lemmas.MainEquivalence.Kernels.RestrictedParts

/-!
# Largest parts of the values at objects with degrees

Let two contravariant functors on objects with degrees have values in one category, which has
restrictions, one for each degree.  Let the restrictions of their values at objects of one degree be
isomorphic, and let maps to and from the values of the first functor be maps of their restrictions.
Then these values are largest parts of those of the second functor.

## Main result

* `MainEquivalence.exists_largestParts_of_degrees`
-/

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C₀ C 𝒮₁ 𝒮₂ D : Type*} [Category* C₀] [MonoidalCategory C₀] [Category* C]
  [MonoidalCategory C] [Category* 𝒮₁] [MonoidalCategory 𝒮₁] [Category* 𝒮₂] [MonoidalCategory 𝒮₂]
  [Category* D] {E : ℕ → Type*} [∀ w, Category* (E w)] {P : ObjectProperty (Discrete ℕ × C₀)}
  [P.IsMonoidal] {𝒦₁ : 𝒮₁ ⥤ D} {𝒦₂ : 𝒮₂ ⥤ D} {m : ValueTensor 𝒦₁} (p : m.CrossTensor 𝒦₂)
  {N : P.FullSubcategory ⥤ C} [N.Monoidal] {W₁ : Cᵒᵖ ⥤ 𝒮₁} [W₁.Monoidal]
  {W₂ : P.FullSubcategoryᵒᵖ ⥤ 𝒮₂} [W₂.Monoidal] {r : ∀ w, D ⥤ E w}

/-- **Largest parts of the values at objects with degrees**, from isomorphisms in each degree. -/
theorem exists_largestParts_of_degrees
    (hN : ∀ q Z, Function.Bijective
      ((r q.obj.1.as).map : (𝒦₁.obj (W₁.obj (op (N.obj q))) ⟶ Z) → _))
    (hN' : ∀ q Z, Function.Injective
      ((r q.obj.1.as).map : (Z ⟶ 𝒦₁.obj (W₁.obj (op (N.obj q)))) → _))
    (hP : ∀ {q q' : P.FullSubcategory} {f : 𝒦₁.obj (W₁.obj (op (N.obj q))) ⟶ 𝒦₂.obj (W₂.obj (op q))}
        {g : 𝒦₁.obj (W₁.obj (op (N.obj q'))) ⟶ 𝒦₂.obj (W₂.obj (op q'))},
      IsIso ((r q.obj.1.as).map f) → IsIso ((r q'.obj.1.as).map g) →
        IsIso ((r (q.obj.1.as + q'.obj.1.as)).map (p.tensor f g)))
    (e : ∀ w, Nonempty ((degreeInclusion P w ⋙ N).op ⋙ W₁ ⋙ 𝒦₁ ⋙ r w ≅
      (degreeInclusion P w).op ⋙ W₂ ⋙ 𝒦₂ ⋙ r w)) :
    ∃ (t : ValueTensor.LargestParts (p.comap W₁ W₂)) (a : N.op ⋙ W₁ ⋙ 𝒦₁ ≅ t.functor),
      ∀ q, IsIso ((r q.unop.obj.1.as).map (a.hom.app q ≫ t.incl q)) := by
  let d (V : P.FullSubcategoryᵒᵖ) : ℕ := V.unop.obj.1.as
  let j {i : ℕ} {V : P.FullSubcategoryᵒᵖ} (h : d V = i) :
      (r i).obj (𝒦₁.obj (W₁.obj (N.op.obj V))) ≅ (r i).obj (𝒦₂.obj (W₂.obj V)) :=
    h ▸ (e (d V)).some.app (op ⟨V.unop.obj.2, V.unop.property⟩)
  have hj {i : ℕ} {V W : P.FullSubcategoryᵒᵖ} (hV : d V = i) (hW : d W = i) (v : V ⟶ W) :
      (r i).map ((W₁ ⋙ 𝒦₁).map (N.op.map v)) ≫ (j hW).hom =
        (j hV).hom ≫ (r i).map ((W₂ ⋙ 𝒦₂).map v) := by
    obtain ⟨⟨⟨⟨v'⟩, V⟩, hV'⟩⟩ := V
    obtain ⟨⟨⟨⟨w'⟩, W⟩, hW'⟩⟩ := W
    obtain rfl : v' = i := hV
    obtain rfl : w' = v' := hW
    obtain ⟨⟨⟨x, f⟩⟩⟩ := v
    obtain rfl : x = 𝟙 _ := Subsingleton.elim _ _
    exact (e w').some.hom.naturality (Quiver.Hom.op (ObjectProperty.homMk f :
      (⟨W, hW'⟩ : (ofDegreeProperty P w').FullSubcategory) ⟶ ⟨V, hV'⟩))
  have hT (V V' : P.FullSubcategoryᵒᵖ) (Z) : Function.Bijective ((r (d (V ⊗ V'))).map :
      ((W₁ ⋙ 𝒦₁).obj (N.op.obj V ⊗ N.op.obj V') ⟶ Z) → _) := by
    let i := (W₁ ⋙ 𝒦₁).mapIso (Functor.Monoidal.μIso N V.unop V'.unop).op
    have h := hN (V ⊗ V').unop Z
    refine ⟨fun f g hf => (cancel_epi i.hom).1 (h.1 ?_), fun g => ?_⟩
    · rw [Functor.map_comp, Functor.map_comp, hf]
    · obtain ⟨f, hf⟩ := h.2 ((r _).map i.hom ≫ g)
      exact ⟨i.inv ≫ f, ((r _).map_comp _ _).trans ((congrArg ((r _).map i.inv ≫ ·) hf).trans
        (((r _).mapIso i).inv_hom_id_assoc g))⟩
  have hP' {V V' : P.FullSubcategoryᵒᵖ} {f : (W₁ ⋙ 𝒦₁).obj (N.op.obj V) ⟶ (W₂ ⋙ 𝒦₂).obj V}
      {g : (W₁ ⋙ 𝒦₁).obj (N.op.obj V') ⟶ (W₂ ⋙ 𝒦₂).obj V'} (hf : IsIso ((r (d V)).map f))
      (hg : IsIso ((r (d V')).map g)) :
      IsIso ((r (d (V ⊗ V'))).map ((p.comap W₁ W₂).tensor f g)) := by
    have := hP (q := V.unop) (q' := V'.unop) hf hg
    change IsIso ((r _).map (𝒦₁.map (δ W₁ _ _) ≫ p.tensor f g ≫ 𝒦₂.map (μ W₂ _ _)))
    rw [Functor.map_comp, Functor.map_comp]
    exact inferInstance
  obtain ⟨t, a, ha⟩ := (p.comap W₁ W₂).exists_largestParts (N := N.op) r (d := d)
    (fun f => (Discrete.eq_of_hom f.unop.hom.1).symm) (fun V Z => hN V.unop Z)
    (fun V Z => hN' V.unop Z) hT hP' j hj
  exact ⟨t, a, fun q => ha q ▸ inferInstance⟩

end MainEquivalence
