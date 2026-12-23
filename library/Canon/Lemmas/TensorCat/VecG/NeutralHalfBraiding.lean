import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory
import Canon.Lemmas.TensorCat.VecG.DirectSum

/-!
# Half-braidings with the objects of degree one of graded vector spaces

In the vector spaces graded by a group, without twist, every object passes the objects whose
basis vectors all have degree `1` by the exchange of the tensor factors
(`TensorCat.VecG.neutralHalfBraiding`).
-/

universe u v

noncomputable section

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {D : ObjectProperty (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))}

/-- The exchange of the tensor factors with an object of degree `1` preserves the degrees. -/
theorem degPreserving_neutralExchange (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    {V : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (hV : ∀ i : V.ι, V.deg i = 1) :
    Obj.DegPreserving (X ⊗ V) (V ⊗ X) (Equiv.prodComm X.ι V.ι) := fun p => by
  change V.deg p.2 * X.deg p.1 = X.deg p.1 * V.deg p.2
  rw [hV p.2, one_mul, mul_one]

/-- The exchange of the tensor factors with an object of degree `1`. -/
def neutralExchange (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    {V : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (hV : ∀ i : V.ι, V.deg i = 1) :
    X ⊗ V ≅ V ⊗ X :=
  monoIso (Equiv.prodComm X.ι V.ι) (degPreserving_neutralExchange X hV) fun _ : X.ι × V.ι => 1

/-- The exchange of the tensor factors is monomial, with all scalars one. -/
theorem neutralExchange_hom (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    {V : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (hV : ∀ i : V.ι, V.deg i = 1) :
    (neutralExchange X hV).hom = mono (Equiv.prodComm X.ι V.ι)
      (degPreserving_neutralExchange X hV)
      (fun _ : X.ι × V.ι => ((1 : kˣ) : k)) :=
  rfl

/-- The exchange of the tensor factors, as a half-braiding relative to objects of degree `1`. -/
def neutralHalfBraiding (hD : ∀ V, D V → ∀ i : V.ι, V.deg i = 1)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) : RelativeHalfBraiding D X where
  β V hV := neutralExchange X (hD V hV)
  monoidal V V' hV hV' h := by
    rw [neutralExchange_hom X (hD _ h), neutralExchange_hom X (hD V hV),
      neutralExchange_hom X (hD V' hV'),
      associator_inv_eq X V V', associator_hom_eq V X V', associator_inv_eq V V' X,
      mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    rintro ⟨x, v, v'⟩
    change ((1 : kˣ) : k) = ((1⁻¹ : kˣ) : k) * (((1 : kˣ) : k) * (((1 : kˣ) : k) *
      (((1 : kˣ) : k) * ((1⁻¹ : kˣ) : k))))
    simp
  naturality {V V'} hV hV' f := by
    apply hom_ext
    rintro ⟨x, v⟩ ⟨v', x'⟩
    rw [neutralExchange_hom X (hD V' hV'), neutralExchange_hom X (hD V hV), mat_comp_mono, mat_mono_comp]
    change mat (X ◁ f) (x, v) (x', v') * ((1 : kˣ) : k) =
      ((1 : kˣ) : k) * mat (f ▷ X) (v, x) (v', x')
    rw [mat_whiskerLeft, mat_whiskerRight, Units.val_one, one_mul, mul_one]

end TensorCat.VecG
