import Canon.Lemmas.CategoryTheory.Monoidal.PushValues
import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback

/-!
# Values at a point of maps from the unit of convolution

Let `E'` identify a category `D` with the sheaves over a commutative monoid `U`, with convolution.
The maps from the unit to an object of `D` are the elements of its fibre at the unit of `U`, and so
they have values at every point over the unit.  If pullback to this point is an equivalence, for
example for framed bundles over one point of a curve, the values determine the maps.

## Main definitions

* `SatakeTheory.CoarseFunctor.unitMapValue`: the value at a point.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_unitMapValue`: the values determine the maps.
* `SatakeTheory.CoarseFunctor.unitMapValue_comp`, `SatakeTheory.CoarseFunctor.unitMapValue_add`: the
  values are natural and additive.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {S : Type*} [Category* S] {G : S ⥤ 𝒮} {U : S} [CartesianMonoidalCategory S] [MonObj U]
  {D : Type*} [Category* D] {E' : D ⥤ 𝒜 (G.obj U)} [BraidedCategory S] [IsCommMonObj U]
  [E'.IsEquivalence] [HasConvolution (F.along G) U] {T : 𝒮} {b : T ⟶ G.obj (𝟙_ S)}
  {n : T ⟶ G.obj U}

attribute [local instance] Hom.monoid Hom.commMonoid

variable {C : Type*} [Category* C] {t : C ⥤ 𝒜 T} [t.Full] [t.Faithful] {W Q Q' : C} {N N' : D}
  (hn : b ≫ G.map 1 = n) (i : t.obj W ≅ 𝟙_ (𝒜 T)) (r : (F.map n).obj (E'.obj N) ⟶ t.obj Q)
  (r' : (F.map n).obj (E'.obj N') ⟶ t.obj Q')

/-- **The value at a point** of a map from the unit of convolution. -/
def unitMapValue (m : letI := convolution (F.along G) E'; 𝟙_ D ⟶ N) : W ⟶ Q :=
  t.preimage (i.hom ≫ ε (F.map b) ≫ (F.map b).map ((unitEquiv (F.along G) E' N).symm m) ≫
    (F.comp hn).hom.app (E'.obj N) ≫ r)

/-- **The values determine the maps** if pullback to the point is an equivalence. -/
theorem bijective_unitMapValue [(F.map b).Full] [(F.map b).Faithful] [IsIso r] :
    Function.Bijective (unitMapValue hn i r) := by
  let e : (F.map b).obj (((F.along G).map (1 : 𝟙_ S ⟶ U)).obj (E'.obj N)) ≅ t.obj Q :=
    (F.comp hn).app (E'.obj N) ≪≫ asIso r
  let j : t.obj W ≅ (F.map b).obj (𝟙_ (𝒜 (G.obj (𝟙_ S)))) := i ≪≫ εIso (F.map b)
  let f := (unitEquiv (F.along G) E' N).symm.trans ((Functor.FullyFaithful.ofFullyFaithful
    (F.map b)).homEquiv.trans ((j.symm.homCongr e).trans
      (Functor.FullyFaithful.ofFullyFaithful t).homEquiv.symm))
  have he : e.hom = (F.comp hn).hom.app (E'.obj N) ≫ r := rfl
  refine (congrArg Function.Bijective (funext fun m => congrArg t.preimage ?_)).mp f.bijective
  simp [he, j, Iso.homCongr]
  rfl

/-- The values are natural. -/
theorem unitMapValue_comp (g : N ⟶ N') (g' : Q ⟶ Q')
    (h : (F.map n).map (E'.map g) ≫ r' = r ≫ t.map g') (m) :
    letI := convolution (F.along G) E'
    unitMapValue hn i r' (m ≫ g) = unitMapValue hn i r m ≫ g' := by
  let := convolution (F.along G) E'
  refine t.map_injective ?_
  obtain ⟨m, rfl⟩ := (unitEquiv (F.along G) E' N).surjective m
  have h' := (F.comp hn).hom.naturality_assoc (E'.map g) r'
  dsimp only [Functor.comp_map] at h'
  rw [t.map_comp, unitMapValue, unitMapValue, t.map_preimage, t.map_preimage, unitEquiv_comp,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [Functor.map_comp, Category.assoc]
  refine congrArg (fun x => i.hom ≫ ε (F.map b) ≫ (F.map b).map m ≫ x) ?_
  exact h'.trans ((congrArg (fun x => (F.comp hn).hom.app (E'.obj N) ≫ x) h).trans
    (Category.assoc _ _ _).symm)

/-- The values are additive. -/
theorem unitMapValue_add [∀ A, Preadditive (𝒜 A)] [Preadditive D] [Preadditive C]
    [∀ {A B : 𝒮} (f : A ⟶ B), (F.map f).Additive] [E'.Additive] [t.Additive] (m m') :
    unitMapValue hn i r (m + m') = unitMapValue hn i r m + unitMapValue hn i r m' := by
  let := convolution (F.along G) E'
  have {A B : S} (f : A ⟶ B) : ((F.along G).map f).Additive :=
    inferInstanceAs (F.map (G.map f)).Additive
  refine t.map_injective ?_
  rw [t.map_add, unitMapValue, unitMapValue, unitMapValue, t.map_preimage, t.map_preimage,
    t.map_preimage]
  have h : (unitEquiv (F.along G) E' N).symm (m + m') =
      (unitEquiv (F.along G) E' N).symm m + (unitEquiv (F.along G) E' N).symm m' := by
    rw [Equiv.symm_apply_eq, unitEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]

end SatakeTheory.CoarseFunctor

end
