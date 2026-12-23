/-
Graded vector spaces: the vector spaces without grading inside the vector spaces graded by a
group, and the conjugation action on them.
-/
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.ConjugationDiscrete

/-!
# The component of degree `1` of `Vec_G` under conjugation

The vector spaces graded by the group with one element are the vector spaces; the homomorphism
from that group to `G` puts them into `Vec_G` in degree `1`. Conjugation by `g` fixes the degree
`1`, so that it carries the image of a vector space to an isomorphic object:

* `TensorCat.VecG.unitCocycleHom k G`: the homomorphism from the group with one element;
* `TensorCat.VecG.unitObj X`: the object of `Vec_G` with the basis of `X`, all in degree `1`;
* `TensorCat.VecG.conjUnitApp g X`: the isomorphism from the conjugate by `g` of `unitObj X` to
  `unitObj X`, with the identity matrix;
* `TensorCat.VecG.conjUnitApp_naturality`, `TensorCat.VecG.conjUnitApp_unit`,
  `TensorCat.VecG.conjUnitApp_tensor`, `TensorCat.VecG.conjUnitApp_mul`: these isomorphisms are
  natural, compatible with the unit and the tensor comparison maps, and with the composition
  of two conjugations;
* `TensorCat.VecG.crossedIso_unit`: on the image of the vector spaces the crossed braiding
  `crossedIso` is the exchange of the factors.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

/-- The homomorphism from the group with one element to `G`, compatible with the trivial
3-cocycles. -/
def unitCocycleHom :
    CocycleHom (k := k)
      (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))
      (1 : mulCocycles₃ G kˣ) where
  toMonoidHom := 1
  map_cocycle _ _ _ := rfl

/-- The homomorphism of `unitCocycleHom k G` sends the one element to `1`. -/
theorem unitCocycleHom_apply (a : PUnit.{1}) : (unitCocycleHom k G).toMonoidHom a = 1 := rfl

/-- The homomorphism of `unitCocycleHom k G` is injective. -/
theorem unitCocycleHom_injective : Function.Injective (unitCocycleHom k G).toMonoidHom :=
  fun _ _ _ => Subsingleton.elim _ _

variable {k G}

/-- The object of `Vec_G` with the basis of the vector space `X`, all of it in degree `1`. -/
abbrev unitObj (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    VecG k (1 : mulCocycles₃ G kˣ) :=
  pushObj 1 (unitCocycleHom k G).toMonoidHom X

/-- All basis vectors of `unitObj X` have degree `1`. -/
theorem deg_unitObj
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))
    (i : (unitObj (G := G) X).ι) : (unitObj (G := G) X).deg i = 1 := rfl

/-- The identity of the index set preserves degrees from the conjugate by `g` of `unitObj X` to
`unitObj X`: conjugation fixes the degree `1`. -/
theorem degPreserving_conj_unit (g : G)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    Obj.DegPreserving (conjObj g (unitObj X)) (unitObj X) (Equiv.refl X.ι) := fun _ => by
  change (1 : G) = g * 1 * g⁻¹
  rw [mul_one, mul_inv_cancel]

/-- The isomorphism from the conjugate by `g` of `unitObj X` to `unitObj X`: the identity
matrix. -/
def conjUnitApp (g : G)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    conjObj g (unitObj X) ≅ unitObj X :=
  monoIso (X := conjObj g (unitObj X)) (Y := unitObj X) (Equiv.refl X.ι)
    (degPreserving_conj_unit g X) (fun _ => 1)

/-- The morphism of `conjUnitApp g X` is the monomial morphism of the identity bijection with
all coefficients `1`. -/
theorem conjUnitApp_hom (g : G)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    (conjUnitApp g X).hom =
      mono (X := conjObj g (unitObj X)) (Y := unitObj X) (Equiv.refl X.ι)
        (degPreserving_conj_unit g X) (fun _ => 1) :=
  mono_congr (he := degPreserving_conj_unit g X) (fun _ => rfl) (fun _ => Units.val_one)

/-- The matrix of `conjUnitApp g X` is the identity matrix. -/
theorem mat_conjUnitApp_hom (g : G)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))
    (i j : X.ι) : mat (conjUnitApp (G := G) g X).hom i j = if i = j then 1 else 0 := by
  rw [conjUnitApp_hom, mat_mono_apply]
  rfl

/-- The isomorphisms `conjUnitApp g X` are natural in `X`. -/
theorem conjUnitApp_naturality (g : G)
    {X Y : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))}
    (f : X ⟶ Y) :
    conjMap g (pushMap 1 (unitCocycleHom k G).toMonoidHom f) ≫ (conjUnitApp g Y).hom =
      (conjUnitApp g X).hom ≫ pushMap 1 (unitCocycleHom k G).toMonoidHom f := by
  apply hom_ext
  intro i j
  rw [conjUnitApp_hom, conjUnitApp_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul]
  rfl

/-- At the unit object `conjUnitApp g` carries the unit comparison map of the composite of the
inclusion with conjugation by `g` to that of the inclusion. -/
theorem conjUnitApp_unit (g : G) :
    (pushε (conjCocycleHom k G g)).hom ≫ conjMap g (pushε (unitCocycleHom k G)).hom ≫
        (conjUnitApp g (𝟙_ (VecG k
          (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))))).hom =
      (pushε (unitCocycleHom k G)).hom := by
  rw [pushε_hom_eq, pushε_hom_eq, conjUnitApp_hom, conjMap_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The isomorphisms `conjUnitApp g` are compatible with the tensor comparison maps of the
inclusion and of its composite with conjugation by `g`. -/
theorem conjUnitApp_tensor (g : G)
    (X Y : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    (pushμ (conjCocycleHom k G g) (unitObj X) (unitObj Y)).hom ≫
        conjMap g (pushμ (unitCocycleHom k G) X Y).hom ≫ (conjUnitApp g (X ⊗ Y)).hom =
      ((conjUnitApp g X).hom ⊗ₘ (conjUnitApp g Y).hom) ≫
        (pushμ (unitCocycleHom k G) X Y).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, conjUnitApp_hom, conjUnitApp_hom, conjUnitApp_hom,
    conjMap_mono, tensorHom_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The isomorphisms `conjUnitApp` are compatible with the composition of two conjugations. -/
theorem conjUnitApp_mul (g h : G)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    conjMap g (conjUnitApp h X).hom ≫ (conjUnitApp g X).hom =
      (conjCompApp g h (unitObj X)).hom ≫ (conjUnitApp (g * h) X).hom := by
  rw [conjCompApp_hom, conjUnitApp_hom, conjUnitApp_hom, conjUnitApp_hom, conjMap_mono,
    mono_comp_mono, mono_comp_mono]

/-- A family of morphisms from the conjugates by `g` of the objects `unitObj X` to these
objects that is natural in `X` and carries the unit comparison map of the composite of the
inclusion with conjugation by `g` to that of the inclusion is the family `conjUnitApp g`: its
value at the unit object is the identity matrix, and every basis vector of `X` is the image of
the basis vector of the unit object under a linear map. -/
theorem eq_conjUnitApp_of_naturality (g : G)
    (t : ∀ X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)),
      conjObj g (unitObj X) ⟶ unitObj X)
    (hn : ∀ {X Y : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))}
      (f : X ⟶ Y), conjMap g (pushMap 1 (unitCocycleHom k G).toMonoidHom f) ≫ t Y =
        t X ≫ pushMap 1 (unitCocycleHom k G).toMonoidHom f)
    (h1 : (pushε (conjCocycleHom k G g)).hom ≫ conjMap g (pushε (unitCocycleHom k G)).hom ≫
        t (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))) =
      (pushε (unitCocycleHom k G)).hom)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    t X = (conjUnitApp g X).hom := by
  have h1' : mat (t (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))))) PUnit.unit PUnit.unit = 1 := by
    have h := congrArg (fun f => mat f PUnit.unit PUnit.unit) h1
    beta_reduce at h
    rw [pushε_hom_eq, pushε_hom_eq, conjMap_mono, mat_mono_comp, mat_mono_comp,
      mat_mono_apply, one_mul, one_mul] at h
    exact h.trans (if_pos rfl)
  apply hom_ext
  intro i j
  rw [mat_conjUnitApp_hom]
  let e : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) ⟶ X :=
    ofMat (Matrix.of fun _ l => if l = i then 1 else 0)
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  have h := congrArg (fun f => mat f PUnit.unit j) (hn e)
  beta_reduce at h
  rw [mat_comp_apply, mat_comp_apply] at h
  change ∑ l : X.ι, (if l = i then (1 : k) else 0) * mat (t X) l j =
    ∑ u : PUnit.{1}, mat (t (𝟙_ _)) PUnit.unit u * (if j = i then (1 : k) else 0) at h
  rw [Fintype.sum_eq_single i (fun l hl => by rw [if_neg hl, zero_mul]), if_pos rfl, one_mul,
    Fintype.sum_unique] at h
  rw [h]
  change mat (t (𝟙_ _)) PUnit.unit PUnit.unit * _ = _
  rw [h1', one_mul]
  exact if_congr eq_comm rfl rfl

/-- The identity of the index set preserves degrees from the conjugate by `1` of `X` to `X`. -/
theorem degPreserving_one_conj (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (conjObj 1 X) X (Equiv.refl X.ι) :=
  fun i => (degPreserving_conj_one X i).symm

/-- The inverse of `conjOneApp X` as the monomial morphism of the identity bijection, with all
coefficients `1`. -/
theorem conjOneApp_inv_eq (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjOneApp X).inv =
      mono (X := conjObj 1 X) (Y := X) (Equiv.refl X.ι) (degPreserving_one_conj X)
        (fun _ => 1) :=
  (conjOneApp_inv X).trans (mono_congr (fun _ => rfl) (fun _ => rfl))

/-- On the image of the vector spaces the crossed braiding is the exchange of the factors: the
image of the braiding of two vector spaces is the crossed braiding of their images, followed by
the isomorphism from conjugation by `1` to the identity. -/
theorem crossedIso_unit
    (X Y : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))) :
    (pushμ (unitCocycleHom k G) X Y).hom ≫
        pushMap 1 (unitCocycleHom k G).toMonoidHom (β_ X Y).hom =
      (crossedIso 1 (unitObj X) (deg_unitObj X) (unitObj Y)).hom ≫
        (conjOneApp (unitObj Y)).inv ▷ unitObj X ≫ (pushμ (unitCocycleHom k G) Y X).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, braiding_hom_eq, crossedIso_hom, conjOneApp_inv_eq,
    pushMap_mono,
    mono_whiskerRight, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

end VecG

end TensorCat
