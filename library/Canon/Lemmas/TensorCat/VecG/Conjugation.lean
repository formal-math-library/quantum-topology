/-
Graded vector spaces in the matrix model: conjugation of the degrees and the crossed braiding.
-/
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.TensorCat.GroupAction

/-!
# Conjugation of degrees on `Vec_G` and the crossed braiding

For a group `G` and the trivial 3-cocycle, conjugation by `g : G` is an automorphism of `G`
compatible with the cocycle, so that relabelling degrees along it is a monoidal
autoequivalence of the category `Vec_G` of graded vector spaces. These functors form an
action of `G` on `Vec_G`, `TensorCat.VecG.conjAction`: the isomorphism from conjugating by
`h` and then by `g` to conjugating by `g * h` is the identity matrix.

For an object `X` all of whose basis vectors have degree `g`, the exchange of the two factors
is an isomorphism `TensorCat.VecG.crossedIso` from `X ⊗ Y` to the tensor product of the
conjugate of `Y` by `g` with `X`. It is natural in `X` and `Y` and satisfies the three
compatibilities of a crossed braiding with the tensor product and with the action
(`crossedIso_hexagon_forward`, `crossedIso_hexagon_reverse`, `crossedIso_action`).
-/

universe u v

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

namespace VecG

open groupCohomology

section Conjugation

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

/-- Conjugation by `g`, as a homomorphism compatible with the trivial 3-cocycle. -/
def conjCocycleHom (g : G) :
    CocycleHom (k := k) (1 : mulCocycles₃ G kˣ) (1 : mulCocycles₃ G kˣ) where
  toMonoidHom := (MulAut.conj g).toMonoidHom
  map_cocycle _ _ _ := rfl

/-- The homomorphism of `conjCocycleHom g` is conjugation by `g`. -/
theorem conjCocycleHom_apply (g a : G) :
    (conjCocycleHom k G g).toMonoidHom a = g * a * g⁻¹ := rfl

variable {k G}

/-- The object `X` with all degrees conjugated by `g`. -/
abbrev conjObj (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    VecG k (1 : mulCocycles₃ G kˣ) :=
  pushObj 1 (conjCocycleHom k G g).toMonoidHom X

/-- The morphism `f` between the objects with degrees conjugated by `g`: the same matrix. -/
abbrev conjMap (g : G) {X Y : VecG k (1 : mulCocycles₃ G kˣ)} (f : X ⟶ Y) :
    conjObj g X ⟶ conjObj g Y :=
  pushMap 1 (conjCocycleHom k G g).toMonoidHom f

/-- Conjugating the degrees by `g` sends a monomial morphism to the monomial morphism with the same
bijection and the same coefficients. -/
theorem conjMap_mono (g : G) {X Y : VecG k (1 : mulCocycles₃ G kˣ)} (e : X.ι ≃ Y.ι)
    (he : Obj.DegPreserving X Y e) (s : X.ι → k) :
    conjMap g (mono e he s) =
      mono (X := conjObj g X) (Y := conjObj g Y) e
        (degPreserving_push (ωG := (1 : mulCocycles₃ G kˣ))
          (φ := (conjCocycleHom k G g).toMonoidHom) he) s := rfl

/-- The identity of the index set preserves degrees from the conjugate by `g` of the conjugate by
`h` to the conjugate by `g * h`. -/
theorem degPreserving_conj_conj (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (conjObj g (conjObj h X)) (conjObj (g * h) X) (Equiv.refl X.ι) :=
  fun i => by
    change g * h * X.deg i * (g * h)⁻¹ = g * (h * X.deg i * h⁻¹) * g⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

/-- The component of the isomorphism between conjugating by `h` and then by `g`, and
conjugating by `g * h`: the identity matrix. -/
def conjCompApp (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    conjObj g (conjObj h X) ≅ conjObj (g * h) X :=
  monoIso (X := conjObj g (conjObj h X)) (Y := conjObj (g * h) X) (Equiv.refl X.ι)
    (degPreserving_conj_conj g h X) (fun _ => 1)

/-- The morphism of `conjCompApp g h X` is the monomial morphism of the identity bijection with all
coefficients `1`. -/
theorem conjCompApp_hom (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjCompApp g h X).hom =
      mono (X := conjObj g (conjObj h X)) (Y := conjObj (g * h) X) (Equiv.refl X.ι)
        (degPreserving_conj_conj g h X) (fun _ => 1) :=
  mono_congr (he := degPreserving_conj_conj g h X) (fun _ => rfl) (fun _ => Units.val_one)

/-- The identity of the index set preserves degrees from the conjugate by `g * h` to the conjugate
by `g` of the conjugate by `h`. -/
theorem degPreserving_conj_conj_symm (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (conjObj (g * h) X) (conjObj g (conjObj h X)) (Equiv.refl X.ι) :=
  fun i => (degPreserving_conj_conj g h X i).symm

/-- The inverse of `conjCompApp g h X` is the monomial morphism of the identity bijection with all
coefficients `1`. -/
theorem conjCompApp_inv (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjCompApp g h X).inv =
      mono (X := conjObj (g * h) X) (Y := conjObj g (conjObj h X)) (Equiv.refl X.ι)
        (degPreserving_conj_conj_symm g h X) (fun _ => 1) :=
  mono_congr (he := degPreserving_conj_conj_symm g h X) (fun _ => rfl) (fun _ => by
    rw [inv_one]
    rfl)

/-- The isomorphisms `conjCompApp g h X` are natural in `X`. -/
theorem conjCompApp_naturality (g h : G) {X Y : VecG k (1 : mulCocycles₃ G kˣ)} (f : X ⟶ Y) :
    conjMap g (conjMap h f) ≫ (conjCompApp g h Y).hom =
      (conjCompApp g h X).hom ≫ conjMap (g * h) f := by
  apply hom_ext
  intro i j
  rw [conjCompApp_hom, conjCompApp_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul]
  rfl

/-- The isomorphism between conjugating by `h` and then by `g`, and conjugating by `g * h`. -/
def conjComp (g h : G) :
    pushforward (conjCocycleHom k G h) ⋙ pushforward (conjCocycleHom k G g) ≅
      pushforward (conjCocycleHom k G (g * h)) :=
  NatIso.ofComponents (conjCompApp g h) (fun f => conjCompApp_naturality g h f)

/-- The components of the isomorphism `conjComp g h` are the morphisms of `conjCompApp g h`. -/
theorem conjComp_hom_app (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjComp g h).hom.app X = (conjCompApp g h X).hom := rfl

/-- The components of the inverse of `conjComp g h` are the inverses of `conjCompApp g h`. -/
theorem conjComp_inv_app (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjComp g h).inv.app X = (conjCompApp g h X).inv := rfl

/-- Conjugation by `g` is injective. -/
theorem conjCocycleHom_injective (g : G) :
    Function.Injective (conjCocycleHom k G g).toMonoidHom :=
  (MulAut.conj g).injective

/-- Conjugation of the degrees by `g` is an equivalence of categories. -/
instance conjFunctor_isEquivalence [Nontrivial k] (g : G) :
    (pushforward (conjCocycleHom k G g)).IsEquivalence where
  faithful := pushforward_faithful _
  full := pushforward_full _ (conjCocycleHom_injective g)
  essSurj := ⟨fun X => (essImage_pushforward_iff (conjCocycleHom k G g) X).2 fun i =>
    ⟨g⁻¹ * X.deg i * g, by rw [conjCocycleHom_apply]; group⟩⟩

/-- The isomorphisms `conjCompApp g h` are compatible with the unit comparison maps of the
conjugation functors. -/
theorem conjCompApp_unit (g h : G) :
    (pushε (conjCocycleHom k G g)).hom ≫ conjMap g (pushε (conjCocycleHom k G h)).hom ≫
        (conjCompApp g h (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom =
      (pushε (conjCocycleHom k G (g * h))).hom := by
  rw [pushε_hom_eq, pushε_hom_eq, pushε_hom_eq, conjCompApp_hom, conjMap_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The isomorphisms `conjCompApp g h` are compatible with the tensor comparison maps of the
conjugation functors. -/
theorem conjCompApp_tensor (g h : G) (X Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    (pushμ (conjCocycleHom k G g) (conjObj h X) (conjObj h Y)).hom ≫
        conjMap g (pushμ (conjCocycleHom k G h) X Y).hom ≫ (conjCompApp g h (X ⊗ Y)).hom =
      ((conjCompApp g h X).hom ⊗ₘ (conjCompApp g h Y).hom) ≫
        (pushμ (conjCocycleHom k G (g * h)) X Y).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, pushμ_hom_eq, conjCompApp_hom, conjCompApp_hom,
    conjCompApp_hom, conjMap_mono, tensorHom_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The isomorphism `conjComp g h` is a monoidal natural transformation. -/
theorem conjComp_isMonoidal (g h : G) :
    NatTrans.IsMonoidal (conjComp (k := k) g h).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc]
    exact conjCompApp_unit g h
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc]
    exact conjCompApp_tensor g h X Y

/-- For equal elements `m = m'` the identity of the index set preserves degrees between the
conjugates by `m` and by `m'`. -/
theorem degPreserving_conj_of_eq {m m' : G} (h : m = m') (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (conjObj m X) (conjObj m' X) (Equiv.refl X.ι) := by
  subst h
  exact Obj.DegPreserving.refl _

/-- The transport along an equality `m = m'` between the conjugates by `m` and by `m'` is the
monomial morphism of the identity bijection with all coefficients `1`. -/
theorem eqToHom_conjObj {m m' : G} (h : m = m') (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    eqToHom (congrArg (fun m => conjObj m X) h) =
      mono (X := conjObj m X) (Y := conjObj m' X) (Equiv.refl X.ι)
        (degPreserving_conj_of_eq h X) (fun _ => 1) := by
  subst h
  rw [eqToHom_refl, id_eq_mono]

/-- The isomorphisms `conjCompApp` are associative, up to the transport along `(g * h) * l = g * (h
* l)`. -/
theorem conjCompApp_assoc (g h l : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjCompApp g h (conjObj l X)).hom ≫ (conjCompApp (g * h) l X).hom =
      conjMap g (conjCompApp h l X).hom ≫ (conjCompApp g (h * l) X).hom ≫
        eqToHom (congrArg (fun m => conjObj m X) (mul_assoc g h l).symm) := by
  rw [eqToHom_conjObj (mul_assoc g h l).symm X, conjCompApp_hom, conjCompApp_hom,
    conjCompApp_hom, conjCompApp_hom,
    conjMap_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The action of `G` on `G`-graded vector spaces by conjugation of the degrees. -/
def conjAction (k : Type u) [CommRing k] [Nontrivial k] (G : Type v) [Group G] :
    GroupAction G (VecG k (1 : mulCocycles₃ G kˣ)) where
  F g := pushforward (conjCocycleHom k G g)
  monoidal g := pushforward_monoidal (conjCocycleHom k G g)
  isEquivalence g := conjFunctor_isEquivalence g
  γ := conjComp
  γ_monoidal := conjComp_isMonoidal
  assoc := conjCompApp_assoc

/-- For an object `X` of degree `g` the exchange of the two factors preserves degrees from `X ⊗ Y`
to the tensor product of the conjugate of `Y` by `g` with `X`. -/
theorem degPreserving_crossed (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ))
    (hX : ∀ i, X.deg i = g) (Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (X ⊗ Y) (conjObj g Y ⊗ X) (Equiv.prodComm X.ι Y.ι) := fun p => by
  change g * Y.deg p.2 * g⁻¹ * X.deg p.1 = X.deg p.1 * Y.deg p.2
  rw [hX p.1, inv_mul_cancel_right]

/-- The crossed braiding of graded vector spaces: for `X` of degree `g`, the exchange of the
two factors, from `X ⊗ Y` to the tensor product of the conjugate of `Y` by `g` with `X`. -/
def crossedIso (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) (hX : ∀ i, X.deg i = g)
    (Y : VecG k (1 : mulCocycles₃ G kˣ)) : X ⊗ Y ≅ conjObj g Y ⊗ X :=
  monoIso (X := X ⊗ Y) (Y := conjObj g Y ⊗ X) (Equiv.prodComm X.ι Y.ι)
    (degPreserving_crossed g X hX Y) (fun _ => 1)

/-- The morphism of the crossed braiding is the monomial morphism of the exchange of the factors
with all coefficients `1`. -/
theorem crossedIso_hom (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) (hX : ∀ i, X.deg i = g)
    (Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    (crossedIso g X hX Y).hom =
      mono (X := X ⊗ Y) (Y := conjObj g Y ⊗ X) (Equiv.prodComm X.ι Y.ι)
        (degPreserving_crossed g X hX Y) (fun _ => 1) :=
  mono_congr (he := degPreserving_crossed g X hX Y) (fun _ => rfl) (fun _ => Units.val_one)

/-- The crossed braiding is natural in the object `X` of degree `g`. -/
theorem crossedIso_naturality_left (g : G) {X X' : VecG k (1 : mulCocycles₃ G kˣ)}
    (hX : ∀ i, X.deg i = g) (hX' : ∀ i, X'.deg i = g) (f : X ⟶ X')
    (Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    f ▷ Y ≫ (crossedIso g X' hX' Y).hom = (crossedIso g X hX Y).hom ≫ conjObj g Y ◁ f := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [crossedIso_hom, crossedIso_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul,
    mat_whiskerRight, mat_whiskerLeft]
  rfl

/-- The crossed braiding is natural in the object `Y`. -/
theorem crossedIso_naturality_right (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ))
    (hX : ∀ i, X.deg i = g) {Y Y' : VecG k (1 : mulCocycles₃ G kˣ)} (f : Y ⟶ Y') :
    X ◁ f ≫ (crossedIso g X hX Y').hom = (crossedIso g X hX Y).hom ≫ conjMap g f ▷ X := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [crossedIso_hom, crossedIso_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul,
    mat_whiskerRight, mat_whiskerLeft]
  rfl

/-- The identity of the index set preserves degrees from the conjugate of a tensor product to the
tensor product of the conjugates. -/
theorem degPreserving_conj_tensor_symm (g : G) (X Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (conjObj g (X ⊗ Y)) (conjObj g X ⊗ conjObj g Y)
      (Equiv.refl (X.ι × Y.ι)) :=
  fun p => (degPreserving_pushTensor (conjCocycleHom k G g) X Y p).symm

/-- The inverse of the tensor comparison map of conjugation by `g` is the monomial morphism of the
identity bijection with all coefficients `1`. -/
theorem pushμ_conj_inv (g : G) (X Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    (pushμ (conjCocycleHom k G g) X Y).inv =
      mono (X := conjObj g (X ⊗ Y)) (Y := conjObj g X ⊗ conjObj g Y) (Equiv.refl (X.ι × Y.ι))
        (degPreserving_conj_tensor_symm g X Y) (fun _ => 1) :=
  mono_congr (he := degPreserving_conj_tensor_symm g X Y) (fun _ => rfl) (fun _ => by
    rw [inv_one]
    rfl)

/-- The first hexagon of the crossed braiding: passing `X` of degree `g` across `Y ⊗ Z` is passing
it across `Y` and then across `Z`. -/
theorem crossedIso_hexagon_forward (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ))
    (hX : ∀ i, X.deg i = g) (Y Z : VecG k (1 : mulCocycles₃ G kˣ)) :
    (α_ X Y Z).hom ≫ (crossedIso g X hX (Y ⊗ Z)).hom ≫
        (pushμ (conjCocycleHom k G g) Y Z).inv ▷ X ≫ (α_ (conjObj g Y) (conjObj g Z) X).hom =
      (crossedIso g X hX Y).hom ▷ Z ≫ (α_ (conjObj g Y) X Z).hom ≫
        conjObj g Y ◁ (crossedIso g X hX Z).hom := by
  rw [crossedIso_hom, crossedIso_hom, crossedIso_hom, pushμ_conj_inv, associator_hom_eq,
    associator_hom_eq, associator_hom_eq, mono_whiskerRight, mono_whiskerRight,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The tensor product of objects of the degrees `g` and `h` has the degree `g * h`. -/
theorem deg_tensor_eq {g h : G} {X Y : VecG k (1 : mulCocycles₃ G kˣ)}
    (hX : ∀ i, X.deg i = g) (hY : ∀ i, Y.deg i = h) (p : (X ⊗ Y).ι) :
    (X ⊗ Y).deg p = g * h := by
  change X.deg p.1 * Y.deg p.2 = g * h
  rw [hX, hY]

/-- The second hexagon of the crossed braiding: passing `X ⊗ Y`, of the degrees `g` and `h`, across
`Z` is passing `Y` and then `X` across it. -/
theorem crossedIso_hexagon_reverse (g h : G) (X Y : VecG k (1 : mulCocycles₃ G kˣ))
    (hX : ∀ i, X.deg i = g) (hY : ∀ i, Y.deg i = h) (Z : VecG k (1 : mulCocycles₃ G kˣ)) :
    (α_ X Y Z).inv ≫ (crossedIso (g * h) (X ⊗ Y) (deg_tensor_eq hX hY) Z).hom ≫
        (conjCompApp g h Z).inv ▷ (X ⊗ Y) ≫ (α_ (conjObj g (conjObj h Z)) X Y).inv =
      X ◁ (crossedIso h Y hY Z).hom ≫ (α_ X (conjObj h Z) Y).inv ≫
        (crossedIso g X hX (conjObj h Z)).hom ▷ Y := by
  rw [crossedIso_hom, crossedIso_hom, crossedIso_hom, conjCompApp_inv, associator_inv_eq,
    associator_inv_eq, associator_inv_eq, mono_whiskerRight, mono_whiskerRight,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The conjugate by `g` of an object of degree `h` has the degree `g * h * g⁻¹`. -/
theorem deg_conjObj_eq (g : G) {h : G} {X : VecG k (1 : mulCocycles₃ G kˣ)}
    (hX : ∀ i, X.deg i = h) (i : (conjObj g X).ι) : (conjObj g X).deg i = g * h * g⁻¹ := by
  change g * X.deg i * g⁻¹ = g * h * g⁻¹
  rw [hX]

/-- The crossed braiding is compatible with the action by conjugation: conjugating the crossed
braiding of `X`, of degree `h`, with `Y` by `g` gives the crossed braiding of the conjugates. -/
theorem crossedIso_action (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ))
    (hX : ∀ i, X.deg i = h) (Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    conjMap g (crossedIso h X hX Y).hom ≫ (pushμ (conjCocycleHom k G g) (conjObj h Y) X).inv ≫
        (conjCompApp g h Y).hom ▷ conjObj g X =
      (pushμ (conjCocycleHom k G g) X Y).inv ≫
        (crossedIso (g * h * g⁻¹) (conjObj g X) (deg_conjObj_eq g hX) (conjObj g Y)).hom ≫
        ((conjCompApp (g * h * g⁻¹) g Y).hom ≫
          eqToHom (congrArg (fun m => conjObj m Y) (inv_mul_cancel_right (g * h) g))) ▷
            conjObj g X := by
  rw [eqToHom_conjObj (inv_mul_cancel_right (g * h) g) Y, crossedIso_hom, crossedIso_hom,
    conjCompApp_hom, conjCompApp_hom, pushμ_conj_inv, pushμ_conj_inv, conjMap_mono,
    mono_comp_mono, mono_whiskerRight, mono_whiskerRight, mono_comp_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

end Conjugation

end VecG

end TensorCat
