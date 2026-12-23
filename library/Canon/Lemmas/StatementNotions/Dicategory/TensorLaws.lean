/-
Laws of tensor products of 2-morphisms of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.TensorInterchange

/-!
# Laws of tensor products of 2-morphisms

Tensor products of 2-morphisms are compatible with composition, with identities and with their
constraints, up to isomorphism.

## Main definitions

* `StatementNotions.HomBicategory.IsTensorCell`: a 2-cell isomorphic to a tensor product.
* `StatementNotions.HomBicategory.interchangeTwo`, `StatementNotions.HomBicategory.tensorIdTwo`: the
  comparisons for composites and identities, as 2-morphisms.

## Main results

* `StatementNotions.HomBicategory.homMk_whiskerL_interchangeTwo`,
  `StatementNotions.HomBicategory.homMk_whiskerR_interchangeTwo`: the comparison is natural.
* `StatementNotions.HomBicategory.homMk_tensorTwo_leftOne`,
  `StatementNotions.HomBicategory.homMk_tensorTwo_rightOne`,
  `StatementNotions.HomBicategory.homMk_tensorTwo_assocOne`: the constraints.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open CellClasses Smc HomotopyOneCategory

attribute [local instance] monoidal symmetric braided

variable {C : Dicategory smc.{u, v}} {x x' p p' q q' y y' r t : C.C₁.carrier}

/-- The 2-cell `k` is isomorphic to the tensor product of `h` and `g`, over the isomorphisms `e` of
sources and `f` of targets. -/
def IsTensorCell (e : x ≅ p ⊗ q) (f : y ≅ r ⊗ t) (h g k : C.C₂.carrier) : Prop :=
  ∃ i : k ≅ h ⊗ g, IsEqUpTo (mapTensorIso C.s₁ i).hom e.hom ∧
    IsEqUpTo (mapTensorIso C.t₁ i).hom f.hom

/-- Two 2-cells isomorphic to one tensor product are joined. -/
theorem IsTensorCell.joins {e : x ≅ p ⊗ q} {f : y ≅ r ⊗ t} {e' : x' ≅ p ⊗ q} {f' : y' ≅ r ⊗ t}
    {h g k k' : C.C₂.carrier} (hk : IsTensorCell e f h g k) (hk' : IsTensorCell e' f' h g k') :
    Joins C.toCells (e ≪≫ e'.symm).hom (f ≪≫ f'.symm).hom k k' := by
  obtain ⟨i, is, it⟩ := hk
  obtain ⟨j, js, jt⟩ := hk'
  refine ⟨i ≪≫ j.symm, ?_, ?_⟩
  · have : C.s₁.toFunctor.map (i ≪≫ j.symm).hom =
        (mapTensorIso C.s₁ i).hom ≫ (mapTensorIso C.s₁ j).inv := by
      simp [mapTensorIso]
    rw [this]
    exact isEqUpTo_comp is (IsEqUpTo.isoInv (i := mapTensorIso C.s₁ j) (j := e') js)
  · have : C.t₁.toFunctor.map (i ≪≫ j.symm).hom =
        (mapTensorIso C.t₁ i).hom ≫ (mapTensorIso C.t₁ j).inv := by
      simp [mapTensorIso]
    rw [this]
    exact isEqUpTo_comp it (IsEqUpTo.isoInv (i := mapTensorIso C.t₁ j) (j := f') jt)

/-- Two 2-cells isomorphic to one tensor product over one isomorphism of targets differ by a
companion. -/
theorem IsTensorCell.sameClass {e : x ≅ p ⊗ q} {e' : x' ≅ p ⊗ q} {f : y ≅ r ⊗ t}
    {h g k k' c : C.C₂.carrier} (hk : IsTensorCell e f h g k) (hk' : IsTensorCell e' f h g k')
    {φ : x ⟶ x'} (hc : IsCompanion C.toOperations φ c) (hφ : φ ≫ e'.hom = e.hom)
    (e₁ : C.tgt₁ c = C.src₁ k') : SameClass C.toCells k (C.compV c k' e₁) := by
  have hj : Joins C.toCells (e ≪≫ e'.symm).hom (Iso.refl y).hom k k' :=
    (hk.joins hk').congr (isEqUpTo_refl _) (isEqUpTo_of_eq (by simp))
  have hc' : IsCompanion C.toOperations (e ≪≫ e'.symm).hom c := by
    rwa [Iso.trans_hom, ← hφ, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  have e₂ : C.tgt₁ k = C.src₁ (C.idCell₂ y) :=
    (hj.elim fun _ w => w.2.left).trans (C.src₁_idCell₂ y).symm
  exact (sameClass_bottomId k e₂).symm.trans
    (hj.sameClass_square hc' (isCompanion_id y) e₂ e₁)

/-- Whiskers of tensor products with a 1-cell on the left. -/
theorem IsTensorCell.whL {e : x ≅ p ⊗ q} {f : y ≅ r ⊗ t} {h g k : C.C₂.carrier}
    (hk : IsTensorCell e f h g k) (d : x' ≅ p' ⊗ q') (hp : C.src₁ h = p) (hq : C.src₁ g = q)
    (hr : C.tgt₁ h = r) (ht : C.tgt₁ g = t)
    (w : IsEqUpTo (mapTensorIso C.t₀ d).hom (mapTensorIso C.s₀ e).hom)
    (w' : IsEqUpTo (mapTensorIso C.t₀ d).hom (mapTensorIso C.s₀ f).hom)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉) :
    IsTensorCell (hcompTensorIso d e e₁ e₂ e₃ w) (hcompTensorIso d f e₄ e₅ e₆ w')
      (C.whL p' h e₇) (C.whL q' g e₈) (C.whL x' k e₉) := by
  obtain ⟨i, is, it⟩ := hk
  subst hp hq hr ht
  obtain rfl : C.src₁ k = x := is.left
  obtain rfl : C.tgt₁ k = y := it.left
  obtain rfl : mapTensorIso C.s₁ i = e := Iso.ext (eq_of_isEqUpTo is)
  obtain rfl : mapTensorIso C.t₁ i = f := Iso.ext (eq_of_isEqUpTo it)
  have v : IsEqUpTo (mapTensorIso C.t₀ d).hom (mapTensorIso (C.s₁ ≫ C.s₀) i).hom := by
    rwa [mapTensorIso_comp]
  let j := pairTensorIso (x := ⟨x', k, e₉⟩) (a := ⟨p', h, e₇⟩) (b := ⟨q', g, e₈⟩) d i v
  have hj₁ : mapTensorIso (fst C.t₀ (C.s₁ ≫ C.s₀)) j = d := mapTensorIso_fst_pairTensorIso ..
  have hj₂ : mapTensorIso (snd C.t₀ (C.s₁ ≫ C.s₀)) j = i := mapTensorIso_snd_pairTensorIso ..
  have hs : mapTensorIso C.lSource j = pairTensorIso (x := ⟨x', C.src₁ k, e₁⟩)
      (a := ⟨p', C.src₁ h, e₂⟩) (b := ⟨q', C.src₁ g, e₃⟩) d (mapTensorIso C.s₁ i) w :=
    mapTensorIso_eq_pairTensorIso (l := C.lSource) j
      (isEqUpTo_mapTensorIso_of_eq (W := C.L) (lift_fst ..) hj₁)
      (isEqUpTo_mapTensorIso_of_eq_comp (W := C.L) (lift_snd ..) hj₂) w
  have ht : mapTensorIso C.lTarget j = pairTensorIso (x := ⟨x', C.tgt₁ k, e₄⟩)
      (a := ⟨p', C.tgt₁ h, e₅⟩) (b := ⟨q', C.tgt₁ g, e₆⟩) d (mapTensorIso C.t₁ i) w' :=
    mapTensorIso_eq_pairTensorIso (l := C.lTarget) j
      (isEqUpTo_mapTensorIso_of_eq (W := C.L) (lift_fst ..) hj₁)
      (isEqUpTo_mapTensorIso_of_eq_comp (W := C.L) (lift_snd ..) hj₂) w'
  exact ⟨mapTensorIso C.whiskerL j,
    (isEqUpTo_mapTensorIso_comp C.whiskerL_source j).trans
      (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.hcomp i).hom) hs)),
    (isEqUpTo_mapTensorIso_comp C.whiskerL_target j).trans
      (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.hcomp i).hom) ht))⟩

/-- Whiskers of tensor products with a 1-cell on the right. -/
theorem IsTensorCell.whR {e : x ≅ p ⊗ q} {f : y ≅ r ⊗ t} {h g k : C.C₂.carrier}
    (hk : IsTensorCell e f h g k) (d : x' ≅ p' ⊗ q') (hp : C.src₁ h = p) (hq : C.src₁ g = q)
    (hr : C.tgt₁ h = r) (ht : C.tgt₁ g = t)
    (w : IsEqUpTo (mapTensorIso C.t₀ e).hom (mapTensorIso C.s₀ d).hom)
    (w' : IsEqUpTo (mapTensorIso C.t₀ f).hom (mapTensorIso C.s₀ d).hom)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉) :
    IsTensorCell (hcompTensorIso e d e₁ e₂ e₃ w) (hcompTensorIso f d e₄ e₅ e₆ w')
      (C.whR h p' e₇) (C.whR g q' e₈) (C.whR k x' e₉) := by
  obtain ⟨i, is, it⟩ := hk
  subst hp hq hr ht
  obtain rfl : C.src₁ k = x := is.left
  obtain rfl : C.tgt₁ k = y := it.left
  obtain rfl : mapTensorIso C.s₁ i = e := Iso.ext (eq_of_isEqUpTo is)
  obtain rfl : mapTensorIso C.t₁ i = f := Iso.ext (eq_of_isEqUpTo it)
  have v : IsEqUpTo (mapTensorIso (C.t₁ ≫ C.t₀) i).hom (mapTensorIso C.s₀ d).hom := by
    rwa [mapTensorIso_comp]
  let j := pairTensorIso (x := ⟨k, x', e₄⟩) (a := ⟨h, p', e₅⟩) (b := ⟨g, q', e₆⟩) i d v
  have hj₁ : mapTensorIso (fst (C.t₁ ≫ C.t₀) C.s₀) j = i := mapTensorIso_fst_pairTensorIso ..
  have hj₂ : mapTensorIso (snd (C.t₁ ≫ C.t₀) C.s₀) j = d := mapTensorIso_snd_pairTensorIso ..
  have hs : mapTensorIso C.rSource j = pairTensorIso (x := ⟨C.src₁ k, x', e₁⟩)
      (a := ⟨C.src₁ h, p', e₂⟩) (b := ⟨C.src₁ g, q', e₃⟩) (mapTensorIso C.s₁ i) d w :=
    mapTensorIso_eq_pairTensorIso (l := C.rSource) j
      (isEqUpTo_mapTensorIso_of_eq_comp (W := C.R) (lift_fst ..) hj₁)
      (isEqUpTo_mapTensorIso_of_eq (W := C.R) (lift_snd ..) hj₂) w
  have ht : mapTensorIso C.rTarget j = pairTensorIso (x := ⟨C.tgt₁ k, x', e₄⟩)
      (a := ⟨C.tgt₁ h, p', e₅⟩) (b := ⟨C.tgt₁ g, q', e₆⟩) (mapTensorIso C.t₁ i) d w' :=
    mapTensorIso_eq_pairTensorIso (l := C.rTarget) j
      (isEqUpTo_mapTensorIso_of_eq_comp (W := C.R) (lift_fst ..) hj₁)
      (isEqUpTo_mapTensorIso_of_eq (W := C.R) (lift_snd ..) hj₂) w'
  exact ⟨mapTensorIso C.whiskerR j,
    (isEqUpTo_mapTensorIso_comp C.whiskerR_source j).trans
      (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.hcomp i).hom) hs)),
    (isEqUpTo_mapTensorIso_comp C.whiskerR_target j).trans
      (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.hcomp i).hom) ht))⟩

/-- The 2-cells that absorb an identity on the left have tensor products. -/
theorem isTensorCell_leftIdCell (d : x ≅ p ⊗ q) {a b c : C.C₀.carrier} {d₀ : a ≅ b ⊗ c}
    (h : IsEqUpTo (mapTensorIso C.s₀ d).hom d₀.hom) (hb : C.src₀ p = b) (hc : C.src₀ q = c)
    (e₁ e₂ e₃ w) : IsTensorCell (hcompTensorIso (mapTensorIso C.id₁ d₀) d e₁ e₂ e₃ w) d
      (C.leftIdCell p) (C.leftIdCell q) (C.leftIdCell x) := by
  subst hb hc
  obtain rfl : C.src₀ x = a := h.left
  obtain rfl : mapTensorIso C.s₀ d = d₀ := Iso.ext (eq_of_isEqUpTo h)
  refine ⟨mapTensorIso C.leftId d, (isEqUpTo_mapTensorIso_comp C.leftId_source d).trans
    (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.hcomp i).hom) ?_)), ?_⟩
  · exact mapTensorIso_eq_pairTensorIso (l := C.leftUnitPair C.id₁ C.id₁_target) d
      (isEqUpTo_mapTensorIso_of_eq (lift_fst ..) (mapTensorIso_comp C.s₀ C.id₁ d))
      (isEqUpTo_mapTensorIso_of_eq (lift_snd ..) (mapTensorIso_id d)) w
  · rw [← mapTensorIso_comp]
    exact isEqUpTo_mapTensorIso_of_eq C.leftId_target (mapTensorIso_id d)

/-- The 2-cells that absorb an identity on the right have tensor products. -/
theorem isTensorCell_rightIdCell (d : x ≅ p ⊗ q) {a b c : C.C₀.carrier} {d₀ : a ≅ b ⊗ c}
    (h : IsEqUpTo (mapTensorIso C.t₀ d).hom d₀.hom) (hb : C.tgt₀ p = b) (hc : C.tgt₀ q = c)
    (e₁ e₂ e₃ w) : IsTensorCell (hcompTensorIso d (mapTensorIso C.id₁ d₀) e₁ e₂ e₃ w) d
      (C.rightIdCell p) (C.rightIdCell q) (C.rightIdCell x) := by
  subst hb hc
  obtain rfl : C.tgt₀ x = a := h.left
  obtain rfl : mapTensorIso C.t₀ d = d₀ := Iso.ext (eq_of_isEqUpTo h)
  refine ⟨mapTensorIso C.rightId d, (isEqUpTo_mapTensorIso_comp C.rightId_source d).trans
    (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.hcomp i).hom) ?_)), ?_⟩
  · exact mapTensorIso_eq_pairTensorIso (l := C.rightUnitPair C.id₁ C.id₁_source) d
      (isEqUpTo_mapTensorIso_of_eq (lift_fst ..) (mapTensorIso_id d))
      (isEqUpTo_mapTensorIso_of_eq (lift_snd ..) (mapTensorIso_comp C.t₀ C.id₁ d)) w
  · rw [← mapTensorIso_comp]
    exact isEqUpTo_mapTensorIso_of_eq C.rightId_target (mapTensorIso_id d)

/-- A tensor product of companions is a companion of the tensor product. -/
theorem IsTensorCell.isCompanion {φ : p ⟶ r} {ψ : q ⟶ t} {c c' k : C.C₂.carrier} {e : x ≅ p ⊗ q}
    {f : y ≅ r ⊗ t} (hk : IsTensorCell e f c c' k) (hc : IsCompanion C.toOperations φ c)
    (hc' : IsCompanion C.toOperations ψ c') :
    IsCompanion C.toOperations (e.hom ≫ (φ ⊗ₘ ψ) ≫ f.inv) k := by
  obtain ⟨k, ks, kt⟩ := hk
  obtain ⟨i, is, it⟩ := hc
  obtain ⟨j, js, jt⟩ := hc'
  have hid (s : C.C₂ ⟶ C.C₁) (hs : C.id₂ ≫ s = 𝟙 C.C₁) :
      IsEqUpTo (mapTensorIso s (mapTensorIso C.id₂ e)).hom e.hom := by
    rw [← mapTensorIso_comp]
    exact (isEqUpTo_mapTensorIso hs e).trans (isEqUpTo_of_eq (by rw [mapTensorIso_id]))
  refine ⟨mapTensorIso C.id₂ e ≪≫ (i ⊗ᵢ j) ≪≫ k.symm, ?_, ?_⟩
  · refine (isEqUpTo_of_eq (map_comp_tensorHom_comp C.s₁ _ k i.hom j.hom)).trans ?_
    refine (isEqUpTo_comp (hid _ C.id₂_source) (isEqUpTo_comp (isEqUpTo_tensorHom is js)
      (IsEqUpTo.isoInv (i := mapTensorIso C.s₁ k) (j := e) ks))).trans (isEqUpTo_of_eq ?_)
    simp
  · refine (isEqUpTo_of_eq (map_comp_tensorHom_comp C.t₁ _ k i.hom j.hom)).trans ?_
    exact isEqUpTo_comp (hid _ C.id₂_target) (isEqUpTo_comp (isEqUpTo_tensorHom it jt)
      (IsEqUpTo.isoInv (i := mapTensorIso C.t₁ k) (j := f) kt))

variable {a a' a'' b b' b'' : C.C₀.carrier}

/-- A tensor product of 2-morphisms is one of 2-cells. -/
theorem IsTensorTwo.isTensorCell {D D' : HomBicategory C a a'} {E E' : HomBicategory C b b'}
    {h : D ⟶ D'} {g : E ⟶ E'} {k : tensorOne D E ⟶ tensorOne D' E'} (hk : IsTensorTwo h g k) :
    IsTensorCell (tensorOneIso D E) (tensorOneIso D' E') h.1 g.1 k.1 :=
  hk

/-- The chosen tensor product of 2-morphisms is one. -/
theorem isTensorTwo_tensorTwo {D D' : HomBicategory C a a'} {E E' : HomBicategory C b b'}
    (h : D ⟶ D') (g : E ⟶ E') : IsTensorTwo h g (tensorTwo h g) :=
  (exists_isTensorTwo h g).choose_spec

/-- The isomorphism for composites is over an identity of sources. -/
theorem isEqToHom_interchangeOne_source (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    IsEqToHom (C.s₀.toFunctor.map (interchangeOne D D' E E').hom) :=
  interchangeOne_eq D D' E E' ▸ isEqToHom_trans_symm C.s₀ (isEqToHom_tensorOneIso_source _ _)
    ((isEqUpTo_hcompTensorIso_source ..).isEqToHom (isEqToHom_tensorOneIso_source D E))

/-- The isomorphism for composites is over an identity of targets. -/
theorem isEqToHom_interchangeOne_target (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    IsEqToHom (C.t₀.toFunctor.map (interchangeOne D D' E E').hom) :=
  interchangeOne_eq D D' E E' ▸ isEqToHom_trans_symm C.t₀ (isEqToHom_tensorOneIso_target _ _)
    ((isEqUpTo_hcompTensorIso_target ..).isEqToHom (isEqToHom_tensorOneIso_target D' E'))

/-- The isomorphism for identities, by the image of an identity. -/
theorem tensorIdOneIso_eq (a b : C.C₀.carrier) : tensorIdOneIso a b =
    tensorOneIso (idOne C a) (idOne C b) ≪≫ (mapTensorIso C.id₁ (Iso.refl (a ⊗ b))).symm := by
  have h : mapTensorIso C.id₁ (Iso.refl (a ⊗ b)) = (tensorator C.id₁ a b).symm := by
    simp [mapTensorIso]
  rw [h]
  rfl

/-- The source or target of the image of an identity. -/
theorem isEqToHom_mapTensorIso_id₁ {s : C.C₁ ⟶ C.C₀} (hs : C.id₁ ≫ s = 𝟙 C.C₀)
    (a b : C.C₀.carrier) :
    IsEqToHom (mapTensorIso s (mapTensorIso C.id₁ (Iso.refl (a ⊗ b)))).hom := by
  rw [← mapTensorIso_comp]
  refine ((isEqUpTo_mapTensorIso hs _).trans (isEqUpTo_of_eq ?_)).isEqToHom (IsEqToHom.refl (a ⊗ b))
  rw [mapTensorIso_id]
  rfl

/-- The isomorphism for identities is over an identity of sources. -/
theorem isEqToHom_tensorIdOneIso_source (a b : C.C₀.carrier) :
    IsEqToHom (C.s₀.toFunctor.map (tensorIdOneIso a b).hom) :=
  tensorIdOneIso_eq a b ▸ isEqToHom_trans_symm C.s₀ (isEqToHom_tensorOneIso_source _ _)
    (isEqToHom_mapTensorIso_id₁ C.id₁_source a b)

/-- The isomorphism for identities is over an identity of targets. -/
theorem isEqToHom_tensorIdOneIso_target (a b : C.C₀.carrier) :
    IsEqToHom (C.t₀.toFunctor.map (tensorIdOneIso a b).hom) :=
  tensorIdOneIso_eq a b ▸ isEqToHom_trans_symm C.t₀ (isEqToHom_tensorOneIso_target _ _)
    (isEqToHom_mapTensorIso_id₁ C.id₁_target a b)

/-- The interchange of composition and tensor products of 1-morphisms, as a 2-morphism. -/
def interchangeTwo (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    tensorOne (hcomp D D') (hcomp E E') ⟶ hcomp (tensorOne D E) (tensorOne D' E') :=
  companion (interchangeOne D D' E E') (isEqToHom_interchangeOne_source D D' E E')
    (isEqToHom_interchangeOne_target D D' E E')

/-- It is a companion of the isomorphism. -/
theorem isCompanion_interchangeTwo (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    IsCompanion C.toOperations
      (tensorOneIso (hcomp D D') (hcomp E E') ≪≫ (hcompTensorOneIso D D' E E').symm).hom
      (interchangeTwo D D' E E').1 :=
  interchangeOne_eq D D' E E' ▸ isCompanion_companion (D := tensorOne (hcomp D D') (hcomp E E'))
    (E := hcomp (tensorOne D E) (tensorOne D' E')) _ _ _

/-- The interchange is natural in its right variables. -/
theorem homMk_whiskerL_interchangeTwo (D : HomBicategory C a a') (E : HomBicategory C b b')
    {F F' : HomBicategory C a' a''} {G G' : HomBicategory C b' b''} (h : F ⟶ F') (g : G ⟶ G') :
    homMk (tensorTwo (whiskerL D h) (whiskerL E g) ≫ interchangeTwo D F' E G') =
      homMk (interchangeTwo D F E G ≫ whiskerL (tensorOne D E) (tensorTwo h g)) :=
  homMk_eq_of_sameClass (((isTensorTwo_tensorTwo (whiskerL D h) (whiskerL E g)).isTensorCell.joins
    ((isTensorTwo_tensorTwo h g).isTensorCell.whL (tensorOneIso D E) h.2.1 g.2.1 h.2.2 g.2.2
      (isEqUpTo_tensorOneIso D F E G) (isEqUpTo_tensorOneIso D F' E G') _ _ _ _ _ _ _ _
        (composableL (tensorOne D E) (tensorTwo h g)))).sameClass_square
    (isCompanion_interchangeTwo D F E G) (isCompanion_interchangeTwo D F' E G') _ _)

/-- The interchange is natural in its left variables. -/
theorem homMk_whiskerR_interchangeTwo {D D' : HomBicategory C a a'} {E E' : HomBicategory C b b'}
    (h : D ⟶ D') (g : E ⟶ E') (F : HomBicategory C a' a'') (G : HomBicategory C b' b'') :
    homMk (tensorTwo (whiskerR h F) (whiskerR g G) ≫ interchangeTwo D' F E' G) =
      homMk (interchangeTwo D F E G ≫ whiskerR (tensorTwo h g) (tensorOne F G)) :=
  homMk_eq_of_sameClass (((isTensorTwo_tensorTwo (whiskerR h F) (whiskerR g G)).isTensorCell.joins
    ((isTensorTwo_tensorTwo h g).isTensorCell.whR (tensorOneIso F G) h.2.1 g.2.1 h.2.2 g.2.2
      (isEqUpTo_tensorOneIso D F E G) (isEqUpTo_tensorOneIso D' F E' G) _ _ _ _ _ _
        (composableR h F) (composableR g G)
        (composableR (tensorTwo h g) (tensorOne F G)))).sameClass_square
    (isCompanion_interchangeTwo D F E G) (isCompanion_interchangeTwo D' F E' G) _ _)

/-- The tensor product of two identities is an identity, as a 2-morphism. -/
def tensorIdTwo (a b : C.C₀.carrier) : tensorOne (idOne C a) (idOne C b) ⟶ idOne C (a ⊗ b) :=
  companion (tensorIdOneIso a b) (isEqToHom_tensorIdOneIso_source a b)
    (isEqToHom_tensorIdOneIso_target a b)

/-- It is a companion of the isomorphism. -/
theorem isCompanion_tensorIdTwo (a b : C.C₀.carrier) :
    IsCompanion C.toOperations (tensorIdOneIso a b).hom (tensorIdTwo a b).1 :=
  isCompanion_companion (D := tensorOne (idOne C a) (idOne C b)) (E := idOne C (a ⊗ b)) _ _ _

/-- An isomorphism followed by the inverse of another, and by that other. -/
theorem trans_symm_hom_comp {A : Type*} [Category A] {a b c : A} (e : a ≅ b) (f : c ≅ b) :
    (e ≪≫ f.symm).hom ≫ f.hom = e.hom := by
  simp

/-- An isomorphism between two objects with one image, before and after it. -/
theorem trans_symm_hom_comp_eq {A : Type*} [Category A] {k l k' x y : A} {i : k ≅ l} {a : x ≅ l}
    {j : k' ≅ l} {b : y ≅ l} {m : x ⟶ y} (h : m ≫ b.hom = a.hom) :
    (i ≪≫ a.symm).hom ≫ m = (i ≪≫ j.symm).hom ≫ (j ≪≫ b.symm).hom := by
  rw [← cancel_mono b.hom]
  simp [h]

/-- The isomorphism for identities, followed by the image of an identity. -/
theorem tensorIdOneIso_hom_comp (a b : C.C₀.carrier) :
    (tensorIdOneIso a b).hom ≫ (mapTensorIso C.id₁ (Iso.refl (a ⊗ b))).hom =
      (tensorOneIso (idOne C a) (idOne C b)).hom :=
  (congrArg (fun i => i.hom ≫ _) (tensorIdOneIso_eq a b)).trans (trans_symm_hom_comp _ _)

/-- Tensor products of 2-morphisms that absorb an identity on the left. -/
theorem homMk_tensorTwo_leftOne (D : HomBicategory C a a') (E : HomBicategory C b b') :
    homMk (tensorTwo (leftOne D) (leftOne E)) =
      homMk ((interchangeTwo (idOne C a) D (idOne C b) E ≫
        whiskerR (tensorIdTwo a b) (tensorOne D E)) ≫ leftOne (tensorOne D E)) := by
  have hT := (isTensorTwo_tensorTwo (leftOne D) (leftOne E)).isTensorCell
  have w : IsEqUpTo (mapTensorIso C.t₀ (mapTensorIso C.id₁ (Iso.refl (a ⊗ b)))).hom
      (mapTensorIso C.s₀ (tensorOneIso D E)).hom :=
    isEqUpTo_of_isEqToHom (isEqToHom_mapTensorIso_id₁ C.id₁_target a b)
      (isEqToHom_tensorOneIso_source D E) (composable (idOne C (a ⊗ b)) (tensorOne D E))
  have hL := isTensorCell_leftIdCell (tensorOneIso D E) (d₀ := Iso.refl (a ⊗ b))
    ((isEqToHom_tensorOneIso_source D E).isEqUpTo (tensorOne D E).2.1) D.2.1 E.2.1
    (composable (idOne C (a ⊗ b)) (tensorOne D E)) (composable (idOne C a) D)
    (composable (idOne C b) E) w
  have hι : IsEqUpTo (C.t₀.toFunctor.map (tensorIdOneIso a b).hom)
      (C.s₀.toFunctor.map (𝟙 (tensorOne D E).1)) := by
    rw [Functor.map_id]
    exact (isEqToHom_tensorIdOneIso_target a b).isEqUpTo
      (composable (tensorOne (idOne C a) (idOne C b)) (tensorOne D E))
  have hc := (isCompanion_interchangeTwo (idOne C a) D (idOne C b) E).compV
    ((isCompanion_tensorIdTwo a b).whR hι (composableR (tensorIdTwo a b) (tensorOne D E)))
    ((interchangeTwo (idOne C a) D (idOne C b) E).2.2.trans
      (whiskerR (tensorIdTwo a b) (tensorOne D E)).2.1.symm)
  refine homMk_eq_of_sameClass (hT.sameClass hL hc ?_ _)
  have key := mapH_comp_hcompTensorIso_self (e := tensorOneIso (idOne C a) (idOne C b))
    (e' := tensorOneIso D E) (f := mapTensorIso C.id₁ (Iso.refl (a ⊗ b))) (f' := tensorOneIso D E)
    (tensorIdOneIso_hom_comp a b) (Category.id_comp _) hι (composable (idOne C a) D)
    (composable (idOne C b) E) (isEqUpTo_tensorOneIso (idOne C a) D (idOne C b) E) w
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (trans_symm_hom_comp _ _))

/-- Tensor products of 2-morphisms that absorb an identity on the right. -/
theorem homMk_tensorTwo_rightOne (D : HomBicategory C a a') (E : HomBicategory C b b') :
    homMk (tensorTwo (rightOne D) (rightOne E)) =
      homMk ((interchangeTwo D (idOne C a') E (idOne C b') ≫
        whiskerL (tensorOne D E) (tensorIdTwo a' b')) ≫ rightOne (tensorOne D E)) := by
  have hT := (isTensorTwo_tensorTwo (rightOne D) (rightOne E)).isTensorCell
  have w : IsEqUpTo (mapTensorIso C.t₀ (tensorOneIso D E)).hom
      (mapTensorIso C.s₀ (mapTensorIso C.id₁ (Iso.refl (a' ⊗ b')))).hom :=
    isEqUpTo_of_isEqToHom (isEqToHom_tensorOneIso_target D E)
      (isEqToHom_mapTensorIso_id₁ C.id₁_source a' b')
      (composable (tensorOne D E) (idOne C (a' ⊗ b')))
  have hL := isTensorCell_rightIdCell (tensorOneIso D E) (d₀ := Iso.refl (a' ⊗ b'))
    ((isEqToHom_tensorOneIso_target D E).isEqUpTo (tensorOne D E).2.2) D.2.2 E.2.2
    (composable (tensorOne D E) (idOne C (a' ⊗ b'))) (composable D (idOne C a'))
    (composable E (idOne C b')) w
  have hι : IsEqUpTo (C.t₀.toFunctor.map (𝟙 (tensorOne D E).1))
      (C.s₀.toFunctor.map (tensorIdOneIso a' b').hom) := by
    rw [Functor.map_id]
    exact (isEqToHom_tensorIdOneIso_source a' b').isEqUpTo'
      (composable (tensorOne D E) (tensorOne (idOne C a') (idOne C b')))
  have hc := (isCompanion_interchangeTwo D (idOne C a') E (idOne C b')).compV
    ((isCompanion_tensorIdTwo a' b').whL hι (composableL (tensorOne D E) (tensorIdTwo a' b')))
    ((interchangeTwo D (idOne C a') E (idOne C b')).2.2.trans
      (whiskerL (tensorOne D E) (tensorIdTwo a' b')).2.1.symm)
  refine homMk_eq_of_sameClass (hT.sameClass hL hc ?_ _)
  have key := mapH_comp_hcompTensorIso_self (e := tensorOneIso D E)
    (e' := tensorOneIso (idOne C a') (idOne C b')) (f := tensorOneIso D E)
    (f' := mapTensorIso C.id₁ (Iso.refl (a' ⊗ b'))) (Category.id_comp _)
    (tensorIdOneIso_hom_comp a' b') hι (composable D (idOne C a')) (composable E (idOne C b'))
    (isEqUpTo_tensorOneIso D (idOne C a') E (idOne C b')) w
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (trans_symm_hom_comp _ _))

/-- Companions compose, as 2-morphisms. -/
theorem isCompanion_comp {D E F : HomBicategory C a b} {f : D ⟶ E} {g : E ⟶ F} {φ : D.1 ⟶ E.1}
    {ψ : E.1 ⟶ F.1} (hf : IsCompanion C.toOperations φ f.1)
    (hg : IsCompanion C.toOperations ψ g.1) : IsCompanion C.toOperations (φ ≫ ψ) (f ≫ g).1 :=
  hf.compV hg _

/-- Two ways around a square of isomorphisms. -/
theorem conj_comp_eq {A : Type*} [Category A] {l p q r s s' x x' : A} {e : l ≅ p} {e' : r ≅ q}
    {f : s ≅ q} {f' : s' ≅ p} {g : x ≅ q} {g' : x' ≅ p} {α : p ⟶ q} {β : x' ⟶ x} {m : s ⟶ x}
    {m' : s' ⟶ x'} (h : m ≫ g.hom = f.hom) (h' : m' ≫ g'.hom = f'.hom)
    (hβ : β ≫ g.hom = g'.hom ≫ α) : (e.hom ≫ α ≫ e'.inv) ≫ (e' ≪≫ f.symm).hom ≫ m =
      (e ≪≫ f'.symm).hom ≫ m' ≫ β := by
  rw [← cancel_mono g.hom]
  simp [h, hβ, reassoc_of% h']

/-- Tensor products of associators. -/
theorem homMk_tensorTwo_assocOne {c d : C.C₀.carrier} (D : HomBicategory C a a')
    (D' : HomBicategory C a' a'') (D'' : HomBicategory C a'' c) (E : HomBicategory C b b')
    (E' : HomBicategory C b' b'') (E'' : HomBicategory C b'' d) :
    homMk (tensorTwo (assocOne D D' D'') (assocOne E E' E'') ≫
        interchangeTwo D (hcomp D' D'') E (hcomp E' E'') ≫
          whiskerL (tensorOne D E) (interchangeTwo D' D'' E' E'')) =
      homMk (interchangeTwo (hcomp D D') D'' (hcomp E E') E'' ≫
        whiskerR (interchangeTwo D D' E E') (tensorOne D'' E'') ≫
          assocOne (tensorOne D E) (tensorOne D' E') (tensorOne D'' E'')) := by
  have hα := IsTensorCell.isCompanion
    (isTensorTwo_tensorTwo (assocOne D D' D'') (assocOne E E' E'')).isTensorCell
    (isCompanion_assocOne D D' D'' rfl rfl rfl (composable D D') (composable D' D''))
    (isCompanion_assocOne E E' E'' rfl rfl rfl (composable E E') (composable E' E''))
  have h₁ : IsEqUpTo (C.t₀.toFunctor.map (𝟙 (tensorOne D E).1))
      (C.s₀.toFunctor.map (tensorOneIso (hcomp D' D'') (hcomp E' E'') ≪≫
        (hcompTensorOneIso D' D'' E' E'').symm).hom) := by
    rw [Functor.map_id, ← interchangeOne_eq]
    exact (isEqToHom_interchangeOne_source D' D'' E' E'').isEqUpTo'
      (composable (tensorOne D E) (tensorOne (hcomp D' D'') (hcomp E' E'')))
  have h₂ : IsEqUpTo (C.t₀.toFunctor.map
      (tensorOneIso (hcomp D D') (hcomp E E') ≪≫ (hcompTensorOneIso D D' E E').symm).hom)
      (C.s₀.toFunctor.map (𝟙 (tensorOne D'' E'').1)) := by
    rw [Functor.map_id, ← interchangeOne_eq]
    exact (isEqToHom_interchangeOne_target D D' E E').isEqUpTo
      (composable (tensorOne (hcomp D D') (hcomp E E')) (tensorOne D'' E''))
  refine homMk_eq_of_sameClass ((isCompanion_comp hα
    (isCompanion_comp (isCompanion_interchangeTwo D (hcomp D' D'') E (hcomp E' E''))
      ((isCompanion_interchangeTwo D' D'' E' E'').whL h₁ (composableL _ _)))).sameClass
    (isCompanion_comp (isCompanion_interchangeTwo (hcomp D D') D'' (hcomp E E') E'')
      (isCompanion_comp ((isCompanion_interchangeTwo D D' E E').whR h₂ (composableR _ _))
        (isCompanion_assocOne (tensorOne D E) (tensorOne D' E') (tensorOne D'' E'') rfl rfl rfl
          (composable _ _) (composable _ _)))) (isEqUpTo_of_eq ?_))
  have v : IsEqUpTo (mapTensorIso C.t₀ (tensorOneIso D E)).hom
      (mapTensorIso C.s₀ (hcompTensorOneIso D' D'' E' E'')).hom :=
    (isEqUpTo_tensorOneIso D D' E E').trans (isEqUpTo_hcompTensorIso_source ..).symm
  have v' : IsEqUpTo (mapTensorIso C.t₀ (hcompTensorOneIso D D' E E')).hom
      (mapTensorIso C.s₀ (tensorOneIso D'' E'')).hom :=
    (isEqUpTo_hcompTensorIso_target ..).trans (isEqUpTo_tensorOneIso D' D'' E' E'')
  have k₁ := mapH_comp_hcompTensorIso_self (e := tensorOneIso D E)
    (e' := tensorOneIso (hcomp D' D'') (hcomp E' E'')) (f := tensorOneIso D E)
    (f' := hcompTensorOneIso D' D'' E' E'') (Category.id_comp _) (trans_symm_hom_comp _ _) h₁
    (composable D (hcomp D' D'')) (composable E (hcomp E' E''))
    (isEqUpTo_tensorOneIso D (hcomp D' D'') E (hcomp E' E'')) v
  have k₂ := mapH_comp_hcompTensorIso_self (e := tensorOneIso (hcomp D D') (hcomp E E'))
    (e' := tensorOneIso D'' E'') (f := hcompTensorOneIso D D' E E') (f' := tensorOneIso D'' E'')
    (trans_symm_hom_comp _ _) (Category.id_comp _) h₂ (composable (hcomp D D') D'')
    (composable (hcomp E E') E'') (isEqUpTo_tensorOneIso (hcomp D D') D'' (hcomp E E') E'') v'
  have k₃ := hassoc_comp_hcompTensorIso (tensorOneIso D E) (tensorOneIso D' E')
    (tensorOneIso D'' E'') (composable (tensorOne D E) (tensorOne D' E')) (composable D D')
    (composable E E') (composable (tensorOne D' E') (tensorOne D'' E'')) (composable D' D'')
    (composable E' E'') (isEqUpTo_tensorOneIso D D' E E') (isEqUpTo_tensorOneIso D' D'' E' E'')
    (composable (tensorOne D E) (hcomp (tensorOne D' E') (tensorOne D'' E'')))
    (composable D (hcomp D' D'')) (composable E (hcomp E' E'')) v
    (composable (hcomp (tensorOne D E) (tensorOne D' E')) (tensorOne D'' E''))
    (composable (hcomp D D') D'') (composable (hcomp E E') E'') v'
  exact conj_comp_eq k₁ k₂ k₃

end StatementNotions.HomBicategory
