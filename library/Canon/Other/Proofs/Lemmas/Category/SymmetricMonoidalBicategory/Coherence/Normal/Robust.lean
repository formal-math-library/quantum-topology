import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Compatible

/-!
# Cells compatible with reduction under letters in front

A 2-cell between paths is robust when it stays compatible with reduction after any number of
letters are put in front of both paths. Robust cells are closed under the operations of moves.

## Main definitions

* `Layers.liftIso`: a 2-cell between paths with a letter put in front.
* `PairNormal.IsRobust`: compatibility with reduction under letters in front.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- A conjugated cell behind a 1-morphism, compared along two cells. -/
theorem whiskerLeft_conj {B : Type u} [Bicategory.{w, v} B] {x y z : B} {F : x ⟶ y}
    {P Q p q : y ⟶ z} {K K' : x ⟶ z} (i : P ≅ p) (j : Q ≅ q) (k : F ≫ p ≅ K) (k' : F ≫ q ≅ K')
    (τ : p ≅ q) (θ : K ≅ K') (h : F ◁ τ.hom ≫ k'.hom = k.hom ≫ θ.hom) :
    ((whiskerLeftIso F i ≪≫ k) ≪≫ θ ≪≫ (whiskerLeftIso F j ≪≫ k').symm).hom =
      (whiskerLeftIso F (i ≪≫ τ ≪≫ j.symm)).hom := by
  simp [reassoc_of% h.symm]

/-- A conjugated cell in front of a 1-morphism, compared along two chains of comparisons. -/
theorem whiskerRight_conj {B : Type u} [Bicategory.{w, v} B] {x y z : B} {P Q P' Q' : x ⟶ y}
    {R R' : y ⟶ z} {S S' S₀ S₀' K K' U U' : x ⟶ z} (E : S ≅ K) (E' : S' ≅ K') (e : S ⟶ S₀)
    (e' : S₀' ⟶ S') (a : K ≅ U) (a' : K' ≅ U') (A : S₀ ≅ P ≫ R) (A' : S₀' ≅ Q ≫ R)
    (i : P ≅ P') (i' : Q ≅ Q') (j : R ≅ R') (τ : P' ⟶ Q') {C : P' ≫ R' ≅ U} {C' : Q' ≫ R' ≅ U'}
    {ψ : U ⟶ U'} {d : S' ⟶ S₀'} (hp : e ≫ A.hom ≫ (i.hom ▷ R ≫ P' ◁ j.hom) ≫ C.hom =
      E.hom ≫ a.hom)
    (hq : d ≫ A'.hom ≫ (i'.hom ▷ R ≫ Q' ◁ j.hom) ≫ C'.hom = E'.hom ≫ a'.hom)
    (hn : τ ▷ R' ≫ C'.hom = C.hom ≫ ψ) (hd : e' ≫ d = 𝟙 _ := by simp) :
    E.hom ≫ (a.hom ≫ ψ ≫ a'.inv) ≫ E'.inv =
      e ≫ (A.hom ≫ (i.hom ≫ τ ≫ i'.inv) ▷ R ≫ A'.inv) ≫ e' := by
  rw [← cancel_mono (E'.hom ≫ a'.hom)]
  calc _ = (E.hom ≫ a.hom) ≫ ψ := by simp
    _ = e ≫ A.hom ≫ i.hom ▷ R ≫ (P' ◁ j.hom ≫ τ ▷ R') ≫ C'.hom := by rw [← hp]; simp [hn]
    _ = e ≫ A.hom ≫ ((i.hom ≫ τ ≫ i'.inv) ▷ R) ≫ (i'.hom ▷ R ≫ Q' ◁ j.hom) ≫ C'.hom := by
      rw [whisker_exchange]; simp
    _ = (e ≫ (A.hom ≫ (i.hom ≫ τ ≫ i'.inv) ▷ R ≫ A'.inv) ≫ e') ≫
          (d ≫ A'.hom ≫ (i'.hom ▷ R ≫ Q' ◁ j.hom) ≫ C'.hom) := by
      simp [reassoc_of% hd]
    _ = _ := by rw [hq]

namespace Layers

variable {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} {L L' L'' : List O}
  {p q r : Layers G L L'}

variable (obj hom) in
/-- A 2-cell between paths with a letter put in front. -/
def liftIso (x : O) (κ : p.eval obj hom ≅ q.eval obj hom) :
    (p.lift x).eval obj hom ≅ (q.lift x).eval obj hom :=
  p.evalLift obj hom x ≪≫ tensorIso (Iso.refl _) κ ≪≫ (q.evalLift obj hom x).symm

/-- A letter in front of an identity gives an identity. -/
theorem liftIso_refl (x : O) :
    liftIso obj hom x (Iso.refl (p.eval obj hom)) = Iso.refl ((p.lift x).eval obj hom) := by
  ext
  simp only [liftIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom]
  erw [tensor.map₂_id]
  simp

/-- A letter in front of an inverse gives the inverse. -/
theorem liftIso_symm (x : O) (κ : p.eval obj hom ≅ q.eval obj hom) :
    liftIso obj hom x κ.symm = (liftIso obj hom x κ).symm := by
  ext
  simp [liftIso]

/-- A letter in front of a composite gives the composite. -/
theorem liftIso_trans (x : O) (κ : p.eval obj hom ≅ q.eval obj hom)
    (κ' : q.eval obj hom ≅ r.eval obj hom) :
    liftIso obj hom x (κ ≪≫ κ') = liftIso obj hom x κ ≪≫ liftIso obj hom x κ' := by
  ext
  simp only [liftIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.refl_hom]
  erw [← tensor.map₂_comp_assoc]
  simp

/-- A letter in front of a cell behind a layer gives the lifted cell behind the lifted layer. -/
theorem liftIso_prepend (x : O) {K : List O} (f : Layer G K L)
    (κ : p.eval obj hom ≅ q.eval obj hom) :
    liftIso obj hom x (p := .cons f p) (q := .cons f q) (whiskerLeftIso (f.eval obj hom) κ) =
      whiskerLeftIso ((Layer.cons x f).eval obj hom) (liftIso obj hom x κ) := by
  ext
  have h := HomFunctor.compTensorLeft_natural_right (obj x) (f.eval obj hom) κ.hom
  exact whiskerLeft_conj _ _ (compTensorLeft (obj x) (f.eval obj hom) (p.eval obj hom))
    (compTensorLeft (obj x) (f.eval obj hom) (q.eval obj hom)) _
    (tensorIso (Iso.refl _) (whiskerLeftIso (f.eval obj hom) κ)) h

end Layers

namespace PairNormal

variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {L L' L'' : List O}

/-- Compatibility with reduction with a given number of letters in front. -/
def IsCompatibleUnder : ℕ → ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'},
    (p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) → Prop
  | 0, _, _, _, _, κ => Compatible φ κ
  | n + 1, _, _, _, _, κ =>
    ∀ x, IsCompatibleUnder n (Layers.liftIso obj (ElbowLayer.eval obj e c) x κ)

/-- Compatibility with reduction with any number of letters in front. -/
def IsRobust {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) : Prop :=
  ∀ n, IsCompatibleUnder φ n κ

variable {φ} {p q r : Layers (ElbowLayer a b) L L'}

/-- A robust cell with a letter in front is robust. -/
theorem IsRobust.lift {κ : p.eval obj (ElbowLayer.eval obj e c) ≅
      q.eval obj (ElbowLayer.eval obj e c)}
    (h : IsRobust φ κ) (x : O) :
    IsRobust φ (Layers.liftIso obj (ElbowLayer.eval obj e c) x κ) :=
  fun n => h (n + 1) x

/-- A robust cell is compatible with reduction. -/
theorem IsRobust.compatible {κ : p.eval obj (ElbowLayer.eval obj e c) ≅
      q.eval obj (ElbowLayer.eval obj e c)}
    (h : IsRobust φ κ) : Compatible φ κ :=
  h 0

/-- A cell equal to a compatible one along equalities of paths is compatible. -/
theorem IsCompatibleUnder.of_eq : ∀ (n : ℕ) {L L' : List O}
    {p q p' q' : Layers (ElbowLayer a b) L L'} (hp : p' = p) (hq : q = q')
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)},
    IsCompatibleUnder φ n κ → IsCompatibleUnder φ n (p := p') (q := q')
      (eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c)) hp) ≪≫ κ ≪≫
        eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c)) hq)) := by
  intro n L L' p q p' q' hp hq κ h
  subst hp hq
  simpa using h

section

variable (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)

include H hφ in
/-- Identities are robust. -/
theorem isRobust_refl : ∀ {L L' : List O} (p : Layers (ElbowLayer a b) L L'),
    IsRobust φ (Iso.refl (p.eval obj (ElbowLayer.eval obj e c))) := by
  intro L L' p n
  induction n generalizing L L' p with
  | zero => exact compatible_refl H hφ p
  | succ n ih =>
    intro x
    rw [Layers.liftIso_refl]
    exact ih _

include H in
/-- Inverses of cells compatible under letters in front are compatible under them. -/
theorem IsCompatibleUnder.symm (n : ℕ) : ∀ {L L' : List O}
    {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)},
    IsCompatibleUnder φ n κ → IsCompatibleUnder φ n κ.symm := by
  induction n with
  | zero => exact fun h => Compatible.symm H h
  | succ n ih =>
    intro L L' p q κ h x
    rw [Layers.liftIso_symm]
    exact ih (h x)

include hab in
/-- Composites of cells compatible under letters in front are compatible under them. -/
theorem IsCompatibleUnder.trans (n : ℕ) : ∀ {L L' : List O}
    {p q r : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {κ' : q.eval obj (ElbowLayer.eval obj e c) ≅ r.eval obj (ElbowLayer.eval obj e c)},
    IsCompatibleUnder φ n κ → IsCompatibleUnder φ n κ' →
    IsCompatibleUnder φ n (κ ≪≫ κ') := by
  induction n with
  | zero => exact fun h h' => Compatible.trans hab h h'
  | succ n ih =>
    intro L L' p q r κ κ' h h' x
    rw [Layers.liftIso_trans]
    exact ih (h x) (h' x)

include H hφ hab in
/-- A cell compatible under letters in front is so behind a layer. -/
theorem IsCompatibleUnder.prepend (n : ℕ) : ∀ {L L' L'' : List O}
    (f : Layer (ElbowLayer a b) L L') {p q : Layers (ElbowLayer a b) L' L''}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)},
    IsCompatibleUnder φ n κ → IsCompatibleUnder φ n (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) κ) := by
  induction n with
  | zero => exact fun f => Compatible.prepend H hφ hab f
  | succ n ih =>
    intro L L' L'' f p q κ h x
    rw [Layers.liftIso_prepend]
    exact ih (.cons x f) (h x)

include H in
/-- Inverses of robust cells are robust. -/
theorem IsRobust.symm {L L' : List O} {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : IsRobust φ κ) : IsRobust φ κ.symm :=
  fun n => IsCompatibleUnder.symm H n (h n)

include hab in
/-- Composites of robust cells are robust. -/
theorem IsRobust.trans {L L' : List O} {p q r : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {κ' : q.eval obj (ElbowLayer.eval obj e c) ≅ r.eval obj (ElbowLayer.eval obj e c)}
    (h : IsRobust φ κ) (h' : IsRobust φ κ') : IsRobust φ (κ ≪≫ κ') :=
  fun n => IsCompatibleUnder.trans hab n (h n) (h' n)

include H hφ hab in
/-- A robust cell behind a layer is robust. -/
theorem IsRobust.prepend {L L' L'' : List O} (f : Layer (ElbowLayer a b) L L')
    {p q : Layers (ElbowLayer a b) L' L''}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : IsRobust φ κ) : IsRobust φ (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) κ) :=
  fun n => IsCompatibleUnder.prepend H hφ hab n f (h n)

end

end PairNormal

/-- A letter in front of a cell in front of a path gives the lifted cell in front of the lifted
path, up to the identifications of the paths. -/
theorem Layers.liftIso_append {G : List O → List O → Type g}
    {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} {L L' L'' : List O}
    {p q : Layers G L L'} (x : O) (κ : p.eval obj hom ≅ q.eval obj hom) (r : Layers G L' L'') :
    Layers.liftIso obj hom x
        (p.evalAppend obj hom r ≪≫ whiskerRightIso κ _ ≪≫ (q.evalAppend obj hom r).symm) =
      eqToIso (congrArg (Layers.eval obj hom) (Layers.lift_append x p r)) ≪≫
        ((p.lift x).evalAppend obj hom (r.lift x) ≪≫
          whiskerRightIso (Layers.liftIso obj hom x κ) _ ≪≫
          ((q.lift x).evalAppend obj hom (r.lift x)).symm) ≪≫
        eqToIso (congrArg (Layers.eval obj hom) (Layers.lift_append x q r).symm) := by
  have hp := Layers.evalLift_append (obj := obj) (hom := hom) x p r
  have hq := Layers.evalLift_append (obj := obj) (hom := hom) x q r
  have hn := HomFunctor.compTensorLeft_natural_left (obj x) κ.hom (r.eval obj hom)
  ext
  simp only [liftIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerRightIso_hom, eqToIso.hom]
  have ht : ∀ {f g h : nest obj L ⟶ nest obj L''} (η : f ⟶ g) (θ : g ⟶ h),
      tensor.map₂ (Prod.mkHom (𝟙 (𝟙 (obj x))) (η ≫ θ)) =
        tensorHom₂ (𝟙 (𝟙 (obj x))) η ≫ tensorHom₂ (𝟙 (𝟙 (obj x))) θ := fun η θ => by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have ht' : ∀ {f g h : nest obj L ⟶ nest obj L''} (η : f ⟶ g) (θ : g ⟶ h),
      tensorHom₂ (𝟙 (𝟙 (obj x))) (η ≫ θ) =
        tensorHom₂ (𝟙 (𝟙 (obj x))) η ≫ tensorHom₂ (𝟙 (𝟙 (obj x))) θ := ht
  rw [ht, ht']
  exact whiskerRight_conj _ _ _ _ (tensorIso (Iso.refl _) (Layers.evalAppend obj hom p r))
    (tensorIso (Iso.refl _) (Layers.evalAppend obj hom q r)) _ _ _ _ _ _ hp hq hn

namespace PairNormal

variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A cell compatible under letters in front is so in front of a path. -/
theorem IsCompatibleUnder.append (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (n : ℕ) : ∀ {L L' L'' : List O} {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)},
    IsCompatibleUnder φ n κ → ∀ r : Layers (ElbowLayer a b) L' L'',
    IsCompatibleUnder φ n (p := p.append r) (q := q.append r)
      (p.evalAppend obj (ElbowLayer.eval obj e c) r ≪≫ whiskerRightIso κ _ ≪≫
        (q.evalAppend obj (ElbowLayer.eval obj e c) r).symm) := by
  induction n with
  | zero => exact fun h r => Compatible.append H hφ hab h r
  | succ n ih =>
    intro L L' L'' p q κ h r x
    rw [Layers.liftIso_append]
    exact IsCompatibleUnder.of_eq n (Layers.lift_append x p r) (Layers.lift_append x q r).symm
      (ih (h x) (r.lift x))

/-- A robust cell in front of a path is robust. -/
theorem IsRobust.append (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {L L' L'' : List O} {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : IsRobust φ κ) (r : Layers (ElbowLayer a b) L' L'') :
    IsRobust φ (p := p.append r) (q := q.append r)
      (p.evalAppend obj (ElbowLayer.eval obj e c) r ≪≫ whiskerRightIso κ _ ≪≫
        (q.evalAppend obj (ElbowLayer.eval obj e c) r).symm) :=
  fun n => IsCompatibleUnder.append H hφ hab n (h n) r

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
