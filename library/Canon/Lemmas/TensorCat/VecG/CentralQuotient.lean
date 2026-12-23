/-
Graded vector spaces of a central extension as a crossed category over the quotient.
-/
import Canon.Lemmas.TensorCat.VecG.Conjugation
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.TensorCat.GCrossed

/-!
# The crossed category of a central extension

Let `φ : B →* G` be a homomorphism with central kernel and `s` a section of it. The graded
vector spaces of `B`, graded along `φ`, form a braided `G`-crossed category: `g` conjugates the
degrees by `s g`, which does not depend on the section, and the crossed braiding exchanges the
factors.

* `TensorCat.VecG.centralQuotient`: the crossed category.
-/

universe u v w

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal groupCohomology

namespace TensorCat.VecG

/-- A homomorphism with central kernel, with a section. -/
structure CentralSection (B : Type v) [Group B] (G : Type w) [Group G] where
  /-- The homomorphism. -/
  toMonoidHom : B →* G
  /-- The section. -/
  lift : G → B
  map_lift : ∀ g, toMonoidHom (lift g) = g
  mem_center : ∀ b, toMonoidHom b = 1 → b ∈ Subgroup.center B

variable {k : Type u} [Field k] {B : Type v} [Group B] {G : Type w} [Group G]
  (q : CentralSection B G)

/-- Conjugation depends only on the image. -/
theorem CentralSection.conj_eq {a b : B} (h : q.toMonoidHom a = q.toMonoidHom b) (x : B) :
    a * x * a⁻¹ = b * x * b⁻¹ := by
  have hz : b⁻¹ * a ∈ Subgroup.center B := q.mem_center _ (by simp [h])
  have e := Subgroup.mem_center_iff.1 hz x
  calc a * x * a⁻¹ = b * (b⁻¹ * a * x) * a⁻¹ := by group
    _ = b * (x * (b⁻¹ * a)) * a⁻¹ := by rw [e]
    _ = b * x * b⁻¹ := by group

theorem degPreserving_liftComp (g h : G) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    Obj.DegPreserving (conjObj (q.lift g) (conjObj (q.lift h) X)) (conjObj (q.lift (g * h)) X)
      (Equiv.refl X.ι) := fun i => by
  change q.lift (g * h) * X.deg i * (q.lift (g * h))⁻¹ =
    q.lift g * (q.lift h * X.deg i * (q.lift h)⁻¹) * (q.lift g)⁻¹
  rw [q.conj_eq (b := q.lift g * q.lift h) (by simp [q.map_lift]) (X.deg i)]
  group

theorem degPreserving_liftComp_symm (g h : G) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    Obj.DegPreserving (conjObj (q.lift (g * h)) X) (conjObj (q.lift g) (conjObj (q.lift h) X))
      (Equiv.refl X.ι) := fun i => (degPreserving_liftComp q g h X i).symm

/-- Conjugating by the lifts of `h` and `g` is conjugating by the lift of `g * h`. -/
def liftCompApp (g h : G) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    conjObj (q.lift g) (conjObj (q.lift h) X) ≅ conjObj (q.lift (g * h)) X :=
  monoIso (X := conjObj (q.lift g) (conjObj (q.lift h) X)) (Y := conjObj (q.lift (g * h)) X)
    (Equiv.refl X.ι) (degPreserving_liftComp q g h X) fun _ => 1

theorem liftCompApp_hom (g h : G) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    (liftCompApp q g h X).hom =
      mono (X := conjObj (q.lift g) (conjObj (q.lift h) X)) (Y := conjObj (q.lift (g * h)) X)
        (Equiv.refl X.ι) (degPreserving_liftComp q g h X) (fun _ => 1) :=
  mono_congr (he := degPreserving_liftComp q g h X) (fun _ => rfl) (fun _ => Units.val_one)

theorem liftCompApp_inv (g h : G) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    (liftCompApp q g h X).inv =
      mono (X := conjObj (q.lift (g * h)) X) (Y := conjObj (q.lift g) (conjObj (q.lift h) X))
        (Equiv.refl X.ι) (degPreserving_liftComp_symm q g h X) (fun _ => 1) :=
  mono_congr (he := degPreserving_liftComp_symm q g h X) (fun _ => rfl) (fun _ => by
    rw [inv_one]
    rfl)

theorem liftCompApp_naturality (g h : G) {X Y : VecG k (1 : mulCocycles₃ B kˣ)} (f : X ⟶ Y) :
    conjMap (q.lift g) (conjMap (q.lift h) f) ≫ (liftCompApp q g h Y).hom =
      (liftCompApp q g h X).hom ≫ conjMap (q.lift (g * h)) f := by
  apply hom_ext
  intro i j
  rw [liftCompApp_hom, liftCompApp_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul]
  rfl

theorem liftCompApp_unit (g h : G) :
    (pushε (conjCocycleHom k B (q.lift g))).hom ≫
        conjMap (q.lift g) (pushε (conjCocycleHom k B (q.lift h))).hom ≫
          (liftCompApp q g h (𝟙_ (VecG k (1 : mulCocycles₃ B kˣ)))).hom =
      (pushε (conjCocycleHom k B (q.lift (g * h)))).hom := by
  rw [pushε_hom_eq, pushε_hom_eq, pushε_hom_eq, liftCompApp_hom, conjMap_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

theorem liftCompApp_tensor (g h : G) (X Y : VecG k (1 : mulCocycles₃ B kˣ)) :
    (pushμ (conjCocycleHom k B (q.lift g)) (conjObj (q.lift h) X) (conjObj (q.lift h) Y)).hom ≫
        conjMap (q.lift g) (pushμ (conjCocycleHom k B (q.lift h)) X Y).hom ≫
          (liftCompApp q g h (X ⊗ Y)).hom =
      ((liftCompApp q g h X).hom ⊗ₘ (liftCompApp q g h Y).hom) ≫
        (pushμ (conjCocycleHom k B (q.lift (g * h))) X Y).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, pushμ_hom_eq, liftCompApp_hom, liftCompApp_hom,
    liftCompApp_hom, conjMap_mono, tensorHom_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

theorem liftCompApp_assoc (g h l : G) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    (liftCompApp q g h (conjObj (q.lift l) X)).hom ≫ (liftCompApp q (g * h) l X).hom =
      conjMap (q.lift g) (liftCompApp q h l X).hom ≫ (liftCompApp q g (h * l) X).hom ≫
        eqToHom (congrArg (fun m => conjObj (q.lift m) X) (mul_assoc g h l).symm) := by
  rw [eqToHom_conjObj (congrArg q.lift (mul_assoc g h l).symm) X, liftCompApp_hom,
    liftCompApp_hom, liftCompApp_hom, liftCompApp_hom, conjMap_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The action of the quotient by conjugation of the degrees. -/
def liftAction : GroupAction G (VecG k (1 : mulCocycles₃ B kˣ)) where
  F g := pushforward (conjCocycleHom k B (q.lift g))
  monoidal _ := pushforward_monoidal _
  isEquivalence _ := conjFunctor_isEquivalence _
  γ g h := NatIso.ofComponents (liftCompApp q g h) fun f => liftCompApp_naturality q g h f
  γ_monoidal g h :=
    { unit := by
        rw [Functor.LaxMonoidal.comp_ε, Category.assoc]
        exact liftCompApp_unit q g h
      tensor := fun X Y => by
        rw [Functor.LaxMonoidal.comp_μ, Category.assoc]
        exact liftCompApp_tensor q g h X Y }
  assoc := liftCompApp_assoc q

theorem degPreserving_liftCrossed (g : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) (Y : VecG k (1 : mulCocycles₃ B kˣ)) :
    Obj.DegPreserving (X ⊗ Y) (conjObj (q.lift g) Y ⊗ X) (Equiv.prodComm X.ι Y.ι) := fun p => by
  change q.lift g * Y.deg p.2 * (q.lift g)⁻¹ * X.deg p.1 = X.deg p.1 * Y.deg p.2
  rw [q.conj_eq (b := X.deg p.1) (by rw [q.map_lift, hX]) (Y.deg p.2)]
  group

/-- The crossed braiding. -/
def liftCrossedIso (g : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) (Y : VecG k (1 : mulCocycles₃ B kˣ)) :
    X ⊗ Y ≅ conjObj (q.lift g) Y ⊗ X :=
  monoIso (X := X ⊗ Y) (Y := conjObj (q.lift g) Y ⊗ X) (Equiv.prodComm X.ι Y.ι)
    (degPreserving_liftCrossed q g X hX Y) fun _ => 1

theorem liftCrossedIso_hom (g : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) (Y : VecG k (1 : mulCocycles₃ B kˣ)) :
    (liftCrossedIso q g X hX Y).hom =
      mono (X := X ⊗ Y) (Y := conjObj (q.lift g) Y ⊗ X) (Equiv.prodComm X.ι Y.ι)
        (degPreserving_liftCrossed q g X hX Y) (fun _ => 1) :=
  mono_congr (he := degPreserving_liftCrossed q g X hX Y) (fun _ => rfl) (fun _ => Units.val_one)

theorem liftCrossedIso_naturality_left (g : G) {X X' : VecG k (1 : mulCocycles₃ B kˣ)}
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) (hX' : ∀ i, q.toMonoidHom (X'.deg i) = g)
    (f : X ⟶ X') (Y : VecG k (1 : mulCocycles₃ B kˣ)) :
    f ▷ Y ≫ (liftCrossedIso q g X' hX' Y).hom =
      (liftCrossedIso q g X hX Y).hom ≫ conjObj (q.lift g) Y ◁ f := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [liftCrossedIso_hom, liftCrossedIso_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul,
    mat_whiskerRight, mat_whiskerLeft]
  rfl

theorem liftCrossedIso_naturality_right (g : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) {Y Y' : VecG k (1 : mulCocycles₃ B kˣ)}
    (f : Y ⟶ Y') :
    X ◁ f ≫ (liftCrossedIso q g X hX Y').hom =
      (liftCrossedIso q g X hX Y).hom ≫ conjMap (q.lift g) f ▷ X := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [liftCrossedIso_hom, liftCrossedIso_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul,
    mat_whiskerRight, mat_whiskerLeft]
  rfl

theorem liftCrossedIso_hexagon_forward (g : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) (Y Z : VecG k (1 : mulCocycles₃ B kˣ)) :
    (α_ X Y Z).hom ≫ (liftCrossedIso q g X hX (Y ⊗ Z)).hom ≫
        (pushμ (conjCocycleHom k B (q.lift g)) Y Z).inv ▷ X ≫
          (α_ (conjObj (q.lift g) Y) (conjObj (q.lift g) Z) X).hom =
      (liftCrossedIso q g X hX Y).hom ▷ Z ≫ (α_ (conjObj (q.lift g) Y) X Z).hom ≫
        conjObj (q.lift g) Y ◁ (liftCrossedIso q g X hX Z).hom := by
  rw [liftCrossedIso_hom, liftCrossedIso_hom, liftCrossedIso_hom, pushμ_conj_inv,
    associator_hom_eq, associator_hom_eq, associator_hom_eq, mono_whiskerRight, mono_whiskerRight,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

theorem map_deg_tensor {g h : G} {X Y : VecG k (1 : mulCocycles₃ B kˣ)}
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) (hY : ∀ i, q.toMonoidHom (Y.deg i) = h)
    (p : (X ⊗ Y).ι) : q.toMonoidHom ((X ⊗ Y).deg p) = g * h :=
  fibre_tensor q.toMonoidHom hX hY p

theorem liftCrossedIso_hexagon_reverse (g h : G) (X Y : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : ∀ i, q.toMonoidHom (X.deg i) = g) (hY : ∀ i, q.toMonoidHom (Y.deg i) = h)
    (Z : VecG k (1 : mulCocycles₃ B kˣ)) :
    (α_ X Y Z).inv ≫
        (liftCrossedIso q (g * h) (X ⊗ Y) (map_deg_tensor q hX hY) Z).hom ≫
        (liftCompApp q g h Z).inv ▷ (X ⊗ Y) ≫
          (α_ (conjObj (q.lift g) (conjObj (q.lift h) Z)) X Y).inv =
      X ◁ (liftCrossedIso q h Y hY Z).hom ≫ (α_ X (conjObj (q.lift h) Z) Y).inv ≫
        (liftCrossedIso q g X hX (conjObj (q.lift h) Z)).hom ▷ Y := by
  rw [liftCrossedIso_hom, liftCrossedIso_hom, liftCrossedIso_hom, liftCompApp_inv,
    associator_inv_eq, associator_inv_eq, associator_inv_eq, mono_whiskerRight,
    mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

theorem map_conj_lift (g : G) {h : G} {X : VecG k (1 : mulCocycles₃ B kˣ)}
    (hX : ∀ i, q.toMonoidHom (X.deg i) = h) (i : (conjObj (q.lift g) X).ι) :
    q.toMonoidHom ((conjObj (q.lift g) X).deg i) = g * h * g⁻¹ := by
  change q.toMonoidHom (q.lift g * X.deg i * (q.lift g)⁻¹) = g * h * g⁻¹
  simp only [map_mul, map_inv, q.map_lift]
  rw [hX]

theorem liftCrossedIso_action (g h : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : ∀ i, q.toMonoidHom (X.deg i) = h) (Y : VecG k (1 : mulCocycles₃ B kˣ)) :
    conjMap (q.lift g) (liftCrossedIso q h X hX Y).hom ≫
        (pushμ (conjCocycleHom k B (q.lift g)) (conjObj (q.lift h) Y) X).inv ≫
          (liftCompApp q g h Y).hom ▷ conjObj (q.lift g) X =
      (pushμ (conjCocycleHom k B (q.lift g)) X Y).inv ≫
        (liftCrossedIso q (g * h * g⁻¹) (conjObj (q.lift g) X) (map_conj_lift q g hX)
            (conjObj (q.lift g) Y)).hom ≫
          ((liftCompApp q (g * h * g⁻¹) g Y).hom ≫ eqToHom (congrArg
              (fun m => conjObj (q.lift m) Y) (inv_mul_cancel_right (g * h) g))) ▷
            conjObj (q.lift g) X := by
  rw [eqToHom_conjObj (congrArg q.lift (inv_mul_cancel_right (g * h) g)) Y, liftCrossedIso_hom,
    liftCrossedIso_hom, liftCompApp_hom, liftCompApp_hom, pushμ_conj_inv, pushμ_conj_inv,
    conjMap_mono, mono_comp_mono, mono_whiskerRight, mono_whiskerRight, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The graded vector spaces of a central extension as a braided crossed category over the
quotient. -/
def centralQuotient : BraidedGCrossed k G (VecG k (1 : mulCocycles₃ B kˣ)) where
  grading := gradingOfHom q.toMonoidHom
  action := liftAction q
  braiding := liftCrossedIso q
  map_add _ _ _ _ _ := rfl
  map_smul _ _ _ _ _ := rfl
  map_component g _ _ hX := map_conj_lift q g hX
  braiding_naturality_left := liftCrossedIso_naturality_left q
  braiding_naturality_right := liftCrossedIso_naturality_right q
  hexagon_forward := liftCrossedIso_hexagon_forward q
  hexagon_reverse := liftCrossedIso_hexagon_reverse q
  braiding_action := liftCrossedIso_action q

end TensorCat.VecG
