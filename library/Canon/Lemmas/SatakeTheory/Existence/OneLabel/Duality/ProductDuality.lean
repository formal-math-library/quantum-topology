import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWhisker
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductTransposes

/-!
# Self-dualities of external products

Let a system of external products have transpositions, lifts of inverse images to dualities and a
unit on each space.  On the good spaces the cell objects are simple and self-dual, and classes from
and to the unit see their endomorphisms.  Then each product of two cell objects has a self-duality
for which the transpose of the product of a class of least degree with a cell object is the product
of the transpose with it, on either side.

## Main definitions

* `SatakeTheory.ProductDuality`: the data.
* `SatakeTheory.ProductDuality.prodDual`: the self-duality of a product.

## Main results

* `SatakeTheory.ProductDuality.map_prodDual_fst`, `SatakeTheory.ProductDuality.map_prodDual_snd`:
  transposes of products with a cell object.
* `SatakeTheory.ProductDuality.exists_smul_of_iso`: two lifts of an inverse image.
-/

noncomputable section

universe t t₁ w v v' u u'

open CategoryTheory Limits Abelian LanglandsSatake ExtExternal

namespace SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), ((E.ext P Q).obj A).Linear k]
  [∀ {P Q : V} (B : M Q), ((E.ext P Q).flip.obj B).Linear k]

variable (E k) in
/-- A system of external products with transposition: on the **good** spaces the **cell** objects
are self-dual and simple, and a class to the unit detects their endomorphisms. -/
structure ProductDuality where
  /-- The transposition over a space. -/
  trans (P : V) : Transposition.{t, t₁} k (M P)
  /-- The spaces considered. -/
  good : V → Prop
  /-- Products of good spaces are good. -/
  good_tensor {P Q : V} (hP : good P) (hQ : good Q) : good ((E.tensor.obj P).obj Q)
  /-- Inverse images lift. -/
  lift {P Q : V} (hP : good P) (f : P ⟶ Q) : (trans Q).Lift (trans P) (Φ.pull f)
  /-- The unit. -/
  one (P : V) : M P
  /-- The first projection. -/
  fst (P Q : V) : (E.tensor.obj P).obj Q ⟶ P
  /-- The second projection. -/
  snd (P Q : V) : (E.tensor.obj P).obj Q ⟶ Q
  /-- The inverse image along the first projection is the product with the unit. -/
  fstIso (P Q : V) : (E.ext P Q).flip.obj (one Q) ≅ Φ.pull (fst P Q)
  /-- The inverse image along the second projection is the product with the unit. -/
  sndIso (P Q : V) : (E.ext P Q).obj (one P) ≅ Φ.pull (snd P Q)
  /-- The cell objects. -/
  cell {P : V} : M P → Prop
  cell_one {P : V} (hP : good P) : cell (one P)
  cell_ext {P Q : V} (hP : good P) (hQ : good Q) {A : M P} {B : M Q} (hA : cell A) (hB : cell B) :
    cell (((E.ext P Q).obj A).obj B)
  cell_pull_one {P Q : V} (hP : good P) (f : P ⟶ Q) : cell ((Φ.pull f).obj (one Q))
  nonempty_dual {P : V} (hP : good P) {A : M P} (hA : cell A) : Nonempty ((trans P).Dual A)
  exists_smul_id {P : V} (hP : good P) {A : M P} (hA : cell A) (e : A ⟶ A) : ∃ r : k, r • 𝟙 A = e
  not_isZero {P : V} (hP : good P) {A : M P} (hA : cell A) : ¬ IsZero A
  exists_class {P : V} (hP : good P) {A : M P} (hA : cell A) : ∃ (c : ℕ) (x : Ext.{w} (one P) A c),
    x ≠ 0 ∧ (∀ q < c, Subsingleton (Ext.{w} (one P) A q)) ∧ ∀ y, ∃ r : k, r • x = y
  exists_test {P : V} (hP : good P) {A : M P} (hA : cell A) : ∃ (c : ℕ) (x : Ext.{w} A (one P) c),
    ∀ {Q : V} (_ : good Q) (f : Q ⟶ P) (e : (Φ.pull f).obj A ⟶ (Φ.pull f).obj A),
      (Ext.mk₀ e).comp (x.mapExactFunctor (Φ.pull f)) (zero_add c) = 0 → e = 0
  /-- The objects with a Künneth formula. -/
  tame {P : V} : M P → Prop
  tame_of_cell {P : V} (hP : good P) {A : M P} (hA : cell A) : tame A
  tame_pull {P Q : V} (hP : good P) (f : P ⟶ Q) {A : M Q} (hA : tame A) : tame ((Φ.pull f).obj A)
  bijective_product {P Q : V} (hP : good P) (hQ : good Q) {A A' : M P} {B B' : M Q} (hA : tame A)
    (hA' : tame A') (hB : tame B) (hB' : tame B') (n : ℕ) :
      Function.Bijective (product (k := k) (E.ext P Q) A' B B' A n)

namespace ProductDuality

variable (D : ProductDuality.{t, t₁} E k) {P Q R U W : V}

/-- A self-duality of the unit. -/
def dualOne (hP : D.good P) : (D.trans P).Dual (D.one P) :=
  (D.nonempty_dual hP (D.cell_one hP)).some

variable [∀ P, EnoughInjectives (M P)]

/-- The product with the unit on the right lifts. -/
def fstLift (hP : D.good P) (hQ : D.good Q) :
    (D.trans P).Lift (D.trans _) ((E.ext P Q).flip.obj (D.one Q)) :=
  (D.lift (D.good_tensor hP hQ) (D.fst P Q)).ofNatIso (D.fstIso P Q)

/-- The product with the unit on the left lifts. -/
def sndLift (hP : D.good P) (hQ : D.good Q) :
    (D.trans Q).Lift (D.trans _) ((E.ext P Q).flip.flip.obj (D.one P)) :=
  (D.lift (D.good_tensor hP hQ) (D.snd P Q)).ofNatIso (G := (E.ext P Q).flip.flip.obj (D.one P))
    (D.sndIso P Q)

variable {D} {A A' : M P} {B B' : M Q} (hP : D.good P) (hQ : D.good Q) (hA : D.cell A)
  (hA' : D.cell A') (hB : D.cell B) (hB' : D.cell B')

include hP hA in
omit [∀ P, EnoughInjectives (M P)] in
/-- Two self-dualities of a cell object differ by a constant. -/
theorem exists_map_id_eq_smul (α α' : (D.trans P).Dual A) :
    ∃ r : k, r ≠ 0 ∧ (D.trans P).map α α' (Ext.mk₀ (𝟙 A)) = r • Ext.mk₀ (𝟙 A) := by
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective _ _).2 ((D.trans P).map α α' (Ext.mk₀ (𝟙 A)))
  obtain ⟨r, rfl⟩ := D.exists_smul_id hP hA g
  refine ⟨r, ?_, hg.symm.trans (Ext.mk₀_smul _ _)⟩
  rintro rfl
  rw [zero_smul, Ext.mk₀_zero] at hg
  exact D.not_isZero hP hA ((IsZero.iff_id_eq_zero _).2 ((Ext.mk₀_eq_zero_iff _).1
    (((D.trans P).bijective_map α α' 0).1 (hg.symm.trans (map_zero _).symm))))

include hA hB in
/-- Products of cell objects have a normalised self-duality. -/
theorem exists_prodDual (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B) :
    ∃ ε : (D.trans _).Dual (((E.ext P Q).obj A).obj B),
      Transposition.IsLeft (E.ext P Q) (D.dualOne hQ) (D.fstLift hP hQ) 1 α β ε := by
  obtain ⟨ε⟩ := D.nonempty_dual (D.good_tensor hP hQ) (D.cell_ext hP hQ hA hB)
  obtain ⟨c, x, hx, hc, hx'⟩ := D.exists_class hQ hB
  have h₁ := D.tame_of_cell hQ (D.cell_one hQ)
  have h₂ := D.tame_of_cell hP hA
  have h₃ := D.tame_of_cell hQ hB
  exact Transposition.exists_isLeft α β ε (D.exists_smul_id hP hA) (D.not_isZero hP hA) hx hc hx'
    (D.bijective_product hP hQ h₂ h₂ h₁ h₃ c).1 (D.bijective_product hP hQ h₂ h₂ h₃ h₁ c).2

/-- The self-duality of a product. -/
def prodDual (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B) :
    (D.trans _).Dual (((E.ext P Q).obj A).obj B) :=
  (exists_prodDual hP hQ hA hB α β).choose

/-- It is normalised. -/
theorem isLeft_prodDual (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B) :
    Transposition.IsLeft (E.ext P Q) (D.dualOne hQ) (D.fstLift hP hQ) 1 α β
      (prodDual hP hQ hA hB α β) :=
  (exists_prodDual hP hQ hA hB α β).choose_spec

variable (D) in
/-- The ratio of the two self-dualities of the product of the units. -/
theorem exists_ratio (hP : D.good P) (hQ : D.good Q) : ∃ r : k, r ≠ 0 ∧
    (D.trans _).map ((D.fstLift hP hQ).dual (D.dualOne hP)) ((D.sndLift hP hQ).dual (D.dualOne hQ))
      (Ext.mk₀ (𝟙 (((E.ext P Q).obj (D.one P)).obj (D.one Q)))) = r • Ext.mk₀ (𝟙 _) :=
  exists_map_id_eq_smul (D.good_tensor hP hQ)
    (D.cell_ext hP hQ (D.cell_one hP) (D.cell_one hQ)) _ _

variable (D) in
/-- The self-dualities of products are normalised in both variables. -/
theorem exists_isLeft_flip (hP : D.good P) (hQ : D.good Q) : ∃ r : k, r ≠ 0 ∧
    ∀ {A : M P} {B : M Q} (hA : D.cell A) (hB : D.cell B) (α : (D.trans P).Dual A)
      (β : (D.trans Q).Dual B), Transposition.IsLeft (E.ext P Q).flip (D.dualOne hP)
        (D.sndLift hP hQ) r β α (prodDual hP hQ hA hB α β) := by
  obtain ⟨r, hr, h⟩ := D.exists_ratio hP hQ
  refine ⟨r⁻¹ * 1, mul_ne_zero (inv_ne_zero hr) one_ne_zero, fun {A B} hA hB α β => ?_⟩
  obtain ⟨c, x, hx, hc, -⟩ := D.exists_class hQ hB
  have h₁ := D.tame_of_cell hQ (D.cell_one hQ)
  have h₂ := D.tame_of_cell hP hA
  have h₃ := D.tame_of_cell hQ hB
  have h₄ := D.tame_of_cell hP (D.cell_one hP)
  exact (isLeft_prodDual hP hQ hA hB α β).flip h hr hx hc (D.exists_smul_id hQ hB)
    (fun n => (D.bijective_product hP hQ h₂ h₄ h₃ h₃ n).2)
    fun n => (D.bijective_product hP hQ h₂ h₄ h₃ h₁ n).1

/-- **Transposes of products with a cell object on the right.** -/
theorem map_prodDual_fst (α : (D.trans P).Dual A) (α' : (D.trans P).Dual A')
    (β : (D.trans Q).Dual B) {n : ℕ} {x : Ext.{w} A A' n}
    (hn : ∀ q < n, Subsingleton (Ext.{w} A A' q)) :
    (D.trans _).map (prodDual hP hQ hA hB α β) (prodDual hP hQ hA' hB α' β)
        (x.mapExactFunctor ((E.ext P Q).flip.obj B)) =
      ((D.trans P).map α α' x).mapExactFunctor ((E.ext P Q).flip.obj B) := by
  obtain ⟨c, y, hy, hc, -⟩ := D.exists_class hQ hB
  have h₁ := D.tame_of_cell hQ (D.cell_one hQ)
  have h₂ := D.tame_of_cell hP hA
  have h₃ := D.tame_of_cell hQ hB
  have h₄ := D.tame_of_cell hP hA'
  have h := (isLeft_prodDual hP hQ hA hB α β).smul_map_eq (isLeft_prodDual hP hQ hA' hB α' β) hy hc
    (D.exists_smul_id hQ hB) (fun n => (D.bijective_product hP hQ h₄ h₂ h₃ h₃ n).2)
    (fun n => (D.bijective_product hP hQ h₄ h₂ h₃ h₁ n).1)
    ((D.trans P).subsingleton_ext_comm α α' hn) x
  rwa [one_smul, one_smul] at h

/-- **Transposes of products with a cell object on the left.** -/
theorem map_prodDual_snd (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B)
    (β' : (D.trans Q).Dual B') {n : ℕ} {y : Ext.{w} B B' n}
    (hn : ∀ q < n, Subsingleton (Ext.{w} B B' q)) :
    (D.trans _).map (prodDual hP hQ hA hB α β) (prodDual hP hQ hA hB' α β')
        (y.mapExactFunctor ((E.ext P Q).obj A)) =
      ((D.trans Q).map β β' y).mapExactFunctor ((E.ext P Q).obj A) := by
  obtain ⟨r, hr, h⟩ := D.exists_isLeft_flip hP hQ
  obtain ⟨c, x, hx, hc, -⟩ := D.exists_class hP hA
  have h₁ := D.tame_of_cell hP (D.cell_one hP)
  have h₂ := D.tame_of_cell hP hA
  have h₃ := D.tame_of_cell hQ hB
  have h₄ := D.tame_of_cell hQ hB'
  have h' := (h hA hB α β).smul_map_eq (h hA hB' α β') hx hc (D.exists_smul_id hP hA)
    (fun n => ((bijective_product_flip _ _ _ _ _ n).2 (D.bijective_product hP hQ h₂ h₂ h₄ h₃ n)).2)
    (fun n => ((bijective_product_flip _ _ _ _ _ n).2 (D.bijective_product hP hQ h₂ h₁ h₄ h₃ n)).1)
    ((D.trans Q).subsingleton_ext_comm β β' hn) y
  exact smul_right_injective _ hr h'

include hP hQ in
/-- **Two lifts of an inverse image differ by a constant** on cell objects. -/
theorem exists_smul_of_iso {F G : M Q ⥤ M P} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (ℓ : (D.trans Q).Lift (D.trans P) F) (m : (D.trans Q).Lift (D.trans P) G) (e : F ≅ G)
    {f : P ⟶ Q} (i : F ≅ Φ.pull f) : ∃ r : k, r ≠ 0 ∧ ∀ {B : M Q} (_ : D.cell B)
      (β : (D.trans Q).Dual B), (D.trans P).map (ℓ.dual β) (m.dual β) (Ext.mk₀ (e.hom.app B)) =
        r • Ext.mk₀ (e.inv.app B) := by
  have hc := D.cell_pull_one hP f
  have hi {B B' : M Q} (g : F.obj B ⟶ F.obj B') (h : i.inv.app B ≫ g ≫ i.hom.app B' = 0) :
      g = 0 := by simpa using h
  obtain ⟨r, hr, h⟩ := ℓ.exists_smul m e (D.dualOne hQ) (fun g => by
    obtain ⟨r, hr⟩ := D.exists_smul_id hP hc (i.inv.app _ ≫ g ≫ i.hom.app _)
    refine ⟨r, sub_eq_zero.1 (hi _ ?_)⟩
    simp [← hr]) fun h => D.not_isZero hP hc (h.of_iso (i.app _).symm)
  refine ⟨r, hr, fun {B} hB β => ?_⟩
  obtain ⟨c, x, hx⟩ := D.exists_test hQ hB
  refine h β x fun g hg => hi g (hx hP f _ ?_)
  have h₁ := mapExactFunctor_naturality i.hom x
  rw [← Category.assoc, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, ← h₁,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_third_deg_zero, hg]
  simp

end ProductDuality

end SatakeTheory
