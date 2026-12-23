/-
A direct sum of two objects that have no non-zero 1-morphisms between them.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A sum over two components

The strict linear 2-category of supports in a set of two points has the subsets of the set as
objects, their common subsets as 1-morphisms, composed by intersection, and the functions supported
on both 1-morphisms as 2-morphisms.  The two singletons generate it, the whole set being their
direct sum, but the whole set is a condensate of neither of them.

* `ShortProofs.WeakEquivalence.TwoComponents.exists_generates_not_condensate`: the example.
-/

open CategoryTheory CategoryTheory.Bicategory HigherFusion

noncomputable section

namespace ShortProofs.WeakEquivalence.TwoComponents

/-- The objects: the subsets of two points. -/
@[ext]
structure Part : Type where
  /-- The subset. -/
  supp : Finset (Fin 2)

/-- A 1-morphism: a common subset. -/
@[ext]
structure Arrow (a b : Part) : Type where
  /-- The subset. -/
  val : Finset (Fin 2)
  le_left : val ⊆ a.supp
  le_right : val ⊆ b.supp

/-- The functions that vanish outside a set. -/
def supportedOn (S : Finset (Fin 2)) : Submodule ℚ (Fin 2 → ℚ) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  add_mem' hv hw i hi := by simp [hv i hi, hw i hi]
  zero_mem' _ _ := rfl
  smul_mem' r v hv i hi := by simp [hv i hi]

/-- The indicator of a set. -/
def indicator (S : Finset (Fin 2)) : Fin 2 → ℚ := fun i => if i ∈ S then 1 else 0

/-- An indicator times a function supported on the set is that function. -/
theorem indicator_mul {S : Finset (Fin 2)} {v : Fin 2 → ℚ} (hv : ∀ i, i ∉ S → v i = 0) :
    indicator S * v = v := by
  funext i
  by_cases h : i ∈ S <;> simp [indicator, h, hv]

/-- The product of two indicators is that of the intersection. -/
theorem indicator_mul_indicator (S T : Finset (Fin 2)) :
    indicator S * indicator T = indicator (S ∩ T) := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [indicator, h, h']

/-- The identity 2-morphism. -/
def cellId {a b : Part} (f : Arrow a b) : supportedOn (f.val ∩ f.val) :=
  ⟨indicator f.val, fun i hi => by simp_all [indicator]⟩

/-- The composite of 2-morphisms. -/
def cellComp {a b : Part} {f g h : Arrow a b} (η : supportedOn (f.val ∩ g.val))
    (θ : supportedOn (g.val ∩ h.val)) : supportedOn (f.val ∩ h.val) :=
  ⟨η.1 * θ.1, fun i hi => by
    by_cases h1 : i ∈ f.val ∩ g.val
    · rw [Pi.mul_apply, θ.2 i (by simp_all), mul_zero]
    · rw [Pi.mul_apply, η.2 i h1, zero_mul]⟩

instance category (a b : Part) : Category (Arrow a b) where
  Hom f g := supportedOn (f.val ∩ g.val)
  id f := cellId f
  comp η θ := cellComp η θ
  id_comp η := Subtype.ext (indicator_mul fun i hi => η.2 i (by simp [hi]))
  comp_id η := Subtype.ext ((mul_comm _ _).trans (indicator_mul fun i hi => η.2 i (by simp [hi])))
  assoc η θ ζ := Subtype.ext (mul_assoc η.1 θ.1 ζ.1)

/-- A 2-morphism is determined by its function. -/
theorem cell_ext {a b : Part} {f g : Arrow a b} {η θ : f ⟶ g} (h : η.1 = θ.1) : η = θ :=
  Subtype.ext h

/-- The function of an identity. -/
@[simp]
theorem id_fun {a b : Part} (f : Arrow a b) : (𝟙 f : f ⟶ f).1 = indicator f.val := rfl

/-- The function of a composite. -/
@[simp]
theorem comp_fun {a b : Part} {f g h : Arrow a b} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).1 = η.1 * θ.1 := rfl

/-- The function of a cast. -/
@[simp]
theorem eqToHom_fun {a b : Part} {f g : Arrow a b} (h : f = g) :
    (eqToHom h : f ⟶ g).1 = indicator f.val := by
  subst h; rfl

/-- The identity 1-morphism. -/
def idArrow (a : Part) : Arrow a a := ⟨a.supp, subset_rfl, subset_rfl⟩

/-- The composite of 1-morphisms. -/
def compArrow {a b c : Part} (f : Arrow a b) (g : Arrow b c) : Arrow a c :=
  ⟨f.val ∩ g.val, Finset.inter_subset_left.trans f.le_left,
    Finset.inter_subset_right.trans g.le_right⟩

/-- The set of an identity. -/
theorem idArrow_val (a : Part) : (idArrow a).val = a.supp := rfl

/-- The set of a composite. -/
theorem compArrow_val {a b c : Part} (f : Arrow a b) (g : Arrow b c) :
    (compArrow f g).val = f.val ∩ g.val := rfl

/-- Whiskering on the left. -/
def whiskerL {a b c : Part} (f : Arrow a b) {g g' : Arrow b c} (η : g ⟶ g') :
    compArrow f g ⟶ compArrow f g' :=
  ⟨indicator f.val * η.1, fun i hi => by
    by_cases h : i ∈ f.val
    · rw [Pi.mul_apply, η.2 i (by simp_all [compArrow]), mul_zero]
    · simp [indicator, h]⟩

/-- Whiskering on the right. -/
def whiskerR {a b c : Part} {f f' : Arrow a b} (η : f ⟶ f') (g : Arrow b c) :
    compArrow f g ⟶ compArrow f' g :=
  ⟨η.1 * indicator g.val, fun i hi => by
    by_cases h : i ∈ g.val
    · rw [Pi.mul_apply, η.2 i (by simp_all [compArrow]), zero_mul]
    · simp [indicator, h]⟩

/-- An identity whiskered by a 1-morphism squares out. -/
theorem mul_indicator_mul (S : Finset (Fin 2)) (v w : Fin 2 → ℚ) :
    indicator S * (v * w) = indicator S * v * (indicator S * w) := by
  rw [mul_mul_mul_comm, indicator_mul_indicator, Finset.inter_self]

/-- A function times the indicator of a set containing its support. -/
theorem mul_indicator {S : Finset (Fin 2)} {v : Fin 2 → ℚ} (hv : ∀ i, i ∉ S → v i = 0) :
    v * indicator S = v :=
  (mul_comm _ _).trans (indicator_mul hv)

/-- A function between two indicators is the function times the indicator of the intersection. -/
theorem indicator_mul_mul_indicator (S T : Finset (Fin 2)) (v : Fin 2 → ℚ) :
    indicator S * v * indicator T = v * indicator (S ∩ T) := by
  rw [← indicator_mul_indicator, mul_comm (indicator S) v, mul_assoc]

/-- The function of a cast read forwards. -/
theorem iso_hom_fun {a b : Part} {f g : Arrow a b} (h : f = g) :
    (eqToIso h).hom.1 = indicator f.val := by
  subst h; rfl

/-- The function of a cast read backwards. -/
theorem iso_inv_fun {a b : Part} {f g : Arrow a b} (h : f = g) :
    (eqToIso h).inv.1 = indicator g.val := by
  subst h; rfl

/-- The function of a left whiskering. -/
theorem whiskerL_fun {a b c : Part} (f : Arrow a b) {g g' : Arrow b c} (η : g ⟶ g') :
    (whiskerL f η).1 = indicator f.val * η.1 := rfl

/-- The function of a right whiskering. -/
theorem whiskerR_fun {a b c : Part} {f f' : Arrow a b} (η : f ⟶ f') (g : Arrow b c) :
    (whiskerR η g).1 = η.1 * indicator g.val := rfl

theorem whiskerL_id {a b c : Part} (f : Arrow a b) (g : Arrow b c) :
    whiskerL f (𝟙 g) = 𝟙 (compArrow f g) :=
  cell_ext (indicator_mul_indicator f.val g.val)

theorem whiskerL_comp {a b c : Part} (f : Arrow a b) {g h i : Arrow b c} (η : g ⟶ h)
    (θ : h ⟶ i) : whiskerL f (η ≫ θ) = whiskerL f η ≫ whiskerL f θ :=
  cell_ext (mul_indicator_mul f.val η.1 θ.1)

theorem compArrow_assoc {a b c d : Part} (f : Arrow a b) (g : Arrow b c) (h : Arrow c d) :
    compArrow (compArrow f g) h = compArrow f (compArrow g h) :=
  Arrow.ext (by simp only [compArrow, Finset.inter_assoc])

theorem idArrow_compArrow {a b : Part} (f : Arrow a b) : compArrow (idArrow a) f = f :=
  Arrow.ext (by simp only [compArrow, idArrow, Finset.inter_eq_right.2 f.le_left])

theorem compArrow_idArrow {a b : Part} (f : Arrow a b) : compArrow f (idArrow b) = f :=
  Arrow.ext (by simp only [compArrow, idArrow, Finset.inter_eq_left.2 f.le_right])

/-- The associator. -/
def assocIso {a b c d : Part} (f : Arrow a b) (g : Arrow b c) (h : Arrow c d) :
    compArrow (compArrow f g) h ≅ compArrow f (compArrow g h) :=
  eqToIso (compArrow_assoc f g h)

/-- The left unitor. -/
def leftIso {a b : Part} (f : Arrow a b) : compArrow (idArrow a) f ≅ f :=
  eqToIso (idArrow_compArrow f)

/-- The right unitor. -/
def rightIso {a b : Part} (f : Arrow a b) : compArrow f (idArrow b) ≅ f :=
  eqToIso (compArrow_idArrow f)

/-- The function of an associator read forwards. -/
theorem assocIso_hom_fun {a b c d : Part} (f : Arrow a b) (g : Arrow b c) (h : Arrow c d) :
    (assocIso f g h).hom.1 = indicator (f.val ∩ g.val ∩ h.val) := iso_hom_fun _

/-- The function of an associator read backwards. -/
theorem assocIso_inv_fun {a b c d : Part} (f : Arrow a b) (g : Arrow b c) (h : Arrow c d) :
    (assocIso f g h).inv.1 = indicator (f.val ∩ (g.val ∩ h.val)) := iso_inv_fun _

/-- The function of a left unitor read forwards. -/
theorem leftIso_hom_fun {a b : Part} (f : Arrow a b) :
    (leftIso f).hom.1 = indicator (a.supp ∩ f.val) := iso_hom_fun _

/-- The function of a left unitor read backwards. -/
theorem leftIso_inv_fun {a b : Part} (f : Arrow a b) :
    (leftIso f).inv.1 = indicator f.val := iso_inv_fun _

/-- The function of a right unitor read forwards. -/
theorem rightIso_hom_fun {a b : Part} (f : Arrow a b) :
    (rightIso f).hom.1 = indicator (f.val ∩ b.supp) := iso_hom_fun _

/-- The function of a right unitor read backwards. -/
theorem rightIso_inv_fun {a b : Part} (f : Arrow a b) :
    (rightIso f).inv.1 = indicator f.val := iso_inv_fun _

theorem idArrow_whiskerL {a b : Part} {f g : Arrow a b} (η : f ⟶ g) :
    whiskerL (idArrow a) η = (leftIso f).hom ≫ η ≫ (leftIso g).inv := by
  refine cell_ext ?_
  rw [whiskerL_fun, comp_fun, comp_fun, leftIso_hom_fun, leftIso_inv_fun, idArrow_val]
  funext j
  by_cases hh : j ∈ f.val ∩ g.val
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hh
    simp [indicator, h1, h2, f.le_left h1]
  · simp [η.2 j hh]

theorem id_whiskerR {a b c : Part} (f : Arrow a b) (g : Arrow b c) :
    whiskerR (𝟙 f) g = 𝟙 (compArrow f g) :=
  cell_ext (indicator_mul_indicator f.val g.val)

theorem comp_whiskerR {a b c : Part} {f g h : Arrow a b} (η : f ⟶ g) (θ : g ⟶ h)
    (i : Arrow b c) : whiskerR (η ≫ θ) i = whiskerR η i ≫ whiskerR θ i := by
  refine cell_ext ?_
  rw [whiskerR_fun, comp_fun, comp_fun, whiskerR_fun, whiskerR_fun, mul_comm,
    mul_indicator_mul, mul_comm η.1, mul_comm θ.1]

theorem whiskerR_idArrow {a b : Part} {f g : Arrow a b} (η : f ⟶ g) :
    whiskerR η (idArrow b) = (rightIso f).hom ≫ η ≫ (rightIso g).inv := by
  refine cell_ext ?_
  rw [whiskerR_fun, comp_fun, comp_fun, rightIso_hom_fun, rightIso_inv_fun, idArrow_val]
  funext j
  by_cases hh : j ∈ f.val ∩ g.val
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hh
    simp [indicator, h1, h2, f.le_right h1]
  · simp [η.2 j hh]

theorem compArrow_whiskerL {a b c d : Part} (f : Arrow a b) (g : Arrow b c) {h h' : Arrow c d}
    (η : h ⟶ h') :
    whiskerL (compArrow f g) η =
      (assocIso f g h).hom ≫ whiskerL f (whiskerL g η) ≫ (assocIso f g h').inv := by
  refine cell_ext ?_
  rw [whiskerL_fun, comp_fun, comp_fun, whiskerL_fun, whiskerL_fun, assocIso_hom_fun,
    assocIso_inv_fun, compArrow_val]
  funext j
  by_cases hh : j ∈ h.val ∩ h'.val
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hh
    by_cases h3 : j ∈ f.val <;> by_cases h4 : j ∈ g.val <;>
      simp [indicator, h1, h2, h3, h4]
  · simp [η.2 j hh]

theorem whiskerR_compArrow {a b c d : Part} {f f' : Arrow a b} (η : f ⟶ f') (g : Arrow b c)
    (h : Arrow c d) :
    whiskerR η (compArrow g h) =
      (assocIso f g h).inv ≫ whiskerR (whiskerR η g) h ≫ (assocIso f' g h).hom := by
  refine cell_ext ?_
  rw [whiskerR_fun, comp_fun, comp_fun, whiskerR_fun, whiskerR_fun, assocIso_hom_fun,
    assocIso_inv_fun, compArrow_val]
  funext j
  by_cases hh : j ∈ f.val ∩ f'.val
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hh
    by_cases h3 : j ∈ g.val <;> by_cases h4 : j ∈ h.val <;>
      simp [indicator, h1, h2, h3, h4]
  · simp [η.2 j hh]

theorem whiskerLR_assoc {a b c d : Part} (f : Arrow a b) {g g' : Arrow b c} (η : g ⟶ g')
    (h : Arrow c d) :
    whiskerR (whiskerL f η) h =
      (assocIso f g h).hom ≫ whiskerL f (whiskerR η h) ≫ (assocIso f g' h).inv := by
  refine cell_ext ?_
  rw [whiskerR_fun, whiskerL_fun, comp_fun, comp_fun, whiskerL_fun, whiskerR_fun,
    assocIso_hom_fun, assocIso_inv_fun]
  funext j
  by_cases hh : j ∈ g.val ∩ g'.val
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hh
    by_cases h3 : j ∈ f.val <;> by_cases h4 : j ∈ h.val <;>
      simp [indicator, h1, h2, h3, h4]
  · simp [η.2 j hh]

theorem whiskerLR_exchange {a b c : Part} {f g : Arrow a b} {h i : Arrow b c} (η : f ⟶ g)
    (θ : h ⟶ i) : whiskerL f θ ≫ whiskerR η i = whiskerR η h ≫ whiskerL g θ := by
  refine cell_ext ?_
  rw [comp_fun, comp_fun, whiskerL_fun, whiskerL_fun, whiskerR_fun, whiskerR_fun]
  funext j
  by_cases h1 : j ∈ f.val ∩ g.val
  · by_cases h2 : j ∈ h.val ∩ i.val
    · simp_all [indicator]; ring
    · simp [θ.2 j h2]
  · simp [η.2 j h1]

theorem pentagon_eq {a b c d e : Part} (f : Arrow a b) (g : Arrow b c) (h : Arrow c d)
    (i : Arrow d e) :
    whiskerR (assocIso f g h).hom i ≫ (assocIso f (compArrow g h) i).hom ≫
        whiskerL f (assocIso g h i).hom =
      (assocIso (compArrow f g) h i).hom ≫ (assocIso f g (compArrow h i)).hom := by
  refine cell_ext ?_
  rw [comp_fun, comp_fun, comp_fun, whiskerR_fun, whiskerL_fun, assocIso_hom_fun, assocIso_hom_fun,
    assocIso_hom_fun, assocIso_hom_fun, assocIso_hom_fun, compArrow_val, compArrow_val,
    compArrow_val]
  funext j
  by_cases h1 : j ∈ f.val <;> by_cases h2 : j ∈ g.val <;> by_cases h3 : j ∈ h.val <;>
    by_cases h4 : j ∈ i.val <;> simp [indicator, h1, h2, h3, h4]

theorem triangle_eq {a b c : Part} (f : Arrow a b) (g : Arrow b c) :
    (assocIso f (idArrow b) g).hom ≫ whiskerL f (leftIso g).hom =
      whiskerR (rightIso f).hom g := by
  refine cell_ext ?_
  rw [comp_fun, whiskerR_fun, whiskerL_fun, assocIso_hom_fun, leftIso_hom_fun, rightIso_hom_fun,
    idArrow_val]
  funext j
  by_cases h1 : j ∈ f.val <;> by_cases h2 : j ∈ g.val <;> by_cases h3 : j ∈ b.supp <;>
    simp [indicator, h1, h2, h3]

instance bicategory : Bicategory.{0, 0} Part where
  Hom := Arrow
  id := idArrow
  comp := compArrow
  homCategory a b := category a b
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η g := whiskerR η g
  associator f g h := assocIso f g h
  leftUnitor f := leftIso f
  rightUnitor f := rightIso f
  whiskerLeft_id f g := whiskerL_id f g
  whiskerLeft_comp f _ _ _ η θ := whiskerL_comp f η θ
  id_whiskerLeft η := idArrow_whiskerL η
  comp_whiskerLeft f g _ _ η := compArrow_whiskerL f g η
  id_whiskerRight f g := id_whiskerR f g
  comp_whiskerRight η θ i := comp_whiskerR η θ i
  whiskerRight_id η := whiskerR_idArrow η
  whiskerRight_comp η g h := whiskerR_compArrow η g h
  whisker_assoc f _ _ η h := whiskerLR_assoc f η h
  whisker_exchange η θ := whiskerLR_exchange η θ
  pentagon f g h i := pentagon_eq f g h i
  triangle f g := triangle_eq f g

instance strict : Bicategory.Strict Part where
  id_comp f := idArrow_compArrow f
  comp_id f := compArrow_idArrow f
  assoc f g h := compArrow_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance addCommGroup {a b : Part} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  inferInstanceAs (AddCommGroup (supportedOn (Arrow.val f ∩ Arrow.val g)))

instance preadditive (a b : Part) : Preadditive (a ⟶ b) where
  add_comp _ _ _ η η' θ := cell_ext (by exact add_mul η.1 η'.1 θ.1)
  comp_add _ _ _ η θ θ' := cell_ext (by exact mul_add η.1 θ.1 θ'.1)

instance module {a b : Part} (f g : a ⟶ b) : Module ℚ (f ⟶ g) :=
  inferInstanceAs (Module ℚ (supportedOn (Arrow.val f ∩ Arrow.val g)))

instance linear (a b : Part) : Linear ℚ (a ⟶ b) where
  homModule := module
  smul_comp _ _ _ r η θ := cell_ext (smul_mul_assoc r η.1 θ.1)
  comp_smul _ _ _ η r θ := cell_ext (mul_smul_comm r η.1 θ.1)

instance locallyLinear : LocallyLinear ℚ Part where
  homFinite _ _ := ⟨fun f g =>
    inferInstanceAs (FiniteDimensional ℚ (supportedOn (Arrow.val f ∩ Arrow.val g)))⟩
  whiskerLeft_add f _ _ η θ := cell_ext (mul_add (indicator (Arrow.val f)) η.1 θ.1)
  whiskerLeft_smul f _ _ r η := cell_ext (mul_smul_comm r (indicator (Arrow.val f)) η.1)
  add_whiskerRight η θ h := cell_ext (add_mul η.1 θ.1 (indicator (Arrow.val h)))
  smul_whiskerRight r η h := cell_ext (smul_mul_assoc r η.1 (indicator (Arrow.val h)))

/-- The strict linear 2-category of supports in two points. -/
abbrev twoCat : LinearTwoCat.{0, 0} ℚ where
  Obj := Part

/-- The set of one of the two points. -/
abbrev point (i : Fin 2) : twoCat := ⟨{i}⟩

/-- The set of both points. -/
abbrev whole : twoCat := ⟨Finset.univ⟩

/-- The two singletons generate. -/
theorem generates_point : twoCat.Generates point := by
  intro y
  let f : ∀ i, y ⟶ point i := fun i =>
    ⟨y.supp ∩ {i}, Finset.inter_subset_left, Finset.inter_subset_right⟩
  let g : ∀ i, point i ⟶ y := fun i =>
    ⟨y.supp ∩ {i}, Finset.inter_subset_right, Finset.inter_subset_left⟩
  refine ⟨2, id, f, g, fun i => ⟨indicator (y.supp ∩ {i}), fun j hj => ?_⟩,
    fun i => ⟨indicator (y.supp ∩ {i}), fun j hj => ?_⟩, cell_ext ?_⟩
  · rw [indicator, if_neg]
    intro h
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h
    exact hj (Finset.mem_inter.2 (by
      constructor <;> simp_all [f, g, idArrow, compArrow, CategoryStruct.id, CategoryStruct.comp]))
  · rw [indicator, if_neg]
    intro h
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h
    exact hj (Finset.mem_inter.2 (by
      constructor <;> simp_all [f, g, idArrow, compArrow, CategoryStruct.id, CategoryStruct.comp]))
  funext j
  simp only [Fin.sum_univ_two]
  change indicator (y.supp ∩ {0}) j * indicator (y.supp ∩ {0}) j +
    indicator (y.supp ∩ {1}) j * indicator (y.supp ∩ {1}) j = indicator y.supp j
  by_cases h : j ∈ y.supp <;> fin_cases j <;> simp_all [indicator]

/-- The whole set is a condensate of no singleton: every composite through one of them misses
the other point. -/
theorem comp_ne_id (i : Fin 2) (f : whole ⟶ point i) (g : point i ⟶ whole)
    (s : 𝟙 whole ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 whole) : s ≫ r ≠ 𝟙 (𝟙 whole) := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
  have hf : j ∉ Arrow.val f := fun hm => hj (Finset.mem_singleton.1 (f.le_right hm))
  have h1 := congrArg (fun η => (Subtype.val η : Fin 2 → ℚ) j) h
  change (Subtype.val s : Fin 2 → ℚ) j * (Subtype.val r : Fin 2 → ℚ) j =
    indicator Finset.univ j at h1
  rw [s.2 j fun hm => hf (Finset.mem_inter.1 (Finset.mem_inter.1 hm).2).1, zero_mul] at h1
  exact one_ne_zero (h1.trans (by simp [indicator])).symm

/-- The whole set is not a zero object. -/
theorem id_ne_zero : (𝟙 (𝟙 whole)) ≠ 0 := fun h =>
  one_ne_zero (α := ℚ) (by
    have h1 := congrArg (fun η => (Subtype.val η : Fin 2 → ℚ) 0) h
    simp [indicator, CategoryStruct.id, cellId, idArrow] at h1)

/-- **A sum over two components**: a linear 2-category generated by two objects with an object,
not zero, that is a condensate of no single one of them. -/
theorem exists_generates_not_condensate :
    ∃ (B : LinearTwoCat.{0, 0} ℚ) (p : Fin 2 → B) (y : B), B.Generates p ∧ 𝟙 (𝟙 y) ≠ 0 ∧
      ∀ (i : Fin 2) (f : y ⟶ p i) (g : p i ⟶ y) (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y),
        s ≫ r ≠ 𝟙 (𝟙 y) :=
  ⟨twoCat, point, whole, generates_point, id_ne_zero, comp_ne_id⟩

end ShortProofs.WeakEquivalence.TwoComponents
