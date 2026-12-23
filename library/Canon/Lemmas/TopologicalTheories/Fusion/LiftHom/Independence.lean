/-
Distinct conjugates of a point that sees everything are linearly independent.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.PointBasis

/-!
# Independence of conjugates

Let `r : U a ⟶ U 1` see every 2-morphism to the image of the identity and be fixed by no
conjugation but the trivial one.  A linear relation between the conjugates of `r` holds between
their values at every element of `U X`, for every endomorphism `X` of the unit; these values
contain all products of values at elements of `U a`, which separate the conjugates.  So there is
no relation.

* `FarTopology.Fusion.linearIndependent_pointConj`: the independence.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)}

section Scalars

variable {b c d : Z}

/-- Whiskering on the left is homogeneous. -/
theorem mapLeft_smul (f : b ⟶ c) {g g' : c ⟶ d} (l : k) (θ : K.map g ⟶ K.map g') :
    mapLeft K f (l • θ) = l • mapLeft K f θ := by
  rw [mapLeft, LocallyLinear.whiskerLeft_smul (k := k), Linear.smul_comp, Linear.comp_smul]
  rfl

/-- Whiskering on the right is homogeneous. -/
theorem mapRight_smul {g g' : b ⟶ c} (l : k) (θ : K.map g ⟶ K.map g') (f : c ⟶ d) :
    mapRight K (l • θ) f = l • mapRight K θ f := by
  rw [mapRight, LocallyLinear.smul_whiskerRight (k := k), Linear.smul_comp, Linear.comp_smul]
  rfl

end Scalars

variable (K) in
/-- The image of the identity of the unit is not zero. -/
theorem id_map_unit_ne_zero :
    (𝟙 (K.map (𝟙 MZ.tensorUnit.unit)) : _ ⟶ _) ≠ 0 := fun h => by
  obtain ⟨x, -⟩ := Fintype.card_eq_one_iff.1 (card_obj_unit K)
  let e := K.mapId MZ.tensorUnit.unit
  have h₁ : (𝟙 (𝟙 (K.obj MZ.tensorUnit.unit)) : _ ⟶ _) = 0 := by
    rw [← e.inv_hom_id, ← Category.comp_id e.inv, h, Limits.comp_zero, Limits.zero_comp]
  have h₂ := congrArg (fun t => t.mat x x) h₁
  rw [id_mat, if_pos rfl] at h₂
  exact one_ne_zero h₂

variable (K) in
/-- The values of the conjugates of a 2-morphism `U X ⟶ U 1` at one element of `U X`. -/
def IsValue (g : G → k) : Prop :=
  ∃ (X : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
    (u : K.map X ⟶ K.map (𝟙 MZ.tensorUnit.unit)) (s : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map X),
    ∀ x, s ≫ pointConj K u x = g x • 𝟙 _

/-- Constants are values. -/
theorem isValue_one : IsValue K fun _ => (1 : k) :=
  ⟨𝟙 _, 𝟙 _, 𝟙 _, fun x => by
    rw [Category.id_comp, one_smul]
    exact cellCompatible_iff_conj.1 (CellCompatible.id _) x⟩

/-- Products of values are values. -/
theorem IsValue.mul {g g' : G → k} (hg : IsValue K g) (hg' : IsValue K g') :
    IsValue K fun x => g x * g' x := by
  obtain ⟨X, u, s, h⟩ := hg
  obtain ⟨X', u', s', h'⟩ := hg'
  let e := λ_ (𝟙 MZ.tensorUnit.unit)
  refine ⟨X ≫ X', mapLeft K X u' ≫ mapRight K u (𝟙 _) ≫ K.map₂ e.hom,
    K.map₂ e.inv ≫ mapRight K s (𝟙 _) ≫ mapLeft K X s', fun x => ?_⟩
  have hrel := (related_mapLeft K X (related_conj (F := (K.lift _ _).obj X')
    (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) x u')).comp
    ((related_mapRight K (related_conj (F := (K.lift _ _).obj X)
      (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) x u) (𝟙 MZ.tensorUnit.unit)).comp
      (Related.of_compatible (K.cell_map₂ e.hom) (point x)))
  refine (congrArg (_ ≫ ·) (unique (F := (K.lift _ _).obj (X ≫ X'))
    (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) (related_conj x _) hrel)).trans ?_
  change (K.map₂ e.inv ≫ mapRight K s (𝟙 _) ≫ mapLeft K X s') ≫
    mapLeft K X (pointConj K u' x) ≫ mapRight K (pointConj K u x) (𝟙 _) ≫ K.map₂ e.hom = _
  simp only [Category.assoc]
  rw [← Category.assoc (mapLeft K X s'), ← mapLeft_comp, h' x, mapLeft_smul, mapLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, ← Category.assoc (mapRight K s _),
    ← mapRight_comp, h x, mapRight_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    smul_smul, ← K.map₂_id, mapRight_map₂, id_whiskerRight, K.map₂_id, Category.id_comp,
    map₂_inv_hom, K.map₂_id, mul_comm]

variable {a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
  (r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit))
  (h₁ : ∀ X : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit,
    Function.Surjective fun φ : X ⟶ a => K.map₂ φ ≫ r)

include h₁ in
/-- A relation between the conjugates of a point holds between all values. -/
theorem sum_mul_eq_zero [Fintype G] {l : G → k} (hl : ∑ x, l x • pointConj K r x = 0)
    {g : G → k} (hg : IsValue K g) : ∑ x, l x * g x = 0 := by
  obtain ⟨X, u, s, h⟩ := hg
  obtain ⟨φ, rfl⟩ := h₁ X u
  refine smul_left_injective k (id_map_unit_ne_zero K) ?_
  simp only [zero_smul, Finset.sum_smul, ← smul_smul, ← h]
  have hc : ∀ x, pointConj K (K.map₂ φ ≫ r) x = K.map₂ φ ≫ pointConj K r x := fun x =>
    unique (F := (K.lift _ _).obj X) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
      (related_conj x _) ((Related.of_compatible (K.cell_map₂ φ) _).comp
        (related_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) x r))
  rw [Finset.sum_congr rfl fun x _ => congrArg (fun t => l x • (s ≫ t)) (hc x)]
  simp only [← Category.assoc, ← Linear.comp_smul, ← Preadditive.comp_sum, hl, Limits.comp_zero]

/-- A value separates two distinct conjugates of a point and depends only on the conjugate. -/
theorem exists_isValue_separating {η : 𝟙 _ ⟶ a} (hη : K.map₂ η ≫ r = 𝟙 _) {x₀ y : G}
    (h : pointConj K r x₀ ≠ pointConj K r y) :
    ∃ g : G → k, IsValue K g ∧ g x₀ ≠ 0 ∧ g y = 0 ∧
      ∀ x x', pointConj K r x = pointConj K r x' → g x = g x' := by
  obtain ⟨s, hs⟩ := exists_comp_ne_zero (sub_ne_zero.2 h)
  choose e he using fun x => exists_smul_id_map_unit K (s ≫ pointConj K r x)
  refine ⟨fun x => e x - e y, ⟨a, r, s - e y • K.map₂ η, fun x => ?_⟩, fun h' => ?_, sub_self _,
    fun x x' hxx => congrArg (· - e y) (smul_left_injective k (id_map_unit_ne_zero K) ?_)⟩
  · have hηx : K.map₂ η ≫ pointConj K r x = 𝟙 _ := by
      let F := (K.lift MZ.tensorUnit.unit MZ.tensorUnit.unit).obj a
      let H := (K.lift MZ.tensorUnit.unit MZ.tensorUnit.unit).obj (𝟙 MZ.tensorUnit.unit)
      refine ((congrArg (· ≫ pointConj K r x) (cellCompatible_iff_conj (F := H) (H := F)
        |>.1 (K.cell_map₂ η) x)).symm.trans ?_)
      exact (conj_comp (F := H) (H := F) (K := H) x _ r).symm.trans
        ((congrArg (conj H H x) hη).trans
          (cellCompatible_iff_conj.1 (CellCompatible.id H.cell) x))
    rw [Preadditive.sub_comp, Linear.smul_comp, hηx, he x, sub_smul]
  · rw [Preadditive.comp_sub, he x₀, he y, ← sub_smul, show e x₀ - e y = 0 from h',
      zero_smul] at hs
    exact hs rfl
  · change e x • 𝟙 _ = e x' • 𝟙 _
    rw [← he x, ← he x', hxx]

include h₁ in
/-- **Distinct conjugates of a point are linearly independent.** -/
theorem linearIndependent_pointConj [Fintype G] {η : 𝟙 _ ⟶ a} (hη : K.map₂ η ≫ r = 𝟙 _)
    (hfree : ∀ x, pointConj K r x = r → x = 1) : LinearIndependent k (pointConj K r) := by
  rw [Fintype.linearIndependent_iff]
  intro l hl x₀
  have hne : ∀ y, y ≠ x₀ → pointConj K r x₀ - pointConj K r y ≠ 0 := fun y hy h => by
    refine hy (mul_inv_eq_one.1 (hfree _ ?_))
    have h' : pointConj K r y = pointConj K r x₀ := (sub_eq_zero.1 h).symm
    refine (conj_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
      y x₀⁻¹ r).symm.trans ((congrArg _ h').trans ?_)
    exact (conj_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
      x₀ x₀⁻¹ r).trans ((congrArg (fun z => pointConj K r z) (mul_inv_cancel x₀)).trans
        (conj_one _))
  have hsep : ∀ y, ∃ g, IsValue K g ∧ g x₀ ≠ 0 ∧ (y ≠ x₀ → g y = 0) := fun y => by
    by_cases hy : y = x₀
    · exact ⟨_, isValue_one, one_ne_zero, fun h => absurd hy h⟩
    obtain ⟨g, hg, hg₀, hgy, -⟩ :=
      exists_isValue_separating r hη fun h => hne y hy (sub_eq_zero.2 h)
    exact ⟨g, hg, hg₀, fun _ => hgy⟩
  choose g hg hg₀ hgy using hsep
  have hprod : ∀ F : Finset G, IsValue K fun x => ∏ y ∈ F, g y x := fun F => by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using isValue_one
    | insert y F hy ih =>
      simp only [Finset.prod_insert hy]
      exact (hg y).mul ih
  have h := sum_mul_eq_zero r h₁ hl (hprod Finset.univ)
  rw [Finset.sum_eq_single x₀] at h
  · exact (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.2 fun y _ => hg₀ y)
  · intro x _ hx
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) (hgy x hx))
  · exact fun h' => absurd (Finset.mem_univ _) h'

end FarTopology.Fusion

end
