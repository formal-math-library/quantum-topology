import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.SatakeTheory.GroundLinear.Universal

/-!
# The unit complex and one complex of modules

A pair of the unit complex and a complex of `A`-modules maps to its two members and, by the
multiplication with scalars, to the complex of modules.  All three maps are universal: they have
sections, and a multilinear map that factors in the positions does not change when it is composed
with the idempotent that belongs to the section.

## Main results

* `SatakeTheory.ActionTuple.isUniversalMap_toUnit`, `SatakeTheory.ActionTuple.isUniversalMap_toMember`
  and `SatakeTheory.ActionTuple.isUniversalMap_toModule`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace DerivedGeometry.MultilinearMap

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ}
  {M : Fin p → DGModule A} {S : Finset (Fin p)} {N : DGModule B}

/-- The value of a multilinear map depends on the elements, not on the degrees that they are
given with. -/
lemma toFun_congr_val (f : MultilinearMap φ M S N) {x y : ∀ a, (M a).Homog}
    (h : ∀ a ∈ S, (x a).val = (y a).val) : f.toFun x = f.toFun y := by
  have h₀ : ∀ {x : ∀ a, (M a).Homog} {a}, a ∈ S → (x a).val = 0 → f.toFun x = 0 := by
    intro x a ha h
    refine Eq.trans (congrArg f.toFun ?_) (f.inSlot ha x (x a).degree).map_zero
    funext b
    rcases eq_or_ne b a with rfl | hb
    · have e : x b = ⟨(x b).degree, 0, zero_mem _⟩ := DGModule.Homog.ext rfl h
      exact e.trans (Function.update_self (β := fun b => (M b).Homog) b _ x).symm
    · exact (Function.update_of_ne (β := fun b => (M b).Homog) hb _ x).symm
  by_cases hz : ∃ a ∈ S, (x a).val = 0
  · obtain ⟨a, ha, hx⟩ := hz
    rw [h₀ ha hx, h₀ ha ((h a ha).symm.trans hx)]
  · push Not at hz
    refine f.congr' fun a ha => DGModule.Homog.ext ?_ (h a ha)
    have := (M a).isInternal.chooseDecomposition
    exact DirectSum.degree_eq_of_mem_mem (M a).deg (x a).mem (h a ha ▸ (y a).mem) (hz a ha)

/-- A cycle of degree zero, as a multilinear map without inputs. -/
def nullary (φ : A ⟶ B) (M : Fin p → DGModule A) (hS : S = ∅) {y : N.carrier} (hy : y ∈ N.deg 0)
    (hd : N.d y = 0) : MultilinearMap φ M S N where
  toFun _ := y
  mem' x := by subst hS; exact hy
  congr' _ := rfl
  map_add' ha := by subst hS; exact absurd ha (Finset.notMem_empty _)
  map_smul' ha := by subst hS; exact absurd ha (Finset.notMem_empty _)
  d_apply' x := by subst hS; exact hd

end DerivedGeometry.MultilinearMap

namespace SatakeTheory.ActionTuple

/-- If no positions cross, composites of maps of tuples have no signs. -/
lemma comp_maps_of_not_crosses {k : Type v} [CommRing k] {X Y Z : ModuleTuple.{u} k} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : ∀ a b, ¬ Crosses f.indexHom a b) (j : Fin Z.index.card)
    (x : ∀ a, (X.obj a).Homog) :
    ((f ≫ g).maps j).toFun x = (g.maps j).toFun (MultilinearMap.values f.maps x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps j).toFun _ = _
  rw [crossing_eq_zero _ fun a _ b _ => h a b, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Positions with images in one point do not cross. -/
lemma not_crosses_of_target {p q : ℕ} [Subsingleton (Fin q)] (α : Fin p → Option (Fin q))
    (a b : Fin p) : ¬ Crosses α a b :=
  fun ⟨_, j, j', _, _, h⟩ => h.ne (Subsingleton.elim j' j)

/-- One position does not cross with itself. -/
lemma not_crosses_of_source {p q : ℕ} [Subsingleton (Fin p)] (α : Fin p → Option (Fin q))
    (a b : Fin p) : ¬ Crosses α a b :=
  fun ⟨h, _⟩ => h.ne (Subsingleton.elim a b)

/-- The pointed map that keeps both points has all of them over the one point. -/
lemma fibre_fold_two (j : Fin 1) :
    fibre (FinPtd.fold.{u} 2) j = (Finset.univ : Finset (Fin 2)) := by
  decide +revert

/-- The pointed map that keeps one point has that one over the one point. -/
lemma fibre_rho_two (i : Fin 2) (j : Fin 1) :
    fibre (FinPtd.rho.{u} 2 i) j = ({i} : Finset (Fin 2)) := by
  decide +revert

/-- The inclusion of one point has it over its image. -/
lemma fibre_inclusion (i : Fin 2) : fibre (fun _ : Fin 1 => some i) i = {0} := by
  decide +revert

/-- The inclusion of one point has nothing over the other point. -/
lemma fibre_inclusion_of_ne {i j : Fin 2} (h : i ≠ j) :
    fibre (fun _ : Fin 1 => some i) j = ∅ := by
  decide +revert

attribute [local instance] groundModule

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- A map with a section is universal if the values of multilinear maps over its multiples do not
change under the idempotent that belongs to the section. -/
theorem isUniversalMap_of_section {X T : ActionTuple k A} (u : X ⟶ T)
    (s : T.toModuleTuple ⟶ X.toModuleTuple) (hs : s ≫ u.1 = 𝟙 _)
    (halg : u.1.algHom ≫ s.algHom = 𝟙 _)
    (h : ∀ (Z : ModuleTuple.{u} k) (β : T.index ⟶ Z.index) (F : X.toModuleTuple ⟶ Z),
      F.indexHom = u.1.indexHom ≫ β →
        ∀ j x, ((u.1 ≫ s ≫ F).maps j).toFun x = (F.maps j).toFun x) :
    IsUniversalMap u := fun Z β F hF => by
  have hβ : s.indexHom ≫ F.indexHom = β := by
    refine (congrArg (s.indexHom ≫ ·) hF).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ β) (congrArg ModuleTuple.Hom.indexHom hs)).trans (Category.id_comp β)
  refine ⟨s ≫ F, ⟨hβ, ModuleTuple.Hom.ext ?_ ?_ (h Z β F hF)⟩, fun G ⟨_, hG⟩ => by
    rw [← hG, ← Category.assoc, hs, Category.id_comp]⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F.algHom) halg).trans (Category.id_comp _))
  · exact (congrArg (u.1.indexHom ≫ ·) hβ).trans hF.symm

/-! ### The unit complex -/

variable (k) in
/-- The unit complex: `k` in degree zero. -/
noncomputable abbrev unitComplex : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.unit (groundAlgebra k).obj

/-- The scalar that an element of the unit complex is. -/
noncomputable def coefficient (v : (unitComplex k).toDGModule.carrier) : k :=
  (show PUnit.{u + 1} →₀ k from v) PUnit.unit

/-- Homogeneous elements of the unit complex outside degree zero vanish. -/
lemma coefficient_eq_zero (x : (unitComplex k).toDGModule.Homog) (h : x.degree ≠ 0) :
    coefficient x.val = 0 :=
  eq_zero_of_mem_groundDeg k (by simpa using h) (x.mem PUnit.unit)

/-- The differential of the unit complex vanishes. -/
lemma coefficient_d (v : (unitComplex k).toDGModule.carrier) :
    coefficient ((unitComplex k).toDGModule.d v) = 0 := by
  refine (congrArg (fun w => coefficient ((unitComplex k).toDGModule.d w))
    (Finsupp.unique_single (show PUnit.{u + 1} →₀ k from v))).trans
      ((congrArg coefficient (SemifreeModule.extendD_single _ PUnit.unit _)).trans ?_)
  simp [coefficient]

/-- The generator of the unit complex is one. -/
lemma coefficient_gen : coefficient (k := k) ((unitComplex k).gen PUnit.unit).val = 1 :=
  Finsupp.single_eq_same

/-- An element of the unit complex is a multiple of the generator. -/
lemma eq_coefficient_smul_gen (v : (unitComplex k).toDGModule.carrier) :
    v = coefficient v • ((unitComplex k).gen PUnit.unit).val := by
  refine (Finsupp.unique_single (show PUnit.{u + 1} →₀ k from v)).trans ?_
  refine Eq.trans ?_ (Finsupp.smul_single (coefficient v) PUnit.unit (1 : k)).symm
  rw [smul_eq_mul, mul_one]
  rfl

/-! ### The pair and its maps -/

variable (K : ChainComplex (ModuleCat.{u} A) ℤ)

/-- The unit complex and a complex of `A`-modules. -/
noncomputable abbrev withUnit : ActionTuple k A :=
  ⟨FinPtd.of 2, ![.inl (unitComplex k), .inr K]⟩

/-- The product of a scalar and an element of a complex of modules. -/
noncomputable def product (x : ∀ a, ((withUnit (k := k) K).obj a).toDGModule.Homog) :
    (total k K).carrier :=
  coefficient (x (0 : Fin 2)).val • (x (1 : Fin 2)).val

/-- The product is multilinear. -/
noncomputable def productMap {S : Finset (Fin 2)} (hS : S = Finset.univ) :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => ((withUnit (k := k) K).obj a).toDGModule) S
      (total k K) where
  toFun := product K
  mem' x := by
    subst hS
    rw [Fin.sum_univ_two]
    change coefficient (x (0 : Fin 2)).val • (x (1 : Fin 2)).val ∈ _
    by_cases h : (x (0 : Fin 2)).degree = 0
    · rw [h]
      exact (total k K).smul_mem (m := 0) (a := coefficient (x (0 : Fin 2)).val)
        (by simp [groundDeg]) (x (1 : Fin 2)).mem
    · rw [coefficient_eq_zero _ h, zero_smul]
      exact zero_mem _
  congr' {x y} h := by
    subst hS
    unfold product
    rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)]
  map_add' {a} _ x n u v hu hv := by
    fin_cases a
    · exact add_smul (coefficient u) (coefficient v) (x (1 : Fin 2)).val
    · exact smul_add (coefficient (x (0 : Fin 2)).val) (show (total k K).carrier from u) v
  map_smul' {a} _ x e r hr := by
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      fin_cases a
      · exact mul_smul r (coefficient (x (0 : Fin 2)).val) (x (1 : Fin 2)).val
      · exact smul_comm (coefficient (x (0 : Fin 2)).val) (show k from r) (x (1 : Fin 2)).val
    · obtain rfl : r = 0 := eq_zero_of_mem_groundDeg k he hr
      have h : (𝟙 (groundAlgebra k).obj : (groundAlgebra k).obj ⟶ _).toAlgHom 0 • product K x =
          0 := (congrArg (· • product K x) (map_zero _)).trans (zero_smul _ _)
      rw [h, smul_zero]
      fin_cases a
      · exact (mul_smul 0 (coefficient (x (0 : Fin 2)).val) (x (1 : Fin 2)).val).trans
          (zero_smul k _)
      · exact (smul_comm (coefficient (x (0 : Fin 2)).val) (0 : k) (x (1 : Fin 2)).val).trans
          (zero_smul k _)
  d_apply' x := by
    subst hS
    have h₀ : before Finset.univ (0 : Fin 2) (fun b => (x b).degree) = 0 := by simp [before]
    have h₁ : before Finset.univ (1 : Fin 2) (fun b => (x b).degree) = (x (0 : Fin 2)).degree := by
      simp [before]
    rw [Fin.sum_univ_two, h₀, h₁]
    have h₂ : ((x (0 : Fin 2)).degree.negOnePow : ℤ) •
        (coefficient (x (0 : Fin 2)).val • (total k K).d (x (1 : Fin 2)).val) =
          coefficient (x (0 : Fin 2)).val • (total k K).d (x (1 : Fin 2)).val := by
      by_cases h : (x (0 : Fin 2)).degree = 0
      · rw [h, Int.negOnePow_zero, Units.val_one, one_smul]
      · rw [coefficient_eq_zero _ h, zero_smul, smul_zero]
    have h₃ : coefficient ((unitComplex k).toDGModule.d (x (0 : Fin 2)).val) = 0 :=
      coefficient_d _
    refine ((groundScale (total k K) (coefficient (x (0 : Fin 2)).val)).map_d _).symm.trans
      (Eq.trans ?_ (congrArg₂ (· + ·) (((one_smul ℤ _).trans
        (congrArg (· • (x (1 : Fin 2)).val) h₃)).trans (zero_smul k _)).symm h₂.symm))
    exact (zero_add _).symm

omit [Algebra k A] in
/-- The number of complexes of modules at some positions of the pair. -/
lemma sum_isRight_withUnit {S T : Finset (Fin 2)} (h : S = T) {n : ℕ}
    (hn : ∑ a ∈ T, ((withUnit (k := k) K).obj a).isRight.toNat = n) :
    ∑ a ∈ S, ((withUnit (k := k) K).obj a).isRight.toNat = n :=
  h ▸ hn

/-- The product, as a map of tuples. -/
noncomputable def toModule : withUnit (k := k) K ⟶ (single k A).obj K :=
  ⟨⟨𝟙 _, FinPtd.fold.{u} 2, fun j => productMap K (fibre_fold_two.{u} j)⟩, fun j =>
    ⟨sum_isRight_withUnit K (fibre_fold_two.{u} j) rfl, fun b x => by
      show algebraMap k A (coefficient (x (0 : Fin 2)).val) •
          (b • (show DirectSum ℤ fun n => K.X n from (x (1 : Fin 2)).val)) =
        b • (algebraMap k A (coefficient (x (0 : Fin 2)).val) •
          (show DirectSum ℤ fun n => K.X n from (x (1 : Fin 2)).val))
      rw [smul_smul, smul_smul, Algebra.commutes]⟩⟩

/-- The projection to the unit complex. -/
noncomputable def toUnit : withUnit (k := k) K ⟶
    ((ofComplexes k A).obj ⟨FinPtd.of 1, fun _ => unitComplex k⟩ : ActionTuple k A) :=
  ⟨⟨𝟙 _, FinPtd.rho.{u} 2 0, fun j => MultilinearMap.proj
      (fun a => ((withUnit (k := k) K).obj a).toDGModule) (0 : Fin 2) _ (fibre_rho_two.{u} 0 j)⟩,
    fun j => ⟨sum_isRight_withUnit K (fibre_rho_two.{u} 0 j) rfl, fun _ _ => rfl⟩⟩

/-- The projection to the complex of modules. -/
noncomputable def toMember : withUnit (k := k) K ⟶ (single k A).obj K :=
  ⟨⟨𝟙 _, FinPtd.rho.{u} 2 1, fun j => MultilinearMap.proj
      (fun a => ((withUnit (k := k) K).obj a).toDGModule) (1 : Fin 2) _ (fibre_rho_two.{u} 1 j)⟩,
    fun j => ⟨sum_isRight_withUnit K (fibre_rho_two.{u} 1 j) rfl, fun _ _ => rfl⟩⟩

/-- The section that puts the generator of the unit complex before an element. -/
noncomputable def fromModule :
    ((single k A).obj K).toModuleTuple ⟶ (withUnit (k := k) K).toModuleTuple where
  algHom := 𝟙 _
  indexHom := fun _ => some (1 : Fin 2)
  maps j := match (show Fin 2 from j) with
    | 0 => MultilinearMap.nullary _ _ (fibre_inclusion_of_ne (by decide))
        ((unitComplex k).gen_mem PUnit.unit) ((unitComplex k).d_gen PUnit.unit)
    | 1 => MultilinearMap.proj _ (0 : Fin 1) _ (fibre_inclusion _)

/-- The section that puts zero after a scalar. -/
noncomputable def fromUnit :
    ((ofComplexes k A).obj ⟨FinPtd.of 1, fun _ => unitComplex k⟩ : ActionTuple k A).toModuleTuple ⟶
      (withUnit (k := k) K).toModuleTuple where
  algHom := 𝟙 _
  indexHom := fun _ => some (0 : Fin 2)
  maps j := match (show Fin 2 from j) with
    | 0 => MultilinearMap.proj _ (0 : Fin 1) _ (fibre_inclusion _)
    | 1 => MultilinearMap.nullary _ _ (fibre_inclusion_of_ne (by decide)) (zero_mem _) (map_zero _)

/-- **The product is universal.** -/
theorem isUniversalMap_toModule : IsUniversalMap (toModule (k := k) K) := by
  refine isUniversalMap_of_section _ (fromModule K) ?_ (Category.id_comp _) fun Z β F hF j x => ?_
  · refine ModuleTuple.Hom.ext (Category.comp_id _) (funext fun a => ?_) fun j x => ?_
    · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
      rfl
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
      exact (comp_maps_of_not_crosses _ _ (not_crosses_of_source (p := 1) _) _ x).trans
        ((congrArg (· • (x (0 : Fin 1)).val) coefficient_gen).trans (one_smul k _))
  rw [comp_maps_of_not_crosses _ _ (not_crosses_of_target (q := 1) _),
    comp_maps_of_not_crosses _ _ (not_crosses_of_source (p := 1) _)]
  by_cases hβ : β (0 : Fin 1) = some j
  · have hS : ∀ a : Fin 2, a ∈ fibre F.indexHom j := fun a =>
      mem_fibre.2 ((congrFun hF a).trans hβ)
    let c : k := coefficient (x (0 : Fin 2)).val
    have hc : c ∈ (groundAlgebra k).obj.deg 0 := by simp [groundDeg]
    let y := DGModule.slot (M := fun a => ((withUnit (k := k) K).obj a).toDGModule) x (0 : Fin 2)
      ((unitComplex k).gen PUnit.unit)
    have h₀ := (F.maps j).map_smul' (hS 0) y c hc
    have h₁ := (F.maps j).map_smul' (hS 1) y c hc
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h₀ h₁
    refine ((F.maps j).toFun_congr_val fun a _ => ?_).trans
      (h₁.trans (h₀.symm.trans ((F.maps j).toFun_congr_val fun a _ => ?_)))
    · revert a
      exact Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩
    · revert a
      exact Fin.forall_fin_two.2 ⟨fun _ => (eq_coefficient_smul_gen _).symm, fun _ => rfl⟩
  · exact (F.maps j).congr' fun a ha =>
      absurd ((congrFun hF a).symm.trans (mem_fibre.1 ha)) hβ

/-- **The projection to the complex of modules is universal.** -/
theorem isUniversalMap_toMember : IsUniversalMap (toMember (k := k) K) := by
  refine isUniversalMap_of_section _ (fromModule K) ?_ (Category.id_comp _) fun Z β F hF j x => ?_
  · refine ModuleTuple.Hom.ext (Category.comp_id _) (funext fun a => ?_) fun j x => ?_
    · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
      rfl
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
      exact comp_maps_of_not_crosses _ _ (not_crosses_of_source (p := 1) _) _ x
  rw [comp_maps_of_not_crosses _ _ (not_crosses_of_target (q := 1) _),
    comp_maps_of_not_crosses _ _ (not_crosses_of_source (p := 1) _)]
  refine (F.maps j).toFun_congr_val fun a ha => ?_
  revert a
  refine Fin.forall_fin_two.2 ⟨fun ha => ?_, fun _ => rfl⟩
  exact absurd ((congrFun hF (0 : Fin 2)).symm.trans (mem_fibre.1 ha)) (by rintro ⟨⟩)

/-- **The projection to the unit complex is universal.** -/
theorem isUniversalMap_toUnit : IsUniversalMap (toUnit (k := k) K) := by
  refine isUniversalMap_of_section _ (fromUnit K) ?_ (Category.id_comp _) fun Z β F hF j x => ?_
  · refine ModuleTuple.Hom.ext (Category.comp_id _) (funext fun a => ?_) fun j x => ?_
    · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
      rfl
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
      exact comp_maps_of_not_crosses _ _ (not_crosses_of_source (p := 1) _) _ x
  rw [comp_maps_of_not_crosses _ _ (not_crosses_of_target (q := 1) _),
    comp_maps_of_not_crosses _ _ (not_crosses_of_source (p := 1) _)]
  refine (F.maps j).toFun_congr_val fun a ha => ?_
  revert a
  refine Fin.forall_fin_two.2 ⟨fun _ => rfl, fun ha => ?_⟩
  exact absurd ((congrFun hF (1 : Fin 2)).symm.trans (mem_fibre.1 ha)) (by rintro ⟨⟩)

end SatakeTheory.ActionTuple
