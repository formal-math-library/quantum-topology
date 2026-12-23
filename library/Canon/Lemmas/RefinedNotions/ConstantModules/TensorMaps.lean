import Canon.Lemmas.DerivedGeometry.DGModule.DegreeCochain
import Canon.Lemmas.RefinedNotions.ConstantModules.Lists

/-!
# Multilinear maps of complexes are maps out of the tensor product

The tensor products of the elements of dg modules over a commutative algebra are a multilinear map
to the tensor product of their complexes, and every multilinear map is one map out of it.

## Main definitions and results

* `RefinedNotions.ConstantModules.pureMap`: the multilinear map of tensor products of elements.
* `RefinedNotions.ConstantModules.existsUnique_comp_pureMap`: its universal property.
-/

universe u

open CategoryTheory MonoidalCategory DirectSum DerivedGeometry ComplementaryLemmas.TensorComplexes
  HomologicalComplex

noncomputable section

namespace RefinedNotions.ConstantModules

attribute [local instance] complexSymmetric DGModule.degreeZeroModule

section Unit

variable {A : Type u} [CommRing A] {V : Type u} [AddCommGroup V] [Module A V]

variable (A) in
/-- The term of degree zero of the unit complex is the ring. -/
abbrev unitIso : (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)).X (-0) ≅ ModuleCat.of A A :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} A))

/-- The elements of the unit complex are the multiples of the unit. -/
theorem exists_smul_one (x : Elements (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ))) :
    ∃ r : A, x = r • one A := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, (zero_smul A _).symm⟩
  | add x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, (add_smul r s _).symm⟩
  | of n y =>
    by_cases hn : n = 0
    · subst hn
      let r : A := (unitIso A).hom y
      refine ⟨r, (congrArg (elem _ 0) ?_).trans (map_smul (elem _ 0) r ((unitIso A).inv (1 : A)))⟩
      refine ((unitIso A).toLinearEquiv.symm_apply_apply y).symm.trans ?_
      refine Eq.trans ?_ ((unitIso A).toLinearEquiv.symm.map_smul r (1 : A))
      exact congrArg (unitIso A).toLinearEquiv.symm (mul_one r).symm
    · have : Subsingleton ((𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)).X (-n)) :=
        ModuleCat.subsingleton_of_isZero
          (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} A)) (-n) (by omega))
      exact ⟨0, by rw [zero_smul, Subsingleton.elim y 0, map_zero]⟩

/-- A linear map out of the unit complex has any given value at the unit. -/
theorem exists_apply_one (v : V) :
    ∃ h : Elements (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)) →ₗ[A] V, h (one A) = v := by
  refine ⟨(LinearMap.toSpanSingleton A V v).comp ((unitIso A).hom.hom.comp
    (DirectSum.component A ℤ _ 0)), ?_⟩
  refine (congrArg (fun y => LinearMap.toSpanSingleton A V v ((unitIso A).hom y))
    (DirectSum.component.lof_self A
      (M := fun n : ℤ => (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)).X (-n)) 0
        ((unitIso A).inv (1 : A)))).trans ?_
  refine (congrArg (LinearMap.toSpanSingleton A V v)
    ((unitIso A).toLinearEquiv.apply_symm_apply (1 : A))).trans ?_
  exact one_smul A v

/-- Linear maps out of the unit complex agree when they do at the unit. -/
theorem hom_ext_one {h h' : Elements (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)) →ₗ[A] V}
    (H : h (one A) = h' (one A)) : h = h' :=
  LinearMap.ext fun x => by
    obtain ⟨r, rfl⟩ := exists_smul_one x
    rw [map_smul, map_smul, H]

end Unit

section Universal

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- The elements of a dg module, as elements of its complex. -/
abbrev toElements (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj) :
    M ⟶ DGModule.ofComplex k (DGModule.degreeCochain M) :=
  DGModule.toOfComplex (𝟙 (DGModule.degreeCochain M))

theorem toElements_apply (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj) (u : M.Homog) :
    (toElements M).toLinearMap u.val = elem (DGModule.degreeCochain M) u.degree
      (DGModule.cochainMk M (-u.degree) u.val (by rw [neg_neg]; exact u.mem)) :=
  DGModule.toOfComplexAddHom_apply (𝟙 (DGModule.degreeCochain M)) (n := u.degree) rfl _

/-- An element of one degree of the complex of a dg module, as an element of the module. -/
def homogOf (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj) {n : ℤ}
    (y : (DGModule.degreeCochain M).X (-n)) : M.Homog :=
  ⟨n, DGModule.cochainVal M y, by simpa using DGModule.cochainVal_mem M y⟩

theorem toElements_homogOf (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj) {n : ℤ}
    (y : (DGModule.degreeCochain M).X (-n)) :
    (toElements M).toLinearMap (homogOf M y).val = elem (DGModule.degreeCochain M) n y :=
  toElements_apply M (homogOf M y)

variable {P : ObjectProperty (CochainComplex (ModuleCat.{u} A) ℤ)} [P.IsMonoidal] {p : ℕ}
  {M : Fin p → DGModule (CommDGAlgCat.ofAlgebra k A).obj}
  (hM : ∀ a, P (DGModule.degreeCochain (M a)))

/-- The tensor product of the complexes at the positions of a list. -/
abbrev tensorAt (l : List (Fin p)) : P.FullSubcategory :=
  listTensor (fun a => (⟨DGModule.degreeCochain (M a), hM a⟩ : P.FullSubcategory)) l

/-- The tensor product of the members of a tuple at the positions of a list. -/
abbrev pureAt (x : ∀ a, (M a).Homog) (l : List (Fin p)) : Elements (tensorAt hM l).obj :=
  pureTensor (fun a => (⟨DGModule.degreeCochain (M a), hM a⟩ : P.FullSubcategory))
    (fun a => (toElements (M a)).toLinearMap (x a).val) l

variable {hM} {V : Type u} [AddCommGroup V] [Module A V]

/-- The tensor product depends only on the members at the positions of the list. -/
theorem pureAt_congr {x y : ∀ a, (M a).Homog} {l : List (Fin p)} (h : ∀ a ∈ l, x a = y a) :
    pureAt hM x l = pureAt hM y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg₂ (fun u v => pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj
      ((toElements (M i)).toLinearMap (DGModule.Homog.val u)) v) (h i (List.mem_cons_self ..))
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The tensor product with a new first member. -/
theorem pureAt_cons_slot {i : Fin p} {l : List (Fin p)} (hi : i ∉ l) (x : ∀ a, (M a).Homog)
    (u : (M i).Homog) :
    pureAt hM (DGModule.slot x i u) (i :: l) =
      pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj
        ((toElements (M i)).toLinearMap u.val) (pureAt hM x l) :=
  congrArg₂ (fun u v => pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj
      ((toElements (M i)).toLinearMap (DGModule.Homog.val u)) v) (Function.update_self i u x)
    (pureAt_congr fun a ha => Function.update_of_ne (fun h : a = i => hi (h ▸ ha)) u x)

/-- Linear maps out of a tensor product agree when they do on the tensor products of elements. -/
theorem hom_ext_pureAt {l : List (Fin p)} (hl : l.Nodup)
    {h h' : Elements (tensorAt hM l).obj →ₗ[A] V}
    (H : ∀ x : ∀ a, (M a).Homog, h (pureAt hM x l) = h' (pureAt hM x l)) : h = h' := by
  induction l with
  | nil => exact hom_ext_one (H fun a => ⟨0, 0, zero_mem _⟩)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    have hb := (bijective_lift_pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj).2
    refine LinearMap.ext fun z => ?_
    obtain ⟨t, rfl⟩ := hb z
    refine LinearMap.congr_fun (f := h ∘ₗ TensorProduct.lift (pair _ _))
      (g := h' ∘ₗ TensorProduct.lift (pair _ _)) (TensorProduct.ext (DirectSum.linearMap_ext A
        fun n => LinearMap.ext fun y => ih hl fun x => ?_)) t
    have e := H (DGModule.slot x i (homogOf (M i) y))
    rw [pureAt_cons_slot hi, toElements_homogOf] at e
    exact e

/-- **A multilinear map is one map out of the tensor product.** -/
theorem exists_apply_pureAt {l : List (Fin p)} (hl : l.Nodup) (f : (∀ a, (M a).Homog) → V)
    (hcongr : ∀ {x y : ∀ a, (M a).Homog}, (∀ a ∈ l, x a = y a) → f x = f y)
    (hadd : ∀ {a : Fin p}, a ∈ l → ∀ (x : ∀ b, (M b).Homog) {n : ℤ} (u v : (M a).carrier)
      (hu : u ∈ (M a).deg n) (hv : v ∈ (M a).deg n),
        f (DGModule.slot x a ⟨n, u + v, add_mem hu hv⟩) =
          f (DGModule.slot x a ⟨n, u, hu⟩) + f (DGModule.slot x a ⟨n, v, hv⟩))
    (hsmul : ∀ {a : Fin p}, a ∈ l → ∀ (x : ∀ b, (M b).Homog) (r : A) {n : ℤ} (u : (M a).carrier)
      (hu : u ∈ (M a).deg n) (hru : r • u ∈ (M a).deg n),
        f (DGModule.slot x a ⟨n, r • u, hru⟩) = r • f (DGModule.slot x a ⟨n, u, hu⟩)) :
    ∃ h : Elements (tensorAt hM l).obj →ₗ[A] V, ∀ x, h (pureAt hM x l) = f x := by
  induction l generalizing f with
  | nil =>
    obtain ⟨h, hh⟩ := exists_apply_one (A := A) (f fun a => ⟨0, 0, zero_mem _⟩)
    exact ⟨h, fun x => hh.trans (hcongr fun a ha => (List.not_mem_nil ha).elim)⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    have hne : ∀ {a}, a ∈ l → a ≠ i := fun ha h => hi (h ▸ ha)
    have hu : ∀ u : (M i).Homog, ∃ h : Elements (tensorAt hM l).obj →ₗ[A] V,
        ∀ x, h (pureAt hM x l) = f (DGModule.slot x i u) := fun u => by
      refine ih hl (fun x => f (DGModule.slot x i u)) (fun {x y} h => hcongr fun a ha => ?_)
        (fun {a} ha x n v w hv hw => ?_) fun {a} ha x r n v hv hrv => ?_
      · obtain rfl | ha := List.mem_cons.1 ha
        · simp
        · simp [hne ha, h a ha]
      · have e := hadd (List.mem_cons_of_mem i ha) (DGModule.slot x i u) v w hv hw
        simpa only [DGModule.slot, Function.update_comm (hne ha)] using e
      · have e := hsmul (List.mem_cons_of_mem i ha) (DGModule.slot x i u) r v hv hrv
        simpa only [DGModule.slot, Function.update_comm (hne ha)] using e
    choose g hg using hu
    have hi' : i ∈ i :: l := List.mem_cons_self ..
    let B : Elements (DGModule.degreeCochain (M i)) →ₗ[A] Elements (tensorAt hM l).obj →ₗ[A] V :=
      DirectSum.toModule A ℤ _ fun n =>
        { toFun := fun y => g (homogOf (M i) y)
          map_add' := fun y z => hom_ext_pureAt hl fun x => by
            rw [LinearMap.add_apply, hg, hg, hg]
            exact hadd hi' x _ _ (homogOf (M i) y).mem (homogOf (M i) z).mem
          map_smul' := fun r y => hom_ext_pureAt hl fun x => by
            rw [RingHom.id_apply, LinearMap.smul_apply, hg, hg]
            exact hsmul hi' x r _ (homogOf (M i) y).mem (homogOf (M i) (r • y)).mem }
    have hB : ∀ (n : ℤ) (y : (DGModule.degreeCochain (M i)).X (-n)),
        B (elem (DGModule.degreeCochain (M i)) n y) = g (homogOf (M i) y) := fun n y =>
      DirectSum.toModule_lof (R := A) (M := fun n => (DGModule.degreeCochain (M i)).X (-n)) n y
    let e := LinearEquiv.ofBijective _
      (bijective_lift_pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj)
    refine ⟨TensorProduct.lift B ∘ₗ e.symm.toLinearMap, fun x => ?_⟩
    have he : e.symm (pureAt hM x (i :: l)) =
        (toElements (M i)).toLinearMap (x i).val ⊗ₜ pureAt hM x l :=
      e.symm_apply_eq.2 (TensorProduct.lift.tmul _ _).symm
    refine (congrArg (TensorProduct.lift B) he).trans ((TensorProduct.lift.tmul _ _).trans ?_)
    refine (congrArg (fun u => B u (pureAt hM x l)) (toElements_apply (M i) (x i))).trans ?_
    rw [hB]
    refine (hg (x i) x).trans (congrArg f ?_)
    exact Function.update_eq_self i x

variable (hM) in
/-- A tensor product of elements is linear in each member. -/
theorem exists_pureAt_slot {l : List (Fin p)} (hl : l.Nodup) {a : Fin p} (ha : a ∈ l)
    (x : ∀ b, (M b).Homog) : ∃ T : (M a).carrier →ₗ[A] Elements (tensorAt hM l).obj,
      ∀ u : (M a).Homog, pureAt hM (DGModule.slot x a u) l = T u.val := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    obtain rfl | ha := List.mem_cons.1 ha
    · exact ⟨(pair (DGModule.degreeCochain (M a)) (tensorAt hM l).obj).flip (pureAt hM x l) ∘ₗ
        (toElements (M a)).toLinearMap, fun u => pureAt_cons_slot hi x u⟩
    · obtain ⟨T, hT⟩ := ih hl ha
      refine ⟨pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj
        ((toElements (M i)).toLinearMap (x i).val) ∘ₗ T, fun u => ?_⟩
      refine (congrArg₂ (fun v w => pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj
        ((toElements (M i)).toLinearMap (DGModule.Homog.val v)) w) ?_ (hT u))
      exact Function.update_of_ne (fun h : i = a => hi (h ▸ ha)) u x

/-- The differential of a tensor product of elements. -/
theorem sumDifferential_pureAt {l : List (Fin p)} (hl : l.Pairwise (· < ·))
    (x : ∀ b, (M b).Homog) :
    DGModule.sumDifferential (tensorAt hM l).obj (pureAt hM x l) = ∑ a ∈ l.toFinset,
      ((Koszul.before l.toFinset a fun b => (x b).degree).negOnePow : ℤ) •
        pureAt hM (DGModule.slot x a (x a).boundary) l := by
  induction l with
  | nil =>
    refine (DGModule.sumDifferential_of (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)) 0 _).trans ?_
    exact map_zero (DirectSum.of _ _)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hl
    have hil : i ∉ l.toFinset := fun h => lt_irrefl i (hi i (List.mem_toFinset.1 h))
    let y := DGModule.cochainMk (M i) (-(x i).degree) (x i).val (by rw [neg_neg]; exact (x i).mem)
    have hy : (toElements (M i)).toLinearMap (x i).val =
        elem (DGModule.degreeCochain (M i)) (x i).degree y := toElements_apply (M i) (x i)
    refine (congrArg (fun u => DGModule.sumDifferential (tensorAt hM (i :: l)).obj
      (pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj u (pureAt hM x l))) hy).trans ?_
    refine (sumDifferential_pair (x i).degree y (pureAt hM x l)).trans ?_
    rw [← hy, List.toFinset_cons, Finset.sum_insert hil]
    refine congrArg₂ (· + ·) ?_ ?_
    · have h₀ : Koszul.before (insert i l.toFinset) i (fun b => (x b).degree) = 0 :=
        Finset.sum_eq_zero fun b hb => if_neg (by
          obtain rfl | hb := Finset.mem_insert.1 hb
          exacts [lt_irrefl b, (hi b (List.mem_toFinset.1 hb)).not_gt])
      rw [h₀, Int.negOnePow_zero, Units.val_one, one_smul,
        pureAt_cons_slot fun h => hil (List.mem_toFinset.2 h)]
      exact congrArg (fun u => pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj u
        (pureAt hM x l)) ((toElements (M i)).map_d (x i).val).symm
    · rw [ih hl, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hia := hi a (List.mem_toFinset.1 ha)
      rw [map_zsmul, Koszul.sign_smul_smul]
      refine congrArg₂ (fun (m : ℤ) u => (m.negOnePow : ℤ) • u) ?_ ?_
      · rw [Koszul.before, Koszul.before, Finset.sum_insert hil, if_pos hia]
      · exact congrArg (fun u => pair (DGModule.degreeCochain (M i)) (tensorAt hM l).obj
          ((toElements (M i)).toLinearMap (DGModule.Homog.val u))
            (pureAt hM (DGModule.slot x a (x a).boundary) l))
          (Function.update_of_ne hia.ne (x a).boundary x).symm

variable {S : Finset (Fin p)} {l : List (Fin p)} (hl : l.Pairwise (· < ·))
  (hS : ∀ a, a ∈ S ↔ a ∈ l)

include hl hS in
/-- The degree of a tensor product of elements. -/
theorem exists_elem_pureAt (x : ∀ a, (M a).Homog) :
    ∃ y, elem (tensorAt hM l).obj (∑ a ∈ S, (x a).degree) y = pureAt hM x l := by
  obtain rfl : S = l.toFinset := Finset.ext fun a => (hS a).trans List.mem_toFinset.symm
  rw [List.sum_toFinset _ hl.nodup]
  exact exists_elem_pureTensor
    (K := fun a => (⟨DGModule.degreeCochain (M a), hM a⟩ : P.FullSubcategory)) l
    fun a _ => ⟨_, (toElements_apply (M a) (x a)).symm⟩

variable (hM) in
/-- The tensor products of elements are a multilinear map. -/
def pureMap : MultilinearMap (𝟙 _) M S (DGModule.ofComplex k (tensorAt hM l).obj) where
  toFun x := pureAt hM x l
  mem' x := exists_elem_pureAt hl hS x
  congr' h := pureAt_congr fun a ha => h a ((hS a).2 ha)
  map_add' {a} ha x n u v hu hv := by
    obtain ⟨T, hT⟩ := exists_pureAt_slot hM hl.nodup ((hS a).1 ha) x
    exact (hT _).trans ((map_add T u v).trans
      (congrArg₂ (· + ·) (hT ⟨n, u, hu⟩) (hT ⟨n, v, hv⟩)).symm)
  map_smul' {a} ha x e r hr := by
    obtain ⟨T, hT⟩ := exists_pureAt_slot hM hl.nodup ((hS a).1 ha) x
    have hx : pureAt hM x l = T (x a).val :=
      (congrArg (pureAt hM · l) (Function.update_eq_self a x).symm).trans (hT (x a))
    refine (hT _).trans ((T.map_smul (show A from r) (x a).val).trans ?_)
    rw [← hx]
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      rfl
    · obtain rfl : r = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg he hr
      refine (zero_smul A (pureAt hM x l)).trans (Eq.symm ?_)
      refine (congrArg _ ?_).trans (smul_zero _)
      exact zero_smul A (pureAt hM x l)
  d_apply' x := by
    obtain rfl : S = l.toFinset := Finset.ext fun a => (hS a).trans List.mem_toFinset.symm
    exact sumDifferential_pureAt hl x

include hl hS in
/-- A linear map that is a multilinear map of degree zero on tensor products of elements has degree
zero. -/
theorem apply_mem_of_pureAt {N : DGModule (CommDGAlgCat.ofAlgebra k A).obj}
    (h : Elements (tensorAt hM l).obj →ₗ[A] N.carrier)
    (hh : ∀ x : ∀ a, (M a).Homog, h (pureAt hM x l) ∈ N.deg (∑ a ∈ S, (x a).degree)) (n : ℤ)
    (y : (tensorAt hM l).obj.X (-n)) : h (elem _ n y) ∈ N.deg n := by
  let π : Elements (tensorAt hM l).obj →ₗ[A] Elements (tensorAt hM l).obj :=
    elem _ n ∘ₗ DirectSum.component A ℤ _ n
  have hπ : (DGModule.degreePiece N n).mkQ ∘ₗ h ∘ₗ π = 0 :=
    hom_ext_pureAt hl.nodup fun x => by
      obtain ⟨z, hz⟩ := exists_elem_pureAt (hM := hM) hl hS x
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [LinearMap.comp_apply, ← hz]
      obtain rfl | hn := eq_or_ne (∑ a ∈ S, (x a).degree) n
      · refine (congrArg (fun u => h (elem _ _ u) ∈ N.deg _) (DirectSum.component.lof_self A
          (M := fun n : ℤ => (tensorAt hM l).obj.X (-n)) _ z)).mpr ?_
        exact (congrArg (fun u => h u ∈ N.deg _) hz).mpr (hh x)
      · refine (congrArg (fun u => h (elem _ n u) ∈ N.deg n) ((DirectSum.component.of A
          (M := fun n : ℤ => (tensorAt hM l).obj.X (-n)) _ _ z).trans (dif_neg hn))).mpr ?_
        rw [map_zero, map_zero]
        exact zero_mem _
  have e : h (π (elem _ n y)) ∈ DGModule.degreePiece N n :=
    (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hπ (elem _ n y))
  refine (congrArg (fun z => h (elem _ n z) ∈ N.deg n) ?_).mp e
  exact DirectSum.component.lof_self A (M := fun n : ℤ => (tensorAt hM l).obj.X (-n)) n y

/-- **A multilinear map is one map out of the tensor product.** -/
theorem existsUnique_comp_pureMap {N : DGModule (CommDGAlgCat.ofAlgebra k A).obj}
    (f : MultilinearMap (𝟙 _) M S N) :
    ∃! h : DGModule.ofComplex k (tensorAt hM l).obj ⟶ N,
      ∀ x, h.toLinearMap ((pureMap hM hl hS).toFun x) = f.toFun x := by
  obtain ⟨h, hh⟩ := exists_apply_pureAt (hM := hM) hl.nodup f.toFun
    (fun e => f.congr' fun a ha => e a ((hS a).1 ha))
    (fun {a} ha x n u v hu hv => f.map_add' ((hS a).2 ha) x u v hu hv)
    fun {a} ha x r n u hu hru => by
      have e := f.map_smul' ((hS a).2 ha) (DGModule.slot x a ⟨n, u, hu⟩) r
        (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) r)
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at e
      refine Eq.trans (congrArg f.toFun ?_) e
      refine Eq.trans (congrArg (DGModule.slot x a) ?_) (Function.update_idem _ _ x).symm
      refine DGModule.Homog.ext ?_ ?_
      · rw [DGModule.Homog.smul_degree, DGModule.slot, Function.update_self, zero_add]
      · rw [DGModule.Homog.smul_val, DGModule.slot, Function.update_self]
  have hd : ∀ z, h (DGModule.sumDifferential _ z) = N.d (h z) := by
    let dN : N.carrier →ₗ[A] N.carrier :=
      { N.d with map_smul' := DGModule.d_smul_degreeZero N }
    refine fun z => LinearMap.congr_fun (f := h ∘ₗ DGModule.sumDifferential _) (g := dN ∘ₗ h)
      (hom_ext_pureAt hl.nodup fun x => ?_) z
    have e : DGModule.sumDifferential _ (pureAt hM x l) = ∑ a ∈ S,
        ((Koszul.before S a fun b => (x b).degree).negOnePow : ℤ) •
          pureAt hM (DGModule.slot x a (x a).boundary) l := (pureMap hM hl hS).d_apply' x
    refine (congrArg h e).trans ?_
    refine Eq.trans ?_ ((f.d_apply' x).symm.trans (congrArg N.d (hh x).symm))
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (map_zsmul h _ _).trans (congrArg _ (hh _))
  refine ⟨⟨h, fun {n z} hz => ?_, hd⟩, hh, fun g hg => DGModule.hom_ext fun z =>
    LinearMap.congr_fun (hom_ext_pureAt hl.nodup (h := g.toLinearMap) (h' := h) fun x =>
      (hg x).trans (hh x).symm) z⟩
  obtain ⟨y, rfl⟩ := hz
  exact apply_mem_of_pureAt hl hS h (fun x => (congrArg (· ∈ N.deg _) (hh x)).mpr (f.mem' x)) n y

end Universal

end RefinedNotions.ConstantModules
