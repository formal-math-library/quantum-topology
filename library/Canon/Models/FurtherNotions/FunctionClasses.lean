/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.StableHomotopy.ExtendedSupercohomology
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlusSpectrum
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.IntegerShift
import Canon.Lemmas.StableHomotopy.Sphere
import Canon.Models.FurtherNotions.FunctionSpectrum

/-!
# Maps out of the suspension spectrum of a compact space

Let `K` be a compact Euclidean neighbourhood retract. In the homotopy category of spectra the maps
`Σ^∞₊ K → X` are the elements of `π₀ (X^K)`, where `X^K` is the spectrum of maps from `K` to `X`: a
cube of maps from `K` to the `m`-th space of `X` gives the maps `S^n ∧ K₊ → X_n` for `n ≥ m`.

## Main definitions

* `Supplements.FunctionClasses.addEquiv`: the isomorphism `[Σ^∞₊ K, X] ≃+ π₀ (X^K)`.

## Main results

* `Supplements.FunctionClasses.nonempty_addEquiv_representedCohomology`: the cohomology of `K`
  with coefficients in `E` consists of the homotopy groups of `E^K`.
-/

open CategoryTheory Opposite SequentialSpectrum FurtherNotions FurtherTheory Topology
open ExtendedSupercohomology
open scoped unitInterval

noncomputable section

namespace Supplements

namespace FunctionClasses

variable {K : Type} [TopologicalSpace K] {X Y : SequentialSpectrum.{0}}

section Desc

variable [LocallyCompactSpace K] {T : Type} [TopologicalSpace T] {y : T} {n : ℕ}

/-- The map `S^n ∧ K₊ → T` that a cube of maps `K → T` gives. -/
def desc (γ : GenLoop (Fin n) C(K, T) (.const K y)) :
    C(SmashSphere n (K ⊕ PUnit.{1}) (.inr .unit), T) where
  toFun := Quotient.lift (fun p => Sum.elim (fun x => γ p.1 x) (fun _ => y) p.2) (by
    have h : ∀ p ∈ smashSphereCollapsed n (K ⊕ PUnit.{1}) (.inr .unit),
        Sum.elim (fun x => γ p.1 x) (fun _ => y) p.2 = y := by
      rintro ⟨u, x | x⟩ (hu | hx)
      · exact congrArg (fun f : C(K, T) => f x) (γ.2 u hu)
      · cases hx
      · rfl
      · rfl
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact (h p hp).trans (h q hq).symm)
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    refine (Homeomorph.prodSumDistrib (X := Fin n → I) (Y := K)
      (Z := PUnit.{1})).symm.comp_continuous_iff'.1 (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · exact (ContinuousMap.uncurry γ.1).continuous
    · exact continuous_const

end Desc

/-- The cubes `u ↦ (x ↦ [u, x])` of maps from `K` to the spaces of `Σ^∞₊ K`. -/
def unitLoop (n : ℕ) : GenLoop (Fin n) ((functionSpectrum (plusSpectrum K) K).space n)
    ((functionSpectrum (plusSpectrum K) K).base n) :=
  ⟨(⟨fun p : (Fin n → I) × K => (SmashSphere.mk p.1 (.inl p.2) :
      SmashSphere n (K ⊕ PUnit.{1}) (.inr .unit)), continuous_quotient_mk'.comp
        (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩ : C((Fin n → I) × K, _)).curry,
    fun _ hu => ContinuousMap.ext fun _ => SmashSphere.mk_eq_base_iff.2 (Or.inl hu)⟩

theorem suspendLoop_unitLoop (n : ℕ) :
    (functionSpectrum (plusSpectrum K) K).suspendLoop n n (unitLoop n) = unitLoop (n + 1) :=
  GenLoop.ext _ _ fun y => ContinuousMap.ext fun x => congrArg (fun v : Fin (n + 1) → I =>
    (SmashSphere.mk v (.inl x) : SmashSphere (n + 1) (K ⊕ PUnit.{1}) (.inr .unit)))
      (Fin.cons_self_tail y)

theorem iterSuspendLoop_unitLoop {m n : ℕ} (h : m ≤ n) :
    (functionSpectrum (plusSpectrum K) K).iterSuspendLoop m (unitLoop m) n = unitLoop n := by
  induction n, h using Nat.le_induction with
  | base => exact iterSuspendLoop_self _ _
  | succ n h ih => rw [iterSuspendLoop_succ _ _ h, ih, suspendLoop_unitLoop]

section Classify

variable [LocallyCompactSpace K] (m : ℕ)
  (γ : GenLoop (Fin m) ((functionSpectrum X K).space m) ((functionSpectrum X K).base m))

/-- The map from the truncation of `Σ^∞₊ K` to `X` that a cube of maps from `K` to the `m`-th space
of `X` gives. -/
def loopHom : (plusSpectrum K).truncation m ⟶ X where
  app n := (desc ((functionSpectrum X K).iterSuspendLoop m γ n)).comp
    ⟨Subtype.val, continuous_subtype_val⟩
  app_base n := rfl
  app_structMap n t x := by
    obtain ⟨x, hx | rfl⟩ := x
    · obtain ⟨u, z | z, rfl⟩ := SmashSphere.exists_mk_eq x
      · exact congrArg (fun δ : GenLoop (Fin (n + 1)) _ _ => (δ (Fin.cons t u) : C(K, _)) z)
          ((functionSpectrum X K).iterSuspendLoop_succ γ hx)
      · exact (X.structMap_base n t).symm
    · exact (X.structMap_base n t).symm

/-- The map given by the suspension of a cube is the restriction of that of the cube. -/
theorem truncationMap_loopHom : (plusSpectrum K).truncationMap m ≫ loopHom m γ =
    loopHom (m + 1) ((functionSpectrum X K).suspendLoop m m γ) := hom_ext fun n x => by
  obtain ⟨x, hx | rfl⟩ := x
  · obtain ⟨u, z | z, rfl⟩ := SmashSphere.exists_mk_eq x
    · exact congrArg (fun δ : GenLoop (Fin n) _ _ => (δ u : C(K, _)) z)
        ((functionSpectrum X K).iterSuspendLoop_suspendLoop γ hx).symm
    · rfl
  · rfl

/-- The map given by a cube is natural in the spectrum. -/
theorem loopHom_comp (f : X ⟶ Y) :
    loopHom m γ ≫ f = loopHom m ((functionMap f K).mapLoop m γ) := hom_ext fun n x => by
  obtain ⟨x, hx⟩ := x
  obtain ⟨u, z | z, rfl⟩ := SmashSphere.exists_mk_eq x
  · exact congrArg (fun δ : GenLoop (Fin n) _ _ => (δ u : C(K, _)) z)
      ((functionMap f K).mapLoop_iterSuspendLoop γ n)
  · exact f.app_base n

/-- The unit cube gives the inclusion of the truncation. -/
theorem loopHom_unitLoop : loopHom m (unitLoop m) = (plusSpectrum K).truncationι m :=
  hom_ext fun n x => by
    obtain ⟨x, hx | rfl⟩ := x
    · obtain ⟨u, z | z, rfl⟩ := SmashSphere.exists_mk_eq x
      · exact congrArg (fun δ : GenLoop (Fin n) _ _ => (δ u : C(K, _)) z)
          (iterSuspendLoop_unitLoop hx)
      · exact (SmashSphere.mk_eq_base_iff.2 (Or.inr rfl)).symm
    · rfl

omit [LocallyCompactSpace K] in
variable (K) in
/-- The unit cube in the truncation. -/
def truncationLoop : GenLoop (Fin m) ((functionSpectrum ((plusSpectrum K).truncation m) K).space m)
    ((functionSpectrum ((plusSpectrum K).truncation m) K).base m) :=
  ⟨((⟨fun x => ⟨x, Or.inl le_rfl⟩, continuous_id.subtype_mk _⟩ :
      C((plusSpectrum K).space m, ((plusSpectrum K).truncation m).space m)).comp
        (ContinuousMap.uncurry (unitLoop m).1)).curry, fun u hu => ContinuousMap.ext fun x =>
    Subtype.ext (congrArg (fun f : C(K, _) => f x) ((unitLoop m).2 u hu))⟩

/-- The map given by a cube takes the unit cube to it. -/
theorem mapLoop_truncationLoop :
    (functionMap (loopHom m γ) K).mapLoop m (truncationLoop K m) = γ :=
  GenLoop.ext _ _ fun u => ContinuousMap.ext fun x =>
    congrArg (fun δ : GenLoop (Fin m) _ _ => (δ u : C(K, _)) x)
      ((functionSpectrum X K).iterSuspendLoop_self γ)

/-- The map `Σ^∞₊ K → X` of the homotopy category that a cube of maps from `K` to the `m`-th space
of `X` gives. -/
def classify : toHomotopyCategory.obj (plusSpectrum K) ⟶ toHomotopyCategory.obj X :=
  ((plusSpectrum K).truncationIso m).inv ≫ toHomotopyCategory.map (loopHom m γ)

theorem classify_suspendLoop :
    classify (m + 1) ((functionSpectrum X K).suspendLoop m m γ) = classify m γ := by
  rw [classify, classify, ← truncationMap_loopHom, Functor.map_comp, ← Category.assoc,
    truncationIso_inv_map_truncationMap]

theorem classify_comp (f : X ⟶ Y) : classify m γ ≫ toHomotopyCategory.map f =
    classify m ((functionMap f K).mapLoop m γ) := by
  rw [classify, classify, Category.assoc, ← Functor.map_comp, loopHom_comp]

theorem classify_unitLoop : classify m (unitLoop (K := K) m) = 𝟙 _ := by
  rw [classify, loopHom_unitLoop, ← truncationIso_hom, Iso.inv_hom_id]

/-- Homotopic cubes give the same map. -/
theorem classify_eq_of_homotopic {γ γ' : GenLoop (Fin m) ((functionSpectrum X K).space m)
    ((functionSpectrum X K).base m)} (h : GenLoop.Homotopic γ γ') :
    classify m γ = classify m γ' := by
  obtain ⟨H⟩ := h
  let h : C(((Fin m → I) × K) × I, X.space m) :=
    (ContinuousMap.uncurry (show C(I × (Fin m → I), C(K, X.space m)) from H.toContinuousMap)).comp
      ⟨fun p => ((p.2, p.1.1), p.1.2), by fun_prop⟩
  let Γ : GenLoop (Fin m) ((functionSpectrum X.pathSpectrum K).space m)
      ((functionSpectrum X.pathSpectrum K).base m) :=
    ⟨h.curry.curry, fun u hu => ContinuousMap.ext fun x => ContinuousMap.ext fun t =>
      congrArg (fun f : C(K, X.space m) => f x) ((H.eq_fst t hu).trans (γ.2 u hu))⟩
  have h0 : (functionMap (X.pathEval 0) K).mapLoop m Γ = γ := GenLoop.ext _ _ fun u =>
    H.apply_zero u
  have h1 : (functionMap (X.pathEval 1) K).mapLoop m Γ = γ' := GenLoop.ext _ _ fun u =>
    H.apply_one u
  rw [← h0, ← h1, ← classify_comp m Γ, ← classify_comp m Γ,
    X.map_pathEval_eq toHomotopyCategory weakEquivalences.Q_inverts 0 1]

end Classify

section Bijective

variable (K) in
/-- The functor `X ↦ X^K`. -/
def functor : SequentialSpectrum.{0} ⥤ SequentialSpectrum.{0} where
  obj X := functionSpectrum X K
  map f := functionMap f K

variable [CompactSpace K] (hK : IsEuclideanNeighborhoodRetract K)

/-- The functor `X ↦ π₀ (X^K)` on the homotopy category of spectra. -/
def classes : HomotopyCategory.{0} ⥤ CommGrpCat.{0} :=
  Localization.Construction.lift (functor K ⋙ homotopyGroupCommGrp 0) fun _ _ f hf =>
    (ConcreteCategory.isIso_iff_bijective ((functor K ⋙ homotopyGroupCommGrp 0).map f)).2
      (weakEquivalences_functionMap hf hK 0)

variable (K) in
/-- The class of the unit cubes. -/
def unit : (functionSpectrum (plusSpectrum K) K).homotopyGroup 0 :=
  (functionSpectrum (plusSpectrum K) K).homotopyGroupOf 0 0 (Quotient.mk _ (unitLoop 2))

omit [CompactSpace K] in
theorem homotopyGroupOf_unitLoop (j : ℕ) : (functionSpectrum (plusSpectrum K) K).homotopyGroupOf 0 j
    (Quotient.mk _ (unitLoop (2 + j))) = unit K := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine Eq.trans ?_ ((homotopyGroupOf_suspension 0 j (Quotient.mk _ (unitLoop (2 + j)))).trans ih)
    exact congrArg (fun γ => (functionSpectrum (plusSpectrum K) K).homotopyGroupOf 0 (j + 1)
      (Quotient.mk _ γ)) (suspendLoop_unitLoop (2 + j)).symm

variable [LocallyCompactSpace K]

/-- The map given by a cube takes the class of the unit cubes to that of the cube. -/
theorem classes_map_classify (j : ℕ) (γ : GenLoop (Fin (2 + j))
    ((functionSpectrum X K).space (2 + j)) ((functionSpectrum X K).base (2 + j))) :
    (classes hK ⋙ forget CommGrpCat).map (classify (2 + j) γ) (unit K) =
      (functionSpectrum X K).homotopyGroupOf 0 j (Quotient.mk _ γ) := by
  let ι : (functionSpectrum ((plusSpectrum K).truncation (2 + j)) K).homotopyGroup 0 :=
    homotopyGroupOf _ 0 j (Quotient.mk _ (truncationLoop K (2 + j)))
  have h₁ : (classes hK ⋙ forget CommGrpCat).map ((plusSpectrum K).truncationIso (2 + j)).hom ι =
      unit K := homotopyGroupOf_unitLoop j
  have h₂ : (classes hK ⋙ forget CommGrpCat).map (toHomotopyCategory.map (loopHom (2 + j) γ)) ι =
      (functionSpectrum X K).homotopyGroupOf 0 j (Quotient.mk _ γ) :=
    congrArg (fun γ => (functionSpectrum X K).homotopyGroupOf 0 j (Quotient.mk _ γ))
      (mapLoop_truncationLoop (2 + j) γ)
  rw [← h₁, ← h₂]
  exact Functor.map_inv_comp_apply_map_hom (classes hK ⋙ forget CommGrpCat)
    ((plusSpectrum K).truncationIso (2 + j)) (toHomotopyCategory.map (loopHom (2 + j) γ)) ι

variable (X) in
/-- The map `Σ^∞₊ K → X` that an element of `π₀ (X^K)` gives. -/
def classifyMap (x : (functionSpectrum X K).homotopyGroup 0) :
    toHomotopyCategory.obj (plusSpectrum K) ⟶ toHomotopyCategory.obj X :=
  DirectLimit.lift ((functionSpectrum X K).bonding 0 2) (fun j => Quotient.lift
    (fun γ : GenLoop (Fin (2 + j)) ((functionSpectrum X K).space (2 + j))
      ((functionSpectrum X K).base (2 + j)) => classify (2 + j) γ)
    fun _ _ h => classify_eq_of_homotopic _ h) (fun i j h x => by
      induction j, h using Nat.le_induction with
      | base => rw [bonding_self]
      | succ j h ih =>
        rw [bonding_succ _ 0 2 h, ih]
        generalize (functionSpectrum X K).bonding 0 2 i j h x = y
        induction y using Quotient.inductionOn with
        | _ γ => exact (classify_suspendLoop (2 + j) γ).symm) x

omit [CompactSpace K] in
/-- The map given by an element of `π₀ (X^K)` is natural in the spectrum. -/
theorem classifyMap_comp (f : X ⟶ Y) (x : (functionSpectrum X K).homotopyGroup 0) :
    classifyMap X x ≫ toHomotopyCategory.map f =
      classifyMap Y ((functionMap f K).homotopyGroupMap 0 x) := by
  obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf 0 x
  induction x using Quotient.inductionOn with
  | _ γ => exact classify_comp (2 + j) γ f

theorem classes_map_classifyMap (x : (functionSpectrum X K).homotopyGroup 0) :
    ((classes hK).map (classifyMap X x)).hom (unit K) = x := by
  obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf 0 x
  induction x using Quotient.inductionOn with
  | _ γ => exact classes_map_classify hK j γ

include hK in
theorem bijective_classifyMap : Function.Bijective (classifyMap (K := K) X) :=
  Localization.Construction.bijective_of_corepresents weakEquivalences
    (classes hK ⋙ forget CommGrpCat) (plusSpectrum K) (unit K) (fun X => classifyMap X)
    (fun _ _ f x => classifyMap_comp f x) (classify_unitLoop 2)
    (fun _ x => classes_map_classifyMap hK x) X

theorem classes_map_add {A : HomotopyCategory.{0}} (f g : A ⟶ toHomotopyCategory.obj X)
    (x : (classes hK).obj A) : ((classes hK).map (f + g)).hom x =
      ((classes hK).map f).hom x * ((classes hK).map g).hom x := by
  refine map_hoAdd_hom_apply (F := classes hK) ⟨fun x y => ?_⟩ (fun Y Z x y h₁ h₂ => ?_) X f g x
  · exact (bijective_classifyMap hK).1 (pointIsTerminalHo.hom_ext _ _)
  · exact (bijective_classifyMap hK).1 (hoPair_ext
      ((classifyMap_comp _ x).trans ((congrArg (classifyMap Y) h₁).trans (classifyMap_comp _ y).symm))
      ((classifyMap_comp _ x).trans ((congrArg (classifyMap Z) h₂).trans
        (classifyMap_comp _ y).symm)))

variable (X) in
/-- **Maps `Σ^∞₊ K → X` in the homotopy category of spectra are elements of `π₀ (X^K)`.** -/
def addEquiv : HomotopyClasses (plusSpectrum K) X ≃+
    Additive ((functionSpectrum X K).homotopyGroup 0) where
  toFun f := .ofMul (((classes hK).map f).hom (unit K))
  invFun x := classifyMap X x.toMul
  left_inv f := by
    obtain ⟨x, rfl⟩ := (bijective_classifyMap hK).2 f
    exact congrArg (classifyMap X) (classes_map_classifyMap hK x)
  right_inv x := classes_map_classifyMap hK x.toMul
  map_add' f g := classes_map_add hK f g _

end Bijective

section Shift

variable [LocallyCompactSpace K]

variable (X K) in
/-- The spectrum of maps to a loop spectrum is the loop spectrum of the spectrum of maps. -/
def loopIso : functionSpectrum X.loop K ≅ (functionSpectrum X K).loop where
  hom :=
    { app n :=
        { toFun (g : C(K, Path (X.base n) (X.base n))) :=
            { toFun t := ⟨fun x => g x t, by fun_prop⟩
              continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
                (show Continuous fun q : I × K => g q.2 q.1 by fun_prop)
              source' := ContinuousMap.ext fun x => (g x).source
              target' := ContinuousMap.ext fun x => (g x).target }
          continuous_toFun := Path.continuous_uncurry_iff.1
            (ContinuousMap.continuous_of_continuous_uncurry _
              (show Continuous fun q : (C(K, Path (X.base n) (X.base n)) × I) × K =>
                q.1.1 q.2 q.1.2 by fun_prop)) }
      app_base n := rfl
      app_structMap n t x := rfl }
  inv :=
    { app n :=
        { toFun (p : Path (ContinuousMap.const K (X.base n)) (ContinuousMap.const K (X.base n))) :=
            { toFun x :=
                { toFun t := p t x
                  continuous_toFun := by fun_prop
                  source' := congrArg (fun f : C(K, _) => f x) p.source
                  target' := congrArg (fun f : C(K, _) => f x) p.target }
              continuous_toFun := Path.continuous_uncurry_iff.1
                (show Continuous fun q : K × I => p q.2 q.1 by fun_prop) }
          continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
            (Path.continuous_uncurry_iff.1 (show Continuous fun q : (Path (ContinuousMap.const K
              (X.base n)) (ContinuousMap.const K (X.base n)) × K) × I => q.1.1 q.2 q.1.2 by
                fun_prop)) }
      app_base n := rfl
      app_structMap n t x := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable (X K) in
/-- The homotopy groups of the spectrum of maps to a loop spectrum. -/
def loopEquiv (k : ℤ) : (functionSpectrum X.loop K).homotopyGroup k ≃*
    (functionSpectrum X K).homotopyGroup (k + 1) :=
  (homotopyGroupMulEquivOfIso (toHomotopyCategory.mapIso (loopIso K X)) k).trans
    ((functionSpectrum X K).loopHomotopyGroupEquiv k)

variable [CompactSpace K] (hK : IsEuclideanNeighborhoodRetract K)

variable (X) in
include hK in
/-- The homotopy groups of the spectrum of maps to an iterated suspension of an iterated loop
spectrum of `X`. -/
theorem nonempty_mulEquiv_iterate (a b : ℕ) (k : ℤ) :
    Nonempty ((functionSpectrum (suspension^[a] (loop^[b] X)) K).homotopyGroup (k + a - b) ≃*
      (functionSpectrum X K).homotopyGroup k) := by
  induction a with
  | zero =>
    induction b with
    | zero => exact nonempty_mulEquiv_homotopyGroup_of_eq (functionSpectrum X K) (by simp)
    | succ b ih =>
      obtain ⟨e⟩ := ih
      rw [Function.iterate_succ_apply' loop b]
      obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (functionSpectrum (loop^[b] X) K)
        (show k + (0 : ℕ) - (b + 1 : ℕ) + 1 = k + (0 : ℕ) - b by push_cast; ring)
      exact ⟨(loopEquiv K (loop^[b] X) _).trans (c.trans e)⟩
  | succ a ih =>
    obtain ⟨e⟩ := ih
    let Y := suspension^[a] (loop^[b] X)
    rw [Function.iterate_succ_apply']
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (functionSpectrum Y.suspension K)
      (show k + (a + 1 : ℕ) - b = k + a - b + 1 by push_cast; ring)
    exact ⟨c.trans ((MulEquiv.ofBijective _ (weakEquivalences_functionMap
      (weakEquivalences_loopUnit Y) hK (k + a - b))).trans
        (loopEquiv K Y.suspension _)).symm |>.trans e⟩

end Shift

/-- **The cohomology of a compact Euclidean neighbourhood retract `K`** with coefficients in a
spectrum `E` consists of the homotopy groups of the spectrum `E^K`. -/
theorem nonempty_addEquiv_representedCohomology [CompactSpace K]
    (hK : IsEuclideanNeighborhoodRetract K) (E : SequentialSpectrum.{0}) (n : ℤ) :
    Nonempty ((representedCohomology E n).obj (op (.of K)) ≃+
      Additive ((functionSpectrum E K).homotopyGroup (-n))) := by
  have := locallyCompactSpace_of_retract hK
  obtain ⟨e⟩ := nonempty_mulEquiv_iterate E hK n.toNat (-n).toNat (-n)
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq
    (functionSpectrum (suspension^[n.toNat] (loop^[(-n).toNat] E)) K)
    (show 0 = -n + n.toNat - (-n).toNat by omega)
  exact ⟨(addEquiv _ hK).trans (MulEquiv.toAdditive (c.trans e))⟩

end FunctionClasses

end Supplements
