import Canon.Lemmas.Hadic.Bialgebra
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FreeModuleBraiding

/-!
# The tensor category of topologically free modules of the quantum group

When the coproduct and the counit of the symbols respect the relations, they make the quantum group
over formal power series an official bialgebra with completed tensor products.  The modules of the
proofs over a free space are the official topologically free modules over it, and their tensor
product, unit and constraints are those of the official tensor category.

## Main definitions and results

* `isBialgebra`: the quantum group is a bialgebra.
* `toHadic_bijective`: the modules of the proofs over free spaces are the official modules.
* `whiskerLeft_toHadic`: the tensor product of an object and a morphism.
* `tensorUnit_toHadic`: the unit.
* `monoidalStruct_toHadic`: the tensor products and the constraints.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries Canon Canon.FormalQuantumGroup Canon.FormalQuantumGroup.TopologicallyFreeModule
open CategoryTheory

open scoped TensorProduct

universe u

section Ext

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]

/-- Maps out of the quantum group into a separated algebra are determined by their values on the
generators. -/
theorem algHom_ext_generators {f g : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] B}
    (hH : ∀ i, f (H a d i) = g (H a d i)) (hE : ∀ i, f (E a d i) = g (E a d i))
    (hF : ∀ i, f (F a d i) = g (F a d i)) : f = g := by
  let := Algebra.compHom B (PowerSeries.C : k →+* k⟦X⟧)
  have : IsScalarTower k k⟦X⟧ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine AlgHom.ext fun x => ?_
  obtain ⟨u, rfl⟩ := mk_surjective x
  refine DFunLike.congr_fun (Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧)
    (f.toRingHom.comp (mk a d).toRingHom) (g.toRingHom.comp (mk a d).toRingHom) ?_ ?_
    fun z => ?_) u
  · simp [mk_X]
  · simp [mk_X]
  · refine DFunLike.congr_fun (?_ : (f.restrictScalars k).comp
      ((mk a d).comp (constSeries k (Free I k))) = (g.restrictScalars k).comp
        ((mk a d).comp (constSeries k (Free I k)))) z
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    rcases s with i | i | i
    exacts [hH i, hE i, hF i]

end Ext

/-- The coassociativity law at a sum of two products, in a completed tensor square. -/
theorem coassoc_of_skewPrimitive {k A : Type*} [CommRing k] [Ring A] [Algebra k⟦X⟧ A]
    {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {x g g' : A}
    (hx : Δ x = Hadic.tmul k x g + Hadic.tmul k g' x) (hg : Δ g = Hadic.tmul k g g)
    (hg' : Δ g' = Hadic.tmul k g' g') :
    Hadic.completedTensorAssoc k A (Hadic.completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ x)) =
      Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (Δ x) := by
  have e1 : Hadic.completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ x) =
      Hadic.tmul k (Hadic.tmul k x g) g + Hadic.tmul k (Hadic.tmul k g' x) g +
        Hadic.tmul k (Hadic.tmul k g' g') x :=
    (congrArg _ hx).trans ((map_add _ _ _).trans (congrArg₂ (· + ·)
      ((Hadic.completedTensorMap_tmul k _ _ x g).trans
        ((congrArg (Hadic.tmul k · g) hx).trans (Hadic.add_tmul k _ _ _)))
      ((Hadic.completedTensorMap_tmul k _ _ g' x).trans (congrArg (Hadic.tmul k · x) hg'))))
  have e2 : Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (Δ x) =
      Hadic.tmul k x (Hadic.tmul k g g) + (Hadic.tmul k g' (Hadic.tmul k x g) +
        Hadic.tmul k g' (Hadic.tmul k g' x)) :=
    (congrArg _ hx).trans ((map_add _ _ _).trans (congrArg₂ (· + ·)
      ((Hadic.completedTensorMap_tmul k _ _ x g).trans (congrArg (Hadic.tmul k x) hg))
      ((Hadic.completedTensorMap_tmul k _ _ g' x).trans
        ((congrArg (Hadic.tmul k g') hx).trans (Hadic.tmul_add k _ _ _)))))
  exact (congrArg _ e1).trans (((map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans
    (congrArg₂ (· + ·) (Hadic.completedTensorAssoc_tmul k A x g g)
      (Hadic.completedTensorAssoc_tmul k A g' x g)))
        (Hadic.completedTensorAssoc_tmul k A g' g' x))).trans ((add_assoc _ _ _).trans e2.symm))

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  (h : IsCompatible a d)

/-- The coproduct of the quantum group. -/
def comulHom : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d) :=
  (exists_comul h).choose

/-- The coproduct of the class of a series. -/
theorem square_comulHom_mk (u : PowerSeries (Free I k)) :
    square a d (comulHom h (mk a d u)) = tensorMk a d (HAdic.extend (comul d) u) :=
  (exists_comul h).choose_spec u

/-- The counit of the quantum group. -/
def counitHom : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] k⟦X⟧ where
  toRingHom := (definingIdeal a d).ringCon.lift (PowerSeries.mapAlgHom (counit I k)).toRingHom
    fun x y hxy => by
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      refine HAdic.map_eq_zero_of_mem_closedSpan (PowerSeries.mapAlgHom (counit I k)).toRingHom
        (fun r hr => h.2 r hr) (fun N m hm => ?_) ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
      simp [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_X_pow, hm.ne]
  commutes' r := by
    change PowerSeries.mapAlgHom (counit I k) (scalarSeries r) = r
    ext N
    simp [PowerSeries.mapAlgHom_apply, scalarSeries]

/-- The counit of the class of a series. -/
theorem counitHom_mk (u : PowerSeries (Free I k)) :
    counitHom h (mk a d u) = PowerSeries.mapAlgHom (counit I k) u :=
  rfl

/-- The coproduct of the class of a series. -/
theorem comulHom_mk (u : PowerSeries (Free I k)) :
    comulHom h (mk a d u) = (square a d).symm (tensorMk a d (HAdic.extend (comul d) u)) :=
  (AlgEquiv.eq_symm_apply _).2 (square_comulHom_mk h u)

/-- The class of a series in a leg. -/
theorem square_symm_tensorMk_legSeries (i : Fin 2) (u : PowerSeries (Free I k)) :
    (square a d).symm (tensorMk a d (legSeries i u)) =
      ![Hadic.tmul k (mk a d u) 1, Hadic.tmul k 1 (mk a d u)] i :=
  square_symm_tensorLeg i (mk a d u)

/-- The coproduct of `H i`. -/
theorem comulHom_H (i : I) :
    comulHom h (H a d i) = Hadic.tmul k (H a d i) 1 + Hadic.tmul k 1 (H a d i) := by
  rw [H, comulHom_mk, HAdic.extend_apply_C, (comul_generators d i).1, map_add, map_add,
    square_symm_tensorMk_legSeries, square_symm_tensorMk_legSeries]
  rfl

/-- The coproduct of `E i`. -/
theorem comulHom_E (i : I) :
    comulHom h (E a d i) = Hadic.tmul k (E a d i) 1 +
      Hadic.tmul k (mk a d (kSeries d i (freeH i))) (E a d i) := by
  rw [E, comulHom_mk, HAdic.extend_apply_C, (comul_generators d i).2.1, map_add, map_add, map_mul,
    map_mul, square_symm_tensorMk_legSeries, square_symm_tensorMk_legSeries,
    square_symm_tensorMk_legSeries]
  simp [Hadic.tmul_mul_tmul]

/-- The coproduct of `F i`. -/
theorem comulHom_F (i : I) :
    comulHom h (F a d i) = Hadic.tmul k (F a d i) (mk a d (kSeries d i (-freeH i))) +
      Hadic.tmul k 1 (F a d i) := by
  rw [F, comulHom_mk, HAdic.extend_apply_C, (comul_generators d i).2.2, map_add, map_add, map_mul,
    map_mul, square_symm_tensorMk_legSeries, square_symm_tensorMk_legSeries,
    square_symm_tensorMk_legSeries]
  simp [Hadic.tmul_mul_tmul]

/-- The coproduct of an exponential of `H i`. -/
theorem comulHom_exp (i : I) (c : k) :
    comulHom h (mk a d (expSeries (k := k) (c • freeH i))) =
      Hadic.tmul k (mk a d (expSeries (k := k) (c • freeH i)))
        (mk a d (expSeries (k := k) (c • freeH i))) := by
  rw [comulHom_mk, extend_comul_expSeries, map_mul, map_mul, square_symm_tensorMk_legSeries,
    square_symm_tensorMk_legSeries]
  simp [Hadic.tmul_mul_tmul]

/-- The counit of an exponential of `H i`. -/
theorem counitHom_exp (i : I) (c : k) :
    counitHom h (mk a d (expSeries (k := k) (c • freeH i))) = 1 := by
  rw [counitHom_mk, mapAlgHom_expSeries_apply, map_smul, counit, freeH, FreeAlgebra.lift_ι_apply]
  simp [expSeries_zero_eq_one]

/-- The counit is zero on the generators. -/
theorem counitHom_generators (i : I) :
    counitHom h (H a d i) = 0 ∧ counitHom h (E a d i) = 0 ∧ counitHom h (F a d i) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [H, counitHom_mk, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
    simp [counit, freeH]
  · rw [E, counitHom_mk, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
    simp [counit, freeE]
  · rw [F, counitHom_mk, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
    simp [counit, freeF]

/-- The coproduct of `K i` and of its inverse. -/
theorem comulHom_K (i : I) :
    comulHom h (mk a d (kSeries d i (freeH i))) =
        Hadic.tmul k (mk a d (kSeries d i (freeH i))) (mk a d (kSeries d i (freeH i))) ∧
      comulHom h (mk a d (kSeries d i (-freeH i))) =
        Hadic.tmul k (mk a d (kSeries d i (-freeH i))) (mk a d (kSeries d i (-freeH i))) := by
  refine ⟨comulHom_exp h i (half d i), ?_⟩
  simp only [kSeries, smul_neg, ← neg_smul]
  exact comulHom_exp h i _

/-- The counit of `K i` and of its inverse. -/
theorem counitHom_K (i : I) :
    counitHom h (mk a d (kSeries d i (freeH i))) = 1 ∧
      counitHom h (mk a d (kSeries d i (-freeH i))) = 1 := by
  refine ⟨counitHom_exp h i (half d i), ?_⟩
  simp only [kSeries, smul_neg, ← neg_smul]
  exact counitHom_exp h i _

/-- **The bialgebra.**  When the coproduct and the counit of the symbols respect the relations, the
quantum group over formal power series is an official bialgebra. -/
theorem isBialgebra : Hadic.IsBialgebra k (comulHom h) (counitHom h) where
  coassoc := by
    have h1 : comulHom h 1 = Hadic.tmul k 1 1 := (map_one _).trans (Hadic.tmul_one_one k).symm
    exact algHom_ext_generators (fun i => coassoc_of_skewPrimitive (comulHom_H h i) h1 h1)
      (fun i => coassoc_of_skewPrimitive (comulHom_E h i) h1 (comulHom_K h i).1)
      fun i => coassoc_of_skewPrimitive (comulHom_F h i) (comulHom_K h i).2 h1
  counit_comul x := by
    refine DFunLike.congr_fun (algHom_ext_generators (f := (Hadic.completedTensorMap k (counitHom h)
      (AlgHom.id k⟦X⟧ _)).comp (comulHom h)) (g := Hadic.inr k k⟦X⟧ _) (fun i => ?_) (fun i => ?_)
        fun i => ?_) x
    · simp [comulHom_H, Hadic.completedTensorMap_tmul, counitHom_generators, Hadic.inr_apply,
        Hadic.zero_tmul]
    · simp [comulHom_E, Hadic.completedTensorMap_tmul, counitHom_generators, Hadic.inr_apply,
        Hadic.zero_tmul, counitHom_K]
    · simp [comulHom_F, Hadic.completedTensorMap_tmul, counitHom_generators, Hadic.inr_apply,
        Hadic.zero_tmul]
  comul_counit x := by
    refine DFunLike.congr_fun (algHom_ext_generators (f := (Hadic.completedTensorMap k
      (AlgHom.id k⟦X⟧ _) (counitHom h)).comp (comulHom h)) (g := Hadic.inl k _ k⟦X⟧) (fun i => ?_)
        (fun i => ?_) fun i => ?_) x
    · simp [comulHom_H, Hadic.completedTensorMap_tmul, counitHom_generators, Hadic.inl_apply,
        Hadic.tmul_zero]
    · simp [comulHom_E, Hadic.completedTensorMap_tmul, counitHom_generators, Hadic.inl_apply,
        Hadic.tmul_zero]
    · simp [comulHom_F, Hadic.completedTensorMap_tmul, counitHom_generators, Hadic.inl_apply,
        Hadic.tmul_zero, counitHom_K]

/-! ### The modules -/

/-- A map of algebras over the formal power series out of the quantum group, on the symbols. -/
def symbolAction {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] Hadic.FormalSeries (Module.End k V)) :
    Free I k →ₐ[k] PowerSeries (Module.End k V) where
  toRingHom := (Hadic.FormalSeries.toPowerSeries.toRingHom.comp ρ.toRingHom).comp
    ((mk a d).toRingHom.comp PowerSeries.C)
  commutes' c := by
    have e : mk a d (PowerSeries.C (algebraMap k (Free I k) c)) =
        algebraMap k⟦X⟧ (Canon.FormalQuantumGroup a d) (PowerSeries.C c) := by
      change _ = mk a d (scalarSeries (PowerSeries.C c))
      rw [scalarSeries, PowerSeries.map_C]
    refine (congrArg (fun z => Hadic.FormalSeries.toPowerSeries (ρ z)) e).trans ?_
    rw [AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply, map_C]
    exact algebraMap_apply.symm

/-- The extension to series is the map of the quantum group. -/
theorem extend_symbolAction {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] Hadic.FormalSeries (Module.End k V))
    (u : PowerSeries (Free I k)) :
    HAdic.extend (symbolAction ρ) u = Hadic.FormalSeries.toPowerSeries (ρ (mk a d u)) := by
  refine DFunLike.congr_fun (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    (B := Hadic.FormalSeries (Module.End k V))
    (Hadic.FormalSeries.toPowerSeries.symm.toRingHom.comp (HAdic.extend (symbolAction ρ)).toRingHom)
    (ρ.toRingHom.comp (mk a d).toRingHom) ?_ ?_ fun x => ?_) u
  · refine Hadic.FormalSeries.toPowerSeries.injective ?_
    refine (HAdic.extend_X (symbolAction ρ)).trans ?_
    rw [Hadic.FormalSeries.toPowerSeries_smul, map_one, mul_one, map_X]
  · simp [mk_X]
  · exact HAdic.extend_apply_C (symbolAction ρ) x

/-- An official topologically free module as a module of the proofs. -/
def ofHadic (M : Hadic.TopologicallyFreeModule k (Canon.FormalQuantumGroup a d)) :
    TopologicallyFreeModule a d where
  space := M.V
  action := symbolAction M.ρ
  rel x hx := by
    have h0 : mk a d x = 0 := by
      rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
      exact HAdic.subset_closedSpan _ hx
    rw [extend_symbolAction, h0, map_zero, map_zero]

/-- **The modules.**  The modules of the proofs over a free space are the official topologically
free modules over the quantum group. -/
theorem toHadic_bijective :
    Function.Bijective fun V : {V : TopologicallyFreeModule a d // Module.Free k V.space} =>
      haveI := V.2
      (toHadic V.1 : Hadic.TopologicallyFreeModule k (Canon.FormalQuantumGroup a d)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun M => ⟨ofHadic M, M.free⟩, ?_, ?_⟩
  · rintro ⟨V, hV⟩
    refine Subtype.ext ?_
    have e : symbolAction (moduleAction V) = V.action := by
      refine AlgHom.ext fun x => ?_
      exact HAdic.extend_apply_C V.action x
    change (⟨V.space, symbolAction (moduleAction V), _⟩ : TopologicallyFreeModule a d) = V
    obtain ⟨S, φ, hφ⟩ := V
    congr
  · intro M
    have e : moduleAction (ofHadic M) = M.ρ := AlgHom.ext fun x => by
      obtain ⟨u, rfl⟩ := mk_surjective x
      exact Hadic.FormalSeries.toPowerSeries.injective (extend_symbolAction M.ρ u)
    change (@Hadic.TopologicallyFreeModule.mk k _ (Canon.FormalQuantumGroup a d) _ _ M.V _ _ M.free
      (moduleAction (ofHadic M))) = M
    rw [e]
    rfl

/-- A series of linear maps which commutes with the action of the symbols commutes with the action
of the quantum group. -/
theorem intertwines_moduleAction {V W : TopologicallyFreeModule a d} (f : V ⟶ W)
    (x : Canon.FormalQuantumGroup a d) :
    Hadic.Intertwines f.series (moduleAction V x) (moduleAction W x) := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  exact funext fun N => (comp_extend V.action f.series u N).trans
    ((Finset.sum_congr rfl fun p _ => congrFun (f.comm _) p.2).trans
      (extend_comp W.action f.series u N).symm)

/-- A morphism of the proofs, as a morphism of official modules. -/
def toHadicHom {V W : TopologicallyFreeModule a d} [Module.Free k V.space] [Module.Free k W.space]
    (f : V ⟶ W) : toHadic V ⟶ toHadic W :=
  ⟨f.series, intertwines_moduleAction f⟩

/-- **The unit.**  The unit of the official tensor category is that of the proofs. -/
theorem tensorUnit_toHadic :
    (Hadic.TopologicallyFreeModule.monoidalStruct (isBialgebra h)).tensorUnit =
      toHadic (unit h) := by
  have e : (Algebra.ofId k⟦X⟧ (Hadic.FormalSeries (Module.End k k))).comp (counitHom h) =
      moduleAction (unit h) := AlgHom.ext fun x => by
    obtain ⟨u, rfl⟩ := mk_surjective x
    refine Hadic.FormalSeries.toPowerSeries.injective ?_
    exact (HAdic.extend_constSeries_comp ((Algebra.ofId k (Module.End k k)).comp (counit I k))
      u).symm
  change Hadic.TopologicallyFreeModule.unit (counitHom h) = _
  rw [Hadic.TopologicallyFreeModule.unit, e]
  rfl

/-- **The tensor product of an object and a morphism** in the official tensor category is that of
the proofs. -/
theorem whiskerLeft_toHadic (Z : TopologicallyFreeModule a d) [Module.Free k Z.space]
    {V W : TopologicallyFreeModule a d} [Module.Free k V.space] [Module.Free k W.space]
    (f : V ⟶ W) :
    ((Hadic.TopologicallyFreeModule.monoidalStruct (isBialgebra h)).whiskerLeft (toHadic Z)
      (toHadicHom f)).1 = (whiskerLeft h Z f).series :=
  rfl

/-- **The tensor category.**  The tensor products of modules and of morphisms and the constraints of
the official tensor category are those of the proofs. -/
theorem monoidalStruct_toHadic (V W Z : TopologicallyFreeModule a d) [Module.Free k V.space]
    [Module.Free k W.space] [Module.Free k Z.space] :
    letI M := monoidal h
    letI M' := Hadic.TopologicallyFreeModule.monoidalStruct (isBialgebra h)
    M'.tensorObj (toHadic V) (toHadic W) = toHadic (tensor h V W) ∧
      (∀ f : V ⟶ W, (M'.whiskerLeft (toHadic Z) (toHadicHom f)).1 = (M.whiskerLeft Z f).series ∧
        (M'.whiskerRight (toHadicHom f) (toHadic Z)).1 = (M.whiskerRight f Z).series) ∧
      (M'.associator (toHadic V) (toHadic W) (toHadic Z)).hom.1 =
        (M.associator V W Z).hom.series ∧
      (M'.leftUnitor (toHadic V)).hom.1 = (M.leftUnitor V).hom.series ∧
      (M'.rightUnitor (toHadic V)).hom.1 = (M.rightUnitor V).hom.series :=
  ⟨tensorObj_toHadic (square_comulHom_mk h) V W h, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

end Published3.Links.FormalQuantumGroup
