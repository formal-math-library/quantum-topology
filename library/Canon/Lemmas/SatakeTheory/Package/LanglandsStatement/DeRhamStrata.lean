import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.DeRhamDuality

/-!
# Compactly supported de Rham cohomology of a stratification

On a smooth proper scheme with a natural duality between the parts `O_n` and `O_n⟦2n⟧`, let a
stratification be given such that the compactly supported de Rham cohomology of a module on each
stratum lives in one degree and the degrees of comparable strata are neither equal nor adjacent.
Then extension by zero from a stratum to its closed union is bijective in its degree, and if the
strata contain the support, restriction to the closed unions decomposes the de Rham cohomology.

## Main results

* `LanglandsStatement.Strata.bijective_compactDeRhamMap`
* `LanglandsStatement.Strata.bijective_deRhamRestrictions`
-/

noncomputable section

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory

open scoped DirectSum

universe s u w

namespace SatakePackage

/-- Maps `r i` in all degrees to groups receiving bijections `w i` from a family of which only a
finite part is non-zero, jointly bijective on that part, give the decompositions in each degree. -/
theorem DirectSum.exists_linearEquiv_of_bijective {R : Type*} [Ring R] {ι : Type*} (δ : ι → ℤ)
    {A : ℤ → Type*} {F : ι → Type*} {C : ι → ℤ → Type*}
    [∀ e, AddCommGroup (A e)] [∀ e, Module R (A e)] [∀ i, AddCommGroup (F i)]
    [∀ i, Module R (F i)] [∀ i e, AddCommGroup (C i e)] [∀ i e, Module R (C i e)]
    (w : ∀ i, F i →ₗ[R] C i (δ i)) (hw : ∀ i, Function.Bijective (w i))
    (r : ∀ i e, A e →ₗ[R] C i e) (s : Finset ι) (hs : ∀ i ∉ s, Subsingleton (F i))
    (hr : ∀ e, Function.Bijective fun x (i : {i : s // δ i = e}) => r i.1 e x) :
    ∃ f : ∀ e, A e ≃ₗ[R] ⨁ i : {i : ι // δ i = e}, F i.1,
      ∀ i x, w i (f (δ i) x ⟨i, rfl⟩) = r i (δ i) x := by
  classical
  let m : ∀ (e : ℤ) (i : {i : ι // δ i = e}), F i.1 ≃ₗ[R] C i.1 e := fun e i =>
    match i with
    | ⟨i, h⟩ => h ▸ LinearEquiv.ofBijective (w i) (hw i)
  suffices h : ∀ e, ∃ f : A e ≃ₗ[R] ⨁ i : {i : ι // δ i = e}, F i.1,
      ∀ x i, m e i (f x i) = r i.1 e x by
    choose f hf using h
    exact ⟨f, fun i x => hf (δ i) x ⟨i, rfl⟩⟩
  clear_value m
  intro e
  let c : ∀ i : {i : ι // δ i = e}, A e →ₗ[R] F i.1 := fun i =>
    (m e i).symm.toLinearMap ∘ₗ r i.1 e
  have hc : ∀ x i, m e i (c i x) = r i.1 e x := fun x i => (m e i).apply_symm_apply _
  clear_value c
  let T := s.subtype fun i => δ i = e
  let f : A e →ₗ[R] ⨁ i : {i : ι // δ i = e}, F i.1 :=
    (DirectSum.lmk R _ _ T).comp (LinearMap.pi fun i => c i.1)
  have hf : ∀ x i, f x i = c i x := fun x i => by
    by_cases hi : i ∈ T
    · exact DFinsupp.mk_of_mem hi
    · have := hs i.1 fun h => hi (Finset.mem_subtype.2 h)
      exact Subsingleton.elim _ _
  clear_value f
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y h => (hr e).1 (funext fun i => ?_), fun v => ?_⟩,
    fun x i => (congrArg (m e i) (hf x i)).trans (hc x i)⟩
  · let a : {i : ι // δ i = e} := ⟨i.1.1, i.2⟩
    have h' : c a x = c a y := (hf x a).symm.trans ((DFunLike.congr_fun h a).trans (hf y a))
    exact (hc x a).symm.trans ((congrArg (m e a) h').trans (hc y a))
  · obtain ⟨x, hx⟩ := (hr e).2 fun i => m e ⟨i.1.1, i.2⟩ (v ⟨i.1.1, i.2⟩)
    refine ⟨x, DFinsupp.ext fun i => ?_⟩
    by_cases hi : i.1 ∈ s
    · exact (hf x i).trans ((m e i).injective
        ((hc x i).trans (congrFun hx ⟨⟨i.1, hi⟩, i.2⟩)))
    · have := hs i.1 hi
      exact Subsingleton.elim _ _

/-- `DirectSum.exists_linearEquiv_of_bijective` for the values of functors at one object. -/
theorem DirectSum.exists_linearEquiv_obj_of_bijective {K : Type*} [CommRing K] {D : Type*}
    [Category* D] {A : D} {L X : Type*} [AddCommGroup L] [TopologicalSpace X] {t : L}
    {S : (L →+ ℤ) → Set X} {hS : ∀ l, IsClosed (S l)} {V : ℤ → D ⥤ ModuleCat.{u} K}
    {W : (L →+ ℤ) → D ⥤ ModuleCat.{u} K}
    {C : ∀ Z : Set X, IsLocallyClosed Z → ℤ → D ⥤ ModuleCat.{u} K}
    {w : ∀ l, W l ⟶ C _ (hS l).isLocallyClosed (l t)}
    {r : ∀ (Z : Set X) (hZ : IsClosed Z) (e : ℤ), V e ⟶ C Z hZ.isLocallyClosed e}
    (hw : ∀ l, Function.Bijective ((w l).app A).hom) (s : Finset (L →+ ℤ))
    (hs : ∀ l ∉ s, Subsingleton ((W l).obj A))
    (hr : ∀ e, Function.Bijective fun (x : (V e).obj A) (l : {l : s // l.1 t = e}) =>
      ((r _ (hS l.1.1) e).app A).hom x) :
    ∃ f : ∀ e : ℤ, ((V e).obj A) ≃ₗ[K] ⨁ l : {l : L →+ ℤ // l t = e}, (W l.1).obj A,
      ∀ (l : L →+ ℤ) (x : (V (l t)).obj A),
        ((w l).app A).hom (f (l t) x ⟨l, rfl⟩) = ((r _ (hS l) (l t)).app A).hom x :=
  DirectSum.exists_linearEquiv_of_bijective (fun l : L →+ ℤ => l t) (A := fun e => (V e).obj A)
    (F := fun l => (W l).obj A) (C := fun l e => (C _ (hS l).isLocallyClosed e).obj A)
    (fun l => ((w l).app A).hom) hw (fun l e => ((r _ (hS l) e).app A).hom) s hs hr

end SatakePackage

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

open SatakePackage

section NatDuality

variable {k : Type*} [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt C]
  [HasDerivedCategory C] {P : ObjectProperty (DerivedCategory C)} [P.IsClosedUnderIsomorphisms]
  {O M : C} {n : ℕ} (hO : ∀ a : ℤ, P (((singleFunctor C 0).obj O)⟦a⟧))
  (hd : HasNatDuality P k ((singleFunctor C 0).obj O)
    (((singleFunctor C 0).obj O)⟦((2 * n : ℕ) : ℤ)⟧))
  (hM : ∀ a : ℤ, P (((singleFunctor C 0).obj M)⟦a⟧))

include hO hd hM in
/-- A natural duality of `O` and `O⟦2n⟧` makes the Yoneda pairings of `O` with `M` and with itself
perfect, with no extensions above degree `2n`. -/
theorem exists_perfect_yonedaMap_of_hasNatDuality :
    ∃ τ : Ext O O (2 * n) →ₗ[k] k,
      Function.Bijective ((LanglandsStatement.yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂
          τ) ∧
        (∀ i j (h : i + j = 2 * n), Function.Bijective
          ((LanglandsStatement.yonedaMap k O (2 * n) M i j h).compr₂ τ)) ∧
        (∀ i, 2 * n < i → Subsingleton (Ext O M i)) ∧
        ∀ i, 2 * n < i → Subsingleton (Ext M O i) := by
  obtain ⟨Φ, hbij, hnat⟩ := hd
  have hOn : P ((singleFunctor _ 0).obj O) :=
    P.prop_of_iso ((shiftFunctorZero _ ℤ).app _) (hO 0)
  obtain ⟨τ, hτ⟩ := bijective_ext_comp_of_natBijective O (2 * n) hOn Φ hbij hnat
  exact ⟨τ, hτ _ hO _ 0 (add_zero _), hτ M hM,
    fun i hi => (subsingleton_ext_of_natBijective _ _ Φ hbij M hM hi).1,
    fun i hi => (subsingleton_ext_of_natBijective _ _ Φ hbij M hM hi).2⟩

end NatDuality

section Sheaf

variable {k : Type*} [Field k] {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [Linear k (SheafOfModules.{u} R)] [HasExt.{s} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))} [P.IsClosedUnderIsomorphisms]
  {O M : SheafOfModules.{u} R} {n : ℕ}
  (hO : ∀ a : ℤ, P (((singleFunctor (SheafOfModules.{u} R) 0).obj O)⟦a⟧))
  (hd : HasNatDuality P k ((singleFunctor (SheafOfModules.{u} R) 0).obj O)
    (((singleFunctor (SheafOfModules.{u} R) 0).obj O)⟦((2 * n : ℕ) : ℤ)⟧))
  (hM : ∀ a : ℤ, P (((singleFunctor (SheafOfModules.{u} R) 0).obj M)⟦a⟧))
  {Λ : Type*} [PartialOrder Λ] [Finite Λ] (S : Strata X Λ) {d : Λ → ℤ}
  (hconc : ∀ a j, j ≠ d a →
    Subsingleton ((SupportDual.equivariantFunctor k O (S.isLocallyClosed a) n j).obj M))
  (hgap : ∀ a b, b < a → d b ≠ d a ∧ d b + 1 ≠ d a)

include hO hd hM hconc hgap

/-- `Strata.bijective_toClosure` for a natural duality of `O` and `O⟦2n⟧`. -/
theorem Strata.bijective_toClosure_of_hasNatDuality (a : Λ) {e : ℤ} (he : d a = e) {Z Z' : Set X}
    (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z)) (hs : Z = S.stratum a)
    (hcl : Z' = S.closedUnion (LowerSet.Iic a)) :
    Function.Bijective
      ((SupportDual.equivariantMap (k := k) O (extendByZeroOpen hZ hZ' hopen) n e).app M).hom := by
  subst he
  obtain ⟨τ, hτ, -⟩ := exists_perfect_yonedaMap_of_hasNatDuality hO hd hM
  exact Strata.bijective_toClosure τ hτ S hconc hgap a hZ hZ' hopen hs hcl

/-- `Strata.bijective_toClosures` for a natural duality of `O` and `O⟦2n⟧`. -/
theorem Strata.bijective_toClosures_of_hasNatDuality
    [IsIso (restrictToClosed M (S.isClosed_closedUnion ⊤))] (e : ℤ)
    {Z : {a : Λ // d a = e} → Set X} (hZ : ∀ a, IsClosed (Z a))
    (hcl : ∀ a, Z a = S.closedUnion (LowerSet.Iic a.1)) :
    Function.Bijective fun (x : IntExt O M ((n : ℤ) + e)) a =>
      ((SupportDual.equivariantOfExt (k := k) O (hZ a) n e).app M).hom x := by
  obtain ⟨τ, hτ, hperfect, hOM, hMO⟩ := exists_perfect_yonedaMap_of_hasNatDuality hO hd hM
  exact Strata.bijective_toClosures τ hτ S hconc hgap hperfect hOM hMO e hZ hcl

end Sheaf

/-- If a product of functors is trivial on a module, so are the factors. -/
theorem subsingleton_obj_of_moduleProduct {C : Type*} [Category C] {R : Type u} [Ring R]
    (F : ℕ → C ⥤ ModuleCat.{u} R) {M : C} (h : Subsingleton ((moduleProduct F).obj M)) (n : ℕ) :
    Subsingleton ((F n).obj M) :=
  have : Subsingleton (∀ n, (F n).obj M) := h
  (Function.surjective_eval (β := fun m => ((F m).obj M : Type u)) n).subsingleton

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsClosedUnderIsomorphisms]
  (hO : ∀ n (a : ℤ), P (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧))
  (hd : ∀ n, HasNatDuality P k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
    (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : ∀ a : ℤ, P (((singleFunctor _ 0).obj M)⟦a⟧))

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
include hO hd hM in
/-- In each dimension the Yoneda pairing of `O_n` with `M` and with itself is perfect, with no
extensions above degree `2n`. -/
theorem exists_perfect_yonedaMap (n : ℕ) :
    ∃ τ : Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n) →ₗ[k] k,
      Function.Bijective ((LanglandsStatement.yonedaMap k (structureModuleOfDim X n) (2 * n)
          (structureModuleOfDim X n) (2 * n) 0 (add_zero _)).compr₂ τ) ∧
        (∀ i j (h : i + j = 2 * n), Function.Bijective
          ((LanglandsStatement.yonedaMap k (structureModuleOfDim X n) (2 * n) M i j h).compr₂ τ)) ∧
        (∀ i, 2 * n < i → Subsingleton (Ext (structureModuleOfDim X n) M i)) ∧
        ∀ i, 2 * n < i → Subsingleton (Ext M (structureModuleOfDim X n) i) := by
  exact exists_perfect_yonedaMap_of_hasNatDuality (hO n) (hd n) hM

variable {Λ : Type s} [PartialOrder Λ] [Finite Λ] (S : Strata X.left.toTopCat Λ) {d : Λ → ℤ}
  (hconc : ∀ a j, j ≠ d a → Subsingleton ((compactDeRham X (S.isLocallyClosed a) j).obj M))
  (hgap : ∀ a b, b < a → d b ≠ d a ∧ d b + 1 ≠ d a)

omit [Finite Λ] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hconc in
/-- Each dimension is concentrated in the degree of the stratum. -/
theorem Strata.subsingleton_equivariant_of_compactDeRham (n : ℕ) (a : Λ) (j : ℤ) (h : j ≠ d a) :
    Subsingleton ((SupportDual.equivariantFunctor k (R := differentialOperatorSheaf X)
      (structureModuleOfDim X n) (S.isLocallyClosed a) n j).obj M) :=
  subsingleton_obj_of_moduleProduct _ (hconc a j h) n

include hO hd hM hconc hgap in
/-- **A stratum and the closed union below it** have the same compactly supported de Rham
cohomology in the degree of the stratum. -/
theorem Strata.bijective_compactDeRhamMap (a : Λ) {e : ℤ} (he : d a = e) {Z Z' : Set X.left}
    (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z)) (hs : Z = S.stratum a)
    (hcl : Z' = S.closedUnion (LowerSet.Iic a)) :
    Function.Bijective ((compactDeRhamMap X hZ hZ' hopen e).app M).hom := by
  exact bijective_moduleProductMap _ M fun n =>
    Strata.bijective_toClosure_of_hasNatDuality (hO n) (hd n) hM S
      (S.subsingleton_equivariant_of_compactDeRham hconc n) hgap a he hZ hZ' hopen hs hcl

include hO hd hM hconc hgap in
/-- **The decomposition of de Rham cohomology.** If the strata contain the support, a class of
degree `e` is given by its restrictions to the closed unions below the strata of degree `e`. -/
theorem Strata.bijective_deRhamRestrictions
    [IsIso (restrictToClosed M (S.isClosed_closedUnion ⊤))] (e : ℤ)
    {Z : {a : Λ // d a = e} → Set X.left} (hZ : ∀ a, IsClosed (Z a))
    (hcl : ∀ a, Z a = S.closedUnion (LowerSet.Iic a.1)) :
    Function.Bijective fun (x : (pointPushforward X e).obj M) a =>
      ((deRhamRestriction X (hZ a) e).app M).hom x := by
  have h : ∀ n, Function.Bijective fun (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e))
      a => ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X)
        (structureModuleOfDim X n) (hZ a) n e).app M).hom x := fun n =>
    Strata.bijective_toClosures_of_hasNatDuality (hO n) (hd n) hM S
      (S.subsingleton_equivariant_of_compactDeRham hconc n) hgap e hZ hcl
  exact (Equiv.piComm _).bijective.comp (Function.Bijective.piMap h)

omit [Finite Λ] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The compactly supported cohomology of an empty subset vanishes. -/
theorem subsingleton_compactDeRham_of_empty {Z : Set X.left} (hZ : IsLocallyClosed Z)
    (he : Z = ∅) (j : ℤ) : Subsingleton ((compactDeRham X hZ j).obj M) :=
  have : ∀ n, Subsingleton (SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ n j) :=
    fun _ => subsingleton_equivariant hZ j fun _ _ => subsingleton_of_forall_eq 0 fun x => by
      rw [← Ext.mk₀_id_comp x, (Limits.IsZero.iff_id_eq_zero _).1
        (isZero_extendByZero_of_empty hZ he M), Ext.mk₀_zero, Ext.zero_comp]
  inferInstanceAs (Subsingleton (∀ n,
    SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ n j))

/-- Disjoint locally closed cells, finitely many non-empty, the closure of each being the union of
those below it. -/
structure CellDecomposition (T : TopCat.{u}) (I : Type s) [PartialOrder I] where
  /-- The cells. -/
  cell : I → Set T
  /-- Their closures. -/
  closure : I → Set T
  isLocallyClosed : ∀ a, IsLocallyClosed (cell a)
  isClosed : ∀ a, IsClosed (closure a)
  disjoint : Pairwise (Function.onFun Disjoint cell)
  closure_eq : ∀ a, closure a = ⋃ b ≤ a, cell b
  finite : {a | (cell a).Nonempty}.Finite

namespace CellDecomposition

variable {I : Type s} [PartialOrder I] (D : CellDecomposition X.left.toTopCat I)

omit [Finite Λ] [CharZero k] [Smooth X.hom] [IsProper X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Only the cells of a finite set matter, if it contains the non-empty ones. -/
theorem biUnion_finset_eq {F : Finset I} (hF : ∀ a, (D.cell a).Nonempty → a ∈ F)
    (C : LowerSet F) :
    ⋃ a ∈ C, D.cell a = ⋃ a ∈ C, D.closure a := by
  refine Set.Subset.antisymm (Set.iUnion₂_mono fun a _ => ?_) (Set.iUnion₂_subset fun a ha => ?_)
  · rw [D.closure_eq]
    exact Set.subset_biUnion_of_mem (u := D.cell) le_rfl
  · rw [D.closure_eq]
    exact Set.iUnion₂_subset fun b hb x hx =>
      Set.mem_biUnion (C.lower (show (⟨b, hF b ⟨x, hx⟩⟩ : F) ≤ a from hb) ha) hx

/-- The stratification by the cells of a finite set containing the non-empty ones. -/
def strata (F : Finset I) (hF : ∀ a, (D.cell a).Nonempty → a ∈ F) :
    Strata X.left.toTopCat F where
  stratum a := D.cell a
  isLocallyClosed a := D.isLocallyClosed a
  disjoint _ _ h := D.disjoint fun e => h (Subtype.ext e)
  isClosed C := by
    rw [D.biUnion_finset_eq hF C]
    exact (Set.toFinite (C : Set F)).isClosed_biUnion fun a _ => D.isClosed a

omit [Finite Λ] [CharZero k] [Smooth X.hom] [IsProper X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
theorem closedUnion_Iic {F : Finset I} (hF : ∀ a, (D.cell a).Nonempty → a ∈ F) (a : F) :
    D.closure a = (D.strata F hF).closedUnion (LowerSet.Iic a) := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun b hb => ?_)
  · rw [D.closure_eq]
    exact Set.iUnion₂_subset fun b hb x hx =>
      Set.mem_biUnion (show (⟨b, hF b ⟨x, hx⟩⟩ : F) ∈ LowerSet.Iic a from hb) hx
  · rw [D.closure_eq]
    exact Set.subset_biUnion_of_mem (u := D.cell) (show b.1 ≤ a.1 from hb)

end CellDecomposition

section Functors

variable {C : Type*} [Category* C] {R : Type*} [Ring R] {E F G : C ⥤ ModuleCat.{u} R} {i : F ⟶ E}
  {j : G ⟶ E} {A : C} (h : (⟨F, i⟩ : Σ F : C ⥤ ModuleCat.{u} R, F ⟶ E) = ⟨G, j⟩)

include h

private theorem bijective_app_of_eq (hj : Function.Bijective (j.app A).hom) :
    Function.Bijective (i.app A).hom := by
  cases h
  exact hj

private theorem subsingleton_obj_of_eq (hj : Subsingleton (G.obj A)) : Subsingleton (F.obj A) := by
  cases h
  exact hj

end Functors

omit [Finite Λ] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
private theorem subsingleton_compactDeRham_of_eq {Z Z' : Set X.left} (h : Z = Z')
    {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'} {j : ℤ}
    (h' : Subsingleton ((compactDeRham X hZ j).obj M)) :
    Subsingleton ((compactDeRham X hZ' j).obj M) := by
  subst h
  exact h'

include hO hd hM in
omit [Finite Λ] in
/-- Both, for cells given one by one and functors `W` equal to their cohomology. -/
theorem exists_split_of_cells {L : Type s} [AddCommGroup L]
    [PartialOrder (L →+ ℤ)] {cell closure : (L →+ ℤ) → Set X.left}
        (hcell : ∀ a, IsLocallyClosed (cell a))
    (hclosed : ∀ a, IsClosed (closure a)) (hopen : ∀ a, IsClosed (closure a \ cell a))
    (hdisj : Pairwise (Function.onFun Disjoint cell)) (hclosure : ∀ a, closure a = ⋃ b ≤ a, cell b)
    (hfin : {a | (cell a).Nonempty}.Finite) {t : L}
    (hδ : ∀ a b : L →+ ℤ, b < a → b t ≠ a t ∧ b t + 1 ≠ a t)
    (hconc : ∀ (a : L →+ ℤ) j, j ≠ a t → Subsingleton ((compactDeRham X (hcell a) j).obj M))
    (hsupp : ∀ x, x ∉ ⋃ a, cell a →
      Limits.IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))
    {W : (L →+ ℤ) → SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} k}
    {ι : ∀ a, W a ⟶ compactDeRham X (hclosed a).isLocallyClosed (a t)}
    (hW : ∀ a, (⟨W a, ι a⟩ : Σ G : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
        ModuleCat.{u} k, G ⟶ compactDeRham X (hclosed a).isLocallyClosed (a t)) =
      ⟨_, compactDeRhamMap X (hcell a) (hclosed a) (hopen a) (a t)⟩) :
    (∀ (a : L →+ ℤ) j, j ≠ a t → Subsingleton ((compactDeRham X (hcell a) j).obj M)) ∧
    (∀ a, Function.Bijective ((ι a).app M).hom) ∧
      ∃ f : ∀ e : ℤ, ((pointPushforward X e).obj M) ≃ₗ[k]
          ⨁ a : {a : L →+ ℤ // a t = e}, (W a.1).obj M,
        ∀ (a : L →+ ℤ) (x : (pointPushforward X (a t)).obj M),
          ((ι a).app M).hom (f (a t) x ⟨a, rfl⟩) =
            ((deRhamRestriction X (hclosed a) (a t)).app M).hom x := by
  classical
  let D : CellDecomposition X.left.toTopCat (L →+ ℤ) :=
    ⟨cell, closure, hcell, hclosed, hdisj, hclosure, hfin⟩
  have hι : ∀ a, Function.Bijective ((ι a).app M).hom := fun a => by
    have hF : ∀ b, (D.cell b).Nonempty → b ∈ insert a D.finite.toFinset := fun b hb =>
      Finset.mem_insert_of_mem (D.finite.mem_toFinset.2 hb)
    exact bijective_app_of_eq (hW a) (Strata.bijective_compactDeRhamMap P hO hd hM (D.strata _ hF)
      (d := fun b => b.1 t) (fun b j hj => subsingleton_compactDeRham_of_eq rfl (hconc b.1 j hj))
      (fun b c h => hδ b.1 c.1 h) ⟨a, Finset.mem_insert_self _ _⟩ (e := a t) rfl (hcell a)
      (hclosed a) (hopen a) rfl (D.closedUnion_Iic hF ⟨a, Finset.mem_insert_self _ _⟩))
  have hF : ∀ b, (D.cell b).Nonempty → b ∈ D.finite.toFinset := fun b hb =>
    D.finite.mem_toFinset.2 hb
  let S := D.strata _ hF
  have : IsIso (restrictToClosed M (S.isClosed_closedUnion ⊤)) :=
    isIso_restrictToClosed _ fun x hx => hsupp x fun hx' => by
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
      exact hx (S.mem_closedUnion.2 ⟨⟨a, hF a ⟨x, ha⟩⟩, LowerSet.mem_top, ha⟩)
  exact ⟨hconc, hι, DirectSum.exists_linearEquiv_obj_of_bijective hι D.finite.toFinset
    (fun a ha => subsingleton_obj_of_eq (hW a) (subsingleton_compactDeRham_of_empty (hcell a)
      (Set.not_nonempty_iff_eq_empty.1 fun h => ha (hF _ h)) _))
    fun e => Strata.bijective_deRhamRestrictions P hO hd hM S (d := fun b => b.1 t)
      (fun b j hj => subsingleton_compactDeRham_of_eq rfl (hconc b.1 j hj))
      (fun b c h => hδ b.1 c.1 h) e (Z := fun a => closure a.1.1) (fun a => hclosed _)
      fun a => D.closedUnion_Iic hF a.1⟩

end SatakePackage.LanglandsStatement
