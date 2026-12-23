import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.OverEquivalentVertices
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.SatakeTheory.GroundLinear.NerveTransformations
import Canon.SatakeTheory.ActionTuple.Sanity
import Canon.SatakeTheory.GroundLinear

/-!
# Linear functors and tensor products

A linear functor `E` keeps the tensor products of complexes of `k`-modules with complexes of
`A`-modules: the sheaf `E (P ⊗ M)` is the tensor product of `E M` with the pullback of `P`.

## Main results

* `SatakeTheory.isTensorOf_of_isSymMonFunctor`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory

section Tuples

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The map `ρ^i` on a pair. -/
lemma rho_two (i a : Fin 2) (j : Fin 1) : FinPtd.rho.{u} 2 i a = some j ↔ a = i := by
  decide +revert

open ActionTuple in
/-- A strongly coCartesian map from a pair to one member is a tensor product. -/
theorem isTensorOf_pair {x y t : ActionEntry k A}
    {u : (⟨FinPtd.of 2, ![x, y]⟩ : ActionTuple k A) ⟶ ⟨FinPtd.of 1, fun _ => t⟩}
    (hu₁ : (toFinPtd k A).map u = FinPtd.fold 2)
    (hu : (toFinPtd k A).IsStronglyCocartesian ((toFinPtd k A).map u) u) :
    InfinityCat.IsTensorOf (toNFin k A)
      ![nerveEquiv.symm (⟨FinPtd.of 1, fun _ => x⟩ : ActionTuple k A),
        nerveEquiv.symm (⟨FinPtd.of 1, fun _ => y⟩ : ActionTuple k A)]
      (nerveEquiv.symm (⟨FinPtd.of 1, fun _ => t⟩ : ActionTuple k A)) := by
  have hc : ∀ {X Y : ActionTuple k A} {φ : X ⟶ Y} {α : (toFinPtd k A).obj X ⟶ (toFinPtd k A).obj Y},
      (toFinPtd k A).map φ = α → (toFinPtd k A).IsStronglyCocartesian ((toFinPtd k A).map φ) φ →
        IsCoCartesianEdge (toNFin k A) (nerve.edgeMk φ).edge ∧
          (toNFin k A).app _ (nerve.edgeMk φ).edge = (nerve.edgeMk α).edge := by
    rintro X Y φ _ rfl h
    refine ⟨isCoCartesianEdge_mk₁_of_isStronglyCocartesian (fun _ _ => rfl) h, ?_⟩
    exact app_mk₁_of_eq_comp (fun _ _ => rfl) φ
  have hp : ∀ i : Fin 2, ∃ e : Edge (nerveEquiv.symm (⟨FinPtd.of 2, ![x, y]⟩ : ActionTuple k A))
      (nerveEquiv.symm (⟨FinPtd.of 1, fun _ => ![x, y] i⟩ : ActionTuple k A)),
        IsCoCartesianEdge (toNFin k A) e.edge ∧
          (toNFin k A).app _ e.edge = (NFin.rho 2 i).edge := fun i => by
    obtain ⟨T, φ, h₁, h₂, h₃⟩ := ActionTupleSanity.exists_inert_lift
      (⟨FinPtd.of 2, ![x, y]⟩ : ActionTuple k A) (n := FinPtd.of 1) (FinPtd.rho 2 i)
      fun j => ⟨i, (rho_two i i j).2 rfl, fun a => (rho_two i a j).1⟩
    obtain rfl : T = fun _ => ![x, y] i := funext fun j => h₃ i j ((rho_two i i j).2 rfl)
    exact ⟨nerve.edgeMk φ, hc (X := ⟨FinPtd.of 2, ![x, y]⟩)
      (Y := ⟨FinPtd.of 1, fun _ => ![x, y] i⟩) (α := FinPtd.rho.{u + 1} 2 i) h₁ h₂⟩
  exact ⟨_, Fin.forall_fin_two.2 ⟨hp 0, hp 1⟩, nerve.edgeMk u, hc hu₁ hu⟩

end Tuples

section Linear

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type u} [Ring A] [Algebra k A]
  {Y : Prestack k} {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}
  {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
  {Λ : nerve (ActionTuple k A) ⟶ (QCohTensor Y : SSet.{u + 1})}

open Operators MonoidalCategory in
/-- **Linear functors keep the tensor products with complexes of `k`-modules.**  Here `u` exhibits
`T` as the tensor product of `P` and `M`, and `N` is a fibrant complex quasi-isomorphic to `T`. -/
theorem isTensorOf_of_isSymMonFunctor
    (hΛ : IsSymMonFunctor (ActionTuple.toNFin k A) (qcohProj Y) Λ)
    (hc : AreNaturallyEquivalentOver (qcohProj Y) (nerveMap (ActionTuple.ofComplexes k A) ≫ Λ)
      (V ≫ pullback (toPoint Y)))
    (hi : ∀ ⦃K L : ChainComplex (ModuleCat.{u} A) ℤ⦄ (f : K ⟶ L), QuasiIso f →
      InvertsEdge Λ (ComposableArrows.mk₁ ((ActionTuple.single k A).map f)))
    (h : AreNaturallyEquivalentOver (qcohProj Y)
      (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A) ≫ Λ)
      (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι))
    {P : SemifreeModule (groundAlgebra k).obj}
    {M N : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory}
    {T : ChainComplex (ModuleCat.{u} A) ℤ}
    {u : (⟨FinPtd.of 2, ![.inl P, .inr M.obj]⟩ : ActionTuple k A) ⟶ (ActionTuple.single k A).obj T}
    (hu₁ : (ActionTuple.toFinPtd k A).map u = FinPtd.fold 2)
    (hu : (ActionTuple.toFinPtd k A).IsStronglyCocartesian ((ActionTuple.toFinPtd k A).map u) u)
    (f : T ⟶ N.obj) (hf : QuasiIso f) :
    InfinityCat.IsTensorOf (qcohProj Y)
      ![(V ≫ pullback (toPoint Y)).app _ (nerveEquiv.symm ⟨FinPtd.of 1, fun _ => P⟩),
        ((derivedOfFibrant (ModuleCat.{u} A) ≫ E).app (op ⦋0⦌) (nerveEquiv.symm M)).1]
      ((derivedOfFibrant (ModuleCat.{u} A) ≫ E).app (op ⦋0⦌) (nerveEquiv.symm N)).1 := by
  have := quasicategory_dgAlgebra k
  have hs := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y
  have := hs.isCoCartesianFibration.1
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qcohProj Y, hs⟩
  let L : nerve (ChainComplex (ModuleCat.{u} A) ℤ) ⟶ (QCoh Y : SSet.{u + 1}) :=
    Subcomplex.lift (nerveMap (ActionTuple.single k A) ≫ Λ) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hΛ.1]
      exact nerveMap_comp_eq_const (P := ActionTuple.toFinPtd k A) (fun _ _ => rfl)
        (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)))
  have hL : ∀ K, (L.app (op ⦋0⦌) (nerveEquiv.symm K)).1 =
      Λ.app (op ⦋0⦌) (nerveEquiv.symm ((ActionTuple.single k A).obj K)) := fun K =>
    congrArg (Λ.app _) (ComposableArrows.ext₀ rfl)
  let p : (QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨Λ.app (op ⦋0⦌) (nerveEquiv.symm ⟨FinPtd.of 1, fun _ => .inl P⟩), (vertex_mem_fibre_iff _ _ _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΛ.1 _) _)⟩
  have hT : InfinityCat.IsTensorOf (qcohProj Y) ![p.1, (L.app (op ⦋0⦌) (nerveEquiv.symm M.obj)).1]
      (L.app (op ⦋0⦌) (nerveEquiv.symm T)).1 := by
    rw [hL, hL]
    refine (congrArg (fun a => InfinityCat.IsTensorOf (qcohProj Y) a _)
      (funext fun i => ?_)).mp ((isTensorOf_pair hu₁ hu).map hΛ)
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hf' : InfinityCat.IsInvertibleEdge ((nerve.edgeMk f).map L) := by
    have : Quasicategory InfinityCat.NFin.{u + 1} :=
      inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    have : Quasicategory (QCohTensor Y : SSet.{u + 1}) :=
      quasicategory_of_innerFibration (qcohProj Y)
    have h₁ := isCoCartesianEdge_of_isInvertibleEdge hs.isCoCartesianFibration.1 _
      ((isInvertibleEdge_iff_edge _).1 (hi f hf))
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' ((nerve.edgeMk f).map L).edge) rfl
      (Straightening.isInvertibleEdge_fibre hs.isCoCartesianFibration _ ?_)
    refine (congrArg (fun x => IsCoCartesianEdge (qcohProj Y) (Λ.app (op ⦋1⦌) x)) ?_).mpr h₁
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hN := hT.of_isInvertibleEdge hs.isCoCartesianFibration.1 hf'
  obtain ⟨xP, hP, ⟨iP⟩⟩ := hc.exists_iso_hoObj (nerveEquiv.symm ⟨FinPtd.of 1, fun _ => P⟩) p rfl
  have key : ∀ K : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory,
      Nonempty (hoObj (L.app (op ⦋0⦌) (nerveEquiv.symm K.obj)) ≅
        hoObj ((derivedOfFibrant (ModuleCat.{u} A) ≫ E).app (op ⦋0⦌) (nerveEquiv.symm K))) :=
    fun K => by
      obtain ⟨x, hx, i⟩ := h.exists_iso_hoObj (nerveEquiv.symm K)
        (L.app (op ⦋0⦌) (nerveEquiv.symm K.obj)) (congrArg (Λ.app _) (ComposableArrows.ext₀ rfl))
      obtain rfl : x = _ := Subtype.ext hx
      exact i
  obtain ⟨iM⟩ := key M
  obtain ⟨iN⟩ := key N
  obtain ⟨e⟩ := isTensorOf_pair_iff (C := C).1 hN
  let U := underlyingToColours C
  rw [← hP]
  exact isTensorOf_pair_iff (C := C).2 ⟨U.mapIso iN.symm ≪≫ e ≪≫ (U.mapIso iP ⊗ᵢ U.mapIso iM)⟩

end Linear

end SatakeTheory
