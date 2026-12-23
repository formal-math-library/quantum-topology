import Canon.Lemmas.Comodule.GradedInjective
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.InjectiveHomology
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.PresentedValue
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.InvertsQuasiIso
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.OperatorCategory
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.WeightLine
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.InfinityCat.TensorOfUnit

/-!
# Invertible representations of diagonalisable groups are weights in degree zero

In the derived category of representations of a group with functions `k[X]` an object that is
connective and has a connective inverse for the tensor product is presented by a weight line:
every object is presented by its cohomology with zero differential, and the tensor product of two
such complexes is a line in degree zero only if both are.

## Main results

* `DerivedGeometry.ComoduleTuple.isTensorOf_app_of_iso`: tensor products of complexes present
  tensor products.
* `DerivedGeometry.IsDerivedRepresentationCategory.exists_isPresentedBy_diff_eq_zero`: cohomology
  presents.
* `DerivedGeometry.IsDerivedRepresentationCategory.exists_isPresentedBy_isWeightLine`: the
  invertible objects.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators
open DerivedGeometry.Koszul
open scoped MonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open ComoduleTuple ComoduleComplex

/-- A preimage of a quasi-isomorphism under a full functor goes to a quasi-isomorphism. -/
theorem quasiIso_map_preimage {C A ι : Type*} [Category C] [Category A]
    [Limits.HasZeroMorphisms A] [CategoryWithHomology A] {c : ComplexShape ι}
    (F : C ⥤ HomologicalComplex A c) [F.Full] {x y : C} (g : F.obj x ⟶ F.obj y)
    (hg : QuasiIso g) : QuasiIso (F.map (F.preimage g)) :=
  (F.map_preimage g).symm ▸ hg

variable {k : Type u} [Field k]

namespace ComoduleTuple

variable {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The tuple with the tensor product of all members of a tuple as its one member. -/
abbrev tensorPoint {n : ℕ} (M : Fin n → ComoduleComplex k H) : Point k H :=
  point (ComoduleComplex.tensor M (Koszul.fibre (FinPtd.fold.{u} n) (0 : Fin 1)))

/-- A symmetric monoidal functor of complexes takes a complex isomorphic to a tensor product of
complexes to a tensor product of their images. -/
theorem isTensorOf_app_of_iso (hl : IsSymMonFunctor (ComoduleTuple.proj k H) p l) {n : ℕ}
    {M : Fin n → ComoduleComplex k H} {N : ComoduleComplex k H} (e : tensorPoint M ≅ point N) :
    IsTensorOf p (fun i => l.app (op ⦋0⦌) (objectVertex (M i)).1)
      (l.app (op ⦋0⦌) (objectVertex N).1) := by
  refine IsTensorOf.map (p := ComoduleTuple.proj k H) hl ⟨ComposableArrows.mk₀ (tup M), fun i => ?_,
    ?_⟩
  · have := isStronglyCocartesian_projHom M i
    exact ⟨nerve.edgeMk (projHom M i),
      @isCoCartesianEdge_proj_mk₁ k _ H _ _ (tup M) _ _ (FinPtd.rho.{u + 1} n i) (projHom M i) this,
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  · let f : (toFinPtd k H).obj (tup M) ⟶ FinPtd.of.{u + 1} 1 := FinPtd.fold.{u + 1} n
    have hφ := isStronglyCocartesian_liftHom (X := tup M) f
    have hobj : liftObj (tup M) f =
        single (ComoduleComplex.tensor M (Koszul.fibre (FinPtd.fold.{u} n) (0 : Fin 1))) :=
      congrArg (ComoduleTuple.mk _) (funext fun j => by
        rw [Subsingleton.elim (α := Fin 1) j 0]
        rfl)
    let g : liftObj (tup M) f ⟶ single N := eqToHom hobj ≫ e.hom.1
    have hg : IsIso g := by
      have : IsIso e.hom.1 := ⟨e.inv.1, congrArg Subtype.val e.hom_inv_id,
        congrArg Subtype.val e.inv_hom_id⟩
      infer_instance
    have hgl : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g := by
      exact (IsHomLift.comp_eqToHom_lift_iff (toFinPtd k H) (𝟙 (FinPtd.of.{u + 1} 1)) e.hom.1
        hobj).2 e.hom.2
    let ψ : tup M ⟶ single N := liftHom (tup M) f ≫ g
    have hψl : (toFinPtd k H).IsHomLift f ψ := by
      have h := @IsHomLift.comp _ _ _ _ (toFinPtd k H) _ _ _ _ _ _ f (𝟙 _) (liftHom (tup M) f) g
        hφ.toIsHomLift hgl
      rwa [Category.comp_id] at h
    have hψ : (toFinPtd k H).IsStronglyCocartesian f ψ :=
      ((isUniversalArrow_of_isStronglyCocartesian hφ).comp
        (isUniversalArrow_of_isIso g)).isStronglyCocartesian hψl
    refine ⟨nerve.edgeMk ψ, isCoCartesianEdge_proj_mk₁ f ψ, ?_⟩
    exact ComposableArrows.ext₁ rfl rfl ((IsHomLift.fac' (toFinPtd k H) f ψ))

end ComoduleTuple

namespace IsDerivedRepresentationCategory

variable {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- A quasi-isomorphism of complexes gives isomorphic objects of the derived category. -/
theorem exists_iso_of_quasiIso (h : IsDerivedRepresentationCategory k H p l)
    {M N : ComoduleComplex k H} (f : point M ⟶ point N)
    (hf : QuasiIso ((toCochainFunctor k H).map f)) :
    ∃ z w : (underlying p : SSet.{u + 1}) _⦋0⦌, z.1 = l.app (op ⦋0⦌) (objectVertex M).1 ∧
      w.1 = l.app (op ⦋0⦌) (objectVertex N).1 ∧ Nonempty (hoObj z ≅ hoObj w) := by
  obtain ⟨l₀, h₀, -⟩ := id h
  obtain ⟨G, hG, hloc⟩ := h.exists_isLocalization l₀ h₀
  have hz : ∀ K : ComoduleComplex k H,
      (l₀.app (op ⦋0⦌) (objectVertex K)).1 = l.app (op ⦋0⦌) (objectVertex K).1 := fun K =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (objectVertex K)) h₀
  have hX : ∀ K : ComoduleComplex k H,
      G.obj (point K) = hoObj (l₀.app (op ⦋0⦌) (objectVertex K)) := fun K =>
    congrArg (fun a => a.left) (hG (𝟙 (point K)))
  have : IsIso (G.map f) := Localization.inverts G
    ((HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)).inverseImage
      (toCochainFunctor k H)) f hf
  have e := asIso (G.map f)
  exact ⟨_, _, hz M, hz N,
    ⟨eqToIso (hX M).symm ≪≫ e ≪≫ eqToIso (hX N)⟩⟩

end IsDerivedRepresentationCategory

section ZeroDifferential

variable {H : Type u} [CommRing H] [Bialgebra k H] {M : ComoduleComplex k H}

/-- Without a differential the cohomology in a degree is the piece. -/
theorem ComoduleComplex.nonempty_homology_iso_piece (hd : M.diff = 0) (i : ℤ) :
    Nonempty (M.toCochain.homology i ≅ M.piece (-i)) := by
  have h0 : ∀ a b, M.toCochain.d a b = 0 := fun a b => by
    by_cases hab : a + 1 = b
    · subst hab
      refine Comod.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
      exact (M.toCochainVal_d a u).trans (LinearMap.congr_fun hd _)
    · exact M.toCochain.shape a b hab
  exact ⟨(ShortComplex.LeftHomologyData.ofZeros (M.toCochain.sc i) (h0 _ _) (h0 _ _)).homologyIso⟩

/-- Without a differential homology vanishes in a degree only if the piece does. -/
theorem ComoduleComplex.deg_eq_bot_of_homologyVanishes (hd : M.diff = 0) {n : ℤ}
    (h : M.toDGModule.HomologyVanishes n) : M.deg n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨y, -, e⟩ := h ⟨hx, LinearMap.congr_fun hd x⟩
  exact e.symm.trans (LinearMap.congr_fun hd y)

end ZeroDifferential

variable {X : Type} [AddCommMonoid X]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
  {l : nerve (ComoduleTuple k (AddMonoidAlgebra k X)) ⟶ L}

namespace IsDerivedRepresentationCategory

/-- Every object is presented by a complex with zero differential, its cohomology. -/
theorem exists_isPresentedBy_diff_eq_zero
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    (y : (underlying p : SSet.{u + 1}) _⦋0⦌) :
    ∃ M, IsPresentedBy p l y M ∧ M.diff = 0 := by
  obtain ⟨M, -, z, hz, ⟨a⟩⟩ := h.exists_isPresentedBy y
  let K := M.toCochain
  let Z := HomologicalComplex.zeroDifferential (ComplexShape.up ℤ) K.homologyObjects
  have hK : QuasiIso (K.toInjectiveHomology ≫ (toCochainIso Z).hom) :=
    have := K.quasiIso_toInjectiveHomology
    inferInstance
  obtain ⟨z', w, hz', hw, ⟨b⟩⟩ := h.exists_iso_of_quasiIso _
    (quasiIso_map_preimage (toCochainFunctor k _) (x := point M) (y := point (ofCochain Z)) _ hK)
  obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
  refine ⟨ofCochain Z, ⟨h, w, hw, ⟨a ≪≫ b⟩⟩,
    DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_⟩
  exact (sumDiff_inSum Z i x).trans (map_zero (ComoduleComplex.inSum Z.X (i + 1)))

/-- A complex with zero differential and the cohomology of a weight line is a line in degree
zero. -/
theorem deg_eq_bot_of_iso (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    {M W : ComoduleComplex k (AddMonoidAlgebra k X)} (hd : M.diff = 0) {χ : X}
    (hW : W.IsWeightLine χ) {z w : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1 = l.app (op ⦋0⦌) (objectVertex M).1) (hw : w.1 = l.app (op ⦋0⦌) (objectVertex W).1)
    (e : Nonempty (hoObj z ≅ hoObj w)) :
    (∀ n : ℤ, n ≠ 0 → M.deg n = ⊥) ∧ Module.finrank k M.toComod.carrier = 1 := by
  have he : ∀ n, Nonempty (M.deg n ≃ₗ[k] W.deg n) := fun n => by
    obtain ⟨a⟩ := h.nonempty_homology_iso_of_iso hz hw e (-n)
    obtain ⟨b⟩ := M.nonempty_homology_iso_piece hd (-n)
    obtain ⟨c⟩ := W.nonempty_homology_iso_piece hW.1 (-n)
    rw [← neg_neg n]
    exact ⟨((Comod.forget k _).mapIso (b.symm ≪≫ a ≪≫ c)).toLinearEquiv⟩
  have hbot : ∀ n : ℤ, n ≠ 0 → M.deg n = ⊥ := fun n hn => by
    obtain ⟨φ⟩ := he n
    rw [← Submodule.subsingleton_iff_eq_bot, φ.toEquiv.subsingleton_congr,
      Submodule.subsingleton_iff_eq_bot]
    exact hW.deg_eq_bot hn
  have htop : M.deg 0 = ⊤ := by
    refine top_unique (M.isInternal.submodule_iSup_eq_top.symm.le.trans (iSup_le fun n => ?_))
    rcases eq_or_ne n 0 with rfl | hn
    · exact le_rfl
    · exact (hbot n hn).le.trans bot_le
  obtain ⟨φ⟩ := he 0
  refine ⟨hbot, ?_⟩
  rw [← hW.finrank_eq_one]
  exact ((LinearEquiv.ofTop _ htop).symm.trans
    (φ.trans (LinearEquiv.ofTop _ hW.deg_zero_eq_top))).finrank_eq

/-- **The invertible representations.**  A connective object with a connective inverse is
presented by a weight line. -/
theorem exists_isPresentedBy_isWeightLine (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (ComoduleTuple.proj k (AddMonoidAlgebra k X)) p l)
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    {y y' : (underlying p : SSet.{u + 1}) _⦋0⦌} (hy : y ∈ connectiveRepresentations p l)
    (hy' : y' ∈ connectiveRepresentations p l) {t : L _⦋0⦌} (ht : IsTensorOf p ![y.1, y'.1] t)
    (ht₀ : IsTensorOf p ![] t) :
    ∃ χ M, M.IsWeightLine χ ∧ IsPresentedBy p l y M := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨L, p, hp⟩
  have key : ∀ x ∈ connectiveRepresentations p l, ∃ M, (∃ z : (underlying p : SSet.{u + 1}) _⦋0⦌,
      z.1 = l.app (op ⦋0⦌) (objectVertex M).1 ∧ Nonempty (hoObj x ≅ hoObj z)) ∧ M.diff = 0 ∧
      ∀ n : ℤ, n < 0 → M.deg n = ⊥ := by
    rintro x ⟨M₀, ⟨-, z₀, hz₀, ⟨a₀⟩⟩, hv⟩
    obtain ⟨M, ⟨-, z, hz, ⟨a⟩⟩, hd⟩ := h.exists_isPresentedBy_diff_eq_zero x
    exact ⟨M, ⟨z, hz, ⟨a⟩⟩, hd, fun n hn => M.deg_eq_bot_of_homologyVanishes hd
      ((h.homologyVanishes_iff_of_iso hz₀ hz ⟨a₀.symm ≪≫ a⟩ n).1 (hv n hn))⟩
  obtain ⟨M, ⟨z, hz, ⟨a⟩⟩, hd, hneg⟩ := key y hy
  obtain ⟨M', ⟨z', hz', ⟨a'⟩⟩, hd', hneg'⟩ := key y' hy'
  let S := Koszul.fibre (FinPtd.fold.{u} 2) (0 : Fin 1)
  let T := ComoduleComplex.tensor ![M, M'] S
  obtain ⟨W, hW⟩ := exists_isWeightLine (k := k) (0 : X)
  obtain ⟨l₀, h₀, -⟩ := id h
  let o := fun K => l₀.app (op ⦋0⦌) (objectVertex K)
  have ho : ∀ K, (o K).1 = l.app (op ⦋0⦌) (objectVertex K).1 := fun K =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (objectVertex K)) h₀
  have hT : IsTensorOf p ![z.1, z'.1] (o T).1 := by
    rw [ho, hz, hz']
    refine (congrArg (fun v => IsTensorOf p v _) (funext fun i => ?_)).mp
      (ComoduleTuple.isTensorOf_app_of_iso hl (M := ![M, M']) (N := T) (Iso.refl _))
    fin_cases i <;> rfl
  have hW₀ : IsTensorOf p ![] (o W).1 := by
    rw [ho]
    have hu : (ComoduleComplex.tensor (p := 0)
        (![] : Fin 0 → ComoduleComplex k (AddMonoidAlgebra k X))
        (Koszul.fibre (FinPtd.fold.{u} 0) (0 : Fin 1))).IsWeightLine 0 := by
      have := IsWeightLine.tensor (k := k) (X := X) (M := ![]) (χ := ![])
        (S := Koszul.fibre (FinPtd.fold.{u} 0) (0 : Fin 1)) fun a => a.elim0
      rwa [Finset.sum_of_isEmpty] at this
    exact (congrArg (fun v => IsTensorOf p v _) (funext fun i => i.elim0)).mp
      (ComoduleTuple.isTensorOf_app_of_iso hl (hu.nonempty_point_iso hW).some)
  have hidx : (homotopyIndex p).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1 := by
    obtain ⟨w, -, e, he, hpe⟩ := id ht₀
    have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
    exact IsHomLift.codomain_eq (homotopyIndex p) (FinPtd.fold.{u + 1} 0) (Operators.edgeClass C e)
  obtain ⟨e₁⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := y) (y := y') ht hidx
  obtain ⟨e₂⟩ := nonempty_iso_unit_of_isTensorOf (C := C) ht₀ hidx
  obtain ⟨e₃⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := z) (y := z') hT
    (underlyingColour (C := C) (o T)).2
  obtain ⟨e₄⟩ := nonempty_iso_unit_of_isTensorOf (C := C) hW₀ (underlyingColour (C := C) (o W)).2
  let e : (underlyingColour (C := C) (o T)) ≅ underlyingColour (o W) :=
    e₃ ≪≫ MonoidalCategory.tensorIso ((underlyingToColours C).mapIso a.symm)
      ((underlyingToColours C).mapIso a'.symm) ≪≫ e₁.symm ≪≫ e₂ ≪≫ e₄.symm
  have hdT : T.diff = 0 := diff_tensor_eq_zero fun i _ => by fin_cases i <;> assumption
  obtain ⟨hbot, hrk⟩ := h.deg_eq_bot_of_iso hdT hW (ho T) (ho W)
    (by
      have := isEquivalence_underlyingToColours (C := C)
      exact ⟨(underlyingToColours C).preimageIso e⟩)
  obtain ⟨χ, hχ⟩ := exists_isWeightLine_factor (M := ![M, M']) (S := S)
    (fun i _ => by fin_cases i <;> assumption) (fun i _ => by fin_cases i <;> assumption)
    hbot hrk (a := 0) (mem_fibre.2 rfl)
  exact ⟨χ, M, hχ, h, z, hz, ⟨a⟩⟩

end IsDerivedRepresentationCategory

end SatakeTheory.RankOne.DerivedGeometry

end
