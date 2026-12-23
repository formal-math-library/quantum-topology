import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Proofs.PolynomialPointLoops
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.HomotopyGroups.DiscreteEdges

/-!
# Self-intersections of points of polynomial affine prestacks over discrete algebras

Over an ordinary algebra `T` a cycle of degree zero with forms is a constant, so the maps out of a
polynomial algebra into `T` form a discrete space and the loops of a polynomial affine prestack are
contractible there.  Hence the fibre product by paths with itself of a point of such a prestack has
weakly contractible fibres over all discrete algebras.

## Main results

* `DerivedGeometry.isWeakEquivalence_toUnit_loops_spec_ofAlgebra`
* `DerivedGeometry.isWeakEquivalence_toUnit_algebraFibre_pathFibreProduct_self`
-/

universe u

open CategoryTheory Opposite Simplicial Limits MonoidalCategory CartesianMonoidalCategory
open InfinityCat SimplicialCategory

noncomputable section

namespace SatakeTheory.RankOne.HigherCat

open _root_.HigherCat

/-- **Loops in a space whose simplices are determined by their first vertices are
contractible.** -/
theorem isWeakEquivalence_toUnit_loops_of_injective_vertex {M : SSet.{u}}
    (hM : ∀ n, Function.Injective (M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op))
    (y : Δ[0] ⟶ M) : IsWeakEquivalence (toUnit (hoPullback y y)) := by
  have hpt : ∀ {K : SSet.{u}} (a b : K ⟶ Δ[0]), a = b :=
    fun a b => SSet.stdSimplex.isTerminalObj₀.hom_ext a b
  -- maps into `M` are determined on vertices
  have hmap : ∀ {K : SSet.{u}} (f g : K ⟶ M), (∀ v, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) →
      f = g := fun {K} f g h => by
    ext d σ
    induction d using Opposite.rec with | _ d => ?_
    induction d using SimplexCategory.rec with | _ n => ?_
    exact hM n ((NatTrans.naturality_apply f _ σ).symm.trans
      ((h _).trans (NatTrans.naturality_apply g _ σ)))
  have h₀ : ∀ (K : SSet.{u}) (φ ψ : K ⟶ hoPullback y y), φ = ψ := fun K φ ψ => by
    refine hoPullback.hom_ext (hpt _ _) (hpt _ _) (MonoidalClosed.uncurry_injective ?_)
    refine hmap _ _ fun v => ?_
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, v.1 = SSet.stdSimplex.obj₀Equiv.symm i :=
      ⟨_, (SSet.stdSimplex.obj₀Equiv.symm_apply_apply v.1).symm⟩
    have hv : v = (pathSpace.incl K i).app (op ⦋0⦌) v.2 := Prod.ext hi rfl
    have key : ∀ χ : K ⟶ hoPullback y y,
        pathSpace.incl K i ≫ MonoidalClosed.uncurry (χ ≫ hoPullback.path y y) =
          SSet.stdSimplex.isTerminalObj₀.from K ≫ y := fun χ => by
      rw [← pathSpace.comp_ev, Category.assoc]
      fin_cases i
      · change χ ≫ hoPullback.path y y ≫ pathSpace.ev M 0 = _
        rw [← hoPullback.condition₀, ← Category.assoc, hpt (χ ≫ _) _]
      · change χ ≫ hoPullback.path y y ≫ pathSpace.ev M 1 = _
        rw [← hoPullback.condition₁, ← Category.assoc, hpt (χ ≫ _) _]
    rw [hv]
    have e := NatTrans.congr_app ((key φ).trans (key ψ).symm) (op ⦋0⦌)
    rw [NatTrans.comp_app, NatTrans.comp_app] at e
    have e' := ConcreteCategory.congr_hom e v.2
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e'
    exact e'
  have : IsIso (toUnit (hoPullback y y)) := by
    refine Limits.isIso_of_isTerminal (IsTerminal.ofUniqueHom
      (fun K => SSet.stdSimplex.isTerminalObj₀.from K ≫
        hoPullback.lift (f := y) (g := y) (a := 𝟙 _) (b := 𝟙 _) rfl)
      fun K m => h₀ K _ _) isTerminalTensorUnit _
  exact isWeakEquivalence_of_isIso _

end SatakeTheory.RankOne.HigherCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Maps out of a polynomial algebra into an ordinary algebra with forms are constant.** -/
theorem injective_vertex_mapsUnderForms_ofAlgebra (n : ℕ) (T : Type u) [CommRing T] [Algebra k T]
    (m : ℕ) : Function.Injective ((mapsUnderForms (polynomialDGAlgebra k n).1
      (CommDGAlgCat.ofAlgebra k T) : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op) := by
  intro φ ψ h
  let S := CommDGAlgCat.ofAlgebra k T
  let E := mapsUnderFormsEquiv (polynomialDGAlgebra k n).1 S
  let c := (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op
  refine (E (op ⦋m⦌)).injective
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
  have h' : E (op ⦋m⦌) φ ≫ (tensorForms _).map c = E (op ⦋m⦌) ψ ≫ (tensorForms _).map c :=
    ((mapsUnderFormsEquiv_map c φ).symm.trans (congrArg (E (op ⦋0⦌)) h)).trans
      (mapsUnderFormsEquiv_map c ψ)
  obtain ⟨a, ha⟩ := (bijective_constCycle_ofAlgebra T (op ⦋m⦌)).2
    ⟨_, CommDGAlgCat.mem_zeroCycles_of_hom (E (op ⦋m⦌) φ) x⟩
  obtain ⟨b, hb⟩ := (bijective_constCycle_ofAlgebra T (op ⦋m⦌)).2
    ⟨_, CommDGAlgCat.mem_zeroCycles_of_hom (E (op ⦋m⦌) ψ) x⟩
  have ha' := (congrArg Subtype.val ha).symm.trans (val_constCycle _ _)
  have hb' := (congrArg Subtype.val hb).symm.trans (val_constCycle _ _)
  have e : constForms S (op ⦋0⦌) a.1 = constForms S (op ⦋0⦌) b.1 := by
    rw [← formsAlgMap_constForms _ c a.1, ← formsAlgMap_constForms _ c b.1, ← ha', ← hb']
    exact congrArg (fun f : _ ⟶ (tensorForms S).obj (op ⦋0⦌) => f.hom.toAlgHom x) h'
  exact ha'.trans ((congrArg _ (injective_constForms _ _ e)).trans hb'.symm)

variable {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}

/-- **Loops of a polynomial affine prestack over an ordinary algebra are contractible.** -/
theorem isWeakEquivalence_toUnit_loops_spec_ofAlgebra
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (e : C ≃ₐ[k] MvPolynomial (Fin n) k)
    (T : Type u) [CommRing T] [Algebra k T]
    (y : Δ[0] ⟶ algebraFibre (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)).obj
      (CommDGAlgCat.ofAlgebra k T)) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨_, h, hh⟩ := exists_isWeakEquivalence_spec_polynomial hT e
    (A := CommDGAlgCat.ofAlgebra k T) fun i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne ha
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)).2
    (resolvedPoint (CommDGAlgCat.ofAlgebra k T))
  exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hh
    (fun z => HigherCat.isWeakEquivalence_toUnit_loops_of_injective_vertex
      (fun m a b hab => ULift.ext _ _
        (injective_vertex_mapsUnderForms_ofAlgebra n T m (congrArg ULift.down hab))) z) y

variable {X T Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Contractibility over the dg algebras of ordinary algebras gives it over discrete ones. -/
theorem isWeakEquivalence_toUnit_algebraFibre_of_ofAlgebra (hX : SSet.leftFibrations X.hom)
    (h : ∀ R : CommAlgCat.{u} k,
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre X (CommDGAlgCat.ofAlgebra k R))))
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B)) := by
  have := animatedAlgebras.quasicategory k
  have hid : SSet.leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  refine (isWeakEquivalence_toUnit_algebraFibre_iff B).2
    (isWeakEquivalence_fibre_resolvedPoint_of_discrete hX hid _ (fun R => ?_) hB)
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).exists_edge
    (nerveEquiv.symm R)
  refine (SSet.isWeakEquivalence_fibre_iff_of_isInvertibleEdge hX hid _ (Over.w _) e he).1 ?_
  refine (congrArg (fun v => HigherCat.IsWeakEquivalence (SSet.overFibreMap
    (Over.homMk X.hom : X ⟶ Over.mk (𝟙 _)) v)) ?_).mpr
    ((isWeakEquivalence_toUnit_algebraFibre_iff (CommDGAlgCat.ofAlgebra k R)).1 (h R))
  exact congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₀ rfl)

/-- **The self-intersection of a point has contractible fibres where the loops are
contractible.** -/
theorem isWeakEquivalence_toUnit_algebraFibre_pathFibreProduct_of_loops
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom)
    (hY : SSet.leftFibrations Y.hom) (o : T ⟶ Y) (A : CommDGAlgCat.{u} k)
    (h : ∀ y : Δ[0] ⟶ algebraFibre Y A,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y))) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct o o) A)) := by
  let s : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const (resolvedPoint A)
  have hTA : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (pullback.snd T.hom s) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom s) hT
  obtain ⟨t, -, ht⟩ := exists_lift_of_rlp_mono hTA (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (𝟙 Δ[0]) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have := animatedAlgebras.quasicategory k
  have := kanComplex_fibre_of_leftFibration (SSet.leftFibrations.of_rlp_monomorphisms hT)
    (resolvedPoint A)
  have := kanComplex_fibre_of_leftFibration hY (resolvedPoint A)
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have htw : HigherCat.IsWeakEquivalence t := by
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_rlp_monomorphisms hTA) ?_
    rw [ht]
    exact HigherCat.isWeakEquivalence_id _
  let f := SSet.pullbackFibreMap o.left (Over.w o) s
  have hmap := HigherCat.isWeakEquivalence_hoPullback_map htw htw
    (f' := t ≫ f) (g' := t ≫ f) (f := f) (g := f) (Category.comp_id _) (Category.comp_id _)
  have hu : HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback f f)) :=
    HigherCat.IsWeakEquivalence.of_comp_left hmap
      ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp (h (t ≫ f)))
  exact (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp
    ((HigherCat.isWeakEquivalence_of_isIso
      (pathFibreProduct.toFibreHoPullback o o (resolvedPoint A))).comp hu)

/-- **The self-intersection of a point of a polynomial affine prestack has contractible fibres
over discrete algebras.** -/
theorem isWeakEquivalence_toUnit_algebraFibre_pathFibreProduct_self
    (hk : InfinityCat.IsEquivalence (toAnimated k)) (e : C ≃ₐ[k] MvPolynomial (Fin n) k)
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom)
    (o : T ⟶ (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)).obj)
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct o o) B)) :=
  isWeakEquivalence_toUnit_algebraFibre_of_ofAlgebra
    (pathFibreProduct.leftFibrations_hom o o (SSet.leftFibrations.of_rlp_monomorphisms hT)
      (SSet.leftFibrations.of_rlp_monomorphisms hT)
      (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)).2)
    (fun R => isWeakEquivalence_toUnit_algebraFibre_pathFibreProduct_of_loops hT
      (Prestack.Spec _).2 o _ (isWeakEquivalence_toUnit_loops_spec_ofAlgebra hk e R)) hB

end SatakeTheory.RankOne.DerivedGeometry

end
