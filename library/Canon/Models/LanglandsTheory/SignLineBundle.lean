import Canon.DerivedGeometry.NegatedSheaves.Sanity
import Canon.DerivedGeometry.AmpleSheaf.Sanity
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.InvertibleSheaf
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PerfectDualisable
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.Operators.TensorIso

/-!
# A line bundle that is not trivial

On the de Rham prestack of the classifying prestack of the signs the twisted structure sheaf has
the algebra of each dg point as its value there, so it is a line bundle.  The loop of sign `-1`
over the ground ring acts on it by negation and on the structure sheaf by the identity, so the two
are not isomorphic.

## Main results

* `LanglandsStatement.SignLineBundle.isLineBundle_of_forall_value`: a sheaf with the values of
  the structure sheaf is a line bundle.
* `LanglandsStatement.SignLineBundle.exists_isLineBundle_not_iso`: some line bundle is not
  trivial.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack

namespace LanglandsStatement.SignLineBundle

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- A sheaf with the values of the structure sheaf at the dg points is connective and
dualisable. -/
theorem isConnectiveSheaf_and_isDualisable {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ y, (evaluation Y y).app (op ⦋0⦌) x.1 =
      (evaluation Y y).app (op ⦋0⦌) (structureSheaf Y).1) :
    IsConnectiveSheaf Y x ∧ IsDualisable (qcohProj Y) x := by
  refine ⟨fun y a i hi => ?_, ?_⟩
  · have hy : (evaluation Y y ≫ (DerivedGeometry.Mod _).ι).app (op ⦋0⦌) x.1 =
        (evaluation Y y ≫ (DerivedGeometry.Mod _).ι).app (op ⦋0⦌) (structureSheaf Y).1 :=
      congrArg Subtype.val (h y)
    revert a
    rw [hy]
    exact fun a => AmpleSheafSanity.isConnectiveSheaf_structureSheaf Y y a i hi
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) := quasicategory_dgPoints Y
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  refine familyOver.isDualisable_of_forall_value (isCoCartesianFamily_moduleFamilyProj k)
    (D := fun y => ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩)
    (t := fun y => (DerivedGeometry.Mod ((dgPoints.algebra Y).app _ y)).ι) (fun y => isPullback_mod _) x
    fun y w hw => ?_
  have key : ∀ {v : (DGAlgebra k) _⦋0⦌} (w : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
      ((DerivedGeometry.Mod v).ι.app (op ⦋0⦌) w.1) = (unitSection k).app (op ⦋0⦌) v →
        IsDualisable (modProj v) w := by
    intro v w hw
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    obtain rfl : w = moduleObject R (SemifreeModule.unit R.1.obj) :=
      Subtype.ext (Subtype.ext (hw.trans ((CoherentNerve.eq_ofNerve_zero _).trans rfl)))
    have : Finite (SemifreeModule.unit R.1.obj).basis := inferInstanceAs (Finite PUnit.{u + 1})
    exact isDualisable_of_finite _
  refine key w (hw.trans ?_)
  have hx := congrArg Subtype.val (h y)
  exact (InfinityCat.coCartesianSectionsEval_app_vertex _ _ y x.1).trans
    (((evaluation_eq_section Y y x.1).symm.trans hx).trans (evaluation_structureSheaf Y y))

/-- **A sheaf with the values of the structure sheaf at the dg points is a line bundle.** -/
theorem isLineBundle_of_forall_value {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ y, (evaluation Y y).app (op ⦋0⦌) x.1 =
      (evaluation Y y).app (op ⦋0⦌) (structureSheaf Y).1) : IsLineBundle Y x := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  obtain ⟨hc, hd⟩ := isConnectiveSheaf_and_isDualisable h
  obtain ⟨x', ⟨e⟩⟩ := exists_tensorInverse_of_forall hq hv hd fun y =>
    ⟨eqToIso (congrArg hoObj (Subtype.ext (h y)))⟩
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  refine ⟨hc, x', fun y a i hi => ?_, (structureSheaf Y).1,
    (InfinityCat.Operators.isTensorOf_pair_iff (C := C)).2 ⟨e.symm⟩,
    (AmpleSheafSanity.isTensorOf_empty_iff _ _).2 (isUnitVertex_structureSheaf Y)⟩
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩
  have hF := isSymMonFunctor_evaluation hq Y y
  let G := homotopyColours (C := C) (D := D) hF
  let g := InfinityCat.underlyingMap (evaluation Y y) hF.1
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((isUnitVertex_structureSheaf Y).isUnitObject (isSymmetricMonoidal_qcohProj hq Y))
  let u₀ := underlyingColoursIso (C := C) (D := D) hF
  -- at `y` the sheaf is the unit, so its inverse is too
  let j : G.obj (objColour x) ≅ 𝟙_ _ :=
    (u₀.app (hoObj x)).symm ≪≫
      (underlyingToColours D).mapIso (eqToIso (congrArg hoObj (Subtype.ext (h y)) :
        hoObj (g.app _ x) = hoObj (g.app _ (structureSheaf Y)))) ≪≫
      u₀.app (hoObj (structureSheaf Y)) ≪≫ G.mapIso i₀ ≪≫ (Functor.Monoidal.εIso G).symm
  let j' : G.obj (objColour x') ≅ G.obj (objColour (structureSheaf Y)) :=
    (λ_ _).symm ≪≫ (j.symm ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso G _ _ ≪≫ G.mapIso e
  have := isEquivalence_underlyingToColours D
  let l : hoObj (g.app _ x') ≅ hoObj (g.app _ (structureSheaf Y)) :=
    (underlyingToColours D).preimageIso
      (u₀.app (hoObj x') ≪≫ j' ≪≫ (u₀.app (hoObj (structureSheaf Y))).symm)
  exact forall_tupleOf_of_retract (x := g.app _ x') (y := g.app _ (structureSheaf Y))
    ⟨l.hom, l.inv, l.hom_inv_id⟩ (fun M => M.HomologyVanishes i)
    (fun g h hgh hN => hN.of_maps g h hgh)
    (fun b => AmpleSheafSanity.isConnectiveSheaf_structureSheaf Y y b i hi) a

open NegatedSheavesSanity in
/-- Over the ground ring there is a loop of sign `-1` with one end. -/
theorem exists_isSignLoop_loop (k : Type u) [CommRing k] :
    ∃ e : (dgPoints (signPrestack k).deRham : SSet.{u + 1}) _⦋1⦌, IsSignLoop e ∧
      (dgPoints (signPrestack k).deRham : SSet.{u + 1}).δ 0 e =
        (dgPoints (signPrestack k).deRham : SSet.{u + 1}).δ 1 e ∧
      (dgPoints.algebra _).app _ e = (DGAlgebra k).σ 0 (algebraVertex (groundSemifree k)) := by
  let a := algebraVertex (groundSemifree k)
  let α := (toAnimated k).app _ a
  let A : ComposableArrows (CommAlgCat.{u} k) 0 :=
    (animatedAlgebras.reducedPiZero k).app _ α
  let b : (signPrestack k).obj := ⟨A.obj 0, PUnit.unit⟩
  let f : b ⟶ b := ⟨𝟙 _, ⟨-1⟩, rfl⟩
  have h1 : (signPrestack k).pointsProjection.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (animatedAlgebras.reducedPiZero k).app _ ((animatedAlgebras k : SSet.{u + 1}).σ 0 α) := by
    rw [SSet.σ_naturality_apply]
    refine Eq.trans ?_ ((congrArg ((nerve (CommAlgCat.{u} k)).σ 0)
      (ComposableArrows.ext₀ rfl : A = ComposableArrows.mk₀ (A.obj 0))).trans
        (nerve.σ₀_mk₀_eq _)).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨⟨(⟨(ComposableArrows.mk₁ f, (animatedAlgebras k : SSet.{u + 1}).σ 0 α), h1⟩,
    (DGAlgebra k).σ 0 a), (SSet.σ_naturality_apply (toAnimated k) (0 : Fin 1) a).symm⟩,
    ⟨(dif_pos (Fin.zero_le (1 : Fin 2))).trans rfl, _, rfl⟩, ?_, rfl⟩
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) ?_)) ?_)
  · exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) α).trans
      (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) α).symm
  · exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a).trans
      (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm

open NegatedSheavesSanity in
/-- **Some line bundle is not trivial**: the twisted structure sheaf of the signs. -/
theorem exists_isLineBundle_not_iso (k : Type u) [CommRing k] [Algebra ℚ k] [Nontrivial k] :
    ∃ (Z : Prestack k) (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌),
      IsLineBundle Z F ∧ IsEmpty (hoObj F ≅ hoObj (structureSheaf Z)) := by
  obtain ⟨F, hF, hval⟩ := exists_negated_free_of_rank_one (k := k)
  let Z := (signPrestack k).deRham
  refine ⟨Z, F, isLineBundle_of_forall_value fun y => ?_, ⟨fun i => ?_⟩⟩
  · obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Z).app _ y)
    have hu : RanContractible.coefficientTuple (SemifreeModule.unit (groundAlgebra k).obj) R =
        DerivedGeometry.unitTuple R := by
      refine congrArg (fun M : SemifreeModule R.1.obj =>
        (⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k)) ?_
      simp only [RanContractible.coefficients, SemifreeModule.baseChange, SemifreeModule.unit,
        SemifreeModule.free, Finsupp.mapRange_zero]
    refine Subtype.ext ?_
    refine (evaluation_eq_section Z y F.1).trans ?_
    refine ((CoherentNerve.eq_ofNerve_zero _).trans ?_).trans
      (CoherentNerve.eq_ofNerve_zero _).symm
    refine congrArg (fun X => (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)
      (ComposableArrows.mk₀ X)) (((hval y R hR.symm).trans hu).trans ?_)
    refine ((congrArg tupleOf (evaluation_structureSheaf Z y)).trans ?_).symm
    rw [← hR]
    exact tupleOf_unitSection _
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Z, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z⟩
  obtain ⟨g, hg⟩ := InfinityCat.Operators.exists_isInvertibleEdge_of_iso (C := C) i
  have : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  obtain ⟨e, he, hloop, halg⟩ := exists_isSignLoop_loop k
  obtain ⟨σ, hσ, h2, h1, h0⟩ := IsNegatedBy.of_isInvertibleEdge g
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 hg) hloop
    ((vertex_mem_fullSubcomplex_iff _).1 hF e he)
  -- on the structure sheaf the loop acts by the identity
  have hs : sectionMap Z (structureSheaf Z) = dgPoints.algebra Z ≫ unitSection k :=
    (homVertexEquiv _ _).symm_apply_apply _
  have he' : (sectionMap Z (structureSheaf Z)).app _ e =
      (moduleFamily k).σ 0 ((unitSection k).app _ (algebraVertex (groundSemifree k))) := by
    rw [hs, NatTrans.comp_app_apply, halg, SSet.σ_naturality_apply]
  have hy : (sectionMap Z (structureSheaf Z)).app _ ((dgPoints Z : SSet.{u + 1}).δ 1 e) =
      (unitSection k).app _ (algebraVertex (groundSemifree k)) := by
    rw [SSet.δ_naturality_apply, he']
    exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
  have hv : (unitSection k).app (op ⦋0⦌) (algebraVertex (groundSemifree k)) =
      tupleVertex (NegatedSheavesSanity.unitTuple k) := CoherentNerve.eq_ofNerve_zero _
  rw [he'] at h2
  rw [hy] at h1 h0
  rw [hv] at h1 h0 h2
  exact not_isNegationEdge_id (k := k) _ ⟨σ, hσ, h2, h1, h0⟩

end LanglandsStatement.SignLineBundle

end
