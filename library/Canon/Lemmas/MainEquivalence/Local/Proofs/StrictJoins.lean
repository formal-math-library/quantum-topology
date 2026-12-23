import Canon.Lemmas.MainEquivalence.Local.Proofs.LocalColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.PairCrystals
import Canon.Lemmas.MainEquivalence.Local.Proofs.StrictProducts
import Canon.Lemmas.MainEquivalence.Local.ShiftedStrata
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.ValueHomology
import Canon.Lemmas.SatakeTheory.Existence.Representations.SimpleMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfJoins
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Joins of strict values

Let a functor of one label have strict values in sheaves on the local Hecke spaces.  At the trivial
chains its values have no homology in positive degrees at the points over fields, and the value at
an irreducible object other than the unit has none in degree zero.  So a join of values over several
labels, one of them of the latter kind, has the bound at the trivial chains even after a shift:
where the labels are apart it is an external product with a strict factor, and its other strata are
supported on diagonals.

## Main results

* `SatakeTheory.MainEquivalence.HasStrictValues.triviallyCoconnective_value`: all values.
* `SatakeTheory.MainEquivalence.HasStrictValues.trivialCoaisle_shift_of_isValueJoin`: joins of values.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry LanglandsStatement SSet LanglandsTheory
  InfinityCat FactorisationOperad TensorCat
open DerivedGeometry.Prestack
open LanglandsTheory.CrystalPoint (dgPoint)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

/-- Steps that go to separate labels, one to each, are joined apart. -/
theorem joinsApart_of_existsUnique {p : ℕ} {Z : FactorisationOperad.{u + 1}} (hZ : IsSeparate Z)
    {f : steps p ⟶ Z} (hf : ∀ y, ∃! x, GoesTo f x y) (c : Fin Z.index.card) :
    JoinsApart (LocalHecke.toOutputIdentity c f) :=
  joinsApart_toOutputPart (ρ := ⟨_, Z, f, c⟩) fun {j a b} ha hb => by
    have hc := f.hecke_of_meets ha.2.choose ha.1
    have key {a : Fin p} (ha : Meets f.index f.label c j a) :
        GoesTo f ⟨⟨a, rfl⟩, (0 : Fin 1)⟩ ⟨⟨c, hc⟩, j⟩ :=
      (stepTarget_eq_iff f).1 ((meets_iff_stepTarget f hZ hc j).1 ha)
    exact congrArg (fun x => x.1.1) ((hf ⟨⟨c, hc⟩, j⟩).unique (key ha) (key hb))

/-- Each label of a colour comes from one of the steps that are joined. -/
theorem existsUnique_goesTo_joinSteps {n : ℕ} {o : Equiv.Perm (Fin (n + 1))}
    (y : HeckeLabel (single (FactorisationColour.whole.{u + 1} n true))) :
    ∃! x, GoesTo (joinSteps n o) x y := by
  obtain ⟨⟨b, hb⟩, j⟩ := y
  refine ⟨⟨⟨j, rfl⟩, (0 : Fin 1)⟩, ⟨congrArg some (Subsingleton.elim (α := Fin 1) 0 b), rfl⟩, ?_⟩
  exact fun _ ⟨_, h⟩ =>
    Sigma.ext (Subtype.ext h) (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}

/-- Units on chains over a colour have no homology in positive degrees at the trivial chains. -/
theorem triviallyCoconnective_of_isChainUnit {Y : FactorisationOperad.{u + 1}}
    {r : Fin Y.index.card} {A : StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) Y)}
    (hA : IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as)) :
    triviallyCoconnective hL hH Y r A := fun w hw n hn => by
  obtain ⟨e⟩ := nonempty_iso_of_isChainUnit hA
  let _ : Field w.alg := hw.toField
  exact (forall_homologyVanishes_iff_of_hoObj_iso e (dgPoint w) n).2
    (homologyVanishes_of_isTensorOf (isFieldAlgebra_resolvedAlgebra w.alg)
      (CrystalPoint.algebra_dgPoint w) (m := 0) (a := Fin.elim0)
        (isTensorOf_iff_sheafClass.2 ((sheafClass_structureSheaf _).trans (by simp)))
          (fun j => j.elim0) hn)

/-- **Strict values** have no homology in positive degrees at the trivial chains. -/
theorem HasStrictValues.triviallyCoconnective_value (hF : HasStrictValues hL hH hq F)
    [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]
    [PreservesFiniteCoproducts F.toFiber] {V : C} {A}
    (i : F.toFunctor.obj V ≅ ((localRealisation hL hH hq).incl _).obj A)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    triviallyCoconnective hL hH (steps 1) (0 : Fin 1) A := by
  let p := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  have := quasicategory_of_innerFibration p
  let J : StableHomotopy (isStableCategory_fibreQCat _ _ (steps.{u + 1} 1)) ⥤
    (indexFunctor p).Fiber (steps 1) := fibreToFiber p (nerveEquiv.symm (steps 1))
  have : J.IsEquivalence := isEquivalence_fibreToFiber p (nerveEquiv.symm (steps 1))
  let T := F.toFiber ⋙ J.inv
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : PreservesFiniteCoproducts T := ⟨fun n => inferInstance⟩
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  have : T.Additive := T.additive_of_preservesBinaryBiproducts
  let M := localRealisation hL hH hq
  let j (V : C) : F.toFunctor.obj V ≅ (M.incl (steps 1)).obj (T.obj V) :=
    Functor.Fiber.fiberInclusion.mapIso (J.asEquivalence.counitIso.app (F.toFiber.obj V)).symm
  have hj (V : C) : (indexFunctor p).IsHomLift (𝟙 (steps 1)) (j V).hom :=
    (J.asEquivalence.counitIso.app (F.toFiber.obj V)).inv.2
  obtain ⟨e, -⟩ := M.exists_iso_of_isStronglyCocartesian (f := 𝟙 (steps 1)) (j V).hom
    (.of_isIso _ _ _) i.hom (.of_isIso _ _ _)
  refine .of_iso (fun w hw n hn => ?_) e
  obtain ⟨h, hh, -, hv⟩ := CoarseFunctor.exists_valueHomology (dgPoint w) n
  have := (isExactFunctor_trivialCrystalHo hL hH (steps 1) (0 : Fin 1)).additive
  let G := T ⋙ trivialCrystalHo hL hH (steps 1) (0 : Fin 1) ⋙ h
  have key {U : C} [Simple U] : IsZero (G.obj U) := by
    refine (hv _).2 ?_
    by_cases hU : Nonempty (U ≅ 𝟙_ C)
    · obtain ⟨e⟩ := hU
      exact (triviallyCoconnective_of_isChainUnit (hF.unit _ (j (𝟙_ C)) (hj _))).of_iso
        (T.mapIso e.symm) w hw n hn
    · exact triviallyCoconnective_shift_iff.1
        (hF.simple U (not_nonempty_iff.1 hU) _ (j U) (hj U)) w hw n (by lia)
  obtain ⟨d⟩ := nonempty_decomposition_out k V
  refine (hv _).1 ((IsZero.iff_id_eq_zero (G.obj V)).2 ?_)
  rw [← G.map_id, ← d.total, G.map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [G.map_comp, (key (U := (d.idx i).out)).eq_zero_of_tgt (G.map _), zero_comp]

/-- **Joins of strict values**, one of them at an irreducible object other than the unit, have the
bound at the trivial chains even after a shift. -/
theorem HasStrictValues.trivialCoaisle_shift_of_isValueJoin (hF : HasStrictValues hL hH hq F)
    [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [PreservesFiniteCoproducts F.toFiber]
    (hF𝒬 : ∀ V, halfTwisted k H X (F.toFunctor.obj V)) {n : ℕ} {o : Equiv.Perm (Fin (n + 1))}
    {V : Fin (n + 1) → C} {i₀ : Fin (n + 1)} [Simple (V i₀)] (hV : IsEmpty (V i₀ ≅ 𝟙_ C))
    {J : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (single (FactorisationColour.whole n true)))}
    (hJ : F.IsValueJoin V (joinSteps n o) (((localRealisation hL hH hq).incl _).obj J)) :
    trivialCoaisle hL hH (single (FactorisationColour.whole n true)) (J⟦(1 : ℤ)⟧) := by
  let M := localRealisation hL hH hq
  have h := hasColourStrata_sheafTransport (localLabelledSpace (X := X) hL hH) hq
  have hv (V : C) : ∃ A, (M.incl (steps 1)).obj A = F.toFunctor.obj V ∧
      triviallyCoconnective hL hH (steps 1) (0 : Fin 1) A := by
    obtain ⟨v, hv⟩ := Truncated.HomotopyCategory.mk_surjective (F.toFunctor.obj V)
    let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (steps 1)) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨v, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective ((congrArg (indexFunctor _).obj
        hv).trans ((F.obj_toFunctor V).trans (Equiv.apply_symm_apply _ _).symm)))⟩
    exact ⟨hoObj x, hv, hF.triviallyCoconnective_value (eqToIso hv.symm)
      (IsHomLift.eqToHom_domain_lift_id hv.symm (F.obj_toFunctor V))⟩
  obtain ⟨T, a, hT, ha⟩ := hJ
  obtain ⟨B, φ, hφ⟩ := M.exists_iso T hT.1
  choose π hπ using hT.2
  choose θ hθ e using fun r => M.exists_iso_transport hφ (hπ r)
  have hπ' (r) := isStronglyCocartesian_comp (.of_isIso _ (𝟙 _) φ.inv) (hπ r)
    (Category.id_comp _).symm
  have hB : halfTwisted k H X ((M.incl (steps (n + 1))).obj B) :=
    (isTupleClass_halfTwisted hH).tuple (M.obj_incl B) hπ' fun r => hF𝒬 (V r)
  have hm (r : Fin (n + 1)) : triviallyCoconnective hL hH (steps (n + 1)) r B :=
    triviallyCoconnective_of_restrictsTo (Z := steps 1) hq
      (restrictsTo_positionMap (steps (n + 1)) r) fun s =>
        (Subsingleton.elim (α := Fin 1) 0 s) ▸ hF.triviallyCoconnective_value (θ r) (hθ r)
  have hm₀ : triviallyCoconnective hL hH (steps (n + 1)) i₀ (B⟦(1 : ℤ)⟧) := by
    have hr := restrictsTo_positionMap (steps.{u + 1} (n + 1)) i₀
    obtain ⟨j⟩ := (h.isExact hr.toIsUnaryMap).nonempty_shiftIso B
    refine triviallyCoconnective_of_restrictsTo (Z := steps 1) hq hr fun s => ?_
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 s
    exact (hF.simple (V i₀) hV _ (θ i₀) (hθ i₀)).of_iso j.symm
  obtain ⟨U, r, hr⟩ := exists_restrictsTo (single.{u + 1} (FactorisationColour.whole n true))
    (0 : Fin 1) le_rfl bot_le
  refine (isCoaisle_trivialCoaisle hq).shift_of_strata h
    (fun a' => Subsingleton.elim (α := Fin 1) _ _) hr (fun {U r} hr hU => ?_) ?_
  · obtain ⟨c, hc, hc'⟩ := hU
    exact valueJoins_le_trivialCoaisle_of_values hq hF𝒬 hv (fun b => hc b ▸ hc') _
      ⟨n + 1, V, joinSteps n o ≫ r, T, a ≫ (M.push r).app J, hT,
        isStronglyCocartesian_comp ha (M.isStronglyCocartesian r J) rfl⟩
  · obtain ⟨c, hc, hc'⟩ := hr.exists_isSeparateAt
    obtain ⟨i, -⟩ := M.exists_iso_of_isStronglyCocartesian _
      (M.isStronglyCocartesian (joinSteps n o ≫ r) B) _
      (isStronglyCocartesian_comp (.of_isIso _ (𝟙 _) φ.inv) (isStronglyCocartesian_comp ha
        (M.isStronglyCocartesian r J) rfl) (Category.id_comp _).symm)
    refine trivialCoaisle_of_triviallyCoconnective fun c' => .of_iso
      (triviallyCoconnective_shift_transport hq (f := joinSteps n o ≫ r) (joinsApart_of_existsUnique
        (fun b => hc b ▸ hc') (existsUnique_goesTo_comp existsUnique_goesTo_joinSteps
          hr.existsUnique_goesTo) c') hB (fun r _ => hm r) (r₀ := i₀) ?_ hm₀)
            ((shiftFunctor _ (1 : ℤ)).mapIso i)
    obtain ⟨s, hs, hsu, -, -⟩ := hr.exists_label
    obtain rfl := hsu c'
    exact hs

end SatakeTheory.MainEquivalence
