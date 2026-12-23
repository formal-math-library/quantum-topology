import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorSigns
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts

/-!
# The half-twisted line of a trivialised line

The product of a half-twisted D-module with one of the prestack is half-twisted, and the product of
two half-twisted D-modules comes from the prestack if the line is trivialised.  So there is then a
half-twisted D-module that is its own inverse.

## Main results

* `SatakeTheory.Tori.mem_halfTwisted_of_sheafClass_eq_mul`: products with D-modules of the prestack.
* `SatakeTheory.Tori.sheafClass_mul_sheafClass_of_halfTwisted`: products of half-twisted D-modules.
* `SatakeTheory.Tori.exists_halfTwistedLine`: the half-twisted line.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- The factors and the product of a pair of sheaves whose classes multiply. -/
theorem exists_tensorEdges {Y : Prestack k} {A B M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass M = sheafClass A * sheafClass B) :
    ∃ (s : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌) (π : ∀ i, SSet.Edge s (![A, B] i).1)
      (θ : SSet.Edge s M.1),
      (∀ i, IsCoCartesianEdge (qcohProj Y) (π i).edge ∧
        (qcohProj Y).app _ (π i).edge = (NFin.rho.{u + 1} 2 i).edge) ∧
      IsCoCartesianEdge (qcohProj Y) θ.edge ∧
        (qcohProj Y).app _ θ.edge = (NFin.fold.{u + 1} 2).edge := by
  obtain ⟨s, hs, θ, hθ⟩ := (Operators.isTensorOf_pair_iff
    (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcoh Y⟩)).2 (sheafClass_eq_mul_iff.1 h)
  have hs' : ∀ i, ∃ e : SSet.Edge s (![A, B] i).1, IsCoCartesianEdge (qcohProj Y) e.edge ∧
      (qcohProj Y).app _ e.edge = (NFin.rho.{u + 1} 2 i).edge := Fin.forall_fin_two.2 ⟨hs 0, hs 1⟩
  choose π hπ using hs'
  exact ⟨s, π, θ, hπ, hθ⟩

/-- **The product of a half-twisted D-module with one of the prestack** is half-twisted. -/
theorem mem_halfTwisted_of_sheafClass_eq_mul
    {F M : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ (halfTwisted L).obj (op ⦋0⦌)) (c : SheafClasses X.deRham)
    (hM : sheafClass M = sheafClass F * pullbackClass (deRhamMap (squareRootGerbeProj L)) c) :
    M ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  obtain ⟨K, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass] at hM
  obtain ⟨s, π, θ, hπ, hθ⟩ := exists_tensorEdges hM
  refine (vertex_mem_fullSubcomplex_iff M).2 (isNegatedBy_tensor _ (gerbeCentre L)
    (gerbeCentre_mul_self L) π hπ θ hθ 0 ((vertex_mem_fullSubcomplex_iff F).1 hF) fun i hi => ?_)
  obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
  exact ⟨_, squareRootGerbeProj L, K, fun _ => rfl, rfl⟩

variable (t : StackLine.Iso (StackLine.trivial X) L)

/-- **The product of two half-twisted D-modules** comes from the prestack. -/
theorem sheafClass_mul_sheafClass_of_halfTwisted
    {A B : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hA : A ∈ (halfTwisted L).obj (op ⦋0⦌)) (hB : B ∈ (halfTwisted L).obj (op ⦋0⦌)) :
    pullbackClass (deRhamMap (squareRootGerbeProj L))
        (pullbackClass (deRhamMap (sqrtSection t)) (sheafClass A * sheafClass B)) =
      sheafClass A * sheafClass B := by
  have hS := isStableCategory_qcoh (squareRootGerbe L).deRham
  have := hS.quasicategory
  have := quasicategory_qcoh X.deRham
  let _ := hoPreadditive hS
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (sheafClass A * sheafClass B)
  obtain ⟨s, π, θ, hπ, hθ⟩ := exists_tensorEdges hM
  let P : ObjectProperty (hoFunctor.obj (QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) :=
    fun Y => ((squareRootGerbe L).hoCentre (gerbeCentre L)).app Y = 𝟙 Y
  have hMP : P (hoObj M) := hoCentre_app_eq_id_of_tensor _ (gerbeCentre L) (gerbeCentre_mul_self L)
    even_two π hπ θ hθ (Fin.forall_fin_two.2 ⟨(mem_halfTwisted_iff_involution L A).1 hA,
      (mem_halfTwisted_iff_involution L B).1 hB⟩)
  have : (P.ι ⋙ hoPullback (sqrtSection t)).IsEquivalence := isEquivalence_plus_sqrtSection t
  let N := (hoPullback (squareRootGerbeProj L)).obj ((hoPullback (sqrtSection t)).obj (hoObj M))
  have hN : P N := hoCentre_app_sheafPullback_squareRootGerbeProj _
  have e : (hoPullback (sqrtSection t)).obj N = (hoPullback (sqrtSection t)).obj (hoObj M) :=
    congrArg (fun F => F.obj ((hoPullback (sqrtSection t)).obj (hoObj M)))
      ((hoPullback_comp _ _).trans (hoPullback_eq_id (sqrtSection_proj t)))
  let i := (P.ι ⋙ hoPullback (sqrtSection t)).preimageIso (X := ⟨N, hN⟩) (Y := ⟨hoObj M, hMP⟩)
    (eqToIso e)
  rw [← hM, pullbackClass_sheafClass, pullbackClass_sheafClass]
  exact sheafClass_eq_iff.2 ⟨P.ι.mapIso i⟩

/-- **The half-twisted line** of a trivialised line is its own inverse and trivial along the section
of the trivialisation. -/
theorem exists_halfTwistedLine :
    ∃ μ ∈ (halfTwisted L).obj (op ⦋0⦌), sheafClass μ * sheafClass μ = 1 ∧
      pullbackClass (deRhamMap (sqrtSection t)) (sheafClass μ) = 1 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (1 : SheafClasses X.deRham)
  obtain ⟨-, _, Γ, -, hΓ⟩ := isEquivalence_halfTwisted_sqrtSection t
  let F := Γ.app _ E
  have hF : pullbackClass (deRhamMap (sqrtSection t)) (sheafClass F.1) = 1 :=
    (pullbackClass_sheafClass _ _).trans
      ((sheafClass_eq_iff.2 (nonempty_hoObj_iso_of_areNaturallyEquivalent hΓ E)).trans hE)
  refine ⟨F.1, F.2, ?_, hF⟩
  rw [← sheafClass_mul_sheafClass_of_halfTwisted t F.2 F.2, map_mul, hF, map_mul, map_one, mul_one]

end SatakeTheory.Tori

end
