import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRoots
import Canon.Lemmas.SatakeTheory.Existence.Idle.OneRun
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootedImages
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.ChartedFibre
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorChartsLocally
import Canon.Lemmas.SatakeTheory.Factorisation.Proofs.Reductive
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSigns

/-!
# Roots of chains with independent steps exist smooth locally

The relative determinant of a run is an invertible module, so it is free near each point and then
has a root.  When no step comes before another one, roots for the single steps give roots for all
runs.

## Main results

* `SatakeTheory.holdsSmoothLocally_hasRoot`: chains with one run.
* `SatakeTheory.holdsSmoothLocally_hasRoots`: chains with independent steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsStatement.FactorisationOperation LanglandsSpectral DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel (chainsOver HoldsSmoothLocally)

namespace SatakeTheory

/-- An invertible module with a generator is free. -/
theorem exists_bijective_of_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] {x : M} (h : Submodule.span R {x} = ⊤) :
    ∃ s : M →ₗ[R] R, Function.Bijective s := by
  have hb := Module.Invertible.bijective_of_surjective (f := LinearMap.toSpanSingleton R M x)
    fun y => Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top (x := y))
  exact ⟨(LinearEquiv.ofBijective _ hb).symm, (LinearEquiv.ofBijective _ hb).symm.bijective⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  {ρ : FactorisationOperation.{u + 1}}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A chain with one run has a root when its relative determinant is free. -/
theorem exists_rooted_of_scalars (B : ChainPoint.{u, u + 1} X (hopfGroup k H))
    [Subsingleton (RootSet B.operation)] (h : ∀ D : RootSet B.operation,
      ∃ s : B.RunDet D →ₗ[B.algebra] B.algebra, Function.Bijective s) :
    ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = B := by
  choose s hs using h
  exact ⟨UnitSection.multiplicativeRoots B s hs fun {D _ _} h =>
    absurd h (not_isSplit_of_one_run (D := D) fun _ => Subsingleton.elim _ _), rfl⟩

include hH in
/-- Near a prime the relative determinant of a chain with one run is free. -/
theorem exists_rooted_near (B : ChainPoint.{u, u + 1} X (hopfGroup k H))
    [hB : Subsingleton (RootSet B.operation)] (p : PrimeSpectrum B.algebra) :
    ∃ g : B.algebra, g ∉ p.asIdeal ∧ ∀ {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : B ⟶ C)
      [Subsingleton (RootSet C.operation)], IsUnit ((ChainPoint.Hom.map f).hom g) →
        ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = C := by
  by_cases hE : Nonempty (RootSet B.operation)
  · obtain ⟨D⟩ := hE
    have := invertible_runDet_chainPoint hH B D
    obtain ⟨n, ψ, hn⟩ := exists_dual_apply_notMem (M := B.RunDet D) p
    refine ⟨ψ n, hn, fun {C} f _ hu => exists_rooted_of_scalars C fun E => ?_⟩
    have := invertible_runDet_chainPoint hH C E
    obtain ⟨q, hq, -⟩ := exists_runPushMap hH f (D := D) (D' := E)
      (hB.elim D (RootSet.comap _ E) ▸ RootSet.isComap_comap _ E)
    exact exists_bijective_of_span
      (span_singleton_eq_top q.toAddMonoidHom (map_smulₛₗ q) hq n ψ hu)
  · exact ⟨1, p.isPrime.one_notMem, fun {C} f _ _ => exists_rooted_of_scalars C fun E =>
      (hE ⟨RootSet.comap (ChainPoint.Hom.operation f) E⟩).elim⟩

include hH in
/-- **Chains with one run have roots** smooth locally. -/
theorem holdsSmoothLocally_hasRoot [hρ : Subsingleton (RootSet ρ)] :
    HoldsSmoothLocally (X := chainsOver k H X ρ) fun b =>
      ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = b.1 := fun b p => by
  have hsub (b : (chainsOver k H X ρ).obj) : Subsingleton (RootSet b.1.operation) :=
    (congrArg RootSet b.2.symm).rec hρ
  have := hsub b
  obtain ⟨g, hg, h⟩ := exists_rooted_near hH b.1 p
  obtain ⟨y, m, hu, hm⟩ := exists_map_isUnit (X := chainsOver k H X ρ) b p hg
  have := hsub y
  exact ⟨y, m, h m.1 hu, hm⟩

include hH in
/-- A chain has roots when its images over parts with one input each do. -/
theorem exists_rooted_of_parts (y : (chainsOver k H X ρ).obj) (hρ : ∀ a b, ¬ Precedes ρ a b)
    (h : ∀ a : heckeInputs ρ, ∃ (σ : FactorisationOperation.{u + 1}) (f : ρ ⟶ σ)
      (v : RootedChainPoint.{u, u + 1} k H X) (π : y.1 ⟶ v.chain),
        Factorisation.IsInputPart f a.1 ∧ IsMapOver (chainBase k H X) f π) :
    ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = y.1 := by
  obtain ⟨c, rfl⟩ := y
  choose σ f v π hf hπ using h
  have hf' (a) {τ} (hτ : τ = σ a) {g : c.operation ⟶ τ}
      (hg : g = eqToHom rfl ≫ f a ≫ eqToHom hτ.symm) : Factorisation.IsInputPart g a.1 := by
    subst hτ hg
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hf a
  obtain ⟨B, e, -⟩ := Factorisation.exists_rootedPoint_of_parts (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun Q {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH Q h)
    (fun Q {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
      RunMul.isRunComposite_assoc hH Q h₁₂ h h₂₃ h')
    (fun Q {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap Q hH h h') c hρ
    (A' := v) π (hi := fun a => isIso_map_of_isMapOver (hπ a)) fun a => by
      obtain ⟨_, hv, _, e⟩ := hπ a
      exact hf' a hv (congrArg Prod.fst e)
  exact ⟨B, e⟩

include hH in
/-- **Chains with independent steps have roots** smooth locally. -/
theorem holdsSmoothLocally_hasRoots (hρ : ∀ a b, ¬ Precedes ρ a b) :
    HoldsSmoothLocally (X := chainsOver k H X ρ) fun b =>
      ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = b.1 := by
  choose P f hf using fun a : heckeInputs ρ => Factorisation.exists_isInputPart ρ a
  have hL := (leftFibrations_chains (X := X) hH).1
  let C (a) := chainsOver k H X (P a)
  let R (a) := localFibre hL (P a)
  let T (a) : (chainsOver k H X ρ).toBasedCategory ⥤ᵇ (C a).toBasedCategory :=
    operationTransport (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor (f a)
  let F (a) : (R a).toBasedCategory ⥤ᵇ (C a).toBasedCategory :=
    forgetRoots (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      chainBase_exists_lift chainBase_existsUnique_factor (P a)
  have hS (a) : HoldsSmoothLocally fun b : (C a).obj => ∃ w, Nonempty ((F a).obj w ⟶ b) := by
    have : Subsingleton (RootSet (P a)) := ⟨(hf a).eq_of_rootSet⟩
    intro b p
    obtain ⟨⟨_, hc⟩, m, ⟨w, rfl⟩, hm⟩ := holdsSmoothLocally_hasRoot hH (ρ := P a) b p
    exact ⟨_, m, ⟨⟨w, hc⟩, ⟨𝟙 _⟩⟩, hm⟩
  intro b p
  obtain ⟨y, m, hy, hm⟩ := HoldsSmoothLocally.forall (fun a => (hS a).comp (T a)
    fun {_ _} m ⟨w, ⟨n⟩⟩ => ⟨w, ⟨n ≫ m⟩⟩) (fun a _ _ m ⟨w, ⟨n⟩⟩ => ⟨w, ⟨n ≫ (T a).map m⟩⟩) b p
  refine ⟨y, m, exists_rooted_of_parts hH y hρ fun a => ?_, hm⟩
  obtain ⟨w, ⟨n⟩⟩ := hy a
  let g : (R a).p.obj w ⟶ (C a).p.obj ((T a).obj y) := (C a).p.map n
  obtain ⟨w', μ, hμ⟩ := (R a).exists_lift w g
  have e := IsHomLift.codomain_eq (R a).p g μ
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := (C a).existsUnique_factor n ((F a).map μ) (eqToHom e.symm)
    ((IsHomLift.fac' (R a).p g μ).trans (Category.id_comp _)).symm
  refine ⟨P a, f a, w'.1, transportHom (chainBase k H X) chainBase_exists_lift (f a) y ≫ χ.1, hf a,
    ((isMapOver_transportHom chainBase_exists_lift (f a) y).comp (g := 𝟙 (P a)) ?_).congr
      (Category.comp_id _)⟩
  exact ⟨((T a).obj y).2, w'.2, e.symm, Prod.ext ((fiber_map_fst _ χ).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm) hχ⟩

end SatakeTheory

end
