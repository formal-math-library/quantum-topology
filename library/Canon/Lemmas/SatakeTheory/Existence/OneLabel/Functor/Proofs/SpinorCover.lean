import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SpinorLoops
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredComposites

/-!
# The canonical roots cover the chains with roots

The chains with several roots are reached smooth locally from the chains with chosen roots.  So the
chains with a chart with spinors and their canonical roots cover all chains with roots.

## Main results

* `SatakeTheory.IsSignCover.coversLocus`: sign covers.
* `SatakeTheory.coversLocus_spinorRoots`: the canonical roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel

namespace SatakeTheory

section Signs

variable {k : Type u} [Field k] {Q C : ClassicalPrestack k} {I : Type}
  {β : I → Q.baseCenter} {F : I → Q.obj ⥤ Type u} {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {s : ∀ i c, (F i).obj (κ.obj c)}

/-- Elements of finitely many double covers exist smooth locally. -/
theorem IsSignCover.exists_smooth [Finite I] (h : IsSignCover β F κ s) {a : Q.obj}
    (ha : IsReduced (Q.p.obj a)) (p : PrimeSpectrum (Q.p.obj a)) :
    ∃ (b : Q.obj) (m : a ⟶ b), (∀ i, Nonempty ((F i).obj b)) ∧
      (Q.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Q.p.map m).hom.toRingHom) := by
  have := Fintype.ofFinite I
  suffices H : ∀ t : Finset I, ∃ (b : Q.obj) (m : a ⟶ b), (∀ i ∈ t, Nonempty ((F i).obj b)) ∧
      (Q.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Q.p.map m).hom.toRingHom) by
    obtain ⟨b, m, hb, hm⟩ := H Finset.univ
    exact ⟨b, m, fun i => hb i (Finset.mem_univ i), hm⟩
  intro t
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨a, 𝟙 a, fun i hi => (Finset.notMem_empty i hi).elim, ?_⟩
    rw [Q.p.map_id]
    exact ⟨RingHom.Smooth.id _, p, rfl⟩
  | insert i t _ ih =>
    obtain ⟨b, m, hb, hm, q, rfl⟩ := ih
    have hred : IsReduced (Q.p.obj b) := by
      algebraize [(Q.p.map m).hom.toRingHom]
      exact isReduced_of_smooth (Q.p.obj a) _
    obtain ⟨c, n, hc, hn, r, rfl⟩ := (h.isDoubleCover i).exists_smooth b q hred
    refine ⟨c, m ≫ n, fun j hj => (Finset.mem_insert.1 hj).elim (fun e => e ▸ hc)
      fun hj => (hb j hj).map ((F j).map n), ?_⟩
    rw [Q.p.map_comp]
    exact ⟨hm.comp hn, r, rfl⟩

/-- **Sign covers cover all points.** -/
theorem IsSignCover.coversLocus [Finite I] (h : IsSignCover β F κ s) :
    CoversLocus κ Set.univ where
  mem _ _ := trivial
  exists_smooth a _ ha p := by
    obtain ⟨b, m, hb, hm, hp⟩ := h.exists_smooth ha p
    obtain ⟨c, n, -⟩ := h.exists_map b fun i => (hb i).some
    obtain ⟨c', -, θ, hθ, -⟩ := Kashiwara.CutOut.exists_hom_map_lift κ n
    have := BunPicard.isIso_of_isHomLift_id Q θ (R := Q.p.obj b)
    have e := IsHomLift.domain_eq Q.p (𝟙 (Q.p.obj b)) θ
    have hθ' : Q.p.map (inv θ) = eqToHom e.symm := by
      rw [Functor.map_inv, IsIso.inv_eq_of_hom_inv_id]
      rw [IsHomLift.fac' Q.p (𝟙 (Q.p.obj b)) θ]
      simp
    have key := smooth_eqToHom_comp rfl e.symm hm (q := p) hp
    rw [eqToHom_refl, Category.id_comp, ← hθ', ← Q.p.map_comp] at key
    exact ⟨c', m ≫ inv θ, key⟩

end Signs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

variable {𝒜 F} in
include hH hρ in
/-- Charts with spinors of a family of chains exist smooth locally. -/
theorem holdsSmoothLocally_hasSpinorChart {Z : ClassicalPrestack k}
    (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory) :
    HoldsSmoothLocally (X := Z) fun z => hasSpinorChart 𝒜 F (K.obj z).1.chain :=
  have := hρ.subsingleton
  holdsSmoothLocally_inverseImage (W := chainsOver k H X ρ) (P := fun c => hasSpinorChart 𝒜 F c.1)
    (fun {_ b} φ => hasSpinorChart_of_hom hH hρ φ.1 (.inl b.2))
    (holdsSmoothLocally_isSpinorChart hH F hρ.isHecke) (K.comp (forgetRoots
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        chainBase_exists_lift chainBase_existsUnique_factor ρ))

/-- **The chains with a chart with spinors and their canonical roots** cover all chains with
roots. -/
theorem coversLocus_spinorRoots : CoversLocus (spinorRoots hH 𝒜 F hρ hL) Set.univ := by
  have hι : CoversLocus (restrictPointsι (localFibre hL ρ) (fun y => hasSpinorChart 𝒜 F y.1.chain)
      (chain_of_hom hL (hasSpinorChart_of_hom hH hρ))) Set.univ :=
    ⟨fun _ _ => trivial, fun a _ _ p =>
      have ⟨b, m, hb, hm⟩ := holdsSmoothLocally_hasSpinorChart hH hρ hL (BasedFunctor.id _) a p
      ⟨⟨b, hb⟩, m, hm⟩⟩
  exact hι.comp (isSignCover_withRoots hL (hasSpinorChart_of_hom hH hρ) rfl hH).coversLocus

end SatakeTheory

end
