import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.BaseValue
import Canon.Lemmas.SatakeTheory.Values.Proofs.LiftedCharts

/-!
# The half-twisted crystals at idle chains

At chains whose bundles at the two ends agree, the crystal on rooted chains attached to a crystal on
loops has the values of the latter at arcs, up to a change of the charts.  So it has no homology in
the degrees in which the crystal on loops has none at any arc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.Prestack (valueTuple)
open LanglandsTheory.CrystalPoint (dgPoint)
open SatakeTheory.LocalHecke (localFibre agreeing)
open SatakeTheory.OneLabel

namespace SatakeTheory

/-- A point over a field with a map to a point over a non-zero algebra maps to one over a field. -/
theorem exists_fieldPoint_of_hom {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    {v : CrystalPoint P} (hv : IsField v.alg) {y : P.obj} (m : v.pt ⟶ y)
    [Nontrivial (P.p.obj y)] :
    ∃ w : CrystalPoint P, IsField w.alg ∧ Nonempty (v ⟶ w) ∧ Nonempty (y ⟶ w.pt) := by
  let _ : Field v.alg := hv.toField
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (P.p.obj y)
  let _ : Field (P.p.obj y ⧸ I) := Ideal.Quotient.field I
  let N : CommAlgCat.{u} k := .of k (P.p.obj y ⧸ I)
  let g : P.p.obj y ⟶ N := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  let ρ := resolvedReductionOfReduced (k := k) v.alg
  let σ := resolvedReductionOfReduced N
  obtain ⟨b, τ, hτ⟩ := P.exists_lift y (g ≫ σ.inv)
  have hb : P.p.obj b = (resolvedReduction k).obj N := IsHomLift.codomain_eq P.p (g ≫ σ.inv) τ
  have hτ' : P.p.map τ = (g ≫ σ.inv) ≫ eqToHom hb.symm := by
    simpa using IsHomLift.fac' P.p (g ≫ σ.inv) τ
  let f : v.alg ⟶ N := ρ.inv ≫ eqToHom v.p_pt.symm ≫ P.p.map m ≫ g
  have hf : (resolvedReduction k).map f = ρ.hom ≫ f ≫ σ.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact resolvedReduction_map_comp f
  refine ⟨⟨N, b, hb⟩, Field.toIsField (P.p.obj y ⧸ I), ⟨⟨f, m ≫ τ, ?_⟩⟩, ⟨τ⟩⟩
  rw [P.p.map_comp, hτ', hf]
  simp [f]

/-- The homology of a pullback at a point is that at its image. -/
theorem homologyVanishes_crystalPullback_dgPoint_iff {k : Type u} [Field k] [CharZero k]
    {E P : ClassicalPrestack k} (G : E.toBasedCategory ⥤ᵇ P.toBasedCategory) (M : Crystals P)
    (z : CrystalPoint E) (n : ℤ) :
    (∀ a, ((valueTuple E.deRham ((crystalPullback G).obj M).as.as (dgPoint z)).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple P.deRham M.as.as (dgPoint ((CrystalPoint.mapPoints G).obj z))).obj
        a).toDGModule.HomologyVanishes n := by
  have e := CrystalPoint.valueTuple_pullback_deRhamMap G M.as.as z
  rw [← e]
  exact Iff.rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) (σ : MatrixRealisation k H) {i j : I}
  [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)] {Z : ClassicalPrestack k}
  {K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}

/-- **The half-twisted crystal at idle chains** with roots of square one has no homology in the
degrees above those of the crystal on loops at the arcs. -/
theorem homologyVanishes_rootedCrystals_idle (hK : ∀ z, K.obj z ∈ agreeing hL {(c i, c j)})
    (a : IdleRoots (K.toFunctor ⋙ Functor.Fiber.fiberInclusion))
    {N : Crystals (loopPrestack k H I)} {m : ℤ}
    (hN : ∀ w : CrystalPoint (loopPrestack k H I), LoopChain.hasLevel σ 0 i j w.pt → ∀ n, m < n →
      ∀ b, ((valueTuple _ N.as.as (dgPoint w)).obj b).toDGModule.HomologyVanishes n)
    {z : CrystalPoint Z} [IsNoetherianRing z.alg] {n : ℤ} (hn : m < n) :
    ∀ b, ((valueTuple Z.deRham ((crystalPullback K).obj
      ((rootedCrystals hH 𝒜 F hρ hL c).obj N)).as.as (dgPoint z)).obj
        b).toDGModule.HomologyVanishes n := by
  refine homologyVanishes_of_fieldPoints _ (fun v _ hv n hn => ?_) hn
  let _ := hv.toField
  have hvt : Nontrivial (Z.p.obj v.pt) := (CommAlgCat.algEquivOfIso (eqToIso v.p_pt ≪≫
    resolvedReductionOfReduced (k := k) v.alg)).toEquiv.nontrivial
  let p : PrimeSpectrum (Z.p.obj v.pt) := Nonempty.some inferInstance
  obtain ⟨y, m', hy, -, q, -⟩ :=
    holdsSmoothLocally_hasSpinorChart hH (𝒜 := 𝒜) (F := F) hρ hL K v.pt p
  have : Nontrivial (Z.p.obj y) := q.nontrivial
  obtain ⟨w, hw, ⟨f⟩, ⟨g⟩⟩ := exists_fieldPoint_of_hom hv m'
  refine (forall_homologyVanishes_iff_of_fieldArrow _ f hv hw n).2 ?_
  let Φ := spinorPointsι hH 𝒜 F hρ hL K
  let w' : CrystalPoint (spinorPoints hH 𝒜 F hρ hL K) :=
    ⟨w.alg, ⟨w.pt, chain_of_hom hL (hasSpinorChart_of_hom hH hρ) (K.map g) hy⟩, w.p_pt⟩
  obtain ⟨e⟩ := nonempty_rootedCrystals_idle_iso hH 𝒜 F hρ hL c K a
  let G := pointLoops hH 𝒜 F hρ hL c K
  exact (homologyVanishes_crystalPullback_dgPoint_iff Φ _ w' n).1
    ((forall_homologyVanishes_iff_of_hoObj_iso (e.app N) (dgPoint w') n).2
      ((homologyVanishes_crystalPullback_dgPoint_iff G N w' n).2
        (hN ((CrystalPoint.mapPoints G).obj w')
          (hasLevel_pointLoops hH 𝒜 F hρ hL c σ K hK w'.pt) n hn)))

end SatakeTheory
