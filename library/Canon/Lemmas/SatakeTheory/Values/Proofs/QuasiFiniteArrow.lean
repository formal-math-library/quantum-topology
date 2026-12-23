import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.SatakeTheory.Values.Proofs.RegularBaseChange
import Canon.Lemmas.SatakeTheory.Values.ResolvedReduction

/-!
# Bounds on crystals along quasi-finite arrows of points

A crystal on a prestack over an algebraically closed field takes values at smooth affine varieties
over it.  A bound on the homology of its value by the dimension of a variety gives the bound by the
dimension at every smooth affine variety over that one with finitely many rational points in each
fibre, so at those with finitely many over each rational point of the prestack.

## Main results

* `SatakeTheory.finite_rationalFibre`: finite fibres over the prestack give finite fibres of arrows;
* `SatakeTheory.homologyVanishes_of_finite_rationalFibres`: the bound along such arrows.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **Finite rational fibres over the prestack give finite rational fibres of arrows.** -/
theorem finite_rationalFibre {z w c : CrystalPoint X} (f : z ⟶ w) [Epi f.alg] (φ : c ⟶ w)
    (hfin : HasFiniteRationalFibres X z.pt) (g : c.alg →ₐ[k] k) :
    Finite {x : w.alg →ₐ[k] k // x.comp φ.alg.hom = g} := by
  let γ : c.alg ⟶ CommAlgCat.of k k := CommAlgCat.ofHom g
  have := hfin (c.pushforward γ).pt ⟨eqToIso (c.pushforward γ).p_pt ≪≫
    resolvedReductionOfReduced (CommAlgCat.of k k)⟩
  choose χ hχ _ using fun x : {x : w.alg →ₐ[k] k // x.comp φ.alg.hom = g} =>
    exists_factor φ (c.toPushforward γ) (CommAlgCat.ofHom x.1) (CommAlgCat.hom_ext x.2)
  refine Finite.of_injective
    (β := {m : X.p.obj z.pt ⟶ X.p.obj (c.pushforward γ).pt // ∃ ψ, X.p.map ψ = m})
    (fun x => ⟨_, (f ≫ χ x).pt, rfl⟩) fun x y hxy => ?_
  have h : X.p.map (f ≫ χ x).pt = X.p.map (f ≫ χ y).pt := congrArg Subtype.val hxy
  rw [Hom.p_pt, Hom.p_pt, cancel_epi, cancel_mono] at h
  have h' : f.alg ≫ (χ x).alg = f.alg ≫ (χ y).alg :=
    have : IsReduced (c.pushforward γ).alg := inferInstanceAs (IsReduced k)
    injective_resolvedReduction_map h
  rw [cancel_epi, hχ, hχ] at h'
  exact Subtype.ext (congrArg CommAlgCat.Hom.hom h')

variable [IsAlgClosed k] {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Bounds by the dimension pass along quasi-finite arrows.** -/
theorem homologyVanishes_of_finite_rationalFibres {z w : CrystalPoint X} (f : z ⟶ w)
    [Algebra.Smooth k z.alg] [IsDomain z.alg] [Algebra.Smooth k w.alg] [IsDomain w.alg]
    (hfin : ∀ g : z.alg →ₐ[k] k, Finite {x : w.alg →ₐ[k] k // x.comp f.alg.hom = g})
    {a b : ℕ} (ha : ringKrullDim z.alg = a) (hb : ringKrullDim w.alg = b) {s : ℤ}
    (h : ∀ n : ℤ, s - a < n → ∀ i,
      ((valueTuple X.deRham F (dgPoint z)).obj i).toDGModule.HomologyVanishes n)
    {n : ℤ} (hn : s - b < n) :
    ∀ i, ((valueTuple X.deRham F (dgPoint w)).obj i).toDGModule.HomologyVanishes n := by
  let _ := f.alg.hom.toRingHom.toAlgebra
  have : IsScalarTower k z.alg w.alg := .of_algebraMap_eq fun x => (f.alg.hom.commutes x).symm
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (algebra_dgPoint z)
  have hA : ExactAbove (A := z.alg) (reduced M).differential (reduced M).degree (s - a) z.alg :=
    exactAbove_of_baseChange z.alg M fun q hq => by
      have := homologyVanishes_baseChange_arrow (F := F) (𝟙 z) hM (h q hq)
      exact this
  have hB := exactAbove_of_finite_rationalFibres (matrix_laws_reduced M).1 (matrix_laws_reduced M).2
    hfin ha hb hA
  let e := (nerve.edgeMk f).map (toDgPoints X)
  have := (forall_homologyVanishes_valueTuple_iff F _ (algebra_edgeMk f) (e.src_eq.symm ▸ hM) n).2
    (homologyVanishes_baseChange_of_exactAbove w.alg M hB hn)
  rwa [show (dgPoints X.deRham : SSet.{u + 1}).δ 0 e.edge = dgPoint w from e.tgt_eq] at this

end SatakeTheory

end
