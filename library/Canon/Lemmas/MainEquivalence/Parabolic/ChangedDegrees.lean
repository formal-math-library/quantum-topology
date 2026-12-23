import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.MainEquivalence.Parabolic.LoopPoles
import Canon.Lemmas.MainEquivalence.Parabolic.SourceFamilies
import Canon.Lemmas.MainEquivalence.Regular.ExistsRegularityTest
import Canon.MainEquivalence.ChangedBundle
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Degrees of bundles changed by loops

A loop changes a bundle with a reduction to the Borel subgroup of some degree into one that has such
a reduction, too, generically.  The new degrees differ from the old ones by no more than the poles
of the matrix coefficients of the loop.

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_eq_of_injective`: maps to algebraically closed fields.
* `SatakeTheory.MainEquivalence.IsChangedBy.exists_hasBorelDegree`: the degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement PositiveGradedBialgebra
open AlgebraicGeometry.SchemeTorsor (MapOver)
open _root_.MainEquivalence (HasBorelDegree)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

/-- Maps from a domain to an algebraically closed field extend to larger domains of finite type. -/
theorem exists_comp_eq_of_injective {k : Type u} [Field k] {D D' K : Type u} [CommRing D]
    [Algebra k D] [IsDomain D] [CommRing D'] [Algebra k D'] [IsDomain D'] [Algebra.FiniteType k D']
    [Field K] [IsAlgClosed K] [Algebra k K] {f : D →ₐ[k] D'} (hf : Function.Injective f)
    {i : D →ₐ[k] K} (hi : Function.Injective i) : ∃ e : D' →ₐ[k] K, e.comp f = i := by
  let _ := i.toAlgebra
  let _ := f.toAlgebra
  have : IsScalarTower k D K := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower k D D' := .of_algebraMap_eq fun x => (f.commutes x).symm
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain D K D' hi hf
  have : Algebra.FiniteType D D' := .of_restrictScalars_finiteType k D D'
  obtain ⟨z⟩ := Algebra.nonempty_algHom_of_finiteType K (K ⊗[D] D')
  refine ⟨((z.restrictScalars D).comp Algebra.TensorProduct.includeRight).restrictScalars k,
    AlgHom.ext fun x => ?_⟩
  exact ((z.restrictScalars D).comp Algebra.TensorProduct.includeRight).commutes x

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : IsReductive k H) {T : BorelTorus k H Λ}
  {P Q : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X} {σ : PointSection P x}
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {ψ : P.algebra ⟶ Q.algebra} {g : LoopGroup k H Q.algebra}
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] (e : Q.algebra ⟶ .of k K) {d : Λ →+ ℤ}

include hH in
/-- **The degrees of bundles changed by loops.** -/
theorem IsChangedBy.exists_hasBorelDegree [Algebra.FiniteType k Q.algebra]
    (h : IsChangedBy hV hs hx σ ψ g) (hP : HasBorelDegree T P d) {b : Λ → ℤ}
    (hg : ∀ {U : FDComod.{u, u} k H} [Simple U] {χ : Λ}, T.IsHighestWeight U χ →
      ∀ (ξ : U →ₗ[k] k) (v : U), ∀ i < -b χ, (pointHom ((loopGroupPresheaf k H).map e g :
        LoopGroup k H (CommAlgCat.of k K)) (FDComod.coeffMap U ξ v)).coeff i = 0) :
    ∃ (E : BunPoint X (hopfGroup k H)) (m : Q ⟶ E) (e' : E.algebra ⟶ .of k K) (d' : Λ →+ ℤ),
      Algebra.FiniteType k E.algebra ∧ m.map ≫ e' = e ∧ HasBorelDegree T E d' ∧
        ∀ {U : FDComod.{u, u} k H} [Simple U] {χ y : Λ}, T.IsHighestWeight U χ →
          FDComod.weightSpace T.torus U y ≠ ⊥ → d' y ≤ d y + b χ := by
  obtain ⟨M, hM, hS, hc⟩ := h
  have hI : (RingHom.ker e.hom).IsPrime := RingHom.ker_isPrime _
  let D : CommAlgCat.{u} k := .of k (Q.algebra ⧸ RingHom.ker e.hom)
  let q : Q.algebra ⟶ D := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
  let i : D ⟶ .of k K := CommAlgCat.ofHom (Ideal.kerLiftAlg e.hom)
  have hi : Function.Injective i.hom := Ideal.kerLiftAlg_injective e.hom
  have hqi : q ≫ i = e := rfl
  have h₁ : σ.modificationClass (fun _ => rfl) hV hs hx (M.push q.hom) =
      loopTorsorClass k H D ((loopGroupPresheaf k H).map q g) :=
    (σ.map_modificationClass _ hV hs hx (M.isPush_push q.hom)).symm.trans
      ((congrArg _ hc).trans (map_loopTorsorClass k H q g))
  obtain ⟨D', _, _, _, _, f, hf, d', hd', hle⟩ :=
    hP.exists_push_source hH (D := D) (M.push q.hom)
  obtain ⟨e', he'⟩ := exists_comp_eq_of_injective hf hi
  obtain ⟨w⟩ : Nonempty (MapOver (X ◁ algHomEquivSpec q.hom) (M.push q.hom).source Q.torsor) :=
    hS ▸ ⟨.ofPullback M.source _⟩
  let E : BunPoint X (hopfGroup k H) := ⟨.of k D', ((M.push q.hom).push f).source⟩
  let m : Q ⟶ E :=
    { map := q ≫ CommAlgCat.ofHom f
      torsor := (MapOver.ofPullback (M.push q.hom).source (X ◁ algHomEquivSpec f)).compOver w
        ((whiskerLeft_comp ..).symm.trans (congrArg (X ◁ ·) (algHomEquivSpec_comp f q.hom).symm)) }
  refine ⟨E, m, CommAlgCat.ofHom e', d', ‹_›, ?_, hd', fun {U _ χ y} hU hy => ?_⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun a => AlgHom.congr_fun he' (q.hom a))
  · obtain ⟨n, r, B, hB⟩ := FDComod.exists_basis_weights T.torus U
    have h₀ : 0 < Module.finrank k (FDComod.weightSpace T.torus U y) :=
      Nat.pos_of_ne_zero fun h => hy (Submodule.finrank_eq_zero.1 h)
    have := hle (FDComod.isComatrix_coeff U B) hB (N := fun _ => b χ)
      (σ.hasPolesLE_of_class (fun _ => rfl) hV hs hx h₁ (FDComod.isComatrix_coeff U B)
        fun p q' j hj => hi ?_) (r ⟨y, 0, h₀⟩)
    · rw [Equiv.symm_apply_apply, Finset.univ_unique, Finset.sum_singleton] at this
      exact this
    · have h₂ := hg hU (B.coord p) (B q') j (by simpa using hj)
      exact h₂.trans (map_zero i.hom).symm

end SatakeTheory.MainEquivalence

end
