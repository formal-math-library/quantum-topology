/-
The cokernel of the R-matrix over the scheme of flags, on a slice.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseCoaction
import Canon.Lemmas.StatementNotions.GenusOne.CokernelCentre
import Canon.Lemmas.StatementNotions.GenusOne.SliceGenerators

/-!
# The cokernel of the R-matrix on a slice

Lemmas only.  Over the scheme of flags the quantum group `U` becomes an algebra `H ⊗ U`.  An object
`V` of `Rep_q(G)` gives the cokernel `M` of `R₂₁ R`, less an eigenvalue, on the columns over a
module `Q` over `H ⊗ U`.  On a slice of the scheme let `Q` be a baby Verma module of a generic
weight, up to torsion.  Then so is `M`, and the Harish-Chandra centre acts on it by its values at
one point.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_generators_coker`
-/

open ChainFactorization Module QuantumGroup TensorProduct Uq
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)
open Uq.latticeSpecialization (monomial)
open StatementNotions.SmallHopf (quantumTrace)
open scoped Matrix.Module

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q} {w : List I}

/-- **The cokernel of `R₂₁ R` on a slice** of the scheme of flags: it has as many free generators as
the baby Verma module, modulo the ideal `J` of the slice and up to factors outside `J`, and the
invariant functions act by their values at one point of the torus. -/
theorem HalfRMatrix.IsQuasi.exists_generators_coker (hP : P.IsQuasi)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) {hw : G.cartan.IsLongestWord w}
    {hg : IsGoodValue G.cartan q}
    -- the two parts of the centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    {h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ Λ) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    (hcomm : ∀ f u, h f * u = u * h f)
    -- the representation with its lowest weight
    (V : FreeLusztigRep G ℂ q) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {μ : Λ} {ν : ι → I →₀ ℕ}
    (hb : ∀ i, b i ∈ V.obj.weight (μ + Finsupp.linearCombination ℕ G.root (ν i))) {j₀ : ι}
    (hν : ∀ j, ν j = 0 ↔ j = j₀) :
    ∃ a : ℂ, ∀ {A H O : Type} [CommRing A] [CommRing H] [CommRing O] [Algebra Z A]
      [Algebra A (latticeSpecialization ℂ G.weightDatum q)]
      [IsScalarTower Z A (latticeSpecialization ℂ G.weightDatum q)] [Algebra A H] [Algebra H O]
      [Algebra ℂ O] {J : Ideal O} [J.IsPrime]
      -- the baby Verma module
      {Y : Type} [AddCommGroup Y] [Module (O ⧸ J) Y] [Module O Y] [IsScalarTower O (O ⧸ J) Y]
      [Module ℂ Y] [IsScalarTower ℂ (O ⧸ J) Y] [Module H Y] [IsScalarTower H O Y]
      [Module (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) Y]
      [IsScalarTower H (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) Y]
      [SMulCommClass O (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) Y]
      {π : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End (O ⧸ J) Y}
      {c : Multiplicative Λ →* O ⧸ J} {v : Y}
      {β : Basis (Fin w.length → Fin (orderOf q)) (O ⧸ J) Y}
      {Q : Type} [AddCommGroup Q] [Module H Q]
      [Module (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) Q]
      [IsScalarTower H (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) Q]
      {ε : Q →ₗ[H ⊗[A] latticeSpecialization ℂ G.weightDatum q] Y},
      (∀ u z, (1 ⊗ₜ u : H ⊗[A] latticeSpecialization ℂ G.weightDatum q) • z = π u z) →
      (∀ i, π (latticeSpecialization.E ℂ _ q i) v = 0) →
      (∀ x, π (latticeSpecialization.K ℂ _ q x) v = c (ofAdd x) • v) →
      (∀ x ≠ 0, Transcendental ℂ (c (ofAdd x))) →
      (∀ a, β a = π (monomial _ G.isFiniteType hg hw (fun r => a r, 0, 0)) v) →
      Submodule.span O (Set.range ε) = ⊤ →
      (∀ m : O ⊗[H] Q, AlgebraTensorModule.lift ((LinearMap.lsmul O (Q →ₗ[H] Y)).flip
        (ε.restrictScalars H)) m = 0 → ∃ s ∉ J, s • m ∈ J • (⊤ : Submodule O (O ⊗[H] Q))) →
      -- the cokernel
      ∀ {M : Type} [AddCommGroup M] [Module H M] {p : (ι → Q) →ₗ[H] M} {χ : H},
        Function.Surjective p →
        Ideal.Quotient.mk J (algebraMap H O χ) = a • c (ofAdd (-(2 • μ))) →
        (∀ w, p w = 0 ↔ ∃ u : ι → Q,
          w = (basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) • u - χ • u) →
        ∃ e : (Fin w.length → Fin (orderOf q)) → O ⊗[H] M,
          (∀ m, ∃ s ∉ J, ∃ a : (Fin w.length → Fin (orderOf q)) → O,
            s • (m - ∑ i, a i • e i) ∈ J • (⊤ : Submodule O (O ⊗[H] M))) ∧
          (∀ s ∉ J, ∀ a : (Fin w.length → Fin (orderOf q)) → O,
            s • ∑ i, a i • e i ∈ J • (⊤ : Submodule O (O ⊗[H] M)) → ∀ i, a i ∈ J) ∧
          ∀ {d : Multiplicative Λ →* O ⧸ J}, (∀ x, d (ofAdd x) = algebraMap ℂ _
            ((q ^ (-G.twoRhoCoweight x) * D.bicharacter (-(2 • x)) μ : ℂˣ) : ℂ) *
              c (ofAdd (-(2 • x)))) →
            ∀ f {t : H}, Ideal.Quotient.mk J (algebraMap H O t) =
              AddMonoidAlgebra.lift ℂ (O ⧸ J) Λ d (f : torusInvariants ℂ W) →
            ∀ T : M →ₗ[H] M, (∀ w, T (p w) =
              p ((basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map
                (fun u => (1 : H) ⊗ₜ[A] u) • w) - t • p w) →
            ∀ m, ∃ s ∉ J, s • T.baseChange O m ∈ J • (⊤ : Submodule O (O ⊗[H] M)) := by
  obtain ⟨a, key⟩ := hP.exists_forall_coker D (hC := G.isFiniteType) (hg := hg) (hw := hw) V b hb hν
  simp only [← basisMatrix_apply] at key
  refine ⟨a, fun {A H O} _ _ _ _ _ _ _ _ _ J _ Y _ _ _ _ _ _ _ _ _ _ _ π c v β Q _ _ _ _ ε hπ hE
    hK hc hβ hε hεK {M} _ _ p χ hp hχ hp0 => ?_⟩
  -- scalars
  have hO (r : O) (z : Y) : r • z = Ideal.Quotient.mk J r • z := (algebraMap_smul (O ⧸ J) r z).symm
  have hH (r : H) (z : Y) : r • z = Ideal.Quotient.mk J (algebraMap H O r) • z := by
    rw [← algebraMap_smul O r z, hO]
  have hsum (x : End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q) (z : ι → Y) (i) :
      ∑ j, (basisMatrix b x).map (fun u => (1 : H) ⊗ₜ[A] u) i j • z j =
        ∑ j, π (basisMatrix b x i j) (z j) := Finset.sum_congr rfl fun j _ => hπ _ _
  have hp0' (w) : p w = 0 ↔ ∃ u : ι → Q, ∀ i, w i =
      ∑ j, (basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) i j • u j - χ • u i := by
    simp only [hp0, funext_iff, Pi.sub_apply, Pi.smul_apply, Matrix.Module.smul_apply]
  -- the coproduct
  obtain ⟨Θ, hΘ⟩ := exists_entryAction b π
  simp only [← basisMatrix_apply] at hΘ
  obtain ⟨-, hΔF, -, -⟩ := firstLeg_weightAction D V
  obtain ⟨k1, k2, k3⟩ := key π v c β hE hK hβ hc (Θ.comp (firstLeg (weightAction D V.obj)))
    (fun i z j => by
      rw [AlgHom.comp_apply, hΔF, hΘ]
      rfl) fun a => by
      obtain ⟨z, hz⟩ := (hZ' _).2 (Submodule.subset_span ⟨(a, 0, 0), rfl⟩)
      have h1 : algebraMap Z _ z ∈ powerPart G q := by
        rw [← Subalgebra.mem_toSubmodule, toSubmodule_powerPart hq.1 hw hg]
        exact (hZ' _).1 ⟨z, rfl⟩
      replace hz : algebraMap Z _ z =
          monomial G.weightDatum G.isFiniteType hg hw (orderOf q • a, 0, 0) := by simpa using hz
      refine ⟨Ideal.Quotient.mk J (algebraMap H O (algebraMap A H (algebraMap Z A z))),
        LinearMap.ext fun y => funext fun i => ?_⟩
      rw [← hz, AlgHom.comp_apply, hj.firstLeg_eq hj' hP hD V h1, hΘ, Finset.sum_eq_single i
        (fun j _ hj => by simp [basisMatrix_apply, entriesOf_tmul, hj]) (by simp)]
      have h2 (u : latticeSpecialization ℂ G.weightDatum q) : basisMatrix b (1 ⊗ₜ u) i i = u := by
        simp [basisMatrix_apply, entriesOf_tmul]
      rw [h2, ← hπ, IsScalarTower.algebraMap_apply Z A, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact (algebraMap_smul (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) _ _).trans (hH _ _)
  obtain ⟨e, he, he'⟩ := exists_generators_on_slice hε hεK hp0' (b := β) (i₀ := j₀)
    (fun a ha z => by rw [hO, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul]) hp (fun a z h => by
      have h1 := k1 (∑ j, a j • β j) z fun i => by rw [h, hsum, hH, hχ]
      simp only [hO] at h1
      exact fun j => Ideal.Quotient.eq_zero_iff_mem.1
        (Fintype.linearIndependent_iff.1 β.linearIndependent _ h1 j)) fun w => by
      obtain ⟨s, hs, z₀, z, h⟩ := k2 w
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      choose a ha using fun j => Ideal.Quotient.mk_surjective (β.repr z₀ j)
      have h1 : ∑ j, a j • β j = z₀ := by
        simp only [hO, ha]
        exact β.sum_repr z₀
      exact ⟨a, s, fun h => hs (Ideal.Quotient.eq_zero_iff_mem.2 h), z, fun i => by
        rw [h1, hO, h, hsum, hH, hχ]⟩
  refine ⟨e, he, he', fun {d} hd f t ht T hT m => ?_⟩
  refine exists_smul_baseChange_mem_of_slice hε hεK hp0' hp
    (Y := (basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map (fun u => (1 : H) ⊗ₜ[A] u))
    (a := t) (fun w => ?_) (fun w => ?_) m
  · rw [hT, ← map_smul, ← map_sub]
    exact congrArg p (funext fun i => by
      rw [Pi.sub_apply, Pi.smul_apply, Matrix.Module.smul_apply])
  · obtain ⟨s, hs, z, h⟩ :=
      hP.exists_smul_centre_sub D V b hb hν hE hK hβ k2 k3 hW hh hcomm hd f w
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨s, fun h => hs (Ideal.Quotient.eq_zero_iff_mem.2 h), z, fun i => by
      rw [hsum, hsum, hH, hH, hO, ht, hχ, h]⟩

end StatementNotions.GenusOne
