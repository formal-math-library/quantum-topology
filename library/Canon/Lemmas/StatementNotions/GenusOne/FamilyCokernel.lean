/-
The cokernel of the R-matrix over a family of flags, on a slice of the family.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CokernelSlice
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.VermaSlice

/-!
# The cokernel of the R-matrix over a family of flags

Lemmas only.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_coker_slice`
-/

open ChainFactorization IsLocalRing Module Polynomial QuantumGroup TensorProduct Uq
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)
open QuantumGroup.Uq.latticeSpecialization (monomial ofRootLattice)
open StatementNotions.SmallHopf (quantumTrace)
open scoped Matrix.Module

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {P : HalfRMatrix G q} {w : List I}

/-- **The cokernel of `R₂₁ R - χ` on a slice**: it is free up to torsion, and the centre acts by its
values at one point. -/
theorem HalfRMatrix.IsQuasi.exists_coker_slice (hP : P.IsQuasi) {D : RibbonDatum G ℂ q}
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q)
    -- the two parts of the centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    {h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ Λ) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    -- the quantum group over the functions `H` on the family of flags
    {A H : Type} [CommRing A] [CommRing H] [Algebra Z A]
    [Algebra A (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower Z A (latticeSpecialization ℂ G.weightDatum q)] [Algebra Z H] [Algebra A H]
    [IsScalarTower Z A H] [Algebra ℂ H] [IsScalarTower ℂ Z H] [Algebra (torusGerm ℂ Λ) H]
    [IsScalarTower ℂ (torusGerm ℂ Λ) H] {b₀ : Multiplicative Λ →* ℂˣ} {m : ℕ}
    {a' : torusInvariants ℂ W → A}
    (ha' : ∀ f, algebraMap A (latticeSpecialization ℂ G.weightDatum q) (a' f) = h f ∧
      algebraMap A H (a' f) = algebraMap (torusGerm ℂ Λ) H (expandInvariants W b₀ m f))
    (hA : Algebra.adjoin Z (Set.range a') = ⊤)
    -- the closed point, and the idempotent
    {c₀ : Multiplicative Λ →* ℂˣ}
    (hbc : ∀ x, b₀ (ofAdd x) = q ^ (-G.twoRhoCoweight x) * c₀ (ofAdd (-(2 • x))))
    {y : latticeSpecialization ℂ G.weightDatum q}
    (hy : latticeSpecialization.HasRankOne.{0} w (orderOf q) c₀ y) {g : H[X]}
    {e : H ⊗[A] latticeSpecialization ℂ G.weightDatum q} (he : e = aeval (1 ⊗ₜ y) g)
    (he' : IsIdempotentElem e)
    -- the representation with its lowest weight
    (V : FreeLusztigRep G ℂ q) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {μ : Λ} {ν : ι → I →₀ ℕ}
    (hb : ∀ i, b i ∈ V.obj.weight (μ + Finsupp.linearCombination ℕ G.root (ν i))) {j₀ : ι}
    (hν : ∀ j, ν j = 0 ↔ j = j₀) {b₁ : Multiplicative Λ →* ℂˣ}
    (hb₁ : ∀ x, b₁ (ofAdd x) = b₀ (ofAdd x) * D.bicharacter (-(2 • x)) μ) :
    ∃ a : ℂ, ∀ {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℂ O] [Algebra H O]
      [IsScalarTower ℂ H O] {J : Ideal O} [J.IsPrime],
      -- the closed point
      IsLocalHom ((algebraMap H O).comp (algebraMap (torusGerm ℂ Λ) H)) →
      (∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        latticeSpecialization.K ℂ _ q (orderOf q • x) → algebraMap H O (algebraMap Z H z) -
          algebraMap ℂ O (c₀ (ofAdd x) ^ orderOf q : ℂˣ) ∈ maximalIdeal O) →
      algebraMap H O (g.eval 0) ∈ maximalIdeal O → algebraMap H O (g.eval 1) - 1 ∈ maximalIdeal O →
      -- the slice
      (∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        ofRootLattice _ (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q →
        Ideal.Quotient.mk J (algebraMap H O (algebraMap Z H z)) = 0) →
      (∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        latticeSpecialization.K ℂ _ q (2 • orderOf q • x) →
        Ideal.Quotient.mk J (algebraMap H O (algebraMap Z H z)) = Ideal.Quotient.mk J
          (algebraMap H O (algebraMap _ H (torusGerm.point b₀ m (ofAdd (-x))))) ^ orderOf q) →
      ∀ {𝔮 : Ideal (O ⧸ J)}, 𝔮.IsPrime →
      (∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        ofRootLattice _ (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ orderOf q →
        Ideal.Quotient.mk J (algebraMap H O (algebraMap Z H z)) ∈ 𝔮) →
      (∀ x ≠ 0, Transcendental ℂ (Ideal.Quotient.mk 𝔮 (Ideal.Quotient.mk J
        (algebraMap H O (algebraMap _ H (torusGerm.point b₀ m (ofAdd x))))))) →
      -- the cokernel
      ∀ {M : Type} [AddCommGroup M] [Module H M] {p : (ι → Ideal.span {e}) →ₗ[H] M},
      Function.Surjective p → (∀ w, p w = 0 ↔ ∃ u : ι → Ideal.span {e},
        w = (basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) • u -
          algebraMap (torusGerm ℂ Λ) H (a • torusGerm.point b₀ m (ofAdd μ)) • u) →
      ∃ e' : (Fin w.length → Fin (orderOf q)) → O ⊗[H] M,
        (∀ n, ∃ s ∉ J, ∃ a : (Fin w.length → Fin (orderOf q)) → O,
          s • (n - ∑ i, a i • e' i) ∈ J • (⊤ : Submodule O (O ⊗[H] M))) ∧
        (∀ s ∉ J, ∀ a : (Fin w.length → Fin (orderOf q)) → O,
          s • ∑ i, a i • e' i ∈ J • (⊤ : Submodule O (O ⊗[H] M)) → ∀ i, a i ∈ J) ∧
        ∀ f (T : End H M), (∀ w, T (p w) =
          p ((basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map
            (fun u => (1 : H) ⊗ₜ[A] u) • w) -
              algebraMap (torusGerm ℂ Λ) H (expandInvariants W b₁ m f) • p w) →
          ∀ n, ∃ s ∉ J, s • T.baseChange O n ∈ J • (⊤ : Submodule O (O ⊗[H] M)) := by
  subst hW
  let U := latticeSpecialization ℂ G.weightDatum q
  let B := H ⊗[A] U
  obtain ⟨a₀, key⟩ := hP.exists_generators_coker hD hj hj' (hw := hw) (hg := hg) hZ' rfl hh
    (fun f u => by
      rw [← (ha' f).1]
      exact Algebra.commutes _ _) V b hb hν
  refine ⟨a₀ * (q ^ G.twoRhoCoweight μ : ℂˣ), fun {O} _ _ _ _ _ J _ hloc hK₀ hg0 hg1 hE hK 𝔮 _ hF h𝔮
    M _ _ p hp hp0 => ?_⟩
  let _ : Algebra A O := ((algebraMap H O).comp (algebraMap A H)).toAlgebra
  have : IsScalarTower A H O := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Z O := ((algebraMap H O).comp (algebraMap Z H)).toAlgebra
  have : IsScalarTower Z A O := .of_algebraMap_eq fun z =>
    congrArg (algebraMap H O) (IsScalarTower.algebraMap_apply Z A H z)
  have : IsScalarTower ℂ Z O := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply ℂ H O, IsScalarTower.algebraMap_apply ℂ Z H]
    rfl
  let κ' : torusGerm ℂ Λ →ₐ[ℂ] O :=
    (IsScalarTower.toAlgHom ℂ H O).comp (IsScalarTower.toAlgHom ℂ (torusGerm ℂ Λ) H)
  let κ : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] O := κ'.comp (torusGerm.expand b₀ m)
  have hκ (x : Λ) : κ (.single x 1) = κ' (torusGerm.point b₀ m (ofAdd x)) := rfl
  have ha'' (f) : algebraMap A U (a' f) = h f ∧ algebraMap A O (a' f) = κ f :=
    ⟨(ha' f).1, congrArg (algebraMap H O) (ha' f).2⟩
  have hκ₀ (x : Λ) : κ (.single x 1) - algebraMap ℂ O (q ^ (-G.twoRhoCoweight x) *
      c₀ (ofAdd (-(2 • x))) : ℂˣ) ∈ maximalIdeal O := by
    rw [hκ, ← hbc]
    have h1 := torusGerm.expand_sub_algebraMap_mem b₀ m (.single x 1)
    rw [torusValue_single, one_mul] at h1
    have h2 : κ' (torusGerm.point b₀ m (ofAdd x)) - algebraMap ℂ O (b₀ (ofAdd x) : ℂ) =
        κ' (torusGerm.expand b₀ m (.single x 1) - algebraMap ℂ _ (b₀ (ofAdd x) : ℂ)) := by
      rw [map_sub, κ'.commutes]
      rfl
    exact h2 ▸ fun h3 => h1 (hloc.map_nonunit _ h3)
  obtain ⟨N, _, _, _, _, _, _, _, _, _, _, _, π, c, v, b', ε, hπ, hEv, hKv, hcv, hc𝔮, hb', hε,
      hεJ⟩ :=
    hP.isRMatrix.exists_vermaSlice hw hg hZ hZ' (h := h) (fun V => hh V _ rfl) (O := O) (κ := κ)
      ha'' hA hE hK hF h𝔮 hκ₀ hK₀ hy hg0 hg1 he he'
  obtain ⟨e', he₁, he₂, he₃⟩ := key hπ hEv hKv hc𝔮 hb' hε hεJ hp (by
    have h4 : algebraMap H O (algebraMap (torusGerm ℂ Λ) H
        ((a₀ * (q ^ G.twoRhoCoweight μ : ℂˣ)) • torusGerm.point b₀ m (ofAdd μ))) =
          (a₀ * (q ^ G.twoRhoCoweight μ : ℂˣ)) • κ (.single μ 1) := map_smul κ' _ _
    rw [hcv, h4, mul_smul, Algebra.smul_def ((q ^ G.twoRhoCoweight μ : ℂˣ) : ℂ)]
    rfl) hp0
  let d : Multiplicative Λ →* O ⧸ J :=
    (Ideal.Quotient.mk J : O →* O ⧸ J).comp ((κ' : _ →* O).comp (torusGerm.point b₁ m))
  have hd (x) : d (ofAdd x) = algebraMap ℂ (O ⧸ J)
      ((q ^ (-G.twoRhoCoweight x) * D.bicharacter (-(2 • x)) μ : ℂˣ) : ℂ) *
        c (ofAdd (-(2 • x))) := by
    have h5 (t : Multiplicative Λ →* ℂˣ) : κ' (torusGerm.point t m (ofAdd x)) =
        algebraMap ℂ O (t (ofAdd x)) * κ' (torusGerm.char ℂ Λ (ofAdd x)) ^ m := by
      change κ' (torusGerm.expand t m (.single x 1)) = _
      rw [torusGerm.expand_single, one_mul, map_mul, κ'.commutes, map_pow]
    have h6 : ((b₁ (ofAdd x) : ℂˣ) : ℂ) = ((q ^ (-G.twoRhoCoweight x) *
        D.bicharacter (-(2 • x)) μ : ℂˣ) : ℂ) * ((q ^ G.twoRhoCoweight x : ℂˣ) *
          (b₀ (ofAdd x) : ℂˣ)) := by
      rw [hb₁, ← Units.val_mul, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, neg_add_cancel,
        zpow_zero, one_mul, mul_comm]
    rw [hcv, hκ, h5]
    change Ideal.Quotient.mk J (κ' (torusGerm.point b₁ m (ofAdd x))) = _
    rw [h5, h6, map_mul (algebraMap ℂ O), map_mul (algebraMap ℂ O), mul_assoc, mul_assoc, map_mul]
    rfl
  exact ⟨e', he₁, he₂, fun f T hT => he₃ hd f (AlgHom.congr_fun
    ((AddMonoidAlgebra.lift ℂ (O ⧸ J) Λ).apply_symm_apply
      ((Ideal.Quotient.mkₐ ℂ J).comp (κ'.comp (torusGerm.expand b₁ m)))) f).symm T hT⟩

end StatementNotions.GenusOne
