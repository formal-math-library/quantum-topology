/-
Loop families over a henselian ring, as homomorphisms of the quantum group.
-/
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Canon.Lemmas.RingTheory.HenselianCharacter
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFractions
import Canon.Lemmas.StatementNotions.GenusOne.LoopHom
import Canon.Lemmas.StatementNotions.GenusOne.LoopInjective
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs
import Canon.Lemmas.StatementNotions.GenusOne.TriangularPoints

/-!
# Loop families over a henselian ring

A loop family gives a homomorphism of the quantum group at a root of unity, once the functions of
the torus have square roots. Over a henselian ring these come from square roots of the residues.

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_algHom_of_point`
-/

open IsLocalRing TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model ShortProofs.GoodLocus

noncomputable section

namespace StatementNotions.GenusOne

/-- A homomorphism on a submonoid extends to the group if each element is a difference. -/
private theorem exists_monoidHom_eq {Λ A : Type*} [AddCommGroup Λ] [CommGroup A]
    {N : AddSubmonoid Λ} (hN : ∀ x, ∃ y ∈ N, x + y ∈ N) {a : Λ → A} (ha : a 0 = 1)
    (h : ∀ x ∈ N, ∀ y ∈ N, a (x + y) = a x * a y) :
    ∃ c : Multiplicative Λ →* A, ∀ x ∈ N, c (.ofAdd x) = a x := by
  choose p hp hp' using hN
  have key {x y z : Λ} (hy : y ∈ N) (hz : z ∈ N) (hxy : x + y ∈ N) (hxz : x + z ∈ N) :
      a (x + y) / a y = a (x + z) / a z := by
    rw [div_eq_div_iff_mul_eq_mul, ← h _ hxy _ hz, ← h _ hxz _ hy]
    congr 1
    abel
  refine ⟨.mk' (fun x => a (x.toAdd + p x.toAdd) / a (p x.toAdd)) fun x y => ?_, fun x hx => ?_⟩
  · have hxy : x.toAdd + y.toAdd + (p x.toAdd + p y.toAdd) =
        x.toAdd + p x.toAdd + (y.toAdd + p y.toAdd) := by abel
    rw [toAdd_mul, key (hp _) (N.add_mem (hp x.toAdd) (hp y.toAdd)) (hp' _)
      (hxy ▸ N.add_mem (hp' _) (hp' _)), hxy, h _ (hp' _) _ (hp' _), h _ (hp _) _ (hp _),
      mul_div_mul_comm]
  · refine (key (hp x) N.zero_mem (hp' x) (by rwa [add_zero])).trans ?_
    rw [add_zero, ha, div_one]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q}

/-- **A loop family over a henselian ring** whose matrices on the pull-backs are a point `w` of the
classical group is a homomorphism of the quantum group, if the residue of `w` lies in the torus. -/
theorem HalfRMatrix.IsRMatrix.exists_algHom_of_point (hP : P.IsRMatrix) {hq : G.IsFrobeniusOrder q}
    {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq j) (hj' : Function.Injective j)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (D : RibbonDatum G ℂ q) {S B : Type*} [CommRing S] [Algebra ℂ S] [HenselianLocalRing S]
    [Ring B] [Algebra ℂ B] [Algebra S B] [IsScalarTower ℂ S B]
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B} (hX : IsLoopFamily (rFamily D) X)
    {w : ClassicalFunctions G →ₐ[ℂ] S}
    (hw : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (ψ : Module.Dual ℂ V.V),
      entriesOf (X (pullFree hq V)) (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
        algebraMap S B (w (ClassicalFunctions.coeff V v ψ)))
    (t : Multiplicative Λ →* (ResidueField S)ˣ)
    (ht : ∀ f x, φ₀ f = AddMonoidAlgebra.single x 1 →
      residue S (w f) = ((t (.ofAdd x))⁻¹ ^ 2 : (ResidueField S)ˣ)) :
    ∃ (F : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B) (χ : Multiplicative Λ →* Sˣ),
      (∀ V, secondLeg _ F (P.matrix V) = X V) ∧
      (∀ y, F (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) = algebraMap S B (χ (.ofAdd y))) ∧
      ∀ y, residue S (χ y) = t y := by
  let U := Uq.latticeSpecialization ℂ G.weightDatum q
  let K (y : Λ) : U := Uq.latticeSpecialization.K ℂ _ q y
  let N : AddSubmonoid Λ := ⨅ i, (AddSubmonoid.nonneg ℤ).comap (G.coroot i)
  have hN {x : Λ} : x ∈ N ↔ ∀ i, 0 ≤ G.coroot i x := by simp [N, AddSubmonoid.mem_iInf]
  -- the values at the dominant weights
  have h1 (x : Λ) : ∃ u : Sˣ, x ∈ N → ∃ f, j f = K (2 • orderOf q • x) ∧ w f = u ∧
      residue S u = (t (.ofAdd x) : ResidueField S) ^ 2 := by
    by_cases hx : x ∈ N
    · obtain ⟨f, hf, hf'⟩ := hj.exists_eq_K hφ₀ hP (hN.1 hx)
      have h1 : residue S (w f) = (t (.ofAdd x) : ResidueField S) ^ 2 := by
        rw [ht f (-x) hf', ofAdd_neg, map_inv, inv_inv, Units.val_pow_eq_pow_val]
      have h2 : IsUnit (w f) := by
        rw [← residue_ne_zero_iff_isUnit, h1]
        exact pow_ne_zero 2 (t (.ofAdd x)).ne_zero
      exact ⟨h2.unit, fun _ => ⟨f, hf, rfl, h1⟩⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  choose a ha using h1
  have ha' {x : Λ} (hx : x ∈ N) {f : ClassicalFunctions G} (hf : j f = K (2 • orderOf q • x)) :
      w f = a x := by
    obtain ⟨f', h1, h2, -⟩ := ha x hx
    rw [hj' (hf.trans h1.symm), h2]
  have ha0 : a 0 = 1 := Units.ext <| by
    rw [← ha' N.zero_mem (f := 1), map_one, Units.val_one]
    rw [map_one, smul_zero, smul_zero]
    exact (Uq.latticeSpecialization.K_zero ..).symm
  have haN {x : Λ} (hx : x ∈ N) {y : Λ} (hy : y ∈ N) : a (x + y) = a x * a y := Units.ext <| by
    obtain ⟨f, hf, hfa, -⟩ := ha x hx
    obtain ⟨f', hf', hfa', -⟩ := ha y hy
    rw [← ha' (N.add_mem hx hy) (f := f * f'), map_mul, hfa, hfa', Units.val_mul]
    rw [map_mul, hf, hf', smul_add, smul_add]
    exact Uq.latticeSpecialization.K_mul_K ..
  have hNx (x : Λ) : ∃ y ∈ N, x + y ∈ N := by
    let n := ∑ i, (G.coroot i x).natAbs
    refine ⟨n • ∑ i, G.cartan.twoRho i • G.root i, hN.2 fun i => ?_, hN.2 fun i => ?_⟩
    · rw [map_nsmul, G.coroot_sum_twoRho_smul_root]
      positivity
    · have h1 : (G.coroot i x).natAbs ≤ n :=
        Finset.single_le_sum (f := fun i => (G.coroot i x).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      rw [map_add, map_nsmul, G.coroot_sum_twoRho_smul_root, nsmul_eq_mul]
      omega
  obtain ⟨c, hc⟩ := exists_monoidHom_eq hNx ha0 fun x hx y hy => haN hx hy
  have hcN {x : Λ} (hx : x ∈ N) :
      residue S (c (.ofAdd x)) = (t (.ofAdd x) : ResidueField S) ^ 2 := by
    obtain ⟨f, -, -, h1⟩ := ha x hx
    rw [hc x hx, h1]
  have hct (x : Multiplicative Λ) : residue S (c x) = (t x : ResidueField S) ^ 2 := by
    obtain ⟨y, hy, hxy⟩ := hNx x.toAdd
    have h1 := hcN hxy
    rw [ofAdd_add, ofAdd_toAdd, map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, mul_pow,
      hcN hy] at h1
    exact mul_right_cancel₀ (pow_ne_zero 2 (t (.ofAdd y)).ne_zero) h1
  obtain ⟨χ, ⟨hχ, hχt⟩, -⟩ := existsUnique_monoidHom_sq (by
    rw [← map_ofNat (algebraMap ℂ S) 2]
    exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ S)) c t hct
  -- the entries of the loop that are functions of the point
  have hl : SurfaceLoop.b 0 ∈ ChainFactorization.ModuliGenerators.positiveLoops 1 := ⟨0, .inr rfl⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily (D := D) hl (hP.isLoopFamily D)
  obtain ⟨φ', hφ'⟩ := exists_algHom_of_isLoopFamily (D := D) hl hX
  have hφi : Function.Injective φ := HalfRMatrix.injective hl hφ
  have hex (f : ClassicalFunctions G) : ∃ u, φ u = j f ∧ φ' u = algebraMap S B (w f) := by
    let E := LinearMap.range (φ.prod φ').toLinearMap
    let β := (j.prod ((IsScalarTower.toAlgHom ℂ S B).comp w)).toLinearMap
    have h1 : f ∈ E.comap β := span_coeffAt _ (fun M hM ψ v => by
      let V := toClassicalRep G M hM
      have : Module.Finite ℂ V.V := inferInstanceAs (Module.Finite ℂ M.V)
      exact ⟨⟨entriesOf (loopMatrix D 1 (.b 0) (pullFree hq V)) (ψ ∘ₗ LinearMap.applyₗ v),
        Algebra.subset_adjoin ⟨_, _, rfl⟩⟩, Prod.ext ((hφ _ _).trans (hj V v ψ).symm)
          ((hφ' _ _).trans (hw V v ψ))⟩) f
    obtain ⟨u, hu⟩ := h1
    exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  obtain ⟨F, ⟨hF, hFK⟩, -⟩ := hP.existsUnique_algHom hq D hX
    ((algebraMap S B : S →* B).comp ((Units.coeHom S).comp χ))
    (fun y V ξ => Algebra.commutes _ _) (fun x hx V ξ hξ => by
      obtain ⟨f, hf, hfa, -⟩ := ha x (hN.2 hx)
      obtain ⟨u, hu, hu'⟩ := hex f
      have h1 : φ ⟨entriesOf (loopMatrix D 1 (.b 0) V) ξ, Algebra.subset_adjoin ⟨V, ξ, rfl⟩⟩ =
          φ u := by rw [hφ, hξ, hu, hf, smul_comm]
      rw [← hφ', hφi h1, hu', hfa, ← hc x (hN.2 hx), ← hχ, two_nsmul, ofAdd_add, map_mul, sq]
      exact map_mul (algebraMap S B) _ _)
  exact ⟨F, χ, hF, hFK, hχt⟩

end StatementNotions.GenusOne

end
