/-
The small moment map and the thickenings of the fibre.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective
import Canon.Lemmas.StatementNotions.SurfaceRelations.Generators
import Canon.Lemmas.StatementNotions.Thickening.CentralPart
import Canon.Lemmas.StatementNotions.Thickening.Exchange
import Canon.Lemmas.StatementNotions.Thickening.Proofs.NaturalFamily

/-!
# The small moment map lifts to no larger thickening

Let a quotient of the moduli algebra be a thickening of square zero of a second one, on which the
boundary matrices are the monodromies of a map from the small quantum group.  If this map lifts to
the thickening and is exchanged there with the elements by the action, then the central parts of the
boundary matrices are a natural family that commutes with the small quantum group.  So the Frobenius
image of the classical moment map is trivial already on the thickening.

## Main results

* `StatementNotions.Thickening.commute_map_comul_of_invariant`: invariant matrices.
* `StatementNotions.Thickening.map_frobenius_eq_zero`: the relations on the thickening.
-/

open Coalgebra TensorProduct QuantumGroup AffineGroup Module
open ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open HopfAlgebra (PointDerivation)
open ShortProofs WithConv

noncomputable section

namespace StatementNotions.Thickening

open SmallHopf AzumayaFibre

section Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {A A' B : Type*} [Ring A] [Algebra k A]
  [Ring A'] [Algebra k A'] [Ring B] [Algebra k B] {α : H →ₐ[k] Module.End k A} {π : A →ₐ[k] A'}
  {p : A' →ₐ[k] B}

/-- Invariant matrices commute with the Hopf algebra. -/
theorem commute_map_comul_of_invariant {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : H →ₐ[k] Module.End k V} {φ : H →ₐ[k] A'} (hφ : ∀ h a, φ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * φ ((ℛ k h).right i))
    {X : Module.End k V ⊗[k] A} (hX : ∀ h, (α h).lTensor _ X = (conjMap ρ h).rTensor A X) (h : H) :
    Commute (Algebra.TensorProduct.map (AlgHom.id k _) π X)
      (Algebra.TensorProduct.map ρ φ (comul h)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : H →ₐ[k] Module.End k V ⊗[k] A', ∀ h, κ h = ρ h ⊗ₜ 1 :=
    ⟨Algebra.TensorProduct.includeLeft.comp ρ, fun h => rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : H →ₐ[k] Module.End k V ⊗[k] A', ∀ h, ι h = 1 ⊗ₜ φ h :=
    ⟨Algebra.TensorProduct.includeRight.comp φ, fun h => rfl⟩
  set X' := Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) π X with hX'
  have h1 : toConv (LinearMap.mulRight k X' ∘ₗ ι.toLinearMap) =
      toConv (κ.toLinearMap ∘ₗ HopfAlgebra.antipode k) *
        (toConv (LinearMap.mulLeft k X' ∘ₗ κ.toLinearMap) * toConv ι.toLinearMap) := by
    have h2 (x : H) (N : Module.End k V ⊗[k] A) :
        ι x * Algebra.TensorProduct.map (AlgHom.id k _) π N = ∑ i ∈ (ℛ k x).index,
          Algebra.TensorProduct.map (AlgHom.id k _) π ((α ((ℛ k x).left i)).lTensor _ N) *
            ι ((ℛ k x).right i) := by
      induction N with
      | zero => simp
      | add u v hu hv => simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, hu, hv]
      | tmul e a => simp [hι, hφ, TensorProduct.tmul_sum]
    have h3 (x : H) (N : Module.End k V ⊗[k] A) :
        Algebra.TensorProduct.map (AlgHom.id k _) π ((conjMap ρ x).rTensor A N) =
          ∑ i ∈ (ℛ k x).index, κ (HopfAlgebra.antipode k ((ℛ k x).left i)) *
            (Algebra.TensorProduct.map (AlgHom.id k _) π N * κ ((ℛ k x).right i)) := by
      induction N with
      | zero => simp
      | add u v hu hv => simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, hu, hv]
      | tmul e a =>
        simp [hκ, conjMap_apply ρ _ _ _ (ℛ k x).eq, TensorProduct.sum_tmul, mul_assoc]
    rw [← mul_assoc]
    ext x
    rw [(ℛ k x).convMul_apply]
    refine (h2 x X).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hX, h3, (ℛ k _).convMul_apply]
    rfl
  have h2 : toConv κ.toLinearMap * toConv (LinearMap.mulRight k X' ∘ₗ ι.toLinearMap) =
      toConv (LinearMap.mulLeft k X' ∘ₗ κ.toLinearMap) * toConv ι.toLinearMap := by
    rw [h1, ← mul_assoc, Hopf.toConv_mul_comp_antipode, one_mul]
  have h3 := congrArg (fun f : WithConv (H →ₗ[k] Module.End k V ⊗[k] A') => f h) h2
  simp only [(ℛ k h).convMul_apply] at h3
  have h4 : Algebra.TensorProduct.map ρ φ (comul h) = ∑ i ∈ (ℛ k h).index,
      κ ((ℛ k h).left i) * ι ((ℛ k h).right i) := by
    rw [← (ℛ k h).eq]
    simp [hκ, hι]
  rw [Commute, SemiconjBy, h4, Finset.mul_sum, Finset.sum_mul]
  simpa [mul_assoc] using h3.symm

/-- The counit on the left factor after the flip. -/
theorem counitLeft_comm (X : H ⊗[k] H) :
    Hopf.counitLeft k H (TensorProduct.comm k H H X) = Hopf.counitRight k H X := by
  induction X with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [Hopf.counitLeft_tmul, Hopf.counitRight_tmul]

/-- The central part of a boundary matrix is determined by the matrix. -/
theorem eq_of_eq_mul_mul {E : Type*} [Ring E] [Algebra k E] {ρ : H →ₐ[k] E} {φ : H →ₐ[k] A'}
    {R R' : H ⊗[k] H} (hR : R * R' = 1) (hR' : R' * R = 1) {M ξ : E ⊗[k] A'}
    (h : M = Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R) * ξ *
      Algebra.TensorProduct.map ρ φ R) :
    ξ = Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R') * M *
      Algebra.TensorProduct.map ρ φ R' := by
  have h1 : Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R') *
      Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R) = 1 := by
    refine (map_mul _ _ _).symm.trans ((congrArg _ ?_).trans (map_one _))
    exact (map_mul (Algebra.TensorProduct.comm k H H) R' R).symm.trans
      ((congrArg _ hR').trans (map_one (Algebra.TensorProduct.comm k H H)))
  have h2 : Algebra.TensorProduct.map ρ φ R * Algebra.TensorProduct.map ρ φ R' = 1 := by
    rw [← map_mul, hR, map_one]
  rw [h, mul_assoc _ _ (Algebra.TensorProduct.map ρ φ R'),
    mul_assoc _ (Algebra.TensorProduct.map ρ φ R), h2, mul_one, ← mul_assoc, h1, one_mul]

end Hopf

section Slice

variable {k B U U' : Type*} [Field k] [Ring B] [Algebra k B] [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U']

/-- The entries of the identity. -/
theorem entriesOf_one (v : U) (φ : Dual k U) : entriesOf (1 : Module.End k U ⊗[k] B)
    (φ ∘ₗ LinearMap.applyₗ (R := k) v) = algebraMap k B (φ v) := by
  rw [Algebra.TensorProduct.one_def, entriesOf_tmul, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The values of a linear form at the entries of a matrix. -/
theorem apply_rid_lTensor (l : Dual k B) (m : Module.End k U ⊗[k] B) (v : U) (φ : Dual k U) :
    φ (TensorProduct.rid k _ (l.lTensor _ m) v) =
      l (entriesOf m (φ ∘ₗ LinearMap.applyₗ (R := k) v)) := by
  induction m with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul e b => simp [entriesOf_tmul, mul_comm]

theorem comp_rid_lTensor (l : Dual k B) {F : U →ₗ[k] U'} {m : Module.End k U ⊗[k] B}
    {m' : Module.End k U' ⊗[k] B} (h : EndIntertwines F m m') :
    F ∘ₗ TensorProduct.rid k _ (l.lTensor _ m) = TensorProduct.rid k _ (l.lTensor _ m') ∘ₗ F := by
  have h1 (n : Module.End k U ⊗[k] B) : F ∘ₗ TensorProduct.rid k _ (l.lTensor _ n) =
      TensorProduct.rid k _ (l.lTensor _ (afterMap B F n)) := by
    induction n with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
    | tmul e b => simp [LinearMap.comp_smul]
  have h2 (n : Module.End k U' ⊗[k] B) : TensorProduct.rid k _ (l.lTensor _ n) ∘ₗ F =
      TensorProduct.rid k _ (l.lTensor _ (beforeMap B F n)) := by
    induction n with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]
    | tmul e b => simp [LinearMap.smul_comp]
  rw [h1, h2, h]

theorem commute_rid_lTensor (l : Dual k B) {m : Module.End k U ⊗[k] B} {e : Module.End k U}
    (h : Commute m (e ⊗ₜ 1)) : Commute (TensorProduct.rid k _ (l.lTensor _ m)) e := by
  have h1 (n : Module.End k U ⊗[k] B) : TensorProduct.rid k _ (l.lTensor _ n) * e =
      TensorProduct.rid k _ (l.lTensor _ (n * e ⊗ₜ 1)) := by
    induction n with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul f b => simp
  have h2 (n : Module.End k U ⊗[k] B) : e * TensorProduct.rid k _ (l.lTensor _ n) =
      TensorProduct.rid k _ (l.lTensor _ (e ⊗ₜ 1 * n)) := by
    induction n with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul f b => simp
  rw [Commute, SemiconjBy, h1, h2, h.eq]

end Slice

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

omit hq in
/-- The matrices of a tensor are natural. -/
theorem endIntertwines_map_rep {A' : Type*} [Ring A'] [Algebra ℂ A'] (φ : SmallHopf G q →ₐ[ℂ] A')
    (X : SmallHopf G q ⊗[ℂ] SmallHopf G q) {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) :
    EndIntertwines f.hom.1 (Algebra.TensorProduct.map (rep V) φ X)
      (Algebra.TensorProduct.map (rep W) φ X) := by
  unfold EndIntertwines
  induction X with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [comp_rep]

/-- On the pull-backs the matrices of a tensor are constant. -/
theorem map_rep_pullFree {A' : Type*} [Ring A'] [Algebra ℂ A'] (φ : SmallHopf G q →ₐ[ℂ] A')
    (X : SmallHopf G q ⊗[ℂ] SmallHopf G q) (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] :
    Algebra.TensorProduct.map (rep (pullFree hq.1 L)) φ X = 1 ⊗ₜ φ (Hopf.counitLeft ℂ _ X) := by
  have h1 (x : SmallHopf G q) : rep (pullFree hq.1 L) x = counit (R := ℂ) x • 1 :=
    LinearMap.ext fun v => rep_apply_of_mem_smallInvariants
      ((IsFrobeniusMap.smallInvariants_pullFree hq.1 L).ge Submodule.mem_top) x
  induction X with
  | zero => simp
  | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
  | tmul a b => simp [h1, TensorProduct.smul_tmul]

/-- The entries of the boundary matrices of the pull-backs are the values of the classical moment
map. -/
theorem entriesOf_momentMatrix_pullFree (hFr : IsFrobeniusMap D g Fr)
    (hb : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {A' : Type*} [Ring A'] [Algebra ℂ A']
    (π : moduliAlgebra D g →ₐ[ℂ] A') (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (v : L.V)
    (φ : Module.Dual ℂ L.V) :
    entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ L.V)) π
        (momentMatrix D g (pullFree hq.1 L))) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
      π (Fr (momentMap (ClassicalFunctions G) g (ClassicalFunctions.coeff L v φ))) := by
  rw [← entriesOf_coeffMatrix_applyₗ]
  refine (entriesOf_map _ _ _).trans (congrArg π ?_)
  refine (congrArg (fun X => entriesOf X (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v))
    (IsFrobeniusMap.map_momentMap hq.1 L hFr hb).symm).trans ?_
  exact (entriesOf_map _ _ _).trans (congrArg Fr (entriesOf_map _ _ _))

/-- The value at the identity of a coefficient. -/
theorem counit_classicalCoeff (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (v : L.V)
    (φ : Module.Dual ℂ L.V) : counit (R := ℂ) (ClassicalFunctions.coeff L v φ) = φ v := by
  show φ (L.ρ 1 v) = φ v
  rw [map_one]
  rfl

/-- **The small moment map lifts to no larger thickening** of the fibre. -/
theorem map_frobenius_eq_zero (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    {R : SmallHopf G q ⊗[ℂ] SmallHopf G q} (hF : Hopf.IsFactorizable ℂ R)
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
    {A' B : Type*} [Ring A'] [Algebra ℂ A'] [Ring B] [Algebra ℂ B]
    {π : moduliAlgebra D g →ₐ[ℂ] A'} (hπ : Function.Surjective π) {φ : SmallHopf G q →ₐ[ℂ] A'}
    (hφ : ∀ h a, φ h * π a = ∑ i ∈ (ℛ ℂ h).index,
      π ((smallAction D g).act ((ℛ ℂ h).left i) a) * φ ((ℛ ℂ h).right i))
    {p : A' →ₐ[ℂ] B} (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    (hM : ∀ V : FreeLusztigRep G ℂ q,
      Algebra.TensorProduct.map (rep V) (p.comp φ) (TensorProduct.comm ℂ _ _ R * R) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) (p.comp π) (momentMatrix D g V))
    {j : FramedRing (ClassicalFunctions G) g} (hj : j ∈ relationIdeal (ClassicalFunctions G) g) :
    π (Fr j) = 0 := by
  have hU := hF.toIsUniversalRMatrix
  have hb := hD.bicharacter_nsmul_left hq.1
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have hM1 (V : FreeLusztigRep G ℂ q) (a : moduliAlgebra D g) :
      Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g V) * 1 ⊗ₜ π a =
        ∑ i ∈ s, ∑ j ∈ s, rep V i.2 ⊗ₜ π ((smallAction D g).act (i.1 * j.2) a) *
          Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g V) * rep V j.1 ⊗ₜ 1 := by
    have h := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) π)
      (momentMatrix_mul_one_tmul hR hs.symm V a)
    simpa only [map_sum, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] using h
  have hM2 (V : FreeLusztigRep G ℂ q) : ∀ h, Commute
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g V))
        (Algebra.TensorProduct.map (rep V) φ (comul h)) :=
    commute_map_comul_of_invariant hφ fun h => by
      obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
      rw [← conjMap_coe]
      exact isInvariantMatrix_momentMatrix D g V h
  choose ξ hξ hξa hξh using fun V =>
    exists_central_part (H := SmallHopf G q) (E := Module.End ℂ V.obj.V) hU (ρ := rep V) hπ hφ
      hs.symm (hM1 V) (hM2 V)
  obtain ⟨R', hR1, hR2⟩ := isUnit_iff_exists.1 hU.isUnit
  have hξ' V := eq_of_eq_mul_mul hR1 hR2 (hξ V)
  have hn {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) : EndIntertwines f.hom.1 (ξ V) (ξ W) := by
    rw [hξ', hξ']
    exact ((endIntertwines_map_rep φ _ f).mul
      ((FurtherNotions.ModuliAlgebra.isLoopFamily_onEntries π
        (FurtherTheory.CharacterVariety.isLoopFamily_momentMatrix D g)).natural f)).mul
      (endIntertwines_map_rep φ _ f)
  -- on the pull-backs the central part is the whole matrix
  have hL (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] : ξ (pullFree hq.1 L) =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g (pullFree hq.1 L)) := by
    rw [hξ, map_rep_pullFree, map_rep_pullFree, counitLeft_comm, hU.counitLeft_eq_one,
      hU.counitRight_eq_one, map_one, ← Algebra.TensorProduct.one_def, one_mul, mul_one]
  let Ψ : ClassicalFunctions G →ₗ[ℂ] A' :=
    ((π.comp Fr).comp (momentMap (ClassicalFunctions G) g)).toLinearMap -
      Algebra.linearMap ℂ A' ∘ₗ counit
  have hΨ f : Ψ f = π (Fr (momentMap (ClassicalFunctions G) g f)) -
    algebraMap ℂ A' (counit (R := ℂ) f) := rfl
  have hpΨ : p.toLinearMap ∘ₗ Ψ = 0 := by
    obtain ⟨κ, b, hbc⟩ := CharacterVariety.Model.exists_basis_coeff G
    refine b.ext fun i => ?_
    obtain ⟨L, hL', v, φ', h⟩ := hbc i
    have h1 := hM (pullFree hq.1 L)
    rw [map_mul, map_rep_pullFree, map_rep_pullFree, counitLeft_comm, hU.counitLeft_eq_one,
      hU.counitRight_eq_one, map_one, ← Algebra.TensorProduct.one_def, one_mul] at h1
    have h2 := (congrArg (fun X : Module.End ℂ L.V ⊗[ℂ] B =>
      entriesOf X (φ' ∘ₗ LinearMap.applyₗ (R := ℂ) v)) h1).trans
        (entriesOf_momentMatrix_pullFree hFr hb (p.comp π) L v φ')
    rw [h, LinearMap.comp_apply, hΨ, counit_classicalCoeff, LinearMap.zero_apply,
      AlgHom.toLinearMap_apply, map_sub, AlgHom.commutes, sub_eq_zero]
    refine h2.symm.trans ?_
    exact entriesOf_one _ _
  have hΨ2 (a b) : Ψ a * Ψ b = 0 := hp _ _ (LinearMap.congr_fun hpΨ a) (LinearMap.congr_fun hpΨ b)
  have hΨ3 : Ψ = 0 := by
    refine LinearMap.ext fun f => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_
    let δ : PointDerivation ℂ (ClassicalFunctions G) := PointDerivation.mk (l ∘ₗ Ψ) fun a b => by
      have h1 : Ψ (a * b) = counit (R := ℂ) a • Ψ b + counit (R := ℂ) b • Ψ a := by
        have h2 := hΨ2 a b
        rw [hΨ, hΨ, sub_mul, mul_sub, mul_sub, ← map_mul π, ← map_mul Fr, ← map_mul (momentMap _ g),
          sub_sub, sub_eq_zero] at h2
        rw [hΨ (a * b), h2, hΨ, hΨ, Bialgebra.counit_mul, Algebra.smul_def, Algebra.smul_def,
          map_mul, mul_sub, mul_sub, ← Algebra.commutes (counit b),
          Algebra.commutes (counit b) (algebraMap ℂ A' (counit a))]
        abel
      show l (Ψ (a * b)) = counit a * l (Ψ b) + l (Ψ a) * counit b
      rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (counit b)]
    have hδ : δ = 0 := eq_zero_of_commute_rep
      (ξ := fun V => TensorProduct.rid ℂ _ (l.lTensor _ (ξ V)) - l 1 • 1)
      (fun {V W} f => by
        rw [LinearMap.comp_sub, LinearMap.sub_comp]
        refine congrArg₂ (· - ·) (comp_rid_lTensor l (hn f)) ?_
        rw [LinearMap.comp_smul, LinearMap.smul_comp]
        rfl)
      (fun V h => (commute_rid_lTensor l (hξh V h)).sub_left ((Commute.one_left _).smul_left _))
      (fun L _ v φ' => by
        have h1 : φ' (TensorProduct.rid ℂ (Module.End ℂ L.V)
            (l.lTensor _ (ξ (pullFree hq.1 L))) v) =
              l (π (Fr (momentMap _ g (ClassicalFunctions.coeff L v φ')))) :=
          (apply_rid_lTensor (U := L.V) l (ξ (pullFree hq.1 L)) v φ').trans (congrArg l
            ((congrArg (fun X : Module.End ℂ L.V ⊗[ℂ] A' =>
              entriesOf X (φ' ∘ₗ LinearMap.applyₗ (R := ℂ) v)) (hL L)).trans
                (entriesOf_momentMatrix_pullFree hFr hb π L v φ')))
        show l (Ψ (ClassicalFunctions.coeff L v φ')) = φ' (TensorProduct.rid ℂ (Module.End ℂ L.V)
          (l.lTensor _ (ξ (pullFree hq.1 L))) v - l 1 • v)
        rw [map_sub φ', h1, hΨ, map_sub l, counit_classicalCoeff, Algebra.algebraMap_eq_smul_one,
          map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm])
      (fun χ hχ => by
        show l (Ψ χ) = 0
        rw [hΨ, SurfaceRelations.momentMap_eq_one hχ, hχ.counit_eq_one, map_one, map_one, map_one,
          sub_self, map_zero])
    exact congrArg (fun δ => PointDerivation.toForm ℂ _ δ f) hδ
  refine (Ideal.span_le (I := RingHom.ker (π.comp Fr))).2 ?_ hj
  rintro _ ⟨f, rfl⟩
  have h1 := LinearMap.congr_fun hΨ3 f
  rw [hΨ] at h1
  exact (map_sub _ _ _).trans ((congrArg₂ _ rfl (AlgHom.commutes _ _)).trans h1)

end StatementNotions.Thickening
