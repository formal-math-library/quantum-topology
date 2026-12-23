/-
A linear map on the moduli algebra that averages over the small quantum group.
-/
import Canon.Lemmas.Hopf.TwistForm
import Canon.Lemmas.StatementNotions.SmallHopf.HandleAdjoint
import Canon.Lemmas.StatementNotions.SmallHopf.HandleValue
import Canon.Lemmas.StatementNotions.SmallHopf.Killing
import Canon.Lemmas.StatementNotions.SmallHopf.QuantumTraceAverage
import Canon.Lemmas.StatementNotions.SmallHopf.TraceValue

/-!
# A linear map behind the boundary of a surface

Let `L` be the Steinberg object, on which the averages over the small quantum group are the quantum
trace.  Averaging the entries of every loop `b n`, and of every loop `a n` but the last one under
the adjoint action, gives a linear map from the moduli algebra to `O(G ^ (2 g))`.  It takes the
matrix of the first handle to an average, so that it sees only the objects on which averages do not
vanish, and it takes the handles on `L` to scalars.

* `StatementNotions.SmallHopf.exists_linearMap_momentMatrix`: the linear map.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Vacuum (IsDoubleBraidingTwist)
open ShortProofs.CharacterVariety.Model (invertedPoint)

noncomputable section

namespace StatementNotions.SmallHopf

/-- A linear map of the matrices with scalar values. -/
theorem rTensor_eq_one_tmul {E B : Type*} [Ring E] [Algebra ℂ E] [Ring B] [Algebra ℂ B]
    {f : E →ₗ[ℂ] E} {φ : Module.Dual ℂ E} (h : ∀ y, f y = φ y • 1) (X : E ⊗[ℂ] B) :
    f.rTensor B X = 1 ⊗ₜ[ℂ] entriesOf X φ := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul y b => rw [LinearMap.rTensor_tmul, h, entriesOf_tmul, TensorProduct.smul_tmul]
  | add X Y hX hY => rw [map_add, hX, hY, map_add, LinearMap.add_apply, TensorProduct.tmul_add]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The matrices of a handle commute with the morphisms. -/
theorem intertwines_handleMatrix (i : Fin g) {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) :
    EndIntertwines f.hom.1 (handleMatrix D g i V) (handleMatrix D g i W) :=
  ((((intertwines_sc (twistSqInv_natural D f)).mul (intertwines_loopMatrix (.b i) f)).mul
    (intertwines_loopMatrix (.aInv i) f)).mul (intertwines_loopMatrix (.bInv i) f)).mul
    (intertwines_loopMatrix (.a i) f)

variable {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
  [hq : Fact (G.IsFrobeniusOrder q)]

/-- **A linear map that sees the Steinberg part of the boundary**: it is linear over `O(G ^ (2 g))`,
it kills the part of the boundary matrices that the central idempotent `e` cuts out, and at the
quantum trace of the boundary matrix on `L` it is a product of functions of the points `y_n` that
are not zero. -/
theorem exists_linearMap_momentMatrix (hθ : IsDoubleBraidingTwist D)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    (hg : 2 ≤ g) {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    {t : SmallHopf G q} (htl : Hopf.IsLeftIntegral ℂ t) (htr : Hopf.IsRightIntegral ℂ t)
    {L : FreeLusztigRep G ℂ q} [Nontrivial L.obj.V]
    (hL : ∀ f : Module.End ℂ L.obj.V, (∀ h, Commute f (rep L h)) → ∃ c : ℂ, f = c • 1)
    (h1 : ∃ f, conjMap (rep L) t f = 1)
    {e : SmallHopf G q} (hee : e * e = e) (hec : ∀ h, e * h = h * e)
    (he : ∀ Q : FreeLusztigRep G ℂ q, (∀ a ∈ Ring.jacobson (SmallHopf G q), rep Q a = 0) →
        ∀ y, rep Q e * conjMap (rep Q) t y = 0) :
    ∃ T : moduliAlgebra D g →ₗ[ℂ] FramedRing (ClassicalFunctions G) g,
      (∀ f a, T (Fr f * a) = f * T a) ∧
      (∀ V : FreeLusztigRep G ℂ q, rep V e ⊗ₜ[ℂ] 1 * T.lTensor _ (momentMatrix D g V) = 0) ∧
      ∃ h : Fin g → ClassicalFunctions G, (∀ i, h i ≠ 0) ∧
        T (entriesOf (momentMatrix D g L) (quantumTrace μ L)) =
          ∏ i, (invertedPoint G g (.inr i)).hom (h i) := by
  classical
  obtain ⟨c₀, hc₀, hav⟩ := exists_conjMap_eq_quantumTrace hμ htl htr hL h1
  have hS : HopfAlgebra.antipode ℂ t = t := htl.antipode_eq_self htr
  obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
  choose ψb hψb hψb' using fun i : Fin g => exists_isAverage hD hFr htl (.inl i)
  choose ψa hψa hψa' using fun i : Fin g => exists_isPointFunctional_ne_zero hD hFr hμ i hL
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 + 1 := ⟨g - 2, by omega⟩
  let act : Module.End ℂ (moduliAlgebra D (g + 1 + 1)) :=
    (moduliAlgebra.action D (g + 1 + 1)).act (t' : RestrictedUq _ ℂ q)
  let ψ : Fin (g + 1 + 1) → moduliAlgebra D (g + 1 + 1) →ₗ[ℂ] ClassicalFunctions G := fun i =>
    if i = Fin.last _ then ψa i else ψa i ∘ₗ act
  obtain ⟨T, hT, hT'⟩ := exists_linearMap_of_isPointFunctional hq.1 hD hFr
    (ψ := Sum.elim ψb ψ) (by
      rintro (i | i)
      · exact hψb i
      · simp only [Sum.elim_inr, ψ]
        split_ifs
        · exact hψa i
        · exact (hψa i).comp_act hFr t')
  choose τ hτ using fun i : Fin (g + 1 + 1) => exists_linearMap_handle (D := D) i
    ((invertedPoint G _ (.inl i)).hom.toLinearMap ∘ₗ ψb i)
    ((invertedPoint G _ (.inr i)).hom.toLinearMap ∘ₗ ψ i)
  choose σ hσ using fun i : Fin (g + 1 + 1) => exists_linearMap_handle (D := D) i
    ((invertedPoint G _ (.inl i)).hom.toLinearMap ∘ₗ ψb i)
    ((invertedPoint G _ (.inr i)).hom.toLinearMap ∘ₗ ψa i)
  have hM := lTensor_momentMatrix (D := D) (T := T) (τ := τ) fun x y hx hy => by
    rw [hT' x y hx hy]
    exact Finset.prod_congr rfl fun i _ => (hτ i _ (hx i) _ (hy i)).symm
  have hτ' : ∀ i : Fin (g + 1 + 1), i ≠ Fin.last _ → ∀ V, (τ i).lTensor _ (handleMatrix D _ i V) =
      (conjMap (rep V) (Ideal.Quotient.mk _ t')).rTensor _
        ((σ i).lTensor _ (handleMatrix D _ i V)) := fun i hi V =>
    lTensor_handleMatrix_eq_conjMap hFr htl htr (hψb' i) (hσ i) (fun x hx y hy => by
      rw [hτ i x hx y hy]
      simp only [ψ, if_neg hi]
      rfl) V
  refine ⟨T, hT, fun V => ?_, fun i => (if i = Fin.last _ then c₀ else c₀ * c₀) • ψa i _,
    fun i => smul_ne_zero (by split_ifs <;> simp [hc₀]) (hψa' i), ?_⟩
  · have h0 := rep_mul_conjMap_eq_zero htl hec
      (Z := fun V => (σ 0).lTensor _ (handleMatrix D _ 0 V))
      (fun f => endIntertwines_lTensor (σ 0) (intertwines_handleMatrix 0 f)) (fun Q hQ => by
        obtain ⟨f, hf⟩ := exists_hom_eq_rep hee hec Q
        rw [← hf]
        refine mul_lTensor_handleMatrix_eq_zero hθ hFr hS (hψb' 0) (hσ 0) fun y => ?_
        rw [hf]
        exact he Q hQ y) V
    rw [hM V, List.ofFn_succ, List.prod_cons, hτ' 0 Fin.last_pos.ne]
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) h0).trans (zero_mul _))
  · have hφ : ∀ y, conjMap (rep L) (Ideal.Quotient.mk _ t') y = (c₀ • quantumTrace μ L) y • 1 := hav
    have hN : ∀ i : Fin (g + 1), (τ i.castSucc).lTensor _ (handleMatrix D _ i.castSucc L) =
        1 ⊗ₜ[ℂ] ((invertedPoint G _ (.inr i.castSucc)).hom ((c₀ * c₀) • ψa i.castSucc
          (entriesOf (loopMatrix D _ (.aInv i.castSucc) L) (quantumTrace μ L) *
            entriesOf (loopMatrix D _ (.a i.castSucc) L) (quantumTrace μ L)))) := fun i => by
      rw [hτ' _ (Fin.castSucc_ne_last i), rTensor_eq_one_tmul hφ, entriesOf_lTensor_apply,
        apply_entriesOf_handleMatrix hθ hFr hS (hψb' _) (hσ _) hφ]
      simp only [map_smul, LinearMap.comp_apply, smul_mul_smul_comm, AlgHom.toLinearMap_apply]
    have hlast := apply_entriesOf_handleMatrix hθ hFr hS (hψb' (Fin.last (g + 1))) (hτ _) hφ
      (quantumTrace μ L)
    have hp (u : Fin (g + 1) → FramedRing (ClassicalFunctions G) (g + 1 + 1)) :
        (List.ofFn fun i => (1 : Module.End ℂ L.obj.V) ⊗ₜ[ℂ] u i).prod = 1 ⊗ₜ[ℂ] ∏ i, u i := by
      rw [← List.prod_ofFn]
      refine Eq.trans ?_ (map_list_prod (Algebra.TensorProduct.includeRight :
        FramedRing (ClassicalFunctions G) (g + 1 + 1) →ₐ[ℂ] Module.End ℂ L.obj.V ⊗[ℂ] _) _).symm
      rw [List.map_ofFn]
      rfl
    rw [← entriesOf_lTensor_apply, hM L, List.ofFn_succ', List.prod_concat]
    simp only [hN]
    rw [hp, (entriesOf_scalar_mul _ _ _).1, entriesOf_lTensor_apply, hlast]
    refine Eq.trans ?_ (Fin.prod_univ_castSucc _).symm
    congr 1
    · simp only [if_neg (Fin.castSucc_ne_last _)]
    · simp only [map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ψ, if_true,
        smul_mul_assoc]

end StatementNotions.SmallHopf
