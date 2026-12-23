import Canon.Lemmas.Soergel.Yified.StabilisationEval
import Canon.Lemmas.Soergel.Yified.StabilisationModel
import Canon.Lemmas.Soergel.Yified.StabilisedCycle
import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Lemmas.Soergel.Yified.XIdentification

/-!
# The tautological classes on the model of a stabilised word

The model of a stabilised word carries a twisted action whose homotopies are those of the old
word, but for a map back that enters with opposite signs on the two last strands. On Hochschild
cohomology the class for the base point after them is then the componentwise class of the old
word, and with the variables `y` identified the differential is that of the componentwise
homotopies.

## Main results

* `Soergel.TwistedAction.hochschildClass_stabilised`.
* `Soergel.TwistedAction.rename_comp_yifiedD_stabilised`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {N : BimoduleComplex k n} {π : Equiv.Perm (Fin n)}

/-- The corrected higher homotopy for the base point `r`, as an operator of the complex. -/
def correctedHomotopy (T : TwistedAction N π) (r : Fin n) (l : ℕ) : N.biCentralizer :=
  ⟨T.u l, T.u_mem_biCentralizer l⟩ + cycleCorrection π
    (fun i => (⟨N.xr i, xr_mem_biCentralizer N i⟩ : N.biCentralizer))
    (fun i => ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) r l

theorem hochschildEnd_correctedHomotopy (T : TwistedAction N π) (r : Fin n) (l : ℕ) :
    N.hochschildEnd Finset.univ (T.correctedHomotopy r l) = T.hochschildClass Finset.univ r l := by
  rw [correctedHomotopy, hochschildClass, map_add, ← AlgHom.coe_toRingHom,
    IsTwistedAction.map_cycleCorrection]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [AlgHom.coe_toRingHom, ← hochschildX_eq_hochschildEnd_xr]
  rfl

variable {m : ℕ} {M : BimoduleComplex k (m + 1)} {τ : Equiv.Perm (Fin (m + 1))}
  {Z : BimoduleComplex k (m + 1 + 1)} {σ : Equiv.Perm (Fin (m + 1 + 1))}

/-- On a model of a stabilised word the class for the base point after the last two strands is
that of the old word, acting componentwise. -/
theorem hochschildClass_stabilised (T : TwistedAction M τ) (T' : TwistedAction Z σ)
    (hσ : ∀ i, i ≠ Fin.last m → σ i.castSucc = (τ i).castSucc)
    (hσa : σ (Fin.last m).castSucc = Fin.last (m + 1))
    (hτ : ∀ i, τ.SameCycle (τ (Fin.last m)) i)
    (f : Module.End k M.carrier →+* Module.End k Z.carrier)
    (hf : ∀ g, g ∈ M.biCentralizer → f g ∈ Z.biCentralizer)
    (hxr : ∀ q, f (M.xr q) = Z.xr q.castSucc) {ξ₀ : Fin (m + 1) → Z.biCentralizer}
    (hξ : ∀ i j, f (T.ξ i * T.ξ j) = (ξ₀ i).1 * (ξ₀ j).1) {β : Z.biCentralizer}
    (hβ : β * β = 0) (h0 : ∀ i, i ≠ Fin.last m → T'.ξ i.castSucc = (ξ₀ i).1)
    (ha : T'.ξ (Fin.last m).castSucc = β.1)
    (hb : T'.ξ (Fin.last (m + 1)) = -β.1 + (ξ₀ (Fin.last m)).1) (l : ℕ)
    (hu : T'.u l = f (T.u l) - hThree l (Z.xl (Fin.last (m + 1)) : Module.End k Z.carrier)
      (Z.xl (Fin.last m).castSucc) (Z.xr (τ (Fin.last m)).castSucc) *
        (β.1 * (ξ₀ (Fin.last m)).1)) :
    T'.hochschildClass Finset.univ (τ (Fin.last m)).castSucc l = Z.hochschildEnd Finset.univ
      ⟨f (T.correctedHomotopy (τ (Fin.last m)) l).1, hf _ (T.correctedHomotopy _ l).2⟩ := by
  set r := τ (Fin.last m)
  let a : Fin (m + 1 + 1) := (Fin.last m).castSucc
  let b : Fin (m + 1 + 1) := Fin.last (m + 1)
  let H := Z.hochschildEnd (Finset.univ : Finset (Fin (m + 1 + 1)))
  have hU : (⟨T'.u l, T'.u_mem_biCentralizer l⟩ : Z.biCentralizer) =
      ⟨f (T.u l), hf _ (T.u_mem_biCentralizer l)⟩ -
        hThree l ⟨Z.xl b, xl_mem_biCentralizer Z b⟩ ⟨Z.xl a, xl_mem_biCentralizer Z a⟩
          ⟨Z.xr r.castSucc, xr_mem_biCentralizer Z _⟩ * (β * ξ₀ (Fin.last m)) := by
    refine Subtype.ext (hu.trans ?_)
    rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul,
      ← Subalgebra.coe_val, map_hThree]
    rfl
  have hC : (⟨f (T.correctedHomotopy r l).1, hf _ (T.correctedHomotopy r l).2⟩ : Z.biCentralizer) =
      ⟨f (T.u l), hf _ (T.u_mem_biCentralizer l)⟩ + cycleCorrection τ
        (fun q => (⟨Z.xr q.castSucc, xr_mem_biCentralizer Z _⟩ : Z.biCentralizer)) ξ₀ r l := by
    refine Subtype.ext ?_
    change f (M.biCentralizer.val.toRingHom (T.correctedHomotopy r l)) =
      Z.biCentralizer.val.toRingHom (_ + _)
    rw [correctedHomotopy, map_add, map_add, map_add, IsTwistedAction.map_cycleCorrection,
      IsTwistedAction.map_cycleCorrection, IsTwistedAction.map_cycleCorrection]
    refine congrArg₂ (· + ·) rfl (Eq.trans ?_ (cycleCorrection_congr
      (fun i j => (map_mul f _ _).symm.trans (hξ i j)) r l))
    exact congrArg (fun x => cycleCorrection τ x _ r l) (funext hxr)
  have hX := (T'.isTwistedAction_hochschild Finset.univ (r := r.castSucc)
    (Finset.erase_subset _ _)).x_x
  have hη : T'.hochschildXi Finset.univ = fun p =>
      H ⟨T'.ξ p, T'.xi_mem_biCentralizer p⟩ := rfl
  rw [hochschildClass, cycleCorrection_stabilised hσ hσa hτ _ _ (ξ := fun i => H (ξ₀ i))
    (β := H β) (by rw [← map_mul, hβ, map_zero])
    (fun i hi => congrArg H (Subtype.ext (h0 i hi))) (congrArg H (Subtype.ext ha))
    ((congrArg H (Subtype.ext hb : (⟨T'.ξ (Fin.last (m + 1)), T'.xi_mem_biCentralizer _⟩ :
      Z.biCentralizer) = -β + ξ₀ (Fin.last m))).trans (by rw [map_add, map_neg])),
    hC, hochschildU, hU, map_sub, map_add, ← AlgHom.coe_toRingHom,
    IsTwistedAction.map_cycleCorrection, map_mul, map_mul, map_hThree]
  simp only [AlgHom.coe_toRingHom, ← hochschildX_eq_hochschildEnd_xr]
  change _ - hThree l (hochschildX Z Finset.univ b) (hochschildX Z Finset.univ a) _ * _ + _ = _
  rw [hThree_comm_outer (hX _ _) (hX _ _) (hX _ _)]
  abel

/-- With the variables `y` identified the differential of the model is that of the componentwise
homotopies. -/
theorem rename_comp_yifiedD_stabilised (T' : TwistedAction Z σ) {ι : Type} {lab : Fin (m + 1) → ι}
    {c : ι} (hlab : ∀ i, lab i = c) {g : Quotient (Equiv.Perm.SameCycle.setoid σ) → ι}
    (hg : ∀ q, g q = c) {ξ₀ : Fin (m + 1) → Z.biCentralizer} {β : Z.biCentralizer}
    (h0 : ∀ i, i ≠ Fin.last m → T'.ξ i.castSucc = (ξ₀ i).1)
    (ha : T'.ξ (Fin.last m).castSucc = β.1)
    (hb : T'.ξ (Fin.last (m + 1)) = -β.1 + (ξ₀ (Fin.last m)).1) :
    Z.familyD lab ξ₀ ∘ₗ LinearMap.rTensor (Z.HochschildTotal Finset.univ)
        (MvPolynomial.rename (R := k) g).toLinearMap =
      LinearMap.rTensor _ (MvPolynomial.rename (R := k) g).toLinearMap ∘ₗ T'.yifiedD := by
  let H := Z.hochschildEnd (Finset.univ : Finset (Fin (m + 1 + 1)))
  have hs : ∑ p, T'.hochschildXi Finset.univ p = ∑ i, H (ξ₀ i) := by
    have hl : T'.hochschildXi Finset.univ (Fin.last (m + 1)) = -H β + H (ξ₀ (Fin.last m)) := by
      rw [← map_neg, ← map_add]
      exact congrArg H (Subtype.ext hb)
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m),
      Fin.sum_univ_castSucc (n := m), hl,
      show T'.hochschildXi Finset.univ (Fin.last m).castSucc = H β from
        congrArg H (Subtype.ext ha), add_assoc (Finset.sum _ _), add_neg_cancel_left]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ =>
      congrArg H (Subtype.ext (h0 _ (Fin.castSucc_lt_last i).ne)))
  rw [yifiedD, rename_comp_extensionDifferential, show lab = fun _ => c from funext hlab,
    show g ∘ (fun i => Quotient.mk _ i) = fun _ : Fin (m + 1 + 1) => c from funext fun i => hg _]
  refine congrArg (· ∘ₗ _) ?_
  simp only [familyD, extensionDifferential, ← Finset.mul_sum, ← map_sum]
  exact congrArg (fun s => scalarEnd ι (Z.hochschildDifferential Finset.univ) +
    coeffMulX _ c * scalarEnd ι s) ((map_sum H ξ₀ _).trans hs.symm)

end TwistedAction

end Soergel
