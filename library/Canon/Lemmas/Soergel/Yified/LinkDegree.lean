import Canon.Lemmas.Soergel.Yified.TautologicalHomology

/-!
# The degree of the tautological operators of links

Along any number of cycles the homotopy `u l` with the corrections of the cycles has bidegree
`(2 l, -2)`, and the tautological operator `F l` has tridegree `(2 l, 0, -2)` on the y-ified
homology.

## Main results

* `Soergel.TwistedAction.tautologicalHomology_link_mem_homologyPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace IsTwistedAction

variable {ι A B : Type*} [Fintype ι] [Ring A] [Ring B]

/-- A ring homomorphism carries the corrections of the cycles to those of the images. -/
theorem map_linkCorrection (f : A →+* B) (σ : Equiv.Perm ι) (x ξ : ι → A)
    (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → ι) (hR : ∀ c, Quotient.mk _ (R c) = c)
    (l : ℕ) :
    f (linkCorrection σ x ξ R hR l) =
      linkCorrection σ (fun i => f (x i)) (fun i => f (ξ i)) R hR l := by
  simp [linkCorrection, map_cycleCorrection]

end IsTwistedAction

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ) (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n)
  (hR : ∀ c, Quotient.mk _ (R c) = c)

/-- The homotopy corrected along every cycle has bidegree `(2 l, -2)`. -/
theorem hasBidegree_u_add_linkCorrection (l : ℕ) :
    M.HasBidegree ((⟨T.u l, T.u_mem_biCentralizer l⟩ + linkCorrection σ
      (fun i => (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer))
      (fun i => ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) R hR l : M.biCentralizer) :
        Module.End k M.carrier) (2 * l) (-2) := by
  classical
  refine (T.hasBidegree_u l).add ?_
  rw [← Subalgebra.coe_val, ← AlgHom.coe_toRingHom, IsTwistedAction.map_linkCorrection]
  refine hasBidegree_sum fun c _ => ?_
  rw [cycleCorrection]
  refine hasBidegree_sum fun m _ => ?_
  refine ((hasBidegree_hThree (hasBidegree_xl _) (hasBidegree_xl _) (hasBidegree_xl _) l).mul
    ((T.hasBidegree_ξ _).mul (hasBidegree_sum fun i _ => T.hasBidegree_ξ _))).of_eq ?_ rfl
  ring

/-- On Hochschild cohomology the corrected homotopy is that of the complex. -/
theorem hochschildU_add_linkCorrection_eq_hochschildEnd (S : Finset (Fin n)) (l : ℕ) :
    T.hochschildU S l + linkCorrection σ (hochschildX M S) (T.hochschildXi S) R hR l =
      M.hochschildEnd S (⟨T.u l, T.u_mem_biCentralizer l⟩ + linkCorrection σ
        (fun i => (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer))
        (fun i => ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) R hR l) := by
  rw [map_add]
  exact congrArg _
    (IsTwistedAction.map_linkCorrection (M.hochschildEnd S).toRingHom σ _ _ R hR l).symm

/-- The operator of a link on the y-ified complex has tridegree `(2 l, 0, -2)`. -/
theorem linkClass_mem_extensionPiece (l : ℕ) {a j b : ℤ}
    {v : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ}
    (hv : v ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b) :
    T.linkClass R hR l v ∈
      extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) (a + 2 * l) (b - 2) := by
  classical
  have hX : ∀ (r : Fin n) (p c : ℕ) {a b : ℤ} {w : M.HochschildTotal Finset.univ},
      w ∈ M.hochschildPiece Finset.univ a j b →
      ((c : Module.End k (M.HochschildTotal Finset.univ)) * hochschildX M Finset.univ r ^ p) w ∈
        M.hochschildPiece Finset.univ (a + 2 * p) j (b + 0) := by
    intro r p c a b w hw
    rw [hochschildX, ← map_pow, Module.End.mul_apply, Module.End.natCast_apply]
    refine nsmul_mem (hochschildEnd_mem_hochschildPiece Finset.univ ?_ hw) _
    rw [SubmonoidClass.coe_pow]
    exact ((hasBidegree_xl r).pow p).of_eq (by ring) (by ring)
  rw [linkClass, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun c _ => ?_) ?_
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [show ((0 : ℕ) : Module.End k (M.HochschildTotal Finset.univ)) = 0 from Nat.cast_zero,
        zero_mul, map_zero, mul_zero, LinearMap.zero_apply]
      exact zero_mem _
    rw [Module.End.mul_apply]
    have h := scalarEnd_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b)
      (f := (l : Module.End k (M.HochschildTotal Finset.univ)) *
        hochschildX M Finset.univ (R c) ^ (l - 1))
      (p := 2 * ((l - 1 : ℕ) : ℤ)) (q := 0) (fun a b w hw => hX (R c) (l - 1) l hw) hv
    have := coeffDeriv_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b) c h
    rwa [show a + 2 * ((l - 1 : ℕ) : ℤ) + 2 = a + 2 * l by omega,
      show b + 0 - 2 = b - 2 by ring] at this
  · rw [hochschildU_add_linkCorrection_eq_hochschildEnd, sub_eq_add_neg]
    exact scalarEnd_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b)
      (fun a b w hw => hochschildEnd_mem_hochschildPiece Finset.univ
        (T.hasBidegree_u_add_linkCorrection R hR l) hw) hv

/-- **The operators `F l` of a link have tridegree `(2 l, 0, -2)`.** -/
theorem tautologicalHomology_link_mem_homologyPiece (l : ℕ) {a j b : ℤ} {z : T.YifiedHomology}
    (hz : z ∈ T.homologyPiece a j b) :
    T.tautologicalHomology R hR l z ∈ T.homologyPiece (a + 2 * l) j (b - 2) := by
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨hw, h⟩ := T.homologyEnd_mk ⟨T.linkClass R hR l,
    T.mem_centralizer_of_commute (T.commute_linkClass_yifiedD R hR l)⟩ v
  exact ⟨⟨_, hw⟩, T.linkClass_mem_extensionPiece R hR l hv, h.symm⟩

end TwistedAction

end Soergel
