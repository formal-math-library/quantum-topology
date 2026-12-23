import Canon.Lemmas.Soergel.Yified.TautologicalHomology

/-!
# The tautological operators of links

For the operators `F l = ∑ c, l x_c ^ (l - 1) ∂/∂y_c + u l` on the y-ified homology of any
twisted action, with any number of cycles: they commute with one another and with every `x i`,
their commutator with `y c` is `l x_c ^ (l - 1)`, and `F 1` is the sum of the `∂/∂y_c` as soon
as the first higher homotopy vanishes, as it does for the complexes of braid words.

## Main results

* `Soergel.TwistedAction.tautologicalHomology_link_comm`.
* `Soergel.TwistedAction.tautologicalHomology_link_comp_xAct`.
* `Soergel.TwistedAction.tautologicalHomology_link_commutator_yAct`.
* `Soergel.TwistedAction.linkClass_one`, `Soergel.rouquierAction_u_one`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- On a pure tensor the first higher homotopy of a tensor product has no mixed term. -/
theorem TwistedAction.tensor_u_one_tmul {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (m : M.carrier) (m' : N.carrier) :
    (S.tensor T).u 1 (tmul M N m m') = tmul M N (S.u 1 m) m' + tmul M N m (T.u 1 m') := by
  simp [TwistedAction.tensor, tensorHigher, tensorLeftEnd_tmul, tensorRightEnd_tmul]

/-- The first higher homotopy on the Rouquier complex of a braid word vanishes. -/
theorem rouquierAction_u_one (w : List (Fin (n - 1) × Bool)) :
    (rouquierAction k n w).u 1 = 0 := by
  change (TwistedAction.word k n w).u 1 = 0
  induction w with
  | nil => rfl
  | cons a w ih =>
    refine tensor_ext _ _ fun m m' => ((TwistedAction.letter k n a).tensor_u_one_tmul
      (TwistedAction.word k n w) m m').trans ?_
    rw [show (TwistedAction.letter k n a).u 1 = 0 by rcases a with ⟨i, _ | _⟩ <;> rfl, ih]
    exact (congrArg₂ (· + ·) (zero_tmul _ (rouquierEH k n w) m')
      (tmul_zero _ (rouquierEH k n w) m)).trans (add_zero 0)

namespace TwistedAction

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)
  (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n) (hR : ∀ c, Quotient.mk _ (R c) = c)

/-- The corrected higher homotopy commutes with the variables. -/
theorem commute_hochschildX_add_linkCorrection (i : Fin n) (l : ℕ) :
    Commute (hochschildX M Finset.univ i) (T.hochschildU Finset.univ l +
      linkCorrection σ (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) R hR l) :=
  have h := T.isTwistedAction_hochschild Finset.univ (Finset.erase_subset i Finset.univ)
  (h.x_u i l).add_right
    (commute_linkCorrection hR (h.x_x i) (fun a b => (h.x_ξ i a).mul_right (h.x_ξ i b)) l)

/-- The corrected higher homotopies commute with one another. -/
theorem commute_add_linkCorrection (l m : ℕ) :
    Commute (T.hochschildU Finset.univ l +
        linkCorrection σ (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) R hR l)
      (T.hochschildU Finset.univ m +
        linkCorrection σ (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) R hR m) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid σ)) := ⟨fun c => (R c).elim0⟩
    rw [linkCorrection, linkCorrection, Fintype.sum_empty, Fintype.sum_empty, add_zero, add_zero]
    exact (show Commute (⟨T.u l, T.u_mem_biCentralizer l⟩ : M.biCentralizer)
      ⟨T.u m, T.u_mem_biCentralizer m⟩ from
        Subtype.ext (T.isTwistedAction.u_u l m).eq).map (M.hochschildEnd Finset.univ)
  have h := T.isTwistedAction_hochschild Finset.univ (r := ⟨0, hn⟩) (Finset.erase_subset _ _)
  have hu : ∀ p q, Commute (T.hochschildU Finset.univ p)
      (linkCorrection σ (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) R hR q) :=
    fun p q => commute_linkCorrection hR (fun i => (h.x_u i p).symm)
      (fun a b => (h.u_ξ p a).mul_right (h.u_ξ p b)) q
  refine ((h.u_u l m).add_right (hu l m)).add_left ((hu m l).symm.add_right ?_)
  refine (commute_linkCorrection hR (fun i => ?_) (fun a b => ?_) l).symm
  · exact (commute_linkCorrection hR (h.x_x i) (fun a b => (h.x_ξ i a).mul_right (h.x_ξ i b))
      m).symm
  · exact (commute_linkCorrection hR (fun i => ((h.x_ξ i a).mul_right (h.x_ξ i b)).symm)
      (fun c d => (h.commute_ξ_mul_ξ a c d).mul_left (h.commute_ξ_mul_ξ b c d)) m).symm

/-- The operators on the complex commute with one another. -/
theorem commute_linkClass (l m : ℕ) : Commute (T.linkClass R hR l) (T.linkClass R hR m) := by
  classical
  set x := hochschildX M Finset.univ
  have hxx : ∀ i j, Commute (x i) (x j) := fun i j =>
    (show Commute (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer)
      ⟨M.xl j, xl_mem_biCentralizer M j⟩ from
        Subtype.ext (M.xl_comm i j)).map (M.hochschildEnd Finset.univ)
  have hg : ∀ (p : ℕ) (i : Fin n) (f : Module.End k (M.HochschildTotal Finset.univ)),
      Commute (x i) f →
        Commute ((p : Module.End k (M.HochschildTotal Finset.univ)) * x i ^ (p - 1)) f :=
    fun p i f hf => (Nat.cast_commute p f).mul_left (hf.pow_left _)
  have hA : ∀ (p : ℕ) (c : Quotient (Equiv.Perm.SameCycle.setoid σ))
      (f : Module.End k (M.HochschildTotal Finset.univ)), Commute (x (R c)) f →
      Commute (coeffDeriv _ c * scalarEnd _
          ((p : Module.End k (M.HochschildTotal Finset.univ)) * x (R c) ^ (p - 1)))
        (scalarEnd _ f) := fun p c f hf =>
    (commute_coeffEnd_scalarEnd _ _).mul_left ((hg p _ f hf).map _)
  refine ((Commute.sum_left _ _ _ fun c _ => Commute.sum_right _ _ _ fun c' _ => ?_).add_right
    (Commute.sum_left _ _ _ fun c _ => hA l c _
      (T.commute_hochschildX_add_linkCorrection R hR (R c) m))).add_left
    ((Commute.sum_right _ _ _ fun c _ => (hA m c _
      (T.commute_hochschildX_add_linkCorrection R hR (R c) l)).symm).add_right
        ((T.commute_add_linkCorrection R hR l m).map _))
  refine ((commute_coeffDeriv c c').mul_left (commute_coeffEnd_scalarEnd _ _).symm).mul_right ?_
  exact hA l c _ (hg m _ _ (hxx (R c') (R c))).symm

/-- The operators on the complex commute with the variables `x`. -/
theorem commute_linkClass_scalarEnd_hochschildX (l : ℕ) (i : Fin n) :
    Commute (T.linkClass R hR l) (scalarEnd _ (hochschildX M Finset.univ i)) := by
  classical
  refine (Commute.sum_left _ _ _ fun c _ => ?_).add_left
    ((T.commute_hochschildX_add_linkCorrection R hR i l).symm.map _)
  exact (commute_coeffEnd_scalarEnd _ _).mul_left (((Nat.cast_commute l _).mul_left
    ((((show Commute (⟨M.xl (R c), xl_mem_biCentralizer M (R c)⟩ : M.biCentralizer)
      ⟨M.xl i, xl_mem_biCentralizer M i⟩ from
        Subtype.ext (M.xl_comm (R c) i)).map (M.hochschildEnd Finset.univ))).pow_left _)).map _)

/-- **The tautological operators of a link commute with one another.** -/
theorem tautologicalHomology_link_comm (l m : ℕ) :
    T.tautologicalHomology R hR l * T.tautologicalHomology R hR m =
      T.tautologicalHomology R hR m * T.tautologicalHomology R hR l :=
  (map_mul T.homologyEnd _ _).symm.trans ((congrArg T.homologyEnd
    (Subtype.ext (T.commute_linkClass R hR l m).eq)).trans (map_mul T.homologyEnd _ _))

/-- **The tautological operators of a link commute with every `x i`.** -/
theorem tautologicalHomology_link_comp_xAct (l : ℕ) (i : Fin n) :
    T.tautologicalHomology R hR l * T.xAct i = T.xAct i * T.tautologicalHomology R hR l :=
  (map_mul T.homologyEnd _ _).symm.trans ((congrArg T.homologyEnd
    (Subtype.ext (T.commute_linkClass_scalarEnd_hochschildX R hR l i).eq)).trans
      (map_mul T.homologyEnd _ _))

/-- On the complex the commutator of `F l` with `y c` is `l x_c ^ (l - 1)`. -/
theorem linkClass_mul_coeffMulX (l : ℕ) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    T.linkClass R hR l * coeffMulX _ c =
      scalarEnd _ ((l : Module.End k (M.HochschildTotal Finset.univ)) *
        hochschildX M Finset.univ (R c) ^ (l - 1)) + coeffMulX _ c * T.linkClass R hR l := by
  classical
  have hc : ∀ f : Module.End k (M.HochschildTotal Finset.univ),
      Commute (coeffMulX _ c) (scalarEnd (Quotient (Equiv.Perm.SameCycle.setoid σ)) f) :=
    commute_coeffEnd_scalarEnd _
  rw [linkClass, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, ← (hc _).eq, ← add_assoc]
  refine congrArg (· + _) ?_
  simp_rw [mul_assoc, ← (hc _).eq, ← mul_assoc, coeffDeriv_mul_coeffMulX, add_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  refine congrArg (· + _) ?_
  rw [Finset.sum_eq_single c (fun d _ hd => by rw [if_neg hd, zero_mul])
    (fun h => absurd (Finset.mem_univ c) h), if_pos rfl, one_mul]

/-- **The commutator of `F l` with `y c` is `l x_c ^ (l - 1)`.** -/
theorem tautologicalHomology_link_commutator_yAct (l : ℕ)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    T.tautologicalHomology R hR l * T.yAct c =
      (l : k) • T.xAct (R c) ^ (l - 1) + T.yAct c * T.tautologicalHomology R hR l := by
  have hx : (scalarEnd _ (hochschildX M Finset.univ (R c)) : Module.End k T.YifiedComplex) ∈
      Subalgebra.centralizer k {T.yifiedDifferential} :=
    T.mem_centralizer_of_commute (commute_scalarEnd_extensionDifferential
      (commute_X_hochschildD M Finset.univ (R c))
      (fun p => (show Commute (⟨M.xl (R c), xl_mem_biCentralizer M (R c)⟩ : M.biCentralizer)
        ⟨T.ξ p, T.xi_mem_biCentralizer p⟩ from
          Subtype.ext (T.isTwistedAction.x_ξ (R c) p).eq).map (M.hochschildEnd Finset.univ)) _)
  have hy : (coeffMulX _ c : Module.End k T.YifiedComplex) ∈
      Subalgebra.centralizer k {T.yifiedDifferential} :=
    T.mem_centralizer_of_commute (commute_coeffMulX_extensionDifferential _ _ _ _)
  have hF := T.mem_centralizer_of_commute (T.commute_linkClass_yifiedD R hR l)
  have key : (⟨_, hF⟩ : Subalgebra.centralizer k {T.yifiedDifferential}) * ⟨_, hy⟩ =
      (l : k) • (⟨_, hx⟩ : Subalgebra.centralizer k {T.yifiedDifferential}) ^ (l - 1) +
        ⟨_, hy⟩ * ⟨_, hF⟩ := by
    refine Subtype.ext ((T.linkClass_mul_coeffMulX R hR l c).trans (congrArg₂ (· + ·) ?_ rfl))
    rw [map_mul, map_natCast, map_pow, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k]
    rfl
  have h := congrArg T.homologyEnd key
  rw [map_mul, map_add, map_smul, map_pow, map_mul] at h
  exact h

open scoped Classical in
/-- **`F 1` is the sum of the derivatives `∂/∂y_c`** when the first higher homotopy vanishes. -/
theorem linkClass_one (hu : T.u 1 = 0) :
    T.linkClass R hR 1 = ∑ c, coeffDeriv _ c := by
  classical
  have h0 : T.hochschildU Finset.univ 1 = 0 := by
    rw [hochschildU, show (⟨T.u 1, T.u_mem_biCentralizer 1⟩ : M.biCentralizer) = 0 from
      Subtype.ext hu, map_zero]
  have hC : linkCorrection σ (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) R hR 1 = 0 :=
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun p _ => by rw [hThree_one, zero_mul]
  rw [linkClass, h0, hC, add_zero, map_zero, add_zero]
  simp

end TwistedAction

end Soergel
