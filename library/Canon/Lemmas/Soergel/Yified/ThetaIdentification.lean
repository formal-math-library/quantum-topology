import Canon.Lemmas.Soergel.Yified.Box
import Canon.Lemmas.Soergel.Yified.NaturalHomotopy
import Canon.Lemmas.Soergel.Yified.Translation

/-!
# The identification of exterior generators along a translation

If the commutators of an operator with the operators `theta l` of the Koszul complex are scalars
`c l` up to null homotopies, compatibly with the homotopies `ξ`, then `∑ c l e l` acts by zero on
y-ified homology. A translation at the strand `i` thus identifies the exterior generators of `i`
and `σ i`; on `boxtimes M N` the generators of the slot `i` of the first block and of the slot
`σ i` of the second act by opposite operators.

## Main results

* `Soergel.BimoduleComplex.exists_wedge_homotopy`.
* `Soergel.TwistedAction.labelledTheta_eq_of_translation`,
  `Soergel.TwistedAction.boxTheta_add_eq_zero`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

/-- A symmetric family against anticommuting elements of square zero sums to zero. -/
theorem sum_symm_mul_anticomm_eq_zero {A κ : Type*} [Ring A] [Fintype κ] (a : κ → κ → A)
    (e : κ → A) (ha : ∀ i j, a i j = a j i) (he : ∀ i, e i * e i = 0)
    (hee : ∀ i j, e i * e j = -(e j * e i)) : ∑ i, ∑ j, a i j * (e i * e j) = 0 := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp heq => ?_)
    (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun p _ => rfl)
  · rw [ha p.2 p.1, hee p.2 p.1, mul_neg, add_neg_cancel]
  · refine hp ?_
    rw [show p.2 = p.1 from congrArg Prod.fst heq, he, mul_zero]

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} (M : BimoduleComplex k n)

/-- The operator `∑ l, η l ∧ e l` on Koszul cochains. -/
def wedgeSum (η : Fin n → Module.End k M.carrier) :
    Module.End k (M.KoszulCochains Finset.univ) :=
  ∑ l, M.componentwise Finset.univ (η l) * M.exteriorMul Finset.univ l

theorem componentwise_mul_exteriorMul_mul (f g : Module.End k M.carrier) (i j : Fin n) :
    M.componentwise Finset.univ f * M.exteriorMul Finset.univ i *
        (M.componentwise Finset.univ g * M.exteriorMul Finset.univ j) =
      M.componentwise Finset.univ (f * g) *
        (M.exteriorMul Finset.univ i * M.exteriorMul Finset.univ j) := by
  rw [map_mul, ((M.commute_componentwise_wedge Finset.univ g i).symm).mul_mul_mul_comm]

theorem wedgeSum_mul_koszulOn {η : Fin n → Module.End k M.carrier}
    (hη : ∀ l m, η l * M.theta m - M.theta m * η l = η m * M.theta l - M.theta l * η m) :
    M.wedgeSum η * M.koszulOn Finset.univ = -(M.koszulOn Finset.univ * M.wedgeSum η) := by
  rw [eq_neg_iff_add_eq_zero, wedgeSum, koszulOn, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun m l => M.componentwise Finset.univ (M.theta m) *
      M.exteriorMul Finset.univ m * (M.componentwise Finset.univ (η l) *
      M.exteriorMul Finset.univ l)), ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_)
    (sum_symm_mul_anticomm_eq_zero
      (fun l m => M.componentwise Finset.univ (η l * M.theta m - M.theta m * η l))
      (M.exteriorMul Finset.univ) (fun l m => congrArg _ (hη l m))
      (M.wedge_mul_self Finset.univ) (M.wedge_mul_wedge Finset.univ))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [componentwise_mul_exteriorMul_mul, componentwise_mul_exteriorMul_mul,
    M.wedge_mul_wedge Finset.univ m l,
    mul_neg (M.componentwise Finset.univ (M.theta m * η l))
      (M.exteriorMul Finset.univ l * M.exteriorMul Finset.univ m),
    ← sub_eq_add_neg, ← sub_mul, ← map_sub]

theorem componentwise_mul_koszulOn_sub (f : Module.End k M.carrier) :
    M.componentwise Finset.univ f * M.koszulOn Finset.univ -
        M.koszulOn Finset.univ * M.componentwise Finset.univ f =
      ∑ l, M.componentwise Finset.univ (f * M.theta l - M.theta l * f) *
        M.exteriorMul Finset.univ l := by
  rw [koszulOn, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc (M.componentwise Finset.univ (M.theta l)),
    ← (M.commute_componentwise_wedge Finset.univ f l).eq, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, ← sub_mul, ← map_sub]

theorem componentwise_mul_wedgeSum_add (f : Module.End k M.carrier)
    (η : Fin n → Module.End k M.carrier) :
    M.componentwise Finset.univ f * M.wedgeSum η + M.wedgeSum η * M.componentwise Finset.univ f =
      ∑ l, M.componentwise Finset.univ (f * η l + η l * f) * M.exteriorMul Finset.univ l := by
  rw [wedgeSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc (M.componentwise Finset.univ (η l)),
    ← (M.commute_componentwise_wedge Finset.univ f l).eq, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, ← add_mul, ← map_add]

/-- If `[Δ, theta l]` is the scalar `c l` plus `[d, η l]`, and `[Δξ m, theta l] = [ξ m, η l]`,
then `∑ c l e l` on Hochschild cohomology is null-homotopic for every `HH(d) + ∑ y HH(ξ)`. -/
theorem exists_wedge_homotopy {κ : Type} [Fintype κ] (lab : κ → ι) (ξ : κ → M.biCentralizer)
    (c : Fin n → k) (Δ : Module.End k M.carrier) (Δξ : κ → Module.End k M.carrier)
    (η : Fin n → Module.End k M.carrier)
    (hη : ∀ l m, η l * M.theta m - M.theta m * η l = η m * M.theta l - M.theta l * η m)
    (hΔ : ∀ l, Δ * M.theta l - M.theta l * Δ =
      c l • 1 + ((M.d : Module.End k M.carrier) * η l + η l * M.d))
    (hΔξ : ∀ m l, Δξ m * M.theta l - M.theta l * Δξ m = (ξ m).1 * η l + η l * (ξ m).1) :
    ∃ H : Module.End k (M.HochschildTotal Finset.univ),
      scalarEnd ι (∑ l, c l • M.hochschildWedge Finset.univ l) =
        extensionDifferential lab (M.hochschildDifferential Finset.univ)
            (fun m => M.hochschildEnd Finset.univ (ξ m)) * scalarEnd ι H +
          scalarEnd ι H * extensionDifferential lab (M.hochschildDifferential Finset.univ)
            fun m => M.hochschildEnd Finset.univ (ξ m) := by
  let K := M.koszulOn Finset.univ
  let A := stabilizer (LinearMap.ker K) ⊓ stabilizer (M.koszulBoundaries Finset.univ)
  let φ : A →ₐ[k] Module.End k (M.HochschildTotal Finset.univ) :=
    subquotientEnd (LinearMap.ker K) (M.koszulBoundaries Finset.univ)
  have hanti := M.wedgeSum_mul_koszulOn hη
  let e : A := ⟨M.wedgeSum η,
    mem_stabilizer_ker (g := -M.wedgeSum η) (by
      rw [neg_mul (M.wedgeSum η) (M.koszulOn Finset.univ), hanti, neg_neg]),
    mem_stabilizer_range (g := -M.wedgeSum η) (by
      rw [mul_neg (M.koszulOn Finset.univ) (M.wedgeSum η), hanti])⟩
  let u (f : M.biCentralizer) : A := ⟨M.componentwise Finset.univ f.1,
    mem_stabilizer_ker (M.commute_componentwise_koszulOn Finset.univ f.2).eq.symm,
    mem_stabilizer_range (M.commute_componentwise_koszulOn Finset.univ f.2).eq⟩
  let w (l : Fin n) : A := ⟨M.exteriorMul Finset.univ l, M.wedge_mem_stabilizer Finset.univ l⟩
  have hu : ∀ f, M.hochschildEnd Finset.univ f = φ (u f) := fun f =>
    Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  have hw : ∀ l, M.hochschildWedge Finset.univ l = φ (w l) := fun l => rfl
  have hφ : ∀ (a : A) (g : Module.End k M.carrier),
      a.1 = M.componentwise Finset.univ g * K - K * M.componentwise Finset.univ g → φ a = 0 := by
    intro a g h
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨-M.componentwise Finset.univ g v.1, ?_⟩
    change K (-M.componentwise Finset.univ g v.1) = a.1 v.1
    rw [h, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      show K v.1 = 0 from LinearMap.mem_ker.mp v.2, map_zero, zero_sub, map_neg]
  let dS : A := u ⟨M.d, TwistedAction.d_mem_biCentralizer M⟩
  refine ⟨-φ e, extensionDifferential_add_anticomm lab ?_ fun m => ?_⟩
  · rw [show M.hochschildDifferential Finset.univ = φ dS from hu _]
    simp only [hw, ← map_neg, ← map_smul, ← map_sum, ← map_mul, ← map_add]
    rw [← sub_eq_zero, ← map_sub]
    refine hφ _ Δ ?_
    have hs : ((∑ l, c l • w l : A) : Module.End k (M.KoszulCochains Finset.univ)) =
        ∑ l, c l • M.exteriorMul Finset.univ l := AddSubmonoidClass.coe_finsetSum _ _
    change ((∑ l, c l • w l : A) : Module.End k (M.KoszulCochains Finset.univ)) -
      (M.componentwise Finset.univ M.d * -M.wedgeSum η +
        -M.wedgeSum η * M.componentwise Finset.univ M.d) = _
    rw [hs, mul_neg (M.componentwise Finset.univ M.d) (M.wedgeSum η),
      neg_mul (M.wedgeSum η) (M.componentwise Finset.univ M.d), ← neg_add, sub_neg_eq_add]
    rw [componentwise_mul_wedgeSum_add, componentwise_mul_koszulOn_sub, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      rw [hΔ]; simp only [map_add, map_smul, map_one, add_mul, smul_mul_assoc, one_mul]
  · rw [hu, mul_neg, neg_mul, ← neg_add, neg_eq_zero, ← map_mul, ← map_mul, ← map_add]
    refine hφ _ (Δξ m) ?_
    change M.componentwise Finset.univ (ξ m).1 * M.wedgeSum η +
      M.wedgeSum η * M.componentwise Finset.univ (ξ m).1 = _
    rw [componentwise_mul_wedgeSum_add, componentwise_mul_koszulOn_sub]
    exact Finset.sum_congr rfl fun l _ => by rw [hΔξ]

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)}

/-- A translation at the strand `i` shows that the exterior generators of `i` and `σ i` act
alike. -/
theorem labelledTheta_eq_of_translation (T : TwistedAction M σ) (lab : Fin n → ι) (i : Fin n)
    (Δ : T.Translation i) : T.labelledTheta lab i = T.labelledTheta lab (σ i) := by
  classical
  have hη : ∀ l m, Δ.η l * M.theta m - M.theta m * Δ.η l =
      Δ.η m * M.theta l - M.theta l * Δ.η m := fun l m => by
    simp only [theta, mul_sub, sub_mul, (Δ.commute_xr_η _ _).eq]
    linear_combination (norm := abel) Δ.xl_η_symm l m
  have hΔ : ∀ l, Δ.Δ * M.theta l - M.theta l * Δ.Δ =
      ((if i = l then 1 else 0) - (if σ i = l then 1 else 0) : k) • 1 +
        ((M.d : Module.End k M.carrier) * Δ.η l + Δ.η l * M.d) := fun l => by
    simp only [theta, mul_sub, sub_mul, sub_smul, ite_smul, one_smul, zero_smul]
    linear_combination (norm := abel) Δ.Δ_xl l - Δ.Δ_xr l
  have hΔξ : ∀ m l, Δ.Δξ m * M.theta l - M.theta l * Δ.Δξ m =
      T.ξ m * Δ.η l + Δ.η l * T.ξ m := fun m l => by
    simp only [theta, mul_sub, sub_mul, (Δ.Δξ_xr m l).eq]
    rw [sub_sub_sub_cancel_right, Δ.Δξ_xl]
  obtain ⟨H, hH⟩ := M.exists_wedge_homotopy lab (fun m => ⟨T.ξ m, T.xi_mem_biCentralizer m⟩)
    (fun l => (if i = l then 1 else 0) - if σ i = l then 1 else 0) Δ.Δ Δ.Δξ Δ.η hη hΔ hΔξ
  refine OperatorHomology.act_eq_of_homotopy _ _ (scalarEnd ι H) (scalarEnd ι H) ?_
  refine Eq.trans ?_ hH
  simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, map_sub]

/-- A translation at the strand `i` of the first factor shows that on `boxtimes M N` the exterior
generators of the slot `i` of the first block and of the slot `σ i` of the second act by opposite
operators. -/
theorem boxTheta_add_eq_zero (T : TwistedAction M σ) (T' : TwistedAction N τ) (lab : Fin n → ι)
    (i : Fin n) (Δ : T.Translation i) :
    T.boxTheta T' lab (Fin.castAdd n i) + T.boxTheta T' lab (Fin.natAdd n (σ i)) = 0 := by
  classical
  let L : Module.End k M.carrier →ₐ[k] Module.End k (boxtimes M N).carrier :=
    Module.End.rTensorAlgHom k M.carrier N.carrier
  let R : Module.End k N.carrier →ₐ[k] Module.End k (boxtimes M N).carrier :=
    Module.End.lTensorAlgHom k N.carrier M.carrier
  have hLR : ∀ f g, Commute (L f) (R g) := fun f g => TensorProduct.ext' fun _ _ => rfl
  have hbr : ∀ f a g, L f * (L a - R g) - (L a - R g) * L f = L (f * a - a * f) := fun f a g => by
    rw [mul_sub, sub_mul, (hLR f g).eq, sub_sub_sub_cancel_right, map_sub, map_mul, map_mul]
  have hcast : ∀ q, (boxtimes M N).theta (Fin.castAdd n q) = L (M.xl q) - R (N.xr q) := fun q =>
    (boxtimes_theta_castAdd M N q).trans rfl
  have hnat : ∀ q, (boxtimes M N).theta (Fin.natAdd n q) = L (M.xr q) - R (N.xl q) := fun q =>
    (boxtimes_theta_natAdd M N q).trans rfl
  -- An odd operator `a ⊗ 1 + sign ⊗ g` against `η l ⊗ 1`.
  have hodd : ∀ (l : Fin n) (a : Module.End k M.carrier) (g : Module.End k N.carrier),
      (L a + L M.sign * R g) * L (Δ.η l) + L (Δ.η l) * (L a + L M.sign * R g) =
        L (a * Δ.η l + Δ.η l * a) := fun l a g => by
    rw [add_mul, mul_add, mul_assoc (L M.sign), ← (hLR (Δ.η l) g).eq, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      (Δ.hasBidegree_η l).sign_anticomm odd_neg_one, map_neg, map_add, neg_mul]
    abel
  let η' : Fin (n + n) → Module.End k (boxtimes M N).carrier :=
    Fin.addCases (fun l => L (Δ.η l)) 0
  let c : Fin (n + n) → k :=
    Fin.addCases (fun l => if i = l then 1 else 0) fun l => if σ i = l then 1 else 0
  have hxr : ∀ l m, Δ.η l * M.xr m - M.xr m * Δ.η l = 0 := fun l m => by
    rw [(Δ.commute_xr_η m l).eq, sub_self]
  have hη : ∀ l m, η' l * (boxtimes M N).theta m - (boxtimes M N).theta m * η' l =
      η' m * (boxtimes M N).theta l - (boxtimes M N).theta l * η' m := by
    intro l m
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      refine Fin.addCases (fun m => ?_) (fun m => ?_) m <;>
      simp only [η', Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, zero_mul, mul_zero,
        sub_zero, hcast, hnat, hbr, hxr, map_zero]
    refine congrArg L ?_
    linear_combination (norm := abel) Δ.xl_η_symm l m
  have hΔ : ∀ l, L Δ.Δ * (boxtimes M N).theta l - (boxtimes M N).theta l * L Δ.Δ =
      c l • 1 + (((boxtimes M N).d : Module.End k (boxtimes M N).carrier) * η' l +
        η' l * (boxtimes M N).d) := by
    intro l
    have hd : ((boxtimes M N).d : Module.End k (boxtimes M N).carrier) =
        L M.d + L M.sign * R N.d := TensorProduct.ext' fun _ _ => rfl
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [hcast, hbr, hd, show η' (Fin.castAdd n l) = L (Δ.η l) from Fin.addCases_left _, hodd,
        show c (Fin.castAdd n l) = if i = l then 1 else 0 from Fin.addCases_left _, Δ.Δ_xl,
        map_add, ite_smul, one_smul, zero_smul, apply_ite L, map_one, map_zero]
    · rw [hnat, hbr, show η' (Fin.natAdd n l) = 0 from Fin.addCases_right _,
        show c (Fin.natAdd n l) = if σ i = l then 1 else 0 from Fin.addCases_right _, Δ.Δ_xr,
        mul_zero, zero_mul, add_zero, add_zero, ite_smul, one_smul, zero_smul, apply_ite L,
        map_one, map_zero]
  have hΔξ : ∀ m l, L (Δ.Δξ m) * (boxtimes M N).theta l - (boxtimes M N).theta l * L (Δ.Δξ m) =
      (T.boxXi T' m).1 * η' l + η' l * (T.boxXi T' m).1 := by
    intro m l
    have hξ : (T.boxXi T' m).1 = L (T.ξ m) + L M.sign * R (T'.ξ (σ m)) :=
      TensorProduct.ext' fun _ _ => rfl
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [hcast, hbr, hξ, show η' (Fin.castAdd n l) = L (Δ.η l) from Fin.addCases_left _, hodd,
        Δ.Δξ_xl]
    · rw [hnat, hbr, show η' (Fin.natAdd n l) = 0 from Fin.addCases_right _,
        (Δ.Δξ_xr m l).eq, sub_self, map_zero, mul_zero, zero_mul, add_zero]
  obtain ⟨H, hH⟩ := (boxtimes M N).exists_wedge_homotopy lab (T.boxXi T') c (L Δ.Δ)
    (fun m => L (Δ.Δξ m)) η' hη hΔ hΔξ
  have hw : ∑ l, c l • (boxtimes M N).hochschildWedge Finset.univ l =
      (boxtimes M N).hochschildWedge Finset.univ (Fin.castAdd n i) +
        (boxtimes M N).hochschildWedge Finset.univ (Fin.natAdd n (σ i)) := by
    rw [Fin.sum_univ_add]
    simp only [c, Fin.addCases_left, Fin.addCases_right, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hw, map_add] at hH
  refine Eq.trans ?_ (OperatorHomology.act_eq_zero_of_homotopy
    ((T.commute_boxD_wedge T' lab _).add_right (T.commute_boxD_wedge T' lab _))
    (scalarEnd ι H) (scalarEnd ι H) hH)
  exact Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

end TwistedAction

end Soergel
