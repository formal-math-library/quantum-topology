import Canon.Lemmas.Soergel.Yified.Lefschetz.CrossingMaps
import Canon.Lemmas.Soergel.Yified.Lefschetz.Resolution
import Canon.Lemmas.Soergel.Yified.Structure
import Canon.Lemmas.Soergel.Yified.TautologicalHomology

/-!
# The crossing change on y-ified Hochschild cohomology

The maps between the complexes of the two crossings in front of a complex with a twisted action,
on the y-ified Hochschild complexes: their commutation rules with the differentials for labelled
strands and with the tautological operators of a class datum. The crossing change lifts to the
chain map `φ + (y lo - y hi) h`.

## Main definitions

* `Soergel.BimoduleComplex.liftHom`: a map of bimodules on the y-ified Hochschild cohomology.
* `Soergel.CrossingMaps.coneMap`: the lift of the crossing change.

## Main results

* `Soergel.CrossingMaps.commute_coneMap`, `Soergel.TwistedAction.labelledClass_mem`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex TwistedAction

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {A B C : BimoduleComplex k n} (ι : Type)

/-- The map of a map of bimodules on Hochschild cohomology with adjoined variables. -/
def liftHom (f : biHom A B) :
    MvPolynomial ι k ⊗[k] A.HochschildTotal Finset.univ →ₗ[k]
      MvPolynomial ι k ⊗[k] B.HochschildTotal Finset.univ :=
  LinearMap.lTensor _ (hochschildHom Finset.univ A B f)

theorem coeffEnd_comp_liftHom (f : biHom A B) (g : Module.End k (MvPolynomial ι k)) :
    coeffEnd _ g ∘ₗ liftHom ι f = liftHom ι f ∘ₗ coeffEnd _ g :=
  TensorProduct.ext' fun _ _ => rfl

theorem liftHom_comp (g : biHom B C) (f : biHom A B) :
    liftHom ι g ∘ₗ liftHom ι f = liftHom ι ⟨g.1 ∘ₗ f.1, biHom_comp g.2 f.2⟩ := by
  rw [liftHom, liftHom, liftHom, ← LinearMap.lTensor_comp, ← hochschildHom_comp]

theorem hochschildX_comp_hochschildHom (f : biHom A B) (j : Fin n) :
    hochschildX B Finset.univ j ∘ₗ hochschildHom Finset.univ A B f =
      hochschildHom Finset.univ A B f ∘ₗ hochschildX A Finset.univ j := by
  rw [hochschildX, hochschildX, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_eq_hochschildEnd,
    ← hochschildHom_comp, ← hochschildHom_comp]
  exact congrArg _ (Subtype.ext (LinearMap.ext fun m => (f.2.1 j m).symm))

theorem scalarEnd_linearCombination_comp_liftHom (f : biHom A B) (g : Fin n → k) :
    scalarEnd ι (Fintype.linearCombination k (hochschildX B Finset.univ) g) ∘ₗ liftHom ι f =
      liftHom ι f ∘ₗ
        scalarEnd ι (Fintype.linearCombination k (hochschildX A Finset.univ) g) := by
  refine TensorProduct.ext' fun p v => ?_
  simp only [liftHom, LinearMap.comp_apply, LinearMap.lTensor_tmul, scalarEnd_tmul,
    Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun u => g j • p ⊗ₜ[k] u)
    (LinearMap.congr_fun (hochschildX_comp_hochschildHom f j) v)

theorem liftHom_mem_extensionPiece {f : A.carrier →ₗ[k] B.carrier} {p q : ℤ}
    (hf : IsBimodHom A B p q f) {a j b : ℤ}
    {t : MvPolynomial ι k ⊗[k] A.HochschildTotal Finset.univ}
    (ht : t ∈ extensionPiece (fun a b => A.hochschildPiece Finset.univ a j b) a b) :
    liftHom ι ⟨f, hf.mem_biHom⟩ t ∈
      extensionPiece (fun a b => B.hochschildPiece Finset.univ a j b) (a + p) (b + q) := by
  have h : ∀ a' b' v, v ∈ A.hochschildPiece Finset.univ a' j b' →
      hochschildHom Finset.univ A B ⟨f, hf.mem_biHom⟩ v ∈
        B.hochschildPiece Finset.univ (a' + p) j (b' + q) :=
    fun _ _ _ hv => hochschildHom_mem_hochschildPiece _ hf hv
  exact lTensor_mem_extensionPiece (P := fun a b => A.hochschildPiece Finset.univ a j b)
    (Q := fun a b => B.hochschildPiece Finset.univ a j b) h ht

end BimoduleComplex

/-- An induced map carries the classes of the cycles of one piece into those of another. -/
theorem OperatorHomology.map_mem_piece {R : Type} {V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {D : Module.End R V} {E : Module.End R W}
    {F : V →ₗ[R] W}
    (h : E ∘ₗ F = F ∘ₗ D) {P : ℤ → ℤ → ℤ → Submodule R V} {Q : ℤ → ℤ → ℤ → Submodule R W}
    {a j b a' j' b' : ℤ} (hF : ∀ v ∈ P a j b, F v ∈ Q a' j' b') :
    (OperatorHomology.piece D P a j b).map (OperatorHomology.map F h) ≤
      OperatorHomology.piece E Q a' j' b' := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨_, hF v.1 hv, (OperatorHomology.map_mk F h v).symm⟩

namespace TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The operator of a datum has tridegree `(4, 0, -2)`. -/
theorem labelledClass_mem {ι : Type} [Fintype ι] (T : TwistedAction M σ) (G : ι → Fin n → k)
    (A : Fin n → Fin n → k) {a j b : ℤ}
    {z : MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ}
    (hz : z ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b) :
    T.labelledClass G A z ∈
      extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) (a + 4) (b - 2) := by
  have hξ : ∀ l a' b' v, v ∈ M.hochschildPiece Finset.univ a' j b' →
      T.hochschildXi Finset.univ l v ∈ M.hochschildPiece Finset.univ (a' + 2) j (b' + -1) :=
    fun l _ _ _ hv => hochschildEnd_mem_hochschildPiece Finset.univ (T.hasBidegree_ξ l) hv
  have hL : ∀ c a' b' v, v ∈ M.hochschildPiece Finset.univ a' j b' →
      Fintype.linearCombination k (hochschildX M Finset.univ) (G c) v ∈
        M.hochschildPiece Finset.univ (a' + 2) j (b' + 0) := fun c a' b' v hv => by
    simp only [Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      add_zero]
    exact sum_mem fun l _ =>
      Submodule.smul_mem _ _ (M.hochschildX_mem_hochschildPiece _ l hv)
  have hu : ∀ a' b' v, v ∈ M.hochschildPiece Finset.univ a' j b' →
      (T.hochschildU Finset.univ 2 + quadraticPart (T.hochschildXi Finset.univ) A) v ∈
        M.hochschildPiece Finset.univ (a' + 4) j (b' + -2) := fun a' b' v hv => by
    simp only [LinearMap.add_apply, quadraticPart, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply]
    refine add_mem ?_ (sum_mem fun p _ => sum_mem fun q _ => Submodule.smul_mem _ _ ?_)
    · exact hochschildEnd_mem_hochschildPiece Finset.univ
        ((T.hasBidegree_u 2).of_eq (by norm_num) rfl) hv
    · have := hξ p _ _ _ (hξ q _ _ _ hv)
      rwa [show a' + 2 + 2 = a' + 4 by ring, show b' + -1 + -1 = b' + -2 by ring] at this
  rw [labelledClass, classOperator, extensionClass, LinearMap.add_apply, LinearMap.sum_apply,
    sub_eq_add_neg b 2]
  refine add_mem (sum_mem fun c _ => ?_)
    (scalarEnd_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b) hu hz)
  have := coeffDeriv_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b)
    (id c) (scalarEnd_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b)
      (hL c) hz)
  rwa [show a + 2 + 2 = a + 4 by ring, show b + 0 - 2 = b + -2 by ring] at this

end TwistedAction

section Coefficients

variable {k : Type} [CommRing k] {ι κ : Type} [Fintype ι] [Fintype κ] {V : Type} [AddCommGroup V]
  [Module k V]

/-- The commutator of the operator of a datum with a multiplication by a variable. -/
theorem classOperator_mul_coeffMulX (x ξ : κ → Module.End k V) (u : Module.End k V)
    (G : ι → κ → k) (A : κ → κ → k) (c : ι) :
    classOperator x ξ u G A * coeffMulX V c = coeffMulX V c * classOperator x ξ u G A +
      scalarEnd ι (Fintype.linearCombination k x (G c)) := by
  classical
  have hc : ∀ f : Module.End k V, Commute (scalarEnd ι f) (coeffMulX V c) := fun f =>
    (commute_coeffEnd_scalarEnd _ _).symm
  rw [classOperator, extensionClass, add_mul, mul_add, (hc _).eq,
    add_right_comm _ _ (scalarEnd ι _),
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · simp only [id]
    rw [mul_assoc, (hc _).eq, ← mul_assoc, coeffDeriv_mul_coeffMulX, if_pos rfl, add_mul, one_mul,
      mul_assoc, add_sub_cancel_left]
  · intro b _ hb
    rw [mul_assoc, (hc _).eq, ← mul_assoc, ← mul_assoc]
    rw [coeffDeriv_mul_coeffMulX]
    simp only [id, if_neg hb, add_zero, sub_self]
  · simp

/-- A map that intertwines the variables intertwines the operators of a datum up to its defect on
the scalar parts. -/
theorem lTensor_comp_classOperator_add {W : Type} [AddCommGroup W] [Module k W]
    {x ξ : κ → Module.End k V} {u : Module.End k V} {x' ξ' : κ → Module.End k W}
    {u' : Module.End k W} {G : ι → κ → k} {A A' : κ → κ → k} {f r : V →ₗ[k] W}
    (hx : ∀ i, x' i ∘ₗ f = f ∘ₗ x i)
    (h : f ∘ₗ (u + quadraticPart ξ A) = (u' + quadraticPart ξ' A') ∘ₗ f + r) :
    LinearMap.lTensor (MvPolynomial ι k) f ∘ₗ classOperator x ξ u G A =
      classOperator x' ξ' u' G A' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) f +
        LinearMap.lTensor (MvPolynomial ι k) r := by
  refine TensorProduct.ext' fun p v => ?_
  have hL : ∀ c, f (Fintype.linearCombination k x (G c) v) =
      Fintype.linearCombination k x' (G c) (f v) := fun c => by
    simp only [Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.congr_fun (hx i) v).symm
  have hr := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hr
  simp only [classOperator, extensionClass, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply, LinearMap.lTensor_tmul, scalarEnd_tmul, coeffDeriv,
    coeffEnd_tmul, map_add, map_sum, hL, add_assoc]
  simp only [← TensorProduct.tmul_add, ← map_add, hr, add_assoc]

omit [Fintype ι] in
theorem comp_quadraticPart {W : Type} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (ξ : κ → Module.End k V) (A : κ → κ → k) :
    f ∘ₗ quadraticPart ξ A = ∑ a, ∑ b, A a b • (f ∘ₗ (ξ a * ξ b)) :=
  LinearMap.ext fun v => by simp [quadraticPart]

omit [Fintype ι] in
theorem quadraticPart_comp_map {W : Type} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (ξ : κ → Module.End k W) (A : κ → κ → k) :
    quadraticPart ξ A ∘ₗ f = ∑ a, ∑ b, A a b • ((ξ a * ξ b) ∘ₗ f) :=
  LinearMap.ext fun v => by simp [quadraticPart]

omit [Fintype ι] in
theorem sum_comp_map {W : Type} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (g : κ → Module.End k W) : (∑ a, g a) ∘ₗ f = ∑ a, g a ∘ₗ f :=
  LinearMap.ext fun v => by simp

omit [Fintype ι] in
theorem map_comp_sum {W : Type} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (g : κ → Module.End k V) : f ∘ₗ (∑ a, g a) = ∑ a, f ∘ₗ g a :=
  LinearMap.ext fun v => by simp

end Coefficients

section Swap

variable {k : Type} [CommRing k] {κ : Type} [Fintype κ] {R : Type*} [Ring R] [Algebra k R]

theorem quadraticPart_comp (s : Equiv.Perm κ) (η : κ → R) (A : κ → κ → k) :
    quadraticPart η (fun a b => A (s a) (s b)) = quadraticPart (fun j => η (s.symm j)) A := by
  refine (Fintype.sum_equiv s _ _ fun a => Fintype.sum_equiv s _ _ fun b => ?_)
  simp

end Swap

section Expansion

variable {k : Type} [CommRing k] {ι κ : Type} [Fintype κ] {V W : Type} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

theorem lTensor_comp_extensionDifferential (c : κ → ι) (d : Module.End k V)
    (ξ : κ → Module.End k V) (f : V →ₗ[k] W) :
    LinearMap.lTensor (MvPolynomial ι k) f ∘ₗ extensionDifferential c d ξ =
      LinearMap.lTensor (MvPolynomial ι k) (f ∘ₗ d) +
        ∑ j, coeffMulX W (c j) ∘ₗ LinearMap.lTensor (MvPolynomial ι k) (f ∘ₗ ξ j) :=
  TensorProduct.ext' fun p v => by
    simp only [extensionDifferential, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sum_apply, Module.End.mul_apply, coeffMulX, scalarEnd_tmul, coeffEnd_tmul,
      LinearMap.lTensor_tmul, map_add, map_sum]

theorem extensionDifferential_comp_lTensor (c : κ → ι) (d : Module.End k W)
    (ξ : κ → Module.End k W) (f : V →ₗ[k] W) :
    extensionDifferential c d ξ ∘ₗ LinearMap.lTensor (MvPolynomial ι k) f =
      LinearMap.lTensor (MvPolynomial ι k) (d ∘ₗ f) +
        ∑ j, coeffMulX W (c j) ∘ₗ LinearMap.lTensor (MvPolynomial ι k) (ξ j ∘ₗ f) :=
  TensorProduct.ext' fun p v => by
    simp only [extensionDifferential, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sum_apply, Module.End.mul_apply, coeffMulX, scalarEnd_tmul, coeffEnd_tmul,
      LinearMap.lTensor_tmul]

end Expansion

namespace CrossingMaps

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n - 1))

theorem sum_crossingCoeff {ι : Type} (lab : Fin n → ι) {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (g : V →ₗ[k] W) :
    ∑ j, coeffMulX W (lab j) ∘ₗ LinearMap.lTensor (MvPolynomial ι k) (crossingCoeff i j • g) =
      (coeffMulX W (lab (lo n i)) - coeffMulX W (lab (hi n i))) ∘ₗ
        LinearMap.lTensor (MvPolynomial ι k) g := by
  refine TensorProduct.ext' fun p v => ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.lTensor_tmul, LinearMap.smul_apply, coeffMulX,
    coeffEnd_tmul]
  rw [Finset.sum_eq_add (lo n i) (hi n i) (Crossing.lo_ne_hi n i)
    (fun c _ hc => by simp [crossingCoeff, hc.1, hc.2]) (by simp) (by simp)]
  simp [crossingCoeff, (Crossing.lo_ne_hi n i).symm, TensorProduct.tmul_neg, sub_eq_add_neg]

theorem sum_swap {ι : Type} (lab : Fin n → ι) {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (η : Fin n → V →ₗ[k] W) :
    ∑ j, coeffMulX W (lab j) ∘ₗ LinearMap.lTensor (MvPolynomial ι k)
        (η (Equiv.swap (lo n i) (hi n i) j)) =
      ∑ j, coeffMulX W (lab (Equiv.swap (lo n i) (hi n i) j)) ∘ₗ
        LinearMap.lTensor (MvPolynomial ι k) (η j) :=
  Fintype.sum_equiv (Equiv.swap (lo n i) (hi n i)) _ _ fun j => by simp

variable (M : BimoduleComplex k n)

/-- The crossing change as a map of bimodules. -/
abbrev changeHom : biHom ((positiveEH k n i).tensor M) ((negativeEH k n i).tensor M) :=
  ⟨changeMap i M, (isBimodHom_changeMap i M).mem_biHom⟩

/-- The identity `R(1) → R(-1)` as a map of bimodules. -/
abbrev raiseHom : biHom ((positiveEH k n i).tensor M) ((negativeEH k n i).tensor M) :=
  ⟨raiseMap i M, (isBimodHom_raiseMap i M).mem_biHom⟩

/-- The identity of `B` backwards as a map of bimodules. -/
abbrev backHom : biHom ((negativeEH k n i).tensor M) ((positiveEH k n i).tensor M) :=
  ⟨backMap i M, (isBimodHom_backMap i M).mem_biHom⟩

/-- The component in `R(1) ⊗ M` as a map of bimodules. -/
abbrev posContractHom : biHom ((positiveEH k n i).tensor M) M :=
  ⟨posContract i M, (isBimodHom_posContract i M).mem_biHom⟩

/-- The component in `R(-1) ⊗ M` as a map of bimodules. -/
abbrev negContractHom : biHom ((negativeEH k n i).tensor M) M :=
  ⟨negContract i M, (isBimodHom_negContract i M).mem_biHom⟩

/-- The multiplied out component in `B ⊗ M` as a map of bimodules. -/
abbrev mulContractHom : biHom ((negativeEH k n i).tensor M) M :=
  ⟨mulContract i M, (isBimodHom_mulContract i M).mem_biHom⟩

/-- The inclusion as `R(1) ⊗ M` as a map of bimodules. -/
abbrev posInclusionHom : biHom M ((positiveEH k n i).tensor M) :=
  ⟨posInclusion i M, (isBimodHom_posInclusion i M).mem_biHom⟩

/-- The inclusion as `R(-1) ⊗ M` as a map of bimodules. -/
abbrev negInclusionHom : biHom M ((negativeEH k n i).tensor M) :=
  ⟨negInclusion i M, (isBimodHom_negInclusion i M).mem_biHom⟩

/-- The inclusion into `B ⊗ M` as a map of bimodules. -/
abbrev unitInclusionHom : biHom M ((positiveEH k n i).tensor M) :=
  ⟨unitInclusion i M, (isBimodHom_unitInclusion i M).mem_biHom⟩

section Differential

variable {M} {τ : Equiv.Perm (Fin n)} (T : TwistedAction M τ) {ι : Type} (lab : Fin n → ι)

/-- The differential `D'` of the complex of `M` with the labels read through the transposition. -/
abbrev swapD : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) :=
  T.labelledD (lab ∘ Equiv.swap (lo n i) (hi n i))

/-- `x lo - x hi` on the complex of `M`. -/
abbrev stepX : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) :=
  scalarEnd ι (hochschildX M Finset.univ (lo n i) - hochschildX M Finset.univ (hi n i))

/-- The multiplication by `y (lab lo) - y (lab hi)`. -/
abbrev stepY (V : Type) [AddCommGroup V] [Module k V] : Module.End k (MvPolynomial ι k ⊗[k] V) :=
  coeffMulX V (lab (lo n i)) - coeffMulX V (lab (hi n i))

theorem stepY_comp_liftHom {A B : BimoduleComplex k n} (f : biHom A B) :
    stepY i lab (B.HochschildTotal Finset.univ) ∘ₗ liftHom ι f =
      liftHom ι f ∘ₗ stepY i lab (A.HochschildTotal Finset.univ) := by
  simp only [stepY, coeffMulX, LinearMap.sub_comp, LinearMap.comp_sub, coeffEnd_comp_liftHom]

theorem liftHom_negContract_comp_d :
    liftHom ι (negContractHom i M) ∘ₗ (negAction i T).labelledD lab =
      stepY i lab _ ∘ₗ liftHom ι (mulContractHom i M) -
        swapD i T lab ∘ₗ liftHom ι (negContractHom i M) := by
  have h1 : hochschildHom Finset.univ _ _ (negContractHom i M) ∘ₗ
      ((negativeEH k n i).tensor M).hochschildDifferential Finset.univ =
        -(M.hochschildDifferential Finset.univ ∘ₗ
          hochschildHom Finset.univ _ _ (negContractHom i M)) := by
    simp only [hochschildDifferential, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_neg]
    exact congrArg _ (Subtype.ext (negContract_comp_d i M))
  have h2 : ∀ j, hochschildHom Finset.univ _ _ (negContractHom i M) ∘ₗ
      (negAction i T).hochschildXi Finset.univ j =
        crossingCoeff i j • hochschildHom Finset.univ _ _ (mulContractHom i M) -
          T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j) ∘ₗ
            hochschildHom Finset.univ _ _ (negContractHom i M) := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_zsmul, ← map_sub]
    exact congrArg _ (Subtype.ext (negContract_comp_xi i M T j))
  simp only [liftHom, swapD, lTensor_comp_extensionDifferential,
    extensionDifferential_comp_lTensor, h1, h2, LinearMap.lTensor_sub, LinearMap.lTensor_neg,
    LinearMap.comp_sub, Finset.sum_sub_distrib, sum_crossingCoeff, Function.comp_apply]
  rw [sum_swap i lab fun j => T.hochschildXi Finset.univ j ∘ₗ
    hochschildHom Finset.univ _ _ (negContractHom i M)]
  abel

theorem liftHom_posContract_comp_d :
    liftHom ι (posContractHom i M) ∘ₗ (posAction i T).labelledD lab =
      liftHom ι (mulContractHom i M) ∘ₗ liftHom ι (changeHom i M) -
        swapD i T lab ∘ₗ liftHom ι (posContractHom i M) := by
  have h1 : hochschildHom Finset.univ _ _ (posContractHom i M) ∘ₗ
      ((positiveEH k n i).tensor M).hochschildDifferential Finset.univ =
        hochschildHom Finset.univ _ _ (mulContractHom i M) ∘ₗ
          hochschildHom Finset.univ _ _ (changeHom i M) -
        M.hochschildDifferential Finset.univ ∘ₗ
          hochschildHom Finset.univ _ _ (posContractHom i M) := by
    simp only [hochschildDifferential, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_sub]
    exact congrArg _ (Subtype.ext (posContract_comp_d i M))
  have h2 : ∀ j, hochschildHom Finset.univ _ _ (posContractHom i M) ∘ₗ
      (posAction i T).hochschildXi Finset.univ j =
        -(T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j) ∘ₗ
            hochschildHom Finset.univ _ _ (posContractHom i M)) := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp, ← map_neg]
    exact congrArg _ (Subtype.ext (posContract_comp_xi i M T j))
  simp only [liftHom, swapD, lTensor_comp_extensionDifferential,
    extensionDifferential_comp_lTensor, h1, h2, LinearMap.lTensor_sub, LinearMap.lTensor_neg,
    LinearMap.comp_neg, Finset.sum_neg_distrib, Function.comp_apply]
  rw [← sum_swap i lab fun j => T.hochschildXi Finset.univ j ∘ₗ
    hochschildHom Finset.univ _ _ (posContractHom i M)]
  simp only [LinearMap.lTensor_comp]
  abel

theorem liftHom_mulContract_comp_d :
    liftHom ι (mulContractHom i M) ∘ₗ (negAction i T).labelledD lab =
      stepX i ∘ₗ liftHom ι (negContractHom i M) +
        swapD i T lab ∘ₗ liftHom ι (mulContractHom i M) := by
  have h1 : hochschildHom Finset.univ _ _ (mulContractHom i M) ∘ₗ
      ((negativeEH k n i).tensor M).hochschildDifferential Finset.univ =
        (hochschildX M Finset.univ (lo n i) - hochschildX M Finset.univ (hi n i)) ∘ₗ
          hochschildHom Finset.univ _ _ (negContractHom i M) +
        M.hochschildDifferential Finset.univ ∘ₗ
          hochschildHom Finset.univ _ _ (mulContractHom i M) := by
    simp only [hochschildDifferential, hochschildX, ← hochschildHom_eq_hochschildEnd,
      ← hochschildHom_comp, ← map_sub, ← map_add]
    exact congrArg _ (Subtype.ext (mulContract_comp_d i M))
  have h2 : ∀ j, hochschildHom Finset.univ _ _ (mulContractHom i M) ∘ₗ
      (negAction i T).hochschildXi Finset.univ j =
        T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j) ∘ₗ
          hochschildHom Finset.univ _ _ (mulContractHom i M) := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (mulContract_comp_xi i M T j))
  simp only [liftHom, swapD, stepX, lTensor_comp_extensionDifferential,
    extensionDifferential_comp_lTensor, h1, h2, LinearMap.lTensor_add, Function.comp_apply]
  rw [sum_swap i lab fun j => T.hochschildXi Finset.univ j ∘ₗ
    hochschildHom Finset.univ _ _ (mulContractHom i M), LinearMap.lTensor_comp, add_assoc]
  rfl

theorem d_comp_posInclusion_lift :
    (posAction i T).labelledD lab ∘ₗ liftHom ι (posInclusionHom i M) =
      stepY i lab _ ∘ₗ liftHom ι (unitInclusionHom i M) -
        liftHom ι (posInclusionHom i M) ∘ₗ swapD i T lab := by
  have h1 : ((positiveEH k n i).tensor M).hochschildDifferential Finset.univ ∘ₗ
      hochschildHom Finset.univ _ _ (posInclusionHom i M) =
        -(hochschildHom Finset.univ _ _ (posInclusionHom i M) ∘ₗ
          M.hochschildDifferential Finset.univ) := by
    simp only [hochschildDifferential, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_neg]
    exact congrArg _ (Subtype.ext (d_comp_posInclusion i M))
  have h2 : ∀ j, (posAction i T).hochschildXi Finset.univ j ∘ₗ
      hochschildHom Finset.univ _ _ (posInclusionHom i M) =
        crossingCoeff i j • hochschildHom Finset.univ _ _ (unitInclusionHom i M) -
          hochschildHom Finset.univ _ _ (posInclusionHom i M) ∘ₗ
            T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j) := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_zsmul, ← map_sub]
    exact congrArg _ (Subtype.ext (xi_comp_posInclusion i M T j))
  simp only [liftHom, swapD, lTensor_comp_extensionDifferential,
    extensionDifferential_comp_lTensor, h1, h2, LinearMap.lTensor_sub, LinearMap.lTensor_neg,
    LinearMap.comp_sub, Finset.sum_sub_distrib, sum_crossingCoeff, Function.comp_apply]
  rw [sum_swap i lab fun j => hochschildHom Finset.univ _ _ (posInclusionHom i M) ∘ₗ
    T.hochschildXi Finset.univ j]
  abel

theorem d_comp_unitInclusion_lift :
    (posAction i T).labelledD lab ∘ₗ liftHom ι (unitInclusionHom i M) =
      liftHom ι (posInclusionHom i M) ∘ₗ stepX i +
        liftHom ι (unitInclusionHom i M) ∘ₗ swapD i T lab := by
  have h1 : ((positiveEH k n i).tensor M).hochschildDifferential Finset.univ ∘ₗ
      hochschildHom Finset.univ _ _ (unitInclusionHom i M) =
        hochschildHom Finset.univ _ _ (posInclusionHom i M) ∘ₗ
          (hochschildX M Finset.univ (lo n i) - hochschildX M Finset.univ (hi n i)) +
        hochschildHom Finset.univ _ _ (unitInclusionHom i M) ∘ₗ
          M.hochschildDifferential Finset.univ := by
    simp only [hochschildDifferential, hochschildX, ← hochschildHom_eq_hochschildEnd,
      ← hochschildHom_comp, ← map_sub, ← map_add]
    exact congrArg _ (Subtype.ext (d_comp_unitInclusion i M))
  have h2 : ∀ j, (posAction i T).hochschildXi Finset.univ j ∘ₗ
      hochschildHom Finset.univ _ _ (unitInclusionHom i M) =
        hochschildHom Finset.univ _ _ (unitInclusionHom i M) ∘ₗ
          T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j) := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (xi_comp_unitInclusion i M T j))
  simp only [liftHom, swapD, stepX, lTensor_comp_extensionDifferential,
    extensionDifferential_comp_lTensor, h1, h2, LinearMap.lTensor_add, Function.comp_apply]
  rw [sum_swap i lab fun j => hochschildHom Finset.univ _ _ (unitInclusionHom i M) ∘ₗ
    T.hochschildXi Finset.univ j, LinearMap.lTensor_comp, add_assoc]
  rfl

theorem d_comp_negInclusion_lift :
    (negAction i T).labelledD lab ∘ₗ liftHom ι (negInclusionHom i M) =
      liftHom ι (changeHom i M) ∘ₗ liftHom ι (unitInclusionHom i M) -
        liftHom ι (negInclusionHom i M) ∘ₗ swapD i T lab := by
  have h1 : ((negativeEH k n i).tensor M).hochschildDifferential Finset.univ ∘ₗ
      hochschildHom Finset.univ _ _ (negInclusionHom i M) =
        hochschildHom Finset.univ _ _ (changeHom i M) ∘ₗ
          hochschildHom Finset.univ _ _ (unitInclusionHom i M) -
        hochschildHom Finset.univ _ _ (negInclusionHom i M) ∘ₗ
          M.hochschildDifferential Finset.univ := by
    simp only [hochschildDifferential, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_sub]
    exact congrArg _ (Subtype.ext (d_comp_negInclusion i M))
  have h2 : ∀ j, (negAction i T).hochschildXi Finset.univ j ∘ₗ
      hochschildHom Finset.univ _ _ (negInclusionHom i M) =
        -(hochschildHom Finset.univ _ _ (negInclusionHom i M) ∘ₗ
            T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)) := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp, ← map_neg]
    exact congrArg _ (Subtype.ext (xi_comp_negInclusion i M T j))
  simp only [liftHom, swapD, lTensor_comp_extensionDifferential,
    extensionDifferential_comp_lTensor, h1, h2, LinearMap.lTensor_sub, LinearMap.lTensor_neg,
    LinearMap.comp_neg, Finset.sum_neg_distrib, Function.comp_apply]
  rw [← sum_swap i lab fun j => hochschildHom Finset.univ _ _ (negInclusionHom i M) ∘ₗ
    T.hochschildXi Finset.univ j]
  simp only [LinearMap.lTensor_comp]
  abel

theorem d_comp_back_lift :
    (posAction i T).labelledD lab ∘ₗ liftHom ι (backHom i M) =
      liftHom ι (backHom i M) ∘ₗ (negAction i T).labelledD lab +
        liftHom ι (posInclusionHom i M) ∘ₗ liftHom ι (mulContractHom i M) -
        liftHom ι (unitInclusionHom i M) ∘ₗ liftHom ι (negContractHom i M) := by
  have h1 : ((positiveEH k n i).tensor M).hochschildDifferential Finset.univ ∘ₗ
      hochschildHom Finset.univ _ _ (backHom i M) =
        hochschildHom Finset.univ _ _ (backHom i M) ∘ₗ
          ((negativeEH k n i).tensor M).hochschildDifferential Finset.univ +
        hochschildHom Finset.univ _ _ (posInclusionHom i M) ∘ₗ
          hochschildHom Finset.univ _ _ (mulContractHom i M) -
        hochschildHom Finset.univ _ _ (unitInclusionHom i M) ∘ₗ
          hochschildHom Finset.univ _ _ (negContractHom i M) := by
    simp only [hochschildDifferential, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_sub, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    have h := unitInclusion_sub_posInclusion i M
    rw [eq_sub_iff_add_eq] at h
    change ((positiveEH k n i).tensor M).d ∘ₗ backMap i M = backMap i M ∘ₗ
      ((negativeEH k n i).tensor M).d + posInclusion i M ∘ₗ mulContract i M -
        unitInclusion i M ∘ₗ negContract i M
    rw [← h]
    abel
  have h2 : ∀ j, (posAction i T).hochschildXi Finset.univ j ∘ₗ
      hochschildHom Finset.univ _ _ (backHom i M) =
        hochschildHom Finset.univ _ _ (backHom i M) ∘ₗ
          (negAction i T).hochschildXi Finset.univ j := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (backMap_comp_xi i M T j))
  simp only [liftHom, lTensor_comp_extensionDifferential,
    extensionDifferential_comp_lTensor, h1, h2, LinearMap.lTensor_sub, LinearMap.lTensor_add,
    LinearMap.lTensor_comp]
  abel

/-- The lift `φ + (y lo - y hi) h` of the crossing change. -/
def coneMap : MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ →ₗ[k]
    MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ :=
  liftHom ι (changeHom i M) + stepY i lab _ ∘ₗ liftHom ι (raiseHom i M)

theorem commute_coneMap :
    (negAction i T).labelledD lab ∘ₗ coneMap i (M := M) lab =
      coneMap i (M := M) lab ∘ₗ (posAction i T).labelledD lab := by
  have h1 : hochschildHom Finset.univ _ _ (changeHom i M) ∘ₗ
      ((positiveEH k n i).tensor M).hochschildDifferential Finset.univ =
        ((negativeEH k n i).tensor M).hochschildDifferential Finset.univ ∘ₗ
          hochschildHom Finset.univ _ _ (changeHom i M) := by
    simp only [hochschildDifferential, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (changeMap_comp_d i M))
  have h2 : ∀ j, (negAction i T).hochschildXi Finset.univ j ∘ₗ
        hochschildHom Finset.univ _ _ (changeHom i M) =
      hochschildHom Finset.univ _ _ (changeHom i M) ∘ₗ (posAction i T).hochschildXi Finset.univ j +
        crossingCoeff i j • (hochschildHom Finset.univ _ _ (raiseHom i M) ∘ₗ
            ((positiveEH k n i).tensor M).hochschildDifferential Finset.univ -
          ((negativeEH k n i).tensor M).hochschildDifferential Finset.univ ∘ₗ
            hochschildHom Finset.univ _ _ (raiseHom i M)) := fun j => by
    simp only [hochschildDifferential, hochschildXi, ← hochschildHom_eq_hochschildEnd,
      ← hochschildHom_comp, ← map_sub, ← map_zsmul, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    change _ = _ + crossingCoeff i j • (_ - _)
    rw [smul_sub, ← add_sub_assoc]
    exact eq_sub_of_add_eq (changeMap_comp_xi i M T j)
  have h3 : ∀ j, hochschildHom Finset.univ _ _ (raiseHom i M) ∘ₗ
        (posAction i T).hochschildXi Finset.univ j =
      (negAction i T).hochschildXi Finset.univ j ∘ₗ
        hochschildHom Finset.univ _ _ (raiseHom i M) := fun j => by
    simp only [hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (raiseMap_comp_xi i M T j).symm)
  have hy : ∀ g : Fin n, Commute ((negAction i T).labelledD lab)
      (coeffMulX (k := k) (((negativeEH k n i).tensor M).HochschildTotal Finset.univ) (lab g)) :=
    fun g => (commute_coeffMulX_extensionDifferential _ _ _ _).symm
  have hδ : (negAction i T).labelledD lab ∘ₗ stepY i lab _ =
      stepY i lab _ ∘ₗ (negAction i T).labelledD lab :=
    ((hy (lo n i)).sub_right (hy (hi n i))).eq
  rw [coneMap, LinearMap.comp_add, LinearMap.add_comp, ← LinearMap.comp_assoc, hδ,
    LinearMap.comp_assoc, LinearMap.comp_assoc]
  simp only [liftHom, lTensor_comp_extensionDifferential, extensionDifferential_comp_lTensor, h1,
    h2, h3, LinearMap.lTensor_add, LinearMap.comp_add, Finset.sum_add_distrib, sum_crossingCoeff,
    LinearMap.lTensor_sub, LinearMap.comp_sub]
  abel

end Differential

section Class

variable {M} {τ : Equiv.Perm (Fin n)} (T : TwistedAction M τ)

/-- The off-diagonal part `L = ∑ i, crossCoeff A i η (s i)`, on Hochschild cohomology. -/
abbrev crossPart (A : Fin n → Fin n → k) : Module.End k (M.HochschildTotal Finset.univ) :=
  ∑ j, crossCoeff (lo n i) (hi n i) A j •
    T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)

theorem crossingCoeff_cast (j : Fin n) :
    ((crossingCoeff i j : ℤ) : k) =
      (Pi.single (lo n i) 1 : Fin n → k) j - (Pi.single (hi n i) 1 : Fin n → k) j := by
  unfold crossingCoeff
  by_cases h1 : j = lo n i
  · simp [h1, Crossing.lo_ne_hi n i]
  · by_cases h2 : j = hi n i <;> simp [h1, h2, Ne.symm (Crossing.lo_ne_hi n i)]

/-- The defect of the quadratic part and of the mixed term of `u`. -/
theorem sum_cross (η : Fin n → Module.End k (M.HochschildTotal Finset.univ))
    (A : Fin n → Fin n → k) :
    (η (hi n i) - η (lo n i)) + ∑ a, ∑ b, A a b •
        (crossingCoeff i a • η (Equiv.swap (lo n i) (hi n i) b) -
          crossingCoeff i b • η (Equiv.swap (lo n i) (hi n i) a)) =
      -∑ j, crossCoeff (lo n i) (hi n i) A j • η (Equiv.swap (lo n i) (hi n i) j) := by
  simp only [← Int.cast_smul_eq_zsmul k, crossingCoeff_cast, crossCoeff, smul_sub, sub_smul,
    Finset.sum_sub_distrib, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
    smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_smul, Equiv.swap_apply_left, Equiv.swap_apply_right]
  abel

variable {ι : Type} [Fintype ι] (G : ι → Fin n → k) (A : Fin n → Fin n → k)

/-- The operator of the datum read through the transposition on the complex of `M`. -/
abbrev swapClass : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) :=
  T.labelledClass G fun a b => A (Equiv.swap (lo n i) (hi n i) a) (Equiv.swap (lo n i) (hi n i) b)

theorem quadraticPart_swap :
    quadraticPart (T.hochschildXi Finset.univ)
        (fun a b => A (Equiv.swap (lo n i) (hi n i) a) (Equiv.swap (lo n i) (hi n i) b)) =
      quadraticPart (fun j => T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)) A :=
  (quadraticPart_comp (Equiv.swap (lo n i) (hi n i)) _ A).trans (by simp)

theorem liftHom_negContract_comp_class :
    liftHom ι (negContractHom i M) ∘ₗ (negAction i T).labelledClass G A =
      swapClass i T G A ∘ₗ liftHom ι (negContractHom i M) -
        scalarEnd ι (crossPart i T A) ∘ₗ liftHom ι (mulContractHom i M) := by
  set f := hochschildHom Finset.univ _ _ (negContractHom i M)
  set g := hochschildHom Finset.univ _ _ (mulContractHom i M)
  set η := fun j => T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)
  have hu : f ∘ₗ (negAction i T).hochschildU Finset.univ 2 =
      T.hochschildU Finset.univ 2 ∘ₗ f +
        (T.hochschildXi Finset.univ (hi n i) - T.hochschildXi Finset.univ (lo n i)) ∘ₗ g := by
    simp only [f, g, hochschildU, hochschildXi, ← hochschildHom_eq_hochschildEnd,
      ← hochschildHom_comp, ← map_sub, ← map_add]
    exact congrArg _ (Subtype.ext (negContract_comp_u i M T))
  have h2 : ∀ j, f ∘ₗ (negAction i T).hochschildXi Finset.univ j =
      crossingCoeff i j • g - η j ∘ₗ f := fun j => by
    simp only [f, g, η, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_zsmul, ← map_sub]
    exact congrArg _ (Subtype.ext (negContract_comp_xi i M T j))
  have h3 : ∀ j, g ∘ₗ (negAction i T).hochschildXi Finset.univ j = η j ∘ₗ g := fun j => by
    simp only [g, η, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (mulContract_comp_xi i M T j))
  have hq : ∀ a b, f ∘ₗ ((negAction i T).hochschildXi Finset.univ a *
      (negAction i T).hochschildXi Finset.univ b) =
        (η a * η b) ∘ₗ f + (crossingCoeff i a • η b - crossingCoeff i b • η a) ∘ₗ g := fun a b => by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h2, LinearMap.sub_comp,
      LinearMap.comp_assoc, h2, LinearMap.smul_comp, h3, LinearMap.comp_sub, LinearMap.comp_smul,
      LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc]
    abel
  have h : f ∘ₗ ((negAction i T).hochschildU Finset.univ 2 +
        quadraticPart ((negAction i T).hochschildXi Finset.univ) A) =
      (T.hochschildU Finset.univ 2 + quadraticPart (T.hochschildXi Finset.univ)
        (fun a b => A (Equiv.swap (lo n i) (hi n i) a) (Equiv.swap (lo n i) (hi n i) b))) ∘ₗ f +
        -(crossPart i T A ∘ₗ g) := by
    rw [quadraticPart_swap, LinearMap.comp_add, hu, LinearMap.add_comp, ← LinearMap.neg_comp,
      ← sum_cross i (T.hochschildXi Finset.univ) A]
    simp only [η] at hq
    simp only [comp_quadraticPart, quadraticPart_comp_map, sum_comp_map, hq, smul_add,
      Finset.sum_add_distrib, LinearMap.smul_comp, LinearMap.add_comp]
    abel
  refine (lTensor_comp_classOperator_add (fun j => hochschildX_comp_hochschildHom _ j) h).trans ?_
  rw [LinearMap.lTensor_neg, LinearMap.lTensor_comp, ← sub_eq_add_neg]
  rfl

theorem liftHom_posContract_comp_class :
    liftHom ι (posContractHom i M) ∘ₗ (posAction i T).labelledClass G A =
      swapClass i T G A ∘ₗ liftHom ι (posContractHom i M) := by
  set f := hochschildHom Finset.univ _ _ (posContractHom i M)
  set η := fun j => T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)
  have hu : f ∘ₗ (posAction i T).hochschildU Finset.univ 2 =
      T.hochschildU Finset.univ 2 ∘ₗ f := by
    simp only [f, hochschildU, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (posContract_comp_u i M T))
  have h2 : ∀ j, f ∘ₗ (posAction i T).hochschildXi Finset.univ j = -(η j ∘ₗ f) := fun j => by
    simp only [f, η, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_neg]
    exact congrArg _ (Subtype.ext (posContract_comp_xi i M T j))
  have hq : ∀ a b, f ∘ₗ ((posAction i T).hochschildXi Finset.univ a *
      (posAction i T).hochschildXi Finset.univ b) = (η a * η b) ∘ₗ f := fun a b => by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h2, LinearMap.neg_comp,
      LinearMap.comp_assoc, h2, LinearMap.comp_neg, neg_neg, Module.End.mul_eq_comp,
      LinearMap.comp_assoc]
  have h : f ∘ₗ ((posAction i T).hochschildU Finset.univ 2 +
        quadraticPart ((posAction i T).hochschildXi Finset.univ) A) =
      (T.hochschildU Finset.univ 2 + quadraticPart (T.hochschildXi Finset.univ)
        (fun a b => A (Equiv.swap (lo n i) (hi n i) a) (Equiv.swap (lo n i) (hi n i) b))) ∘ₗ f +
        0 := by
    rw [quadraticPart_swap, LinearMap.comp_add, hu, LinearMap.add_comp, add_zero]
    simp only [η] at hq
    simp only [comp_quadraticPart, quadraticPart_comp_map, hq]
  refine (lTensor_comp_classOperator_add (fun j => hochschildX_comp_hochschildHom _ j) h).trans ?_
  rw [LinearMap.lTensor_zero, add_zero]
  rfl

theorem liftHom_mulContract_comp_class :
    liftHom ι (mulContractHom i M) ∘ₗ (negAction i T).labelledClass G A =
      swapClass i T G A ∘ₗ liftHom ι (mulContractHom i M) := by
  set f := hochschildHom Finset.univ _ _ (mulContractHom i M)
  set η := fun j => T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)
  have hu : f ∘ₗ (negAction i T).hochschildU Finset.univ 2 =
      T.hochschildU Finset.univ 2 ∘ₗ f := by
    simp only [f, hochschildU, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (mulContract_comp_u i M T))
  have h2 : ∀ j, f ∘ₗ (negAction i T).hochschildXi Finset.univ j = η j ∘ₗ f := fun j => by
    simp only [f, η, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (mulContract_comp_xi i M T j))
  have hq : ∀ a b, f ∘ₗ ((negAction i T).hochschildXi Finset.univ a *
      (negAction i T).hochschildXi Finset.univ b) = (η a * η b) ∘ₗ f := fun a b => by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc, h2,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have h : f ∘ₗ ((negAction i T).hochschildU Finset.univ 2 +
        quadraticPart ((negAction i T).hochschildXi Finset.univ) A) =
      (T.hochschildU Finset.univ 2 + quadraticPart (T.hochschildXi Finset.univ)
        (fun a b => A (Equiv.swap (lo n i) (hi n i) a) (Equiv.swap (lo n i) (hi n i) b))) ∘ₗ f +
        0 := by
    rw [quadraticPart_swap, LinearMap.comp_add, hu, LinearMap.add_comp, add_zero]
    simp only [η] at hq
    simp only [comp_quadraticPart, quadraticPart_comp_map, hq]
  refine (lTensor_comp_classOperator_add (fun j => hochschildX_comp_hochschildHom _ j) h).trans ?_
  rw [LinearMap.lTensor_zero, add_zero]
  rfl

theorem class_comp_posInclusion :
    (posAction i T).labelledClass G A ∘ₗ liftHom ι (posInclusionHom i M) =
      liftHom ι (posInclusionHom i M) ∘ₗ swapClass i T G A +
        liftHom ι (unitInclusionHom i M) ∘ₗ scalarEnd ι (crossPart i T A) := by
  set f := hochschildHom Finset.univ _ _ (posInclusionHom i M)
  set g := hochschildHom Finset.univ _ _ (unitInclusionHom i M)
  set η := fun j => T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)
  have hu : (posAction i T).hochschildU Finset.univ 2 ∘ₗ f =
      f ∘ₗ T.hochschildU Finset.univ 2 +
        g ∘ₗ (T.hochschildXi Finset.univ (lo n i) - T.hochschildXi Finset.univ (hi n i)) := by
    simp only [f, g, hochschildU, hochschildXi, ← hochschildHom_eq_hochschildEnd,
      ← hochschildHom_comp, ← map_sub, ← map_add]
    exact congrArg _ (Subtype.ext (u_comp_posInclusion i M T))
  have h2 : ∀ j, (posAction i T).hochschildXi Finset.univ j ∘ₗ f =
      crossingCoeff i j • g - f ∘ₗ η j := fun j => by
    simp only [f, g, η, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_zsmul, ← map_sub]
    exact congrArg _ (Subtype.ext (xi_comp_posInclusion i M T j))
  have h3 : ∀ j, (posAction i T).hochschildXi Finset.univ j ∘ₗ g = g ∘ₗ η j := fun j => by
    simp only [g, η, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (xi_comp_unitInclusion i M T j))
  have hq : ∀ a b, ((posAction i T).hochschildXi Finset.univ a *
      (posAction i T).hochschildXi Finset.univ b) ∘ₗ f =
        f ∘ₗ (η a * η b) - g ∘ₗ (crossingCoeff i a • η b - crossingCoeff i b • η a) := fun a b => by
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, h2, LinearMap.comp_sub, LinearMap.comp_smul,
      h3, ← LinearMap.comp_assoc, h2, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_smul,
      LinearMap.comp_smul, LinearMap.smul_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    abel
  have h : f ∘ₗ (T.hochschildU Finset.univ 2 + quadraticPart (T.hochschildXi Finset.univ)
        (fun a b => A (Equiv.swap (lo n i) (hi n i) a) (Equiv.swap (lo n i) (hi n i) b))) =
      ((posAction i T).hochschildU Finset.univ 2 +
        quadraticPart ((posAction i T).hochschildXi Finset.univ) A) ∘ₗ f +
          -(g ∘ₗ crossPart i T A) := by
    rw [quadraticPart_swap, LinearMap.add_comp, hu, LinearMap.comp_add, ← LinearMap.comp_neg,
      ← sum_cross i (T.hochschildXi Finset.univ) A]
    simp only [η] at hq
    simp only [comp_quadraticPart, quadraticPart_comp_map, map_comp_sum, hq, smul_sub,
      Finset.sum_sub_distrib, LinearMap.comp_smul, LinearMap.comp_add,
      LinearMap.comp_sub]
    abel
  have key :=
    lTensor_comp_classOperator_add (G := G) (fun j => hochschildX_comp_hochschildHom _ j) h
  rw [LinearMap.lTensor_neg, LinearMap.lTensor_comp, ← sub_eq_add_neg, eq_sub_iff_add_eq] at key
  exact key.symm

theorem class_comp_negInclusion :
    (negAction i T).labelledClass G A ∘ₗ liftHom ι (negInclusionHom i M) =
      liftHom ι (negInclusionHom i M) ∘ₗ swapClass i T G A := by
  set f := hochschildHom Finset.univ _ _ (negInclusionHom i M)
  set η := fun j => T.hochschildXi Finset.univ (Equiv.swap (lo n i) (hi n i) j)
  have hu : (negAction i T).hochschildU Finset.univ 2 ∘ₗ f =
      f ∘ₗ T.hochschildU Finset.univ 2 := by
    simp only [f, hochschildU, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (u_comp_negInclusion i M T))
  have h2 : ∀ j, (negAction i T).hochschildXi Finset.univ j ∘ₗ f = -(f ∘ₗ η j) := fun j => by
    simp only [f, η, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp,
      ← map_neg]
    exact congrArg _ (Subtype.ext (xi_comp_negInclusion i M T j))
  have hq : ∀ a b, ((negAction i T).hochschildXi Finset.univ a *
      (negAction i T).hochschildXi Finset.univ b) ∘ₗ f = f ∘ₗ (η a * η b) := fun a b => by
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, h2, LinearMap.comp_neg,
      ← LinearMap.comp_assoc, h2, LinearMap.neg_comp, neg_neg,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have h : f ∘ₗ (T.hochschildU Finset.univ 2 + quadraticPart (T.hochschildXi Finset.univ)
        (fun a b => A (Equiv.swap (lo n i) (hi n i) a) (Equiv.swap (lo n i) (hi n i) b))) =
      ((negAction i T).hochschildU Finset.univ 2 +
        quadraticPart ((negAction i T).hochschildXi Finset.univ) A) ∘ₗ f + 0 := by
    rw [quadraticPart_swap, LinearMap.add_comp, hu, LinearMap.comp_add, add_zero]
    simp only [η] at hq
    simp only [comp_quadraticPart, quadraticPart_comp_map, hq]
  have key :=
    lTensor_comp_classOperator_add (G := G) (fun j => hochschildX_comp_hochschildHom _ j) h
  rw [LinearMap.lTensor_zero, add_zero] at key
  exact key.symm

theorem class_comp_back :
    (posAction i T).labelledClass G A ∘ₗ liftHom ι (backHom i M) =
      liftHom ι (backHom i M) ∘ₗ (negAction i T).labelledClass G A := by
  set f := hochschildHom Finset.univ _ _ (backHom i M)
  have hu : f ∘ₗ (negAction i T).hochschildU Finset.univ 2 =
      (posAction i T).hochschildU Finset.univ 2 ∘ₗ f := by
    simp only [f, hochschildU, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (backMap_comp_u i M T).symm)
  have h2 : ∀ j, f ∘ₗ (negAction i T).hochschildXi Finset.univ j =
      (posAction i T).hochschildXi Finset.univ j ∘ₗ f := fun j => by
    simp only [f, hochschildXi, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp]
    exact congrArg _ (Subtype.ext (backMap_comp_xi i M T j).symm)
  have hq : ∀ a b, f ∘ₗ ((negAction i T).hochschildXi Finset.univ a *
      (negAction i T).hochschildXi Finset.univ b) = ((posAction i T).hochschildXi Finset.univ a *
        (posAction i T).hochschildXi Finset.univ b) ∘ₗ f := fun a b => by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc, h2,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have h : f ∘ₗ ((negAction i T).hochschildU Finset.univ 2 +
        quadraticPart ((negAction i T).hochschildXi Finset.univ) A) =
      ((posAction i T).hochschildU Finset.univ 2 +
        quadraticPart ((posAction i T).hochschildXi Finset.univ) A) ∘ₗ f + 0 := by
    rw [LinearMap.comp_add, hu, LinearMap.add_comp, add_zero]
    simp only [comp_quadraticPart, quadraticPart_comp_map, hq]
  have key :=
    lTensor_comp_classOperator_add (G := G) (fun j => hochschildX_comp_hochschildHom _ j) h
  rw [LinearMap.lTensor_zero, add_zero] at key
  exact key.symm

end Class

end CrossingMaps

end Soergel
