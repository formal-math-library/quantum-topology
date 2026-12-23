import Canon.Lemmas.Soergel.HochschildOperators

/-!
# Splitting Koszul cochains at a base point

When the operators `θ i` sum to zero, the Koszul complex of all the variables is, compatibly with
every operator that commutes with both actions, the sum of two copies of the Koszul complex of
the variables other than `r`, the second with the opposite differential: a cochain is sent to its
restriction to the sets without `r` and to its contraction with `r`, corrected by the homotopy
between `∑ θ i` and zero.

## Main definitions

* `Soergel.BimoduleComplex.basepointSplit`: the isomorphism of cochains.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (r : Fin n)

/-- The restriction of a cochain to the sets without `r`. -/
def restrictErase :
    M.KoszulCochains Finset.univ →ₗ[k] M.KoszulCochains (Finset.univ.erase r) :=
  LinearMap.pi fun J => LinearMap.proj ⟨J.1, Finset.subset_univ _⟩

/-- The contraction of a cochain with `r`, on the sets without `r`. -/
def contractBase :
    M.KoszulCochains Finset.univ →ₗ[k] M.KoszulCochains (Finset.univ.erase r) :=
  LinearMap.pi fun J =>
    koszulSign (insert r J.1) r • LinearMap.proj ⟨insert r J.1, Finset.subset_univ _⟩

/-- The sum of the contractions with the variables other than `r`. -/
def contractOthers : Module.End k (M.KoszulCochains (Finset.univ.erase r)) :=
  ∑ i ∈ Finset.univ.erase r, M.contractVar (Finset.univ.erase r) i

theorem restrictErase_apply (φ : M.KoszulCochains Finset.univ)
    (J : {J : Finset (Fin n) // J ⊆ Finset.univ.erase r}) :
    M.restrictErase r φ J = φ ⟨J.1, Finset.subset_univ _⟩ :=
  rfl

theorem contractBase_apply (φ : M.KoszulCochains Finset.univ)
    (J : {J : Finset (Fin n) // J ⊆ Finset.univ.erase r}) :
    M.contractBase r φ J =
      koszulSign (insert r J.1) r • φ ⟨insert r J.1, Finset.subset_univ _⟩ :=
  rfl

theorem notMem_of_subset_erase {J : Finset (Fin n)} (hJ : J ⊆ Finset.univ.erase r) : r ∉ J :=
  fun h => Finset.notMem_erase r _ (hJ h)

theorem subset_erase_of_notMem {J : Finset (Fin n)} (h : r ∉ J) : J ⊆ Finset.univ.erase r :=
  fun _ hi => Finset.mem_erase.mpr ⟨fun e => h (e ▸ hi), Finset.mem_univ _⟩

theorem restrictErase_componentwise (f : Module.End k M.carrier)
    (φ : M.KoszulCochains Finset.univ) :
    M.restrictErase r (M.componentwise Finset.univ f φ) =
      M.componentwise (Finset.univ.erase r) f (M.restrictErase r φ) :=
  rfl

theorem contractBase_componentwise (f : Module.End k M.carrier)
    (φ : M.KoszulCochains Finset.univ) :
    M.contractBase r (M.componentwise Finset.univ f φ) =
      M.componentwise (Finset.univ.erase r) f (M.contractBase r φ) :=
  funext fun _ => (map_zsmul f _ _).symm

theorem restrictErase_exteriorMul {i : Fin n} (φ : M.KoszulCochains Finset.univ) :
    M.restrictErase r (M.exteriorMul Finset.univ i φ) =
      M.exteriorMul (Finset.univ.erase r) i (M.restrictErase r φ) := by
  funext J
  rw [restrictErase_apply, exteriorMul_apply, exteriorMul_apply]
  rfl

theorem restrictErase_exteriorMul_self (φ : M.KoszulCochains Finset.univ) :
    M.restrictErase r (M.exteriorMul Finset.univ r φ) = 0 := by
  funext J
  rw [restrictErase_apply, exteriorMul_apply, if_neg (notMem_of_subset_erase r J.2)]
  rfl

theorem contractBase_exteriorMul_self (φ : M.KoszulCochains Finset.univ) :
    M.contractBase r (M.exteriorMul Finset.univ r φ) = M.restrictErase r φ := by
  funext J
  rw [contractBase_apply, exteriorMul_apply, if_pos (Finset.mem_insert_self r _), smul_smul,
    koszulSign_sq_eq_one, one_smul, restrictErase_apply]
  exact congrArg φ (Subtype.ext (Finset.erase_insert (notMem_of_subset_erase r J.2)))

theorem contractBase_exteriorMul {i : Fin n} (hi : i ≠ r) (φ : M.KoszulCochains Finset.univ) :
    M.contractBase r (M.exteriorMul Finset.univ i φ) =
      -M.exteriorMul (Finset.univ.erase r) i (M.contractBase r φ) := by
  funext J
  have hr := notMem_of_subset_erase r J.2
  rw [contractBase_apply, exteriorMul_apply, Pi.neg_apply, exteriorMul_apply]
  by_cases hJ : i ∈ J.1
  · rw [if_pos (Finset.mem_insert_of_mem hJ), if_pos hJ, contractBase_apply, smul_smul, smul_smul,
      ← neg_smul]
    have h := koszulSign_mul_erase (Finset.mem_insert_of_mem hJ (b := r))
      (Finset.mem_insert_self r J.1) hi
    rw [Finset.erase_insert hr, Finset.erase_insert_of_ne hi.symm] at h
    refine congrArg₂ (· • ·) ?_ (congrArg φ (Subtype.ext (Finset.erase_insert_of_ne hi.symm)))
    linear_combination koszulSign (insert r J.1) r * koszulSign (insert r (J.1.erase i)) r * h -
      koszulSign (insert r J.1) i * koszulSign (insert r J.1) r *
        koszulSign_sq_eq_one (insert r (J.1.erase i)) r -
      koszulSign J.1 i * koszulSign (insert r (J.1.erase i)) r *
        koszulSign_sq_eq_one (insert r J.1) r
  · rw [if_neg (fun h => (Finset.mem_insert.mp h).elim hi hJ), if_neg hJ, neg_zero, smul_zero]

theorem koszulOn_univ :
    M.koszulOn Finset.univ = M.componentwise Finset.univ (M.theta r) * M.exteriorMul Finset.univ r +
      ∑ i ∈ Finset.univ.erase r,
        M.componentwise Finset.univ (M.theta i) * M.exteriorMul Finset.univ i :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm

theorem restrictErase_koszulOn (φ : M.KoszulCochains Finset.univ) :
    M.restrictErase r (M.koszulOn Finset.univ φ) =
      M.koszulOn (Finset.univ.erase r) (M.restrictErase r φ) := by
  rw [M.koszulOn_univ r, koszulOn]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum]
  rw [M.restrictErase_componentwise, M.restrictErase_exteriorMul_self, map_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ => by
    rw [M.restrictErase_componentwise, M.restrictErase_exteriorMul]

theorem contractBase_koszulOn (φ : M.KoszulCochains Finset.univ) :
    M.contractBase r (M.koszulOn Finset.univ φ) =
      M.componentwise (Finset.univ.erase r) (M.theta r) (M.restrictErase r φ) -
        M.koszulOn (Finset.univ.erase r) (M.contractBase r φ) := by
  rw [M.koszulOn_univ r, koszulOn]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum]
  rw [M.contractBase_componentwise, M.contractBase_exteriorMul_self, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by
    rw [M.contractBase_componentwise, M.contractBase_exteriorMul r (Finset.ne_of_mem_erase hi),
      map_neg])

/-- When all the `θ i` sum to zero, `θ r` is null-homotopic on the Koszul complex of the other
variables. -/
theorem componentwise_theta_base (hθ : ∑ i, M.theta i = 0) :
    M.componentwise (Finset.univ.erase r) (M.theta r) =
      -(M.koszulOn (Finset.univ.erase r) * M.contractOthers r +
        M.contractOthers r * M.koszulOn (Finset.univ.erase r)) := by
  have h : M.theta r = -∑ i ∈ Finset.univ.erase r, M.theta i :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ _ (Finset.mem_univ r)).trans hθ)
  rw [h, map_neg, map_sum, contractOthers, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => M.componentwise_theta _ hi)

/-- The cochain with given restriction and contraction. -/
def joinBase :
    M.KoszulCochains (Finset.univ.erase r) × M.KoszulCochains (Finset.univ.erase r) →ₗ[k]
      M.KoszulCochains Finset.univ :=
  LinearMap.pi fun I => if h : r ∈ I.1 then
      koszulSign I.1 r • (LinearMap.proj ⟨I.1.erase r,
        subset_erase_of_notMem r (Finset.notMem_erase r _)⟩ ∘ₗ LinearMap.snd k _ _)
    else LinearMap.proj ⟨I.1, subset_erase_of_notMem r h⟩ ∘ₗ LinearMap.fst k _ _

theorem joinBase_apply_mem (p : M.KoszulCochains (Finset.univ.erase r) ×
      M.KoszulCochains (Finset.univ.erase r))
    {I : {I : Finset (Fin n) // I ⊆ Finset.univ}} (h : r ∈ I.1) :
    M.joinBase r p I = koszulSign I.1 r •
      p.2 ⟨I.1.erase r, subset_erase_of_notMem r (Finset.notMem_erase r _)⟩ := by
  rw [joinBase, LinearMap.pi_apply, dif_pos h]
  rfl

theorem joinBase_apply_notMem (p : M.KoszulCochains (Finset.univ.erase r) ×
      M.KoszulCochains (Finset.univ.erase r))
    {I : {I : Finset (Fin n) // I ⊆ Finset.univ}} (h : r ∉ I.1) :
    M.joinBase r p I = p.1 ⟨I.1, subset_erase_of_notMem r h⟩ := by
  rw [joinBase, LinearMap.pi_apply, dif_neg h]
  rfl

theorem restrictErase_joinBase (p : M.KoszulCochains (Finset.univ.erase r) ×
      M.KoszulCochains (Finset.univ.erase r)) : M.restrictErase r (M.joinBase r p) = p.1 :=
  funext fun J => M.joinBase_apply_notMem r p (I := ⟨J.1, Finset.subset_univ _⟩)
    (notMem_of_subset_erase r J.2)

theorem contractBase_joinBase (p : M.KoszulCochains (Finset.univ.erase r) ×
      M.KoszulCochains (Finset.univ.erase r)) : M.contractBase r (M.joinBase r p) = p.2 :=
  funext fun J => by
    rw [contractBase_apply, M.joinBase_apply_mem r p (Finset.mem_insert_self r J.1), smul_smul,
      koszulSign_sq_eq_one, one_smul]
    exact congrArg p.2 (Subtype.ext (Finset.erase_insert (notMem_of_subset_erase r J.2)))

theorem joinBase_restrictErase_contractBase (φ : M.KoszulCochains Finset.univ) :
    M.joinBase r (M.restrictErase r φ, M.contractBase r φ) = φ := by
  funext I
  by_cases h : r ∈ I.1
  · rw [M.joinBase_apply_mem r _ h]
    dsimp only
    rw [contractBase_apply, smul_smul]
    simp only [Finset.insert_erase h, koszulSign_sq_eq_one, one_smul]
  · exact M.joinBase_apply_notMem r _ h

/-- The isomorphism of cochains with two copies of the cochains of the variables other than
`r`. -/
def basepointSplit : M.KoszulCochains Finset.univ ≃ₗ[k]
    M.KoszulCochains (Finset.univ.erase r) × M.KoszulCochains (Finset.univ.erase r) :=
  LinearEquiv.ofLinearMap
    ((M.restrictErase r).prod (M.contractBase r + M.contractOthers r ∘ₗ M.restrictErase r))
    (M.joinBase r ∘ₗ (LinearMap.fst k _ _).prod
      (LinearMap.snd k _ _ - M.contractOthers r ∘ₗ LinearMap.fst k _ _))
    (LinearMap.ext fun p => by
      simp [restrictErase_joinBase, contractBase_joinBase])
    (LinearMap.ext fun φ => by
      simp [joinBase_restrictErase_contractBase])

theorem basepointSplit_apply (φ : M.KoszulCochains Finset.univ) :
    M.basepointSplit r φ = (M.restrictErase r φ,
      M.contractBase r φ + M.contractOthers r (M.restrictErase r φ)) :=
  rfl

theorem basepointSplit_symm_apply (p : M.KoszulCochains (Finset.univ.erase r) ×
      M.KoszulCochains (Finset.univ.erase r)) :
    (M.basepointSplit r).symm p = M.joinBase r (p.1, p.2 - M.contractOthers r p.1) :=
  rfl

theorem basepointSplit_koszulOn (hθ : ∑ i, M.theta i = 0) (φ : M.KoszulCochains Finset.univ) :
    M.basepointSplit r (M.koszulOn Finset.univ φ) =
      (M.koszulOn (Finset.univ.erase r) (M.basepointSplit r φ).1,
        -M.koszulOn (Finset.univ.erase r) (M.basepointSplit r φ).2) := by
  simp only [basepointSplit_apply, M.restrictErase_koszulOn, M.contractBase_koszulOn,
    M.componentwise_theta_base r hθ, LinearMap.neg_apply, LinearMap.add_apply,
    Module.End.mul_apply, map_add]
  refine Prod.ext rfl ?_
  simp only
  abel

theorem commute_componentwise_contractOthers (f : Module.End k M.carrier) :
    Commute (M.componentwise (Finset.univ.erase r) f) (M.contractOthers r) :=
  Commute.sum_right _ _ _ fun i _ => M.commute_componentwise_contract _ f i

theorem basepointSplit_componentwise (f : Module.End k M.carrier)
    (φ : M.KoszulCochains Finset.univ) :
    M.basepointSplit r (M.componentwise Finset.univ f φ) =
      (M.componentwise (Finset.univ.erase r) f (M.basepointSplit r φ).1,
        M.componentwise (Finset.univ.erase r) f (M.basepointSplit r φ).2) := by
  simp only [basepointSplit_apply, M.restrictErase_componentwise, M.contractBase_componentwise,
    map_add]
  rw [← Module.End.mul_apply (M.contractOthers r), ← (M.commute_componentwise_contractOthers r f).eq]
  rfl

theorem contractOthers_mem_koszulPiece {a j b : ℤ} {φ : M.KoszulCochains (Finset.univ.erase r)}
    (hφ : φ ∈ M.koszulPiece (Finset.univ.erase r) a j b) :
    M.contractOthers r φ ∈ M.koszulPiece (Finset.univ.erase r) (a + 2) (j - 1) b := by
  rw [contractOthers, LinearMap.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [mem_koszulPiece] at hφ ⊢
  intro J
  rw [contractVar_apply, show a + 2 + 2 * (j - 1) = a + 2 * j by ring]
  split
  · rename_i h
    refine ⟨zsmul_mem (hφ _).1 _, fun hc => ?_⟩
    rw [(hφ _).2 ?_, smul_zero]
    rw [Finset.card_insert_of_notMem h.2]
    omega
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem map_basepointSplit_koszulPiece (a j b : ℤ) :
    (M.koszulPiece Finset.univ a j b).map (M.basepointSplit r).toLinearMap =
      (M.koszulPiece (Finset.univ.erase r) a j b).prod
        (M.koszulPiece (Finset.univ.erase r) (a + 2) (j - 1) b) := by
  refine le_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    have hR : M.restrictErase r φ ∈ M.koszulPiece (Finset.univ.erase r) a j b :=
      (M.mem_koszulPiece _).mpr fun J =>
        (M.mem_koszulPiece _).mp hφ ⟨J.1, Finset.subset_univ _⟩
    refine ⟨hR, add_mem ((M.mem_koszulPiece _).mpr fun J => ?_)
      (M.contractOthers_mem_koszulPiece r hR)⟩
    rw [contractBase_apply, show a + 2 + 2 * (j - 1) = a + 2 * j by ring]
    refine ⟨zsmul_mem ((M.mem_koszulPiece _).mp hφ _).1 _, fun hc => ?_⟩
    rw [((M.mem_koszulPiece _).mp hφ _).2 ?_, smul_zero]
    rw [Finset.card_insert_of_notMem (notMem_of_subset_erase r J.2)]
    omega
  · refine ⟨(M.basepointSplit r).symm p, ?_, (M.basepointSplit r).apply_symm_apply p⟩
    have h2 := sub_mem hp.2 (M.contractOthers_mem_koszulPiece r hp.1)
    rw [basepointSplit_symm_apply]
    refine (M.mem_koszulPiece _).mpr fun I => ?_
    by_cases h : r ∈ I.1
    · rw [M.joinBase_apply_mem r _ h]
      have := (M.mem_koszulPiece _).mp h2
        ⟨I.1.erase r, subset_erase_of_notMem r (Finset.notMem_erase r _)⟩
      rw [show a + 2 + 2 * (j - 1) = a + 2 * j by ring] at this
      refine ⟨zsmul_mem this.1 _, fun hc => ?_⟩
      dsimp only
      rw [this.2 ?_, smul_zero]
      rw [Finset.card_erase_of_mem h, Nat.cast_sub (Finset.card_pos.mpr ⟨r, h⟩)]
      omega
    · rw [M.joinBase_apply_notMem r _ h]
      exact (M.mem_koszulPiece _).mp hp.1 _

end BimoduleComplex

end Soergel
