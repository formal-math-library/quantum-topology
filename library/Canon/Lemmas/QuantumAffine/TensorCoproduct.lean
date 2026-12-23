import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumAffine.HeightFiltration
import Mathlib.Algebra.Algebra.Prod

/-!
# The coproduct of the degree one modes

For an action on `V ⊗ W` with the Drinfeld–Jimbo coproduct on the Chevalley generators, the
shapes of the two affine generators spread along the degree one systems of the adjoint action to
the modes `x⁻_{i,1}`, `x⁺_{i,-1}` and `h_{i,±1}`, modulo maps that raise the first factor.

## Main statements

* `QuantumGroup.QuantumAffine.IsTensorAction.lowering_shape`, `raising_shape`.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]

variable (C q V W) in
/-- The map `u ↦ u ⊗ u` to the maps of a tensor product. -/
noncomputable def tensorDiag : QuantumAffine C q →* End ℂ (V ⊗[ℂ] W) where
  toFun u := endTensor ℂ V W (Algebra.lsmul ℂ ℂ V u) (Algebra.lsmul ℂ ℂ W u)
  map_one' := by
    rw [map_one (Algebra.lsmul ℂ ℂ V), map_one (Algebra.lsmul ℂ ℂ W), endTensor_one]
  map_mul' u v := by
    rw [map_mul (Algebra.lsmul ℂ ℂ V), map_mul (Algebra.lsmul ℂ ℂ W), endTensor_mul]

variable [Fintype I] [DecidableEq I]

variable (C q) in
/-- An action of the quantum affine algebra on `V ⊗ W` with the coproduct of the Drinfeld–Jimbo
generators, `V` and `W` being of central charge one. -/
structure IsTensorAction (ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)) (l : List I) (j : I) :
    Prop where
  /-- `c^{1/2}` is one on `V`. -/
  central_left : ∀ v : V, cHalf C q 1 • v = v
  /-- `c^{1/2}` is one on `W`. -/
  central_right : ∀ w : W, cHalf C q 1 • w = w
  /-- `c^{1/2}` is one on the tensor product. -/
  central : ρ (cHalf C q 1) = 1
  /-- The path to the highest root. -/
  path : IsHighestRootPath C l j
  /-- The coproduct of `x⁺_{i,0}`. -/
  xPlus : ∀ i, ρ (x C q 1 i 0) =
    endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (k C q 1 i)) +
      endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i 0))
  /-- The coproduct of `x⁻_{i,0}`. -/
  xMinus : ∀ i, ρ (x C q (-1) i 0) =
    endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i 0)) 1 +
      endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q (-1) i))
        (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0))
  /-- The coproduct of `k_i^{±1}`. -/
  kk : ∀ s i, ρ (k C q s i) = tensorDiag C q V W (k C q s i)
  /-- The coproduct of `e_0`. -/
  eZero : ρ (eZero C q l j) =
    endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (eZero C q l j))
        (Algebra.lsmul ℂ ℂ W (kTheta C q l j (-1))) +
      endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (eZero C q l j))
  /-- The coproduct of `f_0`. -/
  fZero : ρ (fZero C q l j) =
    endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (fZero C q l j)) 1 +
      endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (kTheta C q l j 1))
        (Algebra.lsmul ℂ ℂ W (fZero C q l j))

variable (C q) in
/-- The monomial of an element of the root lattice in the `k_i`. -/
noncomputable def kWeight (μ : I → ℤ) : (QuantumAffine C q)ˣ :=
  kMonomial C q (Finsupp.equivFunOnFinite.symm μ)

omit [DecidableEq I] in
/-- Adding weights multiplies the monomials. -/
theorem kWeight_add (μ ν : I → ℤ) :
    kWeight C q (μ + ν) = kWeight C q μ * kWeight C q ν := by
  rw [kWeight, kWeight, kWeight, ← kMonomial_add]
  exact congrArg _ (Finsupp.ext fun _ => rfl)

omit [DecidableEq I] in
/-- The monomial of zero. -/
theorem kWeight_zero : kWeight C q (0 : I → ℤ) = 1 := by
  rw [kWeight, ← kMonomial_zero]
  exact congrArg _ (Finsupp.ext fun _ => rfl)

/-- The monomial of a simple root. -/
theorem kWeight_single (i : I) (n : ℤ) :
    kWeight C q (Pi.single i n) = kUnit C q i ^ n := by
  rw [kWeight, Finsupp.equivFunOnFinite_symm_single, kMonomial_single]

/-- The `k_i^{±1}` commute with the monomials. -/
theorem commute_k_kWeight (s : ℤˣ) (i : I) (μ : I → ℤ) :
    Commute (k C q s i) (kWeight C q μ : QuantumAffine C q) := by
  refine commute_k_of_commute ?_ s
  have h : kUnit C q i * kWeight C q μ = kWeight C q μ * kUnit C q i := by
    rw [← zpow_one (kUnit C q i), ← kWeight_single i 1, ← kWeight_add, ← kWeight_add, add_comm]
  exact congrArg Units.val h

omit [DecidableEq I] in
/-- A monomial scales a current. -/
theorem exists_kWeight_mul_x (μ : I → ℤ) (s : ℤˣ) (i : I) :
    ∃ c : ℂˣ, (kWeight C q μ : QuantumAffine C q) * x C q s i 0 =
      (c : ℂ) • (x C q s i 0 * (kWeight C q μ : QuantumAffine C q)) :=
  ⟨_, kMonomial_mul_x _ s i 0⟩

variable {ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I} {j : I}

variable (C q V W) in
/-- The three actions together. -/
noncomputable def tripleHom (ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)) :
    QuantumAffine C q →ₐ[ℂ] End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W) :=
  (Algebra.lsmul ℂ ℂ V).prod ((Algebra.lsmul ℂ ℂ W).prod ρ)

variable (C q V W) in
/-- The distance of the third component of `a` from `a ⊗ K + 1 ⊗ a`. -/
noncomputable def lowerDefect (K : QuantumAffine C q) :
    End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W) →ₗ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ -
    ((endTensor ℂ V W).flip (Algebra.lsmul ℂ ℂ W K) ∘ₗ LinearMap.fst ℂ _ _ +
      endTensor ℂ V W 1 ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

variable (C q V W) in
/-- The distance of the third component of `b` from `b ⊗ 1 + K ⊗ b`. -/
noncomputable def raiseDefect (K : QuantumAffine C q) :
    End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W) →ₗ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ -
    ((endTensor ℂ V W).flip 1 ∘ₗ LinearMap.fst ℂ _ _ +
      endTensor ℂ V W (Algebra.lsmul ℂ ℂ V K) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

namespace IsTensorAction

variable (H : IsTensorAction C q ρ l j)
include H

/-- `c^{1/2}` is one in the three actions. -/
theorem tripleHom_cHalf : tripleHom C q V W ρ (cHalf C q 1) = 1 :=
  Prod.ext (LinearMap.ext H.central_left) (Prod.ext (LinearMap.ext H.central_right) H.central)

/-- **The shapes spread by raising.** If no `x⁻_{i,1}` vanishes on all three spaces, every
`x⁻_{m,1}` and `h_{m,1}` has the shape of `e_0` modulo maps that raise the first factor by a simple
root or by two. -/
theorem lowering_shape (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hX : ∀ i, tripleHom C q V W ρ (x C q (-1) i 1) ≠ 0)
    {c : I → ℚ} (hc : ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1) (m : I) :
    lowerDefect C q V W (k C q (-1) m) (tripleHom C q V W ρ (x C q (-1) m 1 * k C q (-1) m)) ∈
        tensorMaps (Submodule.span ℂ (Set.range fun i => Algebra.lsmul ℂ ℂ V (x C q 1 i 0))) ⊤ ⊔
          tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ ∧
      lowerDefect C q V W 1 (tripleHom C q V W ρ (h C q m ⟨1, one_ne_zero⟩)) ∈
        tensorMaps (Submodule.span ℂ (Set.range fun i => Algebra.lsmul ℂ ℂ V (x C q 1 i 0))) ⊤ ⊔
          tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ := by
  set τ := tripleHom C q V W ρ
  have hπ := H.tripleHom_cHalf
  set P := Submodule.span ℂ (Set.range fun i => Algebra.lsmul ℂ ℂ V (x C q 1 i 0))
  set F := raisingMaps (heightSpace C q V c)
  set X := tensorMaps P (⊤ : Submodule ℂ (End ℂ W)) ⊔ tensorMaps (F 2) ⊤
  have hP : P ≤ F 1 := Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact lsmul_x_mem_raisingMaps hc 1 i 0
  have D := degreeOne_lowering hπ hC hq
  set S : (I → ℤ) → Submodule ℂ (End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W)) := fun μ =>
    adWeight C (qPow C q) (kImage τ) μ ⊓
      X.comap (lowerDefect C q V W (kWeight C q μ) ∘ₗ
        LinearMap.mulRight ℂ (τ (kWeight C q μ : QuantumAffine C q))) with hS
  have hstep : ∀ i μ, ∀ u ∈ S μ,
      adRaise (τ (x C q 1 i 0)) (kImage τ i) u ∈ S (μ + Pi.single i 1) := by
    rintro i μ u ⟨hu, hd⟩
    refine Submodule.mem_inf.2
      ⟨(chevalleyTriples τ).adRaise_mem i hu, Submodule.mem_comap.2 ?_⟩
    obtain ⟨d, hd'⟩ := exists_kWeight_mul_x (C := C) (q := q) μ 1 i
    have heK : x C q 1 i 0 * (kWeight C q μ : QuantumAffine C q) =
        ((d⁻¹ : ℂˣ) : ℂ) • ((kWeight C q μ : QuantumAffine C q) * x C q 1 i 0) := by
      rw [hd', smul_smul, Units.inv_mul, one_smul]
    have hkK := commute_k_kWeight (C := C) (q := q) 1 i μ
    set a := u * τ (kWeight C q μ : QuantumAffine C q) with ha
    have hnew : adRaise (τ (x C q 1 i 0)) (kImage τ i) u *
        τ (kWeight C q (μ + Pi.single i 1) : QuantumAffine C q) =
        τ (x C q 1 i 0) * a - ((d⁻¹ : ℂˣ) : ℂ) • (a * τ (x C q 1 i 0)) := by
      rw [adRaise_apply, kWeight_add, kWeight_single, zpow_one, Units.val_mul,
        show ((kUnit C q i : (QuantumAffine C q)ˣ) : QuantumAffine C q) = k C q 1 i from rfl,
        ← hkK.eq, map_mul, ← kImage_val, ← mul_assoc, Units.inv_mul_cancel_right, sub_mul,
        mul_assoc, mul_assoc u, ← map_mul, heK, map_smul, map_mul, mul_smul_comm, ← mul_assoc u,
        ha]
    have hR : lowerDefect C q V W (kWeight C q μ) a ∈ X := hd
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, hnew]
    have hmain := raise_step isFiltration_raisingMaps hP (P := P)
      (e := Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (a := a.1)
      (k := Algebra.lsmul ℂ ℂ W (k C q 1 i))
      (Kμ := Algebra.lsmul ℂ ℂ W (kWeight C q μ : QuantumAffine C q))
      (e' := Algebra.lsmul ℂ ℂ W (x C q 1 i 0)) (a' := a.2.1) (c := ((d⁻¹ : ℂˣ) : ℂ))
      (Submodule.subset_span ⟨i, rfl⟩) (hkK.map _) (by rw [← map_mul, heK, map_smul, map_mul]) hR
    simp only [lowerDefect, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.fst_apply, LinearMap.snd_apply, add_sub_cancel] at hmain ⊢
    rw [← H.xPlus, ← map_mul (Algebra.lsmul ℂ ℂ W), hkK.eq] at hmain
    rw [kWeight_add, kWeight_single, zpow_one, Units.val_mul]
    exact hmain
  have hadE : ∀ i, ∀ y ∈ ⨆ μ, S μ, adRaise (τ (x C q 1 i 0)) (kImage τ i) y ∈ ⨆ μ, S μ :=
    fun i => by
      show ⨆ μ, S μ ≤ (⨆ μ, S μ).comap (adRaise (τ (x C q 1 i 0)) (kImage τ i))
      exact iSup_le fun μ u hu => Submodule.mem_iSup_of_mem _ (hstep i μ u hu)
  -- the base point
  have hbase : l.foldr (fun i => ⇑(adLower (τ (x C q (-1) i 0)) (kImage τ i)))
      (τ (x C q (-1) j 1)) ∈ S (-pathSum l j) := by
    obtain ⟨hmem, -⟩ := D.foldr_F hC hX j l H.path.1
    refine Submodule.mem_inf.2 ⟨adIntegrable_le _ (D.part_le _ hmem), Submodule.mem_comap.2 ?_⟩
    have hfold : ∀ l' : List I, τ (l'.foldr (wOperator C q (-1)) (x C q (-1) j 1)) =
        l'.foldr (fun i => ⇑(adLower (τ (x C q (-1) i 0)) (kImage τ i)))
          (τ (x C q (-1) j 1)) := by
      intro l'
      induction l' with
      | nil => rfl
      | cons i l' ih =>
        rw [List.foldr_cons, List.foldr_cons, ← ih, adLower_apply, wOperator, neg_neg, map_sub,
          map_mul, map_mul, map_mul, map_mul, kImage_inv_val, kImage_val]
        simp only [mul_assoc]
    have hK : (kWeight C q (-pathSum l j) : QuantumAffine C q) = kTheta C q l j (-1) :=
      congrArg (fun μ => ((kMonomial C q μ : (QuantumAffine C q)ˣ) : QuantumAffine C q))
        (Finsupp.ext fun y => by simp)
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, hK, ← hfold, ← map_mul]
    have h0 : lowerDefect C q V W (kTheta C q l j (-1)) (τ (QuantumAffine.eZero C q l j)) = 0 :=
      sub_eq_zero.2 H.eZero
    rw [QuantumAffine.eZero] at h0
    rw [h0]
    exact X.zero_mem
  -- the components
  have hcomp : ∀ ν, ∀ u ∈ ⨆ μ, S μ, u ∈ adWeight C (qPow C q) (kImage τ) ν → u ∈ S ν := by
    intro ν u hu hν
    rw [iSup_split_single S ν] at hu
    obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 hu
    have hle : (⨆ μ ≠ ν, S μ) ≤ ⨆ μ ≠ ν, adWeight C (qPow C q) (kImage τ) μ :=
      iSup₂_mono fun μ _ => inf_le_left
    have hr' := hle hr
    rw [Submodule.disjoint_def.1
      (iSupIndep_adWeight hC hq (kImage_comm τ) ν) r
      ((Submodule.add_mem_iff_right _ hs.1).1 hν) hr', add_zero]
    exact hs
  have hXS := hcomp _ _ (D.mem_of_stable hC hind hX H.path _ hadE
    (Submodule.mem_iSup_of_mem _ hbase) m) (adIntegrable_le _ (D.X_mem m))
  have hh := hstep m _ _ hXS
  rw [neg_add_cancel, adRaise_lowering hπ hq] at hh
  have hneg : (kWeight C q (-Pi.single m 1) : QuantumAffine C q) = k C q (-1) m := by
    rw [← Pi.single_neg, kWeight_single, zpow_neg_one]; rfl
  have h1 : lowerDefect C q V W (kWeight C q (-Pi.single m 1))
      (τ (x C q (-1) m 1) * τ (kWeight C q (-Pi.single m 1) : QuantumAffine C q)) ∈ X := hXS.2
  rw [hneg, ← map_mul] at h1
  have h2 : lowerDefect C q V W (kWeight C q 0)
      (τ (h C q m ⟨1, one_ne_zero⟩) * τ (kWeight C q 0 : QuantumAffine C q)) ∈ X := hh.2
  rw [kWeight_zero, Units.val_one, map_one, mul_one] at h2
  exact ⟨h1, h2⟩

/-- **The shapes spread by lowering.** If no `x⁺_{i,-1}` vanishes on all three spaces, every
`x⁺_{m,-1}` and `h_{m,-1}` has the shape of `f_0` modulo maps that raise the first factor. -/
theorem raising_shape (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hX : ∀ i, tripleHom C q V W ρ (x C q 1 i (-1)) ≠ 0)
    {c : I → ℚ} (hc : ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1) (m : I) :
    raiseDefect C q V W (k C q 1 m) (tripleHom C q V W ρ (k C q 1 m * x C q 1 m (-1))) ∈
        tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ ∧
      raiseDefect C q V W 1 (tripleHom C q V W ρ (h C q m ⟨-1, by decide⟩)) ∈
        tensorMaps (raisingMaps (heightSpace C q V c) 1)
            (Submodule.span ℂ (Set.range fun i => Algebra.lsmul ℂ ℂ W (x C q (-1) i 0))) ⊔
          tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ := by
  set τ := tripleHom C q V W ρ
  have hπ := H.tripleHom_cHalf
  set P := Submodule.span ℂ (Set.range fun i => Algebra.lsmul ℂ ℂ W (x C q (-1) i 0))
  set F := raisingMaps (heightSpace C q V c)
  set X : ℤ → Submodule ℂ (End ℂ (V ⊗[ℂ] W)) := fun N =>
    tensorMaps (F (N + 1)) P ⊔ tensorMaps (F (N + 2)) ⊤
  have D := degreeOne_raising hπ hC hq
  set kI : I → (End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W))ˣ := fun i => (kImage τ i)⁻¹
  set S : (I → ℤ) → Submodule ℂ (End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W)) := fun μ =>
    adWeight C (qPow C q) kI μ ⊓
      (X (-∑ i, μ i)).comap (raiseDefect C q V W (kWeight C q (-μ)) ∘ₗ
        LinearMap.mulLeft ℂ (τ (kWeight C q (-μ) : QuantumAffine C q))) with hS
  have hheight : ∀ μ, ∀ u ∈ adWeight C (qPow C q) kI μ,
      (τ (kWeight C q (-μ) : QuantumAffine C q) * u).1 ∈ F (-∑ i, μ i) := by
    intro μ u hu
    refine mem_raisingMaps_of_k_mul (n := C.toWeight (-μ)) ?_ fun i => ?_
    · simp only [C.toWeight_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Int.cast_neg, Int.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_left_comm (c _), ← Finset.mul_sum, hc, mul_one, Pi.neg_apply, Int.cast_neg]
    · have h1 := inv_mul_smul (mem_adWeight.1 hu i)
      rw [inv_inv, ← zpow_neg] at h1
      have hkK : Commute (kImage τ i : End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W))
          (τ (kWeight C q (-μ) : QuantumAffine C q)) := by
        exact (commute_k_kWeight 1 i (-μ)).map τ
      have h2 : (kImage τ i : End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W)) *
          (τ (kWeight C q (-μ) : QuantumAffine C q) * u) =
          ((qPow C q i ^ C.toWeight (-μ) i : ℂˣ) : ℂ) •
            (τ (kWeight C q (-μ) : QuantumAffine C q) * u * kImage τ i) := by
        rw [← mul_assoc, hkK.eq, mul_assoc, h1, mul_smul_comm, ← mul_assoc, C.toWeight_neg,
          Pi.neg_apply]
      exact congrArg Prod.fst h2
  have hstep : ∀ i μ, ∀ u ∈ S μ,
      adRaise (τ (x C q (-1) i 0)) (kI i) u ∈ S (μ + Pi.single i 1) := by
    rintro i μ u ⟨hu, hd⟩
    have hmem := (chevalleyTriples_swap τ).adRaise_mem i hu
    refine Submodule.mem_inf.2 ⟨hmem, Submodule.mem_comap.2 ?_⟩
    obtain ⟨d, hd'⟩ := exists_kWeight_mul_x (C := C) (q := q) (-μ) (-1) i
    have hkK := commute_k_kWeight (C := C) (q := q) (-1) i (-μ)
    set b := τ (kWeight C q (-μ) : QuantumAffine C q) * u with hb
    have hz : τ (x C q (-1) i 0) * u - u * τ (x C q (-1) i 0) ∈
        adWeight C (qPow C q) kI (μ + Pi.single i 1) := by
      have hf := (chevalleyTriples_swap τ).e_mem i
      exact sub_mem (add_comm μ _ ▸ mul_mem_adWeight hf hu) (mul_mem_adWeight hu hf)
    obtain ⟨g, hg⟩ : ∃ g : ℂ,
        τ (kWeight C q (-(μ + Pi.single i 1)) : QuantumAffine C q) *
          adRaise (τ (x C q (-1) i 0)) (kI i) u =
        g • ((d : ℂ) • (τ (x C q (-1) i 0) * b) - b * τ (x C q (-1) i 0)) := by
      refine ⟨((qPow C q i ^ C.toWeight (μ + Pi.single i 1) i : ℂˣ) : ℂ), ?_⟩
      have hk := mem_adWeight.1 hz i
      rw [adRaise_apply, neg_add, kWeight_add, ← Pi.single_neg, kWeight_single, zpow_neg_one,
        Units.val_mul, map_mul, mul_assoc,
        show τ (((kUnit C q i)⁻¹ : (QuantumAffine C q)ˣ) : QuantumAffine C q) =
          ((kI i : (End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W))ˣ) : _) from rfl,
        ← mul_assoc ((kI i : (End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W))ˣ) :
          End ℂ V × End ℂ W × End ℂ (V ⊗[ℂ] W)), hk, smul_mul_assoc, Units.mul_inv_cancel_right,
        mul_smul_comm, mul_sub, ← mul_assoc, ← map_mul, hd', map_smul, map_mul, smul_mul_assoc,
        mul_assoc, ← hb, ← mul_assoc _ u]
    have hR : raiseDefect C q V W (kWeight C q (-μ)) b ∈ X (-∑ l, μ l) := hd
    have hN : -∑ l, (μ + Pi.single i 1 : I → ℤ) l + 1 = -∑ l, μ l := by
      simp [Finset.sum_add_distrib]
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hg, map_smul]
    refine Submodule.smul_mem _ g ?_
    have hf : Algebra.lsmul ℂ ℂ V (x C q (-1) i 0) ∈ F (-1) := by
      simpa using lsmul_x_mem_raisingMaps (V := V) hc (-1) i 0
    have hk0 : Algebra.lsmul ℂ ℂ V (k C q (-1) i) ∈ F 0 :=
      lsmul_mem_raisingMaps_zero fun l =>
        (commute_k_of_commute (k_mul_k_comm i l) (-1)).symm
    have hmain := lower_step isFiltration_raisingMaps (P := P) (N := -∑ l, μ l)
      (f := Algebra.lsmul ℂ ℂ V (x C q (-1) i 0)) (b := b.1)
      (k := Algebra.lsmul ℂ ℂ V (k C q (-1) i))
      (Kμ := Algebra.lsmul ℂ ℂ V (kWeight C q (-μ) : QuantumAffine C q))
      (f' := Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)) (b' := b.2.1) (c := (d : ℂ))
      hf hk0 (hheight μ u hu) (Submodule.subset_span ⟨i, rfl⟩) (hkK.map _)
      (by rw [← map_mul, ← map_smul, ← hd', map_mul]) hR
    simp only [raiseDefect, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.fst_apply, LinearMap.snd_apply, add_sub_cancel] at hmain ⊢
    rw [← H.xMinus, ← map_mul (Algebra.lsmul ℂ ℂ V)] at hmain
    rw [neg_add μ, kWeight_add, ← Pi.single_neg, kWeight_single, zpow_neg_one, Units.val_mul]
    simp only [X, hN, show -∑ l, (μ + Pi.single i 1 : I → ℤ) l + 2 = -∑ l, μ l + 1 by omega]
    exact hmain
  have hadE : ∀ i, ∀ y ∈ ⨆ μ, S μ, adRaise (τ (x C q (-1) i 0)) (kI i) y ∈ ⨆ μ, S μ :=
    fun i => by
      show ⨆ μ, S μ ≤ (⨆ μ, S μ).comap (adRaise (τ (x C q (-1) i 0)) (kI i))
      exact iSup_le fun μ u hu => Submodule.mem_iSup_of_mem _ (hstep i μ u hu)
  have hbase : l.foldr (fun i => ⇑(adLower (τ (x C q 1 i 0)) (kI i)))
      (τ (x C q 1 j (-1))) ∈ S (-pathSum l j) := by
    obtain ⟨hmem, -⟩ := D.foldr_F hC hX j l H.path.1
    refine Submodule.mem_inf.2 ⟨adIntegrable_le _ (D.part_le _ hmem), Submodule.mem_comap.2 ?_⟩
    have hfold : ∀ l' : List I, τ (l'.foldr (wOperator C q 1) (x C q 1 j (-1))) =
        l'.foldr (fun i => ⇑(adLower (τ (x C q 1 i 0)) (kI i))) (τ (x C q 1 j (-1))) := by
      intro l'
      induction l' with
      | nil => rfl
      | cons i l' ih =>
        rw [List.foldr_cons, List.foldr_cons, ← ih, adLower_apply, wOperator, map_sub,
          map_mul, map_mul, map_mul, map_mul, inv_inv, kImage_inv_val, kImage_val]
        simp only [mul_assoc]
    have hK : (kWeight C q (- -pathSum l j) : QuantumAffine C q) = kTheta C q l j 1 :=
      congrArg (fun μ => ((kMonomial C q μ : (QuantumAffine C q)ˣ) : QuantumAffine C q))
        (Finsupp.ext fun y => by simp)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hK, ← hfold, ← map_mul]
    have h0 : raiseDefect C q V W (kTheta C q l j 1) (τ (QuantumAffine.fZero C q l j)) = 0 :=
      sub_eq_zero.2 H.fZero
    rw [QuantumAffine.fZero] at h0
    rw [h0]
    exact (X _).zero_mem
  have hcomp : ∀ ν, ∀ u ∈ ⨆ μ, S μ, u ∈ adWeight C (qPow C q) kI ν → u ∈ S ν := by
    intro ν u hu hν
    rw [iSup_split_single S ν] at hu
    obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 hu
    have hle : (⨆ μ ≠ ν, S μ) ≤ ⨆ μ ≠ ν, adWeight C (qPow C q) kI μ :=
      iSup₂_mono fun μ _ => inf_le_left
    have hr' := hle hr
    rw [Submodule.disjoint_def.1
      (iSupIndep_adWeight hC hq (fun a b => ((kImage_comm τ a b).inv_left).inv_right) ν) r
      ((Submodule.add_mem_iff_right _ hs.1).1 hν) hr', add_zero]
    exact hs
  have hXS := hcomp _ _ (D.mem_of_stable hC hind hX H.path _ hadE
    (Submodule.mem_iSup_of_mem _ hbase) m) (adIntegrable_le _ (D.X_mem m))
  have hh := hstep m _ _ hXS
  rw [neg_add_cancel, adRaise_raising hπ hq] at hh
  have hone : (kWeight C q (- -Pi.single m 1) : QuantumAffine C q) = k C q 1 m := by
    rw [neg_neg, kWeight_single, zpow_one]; rfl
  have h1 : raiseDefect C q V W (kWeight C q (- -Pi.single m 1))
      (τ (kWeight C q (- -Pi.single m 1) : QuantumAffine C q) * τ (x C q 1 m (-1))) ∈
        X (-∑ i, (-Pi.single m 1 : I → ℤ) i) := hXS.2
  rw [hone, ← map_mul] at h1
  have h2 : raiseDefect C q V W (kWeight C q (-0)) (τ (kWeight C q (-0) : QuantumAffine C q) *
      -τ (h C q m ⟨-1, by decide⟩)) ∈ X (-∑ i, (0 : I → ℤ) i) := hh.2
  simp only [neg_zero, kWeight_zero, Units.val_one, map_one, one_mul, map_neg,
    Submodule.neg_mem_iff, Pi.zero_apply, Finset.sum_const_zero, X, zero_add] at h2
  refine ⟨?_, h2⟩
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_neg, Finset.sum_pi_single',
    Finset.mem_univ, if_true, X] at h1
  exact (sup_le (tensorMaps_mono le_rfl le_top)
    (tensorMaps_mono (isFiltration_raisingMaps.anti (by norm_num)) le_rfl) :
      tensorMaps (F (1 + 1)) P ⊔ tensorMaps (F (1 + 2)) ⊤ ≤ tensorMaps (F (1 + 1)) ⊤) h1

end IsTensorAction

end QuantumGroup.QuantumAffine
