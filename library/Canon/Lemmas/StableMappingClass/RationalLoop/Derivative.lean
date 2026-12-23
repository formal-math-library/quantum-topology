import Canon.Lemmas.StableMappingClass.RationalLoop.BarResolution
import Canon.Lemmas.StableMappingClass.RationalLoop.Models
import Canon.Lemmas.StableMappingClass.RationalLoop.RankTheorem

/-!
# The derivatives of the multiples of the identity

For a simplicial vector space the maps in homology of the multiples `n` of the identity are
polynomial in `n`. Their derivative of order `r` at zero factors through the `r`-th tensor power
of the linear part on the reduced free vector space, and of any iterate of it.

## Main definitions

* `StableMappingClass.RationalLoop.weightedOp`: a combination of multiples of the identity.
* `StableMappingClass.RationalLoop.derivTerm`: the derivative on chains.

## Main results

* `StableMappingClass.RationalLoop.homolMap_derivTerm_zero`: the derivative at zero.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace StableMappingClass.RationalLoop

/-- The values of a sum of maps of simplicial vector spaces. -/
theorem sum_app_hom {ι : Type} {M N : SMod} (s : Finset ι) (f : ι → (M ⟶ N))
    (n : SimplexCategoryᵒᵖ) (x : M.obj n) :
    ((∑ i ∈ s, f i).app n).hom x = ∑ i ∈ s, ((f i).app n).hom x :=
  map_sum ({ toFun := fun g : M ⟶ N => (g.app n).hom x
             map_zero' := rfl
             map_add' := fun _ _ => rfl } : (M ⟶ N) →+ N.obj n) f s

/-- The weights extract the coefficient of first order up to degree `D`. -/
def ExtractsLinear {ι : Type} [Fintype ι] (D : ℕ) (w : ι → ℚ) (k : ι → ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D → ∑ i, w i * (k i : ℚ) ^ j = if j = 1 then 1 else 0

/-- Such weights differentiate powers. -/
theorem ExtractsLinear.sum_sub_pow {ι : Type} [Fintype ι] {D : ℕ} {w : ι → ℚ} {k : ι → ℕ}
    (h : ExtractsLinear D w k) (n : ℚ) : ∀ {t : ℕ}, t ≤ D →
      ∑ i, w i * (((k i : ℚ) + n) ^ t - n ^ t) = t * n ^ (t - 1)
  | 0, _ => by simp
  | t + 1, ht => by
    have e : ∀ a : ℚ, (a + n) ^ (t + 1) - n ^ (t + 1) =
        ∑ j ∈ Finset.range (t + 1),
          a ^ (j + 1) * n ^ (t - j) * ((t + 1).choose (j + 1) : ℚ) := fun a => by
      rw [add_pow, Finset.sum_range_succ' _ (t + 1)]
      simp
    calc ∑ i, w i * (((k i : ℚ) + n) ^ (t + 1) - n ^ (t + 1))
        = ∑ j ∈ Finset.range (t + 1),
            (∑ i, w i * (k i : ℚ) ^ (j + 1)) * (n ^ (t - j) * ((t + 1).choose (j + 1) : ℚ)) := by
          simp only [e, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [mul_assoc]
      _ = ∑ j ∈ Finset.range (t + 1), (if j + 1 = 1 then (1 : ℚ) else 0) *
            (n ^ (t - j) * ((t + 1).choose (j + 1) : ℚ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [h (j + 1) (Nat.le_add_left 1 j)
            ((Nat.succ_le_of_lt (Finset.mem_range.1 hj)).trans ht)]
      _ = (t + 1 : ℕ) * n ^ (t + 1 - 1) := by
          rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
          simp [mul_comm]

/-- The weights of interpolation extract the coefficient of first order. -/
theorem extractsLinear_nodeBasis (D : ℕ) : ExtractsLinear D
    (fun i : Fin (D + 1) => (nodeBasis D (i : ℕ)).coeff 1) (fun i => (i : ℕ)) := fun j _ hj => by
  have h := seqCoeff_pow hj 1 (1 : ℚ)
  simp only [seqCoeff, smul_eq_mul, mul_one] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (nodeBasis D i).coeff 1 * (i : ℚ) ^ j)]
  simpa [eq_comm] using h

variable (V : SMod)

/-- A combination of multiples of the identity, on the reduced part. -/
def weightedOp {ι : Type} [Fintype ι] (w : ι → ℚ) (k : ι → ℕ) :
    reduced (underlying V) ⟶ reduced (underlying V) :=
  ∑ i, w i • reducedMap ((linearMonoid V).power (k i))

/-- The composite of two multiples of the identity on the reduced part. -/
theorem reducedMap_power_comp (a b : ℕ) :
    reducedMap ((linearMonoid V).power a) ≫ reducedMap ((linearMonoid V).power b) =
      reducedMap ((linearMonoid V).power (b * a)) := by
  refine NatTrans.ext (funext fun n => ModuleCat.hom_ext (redElt_ext fun w => ?_))
  show ((reducedMap _).app n).hom (((reducedMap _).app n).hom (redElt w)) = _
  rw [reducedMap_redElt, reducedMap_redElt, reducedMap_redElt, smul_smul, Nat.cast_mul]

variable {V}

/-- The composite of two combinations. -/
theorem weightedOp_comp {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → ℚ) (k : ι → ℕ)
    (w' : κ → ℚ) (k' : κ → ℕ) : weightedOp V w k ≫ weightedOp V w' k' =
      weightedOp V (fun p : ι × κ => w p.1 * w' p.2) fun p => k' p.2 * k p.1 := by
  simp only [weightedOp, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul, Finset.smul_sum, smul_smul, reducedMap_power_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The product of two weights extracting the first order does so. -/
theorem ExtractsLinear.prod {ι κ : Type} [Fintype ι] [Fintype κ] {D : ℕ} {w : ι → ℚ} {k : ι → ℕ}
    {w' : κ → ℚ} {k' : κ → ℕ} (h : ExtractsLinear D w k) (h' : ExtractsLinear D w' k') :
    ExtractsLinear D (fun p : ι × κ => w p.1 * w' p.2) fun p => k' p.2 * k p.1 := by
  intro j hj hjD
  calc ∑ p : ι × κ, w p.1 * w' p.2 * ((k' p.2 * k p.1 : ℕ) : ℚ) ^ j
      = (∑ i, w i * (k i : ℚ) ^ j) * ∑ i, w' i * (k' i : ℚ) ^ j := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul, mul_pow]
        ring
    _ = if j = 1 then 1 else 0 := by
        rw [h j hj hjD, h' j hj hjD]
        split_ifs <;> simp

/-- The iterates of a map, the first being the map itself. -/
def opIter (T : reduced (underlying V) ⟶ reduced (underlying V)) :
    ℕ → (reduced (underlying V) ⟶ reduced (underlying V))
  | 0 => T
  | N + 1 => opIter T N ≫ T

/-- The iterates of a combination extracting the first order are such combinations. -/
theorem exists_weightedOp_opIter {ι : Type} [Fintype ι] {D : ℕ} {w : ι → ℚ} {k : ι → ℕ}
    (h : ExtractsLinear D w k) : ∀ N, ∃ (κ : Type) (_ : Fintype κ) (w' : κ → ℚ) (k' : κ → ℕ),
      opIter (weightedOp V w k) N = weightedOp V w' k' ∧ ExtractsLinear D w' k'
  | 0 => ⟨ι, inferInstance, w, k, rfl, h⟩
  | N + 1 => by
    obtain ⟨κ, hκ, w', k', e, h'⟩ := exists_weightedOp_opIter h N
    exact ⟨κ × ι, inferInstance, _, _,
      (congrArg (· ≫ weightedOp V w k) e).trans (weightedOp_comp w' k' w k), h'.prod h⟩

/-- The tensor powers of a map of the reduced part. -/
def opPower (T : reduced (underlying V) ⟶ reduced (underlying V)) :
    ∀ r, HMonoid.tensorPower (underlying V) r ⟶ HMonoid.tensorPower (underlying V) r
  | 0 => 𝟙 _
  | r + 1 => opPower T r ⊗ₘ T

/-- The derivative of order `r` at a multiple of the identity, on chains. -/
def derivTerm (T : reduced (underlying V) ⟶ reduced (underlying V)) (r n : ℕ) :
    freeS.obj (underlying V) ⟶ freeS.obj (underlying V) :=
  HMonoid.diagonal (underlying V) ≫
    (((linearMonoid V).spread (𝟙 _) r ≫ opPower T r) ⊗ₘ freeS.map ((linearMonoid V).power n)) ≫
      (linearMonoid V).collapse r

/-- The derivative on a point. -/
theorem derivTerm_pointElt (T : reduced (underlying V) ⟶ reduced (underlying V)) (r j : ℕ)
    {n : SimplexCategoryᵒᵖ} (x : V.obj n) :
    ((derivTerm T r j).app n).hom (pointElt x) = (((linearMonoid V).collapse r).app n).hom
      (((opPower T r).app n).hom ((((linearMonoid V).spread (𝟙 _) r).app n).hom (pointElt x))
        ⊗ₜ[ℚ] pointElt ((j : ℚ) • x)) :=
  (congrArg (fun t => (((linearMonoid V).collapse r).app n).hom
    (((((linearMonoid V).spread (𝟙 _) r ≫ opPower T r) ⊗ₘ
      freeS.map ((linearMonoid V).power j)).app n).hom t))
    (HMonoid.diagonal_simplexElt n _)).trans
    (congrArg (((linearMonoid V).collapse r).app n).hom
      ((tensorHom_app_tmul _ _ n _ _).trans (congrArg _ (map_power_pointElt j x))))

/-- The derivative of order zero. -/
theorem derivTerm_zero (T : reduced (underlying V) ⟶ reduced (underlying V)) (j : ℕ) :
    derivTerm T 0 j = freeS.map ((linearMonoid V).power j) := by
  suffices key : ∀ (n : SimplexCategoryᵒᵖ) (x : V.obj n), ((derivTerm T 0 j).app n).hom
      (pointElt x) = ((freeS.map ((linearMonoid V).power j)).app n).hom (pointElt x) from
    NatTrans.ext (funext fun n => freeS_ext (key n))
  intro n x
  rw [derivTerm_pointElt, map_power_pointElt]
  show (show ℚ from ((augment (underlying V)).app n).hom (pointElt x)) •
    pointElt ((j : ℚ) • x) = _
  exact (congrArg (fun t : ℚ => t • pointElt ((j : ℚ) • x))
    (augment_simplexElt (X := underlying V) n x)).trans (one_smul _ _)

/-- The derivative of one order more. -/
theorem derivTerm_succ {ι : Type} [Fintype ι] (w : ι → ℚ) (k : ι → ℕ) (r j : ℕ) :
    derivTerm (weightedOp V w k) (r + 1) j = ∑ i, w i •
      (derivTerm (weightedOp V w k) r (k i + j) - derivTerm (weightedOp V w k) r j) := by
  let A := linearMonoid V
  let T := weightedOp V w k
  suffices key : ∀ (n : SimplexCategoryᵒᵖ) (x : V.obj n),
      ((derivTerm T (r + 1) j).app n).hom (pointElt x) =
        ((∑ i, w i • (derivTerm T r (k i + j) - derivTerm T r j)).app n).hom (pointElt x) from
    NatTrans.ext (funext fun n => freeS_ext (key n))
  intro n x
  let z := ((opPower T r).app n).hom (((A.spread (𝟙 _) r).app n).hom (pointElt x))
  let a : V.obj n := (j : ℚ) • x
  let ψ : (reduced (underlying V)).obj n →ₗ[ℚ] (freeS.obj (underlying V)).obj n :=
    ((A.collapse (r + 1)).app n).hom ∘ₗ ((TensorProduct.mk ℚ
      ((HMonoid.tensorPower (underlying V) r).obj n ⊗[ℚ] (reduced (underlying V)).obj n)
      ((freeS.obj (underlying V)).obj n)).flip (pointElt a)) ∘ₗ TensorProduct.mk ℚ _ _ z
  have hψ : ∀ y : V.obj n, ψ (redElt y) = ((A.collapse r).app n).hom
      (z ⊗ₜ[ℚ] (pointElt (y + a) - pointElt a)) := by
    intro y
    refine congrArg ((A.collapse r).app n).hom (congrArg (fun t => z ⊗ₜ[ℚ] t) ?_)
    show ((freeS.map A.mul).app n).hom (((freeTensor (underlying V) (underlying V)).hom.app n).hom
      (((kerIncl (augment (underlying V))).app n).hom (redElt y) ⊗ₜ[ℚ] pointElt a)) = _
    rw [incl_redElt]
    refine ((congrArg _ ((congrArg _ (TensorProduct.sub_tmul _ _ _)).trans
      (map_sub _ _ _))).trans (map_sub _ _ _)).trans (congrArg₂ (· - ·) ?_ ?_) <;>
    refine ((congrArg _ (freeTensor_hom_tmul n _ _)).trans (map_simplexElt A.mul n _)).trans
      (congrArg simplexElt ((add_app _ _ n _).trans ?_))
    · rfl
    · exact zero_add a
  have hT : (T.app n).hom (redElt x) = ∑ i, w i • redElt ((k i : ℚ) • x) :=
    (sum_app_hom _ _ n _).trans
      (Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (reducedMap_redElt (k i) x))
  have hs : ((opPower T (r + 1)).app n).hom (((A.spread (𝟙 _) (r + 1)).app n).hom (pointElt x)) =
      z ⊗ₜ[ℚ] (T.app n).hom (redElt x) :=
    (congrArg ((opPower T (r + 1)).app n).hom ((congrArg
      ((A.spread (𝟙 _) r ⊗ₘ reduce (𝟙 _) (A.unit _)).app n).hom
        (HMonoid.diagonal_simplexElt n _)).trans (tensorHom_app_tmul _ _ n _ _))).trans
      (tensorHom_app_tmul _ _ n _ _)
  refine (derivTerm_pointElt T (r + 1) j x).trans ?_
  rw [sum_app_hom]
  refine (congrArg (fun t => ((A.collapse (r + 1)).app n).hom (t ⊗ₜ[ℚ] pointElt a)) hs).trans ?_
  show ψ ((T.app n).hom (redElt x)) = _
  rw [hT, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hψ]
  refine congrArg (w i • ·) ((congrArg _ (TensorProduct.tmul_sub _ _ _)).trans
    ((map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ (derivTerm_pointElt T r j x).symm)))
  refine Eq.trans ?_ (derivTerm_pointElt T r (k i + j) x).symm
  rw [Nat.cast_add, add_smul]

variable (V) in
/-- The coefficient of order `s` of the multiples of the identity. -/
def weightPart (d s : ℕ) :
    homol (freeS.obj (underlying V)) d →ₗ[ℚ] homol (freeS.obj (underlying V)) d :=
  seqCoeff d s fun n => mapH ((linearMonoid V).power n) d

/-- The derivatives on homology. -/
theorem homolMap_derivTerm (hV : (linearMonoid V).IsConnected) {ι : Type} [Fintype ι] {d : ℕ}
    {w : ι → ℚ} {k : ι → ℕ} (h : ExtractsLinear d w k) : ∀ r j : ℕ,
      homolMap (derivTerm (weightedOp V w k) r j) d = ∑ s ∈ Finset.range (d + 1),
        ((s.descFactorial r : ℚ) * (j : ℚ) ^ (s - r)) • weightPart V d s
  | 0, j => by
    rw [derivTerm_zero]
    refine (((linearMonoid V).isPolySeq_multiple hV d (𝟙 _)).eq_sum j).trans ?_
    exact Finset.sum_congr rfl fun s _ => by simp [weightPart]
  | r + 1, j => by
    let Φ : (freeS.obj (underlying V) ⟶ freeS.obj (underlying V)) →+
        (homol (freeS.obj (underlying V)) d →ₗ[ℚ] homol (freeS.obj (underlying V)) d) :=
      { toFun := fun f => homolMap f d
        map_zero' := homolMap_zero d
        map_add' := fun f g => homolMap_add f g d }
    calc homolMap (derivTerm (weightedOp V w k) (r + 1) j) d
        = ∑ i, w i • (homolMap (derivTerm (weightedOp V w k) r (k i + j)) d -
            homolMap (derivTerm (weightedOp V w k) r j) d) := by
          rw [derivTerm_succ]
          refine (map_sum Φ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
          refine (map_smul Φ.toRatLinearMap (w i) _).trans (congrArg (w i • ·) ?_)
          exact map_sub Φ _ _
      _ = ∑ s ∈ Finset.range (d + 1), ((s.descFactorial r : ℚ) *
            ∑ i, w i * (((k i : ℚ) + (j : ℚ)) ^ (s - r) - (j : ℚ) ^ (s - r))) •
              weightPart V d s := by
          simp only [homolMap_derivTerm hV h r, ← Finset.sum_sub_distrib, Finset.smul_sum,
            ← sub_smul, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
          refine congrArg (· • weightPart V d s) (Finset.sum_congr rfl fun i _ => ?_)
          push_cast
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [h.sum_sub_pow _ ((Nat.sub_le s r).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))),
            Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub, mul_left_comm, ← mul_assoc]

/-- The derivative at zero is a multiple of one coefficient. -/
theorem homolMap_derivTerm_zero (hV : (linearMonoid V).IsConnected) {ι : Type} [Fintype ι]
    {d : ℕ} {w : ι → ℚ} {k : ι → ℕ} (h : ExtractsLinear d w k) {r : ℕ} (hr : r ≤ d) :
    homolMap (derivTerm (weightedOp V w k) r 0) d = (r.factorial : ℚ) • weightPart V d r := by
  rw [homolMap_derivTerm hV h, Finset.sum_eq_single r]
  · rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  · intro s _ hs
    rcases lt_or_gt_of_ne hs with hlt | hlt
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt, Nat.cast_zero, zero_mul, zero_smul]
    · rw [Nat.cast_zero, zero_pow (by omega), mul_zero, zero_smul]
  · exact fun hn => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hr)) hn

/-- Multiplying the factors of a tensor power to zero. -/
def evalZero (r : ℕ) : HMonoid.tensorPower (underlying V) r ⟶ freeS.obj (underlying V) :=
  (ρ_ _).inv ≫ HMonoid.tensorPower (underlying V) r ◁ vertexLine (linearMonoid V).one ≫
    (linearMonoid V).collapse r

/-- The derivative at zero factors through the tensor power. -/
theorem derivTerm_zero_eq (T : reduced (underlying V) ⟶ reduced (underlying V)) (r : ℕ) :
    derivTerm T r 0 = (linearMonoid V).spread (𝟙 _) r ≫ opPower T r ≫ evalZero r := by
  suffices key : ∀ (n : SimplexCategoryᵒᵖ) (x : V.obj n), ((derivTerm T r 0).app n).hom
      (pointElt x) = (((linearMonoid V).spread (𝟙 _) r ≫ opPower T r ≫ evalZero r).app n).hom
        (pointElt x) from NatTrans.ext (funext fun n => freeS_ext (key n))
  intro n x
  refine (derivTerm_pointElt T r 0 x).trans ?_
  refine congrArg (((linearMonoid V).collapse r).app n).hom (congrArg (fun t => _ ⊗ₜ[ℚ] t) ?_)
  show _ = (1 : ℚ) • simplexElt _
  rw [one_smul, Nat.cast_zero, zero_smul]
  exact congrArg simplexElt (map_zero (V.map _).hom).symm

end StableMappingClass.RationalLoop
