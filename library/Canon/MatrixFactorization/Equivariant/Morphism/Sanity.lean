import Canon.MatrixFactorization.Equivariant.Morphism
import Canon.OblomkovRozansky.Convolution

/-!
# Examples of maps of spaces

The projections `𝒳_3 → 𝒳_2` of Oblomkov and Rozansky are maps of spaces and pick out two of the
three copies.  A map that is not regular, and one that exchanges two copies, are not maps of
spaces.
-/

noncomputable section

open OblomkovRozansky

namespace MatrixFactorization.MorphismSanity

variable {n ℓ ℓ' ℓ'' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The identity of a space. -/
def idMap (S : BorelSpace G R₀ n ℓ) : BorelSpace.Morphism S S where
  toFun := id
  copies := RelEmbedding.refl _
  regular _ h := h
  map_smul _ _ := rfl

/-- The composite of two maps of spaces. -/
def compMap {S'' : BorelSpace G R₀ n ℓ''} {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) (ψ : BorelSpace.Morphism S'' S') :
    BorelSpace.Morphism S'' S where
  toFun z := φ.toFun (ψ.toFun z)
  copies := φ.copies.trans ψ.copies
  regular a ha := ψ.regular _ (φ.regular a ha)
  map_smul h z := by rw [ψ.map_smul, φ.map_smul]; rfl

/-- The identity of a space is a map of spaces, with every copy chosen. -/
theorem exists_id (S : BorelSpace G R₀ n ℓ) :
    ∃ φ : BorelSpace.Morphism S S, (∀ z, φ.toFun z = z) ∧ ∀ k, φ.copies k = k :=
  ⟨idMap S, fun _ => rfl, fun _ => rfl⟩

/-- A function invariant under the group of the target pulls back to a function invariant under the
group of the source. -/
theorem comp_invariant {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) (a : S.Point → ℂ)
    (ha : ∀ (h : EquivGroup G n ℓ) (x : S.Point), a (h • x) = a x) (h : EquivGroup G n ℓ')
    (z : S'.Point) : a (φ.toFun (h • z)) = a (φ.toFun z) := by
  rw [φ.map_smul, ha]

/-- The projection `π₁₂` keeps the matrix and the first two copies. -/
theorem proj12_values (z : (configurationSpace n 3).Point) :
    ((proj12 n).toFun z).X = z.X ∧ ((proj12 n).toFun z).g 0 = z.g 0 ∧
      ((proj12 n).toFun z).g 1 = z.g 1 ∧ ((proj12 n).toFun z).Y 0 = z.Y 0 ∧
      ((proj12 n).toFun z).Y 1 = z.Y 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The projection `π₁₃` picks out the first and the last copy. -/
theorem proj13_copies :
    (proj13 n).toMorphism.copies 0 = 0 ∧ (proj13 n).toMorphism.copies 1 = 2 :=
  ⟨rfl, rfl⟩

/-- The potential pulls back along `π₂₃` to a regular function. -/
theorem potential_proj23_mem :
    (fun z => potential n ((proj23 n).toFun z)) ∈ (configurationSpace n 3).ring :=
  (proj23 n).regular _ (potential_mem n)

/-- The map of `𝔤𝔩₂` that is the identity on invertible matrices and zero on the others commutes
with conjugation and with scaling, but is no map of spaces, as it is not regular. -/
theorem cutoff_not_morphism :
    ¬ ∃ φ : BorelSpace.Morphism (configurationSpace 2 0) (configurationSpace 2 0),
      ∀ z : ConfigPoint 2 0, ConfigPoint.X (φ.toFun z) = if z.X.det = 0 then 0 else z.X := by
  rintro ⟨φ, hφ⟩
  let c : ℂ → ConfigPoint 2 0 := fun t =>
    ⟨Matrix.diagonal ![1, t], finZeroElim, finZeroElim, fun k => k.elim0⟩
  have hc : ∀ a ∈ configRing 2 0, Continuous fun t => a (c t) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨q, rfl⟩ | ⟨q, -⟩) | ⟨k, -⟩) | ⟨q, -⟩
      · obtain ⟨i, j⟩ := q
        fin_cases i <;> fin_cases j <;> simp [c] <;> fun_prop
      · exact q.1.elim0
      · exact k.elim0
      · exact q.1.elim0
    | algebraMap r => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hlim := ((hc _ (φ.regular _ (X_mem_configRing 0 0))).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hv : ∀ t, ConfigPoint.X (φ.toFun (c t)) 0 0 = if t = 0 then 0 else 1 := fun t => by
    rw [hφ]
    by_cases ht : t = 0 <;> simp [c, ht]
  rw [hv, if_pos rfl] at hlim
  exact zero_ne_one (tendsto_nhds_unique hlim (Filter.Tendsto.congr'
    (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by simp [hv, ht])
    tendsto_const_nhds))

/-- The exchange of the two copies of `𝒳_2` is no map of spaces: the choice of copies is
increasing. -/
theorem swap_not_morphism :
    ¬ ∃ φ : BorelSpace.Morphism (configurationSpace 1 2) (configurationSpace 1 2),
      ∀ (z : ConfigPoint 1 2) (k : Fin 2), ConfigPoint.g (φ.toFun z) k = z.g k.rev := by
  rintro ⟨φ, hφ⟩
  have hcop : φ.copies 0 = 0 := by
    have h := φ.copies.strictMono (show (0 : Fin 2) < 1 by decide)
    omega
  let b : borelSubgroup 1 := borelDiag fun _ => Units.mk0 2 two_ne_zero
  let h : EquivGroup (GL (Fin 1) ℂ) 1 2 := (1, Function.update 1 0 b, 1)
  let z : ConfigPoint 1 2 := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  have e := congrArg (fun w : ConfigPoint 1 2 => (w.g 0).val 0 0) (φ.map_smul h z)
  have e₁ : ((h • z).g 1).val 0 0 = 1 := by simp [smul_g, h, z]
  have e₂ : (ConfigPoint.g (restrictHom (GL (Fin 1) ℂ) 1 φ.copies h • φ.toFun z) 0).val 0 0 =
      (2 : ℂ)⁻¹ := by
    show ((1 : GL (Fin 1) ℂ) * ConfigPoint.g (φ.toFun z) 0 *
      ((Function.update (1 : Fin 2 → borelSubgroup 1) 0 b (φ.copies 0) :
        borelSubgroup 1) : GL (Fin 1) ℂ)⁻¹).val 0 0 = _
    rw [hcop, hφ, Function.update_self, ← Subgroup.coe_inv,
      show b⁻¹ = borelDiag (fun _ => Units.mk0 2 two_ne_zero)⁻¹ from (map_inv borelDiag _).symm]
    simp [z]
  have e₀ : (ConfigPoint.g (φ.toFun (h • z)) 0).val 0 0 = ((h • z).g 1).val 0 0 := by
    rw [hφ]
    rfl
  have h21 : (1 : ℂ) = (2 : ℂ)⁻¹ := ((e₀.trans e₁).symm.trans e).trans e₂
  norm_num at h21

end MatrixFactorization.MorphismSanity

end
