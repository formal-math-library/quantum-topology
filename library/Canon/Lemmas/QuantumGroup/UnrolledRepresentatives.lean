/-
Representatives of the simple weight modules of non-integral degree of the unrolled quantum
group of `sl(2)`, up to tensoring with the one-dimensional modules `σ ^ z`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledBraiding

/-!
# Representatives of the simple weight modules of `U_q^H sl(2)` of non-integral degree

At `q = exp (π i / r)` let `r' = r` for odd `r` and `r' = r / 2` for even `r`, so that `H` acts
on the one-dimensional module `σ ^ z` by `2 z r'`. Tensoring with `σ ^ z` shifts the parameter of
the modules `V_α` by `2 z r'`. Hence, in a degree `g` of `ℂ / 2ℤ` that is not the class of an
integer, and for `γ₀` with `γ₀ + r - 1` in the class `g`, the `r'` modules `V_(γ₀ + 2 i)`,
`i < r'`, represent the simple modules of degree `g` up to tensoring with the `σ ^ z`, each
exactly once.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.nonempty_sigmaModule_tensor_typicalModule_iso`:
  `σ ^ z ⊗ V_α ≅ V_(α + 2 z r')`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.typicalModule_hom_eq_zero`: there is no non-zero
  morphism from `V_γ` to a simple `V_γ'` with `γ ≠ γ'`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.existsUnique_iso_sigmaModule_tensor_typicalModule`:
  a simple module of degree `g` is isomorphic to `σ ^ z ⊗ V_(γ₀ + 2 i)` for exactly one `i < r'`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.representatives`: the modules `V_(γ₀ + 2 i)`, `i < r'`,
  have degree `g`, are simple with `γ₀ + 2 i` not an integer, and every simple module of degree
  `g` is isomorphic to `σ ^ z ⊗ V_(γ₀ + 2 i)` for exactly one `i`.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- Tensoring `V_α` with the one-dimensional module `ℂ^H_(m r)` shifts the parameter by `m r`:
`V_α ⊗ ℂ^H_(m r) ≅ V_(α + m r)`. -/
theorem nonempty_typicalModule_tensor_oneDimModule_iso (α : ℂ) (m : ℤ) {β : ℂ}
    (hβ : β = α + m * r) :
    Nonempty (typicalModule r α ⊗ oneDimModule r m ≅ typicalModule r β) :=
  (nonempty_tensor_oneDim_iso (NeZero.ne r) _ m rfl _ (by rw [hβ]; ring) _).map
    fun e => ObjectProperty.isoMk _ e

/-- Tensoring `V_α` with `σ ^ z` on the left shifts the parameter by the weight of `σ ^ z`:
`σ ^ z ⊗ V_α ≅ V_(α + k r)` with `k = z` for even `r` and `k = 2 z` for odd `r`, that is
`σ ^ z ⊗ V_α ≅ V_(α + 2 z r')`. -/
theorem nonempty_sigmaModule_tensor_typicalModule_iso (α : ℂ) (z : ℤ) {β : ℂ}
    (hβ : β = α + ((if Even r then z else 2 * z : ℤ) : ℂ) * r) :
    Nonempty (sigmaModule r z ⊗ typicalModule r α ≅ typicalModule r β) := by
  obtain ⟨e⟩ := nonempty_typicalModule_tensor_oneDimModule_iso (r := r) α
    (if Even r then z else 2 * z) hβ
  exact ⟨β_ _ _ ≪≫ e⟩

/-- Isomorphic modules `V_α` and `V_β` have the same parameter. -/
theorem eq_of_typicalModule_iso {α β : ℂ} (e : typicalModule r α ≅ typicalModule r β) :
    α = β := by
  have h := eq_of_highestWeightRep_iso (NeZero.ne r) _ _ ((ObjectProperty.ι _).mapIso e)
  linear_combination h

/-- The module `V_γ` has degree `g` exactly when `γ + r - 1` lies in the class `g`. -/
theorem hasDegree_typicalModule_iff (γ : ℂ) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    hasDegree r g (typicalModule r γ) ↔
      ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g := by
  constructor
  · intro h
    refine h _ ((hasEigenvalue_highestWeightRep_H_iff _ _).mpr
      ⟨⟨0, Nat.pos_of_neZero r⟩, ?_⟩)
    simp
  · rintro rfl
    exact hasDegree_highestWeightRep _ le_rfl

/-- If a weight module of degree `g` is isomorphic to `V_γ`, then `γ + r - 1` lies in the
class `g`. -/
theorem mk_eq_of_iso_typicalModule {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {V : WeightModuleB r}
    (hV : hasDegree r g V) {γ : ℂ} (e : V ≅ typicalModule r γ) :
    ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g := by
  have hr : 0 < r := Nat.pos_of_neZero r
  refine hV _ (Module.End.hasEigenvalue_of_hasEigenvector
    (x := e.inv.hom.1 (Pi.single ⟨0, hr⟩ 1)) ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩)
  · have h1 := congrArg (fun ψ => ψ (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) (e.inv.hom.2 H)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, highestWeightRep_H_single, map_smul]
    simp
  · intro h0
    have h1 : e.hom.hom.1 (e.inv.hom.1 (Pi.single ⟨0, hr⟩ 1)) = Pi.single ⟨0, hr⟩ 1 :=
      congrArg (fun φ : typicalModule r γ ⟶ typicalModule r γ =>
        φ.hom.1 (Pi.single ⟨0, hr⟩ 1)) e.inv_hom_id
    rw [h0, map_zero] at h1
    have h2 : (0 : ℂ) = (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℂ) : Fin r → ℂ) ⟨0, hr⟩ :=
      congrFun h1 ⟨0, hr⟩
    rw [Pi.single_eq_same] at h2
    exact zero_ne_one h2

/-- There is no non-zero morphism from `V_γ` to `V_γ'` when `γ ≠ γ'` and `V_γ'` is simple as a
module, that is `γ'` is not an integer or is an integral multiple of `r`. -/
theorem typicalModule_hom_eq_zero {γ γ' : ℂ} (hγ' : (∀ a : ℤ, γ' ≠ a) ∨ ∃ a : ℤ, γ' = a * r)
    (hne : γ ≠ γ') (φ : typicalModule r γ ⟶ typicalModule r γ') : φ = 0 := by
  have hr : 0 < r := Nat.pos_of_neZero r
  by_contra hφ
  have hx0 : φ.hom.1 (Pi.single ⟨0, hr⟩ 1) ≠ 0 := by
    intro h0
    apply hφ
    refine typicalModule_hom_ext hr γ ?_
    rw [h0]
    rfl
  have hEx : (typicalModule r γ').obj.ρ E (φ.hom.1 (Pi.single ⟨0, hr⟩ 1)) = 0 := by
    have h1 := congrArg (fun ψ => ψ (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) (φ.hom.2 E)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, highestWeightRep_E_single_zero _ hr, map_zero]
  have hHx : (typicalModule r γ').obj.ρ H (φ.hom.1 (Pi.single ⟨0, hr⟩ 1)) =
      (γ + r - 1) • φ.hom.1 (Pi.single ⟨0, hr⟩ 1) := by
    have h1 := congrArg (fun ψ => ψ (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) (φ.hom.2 H)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, highestWeightRep_H_single, map_smul]
    simp
  have hx := highestWeightRep_eq_smul_single_of_E_apply _
    (fun j hj hjr => hwCoeff_typical_ne_zero hγ' hj hjr) hr hEx
  have hHx' : (typicalModule r γ').obj.ρ H (φ.hom.1 (Pi.single ⟨0, hr⟩ 1)) =
      (γ' + r - 1) • φ.hom.1 (Pi.single ⟨0, hr⟩ 1) := by
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [map_smul, highestWeightRep_H_single, smul_comm]
    simp
  have h2 : ((γ + r - 1) - (γ' + r - 1)) • φ.hom.1 (Pi.single ⟨0, hr⟩ 1) = 0 := by
    rw [sub_smul, ← hHx, ← hHx', sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact hne (by linear_combination h3)
  · exact hx0 h3

/-- There is no non-zero morphism from `σ ^ z ⊗ V_β` to `V_α` when `α` is not `β` shifted by
the weight of `σ ^ z` and `V_α` is simple as a module. -/
theorem sigmaModule_tensor_typicalModule_hom_eq_zero {α β : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) (z : ℤ)
    (hne : β + ((if Even r then z else 2 * z : ℤ) : ℂ) * r ≠ α)
    (f : sigmaModule r z ⊗ typicalModule r β ⟶ typicalModule r α) : f = 0 := by
  obtain ⟨e⟩ := nonempty_sigmaModule_tensor_typicalModule_iso (r := r) β z rfl
  have h := typicalModule_hom_eq_zero hα hne (e.inv ≫ f)
  rw [← cancel_epi e.inv, h, Limits.comp_zero]

/-- The number `r'` of the sources: `r / 2` for even `r` and `r` for odd `r`. The module
`σ ^ z` has weight `2 z r'`. -/
def sigmaPeriod (r : ℕ) : ℕ := if Even r then r / 2 else r

/-- The number `r'` is positive. -/
theorem sigmaPeriod_pos : 0 < sigmaPeriod r := by
  have hr : 0 < r := Nat.pos_of_neZero r
  unfold sigmaPeriod
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    omega
  · exact hr

omit [NeZero r] in
/-- The weight of `σ ^ z` in terms of `r'`: the number `k r` with `k = z` for even `r` and
`k = 2 z` for odd `r` is `2 z r'`. -/
theorem sigma_weight_eq {m : ℕ} (hm : m = sigmaPeriod r) (z : ℤ) :
    (((if Even r then z else 2 * z : ℤ) : ℂ)) * r = 2 * z * m := by
  unfold sigmaPeriod at hm
  by_cases h : Even r
  · rw [if_pos h] at hm ⊢
    have h2 : r = 2 * m := by rw [hm, Nat.two_mul_div_two_of_even h]
    rw [h2]
    push_cast
    ring
  · rw [if_neg h] at hm ⊢
    rw [hm]
    push_cast
    ring

/-- **Classification of the simple modules of non-integral degree up to the modules `σ ^ z`.**
Let `g` be a degree that is not the class of an integer and `γ₀ + r - 1` a number in the class
`g`. A simple weight module of degree `g` (one whose endomorphisms are the scalars) is isomorphic
to `σ ^ z ⊗ V_(γ₀ + 2 i)` for exactly one `i < r'`, and some integer `z`. -/
theorem existsUnique_iso_sigmaModule_tensor_typicalModule
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {γ₀ : ℂ} (hγ₀ : ((γ₀ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g)
    {m : ℕ} (hm : m = sigmaPeriod r) {V : WeightModuleB r} (hV : hasDegree r g V)
    (hs : ModifiedTrace.IsSimple ℂ V) :
    ∃! i : Fin m, ∃ z : ℤ,
      Nonempty (V ≅ sigmaModule r z ⊗ typicalModule r (γ₀ + 2 * (i : ℕ))) := by
  obtain ⟨γ, -, ⟨e⟩⟩ := exists_iso_typicalModule_of_isSimple hg hV hs
  have h1 := mk_eq_of_iso_typicalModule hV e
  rw [← hγ₀, QuotientAddGroup.eq] at h1
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
  have hγk : γ = γ₀ + 2 * ((-k : ℤ) : ℂ) := by
    rw [zsmul_eq_mul] at hk
    push_cast
    linear_combination hk
  have hmpos : 0 < m := hm ▸ sigmaPeriod_pos
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hi0 : 0 ≤ -k % (m : ℤ) := Int.emod_nonneg _ hm0
  have hilt : -k % (m : ℤ) < m := Int.emod_lt_of_pos _ (by omega)
  have hdiv : (m : ℤ) * (-k / (m : ℤ)) + -k % (m : ℤ) = -k := Int.mul_ediv_add_emod _ _
  refine ⟨⟨(-k % (m : ℤ)).toNat, by omega⟩, ⟨-k / (m : ℤ), ?_⟩, ?_⟩
  · obtain ⟨e'⟩ := nonempty_sigmaModule_tensor_typicalModule_iso (r := r)
      (γ₀ + 2 * (((-k % (m : ℤ)).toNat : ℕ) : ℂ)) (-k / (m : ℤ)) (β := γ) (by
        rw [sigma_weight_eq hm, hγk]
        have h2 : (((-k % (m : ℤ)).toNat : ℕ) : ℂ) = ((-k % (m : ℤ) : ℤ) : ℂ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hi0]
        have h3 : ((-k : ℤ) : ℂ) =
            (m : ℂ) * ((-k / (m : ℤ) : ℤ) : ℂ) + ((-k % (m : ℤ) : ℤ) : ℂ) := by
          exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hdiv.symm
        rw [h2, h3]
        ring)
    exact ⟨e ≪≫ e'.symm⟩
  · rintro i' ⟨z', ⟨e'⟩⟩
    obtain ⟨e''⟩ := nonempty_sigmaModule_tensor_typicalModule_iso (r := r)
      (γ₀ + 2 * ((i' : ℕ) : ℂ)) z' rfl
    have h2 := eq_of_typicalModule_iso (e.symm ≪≫ e' ≪≫ e'')
    rw [sigma_weight_eq hm, hγk] at h2
    have h3 : ((-k : ℤ) : ℂ) = (((i' : ℕ) : ℤ) + z' * (m : ℤ) : ℤ) := by
      push_cast at h2 ⊢
      linear_combination h2 / 2
    have h4 : -k = ((i' : ℕ) : ℤ) + z' * (m : ℤ) := by exact_mod_cast h3
    have h5 : -k % (m : ℤ) = ((i' : ℕ) : ℤ) := by
      rw [h4, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    refine Fin.ext ?_
    show (i' : ℕ) = (-k % (m : ℤ)).toNat
    omega

/-- The parameter `γ_g` chosen for a degree `g` of `ℂ / 2ℤ`: the number `γ` for which
`γ + r - 1` is the chosen representative of the class `g`. The modules `V_(γ_g + 2 i)`, `i < r'`,
represent the simple modules of degree `g`. -/
noncomputable def degreeParameter (r : ℕ) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : ℂ :=
  Quotient.out g - r + 1

omit [NeZero r] in
/-- The number `γ_g + r - 1` lies in the class `g`. -/
theorem mk_degreeParameter (r : ℕ) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ((degreeParameter r g + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g := by
  have h : degreeParameter r g + r - 1 = Quotient.out g := by
    unfold degreeParameter
    ring
  rw [h]
  exact QuotientAddGroup.out_eq' g

omit [NeZero r] in
/-- In a degree `g` that is not the class of an integer, none of the parameters `γ_g + 2 i` is
an integer. -/
theorem degreeParameter_add_ne_intCast {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (i : ℕ) (a : ℤ) : degreeParameter r g + 2 * i ≠ a := by
  intro h
  apply hg
  refine ⟨a - 2 * i + r - 1, ?_⟩
  have h2 : ((a - 2 * i + r - 1 : ℤ) : ℂ) = degreeParameter r g + r - 1 := by
    push_cast
    rw [← h]
    ring
  show (((a - 2 * i + r - 1 : ℤ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g
  rw [h2]
  exact mk_degreeParameter r g

/-- The modules `V_(γ_g + 2 i)` have degree `g`. -/
theorem hasDegree_typicalModule_degreeParameter (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (i : ℕ) : hasDegree r g (typicalModule r (degreeParameter r g + 2 * i)) := by
  rw [hasDegree_typicalModule_iff]
  conv_rhs => rw [← mk_degreeParameter r g]
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(i : ℤ), by
    rw [zsmul_eq_mul]
    push_cast
    ring⟩

/-- **Representatives of the simple modules of non-integral degree.** Let `g` be a degree that
is not the class of an integer. The `r'` modules `V_(γ_g + 2 i)`, `i < r'`, have degree `g` and
are simple (their endomorphisms are the scalars), and every simple weight module of degree `g`
is isomorphic to `σ ^ z ⊗ V_(γ_g + 2 i)` for exactly one `i < r'`, and some integer `z`. -/
theorem representatives {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {m : ℕ} (hm : m = sigmaPeriod r) :
    (∀ i : Fin m, hasDegree r g (typicalModule r (degreeParameter r g + 2 * (i : ℕ))) ∧
        ModifiedTrace.IsSimple ℂ (typicalModule r (degreeParameter r g + 2 * (i : ℕ)))) ∧
      ∀ V : WeightModuleB r, hasDegree r g V → ModifiedTrace.IsSimple ℂ V →
        ∃! i : Fin m, ∃ z : ℤ,
          Nonempty (V ≅ sigmaModule r z ⊗ typicalModule r (degreeParameter r g + 2 * (i : ℕ))) :=
  ⟨fun i => ⟨hasDegree_typicalModule_degreeParameter g i, isSimple_typicalModule _⟩,
    fun _ hV hs => existsUnique_iso_sigmaModule_tensor_typicalModule hg (mk_degreeParameter r g)
      hm hV hs⟩

end WeightModuleB

end UnrolledSl2

end QuantumGroup
