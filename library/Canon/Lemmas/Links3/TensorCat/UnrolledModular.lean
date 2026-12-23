/-
The weight modules of the unrolled quantum group of `sl(2)` as a relative modular category, with
explicit representatives of the simple modules.
-/
import Canon.Lemmas.RelativeModular.UnrolledSetting
import Canon.RelativeModular.SurgeryInvariant

/-!
# The unrolled quantum group of `sl(2)` is relative modular

Let `q = exp (π i / r)` with `r ≥ 2` not divisible by `4`, and let `r' = r` for odd `r` and
`r' = r / 2` for even `r`.  The simple weight modules of a degree `g` that is not the class of an
integer are represented, up to tensoring with the modules `σ ^ z`, by the modules `V_(α + 2 l)` for
`l < r'`, where `V_α` has the degree `g`.  With these representatives and the modified trace on the
projective modules the weight modules are relative modular.

## Main results

* `Published3.UnrolledModular.isRelativeModular`: they are relative modular.
* `Published3.UnrolledModular.modularity`: the circles of the Kirby colours around two strands.
-/

namespace Published3.UnrolledModular

open CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2 RelativeModular

variable (r : ℕ) [NeZero r]

/-- The modules `V_(α + 2 l)` for `l < r'`, where `r' = r` for odd `r` and `r' = r / 2` for even
`r`. -/
noncomputable def typicalSet (α : ℂ) : Finset (WeightModuleB r) :=
  (Finset.univ : Finset (Fin (WeightModuleB.sigmaPeriod r))).map
    ⟨fun l : Fin (WeightModuleB.sigmaPeriod r) => typicalModule r (α + 2 * (l : ℕ)), fun l m h => by
      have h1 := typicalModule_injective (NeZero.ne r) h
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ two_ne_zero (add_left_cancel h1))⟩

/-- The degrees of integral weights. -/
abbrev singularDegrees : Set (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

variable {r} {s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ}
  {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}

theorem mem_typicalSet_iff {α : ℂ} {U : WeightModuleB r} : U ∈ typicalSet r α ↔
    ∃ l : Fin (WeightModuleB.sigmaPeriod r), typicalModule r (α + 2 * (l : ℕ)) = U :=
  Finset.mem_map.trans (exists_congr fun _ => and_iff_right (Finset.mem_univ _))

theorem sum_typicalSet (α : ℂ) {M : Type*} [AddCommMonoid M] (f : WeightModuleB r → M) :
    ∑ U ∈ typicalSet r α, f U =
      ∑ l : Fin (WeightModuleB.sigmaPeriod r), f (typicalModule r (α + 2 * (l : ℕ))) :=
  Finset.sum_map _ _ _

omit [NeZero r] in
/-- A number of a degree that is not the class of an integer is no integer, and neither are its
translates. -/
theorem add_ne_intCast (hs : ∀ g, ((s g + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g)
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hg : g ∉ singularDegrees) (l : ℕ) (n : ℤ) :
    s g + 2 * (l : ℂ) ≠ n := fun h => by
  refine hg ⟨n - 2 * l + r - 1, Eq.trans (congrArg _ ?_) (hs g)⟩
  push_cast
  linear_combination (-1 : ℂ) * h

/-- The modified dimension of the module `V_α` is `d(α)`. -/
theorem modifiedDim_typicalModule (ht : CGP.IsModifiedTrace r t) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    modifiedDim (isProjective (WeightModuleB r)) t (typicalModule r α) = CGP.modifiedDim r α := by
  have h : isProjective (WeightModuleB r) (typicalModule r α) :=
    WeightModuleB.projective_typicalModule (.inl hα)
  rw [modifiedDim, dif_pos h]
  exact ht.2 α h (.inl hα)

/-- **The Kirby colours around two strands.**  A circle with the Kirby colour of a degree `h` around
`U ⊗ U^*` is `r ^ 2 r' / d(U)` times evaluation followed by coevaluation, and it is zero around
`U ⊗ V^*` for different representatives `U` and `V` of a degree `g`. -/
theorem modularity (hr : 2 ≤ r) (ht : CGP.IsModifiedTrace r t)
    (hs : ∀ g, ((s g + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g)
    {g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hg : g ∉ singularDegrees)
    (hh : h ∉ singularDegrees) {U : WeightModuleB r} (hU : U ∈ typicalSet r (s g)) :
    modifiedDim (isProjective (WeightModuleB r)) t U ≠ 0 ∧
      ∑ W ∈ typicalSet r (s h), modifiedDim (isProjective (WeightModuleB r)) t W •
          encircle (WeightModuleB.twist r) W (U ⊗ Uᘁ) =
        ((r : ℂ) ^ 2 * WeightModuleB.sigmaPeriod r /
          modifiedDim (isProjective (WeightModuleB r)) t U) •
          (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) U ≫ η_ U Uᘁ) ∧
      ∀ V ∈ typicalSet r (s g), U ≠ V →
        ∑ W ∈ typicalSet r (s h), modifiedDim (isProjective (WeightModuleB r)) t W •
          encircle (WeightModuleB.twist r) W (U ⊗ Vᘁ) = 0 := by
  have hd (l : ℕ) := modifiedDim_typicalModule ht (add_ne_intCast hs hh l)
  obtain ⟨i, rfl⟩ := mem_typicalSet_iff.1 hU
  have hi := add_ne_intCast hs hg i
  rw [modifiedDim_typicalModule ht hi]
  refine ⟨CGP.ModifiedDim.ne_zero (NeZero.ne r) (.inl hi), ?_, fun V hV hUV => ?_⟩
  · rw [sum_typicalSet]
    simp only [hd]
    exact WeightModuleB.sum_modifiedDim_smul_encircle (WeightModuleB.twist r) CGP.ribbonSum_twist hr
      rfl hi (fun n => by simpa using add_ne_intCast hs hh 0 n)
  · obtain ⟨j, rfl⟩ := mem_typicalSet_iff.1 hV
    rw [sum_typicalSet]
    simp only [hd]
    exact WeightModuleB.sum_modifiedDim_smul_encircle_eq_zero (WeightModuleB.twist r)
      CGP.ribbonSum_twist hr rfl (fun n => by simpa using add_ne_intCast hs hg 0 n)
      (fun n => by simpa using add_ne_intCast hs hh 0 n) i.2 j.2
      fun hij => hUV (by rw [Fin.ext hij])

/-- **The weight modules are relative modular**, for `r` not divisible by `4`. -/
theorem isRelativeModular (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (ht : CGP.IsModifiedTrace r t)
    (hs : ∀ g, ((s g + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) :
    IsRelativeModular (WeightModuleB.twist r) (WeightModuleB.hasDegree r) singularDegrees
      (sigmaModule r) (isProjective (WeightModuleB r)) t (fun g => typicalSet r (s g)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := WeightModuleB.relativeModular_setting h4
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ht.1.1, ht.1, h10, fun g hg => ⟨fun U hU => ?_,
    fun V hV hsV => ?_⟩, (r : ℂ) ^ 2 * WeightModuleB.sigmaPeriod r,
    mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne r)))
      (Nat.cast_ne_zero.2 (WeightModuleB.sigmaPeriod_pos (r := r)).ne'),
    fun g h hg hh U hU => modularity hr ht hs hg hh hU⟩
  · obtain ⟨i, rfl⟩ := mem_typicalSet_iff.1 hU
    refine ⟨(WeightModuleB.hasDegree_typicalModule_iff _ _).2 ?_,
      WeightModuleB.isSimple_typicalModule _⟩
    conv_rhs => rw [← hs g]
    rw [QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(i : ℤ), by
      rw [zsmul_eq_mul]
      push_cast
      ring⟩
  · obtain ⟨i, ⟨z, ⟨e⟩⟩, hi⟩ := WeightModuleB.existsUnique_iso_sigmaModule_tensor_typicalModule hg
      (hs g) rfl hV hsV
    refine ⟨typicalModule r (s g + 2 * (i : ℕ)), ⟨mem_typicalSet_iff.2 ⟨i, rfl⟩, z, ⟨e ≪≫ β_ _ _⟩⟩,
      ?_⟩
    rintro U ⟨hU, z', ⟨e'⟩⟩
    obtain ⟨j, rfl⟩ := mem_typicalSet_iff.1 hU
    rw [hi j ⟨z', ⟨e' ≪≫ β_ _ _⟩⟩]

end Published3.UnrolledModular
