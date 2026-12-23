/-
The weight modules of the unrolled quantum group of `sl(2)` as a relative modular category with
the sets of modules of the Kirby colours as representatives.
-/
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.RelativeModular.UnrolledKirby
import Canon.Lemmas.RelativeModular.UnrolledStabilisation
import Canon.RelativeModular

/-!
# The unrolled quantum group of `sl(2)` and the sets of the Kirby colours

The conditions of a relative modular category of Costantino, Geer and Patureau-Mirand for the
weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, graded by `ℂ/2ℤ`,
with the classes of the integers as singular degrees, the modules `σ ^ z` and, as
representatives of a degree `g`, the `r` modules `V_{s(g) + k}`, `k ∈ H_r`, for a section `s` of
the degrees.

* `ModifiedTrace.twistedEvaluation_comp_coevaluation_ne_zero`: the evaluation on the other side
  followed by the coevaluation is not zero for an object that is not zero.
* `QuantumGroup.UnrolledSl2.WeightModuleB.mem_kirbySet_iff`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.sum_kirbySet_fin`: the set `kirbySet r α` consists of
  the modules `V_(α + 1 - r + 2 i)`, `i < r`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.relativeModular_setting`: the grading, the singular
  degrees, the modules `σ ^ z`, their pairing with the degrees and the semisimple degrees.
* `QuantumGroup.UnrolledSl2.WeightModuleB.representatives_kirbySet`: for odd `r` the modules
  `V_{s(g) + k}`, `k ∈ H_r`, represent the simple modules of degree `g` up to the modules
  `σ ^ z`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.modularity_kirbySet`: for odd `r` the relative
  modularity identities of these sets, with the parameter `r³`.
-/

open CategoryTheory MonoidalCategory

namespace ModifiedTrace

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- The evaluation on the other side followed by the coevaluation, an endomorphism of
`U ⊗ U^*`, is not zero when the identity of `U` is not zero. -/
theorem twistedEvaluation_comp_coevaluation_ne_zero (θ : 𝟭 C ≅ 𝟭 C) {U : C} (hU : 𝟙 U ≠ 0) :
    twistedEvaluation θ U ≫ η_ U Uᘁ ≠ 0 := by
  intro h
  apply hU
  -- the evaluation followed by the coevaluation vanishes
  have h1 : ε_ U Uᘁ ≫ η_ U Uᘁ = 0 := by
    have h2 : (θ.app U).hom ▷ Uᘁ ≫ (β_ U Uᘁ).hom ≫ ε_ U Uᘁ ≫ η_ U Uᘁ = 0 := by
      simpa [twistedEvaluation] using h
    have h3 := congrArg (fun f => (β_ U Uᘁ).inv ≫ (θ.app U).inv ▷ Uᘁ ≫ f) h2
    simpa using h3
  -- so the coevaluation whiskered on the left vanishes
  have h4 : U ◁ η_ U Uᘁ = 0 := by
    have h5 : (η_ U Uᘁ ▷ U ≫ (α_ U Uᘁ U).hom ≫ U ◁ ε_ U Uᘁ) ≫ U ◁ η_ U Uᘁ = 0 := by
      rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h1,
        MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero]
    rw [ExactPairing.evaluation_coevaluation] at h5
    have h6 := congrArg (fun f => (ρ_ U).hom ≫ (λ_ U).inv ≫ f) h5
    simpa using h6
  -- and, by the naturality of the braiding, on the right
  have h7 : η_ U Uᘁ ▷ U = 0 := by
    have h8 := BraidedCategory.braiding_naturality_left (η_ U Uᘁ) U
    rw [h4, Limits.comp_zero] at h8
    have h9 := congrArg (fun f => f ≫ (β_ (U ⊗ Uᘁ) U).inv) h8
    simpa using h9
  have h10 := ExactPairing.evaluation_coevaluation U Uᘁ
  rw [h7, Limits.zero_comp] at h10
  have h11 := congrArg (fun f => (λ_ U).inv ≫ f ≫ (ρ_ U).hom) h10
  simpa using h11.symm

end ModifiedTrace

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The modules of the set `kirbySet r α` are the `r` modules `V_(α + 1 - r + 2 i)`, `i < r`. -/
theorem mem_kirbySet_iff {α : ℂ} {U : WeightModuleB r} :
    U ∈ kirbySet r α ↔ ∃ i : Fin r, U = typicalModule r (α + 1 - r + 2 * (i : ℕ)) := by
  unfold kirbySet CGP.weightSet
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨k, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    congr 1
    push_cast
    ring
  · rintro ⟨i, rfl⟩
    refine ⟨1 - (r : ℤ) + 2 * (i : ℕ), ⟨i, i.2, rfl⟩, ?_⟩
    congr 1
    push_cast
    ring

/-- A sum over the set `kirbySet r α` is the sum over `i < r` of the values at the modules
`V_(α + 1 - r + 2 i)`. -/
theorem sum_kirbySet_fin (α : ℂ) {N : Type*} [AddCommMonoid N] (f : WeightModuleB r → N) :
    ∑ U ∈ kirbySet r α, f U = ∑ i : Fin r, f (typicalModule r (α + 1 - r + 2 * (i : ℕ))) := by
  rw [sum_kirbySet]
  unfold CGP.weightSet
  rw [Finset.sum_image fun a _ b _ hab => by omega,
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      f (typicalModule r (α + ((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ)))) r]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

/-- **The setting of the relative modular category of weight modules**, for `r` not divisible
by `4`: the degrees form a grading, the classes of the integers are a small symmetric set, the
unit module is simple, the modules `σ ^ z` have degree `0` and trivial twist and multiply as
the integers add, tensoring a simple module with `σ ^ z`, `z ≠ 0`, gives a module that is not
isomorphic to it, the double braidings with the modules `σ ^ z` are given by a pairing, some
degree that is not the class of an integer has a simple module, the module `V_{1/2}`, and in
such a degree every module is a direct sum of finitely many simple modules, which are
projective, without non-zero morphisms between non-isomorphic ones. -/
theorem relativeModular_setting (h4 : ¬ 4 ∣ r) :
    RelativeModular.IsGrading (hasDegree r) ∧
    RelativeModular.IsSmallSymmetric
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
    ModifiedTrace.IsSimple ℂ (𝟙_ (WeightModuleB r)) ∧
    (∀ z : ℤ, hasDegree r 0 (sigmaModule r z)) ∧
    Nonempty (sigmaModule r 0 ≅ 𝟙_ (WeightModuleB r)) ∧
    (∀ z z' : ℤ, Nonempty (sigmaModule r z ⊗ sigmaModule r z' ≅ sigmaModule r (z + z'))) ∧
    (∀ z : ℤ, (WeightModuleB.twist r).hom.app (sigmaModule r z) = 𝟙 (sigmaModule r z)) ∧
    (∀ z : ℤ, z ≠ 0 → ∀ V : WeightModuleB r, ModifiedTrace.IsSimple ℂ V →
      IsEmpty (V ⊗ sigmaModule r z ≅ V)) ∧
    (∃ ψ : (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → ℤ → ℂˣ,
      (∀ g h z, ψ (g + h) z = ψ g z * ψ h z) ∧ (∀ g z z', ψ g (z + z') = ψ g z * ψ g z') ∧
        ∀ (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (V : WeightModuleB r), hasDegree r g V →
          ∀ z : ℤ, (β_ V (sigmaModule r z)).hom ≫ (β_ (sigmaModule r z) V).hom =
            (ψ g z : ℂ) • 𝟙 (V ⊗ sigmaModule r z)) ∧
    (∃ g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
        ∃ V : WeightModuleB r, hasDegree r g V ∧ ModifiedTrace.IsSimple ℂ V) ∧
    ∀ g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
      (∀ V : WeightModuleB r, hasDegree r g V → ∃ (n : ℕ) (W : Fin n → WeightModuleB r)
        (b : Limits.Bicone W), b.pt = V ∧ Nonempty b.IsBilimit ∧
          ∀ i, hasDegree r g (W i) ∧ ModifiedTrace.IsSimple ℂ (W i)) ∧
        (∀ V W : WeightModuleB r, hasDegree r g V → hasDegree r g W →
          ModifiedTrace.IsSimple ℂ V → ModifiedTrace.IsSimple ℂ W → IsEmpty (V ≅ W) →
            ∀ f : V ⟶ W, f = 0) ∧
        ∀ V : WeightModuleB r, hasDegree r g V → ModifiedTrace.IsSimple ℂ V →
          isProjective (WeightModuleB r) V := by
  refine ⟨isGrading_hasDegree, isSmallSymmetric_range_intCast, isSimple_tensorUnit,
    hasDegree_sigmaModule, ⟨(sigmaUnitIso 0 rfl).symm⟩, fun z z' => ⟨sigmaTensorIso z z' _ rfl⟩,
    hom_app_sigmaModule_of_ribbonSum (WeightModuleB.twist r) CGP.ribbonSum_twist h4,
    fun z hz V hV => ⟨fun e => (sigmaModule_free hz V hV).2.false (β_ (sigmaModule r z) V ≪≫ e)⟩,
    exists_pairing, ⟨_, not_mem_range_intCast fun n h => ?_, typicalModule r (1 / 2),
      (hasDegree_typicalModule_iff _ _).2 rfl, isSimple_typicalModule _⟩,
    fun g hg => ⟨(generic_semisimple hg).1, (generic_semisimple hg).2, fun V hV hsV => ?_⟩⟩
  · have h1 : ((2 * (n - r + 1) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast
      linear_combination -2 * h
    have h2 : 2 * (n - (r : ℤ) + 1) = 1 := by exact_mod_cast h1
    omega
  · obtain ⟨γ, hγ, ⟨e⟩⟩ := exists_iso_typicalModule_of_isSimple hg hV hsV
    exact Projective.of_iso e.symm (projective_typicalModule (Or.inl hγ))

/-- **The representatives of the generic degrees**, for odd `r`. Let `s` choose a complex number
in every class modulo `2ℤ`, and let `g` be a degree that is not the class of an integer. The
`r` modules `V_{s(g) + k}`, `k ∈ H_r`, are simple of degree `g`, and every simple module of
degree `g` is isomorphic to `U ⊗ σ ^ z` for exactly one of them and some integer `z`. -/
theorem representatives_kirbySet (hodd : Odd r) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    (∀ U ∈ kirbySet r (s g), hasDegree r g U ∧ ModifiedTrace.IsSimple ℂ U) ∧
      ∀ V : WeightModuleB r, hasDegree r g V → ModifiedTrace.IsSimple ℂ V →
        ∃! U, U ∈ kirbySet r (s g) ∧ ∃ z : ℤ, Nonempty (V ≅ U ⊗ sigmaModule r z) := by
  have hm : r = sigmaPeriod r := by
    unfold sigmaPeriod
    rw [if_neg (Nat.not_even_iff_odd.2 hodd)]
  have hγ : ((s g + 1 - r + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g := by
    rw [show s g + 1 - r + r - 1 = s g by ring, hs g]
  refine ⟨fun U hU => ?_, fun V hV hsV => ?_⟩
  · obtain ⟨i, rfl⟩ := mem_kirbySet_iff.1 hU
    refine ⟨(hasDegree_typicalModule_iff _ _).2 ?_, isSimple_typicalModule _⟩
    conv_rhs => rw [← hs g]
    rw [QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(i : ℤ), by
      rw [zsmul_eq_mul]
      push_cast
      ring⟩
  · obtain ⟨i, ⟨z, ⟨e⟩⟩, hi⟩ :=
      existsUnique_iso_sigmaModule_tensor_typicalModule hg hγ hm hV hsV
    refine ⟨typicalModule r (s g + 1 - r + 2 * (i : ℕ)),
      ⟨mem_kirbySet_iff.2 ⟨i, rfl⟩, z, ⟨e ≪≫ β_ _ _⟩⟩, ?_⟩
    rintro U ⟨hU, z', ⟨e'⟩⟩
    obtain ⟨j, rfl⟩ := mem_kirbySet_iff.1 hU
    rw [hi j ⟨z', ⟨e' ≪≫ β_ _ _⟩⟩]

/-- **The relative modularity of the generic degrees**, for odd `r ≥ 3`, with the parameter
`r³`. Let `d` be a function on the weight modules with the value `d(β)` on `V_β`, `β` not an
integer, let `s` choose a complex number in every class modulo `2ℤ`, and let `g` and `h` be
degrees that are not classes of integers. For a module `U` among the `V_{s(g) + k}`, `k ∈ H_r`:
`d(U)` is not zero; the sum over the modules `W` among the `V_{s(h) + k}` of `d(W)` times the
circle coloured `W` around `U ⊗ U^*` is `r³ / d(U)` times the evaluation on the other side
followed by the coevaluation; and for another module `V` among the `V_{s(g) + k}` the same sum
of circles around `U ⊗ V^*` is zero. -/
theorem modularity_kirbySet (hr : 2 ≤ r) (hodd : Odd r) (d : WeightModuleB r → ℂ)
    (hd : ∀ β : ℂ, (∀ n : ℤ, β ≠ n) → d (typicalModule r β) = CGP.modifiedDim r β)
    (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g)
    (g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hh : h ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (U : WeightModuleB r) (hU : U ∈ kirbySet r (s g)) :
    d U ≠ 0 ∧
      ∑ W ∈ kirbySet r (s h),
          d W • RelativeModular.encircle (WeightModuleB.twist r) W (U ⊗ Uᘁ) =
        ((r : ℂ) ^ 3 / d U) •
          (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) U ≫ η_ U Uᘁ) ∧
      ∀ V ∈ kirbySet r (s g), U ≠ V →
        ∑ W ∈ kirbySet r (s h),
          d W • RelativeModular.encircle (WeightModuleB.twist r) W (U ⊗ Vᘁ) = 0 := by
  have hm : r = if Even r then r / 2 else r := (if_neg (Nat.not_even_iff_odd.2 hodd)).symm
  have hne : ∀ g, g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
      ∀ (j : ℕ) (a : ℤ), s g + 1 - r + 2 * (j : ℂ) ≠ a := fun g hg j a ha =>
    ne_intCast_of_not_mem_range (by rwa [hs g]) (a - 1 + r - 2 * j)
      (by push_cast; linear_combination ha)
  have hne0 : ∀ g, g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
      ∀ a : ℤ, s g + 1 - r ≠ a := fun g hg a => by simpa using hne g hg 0 a
  have hd' : ∀ g, g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
      ∀ j : ℕ, d (typicalModule r (s g + 1 - r + 2 * (j : ℂ))) =
        CGP.modifiedDim r (s g + 1 - r + 2 * (j : ℂ)) := fun g hg j => hd _ (hne g hg j)
  obtain ⟨i, rfl⟩ := mem_kirbySet_iff.1 hU
  refine ⟨?_, ?_, fun V hV hUV => ?_⟩
  · rw [hd' g hg]
    exact CGP.ModifiedDim.ne_zero (NeZero.ne r) (Or.inl (hne g hg i))
  · rw [sum_kirbySet_fin, hd' g hg, show (r : ℂ) ^ 3 = (r : ℂ) ^ 2 * r by ring]
    simp only [hd' h hh]
    exact sum_modifiedDim_smul_encircle (WeightModuleB.twist r) CGP.ribbonSum_twist hr hm
      (hne g hg i) (hne0 h hh)
  · obtain ⟨j, rfl⟩ := mem_kirbySet_iff.1 hV
    rw [sum_kirbySet_fin]
    simp only [hd' h hh]
    exact sum_modifiedDim_smul_encircle_eq_zero (WeightModuleB.twist r) CGP.ribbonSum_twist hr
      hm (hne0 g hg) (hne0 h hh) i.2 j.2 fun hij => hUV (by rw [Fin.ext hij])

end WeightModuleB

end UnrolledSl2

end QuantumGroup
