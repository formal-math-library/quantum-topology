/-
The weight representations of the quantum group of a reductive group.
-/
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.QuantumGroup.GroupForm
import Canon.Lemmas.QuantumGroup.HadicEnvelopingModule
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Graphical

/-!
# The weight representations of the quantum group of a reductive group

Let `G` be a reductive group with a maximal torus `T`, and `κ` an invariant form on its Lie algebra.
The weight representations of the h-adic quantum group, for the form that `2 κ` induces on the dual
of the Lie algebra of `T` and the characters of `T` as weights, are the modules over the quantized
enveloping algebra `U_h(𝔤)` of the Lie algebra and `κ` that are free of finite rank over `ℂ⟦X⟧` and
spanned by vectors whose weights are characters of `T`.

## Main results

* `QuantumGroup.HadicWeightRep.exists_isEquivalence_of_isReductive`: the equivalence of categories.
-/

open PowerSeries CategoryTheory QuantumGroup.quantizedEnveloping

noncomputable section

namespace QuantumGroup.HadicWeightRep

attribute [local instance] FurtherNotions.AdicTwist.isAdicComplete_of_free

section Lie

variable {ι : Type*} [DecidableEq ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {T : LieSubalgebra ℂ L}
  {κ : LinearMap.BilinForm ℂ L} {α : ι → Module.Dual ℂ T}

/-- The restriction of a bilinear form to a subalgebra. -/
abbrev restrictForm (κ : LinearMap.BilinForm ℂ L) (T : LieSubalgebra ℂ L) :
    LinearMap.BilinForm ℂ T :=
  κ.compl₁₂ (T.incl : T →ₗ[ℂ] L) (T.incl : T →ₗ[ℂ] L)

/-- For a symmetric form on a Lie algebra the form that twice the form induces belongs to the form
on the Cartan subalgebra. -/
theorem exists_isEnvelopingDatum (hκ : κ.IsSymm) [IsCartanForm (T.dualForm ((2 : ℂ) • κ)) α] :
    ∃ (h : ι → T) (A : Matrix ι ι ℤ),
      IsEnvelopingDatum (T.dualForm ((2 : ℂ) • κ)) α (restrictForm κ T) h A := by
  set B := T.dualForm ((2 : ℂ) • κ) with hB
  have hb (i : ι) : Function.Bijective
      (((2 : ℂ) • κ).compl₁₂ (T.incl : T →ₗ[ℂ] L) (T.incl : T →ₗ[ℂ] L)) :=
    T.bijective_of_dualForm_ne_zero fun h0 =>
      IsCartanForm.root_self_ne_zero (B := B) (α := α) i (by rw [hB, h0]; rfl)
  have hy (i : ι) : ∃ y : T, ∀ x : T, ((2 : ℂ) • κ) y x = α i x := by
    obtain ⟨y, hy⟩ := (hb i).2 (α i)
    exact ⟨y, fun x => LinearMap.congr_fun hy x⟩
  have ha (i j : ι) : ∃ a : ℤ, (a : ℂ) * B (α i) (α i) = 2 * B (α i) (α j) := by
    have h0 := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
    by_cases hij : i = j
    · exact ⟨2, by rw [hij, Int.cast_ofNat]⟩
    · obtain ⟨m, hm⟩ := IsCartanForm.cartan_nonpos (B := B) (α := α) i j hij
      exact ⟨-m, by rw [Int.cast_neg, Int.cast_natCast, ← hm, div_mul_cancel₀ _ h0]⟩
  choose y hy using hy
  choose A hA using ha
  have h1 (i : ι) (l : Module.Dual ℂ T) : B (α i) l = l (y i) := by
    obtain ⟨z, hz⟩ := (hb i).2 l
    have hz' (x : T) : ((2 : ℂ) • κ) z x = l x := LinearMap.congr_fun hz x
    rw [hB, T.dualForm_eq_apply_of_forall_apply_eq (hb i) (hy i) hz', ← hz']
    exact (hκ.smul (2 : ℂ)).eq _ _
  have h2 (i : ι) (x : T) : α i x = restrictForm κ T ((2 : ℂ) • y i) x := by
    rw [← hy i, map_smul]
    rfl
  refine ⟨fun i => (2 : ℂ) • y i, A, h2, fun i l => ?_, fun i j => ?_⟩
  · rw [h1, map_smul, smul_eq_mul]
  · rw [← h2, ← h2, map_smul, map_smul, ← h1, ← h1, smul_eq_mul, smul_eq_mul, mul_left_comm, hA,
      (IsCartanForm.isSymm (B := B) (α := α)).eq (α j) (α i)]

end Lie

section Group

open LinearAlgebraicGroup

/-- **The weight representations of a reductive group are the representations of its quantum
group.** -/
theorem exists_isEquivalence_of_isReductive {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] {G T : Subgroup (GL n ℂ)} (hG : IsReductive G) (hT : IsMaximalTorus G T)
    {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} (hκ : κ.IsLieMetric)
    {α : ι → Module.Dual ℂ (lieSubalgebra G T)} (hα : (lieSubalgebra G T).IsRootBase α) :
    ∃ (_ : IsCartanForm ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)
      (_ : Fact (∀ i, α i ∈ characterLattice G T)) (h : ι → lieSubalgebra G T)
      (A : Matrix ι ι ℤ), (∀ i (x : lieSubalgebra G T), κ (h i) x = α i x) ∧
      (∀ i j, (A i j : ℂ) * κ (h i) (h i) = 2 * κ (h i) (h j)) ∧
      ∃ Φ : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α ⥤
          (IsWeightModule (characterLattice G T) (restrictForm κ (lieSubalgebra G T)) h
            A).FullSubcategory,
        Φ.IsEquivalence ∧ ∀ M, ∃ e : M.M ≃+ (Φ.obj M).obj,
          (∀ (r : ℂ⟦X⟧) v, e (r • v) =
            algebraMap ℂ⟦X⟧ (Carrier (restrictForm κ (lieSubalgebra G T)) h A) r • e v) ∧
          (∀ x v, e (M.H x v) = cartan (restrictForm κ (lieSubalgebra G T)) h A x • e v) ∧
          (∀ i v, e (M.E i v) = (pos (restrictForm κ (lieSubalgebra G T)) h A i *
            expCartan (restrictForm κ (lieSubalgebra G T)) h A (1 / 4) (h i)) • e v) ∧
          ∀ i v, e ((1 - (hadicPow (-(κ (h i) (h i) / 2)) : ℂ⟦X⟧)) • M.F i v) =
            (algebraMap ℂ⟦X⟧ (Carrier (restrictForm κ (lieSubalgebra G T)) h A) X *
              neg (restrictForm κ (lieSubalgebra G T)) h A i *
                expCartan (restrictForm κ (lieSubalgebra G T)) h A (-(1 / 4)) (h i)) • e v := by
  have h2 : ((2 : ℂ) • κ).Nondegenerate := by
    have h := hκ.nondegenerate
    exact ⟨fun x hx => h.1 x fun y => by simpa using hx y,
      fun y hy => h.2 y fun x => by simpa using hy x⟩
  have h3 : ((2 : ℂ) • κ).lieInvariant (lieAlgebra G) := fun x y z => by
    simp [hκ.lieInvariant x y z]
  have hB := hT.isCartanForm_dualForm hG h2 (hκ.isSymm.smul (2 : ℂ)) h3 hα
  have hF : Fact (∀ i, α i ∈ characterLattice G T) := ⟨hT.root_mem hα⟩
  have h4 := exists_isEnvelopingDatum (κ := κ) (T := lieSubalgebra G T) (α := α) hκ.isSymm
  obtain ⟨h, A, hd⟩ := h4
  exact ⟨hB, hF, h, A, fun i x => (hd.root_apply i x).symm, hd.cartan_mul, weightModuleFunctor hd,
    isEquivalence_weightModuleFunctor hd, exists_addEquiv_toModule hd⟩

end Group

end QuantumGroup.HadicWeightRep

end
