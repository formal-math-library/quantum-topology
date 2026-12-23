/-
Basic rules of the skein algebra of a marked surface.
-/
import Canon.Skein.MullerAlgebra

/-!
# Rules of the skein algebra of a marked surface

The defining relations as equations between classes of tangles, the product of two classes, the
unit, and the fact that the classes of tangles span the algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The skein relation: the class of the crossing tangle of a skein triple is `q` times the class
of the `0`-smoothing plus `q⁻¹` times the class of the `∞`-smoothing. -/
theorem mk_skein {Tp T0 Ti : StatedTangle I P Unit} (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    mk o P R q Tp = (q : R) • mk o P R q T0 + ((q⁻¹ : Rˣ) : R) • mk o P R q Ti :=
  RelatorAlgebra.mk_single_eq_of_triple_mem (mullerSubmodule o P R q) (Quot.mk _ Tp)
    (Quot.mk _ T0) (Quot.mk _ Ti) _ _
    (Submodule.subset_span (Or.inl (Or.inl ⟨Tp, T0, Ti, h, rfl⟩)))

/-- The trivial loop relation: the class of the union of a tangle with a trivial loop is
`-(q² + q⁻²)` times the class of the tangle. -/
theorem mk_trivialLoop {T T' : StatedTangle I P Unit}
    (h : StatedTangle.IsTrivialLoopUnion o T T') :
    mk o P R q T' =
      -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • mk o P R q T) :=
  RelatorAlgebra.mk_single_eq_of_pair_mem (mullerSubmodule o P R q) (Quot.mk _ T') (Quot.mk _ T)
    _ (Submodule.subset_span (Or.inl (Or.inr ⟨T, T', h, rfl⟩)))

/-- The trivial arc relation: the class of the union of a tangle with a trivial arc is zero. -/
theorem mk_contractibleArc {T T' : StatedTangle I P Unit} (h : T.IsContractibleArcUnion T') :
    mk o P R q T' = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ⟨T, T', h, rfl⟩))

/-- Isotopic tangles have the same class. -/
theorem mk_eq_of_isotopic {T T' : StatedTangle I P Unit} (h : T.IsotopicB T') :
    mk o P R q T = mk o P R q T' := by
  unfold mk
  rw [Quot.sound h]

/-- The product of the ring structure is the stacking product. -/
theorem mul_apply (x y : MullerSkein o P R q) : mul o P R q x y = x * y := rfl

/-- The product of the classes of two tangles is the class of the first stacked above the
second. -/
theorem mk_mul_mk (T₁ T₂ : StatedTangle I P Unit) :
    mk o P R q T₁ * mk o P R q T₂ = mk o P R q (T₁.stack T₂) := by
  refine (RelatorAlgebra.mul_mk_single (mullerSubmodule o P R q)
    (TangleStack.muller_mapDomain_mul_left_mem o P R q)
    (TangleStack.muller_mapDomain_mul_right_mem o P R q) (Quot.mk _ T₁) (Quot.mk _ T₂) 1 1).trans ?_
  rw [mul_one]
  rfl

/-- The unit of the skein algebra of a marked surface is the class of the empty tangle. -/
theorem one_def : (1 : MullerSkein o P R q) = mk o P R q (StatedTangle.empty I P Unit) := rfl

/-- The structure map of the skein algebra of a marked surface sends a scalar to the
corresponding multiple of the class of the empty tangle. -/
theorem algebraMap_apply (r : R) :
    algebraMap R (MullerSkein o P R q) r = r • mk o P R q (StatedTangle.empty I P Unit) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def]

/-- The classes of `P`-tangles span the skein module of the marked surface. -/
theorem span_range_mk : Submodule.span R (Set.range (mk o P R q)) = ⊤ := by
  refine eq_top_iff.2 (le_trans
    (RelatorAlgebra.span_range_mk_single (mullerSubmodule o P R q)).ge (Submodule.span_mono ?_))
  rintro _ ⟨u, rfl⟩
  induction u using Quot.ind with | _ T =>
  exact ⟨T, rfl⟩

/-- To prove a statement about all elements of the skein module of a marked surface, it suffices
to prove it for the classes of tangles and to show that it is stable under sums and scalar
multiples. -/
theorem induction_on {p : MullerSkein o P R q → Prop} (x : MullerSkein o P R q)
    (hmk : ∀ T, p (mk o P R q T)) (hzero : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (r : R) x, p x → p (r • x)) : p x := by
  have hx : x ∈ Submodule.span R (Set.range (mk o P R q)) := by
    rw [span_range_mk]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, rfl⟩ := hx
    exact hmk T
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r x hx

/-- The universal property of the skein module of a marked surface: a function on `P`-tangles
with values in an `R`-module which respects isotopy, the skein relation, the trivial loop
relation and the trivial arc relation extends to a linear map on the skein module. -/
theorem exists_lift {M : Type*} [AddCommGroup M] [Module R M] (f : StatedTangle I P Unit → M)
    (hiso : ∀ T T' : StatedTangle I P Unit, T.IsotopicB T' → f T = f T')
    (hskein : ∀ Tp T0 Ti : StatedTangle I P Unit, StatedTangle.IsSkeinTriple o Tp T0 Ti →
      f Tp = (q : R) • f T0 + ((q⁻¹ : Rˣ) : R) • f Ti)
    (hloop : ∀ T T' : StatedTangle I P Unit, StatedTangle.IsTrivialLoopUnion o T T' →
      f T' = -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • f T))
    (harc : ∀ T T' : StatedTangle I P Unit, T.IsContractibleArcUnion T' → f T' = 0) :
    ∃ F : MullerSkein o P R q →ₗ[R] M, ∀ T, F (mk o P R q T) = f T := by
  let w : StatedTangle.Class I P Unit → M := Quot.lift f hiso
  have h3 : ∀ (x y z : StatedTangle.Class I P Unit) (a b : R),
      Finsupp.linearCombination R w
          (Finsupp.single x 1 - a • Finsupp.single y 1 - b • Finsupp.single z (1 : R)) =
        w x - a • w y - b • w z := fun x y z a b => by simp
  have h2 : ∀ (x y : StatedTangle.Class I P Unit) (d : R),
      Finsupp.linearCombination R w (Finsupp.single y 1 + d • Finsupp.single x (1 : R)) =
        w y + d • w x := fun x y d => by simp
  have hw : ∀ ρ ∈ mullerRelators o P R q, Finsupp.linearCombination R w ρ = 0 := by
    rintro ρ ((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩)
    · refine (h3 (Quot.mk _ Tp) (Quot.mk _ T0) (Quot.mk _ Ti) _ _).trans ?_
      change f Tp - (q : R) • f T0 - ((q⁻¹ : Rˣ) : R) • f Ti = 0
      rw [hskein Tp T0 Ti h]
      abel
    · refine (h2 (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
      change f T' + ((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • f T = 0
      rw [hloop T T' h]
      abel
    · refine (Finsupp.linearCombination_single R (v := w) (1 : R) (Quot.mk _ T')).trans ?_
      rw [one_smul]
      exact harc T T' h
  have hle : mullerSubmodule o P R q ≤ LinearMap.ker (Finsupp.linearCombination R w) :=
    Submodule.span_le.2 hw
  refine ⟨(mullerSubmodule o P R q).liftQ (Finsupp.linearCombination R w) hle, fun T => ?_⟩
  refine ((mullerSubmodule o P R q).liftQ_apply (Finsupp.linearCombination R w)
    (Finsupp.single (Quot.mk _ T) 1)).trans ?_
  refine (Finsupp.linearCombination_single R (v := w) (1 : R) (Quot.mk _ T)).trans ?_
  rw [one_smul]

end Skein.MullerSkein
