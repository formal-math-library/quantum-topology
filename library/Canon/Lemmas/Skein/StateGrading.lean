/-
The grading of the stated skein module by the sums of the states over the boundary components.
-/
import Canon.Lemmas.Skein.StateSum
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# The stated skein module is graded by the state sums

The defining relations of the stated skein module of a surface are homogeneous for the sums of
the states over unions of boundary components: the skein relation and the trivial loop relation
do not touch the ends, a trivial arc with the states `+`, `-` adds two opposite states on one
boundary component, a trivial arc with equal states is a relation by itself, and an exchange of
states moves or removes two opposite states on one boundary component.  So, for a family `C` of
unions of boundary components, the stated skein module is graded by the functions `ι → ℤ`: the
part of degree `d` is spanned by the classes of the stated tangles whose state sum over `C i`
is `d i` for every `i`.

## Main definitions and statements

* `Skein.RelatorFunctional.homogeneousPart`: for a module of classes modulo relators that are
  homogeneous for a degree function on the generators, the projection to the part of a given
  degree.
* `Skein.StatedTangle.stateDegree C T`: the state sums of a stated tangle over a family of
  sets.
* `Skein.StatedSkein.stateSumPart`, `Skein.StatedSkein.stateSumPart_mk`: the projection of the
  stated skein module to its part of degree `d`; it fixes the classes of the stated tangles of
  degree `d` and kills the classes of the others.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace RelatorFunctional

variable {R : Type*} [CommRing R] {X D : Type*}

open Classical in
/-- On an element of the free module that is a combination of generators of one degree `d'`,
the linear extension of the map that sends a generator of degree `d` to its class modulo a
submodule, and the other generators to zero, is the class of the element if `d' = d` and zero
otherwise. -/
theorem linearCombination_ite_of_mem_span (N : Submodule R (X →₀ R)) (deg : X → D) (d d' : D)
    {ρ : X →₀ R}
    (hρ : ρ ∈ Submodule.span R ((fun x => Finsupp.single x (1 : R)) '' {x | deg x = d'})) :
    Finsupp.linearCombination R
        (fun x => if deg x = d then N.mkQ (Finsupp.single x 1) else 0) ρ =
      if d' = d then N.mkQ ρ else 0 := by
  induction hρ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Finsupp.linearCombination_single, one_smul, show deg x = d' from hx]
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add, hu, hv]
    split_ifs
    · rw [map_add]
    · rw [add_zero]
  | smul c u _ hu =>
    rw [map_smul, hu]
    split_ifs
    · rw [map_smul]
    · rw [smul_zero]

open Classical in
/-- **The parts of a module of classes modulo homogeneous relators.**  Let `deg` be a degree
function on the generators such that every relator is a combination of generators of one
degree.  The projection to the part of degree `d` of the quotient of the free module by the
relators sends the class of a generator of degree `d` to itself and the classes of the other
generators to zero. -/
def homogeneousPart (S : Set (X →₀ R)) (deg : X → D)
    (hS : ∀ ρ ∈ S, ∃ d', ρ ∈
      Submodule.span R ((fun x => Finsupp.single x (1 : R)) '' {x | deg x = d'})) (d : D) :
    ((X →₀ R) ⧸ Submodule.span R S) →ₗ[R] ((X →₀ R) ⧸ Submodule.span R S) :=
  (Submodule.span R S).liftQ
    (Finsupp.linearCombination R
      (fun x => if deg x = d then (Submodule.span R S).mkQ (Finsupp.single x 1) else 0))
    (Submodule.span_le.2 fun ρ hρ => by
      obtain ⟨d', hd'⟩ := hS ρ hρ
      have h := linearCombination_ite_of_mem_span (Submodule.span R S) deg d d' hd'
      have h0 : (Submodule.span R S).mkQ ρ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hρ)
      rw [h0, ite_self] at h
      exact h)

open Classical in
/-- The projection to the part of degree `d` on the class of a generator. -/
theorem homogeneousPart_mk_single (S : Set (X →₀ R)) (deg : X → D)
    (hS : ∀ ρ ∈ S, ∃ d', ρ ∈
      Submodule.span R ((fun x => Finsupp.single x (1 : R)) '' {x | deg x = d'})) (d : D)
    (x : X) :
    homogeneousPart S deg hS d (Submodule.Quotient.mk (Finsupp.single x 1)) =
      if deg x = d then Submodule.Quotient.mk (Finsupp.single x 1) else 0 := by
  have h : homogeneousPart S deg hS d (Submodule.Quotient.mk (Finsupp.single x 1)) =
      Finsupp.linearCombination R
        (fun x => if deg x = d then (Submodule.span R S).mkQ (Finsupp.single x 1) else 0)
        (Finsupp.single x 1) := rfl
  rw [h, Finsupp.linearCombination_single, one_smul]
  rfl

end RelatorFunctional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {ι : Type*}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- The state sums of a stated tangle over the sets of a family: its degree. -/
def StatedTangle.stateDegree {X : Set S} (C : ι → Set S) (T : StatedTangle I X ℤˣ) : ι → ℤ :=
  fun i => T.stateSum (C i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The degree of an isotopy class of stated tangles, for a family of sets each of which
contains, with every point of the end locus, the connected component of that point. -/
def StatedTangle.Class.stateDegree {X : Set S} (C : ι → Set S)
    (hC : ∀ i, ∀ x ∈ X, x ∈ C i → connectedComponentIn X x ⊆ C i) :
    StatedTangle.Class I X ℤˣ → ι → ℤ :=
  Quot.lift (StatedTangle.stateDegree C) fun _ _ h => funext fun i => h.stateSum_eq (hC i)

/-- **The defining relations of the stated skein module are homogeneous** for the state sums
over unions of boundary components: each of them is a combination of classes of stated tangles
with the same state sums. -/
theorem statedSkeinRelators_homogeneous (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
    (r : Rˣ) (C : ι → Set S)
    (hC : ∀ i, ∀ x ∈ I.boundary S, x ∈ C i → connectedComponentIn (I.boundary S) x ⊆ C i) :
    ∀ ρ ∈ statedSkeinRelators o R r, ∃ d', ρ ∈ Submodule.span R
      ((fun x => Finsupp.single x (1 : R)) ''
        {x | StatedTangle.Class.stateDegree C hC x = d'}) := by
  have hmem : ∀ (T T' : StatedTangle I (I.boundary S) ℤˣ),
      StatedTangle.stateDegree C T' = StatedTangle.stateDegree C T →
      Finsupp.single (Quot.mk _ T' : StatedTangle.Class I (I.boundary S) ℤˣ) (1 : R) ∈
        Submodule.span R ((fun x => Finsupp.single x (1 : R)) ''
          {x | StatedTangle.Class.stateDegree C hC x = StatedTangle.stateDegree C T}) :=
    fun T T' h => Submodule.subset_span ⟨Quot.mk _ T', h, rfl⟩
  rintro ρ ((((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) |
    ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
  · obtain ⟨-, -, -, -, -, -, -, -, hA, hB⟩ := h
    exact ⟨StatedTangle.stateDegree C Tp, Submodule.sub_mem _ (Submodule.sub_mem _
      (hmem Tp Tp rfl)
      (Submodule.smul_mem _ _ (hmem Tp T0 (funext fun i =>
        (StatedTangle.stateSum_congr hA (C i)).symm))))
      (Submodule.smul_mem _ _ (hmem Tp Ti (funext fun i =>
        (StatedTangle.stateSum_congr hB (C i)).symm)))⟩
  · obtain ⟨-, -, -, -, he⟩ := h
    exact ⟨StatedTangle.stateDegree C T, Submodule.add_mem _
      (hmem T T' (funext fun i => StatedTangle.stateSum_congr he (C i)))
      (Submodule.smul_mem _ _ (hmem T T rfl))⟩
  · exact ⟨StatedTangle.stateDegree C T, Submodule.sub_mem _
      (hmem T T' (funext fun i => h.stateSum_eq (by simp) (hC i)))
      (Submodule.smul_mem _ _ (hmem T T rfl))⟩
  · exact ⟨StatedTangle.stateDegree C T', hmem T' T' rfl⟩
  · exact ⟨StatedTangle.stateDegree C T₃, Submodule.sub_mem _ (Submodule.sub_mem _
      (hmem T₃ T₁ (funext fun i => (h.stateSum_eq rfl (hC i)).1))
      (Submodule.smul_mem _ _ (hmem T₃ T₂ (funext fun i => (h.stateSum_eq rfl (hC i)).2))))
      (Submodule.smul_mem _ _ (hmem T₃ T₃ rfl))⟩

namespace StatedSkein

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) (C : ι → Set S)
  (hC : ∀ i, ∀ x ∈ I.boundary S, x ∈ C i → connectedComponentIn (I.boundary S) x ⊆ C i)

/-- **The projection of the stated skein module to its part of a given degree**, for the
grading by the state sums over a family `C` of unions of boundary components: it sends the
class of a stated tangle whose state sums over the sets `C i` are `d i` to itself, and the
classes of the other stated tangles to zero. -/
def stateSumPart (d : ι → ℤ) : StatedSkein o R r →ₗ[R] StatedSkein o R r :=
  RelatorFunctional.homogeneousPart (statedSkeinRelators o R r)
    (StatedTangle.Class.stateDegree C hC) (statedSkeinRelators_homogeneous o R r C hC) d

open Classical in
/-- The projection to the part of degree `d` on the class of a stated tangle. -/
theorem stateSumPart_mk (d : ι → ℤ) (T : StatedTangle I (I.boundary S) ℤˣ) :
    stateSumPart o R r C hC d (mk o R r T) =
      if StatedTangle.stateDegree C T = d then mk o R r T else 0 :=
  RelatorFunctional.homogeneousPart_mk_single (statedSkeinRelators o R r)
    (StatedTangle.Class.stateDegree C hC) (statedSkeinRelators_homogeneous o R r C hC) d
    (Quot.mk _ T)

/-- The projection to the part of the degree of a stated tangle fixes its class. -/
theorem stateSumPart_mk_self (T : StatedTangle I (I.boundary S) ℤˣ) :
    stateSumPart o R r C hC (StatedTangle.stateDegree C T) (mk o R r T) = mk o R r T := by
  classical
  rw [stateSumPart_mk, if_pos rfl]

end StatedSkein

end Skein
