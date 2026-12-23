/-
The Temperley–Lieb algebras with a loop value, presented as a planar algebra without labels.
-/
import Canon.PlanarAlgebra.Basic
import Canon.TemperleyLieb.Restriction
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.TemperleyLieb.CircleRemoval
import Canon.Lemmas.TemperleyLieb.Count

/-!
# The Temperley–Lieb planar algebra

A flat tangle with `k` end points on each edge has a value in the Temperley–Lieb algebra on `k`
strands with loop value `δ`: the diagram that is left when its circles are removed, times `δ` to the
number of the circles.  These values present the Temperley–Lieb algebras, with their standard
inclusions, as a general planar algebra without labels.  It is spherical, and over a field it is a
planar algebra as soon as `δ` is not zero.

## Main definitions

* `TemperleyLiebB.TL.flatValue`: the value of a flat tangle.
* `TemperleyLiebB.TL.presentation`: the presentation of the Temperley–Lieb algebras.

## Main results

* `TemperleyLiebB.TL.presentation_isSpherical`, `TemperleyLiebB.TL.presentation_isPlanar`.
-/

universe u

namespace TemperleyLiebB

open PlanarAlgebraB PlanarAlgebraB.WordCalc Sum

namespace TL

variable (K : Type u) [CommRing K] (δ : K)

/-- The value of a flat tangle in the Temperley–Lieb algebra with loop value `δ`: the diagram
that is left when the circles of the tangle are removed, times `δ` to the number of its
circles. -/
noncomputable def flatValue (k : ℕ) : TangleB NoLabel false k k →* TL K δ k where
  toFun T := δ ^ (lin.removeCircles T).2 • basis K δ k (lin.removeCircles T).1
  map_one' := by
    show δ ^ 0 • basis K δ k (Diagram.id k) = 1
    rw [pow_zero, one_smul, basis_id]
  map_mul' S T := by
    show δ ^ (lin.removeCircles (S.comp T)).2 • basis K δ k (lin.removeCircles (S.comp T)).1 = _
    rw [lin.removeCircles_comp, smul_mul_smul_comm, basis_mul_basis, smul_smul]
    congr 1
    ring

variable {K δ}

/-- The value of a flat tangle with a string added on its right. -/
theorem flatValue_addStrand (k : ℕ) (T : TangleB NoLabel false k k) :
    flatValue K δ (k + 1) T.addStrand = inclusion K δ k (flatValue K δ k T) := by
  show δ ^ (lin.removeCircles T.addStrand).2 • basis K δ (k + 1) (lin.removeCircles T.addStrand).1 =
    addStrandHom K δ k (δ ^ (lin.removeCircles T).2 • basis K δ k (lin.removeCircles T).1)
  rw [removeCircles_addStrand, map_smul, addStrandHom_apply, addStrand_basis]

/-- The value of a flat tangle put into an annular tangle is linear in the value of the flat
tangle. -/
theorem exists_linearMap_flatValue_act {j k : ℕ} (A : AnnularTangle NoLabel j k) :
    ∃ F : TL K δ j →ₗ[K] TL K δ k, ∀ T : TangleB NoLabel false j j,
      flatValue K δ k (A.act T) = F (flatValue K δ j T) := by
  choose S hS using exists_removeCircles_eq (n := j)
  refine ⟨(basis K δ j).constr K fun D => flatValue K δ k (A.act (S D)), fun T => ?_⟩
  have h := removeCircles_act A (T := T) (T' := S (lin.removeCircles T).1)
    (m := (lin.removeCircles T).2) (by rw [hS, Nat.zero_add])
  show δ ^ (lin.removeCircles (A.act T)).2 • basis K δ k (lin.removeCircles (A.act T)).1 =
    (basis K δ j).constr K (fun D => flatValue K δ k (A.act (S D)))
      (δ ^ (lin.removeCircles T).2 • basis K δ j (lin.removeCircles T).1)
  rw [map_smul, Module.Basis.constr_basis, h, pow_add, mul_comm, mul_smul]
  rfl

/-- Every element of the Temperley–Lieb algebra is a combination of values of flat tangles. -/
theorem lift_flatValue_surjective (k : ℕ) :
    Function.Surjective (MonoidAlgebra.lift K (TL K δ k) (TangleB NoLabel false k k)
      (flatValue K δ k)) := by
  intro x
  induction x using induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | basis D =>
    obtain ⟨T, hT⟩ := exists_removeCircles_eq D
    refine ⟨MonoidAlgebra.of K _ T, ?_⟩
    rw [MonoidAlgebra.lift_of]
    show δ ^ (lin.removeCircles T).2 • basis K δ k (lin.removeCircles T).1 = _
    rw [hT, pow_zero, one_smul]
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | smul r x hx =>
    obtain ⟨x, rfl⟩ := hx
    exact ⟨r • x, map_smul _ _ _⟩

/-- The standard inclusion of the Temperley–Lieb algebras is injective. -/
theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion K δ n) := by
  have hinj : Function.Injective fun D : Diagram n n => D.tensor (Diagram.id 1) := by
    intro D D' h
    refine Subtype.ext (funext fun w => ?_)
    have h2 := congrFun (congrArg Subtype.val h) (tensorEquiv n n 1 1 (inl w))
    exact Sum.inl_injective ((tensorEquiv n n 1 1).injective
      ((tensorPartner_apply D.1 (idPartner 1) (inl w)).symm.trans
        (h2.trans (tensorPartner_apply D'.1 (idPartner 1) (inl w)))))
  have key : ∀ x : Diagram n n →₀ K, tensorLin x (Finsupp.single (Diagram.id 1) (1 : K)) =
      Finsupp.mapDomain (fun D : Diagram n n => D.tensor (Diagram.id 1)) x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, Finsupp.mapDomain_add]
    | single D r => rw [tensorLin_single_single, mul_one, Finsupp.mapDomain_single]
  exact fun x y h => Finsupp.mapDomain_injective hinj ((key x).symm.trans (Eq.trans h (key y)))

variable (K δ) in
/-- The Temperley–Lieb algebras with loop value `δ`, with their standard inclusions, presented as
a general planar algebra without labels: a flat tangle presents the diagram that is left when its
circles are removed, times `δ` to the number of the circles. -/
noncomputable def presentation :
    Presentation K NoLabel (fun k => TL K δ k) (fun k => inclusion K δ k) where
  toFun k := MonoidAlgebra.lift K (TL K δ k) (TangleB NoLabel false k k) (flatValue K δ k)
  surjective := lift_flatValue_surjective
  incl_injective := inclusion_injective
  map_addStrand k T := by
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, flatValue_addStrand]
  annular j k A x hx := by
    obtain ⟨Φ, hΦ⟩ := Presentation.exists_of_monoidHom (flatValue K δ) lift_flatValue_surjective
      inclusion_injective flatValue_addStrand fun _ _ => exists_linearMap_flatValue_act
    have e : ∀ i, MonoidAlgebra.lift K (TL K δ i) (TangleB NoLabel false i i) (flatValue K δ i) =
        Φ.toFun i :=
      fun i => MonoidAlgebra.algHom_ext
        (fun T => (MonoidAlgebra.lift_of _ T).trans (hΦ i T).symm) (Subsingleton.elim _ _)
    rw [e] at hx ⊢
    exact Φ.annular j k A x hx

/-- The image of a flat tangle in the Temperley–Lieb algebra. -/
theorem presentation_toFun_of (k : ℕ) (T : TangleB NoLabel false k k) :
    (presentation K δ).toFun k (MonoidAlgebra.of K _ T) =
      δ ^ (lin.removeCircles T).2 • basis K δ k (lin.removeCircles T).1 :=
  MonoidAlgebra.lift_of _ _

/-- The scalars embed into the Temperley–Lieb algebras. -/
theorem algebraMap_injective (n : ℕ) : Function.Injective (algebraMap K (TL K δ n)) := by
  intro c d h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  have h1 := congrArg (eps K δ n) h
  rwa [map_smul, map_smul, eps_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1

/-- The partition function of a closed network with `m` circles, two to the power `m` being its
evaluation with two colours, is the power `m` of the loop value. -/
theorem presentation_partitionFunction {s : Bool} {T : TangleB NoLabel s 0 0} {m : ℕ}
    (h : ∀ α β, Tensor.eval noBox T α β = 2 ^ m) :
    (presentation K δ).partitionFunction s (MonoidAlgebra.of K _ T) = δ ^ m := by
  cases s with
  | false =>
    have e : lin.removeCircles T = (Diagram.id 0, m) := removeCircles_eq_id (by
      refine (Tensor.matrix_zero_points (Tensor.eval noBox T)).trans ?_
      refine (congrArg _ (h _ _)).trans (Algebra.algebraMap_eq_smul_one _))
    refine Presentation.partitionFunction_false_eq _ (algebraMap_injective 0) _ _ ?_
    rw [presentation_toFun_of, e, basis_id, Algebra.algebraMap_eq_smul_one]
  | true =>
    have e : lin.removeCircles T.addStrandLeft = (Diagram.id 1, m) := removeCircles_eq_id (by
      rw [Tensor.eval_addStrandLeft, addStrandLeftMat_eq_smul_one]
      exact congrArg (· • _) (h _ _))
    refine Presentation.partitionFunction_true_eq _ (algebraMap_injective 1) _ _ ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply,
      presentation_toFun_of, e, basis_id, Algebra.algebraMap_eq_smul_one]

variable (K δ) in
/-- Both closed loops, with unshaded and with shaded outer region, have the value `δ`. -/
theorem presentation_partitionFunction_loop (s : Bool) :
    (presentation K δ).partitionFunction s
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB NoLabel s 1 1))) = δ := by
  refine (presentation_partitionFunction (m := 1) fun α β => ?_).trans (pow_one δ)
  rw [Tensor.eval_closeRight_one, Subsingleton.elim α β, Matrix.smul_apply, Matrix.one_apply_eq]
  rfl

variable (K δ) in
/-- **The Temperley–Lieb planar algebra is spherical.** -/
theorem presentation_isSpherical : (presentation K δ).IsSpherical := by
  intro s T
  obtain ⟨m, hm⟩ := exists_eval_eq_pow T.closeRight
  have hm' : ∀ α β, Tensor.eval noBox T.closeLeft α β = 2 ^ m := by
    intro α β
    have h := Tensor.Z_closeRight_eq_Z_closeLeft noBox s T
    rw [Tensor.Z_of, Tensor.Z_of] at h
    exact (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)).trans
      (h.symm.trans (hm _ _))
  rw [presentation_partitionFunction hm, presentation_partitionFunction hm']

/-- **The Temperley–Lieb algebras with a loop value that is not zero are a planar algebra.** -/
theorem presentation_isPlanar {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0) :
    (presentation K δ).IsPlanar := by
  have hcard : ∀ n, Module.finrank K (TL K δ n) = catalan n := fun n =>
    (Module.finrank_eq_card_basis (basis K δ n)).trans (card_diagram_self n)
  have h1 : Module.finrank K (TL K δ 1) = 1 := (hcard 1).trans catalan_one
  refine ⟨(hcard 0).trans catalan_zero, ?_, ?_, ?_⟩
  · have : Nontrivial (TL K δ 1) := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    have e : (presentation K δ).straight 1 1 = ⊥ :=
      eq_bot_iff.2 (le_top.trans (Subalgebra.bot_eq_top_of_finrank_eq_one h1).ge)
    rw [e]
    exact Subalgebra.finrank_bot
  · rw [presentation_toFun_of]
    exact smul_ne_zero (pow_ne_zero _ hδ) (Module.Basis.ne_zero _ _)
  · rw [presentation_toFun_of]
    exact smul_ne_zero (pow_ne_zero _ hδ) (Module.Basis.ne_zero _ _)

end TL

end TemperleyLiebB
