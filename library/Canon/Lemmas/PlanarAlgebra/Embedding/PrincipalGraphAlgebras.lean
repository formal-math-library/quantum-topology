/-
The algebras of a subfactor planar algebra and their Jones projection ideals.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary
import Canon.Lemmas.PlanarAlgebra.Embedding.VertexFacts
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The algebras of the levels of a subfactor planar algebra

Every `P (+, n)` of a subfactor planar algebra embeds as a unital star algebra into matrices, the
Jones projection ideals are two-sided and do not separate equivalent projections, equivalence of
projections is an equivalence relation, and finite depth says that some ideal of boxes through
fewer strings is everything.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar SubfactorCalculus
open scoped Matrix

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)

include h in
/-- Each `P (+, n)` is a finite-dimensional C*-algebra. -/
theorem exists_matrix_embedding (n : ℕ) :
    ∃ (m : ℕ) (π : P (false, n) →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ),
      Function.Injective π ∧ π (O.unit false n) = 1 ∧
        (∀ x y, π (O.mul x y) = π x * π y) ∧ ∀ x, π (O.star x) = (π x)ᴴ := by
  obtain ⟨m, π, hinj, hone, hmul, hstar⟩ :=
    (EndBox.isPosTrace (K := subfactorCalculus h) n).exists_matrix_representation
  refine ⟨m, π ∘ₗ (boxEquiv h n).toLinearMap, hinj.comp (boxEquiv h n).injective, ?_,
    fun x y => ?_, fun x => ?_⟩
  · simp [boxEquiv_unit, hone]
  · simp [boxEquiv_mul, hmul]
  · simp [boxEquiv_star, hstar]

include h in
/-- Each `P (+, n)` is isomorphic to a finite-dimensional C*-algebra. -/
theorem exists_cstarAlgebra_equiv (n : ℕ) :
    ∃ (A : Type) (_ : CStarAlgebra A) (e : P (false, n) ≃ₗ[ℂ] A),
      Module.Finite ℂ A ∧ e (O.unit false n) = 1 ∧ (∀ x y, e (O.mul x y) = e x * e y) ∧
        ∀ x, e (O.star x) = star (e x) := by
  obtain ⟨m, π, hinj, hone, hmul, hstar⟩ := exists_matrix_embedding h n
  have : FiniteDimensional ℂ (P (false, n)) := h.finiteDimensional _
  let E := EuclideanSpace ℂ (Fin m)
  let T : P (false, n) →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun x => Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (π x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by simp only [map_smul, RingHom.id_apply] }
  have hT : ∀ x, T x = Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (π x) := fun _ => rfl
  have h1 : T (O.unit false n) = 1 := by rw [hT, hone, map_one]
  have hm : ∀ x y, T (O.mul x y) = T x * T y := fun x y => by simp only [hT, hmul, map_mul]
  have hs : ∀ x, T (O.star x) = star (T x) := fun x => by
    rw [hT, hstar, hT, ← Matrix.star_eq_conjTranspose, map_star]
  let S : StarSubalgebra ℂ (E →L[ℂ] E) :=
    { carrier := Set.range T
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, hm x y⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, map_add T x y⟩
      one_mem' := ⟨_, h1⟩
      zero_mem' := ⟨0, map_zero T⟩
      algebraMap_mem' := fun c => ⟨c • O.unit false n, by
        rw [map_smul, h1, Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, hs x⟩ }
  have hc : IsClosed (S : Set (E →L[ℂ] E)) :=
    (LinearMap.range T).closed_of_finiteDimensional
  have hTi : Function.Injective T :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).injective.comp hinj
  let e : P (false, n) ≃ₗ[ℂ] S :=
    LinearEquiv.ofBijective
      { toFun := fun x => (⟨T x, x, rfl⟩ : S)
        map_add' := fun x y => Subtype.ext (map_add T x y)
        map_smul' := fun c x => Subtype.ext (map_smul T c x) }
      ⟨fun x y hxy => hTi (congrArg Subtype.val hxy),
        fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  exact ⟨S, StarSubalgebra.cstarAlgebra S, e, Module.Finite.equiv e, Subtype.ext h1,
    fun x y => Subtype.ext (hm x y), fun x => Subtype.ext (hs x)⟩

/-- An element is in the ideal exactly when its box factors through fewer strings. -/
theorem mem_basicIdeal_iff_val {n : ℕ} (x : P (false, n)) :
    x ∈ O.basicIdeal n ↔ EndBox.val (boxEquiv h n x) ∈ (subfactorCalculus h).through n :=
  mem_basicIdeal_iff h x

include h in
/-- The ideal of the Jones projection is two-sided. -/
theorem mul_mem_basicIdeal {n : ℕ} {x y : P (false, n)} (hx : x ∈ O.basicIdeal n) :
    O.mul y x ∈ O.basicIdeal n ∧ O.mul x y ∈ O.basicIdeal n := by
  simp only [mem_basicIdeal_iff_val h, boxEquiv_mul] at hx ⊢
  exact ⟨EndBox.mul_mem_through (Or.inr hx), EndBox.mul_mem_through (Or.inl hx)⟩

include h in
/-- Equivalence is an equivalence relation on minimal projections outside the ideal. -/
theorem equivalence_mvNEquiv (n : ℕ) : Equivalence fun p q : {p : P (false, n) //
    O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} => O.MvNEquiv p.1 q.1 := by
  refine ⟨fun p => ?_, fun {p q} hpq => ?_, fun {p q r} hpq hqr => ?_⟩
  · rw [mvNEquiv_iff h]
    exact ProjEquiv.refl ((isMinimalProjection_iff h _).1 p.2.1).1
  · rw [mvNEquiv_iff h] at hpq ⊢
    exact hpq.symm
  · rw [mvNEquiv_iff h] at hpq hqr ⊢
    exact hpq.trans ((isMinimalProjection_iff h _).1 p.2.1).1.isIdempotentElem
      ((isMinimalProjection_iff h _).1 r.2.1).1.isIdempotentElem hqr

include h in
/-- The representative of a class is equivalent to each of its members. -/
theorem mvNEquiv_rep {n : ℕ} (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) :
    O.MvNEquiv p (Operations.GraphVertex.rep (O.vertexMk p hp)) := by
  have hq := Quot.out_eq (O.vertexMk p hp).2
  exact (equivalence_mvNEquiv h n).eqvGen_iff.1 (Quot.eqvGen_exact hq.symm)

include h in
/-- The trace of a minimal projection is the weight of its vertex. -/
theorem rightTrace_eq_vertexDim {n : ℕ} (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) :
    O.rightTrace p = (O.vertexDim (O.vertexMk p hp) : ℂ) := by
  have hτ := EndBox.isPosTrace (K := subfactorCalculus h) n
  obtain ⟨r, -, hr⟩ := hτ.exists_map_eq_nonneg ((isMinimalProjection_iff h p).1 hp.1).1
  have e : O.rightTrace (Operations.GraphVertex.rep (O.vertexMk p hp)) = (r : ℂ) := by
    rw [← hr, hτ.map_projEquiv ((mvNEquiv_iff h _ _).1 (mvNEquiv_rep h p hp))]
    exact trace_eq_closure h _
  rw [Operations.vertexDim, e, trace_eq_closure h p, hr, Complex.ofReal_re]

/-- Finite depth, read in the calculus: from some level on every box factors through fewer
strings. -/
theorem exists_through_eq_gr (hfd : O.HasFiniteDepth) :
    ∃ k, (subfactorCalculus h).through k = (subfactorCalculus h).gr false (k + k) := by
  obtain ⟨k, hk⟩ := hfd
  refine ⟨k + 1, (subfactorCalculus h).through_eq_gr_of_idn_mem ?_⟩
  rw [← towerSingle_unit h, ← mem_basicIdeal_iff h, hk]
  trivial

end PlanarEmbedding

end
