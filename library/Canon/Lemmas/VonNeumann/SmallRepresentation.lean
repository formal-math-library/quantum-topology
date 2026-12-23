/-
A separable Gelfand–Naimark–Segal construction for a family of operators.
-/
import Canon.Lemmas.VonNeumann.ActionGNS
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# A representation on a Hilbert space in the lowest universe

A family of linear maps on a vector space with a positive semidefinite sesquilinear form, each
bounded for the form and with an adjoint in the family, is represented by bounded operators on
the Hilbert space completion of the space.  When the space has countable dimension modulo the
kernel of the form, the completion is separable and may be replaced by a Hilbert space in the
lowest universe.

## Main results

* `exists_linearIsometryEquiv_lp_of_dense_span_range`: a Hilbert space in which the span of a
  sequence is dense is a space of square summable families on a set of natural numbers.
* `exists_small_rep_of_action`: the representation, with the dense linear map from the space
  that intertwines the family.
-/

open scoped InnerProductSpace

universe u w

open InnerProductSpace in
/-- A Hilbert space in which the span of a sequence of vectors is dense is isometrically
isomorphic to the space of square summable families of complex numbers on a set of natural
numbers: the Gram–Schmidt process turns the sequence into an orthonormal family, indexed by the
places at which it does not vanish, whose span is the span of the sequence. -/
theorem exists_linearIsometryEquiv_lp_of_dense_span_range {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (g : ℕ → E)
    (hg : (Submodule.span ℂ (Set.range g)).topologicalClosure = ⊤) :
    ∃ s : Set ℕ, Nonempty (E ≃ₗᵢ[ℂ] lp (fun _ : s => ℂ) 2) := by
  have hv : Orthonormal ℂ fun n : {n | gramSchmidtNormed ℂ g n ≠ 0} => gramSchmidtNormed ℂ g n :=
    gramSchmidtNormed_orthonormal' g
  have hrange : (Set.range fun n : {n | gramSchmidtNormed ℂ g n ≠ 0} => gramSchmidtNormed ℂ g n)
      = Set.range (gramSchmidtNormed ℂ g) \ {0} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n, rfl⟩, n.2⟩
    · rintro ⟨⟨n, rfl⟩, hn⟩
      exact ⟨⟨n, hn⟩, rfl⟩
  have hspan : Submodule.span ℂ
      (Set.range fun n : {n | gramSchmidtNormed ℂ g n ≠ 0} => gramSchmidtNormed ℂ g n) =
        Submodule.span ℂ (Set.range g) := by
    rw [hrange, Submodule.span_sdiff_singleton_zero, span_gramSchmidtNormed_range,
      span_gramSchmidt]
  exact ⟨{n | gramSchmidtNormed ℂ g n ≠ 0}, ⟨(HilbertBasis.mk hv (by rw [hspan, hg])).repr⟩⟩

/-- A family `act i` of linear maps on a space `V` with a positive semidefinite form `c`, each
bounded for the form and with `⟪act i u, v⟫ = ⟪u, act (adj i) v⟫`, is represented on a Hilbert
space `K` in the lowest universe, provided `V` has countable dimension modulo the kernel of the
form: `V` maps linearly into `K` with dense range, isometrically for `c`, the maps `act i`
become bounded operators `π i`, and the adjoint of `π i` is `π (adj i)`. -/
theorem exists_small_rep_of_action {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : PreInnerProductSpace.Core ℂ V) {ι : Type w} (act : ι → V →ₗ[ℂ] V) (adj : ι → ι)
    (hadj : ∀ i u v, c.inner (act i u) v = c.inner u (act (adj i) v))
    (hbound : ∀ i, ∃ r : ℝ, ∀ v, (c.inner (act i v) (act i v)).re ≤ r * (c.inner v v).re)
    (hsep : ∃ f : ℕ → V, ∀ v, ∃ u ∈ Submodule.span ℂ (Set.range f),
      c.inner (v - u) (v - u) = 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (vec : V →ₗ[ℂ] K) (π : ι → K →L[ℂ] K),
      DenseRange vec ∧ (∀ u v, ⟪vec u, vec v⟫_ℂ = c.inner u v) ∧
        (∀ i v, π i (vec v) = vec (act i v)) ∧ ∀ i, star (π i) = π (adj i) := by
  let : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c
  have hnorm : ∀ v : V, ‖v‖ = Real.sqrt (c.inner v v).re := fun v => rfl
  have hb : ∀ i, ∃ r : ℝ, ∀ v : V, ‖act i v‖ ≤ r * ‖v‖ := by
    intro i
    obtain ⟨r, hr⟩ := hbound i
    refine ⟨Real.sqrt (max r 0), fun v => ?_⟩
    rw [hnorm, hnorm, ← Real.sqrt_mul (le_max_right _ _)]
    refine Real.sqrt_le_sqrt ((hr v).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (c.re_inner_nonneg v)
  -- the completion, as in the construction for a star algebra
  let K₀ := UniformSpace.Completion V
  let vec₀ : V →ₗ[ℂ] K₀ := (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := V)).toLinearMap
  let rep : ι → (K₀ →L[ℂ] K₀) := fun i => ((act i).mkContinuousOfExistsBound (hb i)).completion
  have hdense : DenseRange vec₀ := UniformSpace.Completion.denseRange_coe
  have hinner : ∀ u v : V, ⟪vec₀ u, vec₀ v⟫_ℂ = c.inner u v := fun u v =>
    UniformSpace.Completion.inner_coe u v
  have hrep : ∀ i v, rep i (vec₀ v) = vec₀ (act i v) := fun i v =>
    ContinuousLinearMap.completion_apply_coe _ _
  have hsym : ∀ i (ξ η : K₀), ⟪rep i ξ, η⟫_ℂ = ⟪ξ, rep (adj i) η⟫_ℂ := by
    intro i ξ η
    refine hdense.induction_on₂ (p := fun ξ η => ⟪rep i ξ, η⟫_ℂ = ⟪ξ, rep (adj i) η⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun u v => ?_) ξ η
    rw [hrep, hrep, hinner, hinner, hadj]
  -- the span of a sequence is dense in the completion
  obtain ⟨f, hf⟩ := hsep
  have hspan : (Submodule.span ℂ (Set.range fun n => vec₀ (f n))).topologicalClosure = ⊤ := by
    have h1 : Set.range vec₀ ⊆ (Submodule.span ℂ (Set.range fun n => vec₀ (f n)) : Set K₀) := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨u, hu, huv⟩ := hf v
      have h2 : vec₀ v = vec₀ u := by
        have h3 : ⟪vec₀ (v - u), vec₀ (v - u)⟫_ℂ = 0 := by rw [hinner, huv]
        have h4 : vec₀ (v - u) = 0 := inner_self_eq_zero.1 h3
        rw [map_sub] at h4
        exact sub_eq_zero.1 h4
      have h5 : Submodule.span ℂ (Set.range fun n => vec₀ (f n)) =
          (Submodule.span ℂ (Set.range f)).map vec₀ := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [h2, h5]
      exact Submodule.mem_map_of_mem hu
    rw [eq_top_iff]
    intro x _
    exact closure_mono h1 (hdense x)
  -- transport to square summable families on a set of natural numbers
  obtain ⟨s, ⟨U⟩⟩ := exists_linearIsometryEquiv_lp_of_dense_span_range _ hspan
  refine ⟨lp (fun _ : s => ℂ) 2, inferInstance, inferInstance, inferInstance,
    U.toLinearEquiv.toLinearMap ∘ₗ vec₀,
    fun i => (U : K₀ →L[ℂ] lp (fun _ : s => ℂ) 2).comp
      ((rep i).comp (U.symm : lp (fun _ : s => ℂ) 2 →L[ℂ] K₀)), ?_, ?_, ?_, ?_⟩
  · exact U.surjective.denseRange.comp hdense U.continuous
  · intro u v
    exact (U.inner_map_map _ _).trans (hinner u v)
  · intro i v
    change U (rep i (U.symm (U (vec₀ v)))) = U (vec₀ (act i v))
    rw [U.symm_apply_apply, hrep]
  · intro i
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪U (rep (adj i) (U.symm x)), y⟫_ℂ = ⟪x, U (rep i (U.symm y))⟫_ℂ
    calc ⟪U (rep (adj i) (U.symm x)), y⟫_ℂ = ⟪rep (adj i) (U.symm x), U.symm y⟫_ℂ := by
          rw [← U.inner_map_map, U.apply_symm_apply]
      _ = ⟪U.symm x, rep i (U.symm y)⟫_ℂ := by
          rw [← inner_conj_symm, ← hsym, inner_conj_symm]
      _ = ⟪x, U (rep i (U.symm y))⟫_ℂ := by
          rw [← U.inner_map_map, U.apply_symm_apply]
