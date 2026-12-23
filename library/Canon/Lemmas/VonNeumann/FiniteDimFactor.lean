import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.Comparison
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Finite-dimensional factors are full matrix algebras

Let `M` be a von Neumann algebra on a complex Hilbert space `H` whose centre consists of the
scalar operators, and suppose that `M` is finite-dimensional as a complex vector space. Then `M`
is `*`-isomorphic to the algebra of all operators on a finite-dimensional Hilbert space `K`
(`VonNeumannAlgebra.exists_starAlgEquiv_of_finiteDimensional`).

## Proof

Take a nonzero subspace `K` of `H` of least dimension among the finite-dimensional subspaces that
`M` maps into themselves (`exists_minimal_invariant`), and restrict the operators of `M` to `K`
(`restrictHom`).

* The restriction is injective: the closed span of the vectors `y v`, with `y` in the commutant
  of `M` and `v` in `K`, is invariant under `M` and its commutant, so its projection is central,
  hence the identity; an operator of `M` that vanishes on `K` vanishes on this span.
* The restriction is onto: an operator on `K` that commutes with the restrictions has an
  eigenspace, which is invariant, hence all of `K`; so the commutant of the image is the scalars,
  and the double commutant theorem in finite dimension shows that the image is everything.
-/

universe u

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The restriction of the operators of a von Neumann algebra `M` to a complete subspace `K`
that they map into itself, as a homomorphism of `*`-algebras into the operators on `K`. -/
noncomputable def restrictHom (M : VonNeumannAlgebra H) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ x ∈ M, ∀ v ∈ K, x v ∈ K) : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun x := ((x : H →L[ℂ] H).comp K.subtypeL).codRestrict K fun v => hK x x.2 v v.2
  map_one' := by ext v; rfl
  map_mul' x y := by ext v; rfl
  map_zero' := by ext v; rfl
  map_add' x y := by ext v; rfl
  commutes' c := by ext v; rfl
  map_star' x := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    change ⟪(star (x : H →L[ℂ] H)) (v : H), (w : H)⟫_ℂ = ⟪(v : H), (x : H →L[ℂ] H) (w : H)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The operator `restrictHom M K hK x` acts on a vector of `K` as `x` does. -/
theorem restrictHom_apply (M : VonNeumannAlgebra H) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ x ∈ M, ∀ v ∈ K, x v ∈ K) (x : M.toStarSubalgebra) (v : K) :
    (restrictHom M K hK x v : H) = (x : H →L[ℂ] H) v := rfl

/-- A finite-dimensional von Neumann algebra `M` on a nonzero space has a nonzero
finite-dimensional invariant subspace `K` that contains no nonzero invariant subspace other than
itself. -/
theorem exists_minimal_invariant (M : VonNeumannAlgebra H) [FiniteDimensional ℂ M.toStarSubalgebra]
    [Nontrivial H] :
    ∃ K : Submodule ℂ H, K ≠ ⊥ ∧ FiniteDimensional ℂ K ∧ (∀ x ∈ M, ∀ v ∈ K, x v ∈ K) ∧
      ∀ K' : Submodule ℂ H, K' ≠ ⊥ → K' ≤ K → (∀ x ∈ M, ∀ v ∈ K', x v ∈ K') → K' = K := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  let ev : M.toStarSubalgebra →ₗ[ℂ] H :=
    { toFun := fun x => (x : H →L[ℂ] H) ξ
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have h0 : ∃ K : Submodule ℂ H, K ≠ ⊥ ∧ FiniteDimensional ℂ K ∧ ∀ x ∈ M, ∀ v ∈ K, x v ∈ K := by
    refine ⟨LinearMap.range ev, ?_, LinearMap.finiteDimensional_range ev, ?_⟩
    · intro h
      have hmem : ξ ∈ LinearMap.range ev := ⟨1, by simp [ev]⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hξ hmem
    · rintro x hx _ ⟨y, rfl⟩
      exact ⟨⟨x, hx⟩ * y, rfl⟩
  obtain ⟨K, ⟨hK0, hKfin, hKinv⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun K : Submodule ℂ H => K ≠ ⊥ ∧ FiniteDimensional ℂ K ∧ ∀ x ∈ M, ∀ v ∈ K, x v ∈ K)
    (fun K => Module.finrank ℂ K) h0
  refine ⟨K, hK0, hKfin, hKinv, fun K' hK'0 hle hK'inv => ?_⟩
  have hK'fin : FiniteDimensional ℂ K' := Submodule.finiteDimensional_of_le hle
  exact Submodule.eq_of_le_of_finrank_le hle
    (hmin ⟨hK'0, hK'fin, hK'inv⟩ (Submodule.finrank_mono hle))

/-- If the centre of `M` is the scalars, the restriction of `M` to a nonzero invariant subspace
is injective. -/
theorem restrictHom_injective (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H))
    (K : Submodule ℂ H) [CompleteSpace K] (hK0 : K ≠ ⊥) (hK : ∀ x ∈ M, ∀ v ∈ K, x v ∈ K) :
    Function.Injective (restrictHom M K hK) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxK : ∀ v ∈ K, (x : H →L[ℂ] H) v = 0 := fun v hv =>
    congrArg (fun T : K →L[ℂ] K => ((T ⟨v, hv⟩ : K) : H)) hx
  set S : Submodule ℂ H := Submodule.span ℂ {η | ∃ y ∈ M.commutant, ∃ v ∈ K, η = y v} with hS
  have hS' : ∀ y ∈ M.commutant, ∀ η ∈ S, y η ∈ S := by
    intro y hy η hη
    induction hη using Submodule.span_induction with
    | mem η h =>
      obtain ⟨y', hy', v, hv, rfl⟩ := h
      exact Submodule.subset_span ⟨y * y', mul_mem hy hy', v, hv, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hcomm : ∀ z ∈ M, ∀ y ∈ M.commutant, ∀ v : H, z (y v) = y (z v) := by
    intro z hz y hy v
    have h := mem_commutant_iff.mp hy z hz
    exact congrArg (fun T : H →L[ℂ] H => T v) h
  have hSM : ∀ z ∈ M, ∀ η ∈ S, z η ∈ S := by
    intro z hz η hη
    induction hη using Submodule.span_induction with
    | mem η h =>
      obtain ⟨y, hy, v, hv, rfl⟩ := h
      rw [hcomm z hz y hy v]
      exact Submodule.subset_span ⟨y, hy, z v, hK z hz v hv, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hPM : S.topologicalClosure.starProjection ∈ M := closureProj_mem S M hS'
  have hPM' : S.topologicalClosure.starProjection ∈ M.commutant :=
    closureProj_mem S M.commutant (by rw [commutant_commutant]; exact hSM)
  obtain ⟨c, hc⟩ := hM _ hPM hPM'
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hvS : v ∈ S := Submodule.subset_span ⟨1, one_mem _, v, hvK, rfl⟩
  have hPv := closureProj_apply_of_mem S hvS
  rw [hc, smul_apply, one_apply_eq_self] at hPv
  have hc1 : c = 1 := by
    by_contra hne
    have h : (c - 1) • v = 0 := by rw [sub_smul, one_smul, hPv, sub_self]
    rcases smul_eq_zero.mp h with h | h
    · exact hne (sub_eq_zero.mp h)
    · exact hv0 h
  have hxS : ∀ η ∈ S, (x : H →L[ℂ] H) η = 0 := by
    intro η hη
    induction hη using Submodule.span_induction with
    | mem η h =>
      obtain ⟨y, hy, v, hv, rfl⟩ := h
      rw [hcomm _ x.2 y hy v, hxK v hv, map_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have hxP := mul_closureProj_eq_zero S hxS
  rw [hc, hc1, one_smul, mul_one] at hxP
  exact Subtype.ext hxP

/-- A subspace of the operators on a finite-dimensional normed space contains every operator
that it approximates arbitrarily well on the vectors of a basis. -/
theorem mem_of_forall_exists_norm_apply_sub_lt {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] [FiniteDimensional ℂ K] (A : Submodule ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ K)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, ∀ i, ‖T (b i) - a (b i)‖ < ε) : T ∈ A := by
  let Φ : (K →L[ℂ] K) →ₗ[ℂ] (Fin n → K) :=
    { toFun := fun S i => S (b i)
      map_add' := fun S S' => rfl
      map_smul' := fun c S => rfl }
  have hclosed : IsClosed ((A.map Φ : Submodule ℂ (Fin n → K)) : Set (Fin n → K)) :=
    Submodule.closed_of_finiteDimensional _
  have hmem : Φ T ∈ closure ((A.map Φ : Submodule ℂ (Fin n → K)) : Set (Fin n → K)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha, hlt⟩ := h ε hε
    refine ⟨Φ a, ⟨a, ha, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [dist_eq_norm]
    exact hlt i
  rw [hclosed.closure_eq] at hmem
  obtain ⟨a, ha, haT⟩ := hmem
  have : a = T := by
    apply ContinuousLinearMap.coe_injective
    refine b.ext fun i => ?_
    exact congrFun haT i
  rw [← this]
  exact ha

/-- The double commutant theorem in finite dimension: a unital `*`-subalgebra of the operators
on a finite-dimensional Hilbert space equals its double commutant. -/
theorem mem_of_mem_centralizer_centralizer {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
    (A : StarSubalgebra ℂ (K →L[ℂ] K)) {T : K →L[ℂ] K}
    (hT : T ∈ Set.centralizer (Set.centralizer (A : Set (K →L[ℂ] K)))) : T ∈ A :=
  mem_of_forall_exists_norm_apply_sub_lt A.toSubalgebra.toSubmodule T (Module.finBasis ℂ K)
    fun _ hε => Bicommutant.exists_forall_norm_apply_sub_lt (Fin (Module.finrank ℂ K)) A hT
      (fun i => Module.finBasis ℂ K i) hε

/-- The restriction of `M` to a finite-dimensional invariant subspace `K` that contains no
smaller nonzero invariant subspace is onto the algebra of all operators on `K`. -/
theorem restrictHom_surjective (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [FiniteDimensional ℂ K] [CompleteSpace K] (hK0 : K ≠ ⊥) (hK : ∀ x ∈ M, ∀ v ∈ K, x v ∈ K)
    (hmin : ∀ K' : Submodule ℂ H, K' ≠ ⊥ → K' ≤ K → (∀ x ∈ M, ∀ v ∈ K', x v ∈ K') → K' = K) :
    Function.Surjective (restrictHom M K hK) := by
  have : Nontrivial K := (Submodule.nontrivial_iff_ne_bot).mpr hK0
  set ρ := restrictHom M K hK with hρ
  set A : StarSubalgebra ℂ (K →L[ℂ] K) := (⊤ : StarSubalgebra ℂ M.toStarSubalgebra).map ρ with hA
  have hρA : ∀ x, ρ x ∈ A := fun x => StarSubalgebra.mem_map.mpr ⟨x, StarSubalgebra.mem_top, rfl⟩
  -- operators commuting with the image are scalar
  have hscal : ∀ T ∈ Set.centralizer (A : Set (K →L[ℂ] K)), ∃ c : ℂ, ∀ u : K, T u = c • u := by
    intro T hT
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T : K →ₗ[ℂ] K)
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    set E := Module.End.eigenspace (T : K →ₗ[ℂ] K) μ with hE
    have hEmem : ∀ u : K, u ∈ E ↔ T u = μ • u := fun u => Module.End.mem_eigenspace_iff
    have hK' : E.map K.subtype = K := by
      refine hmin _ ?_ (Submodule.map_subtype_le K E) ?_
      · intro h
        have hmem : (w : H) ∈ E.map K.subtype := ⟨w, hw.1, rfl⟩
        rw [h, Submodule.mem_bot] at hmem
        exact hw.2 (Subtype.ext hmem)
      · rintro x hx _ ⟨u, hu, rfl⟩
        refine ⟨ρ ⟨x, hx⟩ u, ?_, rfl⟩
        have hcomm : ρ ⟨x, hx⟩ * T = T * ρ ⟨x, hx⟩ := hT _ (hρA ⟨x, hx⟩)
        have h1 : T (ρ ⟨x, hx⟩ u) = ρ ⟨x, hx⟩ (T u) :=
          (congrArg (fun S : K →L[ℂ] K => S u) hcomm).symm
        change ρ ⟨x, hx⟩ u ∈ E
        rw [hEmem, h1, (hEmem u).mp hu, map_smul]
    refine ⟨μ, fun u => ?_⟩
    have hu : (u : H) ∈ E.map K.subtype := by rw [hK']; exact u.2
    obtain ⟨u', hu', huu'⟩ := hu
    have : u' = u := Subtype.ext huu'
    subst this
    exact (hEmem u').mp hu'
  intro T
  -- every operator lies in the double commutant of the image
  have hT : T ∈ Set.centralizer (Set.centralizer (A : Set (K →L[ℂ] K))) := by
    intro m hm
    obtain ⟨c, hc⟩ := hscal m hm
    ext u
    change ((m (T u) : K) : H) = ((T (m u) : K) : H)
    rw [hc, hc, map_smul]
  obtain ⟨x, -, hx⟩ := StarSubalgebra.mem_map.mp (mem_of_mem_centralizer_centralizer A hT)
  exact ⟨x, hx⟩

/-- A von Neumann algebra on a finite-dimensional Hilbert space is finite-dimensional as a
vector space. -/
theorem finiteDimensional_toStarSubalgebra [FiniteDimensional ℂ H] (M : VonNeumannAlgebra H) :
    FiniteDimensional ℂ M.toStarSubalgebra := by
  have h : FiniteDimensional ℂ (H →L[ℂ] H) :=
    LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H) (F' := H))
  exact FiniteDimensional.of_injective M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype
    Subtype.val_injective

/-- **Finite-dimensional factors are full matrix algebras.** A von Neumann algebra on `H` that is
finite-dimensional as a vector space and whose centre is the scalars is `*`-isomorphic to the
algebra of all operators on a finite-dimensional Hilbert space. -/
theorem exists_starAlgEquiv_of_finiteDimensional (M : VonNeumannAlgebra H)
    [FiniteDimensional ℂ M.toStarSubalgebra]
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      FiniteDimensional ℂ K ∧ Nonempty (M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hB : ∀ T : H →L[ℂ] H, T = 0 := fun T =>
      ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
    have : Subsingleton (H →L[ℂ] H) := ⟨fun S T => (hB S).trans (hB T).symm⟩
    have : Subsingleton M.toStarSubalgebra :=
      ⟨fun x y => Subtype.val_injective (Subsingleton.elim _ _)⟩
    refine ⟨H, inferInstance, inferInstance, inferInstance, ?_, ⟨?_⟩⟩
    · exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] H) fun y => ⟨0, Subsingleton.elim _ _⟩
    · exact
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _
          map_star' := fun _ => Subsingleton.elim _ _
          map_smul' := fun _ _ => Subsingleton.elim _ _ }
  · obtain ⟨K, hK0, hKfin, hKinv, hmin⟩ := exists_minimal_invariant M
    have hKc : CompleteSpace K := FiniteDimensional.complete ℂ K
    exact ⟨K, inferInstance, inferInstance, hKc, hKfin,
      ⟨StarAlgEquiv.ofBijective (restrictHom M K hKinv)
        ⟨restrictHom_injective M hM K hK0 hKinv, restrictHom_surjective M K hK0 hKinv hmin⟩⟩⟩

end VonNeumannAlgebra
