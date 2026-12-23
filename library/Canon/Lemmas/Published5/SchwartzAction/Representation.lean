import Canon.Lemmas.Published5.EntireOrbit
import Canon.Lemmas.Published5.SchwartzAction.Core
import Canon.Lemmas.Published5.SchwartzAction.DoubleAction
import Canon.Published5.StarRepresentation

/-!
# The modular double on domains that flips and mapping classes preserve

The operators of flips carry the entire vectors of the representations of all triangulations to one
Hilbert space, and the modular double acts on the span of their images.  The operators of flips and
the transports of the generators by mapping classes preserve these subspaces.  They intertwine the
actions on every such family of subspaces, because they do so on the entire vectors, which are
dense.

## Main definitions

* `Published5.SchwartzAction.IsInvariantDomain`: the actions of the modular double on subspaces that
  the operators of flips and the transports preserve.

## Main results

* `Published5.SchwartzAction.IsInvariantDomain.apply_flip`,
  `Published5.SchwartzAction.IsInvariantDomain.exists_apply_transport`: these operators intertwine
  the actions.
* `Published5.SchwartzAction.IsInvariantDomain.exists_isStarRepresentation`: the closure.
* `Published5.SchwartzAction.exists_isInvariantDomain`: existence.
-/

open Complex FareySet FareySet.IdealTriangulation FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped InnerProductSpace LaurentPolynomial TensorProduct

noncomputable section

namespace Published5.SchwartzAction

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}
  {a : ∀ T, QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
    Module.End ℂ (entireVectors (W T))}

/-- In the image of the entire vectors under the operators of flips conjugate functions have adjoint
operators. -/
theorem inner_flipChain (hħ : 0 < ħ)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (ha : ∀ T, IsDoubleAction ħ T (W T) (a T)) {w w' : List (ι ⊕ Equiv.Perm ι)}
    {T T₁ T₂ : NondegenerateTriangulation G p cusp ι} {Z : V T₁ →L[ℂ] V T} {Z' : V T₂ →L[ℂ] V T}
    (h : IsFlipChainOperator hW w T T₁ Z) (h' : IsFlipChainOperator hW w' T T₂ Z')
    (c : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι)
    (x : entireVectors (W T₁)) (y : entireVectors (W T₂)) :
    ⟪Z (a T₁ c x), Z' y⟫_ℂ = ⟪Z x, Z' (a T₂ (star c) y)⟫_ℂ := by
  obtain ⟨v, Y, hY⟩ := h.exists_symm hħ.ne'
  obtain ⟨U, hU⟩ := hY.exists_linearIsometryEquiv hħ
  obtain ⟨z, hz⟩ := (IsFlipChainOperator.refl (hW := hW) T₁).exists_eq_smul hħ hin (hY.comp h)
  have key : ∀ u v, ⟪Z u, Z' v⟫_ℂ = ⟪(z : ℂ) • u, (Y ∘L Z') v⟫_ℂ := fun u v => by
    rw [← U.inner_map_map, ← hU, ← hU]
    congr 1
    exact DFunLike.congr_fun hz u
  rw [key, key, inner_smul_left, inner_smul_left, (ha T₁).inner_eq hħ (hY.comp h') (ha T₂)]

/-- A transport of the generators by a mapping class carries the actions of the modular double on
the entire vectors to each other. -/
theorem exists_mem_entireVectors (ha : ∀ T, IsDoubleAction ħ T (W T) (a T))
    {T T' : NondegenerateTriangulation G p cusp ι} {K : V T ≃ₗᵢ[ℂ] V T'}
    (hK : ∀ v x, K (W T v x) = W T' v (K x))
    {ψ : QuantumFunctions G p cusp ι →+* QuantumFunctions G p cusp ι}
    (hψ : ∀ A m, (basis _ _).repr (inverseChart T' (ψ A)) m =
      (basis _ _).repr (inverseChart T A) m) (x : entireVectors (W T)) :
    ∃ hx : K x ∈ entireVectors (W T'), ∀ c,
      (a T' (Algebra.TensorProduct.map ψ.toIntAlgHom ψ.toIntAlgHom c) ⟨K x, hx⟩ : V T') =
        K (a T c x) := by
  have horb : ∀ x : entireVectors (W T),
      IsEntireOrbit (W T') (K x) fun v => K (extendedOrbit (W T) x v) := fun x =>
    ⟨(K.toContinuousLinearEquiv : V T →L[ℂ] V T').contDiff.comp
      (isEntireOrbit_extendedOrbit (W T) x).contDiff, fun v => by
      rw [(isEntireOrbit_extendedOrbit (W T) x).apply_real, hK]⟩
  have hext : ∀ x : entireVectors (W T), extendedOrbit (W T') ⟨K x, _, horb x⟩ =
      fun v => K (extendedOrbit (W T) x v) := fun x =>
    (IsEntireOrbit.eq_extendedOrbit (x := (⟨K x, _, horb x⟩ : entireVectors (W T'))) (horb x))
  have hval : ∀ (χ : ℤ[T;T⁻¹] →+* ℂ) F A,
      torusValue χ (fun v => K (F v)) (inverseChart T' (ψ A)) =
        K (torusValue χ F (inverseChart T A)) := fun χ F A =>
    torusValue_comp (K.toContinuousLinearEquiv : V T →L[ℂ] V T') F (Finsupp.ext (hψ A))
  have hmem : ∀ x : entireVectors (W T), K x ∈ entireVectors (W T') := fun x => ⟨_, horb x⟩
  have h1 : ∀ A (x : entireVectors (W T)),
      a T' (ψ A ⊗ₜ 1) ⟨K x, hmem x⟩ = ⟨K (a T (A ⊗ₜ 1) x), hmem _⟩ := fun A x =>
    Subtype.ext (Eq.trans (by rw [(ha T').apply_left, hext, hval])
      (congrArg K ((ha T).apply_left A x)).symm)
  have h2 : ∀ A (x : entireVectors (W T)),
      a T' (1 ⊗ₜ ψ A) ⟨K x, hmem x⟩ = ⟨K (a T (1 ⊗ₜ A) x), hmem _⟩ := fun A x =>
    Subtype.ext (Eq.trans (by rw [(ha T').apply_right, hext, hval])
      (congrArg K ((ha T).apply_right A x)).symm)
  refine ⟨hmem x, fun c => ?_⟩
  induction c using TensorProduct.induction_on generalizing x with
  | zero => simp
  | tmul A B =>
    have e1 : Algebra.TensorProduct.map ψ.toIntAlgHom ψ.toIntAlgHom (A ⊗ₜ[ℤ] B) =
      (ψ A ⊗ₜ 1) * (1 ⊗ₜ ψ B) := by simp
    have e2 : A ⊗ₜ[ℤ] B = (A ⊗ₜ 1) * (1 ⊗ₜ B) := by simp
    rw [e1, e2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h2, h1]
  | add c d hc hd =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
      Submodule.coe_add, map_add, hc, hd]

variable (hW a) in
/-- The modular double acts on the subspaces `D T` of the Hilbert spaces `V T` so that conjugate
elements have formally adjoint operators.  The entire vectors belong to these subspaces and have the
given action `a`, and the operators of flips and the transports of the generators by mapping classes
preserve the subspaces. -/
structure IsInvariantDomain (D : ∀ T, Submodule ℂ (V T))
    (ρ : ∀ T, QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
      Module.End ℂ (D T)) : Prop where
  isStar (T) : IsStar (ρ T)
  apply_entire (T) (x : entireVectors (W T)) :
    ∃ hx : (x : V T) ∈ D T, ∀ c, (ρ T c ⟨x, hx⟩ : V T) = a T c x
  flip {w T T' R} (hR : IsFlipChainOperator hW w T T' R) : ∀ z ∈ D T', R z ∈ D T
  transport {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    {Φ : orderNormalizer G C} (h : T'.1 = (T.1.map Φ).reindex σ) {J : V T ≃ₗᵢ[ℂ] V T'}
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) :
    ∀ z ∈ D T, J z ∈ D T'

namespace IsInvariantDomain

variable {D D' : ∀ T, Submodule ℂ (V T)}
  {ρ : ∀ T, QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+* Module.End ℂ (D T)}
  {ρ' : ∀ T, QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+* Module.End ℂ (D' T)}

/-- Two actions agree where both are defined. -/
theorem apply_eq (h : IsInvariantDomain hW a D ρ) (h' : IsInvariantDomain hW a D' ρ') {T}
    (x : D T) (hx : (x : V T) ∈ D' T) (c) : (ρ' T c ⟨x, hx⟩ : V T) = ρ T c x :=
  (h.isStar T).apply_eq (h'.isStar T) (f := id) (fun _ => rfl) (u := id)
    (U := LinearIsometryEquiv.refl ℂ (V T)) (fun _ => rfl) (hW T).dense_entireVectors
    (fun y hy => by
      obtain ⟨h1, e1⟩ := h.apply_entire T ⟨y, hy⟩
      obtain ⟨h2, e2⟩ := h'.apply_entire T ⟨y, hy⟩
      exact ⟨h1, h2, fun c => (e2 c).trans (e1 c).symm⟩) x hx c

variable (h : IsInvariantDomain hW a D ρ) (hħ : 0 < ħ)
  (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
  (ha : ∀ T, IsDoubleAction ħ T (W T) (a T))
include h hħ hin ha

/-- The operators of flips intertwine the actions. -/
theorem apply_flip {w T T' R} (hR : IsFlipChainOperator hW w T T' R) (z : D T') (c) :
    (ρ T c ⟨R z, h.flip hR z z.2⟩ : V T) = R (ρ T' c z) := by
  obtain ⟨U, hU⟩ := hR.exists_linearIsometryEquiv hħ
  refine (h.isStar T').apply_eq (h.isStar T) (f := id) (fun _ => rfl) hU
    (hW T').dense_entireVectors (fun y hy => ?_) z _ c
  obtain ⟨hyD, e⟩ := h.apply_entire T' ⟨y, hy⟩
  refine ⟨hyD, h.flip hR y hyD, fun c => (hW T).dense_entireVectors.eq_of_inner_left ℂ
    fun x hx => ?_⟩
  obtain ⟨hxD, e'⟩ := h.apply_entire T ⟨x, hx⟩
  rw [e]
  exact ((h.isStar T c _ ⟨x, hxD⟩).trans (congrArg _ (e' _))).trans
    (inner_flipChain hħ hin ha hR (.refl T) c ⟨y, hy⟩ ⟨x, hx⟩).symm

/-- The transports of the generators by a mapping class carry the operators of functions to those of
their images. -/
theorem exists_apply_transport {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    {Φ : orderNormalizer G C} (hT' : T'.1 = (T.1.map Φ).reindex σ) {J : V T ≃ₗᵢ[ℂ] V T'}
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) :
    ∃ f : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →
        QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι, Function.Surjective f ∧
      (∀ (z : D T) c, (ρ T' (f c) ⟨J z, h.transport hT' hJ z z.2⟩ : V T') = J (ρ T c z)) ∧
      ∀ Ψ, IsMappingClassAction formalParameter Φ Ψ → ∀ A A' B B' : QuantumFunctions G p cusp ι,
        A'.1 = Ψ A.1 → B'.1 = Ψ B.1 → A' ⊗ₜ B' = f (A ⊗ₜ B) := by
  obtain ⟨K, hK⟩ := IsHeisenbergRepresentation.exists_transports hħ.ne' hW hT' hJ
  obtain ⟨ψ, hψ, hψs, hψr, hψu⟩ := exists_functionAction (p := p) (cusp := cusp) (ι := ι) Φ
  obtain ⟨w, Z, hZ, hZJ⟩ := (IsFlipChainOperator.refl T).exists_comp_eq hT' hJ hK
  refine ⟨Algebra.TensorProduct.map ψ.toIntAlgHom ψ.toIntAlgHom, TensorProduct.map_surjective hψ hψ,
    fun z c => (h.isStar T).apply_eq (h.isStar T') (fun c => ?_) (U := J) (fun _ => rfl)
      (hW T).dense_entireVectors (fun y hy => ?_) z _ c, fun Ψ hΨ A A' B B' hA hB => ?_⟩
  · induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul A B => simp [hψs]
    | add c d hc hd => rw [star_add, map_add, map_add, star_add, hc, hd]
  · obtain ⟨hyD, e⟩ := h.apply_entire T ⟨y, hy⟩
    obtain ⟨hKy, e'⟩ := exists_mem_entireVectors ha (hK T) (hψr T) ⟨y, hy⟩
    obtain ⟨hKyD, e''⟩ := h.apply_entire _ ⟨K T y, hKy⟩
    have hy' : (⟨J y, h.transport hT' hJ y hyD⟩ : D T') = ⟨Z (K T y), h.flip hZ _ hKyD⟩ :=
      Subtype.ext (hZJ y).symm
    refine ⟨hyD, h.transport hT' hJ y hyD, fun c => ?_⟩
    rw [hy', h.apply_flip hħ hin ha hZ ⟨K T y, hKyD⟩, e'', e', hZJ, e]
    rfl
  · rw [hψu T hΨ A A' hA, hψu T hΨ B B' hB]
    rfl

/-- The closures of the operators have an invariant common domain. -/
theorem exists_isStarRepresentation : ∃ D' ρ', IsInvariantDomain hW a D' ρ' ∧
    (∀ T, IsStarRepresentation (D' T) (ρ' T)) ∧ D ≤ D' := by
  have hd : ∀ T, Dense (D T : Set (V T)) := fun T =>
    (hW T).dense_entireVectors.mono fun x hx => (h.apply_entire T ⟨x, hx⟩).1
  choose D' ρ' hρ using fun T => exists_isClosure (hd T) (h.isStar T)
  have hρD : ∀ T (x : D T) c, (ρ' T c ⟨x, (hρ T).le x.2⟩ : V T) = ρ T c x := fun T x c =>
    (hρ T).apply_coe (hd T) (h.isStar T) c x
  refine ⟨D', ρ', ⟨fun T => (hρ T).isStar (h.isStar T), fun T x => ?_,
    fun {w T T' R} hR z hz => ?_, fun {T T' σ Φ} hT' {J} hJ z hz => ?_⟩,
    fun T => ⟨(hd T).mono (hρ T).le, (hρ T).isStar (h.isStar T), (hρ T).iInf_domain_le⟩,
    fun T => (hρ T).le⟩
  · obtain ⟨hx, e⟩ := h.apply_entire T x
    exact ⟨(hρ T).le hx, fun c => (hρD T ⟨x, hx⟩ c).trans (e c)⟩
  · exact ((hρ T').map (hρ T) (hd T) (h.isStar T) R Function.surjective_id (fun c y =>
      ⟨_, (hρD T ⟨R y, h.flip hR y y.2⟩ c).trans (h.apply_flip hħ hin ha hR y c)⟩) ⟨z, hz⟩).1
  · obtain ⟨f, hf, hfJ, -⟩ := h.exists_apply_transport hħ hin ha hT' hJ
    exact ((hρ T).map (hρ T') (hd T') (h.isStar T') (J.toContinuousLinearEquiv : V T →L[ℂ] V T') hf
      (fun c y => ⟨_, (hρD T' ⟨J y, h.transport hT' hJ y y.2⟩ (f c)).trans (hfJ y c)⟩) ⟨z, hz⟩).1

end IsInvariantDomain

/-- The triangulations with an operator of flips to a given one. -/
abbrev FlipChain (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)) (T : NondegenerateTriangulation G p cusp ι) :=
  Σ T' : NondegenerateTriangulation G p cusp ι,
    {Z : V T' →L[ℂ] V T // ∃ w, IsFlipChainOperator hW w T T' Z}

/-- The modular double acts on the span of the images of the entire vectors under flips, and the
operators of flips and the transports of the generators preserve these subspaces. -/
theorem exists_isInvariantDomain (hħ : 0 < ħ)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (ha : ∀ T, IsDoubleAction ħ T (W T) (a T)) : ∃ D ρ, IsInvariantDomain hW a D ρ := by
  let R : ∀ T (i : FlipChain hW T), entireVectors (W i.1) →ₗ[ℂ] V T := fun T i =>
    (i.2.1 : V i.1 →ₗ[ℂ] V T) ∘ₗ (entireVectors (W i.1)).subtype
  choose D ρ hρ hR hD using fun T => exists_of_family (fun i => a i.1) (R T)
    (fun i j c x y => inner_flipChain hħ hin ha i.2.2.choose_spec j.2.2.choose_spec c x y)
  refine ⟨D, ρ, hρ, fun T => hR T ⟨T, .id ℂ _, _, .refl T⟩, fun {w T T' Z} hZ =>
    hD T' ((D T).comap (Z : V T' →ₗ[ℂ] V T)) fun i x =>
      (hR T ⟨i.1, Z ∘L i.2.1, _, hZ.comp i.2.2.choose_spec⟩ x).1, fun {T T' σ Φ} hT' {J} hJ => ?_⟩
  obtain ⟨K, hK⟩ := IsHeisenbergRepresentation.exists_transports hħ.ne' hW hT' hJ
  obtain ⟨ψ, -, -, hψ, -⟩ := exists_functionAction (p := p) (cusp := cusp) (ι := ι) Φ
  refine hD T ((D T').comap J.toLinearEquiv.toLinearMap) fun i x => ?_
  obtain ⟨w, Q, hQ, hQJ⟩ := i.2.2.choose_spec.exists_comp_eq hT' hJ hK
  obtain ⟨hx, -⟩ := exists_mem_entireVectors ha (hK i.1) (hψ i.1) x
  change J (i.2.1 x) ∈ D T'
  exact hQJ x ▸ (hR T' ⟨_, Q, w, hQ⟩ ⟨K i.1 x, hx⟩).1

end Published5.SchwartzAction
