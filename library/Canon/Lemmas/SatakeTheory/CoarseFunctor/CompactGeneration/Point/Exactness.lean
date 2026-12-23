import Canon.Lemmas.ClassicalLanglands.SixOperations.Centre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.ClosedForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.DeltaTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.FrameCoordinates
import Canon.Lemmas.Unicity.Density
import Mathlib.Algebra.Algebra.Rat

/-!
# Exactness for D-modules with support

Let `S` be a smooth algebra with coordinates over an algebraically closed field of characteristic
zero, `L` a Lie–Rinehart algebra over `S` and `E` a flat connection along `L`, both finite
projective, and `I` an ideal of `S`.  If at each point of the closed subset of `I` some element of
`L` contracts towards the point and has negative roots on the fibre of `E`, then forms on `L` with
values in `E ⊗ K` are exact for every D-module `K` supported there.

## Main results

* `SatakeTheory.CoarseFunctor.Point.isTorsionBy_span_range`: modules supported on common zeros.
* `SatakeTheory.CoarseFunctor.Point.exact_of_isContracting`: exactness for modules with support.
-/

universe u

noncomputable section

open scoped TensorProduct

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm DerivedGeometry
  SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Point

/-- Exactness of the maps from a chain complex, in terms of groups in bijection with these maps. -/
theorem exists_eq_of_exactMapsAt {D : Type*} [Ring D] {X : ChainComplex (ModuleCat.{u} D) ℕ}
    {K : ModuleCat.{u} D} {F : ℕ → Type*} [∀ i, AddCommGroup (F i)] (d : ∀ i, F i →+ F (i + 1))
    (Θ : ∀ i, (X.X i ⟶ K) ≃+ F i) (hΘ : ∀ i f, Θ (i + 1) (X.d (i + 1) i ≫ f) = d i (Θ i f))
    (hX : ∀ i, ExactMapsAt X K i) :
    (∀ θ, d 0 θ = 0 → θ = 0) ∧ ∀ p θ, d (p + 1) θ = 0 → ∃ θ', d p θ' = θ := by
  have key (i : ℕ) (θ : F i) (hθ : d i θ = 0) :
      ∃ ψ, Θ i (X.d i ((ComplexShape.down ℕ).next i) ≫ ψ) = θ := by
    obtain ⟨φ, rfl⟩ := (Θ i).surjective θ
    have hφ (j : ℕ) : X.d j i ≫ φ = 0 := by
      by_cases hj : i + 1 = j
      · subst hj
        exact (Θ (i + 1)).injective ((hΘ i φ).trans (hθ.trans (map_zero _).symm))
      · rw [X.shape j i hj, Limits.zero_comp]
    obtain ⟨ψ, hψ⟩ := hX i φ.hom fun j => congrArg ModuleCat.Hom.hom (hφ j)
    exact ⟨ModuleCat.ofHom ψ, congrArg _ (ModuleCat.hom_ext hψ)⟩
  refine ⟨fun θ hθ => ?_, fun p θ hθ => ?_⟩
  · obtain ⟨ψ, rfl⟩ := key 0 θ hθ
    rw [X.shape 0 _ (by simp), Limits.zero_comp, map_zero]
  · obtain ⟨ψ, hψ⟩ := key (p + 1) θ hθ
    have hq : (ComplexShape.down ℕ).next (p + 1) = p := ChainComplex.next_nat_succ p
    generalize (ComplexShape.down ℕ).next (p + 1) = q at ψ hψ hq
    subst hq
    exact ⟨Θ _ ψ, (hΘ _ ψ).symm.trans hψ⟩

/-- **From closed points to forms.** If the maps from the Spencer complex to `D` are uniformly exact
at the closed points containing `I`, forms with values in the tensor product with a module whose
elements are killed by powers of `I` are exact. -/
theorem exact_of_exactAtClosedPoints {A L D E : Type u} {T : Type*} [CommRing A] [LieRing L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [Ring D] {ρ : FieldAction A L D}
    [AddCommGroup E] [Module A E] [Module.Finite A L] [Module.Projective A L] [Module.Finite A E]
    [Module.Projective A E] [LieRingModule L E] [IsFlatConnection A L E] [IsJacobsonRing A]
    [IsNoetherianRing A] (e : RightCoordinates ρ.coeff T) (hρ : PassesPowers ρ) {I : Ideal A}
    (h : ExactAtClosedPoints ρ.coeff (spencerComplex (L := L) ρ E) I) {K : Type u} [AddCommGroup K]
    [Module D K] (hK : IsTorsionBy ρ.coeff I K) :
    (∀ θ : L [⋀^Fin 0]→ₗ[A] E ⊗[A] ρ.Connection K, diff 0 θ = 0 → θ = 0) ∧
      ∀ (p : ℕ) (θ : L [⋀^Fin (p + 1)]→ₗ[A] E ⊗[A] ρ.Connection K), diff (p + 1) θ = 0 →
        ∃ θ', diff p θ' = θ := by
  obtain ⟨r, hr⟩ := exists_isZero_spencerComplex (L := L) ρ E
  have hproj (i : ℕ) : Module.Projective D ((spencerComplex (L := L) ρ E).X i) :=
    (IsProjective.iff_projective _).2
      (inferInstanceAs (Projective ((spencerComplex (L := L) ρ E).X i)))
  have hprev (i n : ℕ) : (ComplexShape.down ℕ).prev^[n] i = i + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, ChainComplex.prev, add_assoc]
  refine exists_eq_of_exactMapsAt (K := ModuleCat.of D K) diff
    (fun i => spencerForms ρ E i (ModuleCat.of D K)) (fun i f => spencerForms_d ρ i f) fun i =>
      exactMapsAt_of_isTorsionBy e (fun P n => ?_) h (r + 1) ?_ hK
  · obtain ⟨o, ho⟩ := hρ P
    exact ⟨n + o, ho I n⟩
  · rw [hprev]
    exact ModuleCat.isZero_iff_subsingleton.1 (hr _ (by omega))

/-- A module whose elements are killed by powers of each of finitely many functions is supported on
their common zeros. -/
theorem isTorsionBy_span_range {S D K κ : Type*} [CommRing S] [Ring D] {ι : S →+* D}
    [AddCommGroup K] [Module D K] [Finite κ] {h : κ → S}
    (hK : ∀ (i : κ) (x : K), ∃ j : ℕ, ι (h i ^ j) • x = 0) :
    IsTorsionBy ι (Ideal.span (Set.range h)) K := fun x => by
  let J : Ideal S :=
    { carrier := {s | ι s • x = 0}
      zero_mem' := by simp
      add_mem' := fun {s t} hs ht => by
        rw [Set.mem_ofPred_eq, map_add, add_smul, hs, ht, add_zero]
      smul_mem' := fun s t ht => by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_smul, ht, smul_zero] }
  refine Ideal.exists_pow_le_of_le_radical_of_fg (J := J) (Ideal.span_le.2 ?_)
    (Submodule.fg_span (Set.finite_range h))
  rintro _ ⟨i, rfl⟩
  exact hK i x

/-- **Exactness for D-modules with support.**  If at each point of the closed subset of `I` some
element of `L` contracts towards the point and has negative roots on the fibre of `E`, then forms
with values in the tensor product of `E` with a D-module supported there are exact. -/
theorem exact_of_isContracting {k : Type*} {S L E : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {n : ℕ} (c : CoordinateSystem k S (Fin n))
    [LieRing L] [LieAlgebra k L] [Module S L] [LieRingModule L S] [LieRinehartRing S L]
    [LieRinehartAlgebra k S L] [Module.Finite S L] [Module.Projective S L] [AddCommGroup E]
    [Module S E] [Module.Finite S E] [Module.Projective S E] [LieRingModule L E]
    [IsFlatConnection S L E] {I : Ideal S}
    (h : ∀ t : S →ₐ[k] k, I ≤ RingHom.ker t → ∃ ξ : L, IsContracting (RingHom.ker t) E ξ)
    {K : Type u} [AddCommGroup K] [Module (differentialOperators k S) K]
    (hK : IsTorsionBy (operatorAction k S L).coeff I K) :
    (∀ θ : L [⋀^Fin 0]→ₗ[S] E ⊗[S] (operatorAction k S L).Connection K, diff 0 θ = 0 → θ = 0) ∧
      ∀ (p : ℕ) (θ : L [⋀^Fin (p + 1)]→ₗ[S] E ⊗[S] (operatorAction k S L).Connection K),
        diff (p + 1) θ = 0 → ∃ θ', diff p θ' = θ := by
  have hρ : PassesPowers (operatorAction k S L) := fun Q => by
    obtain ⟨o, ho⟩ := c.differentialFrame.exists_mem_orderLT Q
    exact ⟨o + 1, fun m j a ha => Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ j))
      (coeff_mul_mem_map_pow c.differentialFrame m (o + 1) ho j a ha)⟩
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  let _ : Algebra ℚ S := ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra
  choose t ht using fun m : Ideal S => fun _ : m.IsMaximal =>
    Unicity.exists_algHom_ker_eq (k := k) m
  -- what a power of a maximal ideal kills in the module of delta functions
  have horder (m : Ideal S) (hm : m.IsMaximal) (j : ℕ) (P : differentialOperators k S)
      (hP : ∀ a ∈ m ^ j, (operatorAction k S L).coeff a * P ∈ m.map (operatorAction k S L).coeff) :
      ∃ Q ∈ c.differentialFrame.orderLT j, P - Q ∈ m.map (operatorAction k S L).coeff := by
    rw [← ht m hm] at hP ⊢
    exact exists_mem_orderLT_of_pow_mul_mem c _ hP
  -- the eigenvalue of the delta function
  have hdelta (m : Ideal S) (hm : m.IsMaximal) (ξ : L) (hξ : ∀ a : S, ⁅ξ, a⁆ ∈ m) (l : List ℤ)
      (hl : ∀ a ∈ l, 0 ≤ a) (hr : ∀ r ∈ m, applyRoots (lieHom S ξ) l r ∈ m ^ 2) :
      ∃ a : ℤ, a ≤ 0 ∧ (operatorAction k S L).field ξ - (a : differentialOperators k S) ∈
        m.map (operatorAction k S L).coeff := by
    rw [← ht m hm] at hr ⊢
    exact exists_fieldOperator_sub_mem c _ (by rwa [ht m hm]) hl hr
  have hcontr (m : Ideal S) (hm : m.IsMaximal) (hIm : I ≤ m) : ∃ ξ : L, IsContracting m E ξ := by
    rw [← ht m hm] at hIm ⊢
    exact h _ hIm
  have hX : ExactAtClosedPoints (operatorAction k S L).coeff
      (spencerComplex (L := L) (operatorAction k S L) E) I := by
    refine exactAtClosedPoints_spencerComplex hρ (fun j => ?_) fun m hm hIm => ?_
    · obtain ⟨G, hG⟩ := exists_finset_orderLT c.differentialFrame j
      refine ⟨G, fun m hm _ P hP => ?_⟩
      obtain ⟨Q, hQ, hPQ⟩ := horder m hm j P hP
      obtain ⟨a, rfl⟩ := hG Q hQ
      exact ⟨a, hPQ⟩
    · exact exists_diff_eq_delta (hρ.exists_pow m) (fun P hP => by
        obtain ⟨Q, hQ, hPQ⟩ := horder m hm 1 P (by rwa [pow_one])
        obtain ⟨s, rfl⟩ := c.differentialFrame.exists_coeff_eq_of_mem_orderLT_one hQ
        exact ⟨s, hPQ⟩) (hdelta m hm) (hcontr m hm hIm).choose_spec
  exact exact_of_exactAtClosedPoints (frameCoordinates c.differentialFrame) hρ hX hK

end SatakeTheory.CoarseFunctor.Point
