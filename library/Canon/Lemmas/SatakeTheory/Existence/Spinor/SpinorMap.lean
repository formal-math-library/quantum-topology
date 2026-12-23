import Canon.Lemmas.SatakeTheory.Existence.Spinor.SelfAdjointDet
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorPush

/-!
# Images of spinors that move lattices

Along a change of parameters with a semilinear map of the quadratic modules that is the change of
base on both lattices up to one unit, the image of a spinor that moves the first lattice to the
second does the same with the lattices over the new parameters.

## Main results

* `SatakeTheory.isLatticeImage_range`: the images of lattices span the new ones up to vectors
  orthogonal to given ones.
* `SatakeTheory.isLatticeImage_of_isParamChange`: so it is for both lattices along a change of
  parameters.
* `SatakeTheory.exists_spinor_map`
-/

noncomputable section

universe u

open scoped TensorProduct
open CliffordAlgebra QuadraticMap LanglandsTheory LanglandsSpectral LanglandsStatement
  LanglandsStatement.RankedDet

namespace SatakeTheory

variable {R R' A A' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [CommRing A] [Algebra R A]
  [CommRing A'] [Algebra R' A'] {N₀ N₁ N₀' N₁' V V' : Type u} [AddCommGroup N₀] [Module A N₀]
  [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀']
  [IsScalarTower R' A' N₀'] [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁']
  [IsScalarTower R' A' N₁'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R' V']
  {φ : A →+* A'} {f₀ : N₀ →ₛₗ[algebraMap R R'] N₀'} {f₁ : N₁ →ₛₗ[algebraMap R R'] N₁'} {J : Ideal A}
  {J' : Ideal A'} {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A' (N₀' × N₁')}

/-- For a change of base that is an extension of scalars modulo a power, everything is a
combination of values over the new scalars, up to what the image of a submodule containing the
multiples by the power generates. -/
theorem exists_sub_mem_span_image
    (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' A' (algebraMap R R' r)) {e : ℕ}
    (θ : R' ⊗[R] (A ⧸ J ^ e) →+ A' ⧸ J.map φ ^ e) (hθ : Function.Bijective θ)
    (hθe : ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) =
      Ideal.Quotient.mk _ (algebraMap R' A' b * φ s))
    (hf : φ.IsBaseChangeMap f₀.toAddMonoidHom) {L : Submodule A N₀}
    (hL : J ^ e • (⊤ : Submodule A N₀) ≤ L) (z : N₀') :
    ∃ y ∈ Submodule.span R' (Set.range f₀), z - y ∈ Submodule.span A' (f₀ '' (L : Set N₀)) := by
  obtain ⟨g, Λ, hg, hΛ, hΛg⟩ := exists_quotientMap hφ θ hθ hθe f₀ hf hL rfl
  let π := (Submodule.span A' (f₀ '' (L : Set N₀))).mkQ.restrictScalars R'
  have h : Submodule.span R' (Set.range g) ≤ (Submodule.span R' (Set.range f₀)).map π := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨f₀ v, Submodule.subset_span ⟨v, rfl⟩, (hg v).symm⟩
  obtain ⟨y, hy, e⟩ := h ((span_range_of_bijective Λ hΛ hΛg).ge (Submodule.mem_top (x := π z)))
  exact ⟨y, hy, (Submodule.Quotient.eq _).1 e.symm⟩

omit [Algebra R A] [CommRing A] [Module A N₀] [IsScalarTower R A N₀] in
/-- **The image of a lattice spans the new one up to vectors orthogonal to given ones**, if this
holds for the change of base and submodules of the new lattice. -/
theorem isLatticeImage_range {Q' : QuadraticForm R' V'} {j : N₀ →ₗ[R] V} {j' : N₀' →ₗ[R'] V'}
    {g : V →ₛₗ[algebraMap R R'] V'} {a : A'ˣ} (h : ∀ x, g (j x) = j' ((a : A') • f₀ x))
    (hF : ∀ F : Finset V', ∃ K : Submodule A' N₀', (∀ x ∈ K, ∀ v ∈ F, polar Q' (j' x) v = 0) ∧
      ∀ z, ∃ y ∈ Submodule.span R' (Set.range f₀), z - y ∈ K) :
    IsLatticeImage Q' g (LinearMap.range j) (LinearMap.range j') where
  map_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (h x).symm⟩
  exists_add F := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨K, hK, hx⟩ := hF F
    obtain ⟨y, hy, hxy⟩ := hx ((↑a⁻¹ : A') • x)
    have hy' : Submodule.span R' (Set.range f₀) ≤
        (Submodule.span R' (g '' LinearMap.range j)).comap
          (j' ∘ₗ Algebra.lsmul R' R' N₀' (a : A')) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨j v, ⟨v, rfl⟩, h v⟩
    have hxy' : x - (a : A') • y ∈ K := by
      have := K.smul_mem (a : A') hxy
      rwa [smul_sub, smul_smul, Units.mul_inv, one_smul] at this
    refine ⟨_, hy' hy, _, ⟨_, rfl⟩, ?_, hK _ hxy'⟩
    exact (map_sub j' x _).symm ▸ (add_sub_cancel _ _).symm

/-- Along a change of parameters some stage has an image in both lattices that is orthogonal to
given vectors. -/
theorem exists_stage_orthogonal {Q : QuadraticForm R V} {Q' : QuadraticForm R' V'}
    {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {j₀' : N₀' →ₗ[R'] V'} {j₁' : N₁' →ₗ[R'] V'}
    (H : IsPolarised Q j₀ j₁ J Γ) (H' : IsPolarised Q' j₀' j₁' J' Γ')
    (hst : ∀ (s : Stage R J Γ) (t : Stage R' J' Γ'), ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧
      imageStage (A' := A') f₀ f₁ u.1.1 ≤ t.1.1) (F : Finset V') :
    ∃ u : Stage R J Γ, ∀ p ∈ imageStage (A' := A') f₀ f₁ u.1.1,
      j₀' p.1 = j₁' p.2 ∧ ∀ v ∈ F, polar Q' (j₀' p.1) v = 0 := by
  obtain ⟨s⟩ := H.nonempty
  obtain ⟨s'⟩ := H'.nonempty
  obtain ⟨t, -, e, f, hef, hFf, ht⟩ := H'.exists_system s' F
  obtain ⟨u, -, hu⟩ := hst s t
  refine ⟨u, fun p hp => ⟨(H'.mem_iff p).1 (t.2.1 (hu hp)), fun v hv => ?_⟩⟩
  exact polar_eq_zero_of_mem_deepPart H'.isLagrangian.isotropic
    ⟨⟨_, rfl⟩, (ht _).1 ⟨p, hu hp, rfl⟩⟩ (hFf v hv)

/-- **Both lattices over the new parameters are spanned by the images of the old ones** up to
vectors orthogonal to given ones. -/
theorem isLatticeImage_of_isParamChange (h : IsParamChange φ f₀ f₁ J J' Γ Γ')
    {Q : QuadraticForm R V} {Q' : QuadraticForm R' V'} {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V}
    {j₀' : N₀' →ₗ[R'] V'} {j₁' : N₁' →ₗ[R'] V'} (H : IsPolarised Q j₀ j₁ J Γ)
    (H' : IsPolarised Q' j₀' j₁' J' Γ')
    (hst : ∀ (s : Stage R J Γ) (t : Stage R' J' Γ'), ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧
      imageStage (A' := A') f₀ f₁ u.1.1 ≤ t.1.1) {g : V →ₛₗ[algebraMap R R'] V'} {a : A'ˣ}
    (h₀ : ∀ x, g (j₀ x) = j₀' ((a : A') • f₀ x)) (h₁ : ∀ x, g (j₁ x) = j₁' ((a : A') • f₁ x)) :
    IsLatticeImage Q' g (LinearMap.range j₀) (LinearMap.range j₀') ∧
      IsLatticeImage Q' g (LinearMap.range j₁) (LinearMap.range j₁') := by
  constructor
  · refine isLatticeImage_range h₀ fun F => ?_
    obtain ⟨u, hu⟩ := exists_stage_orthogonal H H' hst F
    obtain ⟨-, -, -, m, hm, -⟩ := u.2
    obtain ⟨θ, hθ, hθe⟩ := h.exists_quotient_change m
    refine ⟨_, ?_, exists_sub_mem_span_image h.map_algebraMap θ hθ hθe h.isBaseChangeMap₀ hm⟩
    rw [← map_fst_imageStage (f₁ := f₁)]
    rintro _ ⟨p, hp, rfl⟩
    exact (hu p hp).2
  · refine isLatticeImage_range h₁ fun F => ?_
    obtain ⟨u, hu⟩ := exists_stage_orthogonal H H' hst F
    obtain ⟨-, -, -, m, -, hm⟩ := u.2
    obtain ⟨θ, hθ, hθe⟩ := h.exists_quotient_change m
    refine ⟨_, ?_, exists_sub_mem_span_image h.map_algebraMap θ hθ hθe h.isBaseChangeMap₁ hm⟩
    rw [← map_snd_imageStage (f₀ := f₀)]
    rintro _ ⟨p, hp, rfl⟩
    exact (hu p hp).1 ▸ (hu p hp).2

/-- **The image of a spinor that moves the lattices moves their images.** -/
theorem exists_spinor_map [Invertible (2 : R)] [Invertible (2 : R')]
    (h : IsParamChange φ f₀ f₁ J J' Γ Γ') {Q : QuadraticForm R V} {Q' : QuadraticForm R' V'}
    {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {j₀' : N₀' →ₗ[R'] V'} {j₁' : N₁' →ₗ[R'] V'}
    (H : IsPolarised Q j₀ j₁ J Γ) (H' : IsPolarised Q' j₀' j₁' J' Γ')
    (hiso : ∀ x ∈ LinearMap.range j₁', Q' x = 0)
    (hst : ∀ (s : Stage R J Γ) (t : Stage R' J' Γ'), ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧
      imageStage (A' := A') f₀ f₁ u.1.1 ≤ t.1.1)
    {g : V →ₛₗ[algebraMap R R'] V'} (hg : ∀ x, Q' (g x) = algebraMap R R' (Q x)) {a : A'ˣ}
    (h₀ : ∀ x, g (j₀ x) = j₀' ((a : A') • f₀ x)) (h₁ : ∀ x, g (j₁ x) = j₁' ((a : A') • f₁ x))
    {c : (CliffordAlgebra Q)ˣ} (hc : c ∈ vectorGroup Q) {ρ : V ≃ₗ[R] V} {ν ε : Rˣ}
    (hs : IsSpinor Q ρ ν ε c)
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁) :
    ∃ c' ∈ vectorGroup Q', (c' : CliffordAlgebra Q') = cliffordMap g hg c ∧ ∃ ρ' ν' ε',
      IsSpinor Q' ρ' ν' ε' c' ∧
        (LinearMap.range j₀').map (ρ' : V' →ₗ[R'] V') = LinearMap.range j₁' := by
  classical
  obtain ⟨c', hc', hcc'⟩ := exists_mem_vectorGroup_map g hg hc
  obtain ⟨ρ', ν', ε', hs'⟩ := exists_isSpinor_of_mem_vectorGroup hc'
  refine ⟨c', hc', hcc', ρ', ν', ε', hs', ?_⟩
  obtain ⟨s'⟩ := H'.nonempty
  obtain ⟨t, -, e, f, hef, -, ht⟩ := H'.exists_system s' ∅
  have ht' (x : N₀') (hx : ∀ i, polar Q' (j₀' x) (f i) = 0) : j₀' x ∈ LinearMap.range j₁' := by
    obtain ⟨p, hp, rfl⟩ := (ht x).2 hx
    exact ⟨p.2, ((H'.mem_iff p).1 (t.2.1 hp)).symm⟩
  obtain ⟨H₀, H₁⟩ := isLatticeImage_of_isParamChange h H H' hst h₀ h₁
  refine hs.map_eq_of_cliffordMap g hg hs' hcc' hρ H₀ H₁ ⟨Finset.univ.image f, ?_⟩
    ⟨Finset.univ.image f ∪ Finset.univ.image (fun i => j₀' (e i)), fun x hx hxF => ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    exact ht' x fun i => hx _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  · have hd := H'.isLagrangian.sub_sum_mem_deepPart hef (x := x) fun d hd => by
      obtain ⟨⟨y, rfl⟩, hy⟩ := hd
      exact polar_eq_zero_of_isotropic hiso (ht' y hy) hx
    have h0 : ∀ i, polar Q' x (Sum.elim f (fun i => j₀' (e i)) i) = 0 := by
      rintro (i | i)
      · exact hxF _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))
      · exact hxF _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun i => j₀' (e i)) (Finset.mem_univ i)))
    simp only [h0, zero_smul, Finset.sum_const_zero, sub_zero] at hd
    exact hd.1

end SatakeTheory
