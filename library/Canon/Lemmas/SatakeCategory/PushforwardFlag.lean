/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.AdaptedCover
import Canon.Lemmas.ClassicalLanglands.DModule.TransferImmersion
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ChartedSubscheme

/-!
# Coordinates adapted to a flag of immersions

For an immersion `f : Z → X` and a closed immersion `g : X → W` of smooth schemes, every point of
`Z` has a chart of `W` with coordinates some of which cut out `X` and some more `Z`; those left
over by `X` are coordinates on `X`, some of which cut out `Z` there.

## Main results

* `ClassicalLanglands.exists_flag_chart`
* `ClassicalLanglands.exists_coordinateSystem_flag`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {Z X W : Over (Spec (CommRingCat.of k))}

/-- Functions pulled back along a composite are pulled back in two steps. -/
theorem preimageSections_comp (f : Z ⟶ X) (g : X ⟶ W) (U : W.left.Opens) (a : Γ(W.left, U)) :
    preimageSections (f ≫ g) U a = preimageSections f (g.left ⁻¹ᵁ U) (preimageSections g U a) := by
  rw [preimageSections_apply, preimageSections_apply, preimageSections_apply]
  rfl

variable [Smooth Z.hom] [Smooth X.hom] [Smooth W.hom] (f : Z ⟶ X) (g : X ⟶ W)
  [IsClosedImmersion g.left]

/-- Near a point of the smaller subscheme there are coordinates adapted to it some of whose
equations cut out the larger one. -/
theorem exists_flag_chart [IsImmersion (f ≫ g).left] {O : W.left.Opens} (z : Z.left)
    (hz : g.left (f.left z) ∈ O) :
    ∃ (U : W.left.Opens) (_ : IsAffineOpen U) (r d : ℕ)
      (c : CoordinateSystem k Γ(W.left, U) (Fin r ⊕ Fin d)) (J : Set (Fin d)),
      g.left (f.left z) ∈ U ∧ U ≤ O ∧ U ≤ (f ≫ g).left.coborderRange ∧
      RingHom.ker (preimageSections (f ≫ g) U) = c.subspaceIdeal ∧
      RingHom.ker (preimageSections g U) = Ideal.span ((fun j => c.coord (.inr j)) '' J) := by
  classical
  let h := f ≫ g
  let x := g.left (f.left z)
  have hclosed : ∀ U : W.left.Opens, U ≤ g.left.coborderRange := fun U y _ =>
    (coborder_eq_univ_iff.2 g.left.isClosedEmbedding.isClosed_range).ge (Set.mem_univ y)
  obtain ⟨U₁, hU₁, hxU₁, hU₁O, hbot | ⟨-, -, r₁, d₁, c₁, hker₁⟩⟩ :=
    exists_adapted_affineOpen g (hclosed (O ⊓ h.left.coborderRange))
      (⟨hz, subset_coborder ⟨z, rfl⟩⟩ : x ∈ O ⊓ h.left.coborderRange)
  · exact absurd (show f.left z ∈ g.left ⁻¹ᵁ U₁ from hxU₁) (hbot ▸ id)
  have hb : U₁ ≤ h.left.coborderRange := hU₁O.trans inf_le_right
  have hV := isAffineOpen_preimage_of_le_coborderRange h hU₁ hb
  let π := preimageSections h U₁
  let I := RingHom.ker π
  have hπ : Function.Surjective π := surjective_preimageSections h hU₁ hb
  have := smooth_sections (X := W) hU₁
  have := smooth_sections (X := Z) hV
  have : Algebra.Smooth k (Γ(W.left, U₁) ⧸ I) :=
    Algebra.Smooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective hπ).symm
  let q := (hU₁.primeIdealOf ⟨x, hxU₁⟩).asIdeal
  have hxq : ∀ a, x ∈ W.left.basicOpen a ↔ a ∉ q := fun a => by
    rw [← fromSpec_mem_basicOpen_iff hU₁, hU₁.fromSpec_primeIdealOf]
  have hq : I ≤ q := fun a ha => by
    by_contra hna
    have hz' : z ∈ h.left ⁻¹ᵁ W.left.basicOpen a := (hxq a).2 hna
    rw [Scheme.preimage_basicOpen, show h.left.app U₁ a = 0 from
      (preimageSections_apply h U₁ a).symm.trans (RingHom.mem_ker.1 ha),
      Scheme.basicOpen_zero] at hz'
    exact hz'
  let f₀ : Fin d₁ → Γ(W.left, U₁) := fun s => c₁.coord (.inr s)
  have hf₀ : ∀ s, f₀ s ∈ I := fun s => by
    exact RingHom.mem_ker.2 ((preimageSections_comp f g U₁ (f₀ s)).trans ((congrArg _
      (RingHom.mem_ker.1 (hker₁.ge (Ideal.subset_span ⟨s, rfl⟩)))).trans (map_zero _)))
  let c₂ := c₁.reindex finSumFinEquiv
  have hli : LinearIndependent q.ResidueField fun s => c₂.gradient q (f₀ s) := by
    have hg : (fun s => c₂.gradient q (f₀ s)) =
        (Pi.basisFun q.ResidueField (Fin (r₁ + d₁))) ∘ Fin.natAdd r₁ := funext fun s => by
      funext i
      have : f₀ s = c₂.coord (Fin.natAdd r₁ s) := by simp [f₀, c₂]
      rw [this]
      simp [CoordinateSystem.gradient, Pi.single_apply, apply_ite]
    rw [hg]
    exact (Pi.basisFun q.ResidueField _).linearIndependent.comp _ (Fin.natAdd_injective _ _)
  obtain ⟨g₀, r, d, hh, hg₀, -, -, hJ, H⟩ := c₂.exists_adapted_extending q I f₀ hf₀ hli
    fun v hv hspan => c₂.map_le_span_of_gradient_mem q hq v hv hspan
  let U := W.left.basicOpen g₀
  let := restrictionAlgebra W (W.left.basicOpen_le g₀)
  have := isScalarTower_restriction W (W.left.basicOpen_le g₀)
  have : IsLocalization.Away g₀ Γ(W.left, U) := hU₁.isLocalization_basicOpen g₀
  obtain ⟨c, hc, hcI⟩ := H Γ(W.left, U)
  refine ⟨U, hU₁.basicOpen g₀, r, d, c, {j | ∃ s, hh (.inr j) = f₀ s}, (hxq g₀).2 hg₀,
    (W.left.basicOpen_le g₀).trans (hU₁O.trans inf_le_left),
    (W.left.basicOpen_le g₀).trans hb, ?_, ?_⟩
  · exact (ker_preimageSections_basicOpen h hU₁ hb g₀).trans hcI.symm
  rw [ker_preimageSections_basicOpen g hU₁ (hclosed U₁) g₀, hker₁, CoordinateSystem.subspaceIdeal,
    Ideal.map_span]
  refine congrArg Ideal.span (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := hJ s
    exact ⟨j, ⟨s, hj⟩, (hc _).trans (congrArg _ hj)⟩
  · rintro ⟨j, ⟨s, hs⟩, rfl⟩
    exact ⟨f₀ s, ⟨s, rfl⟩, ((hc _).trans (congrArg _ hs)).symm⟩

omit [IsClosedImmersion g.left] [Smooth Z.hom] [Smooth X.hom] [Smooth W.hom] in
/-- Coordinates of `W` whose last ones cut out `X` give coordinates on `X`, the images of the
first, with the derivations they induce. -/
theorem exists_coordinateSystem_coord_deriv {U : W.left.Opens} {r d : ℕ}
    (c : CoordinateSystem k Γ(W.left, U) (Fin r ⊕ Fin d))
    (hπ : Function.Surjective (preimageSections g U))
    (hker : RingHom.ker (preimageSections g U) = c.subspaceIdeal) :
    ∃ c' : CoordinateSystem k Γ(X.left, g.left ⁻¹ᵁ U) (Fin r),
      (∀ i, c'.coord i = preimageSections g U (c.coord (.inl i))) ∧
      ∀ i a, c'.deriv i (preimageSections g U a) =
        preimageSections g U (c.deriv (.inl i) a) := by
  classical
  obtain ⟨c', hc'⟩ := exists_coordinateSystem_deriv g c hπ hker
  refine ⟨⟨fun i => preimageSections g U (c.coord (.inl i)), c'.basis, fun i => ?_⟩,
    fun i => rfl, hc'⟩
  refine c'.basis.repr.injective (Finsupp.ext fun l => ?_)
  rw [Module.Basis.repr_self, ← CoordinateSystem.deriv_apply, hc', c.deriv_coord,
    Finsupp.single_apply, apply_ite (preimageSections g U), map_one, map_zero]
  simp [eq_comm]

omit [Smooth Z.hom] [Smooth X.hom] [Smooth W.hom] in
/-- **Coordinates adapted to a flag.** Coordinates adapted to `Z` some of whose equations cut out
`X` reindex to coordinates adapted to `X`, and the first of these restrict to coordinates of `X`
adapted to `Z`, in such a way that a direction along `Z` stays one. -/
theorem exists_coordinateSystem_flag [IsImmersion (f ≫ g).left] {U : W.left.Opens}
    (hU : IsAffineOpen U) {r d : ℕ} (c : CoordinateSystem k Γ(W.left, U) (Fin r ⊕ Fin d))
    (J : Set (Fin d)) (hker : RingHom.ker (preimageSections (f ≫ g) U) = c.subspaceIdeal)
    (hJ : RingHom.ker (preimageSections g U) = Ideal.span ((fun j => c.coord (.inr j)) '' J)) :
    ∃ (r₁ d₁ r₂ d₂ : ℕ) (c₁ : CoordinateSystem k Γ(W.left, U) (Fin r₁ ⊕ Fin d₁))
      (cX : CoordinateSystem k Γ(X.left, g.left ⁻¹ᵁ U) (Fin r₁))
      (c₂ : CoordinateSystem k Γ(X.left, g.left ⁻¹ᵁ U) (Fin r₂ ⊕ Fin d₂)),
      RingHom.ker (preimageSections g U) = c₁.subspaceIdeal ∧
      (∀ i a, cX.deriv i (preimageSections g U a) =
        preimageSections g U (c₁.deriv (.inl i) a)) ∧
      RingHom.ker (preimageSections f (g.left ⁻¹ᵁ U)) = c₂.subspaceIdeal ∧
      ∀ i, ∃ i₁ i₂, c₁.deriv (.inl i₁) = c.deriv (.inl i) ∧
        ∀ a, c₂.deriv (.inl i₂) a = cX.deriv i₁ a := by
  classical
  have hclosed : U ≤ g.left.coborderRange := fun y _ =>
    (coborder_eq_univ_iff.2 g.left.isClosedEmbedding.isClosed_range).ge (Set.mem_univ y)
  have hπ := surjective_preimageSections g hU hclosed
  let S : Set (Fin (r + d)) := Fin.natAdd r '' J
  obtain ⟨r₁, d₁, ε, hε⟩ := exists_sum_equiv S
  let c' := c.reindex finSumFinEquiv
  let c₁ := c'.reindex ε.symm
  have hker₁ : RingHom.ker (preimageSections g U) = c₁.subspaceIdeal := by
    rw [hJ, CoordinateSystem.subspaceIdeal]
    refine congrArg Ideal.span (Set.ext fun a => ⟨?_, ?_⟩)
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨l, hl⟩ := (hε (Fin.natAdd r j)).1 ⟨j, hj, rfl⟩
      exact ⟨l, by simp [c₁, c', hl]⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨j, hj, hjl⟩ := (hε (ε (.inr l))).2 ⟨l, rfl⟩
      exact ⟨j, hj, by simp [c₁, c', ← hjl]⟩
  obtain ⟨cX, hcX, hdX⟩ := exists_coordinateSystem_coord_deriv g c₁ hπ hker₁
  let S₂ : Set (Fin r₁) := {i | ε (.inl i) ∈ Set.range (Fin.natAdd r)}
  obtain ⟨r₂, d₂, η, hη⟩ := exists_sum_equiv S₂
  refine ⟨r₁, d₁, r₂, d₂, c₁, cX, cX.reindex η.symm, hker₁, hdX, ?_, fun i => ?_⟩
  · refine le_antisymm (fun b hb => ?_) (Ideal.span_le.2 ?_)
    · obtain ⟨a, rfl⟩ := hπ b
      have ha : a ∈ RingHom.ker (preimageSections (f ≫ g) U) :=
        RingHom.mem_ker.2 ((preimageSections_comp f g U a).trans (RingHom.mem_ker.1 hb))
      rw [hker] at ha
      refine Ideal.mem_comap.1 ((Ideal.map_le_iff_le_comap (f := preimageSections g U)).1 ?_ ha)
      rw [CoordinateSystem.subspaceIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := ε.surjective (Fin.natAdd r j)
      rcases y with i | l
      · obtain ⟨l, hl⟩ := (hη i).1 ⟨j, hy.symm⟩
        refine Ideal.subset_span ⟨l, ?_⟩
        simp [hl, hcX, c₁, c', hy]
      · have h0 : preimageSections g U (c₁.coord (.inr l)) = 0 :=
          RingHom.mem_ker.1 (hker₁.ge (Ideal.subset_span ⟨l, rfl⟩))
        simp only [c₁, c', CoordinateSystem.reindex_coord, Equiv.symm_symm, hy,
          finSumFinEquiv_symm_apply_natAdd] at h0
        exact SetLike.mem_coe.2 (h0 ▸ zero_mem _)
    · rintro _ ⟨l, rfl⟩
      obtain ⟨j, hj⟩ := (hη (η (.inr l))).2 ⟨l, rfl⟩
      refine RingHom.mem_ker.2 ?_
      simp only [CoordinateSystem.reindex_coord, Equiv.symm_symm, hcX, c₁, c', ← hj,
        finSumFinEquiv_symm_apply_natAdd, ← preimageSections_comp]
      exact RingHom.mem_ker.1 (hker.ge (Ideal.subset_span ⟨j, rfl⟩))
  · obtain ⟨y, hy⟩ := ε.surjective (Fin.castAdd d i)
    have hne : Fin.castAdd d i ∉ Set.range (Fin.natAdd r) := fun ⟨j, hj⟩ => by
      have := congrArg Fin.val hj
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rcases y with i₁ | l
    · obtain ⟨y₂, hy₂⟩ := η.surjective i₁
      rcases y₂ with i₂ | l
      · refine ⟨i₁, i₂, ?_, fun a => ?_⟩
        · simp [c₁, c', CoordinateSystem.deriv_reindex, hy]
        · simp [CoordinateSystem.deriv_reindex, hy₂]
      · exact absurd ((hη i₁).2 ⟨l, hy₂⟩) fun h => hne (hy ▸ h)
    · obtain ⟨j, -, hj⟩ := (hε (ε (.inr l))).2 ⟨l, rfl⟩
      exact absurd ⟨j, hj.trans hy⟩ hne

end ClassicalLanglands

end
