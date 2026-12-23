/-
Composites through the reduced zero locus of symplectic varieties with scaling actions.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeUnique
import Canon.Lemmas.FurtherNotions.Hamiltonian.MiddleGroups

/-!
# Composites of symplectic varieties with scaling actions

The composite through the reduced zero locus depends only on the isomorphism classes of the factors,
in the symplectic case with their scalings.  Over middle groups with normalised integrals it is the
quotient of the functions on the product that these groups fix, on which the scaling of the product
acts.

## Main results

* `Supplements.Hamiltonian.isSymplecticComposite_congr`: isomorphic factors and composites.
* `Supplements.Hamiltonian.isSymplecticComposite_underlying`: without the scalings.
* `HamiltonianAlgebra.IsSymplecticComposite.isomorphic`: composites of isomorphic pairs.
* `Supplements.Hamiltonian.isSymplecticComposite_iff_fixed`: the composite through the functions
  that the middle groups fix.
-/

noncomputable section

open TensorProduct RightComodule HamiltonianAlgebra FurtherNotions.Hamiltonian

namespace Supplements.Hamiltonian

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {symplectic : Prop}
  {X X' : HamiltonianAlgebra (Sum.elim a b) symplectic}
  {Y Y' : HamiltonianAlgebra (Sum.elim b c) symplectic}
  {Z Z' : HamiltonianAlgebra (Sum.elim a c) symplectic}

/-- A composite of symplectic varieties is a quotient of the functions on the product that are
invariant modulo the ideal of the zero locus, with the scaling of the product. -/
theorem isSymplecticComposite_iff : IsSymplecticComposite X Y Z ↔
    ∃ π : invariantsModulo X.underlying Y.underlying
        (momentIdeal X.underlying Y.underlying).radical →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X.underlying Y.underlying) Z.underlying
        (momentIdeal X.underlying Y.underlying).radical
        (invariantsModulo X.underlying Y.underlying (momentIdeal X.underlying Y.underlying)) π ∧
      ∀ h t z, ∃ r : invariantsModulo X.underlying Y.underlying
          (momentIdeal X.underlying Y.underlying).radical,
        r.1 = Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t) z.1 ∧
          π r = (Z.scaling h).act t (π z) :=
  ⟨fun ⟨π, hπ, hker, hbr, hl, hr, hml, hmr, hs⟩ ↦ ⟨π, isSubquotient_outer_iff.2
    ⟨hπ.forall.2 hbr.1, hker, hbr.2, hl, hr, hml, hmr⟩, hs⟩,
    fun ⟨π, h, hs⟩ ↦
      have ⟨hl, hr, hml, hmr⟩ := (isSubquotient_outer_iff.1 h).2.2.2
      ⟨π, h.surjective, h.eq_zero_iff, ⟨fun z ↦ h.exists_mem (π z), h.bracket⟩, hl, hr, hml, hmr,
        hs⟩⟩

/-- The composite of the underlying Hamiltonian Poisson schemes underlies the composite. -/
theorem isSymplecticComposite_underlying (h : IsSymplecticComposite X Y Z) :
    IsReducedComposite X.underlying Y.underlying Z.underlying := by
  obtain ⟨π, hπ, -⟩ := isSymplecticComposite_iff.1 h
  exact isReducedComposite_iff.2 ⟨π, hπ⟩

/-- An algebra that is isomorphic to the composite of two algebras is the composite of any
isomorphic pair. -/
theorem isSymplecticComposite_congr (hX : X.Isomorphic X') (hY : Y.Isomorphic Y')
    (hZ : Z.Isomorphic Z') (h : IsSymplecticComposite X Y Z) : IsSymplecticComposite X' Y' Z' := by
  obtain ⟨e, he, heact, hemom, hes⟩ := hX
  obtain ⟨f, hf, hfact, hfmom, hfs⟩ := hY
  obtain ⟨g, hg, hgact, hgmom, hgs⟩ := hZ
  obtain ⟨π, hπ, hker, ⟨hex, hbr⟩, hl, hr, hml, hmr, hs⟩ := h
  let E := Algebra.TensorProduct.congr e f
  have hI := congr_mem_momentIdeal_iff (X := X.underlying) (X' := X'.underlying)
    (Y := Y.underlying) (Y' := Y'.underlying) e hemom f hfmom
  have hR : ∀ z, E z ∈ (momentIdeal X'.underlying Y'.underlying).radical ↔
      z ∈ (momentIdeal X.underlying Y.underlying).radical := fun z ↦ by
    simp only [Ideal.mem_radical_iff, ← map_pow, E, hI]
  have hS := congr_mem_invariantsModulo_iff (X := X.underlying) (X' := X'.underlying)
    (Y := Y.underlying) (Y' := Y'.underlying) e heact f hfact hI
  have hM := congr_mem_invariantsModulo_iff (X := X.underlying) (X' := X'.underlying)
    (Y := Y.underlying) (Y' := Y'.underlying) e heact f hfact hR
  let φ : invariantsModulo X'.underlying Y'.underlying
      (momentIdeal X'.underlying Y'.underlying).radical →ₐ[ℂ] invariantsModulo X.underlying
        Y.underlying (momentIdeal X.underlying Y.underlying).radical :=
    (E.symm.toAlgHom.comp (Subalgebra.val _)).codRestrict _ fun z ↦
      (hM _).1 ((E.apply_symm_apply z.1).symm ▸ z.2)
  have hφ : ∀ z, E (φ z).1 = z.1 := fun z ↦ E.apply_symm_apply z.1
  have key : ∀ w v x, E v = w → (∃ r : invariantsModulo X.underlying Y.underlying
      (momentIdeal X.underlying Y.underlying).radical, r.1 = v ∧ π r = x) →
      ∃ r : invariantsModulo X'.underlying Y'.underlying
        (momentIdeal X'.underlying Y'.underlying).radical, r.1 = w ∧ g (π (φ r)) = g x := by
    rintro _ _ _ rfl ⟨r, rfl, rfl⟩
    exact ⟨⟨E r.1, (hM r.1).2 r.2⟩, rfl, congrArg (g ∘ π) (Subtype.ext (E.symm_apply_apply r.1))⟩
  refine ⟨g.toAlgHom.comp (π.comp φ), fun x ↦ ?_, fun z ↦ ?_, ⟨fun z ↦ ?_, fun z w hz hw ↦ ?_⟩,
    fun i h z ↦ ?_, fun m h z ↦ ?_, fun i ξ ↦ ?_, fun m ξ ↦ ?_, fun h t z ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hπ (g.symm x)
    exact (key _ r.1 _ rfl ⟨r, rfl, hr⟩).imp fun _ h ↦ h.2.trans (g.apply_symm_apply x)
  · exact (map_eq_zero_iff g g.injective).trans ((hker _).trans ((hR _).symm.trans
      (iff_of_eq (congrArg (· ∈ _) (hφ z)))))
  · obtain ⟨r, hr, hr'⟩ := hex (φ z)
    obtain ⟨s, hs, hs'⟩ := key _ r.1 _ rfl ⟨r, rfl, hr'⟩
    exact ⟨s, hs ▸ (hS r.1).2 hr, hs'⟩
  · refine (key _ _ _ ?_ (hbr (φ z) (φ w) ((hS _).1 ((hφ z).symm ▸ hz))
      ((hS _).1 ((hφ w).symm ▸ hw)))).imp fun _ h ↦ ⟨h.1, h.2.trans (hg _ _)⟩
    refine (congr_tensorProduct_bracket (X := X.underlying) (X' := X'.underlying)
      (Y := Y.underlying) (Y' := Y'.underlying) e he f hf _ _).trans ?_
    exact congrArg₂ (fun u v ↦ (X'.poisson.tensorProduct Y'.poisson).bracket u v) (hφ z) (hφ w)
  · exact (key _ _ _ ((congr_map (heact (.inl i) h) (fun _ ↦ rfl) _).trans (congrArg _ (hφ z)))
      (hl i h (φ z))).imp fun _ h ↦ ⟨h.1, h.2.trans (hgact _ _ _)⟩
  · exact (key _ _ _ ((congr_map (fun _ ↦ rfl) (hfact (.inr m) h) _).trans (congrArg _ (hφ z)))
      (hr m h (φ z))).imp fun _ h ↦ ⟨h.1, h.2.trans (hgact _ _ _)⟩
  · exact (key _ _ _ (congrArg₂ (· ⊗ₜ[ℂ] ·) (hemom (.inl i) ξ) (map_one f)) (hml i ξ)).imp
      fun _ h ↦ ⟨h.1, h.2.trans (hgmom _ _)⟩
  · exact (key _ _ _ (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one e) (hfmom (.inr m) ξ)) (hmr m ξ)).imp
      fun _ h ↦ ⟨h.1, h.2.trans (hgmom _ _)⟩
  · exact (key _ _ _ ((congr_map (hes h t) (hfs h t) _).trans (congrArg _ (hφ z)))
      (hs h t (φ z))).imp fun _ h' ↦ ⟨h'.1, h'.2.trans (hgs h t _)⟩

/-- Composites of isomorphic pairs are isomorphic, in the symplectic case with their scalings. -/
theorem _root_.HamiltonianAlgebra.IsSymplecticComposite.isomorphic (hX : X.Isomorphic X')
    (hY : Y.Isomorphic Y') (h : IsSymplecticComposite X Y Z) (h' : IsSymplecticComposite X' Y' Z') :
    Z.Isomorphic Z' := by
  obtain ⟨e, he, heact, hemom, hes⟩ := hX
  obtain ⟨f, hf, hfact, hfmom, hfs⟩ := hY
  obtain ⟨π, hπ, hs⟩ := isSymplecticComposite_iff.1 h
  obtain ⟨π', hπ', hs'⟩ := isSymplecticComposite_iff.1 h'
  have hR : ∀ z, Algebra.TensorProduct.congr e f z ∈
      (momentIdeal X'.underlying Y'.underlying).radical ↔
        z ∈ (momentIdeal X.underlying Y.underlying).radical := fun z ↦ by
    simp only [Ideal.mem_radical_iff, ← map_pow, congr_mem_momentIdeal_iff (X := X.underlying)
      (X' := X'.underlying) (Y := Y.underlying) (Y' := Y'.underlying) e hemom f hfmom]
  obtain ⟨g, hgπ, hg, hgact, hgmom⟩ := exists_algEquiv_of_isSubquotient_outer
    (X := X.underlying) (X' := X'.underlying) (Y := Y.underlying) (Y' := Y'.underlying)
    he heact hemom hf hfact hfmom hR hπ hπ'
  refine ⟨g, hg, hgact, hgmom, fun k t x ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hπ.surjective x
  obtain ⟨s, hs, hsπ⟩ := hs k t r
  have hr := (congr_mem_invariantsModulo_iff (X := X.underlying) (X' := X'.underlying)
    (Y := Y.underlying) (Y' := Y'.underlying) e heact f hfact hR r.1).2 r.2
  obtain ⟨s', hs', hsπ'⟩ := hs' k t ⟨_, hr⟩
  rw [hgπ r ⟨_, hr⟩ rfl, ← hsπ', ← hsπ]
  exact hgπ s s' ((congrArg _ hs).trans ((congr_map (hes k t) (hfs k t) r.1).trans hs'.symm))

/-- Scaling both factors preserves the functions that vanish on the zero locus. -/
theorem map_scaling_mem_radical (h : symplectic) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    {z : X.carrier ⊗[ℂ] Y.carrier} (hz : z ∈ (momentIdeal X.underlying Y.underlying).radical) :
    Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t) z ∈
      (momentIdeal X.underlying Y.underlying).radical := by
  refine GarsideBaxter.MooreTachikawa.map_mem_radical _ (fun w hw ↦
    map_mem_momentIdeal (X := X.underlying) (Y := Y.underlying) (fun k ξ ↦ ?_) hw) hz
  suffices h' : Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t)
      ((X.action (.inr k)).comoment ξ ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (Y.action (.inl k)).comoment ξ) =
        t (LaurentPolynomial.T 2) • (middleAction X.underlying Y.underlying k).comoment ξ from
    h' ▸ Submodule.smul_of_tower_mem _ _ (comoment_mem_momentIdeal k ξ)
  have hX : (X.scaling h).act t ((X.action (.inr k)).comoment ξ) =
      t (LaurentPolynomial.T 2) • (X.action (.inr k)).comoment ξ := X.scale_comoment h (.inr k) t ξ
  have hY : (Y.scaling h).act t ((Y.action (.inl k)).comoment ξ) =
      t (LaurentPolynomial.T 2) • (Y.action (.inl k)).comoment ξ := Y.scale_comoment h (.inl k) t ξ
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one,
    hX, hY, tmul_smul, ← smul_tmul', ← smul_add]
  rfl

/-- Scaling both factors commutes with the middle groups. -/
theorem diagonalAct_map_scaling (h : symplectic) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (k : κ)
    (g : (b k).Point) (z : X.carrier ⊗[ℂ] Y.carrier) :
    diagonalAct X.underlying Y.underlying k g
        (Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t) z) =
      Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t)
        (diagonalAct X.underlying Y.underlying k g z) :=
  map_map_comm (fun x ↦ (X.scale_act h (.inr k) t g x).symm)
    (fun y ↦ (Y.scale_act h (.inl k) t g y).symm) z

/-- Over middle groups with normalised integrals the composite through the reduced zero locus is the
quotient of the functions fixed by these groups by those that vanish on the locus, in the symplectic
case with the scaling of the product. -/
theorem isSymplecticComposite_iff_fixed [∀ k, Algebra.Smooth ℂ (b k).functions] [Finite κ]
    {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ} (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X.underlying Y.underlying k g z = z) :
    IsSymplecticComposite X Y Z ↔ ∃ π : S →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X.underlying Y.underlying) Z.underlying
        (momentIdeal X.underlying Y.underlying).radical S π ∧
      ∀ h t z, ∃ r : S, r.1 = Algebra.TensorProduct.map ((X.scaling h).act t)
        ((Y.scaling h).act t) z.1 ∧ π r = (Z.scaling h).act t (π z) := by
  have hfix := fixed_le_invariantsModulo (X := X.underlying) (Y := Y.underlying) hS
  refine isSymplecticComposite_iff.trans ⟨fun ⟨π, h, hs⟩ ↦ ⟨_, isSubquotient_fixed hμ hS h,
    fun h t z ↦ ?_⟩, fun ⟨π, h, hs⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hs h t (Subalgebra.inclusion (hfix _) z)
    refine ⟨⟨r.1, (hS _).2 fun k g ↦ ?_⟩, hr, hr'⟩
    rw [hr]
    exact (diagonalAct_map_scaling h t k g _).trans (congrArg _ ((hS z).1 z.2 k g))
  · obtain ⟨σ, hσ, hσπ⟩ := exists_isSubquotient_of_fixed hμ hS h
    refine ⟨σ, hσ, fun h' t z ↦ ?_⟩
    obtain ⟨m, hm⟩ := h.surjective (σ z)
    have hmz : m.1 - z.1 ∈ (momentIdeal X.underlying Y.underlying).radical := by
      refine (hσ.eq_zero_iff (Subalgebra.inclusion (hfix _) m - z)).1 ?_
      rw [map_sub, sub_eq_zero, ← hm]
      exact hσπ _ m (by simp)
    obtain ⟨r, hr, hr'⟩ := hs h' t m
    refine ⟨⟨Algebra.TensorProduct.map ((X.scaling h').act t) ((Y.scaling h').act t) z.1,
      fun k g ↦ ?_⟩, rfl, ?_⟩
    · rw [diagonalAct_map_scaling, ← map_sub]
      exact map_scaling_mem_radical h' t (z.2 k g)
    · rw [← hm, ← hr']
      refine hσπ _ r ?_
      rw [hr, ← map_sub]
      exact map_scaling_mem_radical h' t hmz

end Supplements.Hamiltonian
