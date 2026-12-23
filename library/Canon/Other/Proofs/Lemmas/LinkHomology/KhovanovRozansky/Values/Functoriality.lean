import Canon.Other.Proofs.Knot.Cobordism.Composition
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Cylinder
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieExistence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Assembly
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Movie
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack

/-!
# Functoriality from the local statements

Let swept steps have maps and let a rule for columns give small values, absorption, invariance
in a window and stable values of steps. Then the maps of one cobordism differ by a factor, those
of a cylinder are the identity up to a factor and those of a composite the composites.

## Main results

* `LinkHomology.KhovanovRozansky.IsCobordismMap.upToFactor_eq`;
* `LinkHomology.KhovanovRozansky.functorial_of_local`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory LinkCobordism

variable {n : ℕ} (R : ColumnRule n) (hΘ : R.theory.IsLawful)
  (hstep : ∀ ⦃L₀ L₁ : Link⦄ (T : LinkCobordism L₀ L₁) ⦃D D' : LinkDiagram⦄ ⦃L L' : Link⦄
    ⦃a b : ℝ⦄ (V : D.Drawing L) (V' : D'.Drawing L') (step : MovieStep D D'), a < b →
      Icc a b ⊆ Icc 0 1 → T.IsSliceAt a L → T.IsSliceAt b L' → step.IsSweptOut T a b V V' →
        ∃ χ, IsStepMap n step χ)
  (hsmall : ∀ ⦃X Y : DrawnDiagram⦄ (G : LinkCobordism X.link Y.link),
    G.IsFine → R.theory.HasSmallValues G)
  (habsorb : ∀ ⦃X Y : DrawnDiagram⦄ (G : LinkCobordism X.link Y.link),
    G.IsFine → R.theory.ColumnsAbsorb G)
  (hwindow : ∀ ⦃X Y : DrawnDiagram⦄ (G G' : LinkCobordism X.link Y.link), G.IsFine →
    G'.IsFine → LinkCobordism.WindowStep G G' →
      ∀ φ φ', R.theory.HasValue G 0 X 1 Y φ → R.theory.HasValue G' 0 X 1 Y φ' → φ = φ')
  (hmove : ∀ ⦃X Y : DrawnDiagram⦄ (T : LinkCobordism X.link Y.link) ⦃D D' : LinkDiagram⦄
    ⦃L L' : Link⦄ ⦃a b : ℝ⦄ (V : D.Drawing L) (V' : D'.Drawing L') (step : MovieStep D D') χ,
      a < b → Icc a b ⊆ Icc 0 1 → T.IsSliceAt a L → T.IsSliceAt b L' →
        step.IsSweptOut T a b V V' → stepClass n ⟨L, D, V⟩ ⟨L', D', V'⟩ step χ →
          R.theory.IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ χ)

include hΘ hsmall habsorb hwindow hmove in
/-- A map of a cobordism is, up to a factor, that of any movie between its drawings of an
isotopic cobordism. -/
theorem IsCobordismMap.upToFactor_eq {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁}
    {D₀ D₁ : LinkDiagram} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁} {φ : GradedMap n D₀ D₁}
    (hφ : IsCobordismMap n S V₀ V₁ φ) {T : LinkCobordism L₀ L₁}
    (hT : S.IsIsotopicRelBoundary T) {J : Movie T 0 V₀ 1 V₁} {ψ : GradedMap n D₀ D₁}
    (hψ : IsMovieMap n J ψ) : φ.upToFactor = ψ.upToFactor := by
  obtain ⟨Q, e₀, e₁, he₀, he₁, χ, ρ₀, ρ₁, hχ, hρ₀, hρ₁, rfl⟩ := hφ
  have h₀ := (ColumnTheory.HasValueWithin.refl (Θ := R.theory) (T := Q.sweptSurface)
    (P := fun _ _ _ _ => True) (X := ⟨L₀, D₀, V₀⟩) Q.sweptSurface.slice_zero).redraw
      (Z := ⟨L₀, Q.first, Q.firstDrawing⟩) e₀
      (ColumnTheory.isRedrawing_of_isMatched he₀) Q.sweptSurface.slice_zero ⟨ρ₀, hρ₀, rfl⟩
  have h₁ := (ColumnTheory.HasValueWithin.refl (Θ := R.theory) (T := Q.sweptSurface)
    (P := fun _ _ _ _ => True) (X := ⟨L₁, Q.last, Q.lastDrawing⟩)
      Q.sweptSurface.slice_one).redraw (Z := ⟨L₁, D₁, V₁⟩) e₁
      (ColumnTheory.isRedrawing_of_isMatched he₁) Q.sweptSurface.slice_one ⟨ρ₁, hρ₁, rfl⟩
  have key := (hχ.isMovieValue R).eq_of_local hΘ hsmall habsorb hwindow hmove h₀ h₁
    (Q.isotopic.symm.trans hT) (hψ.isMovieValue R)
    (ColumnTheory.HasValueWithin.refl (X := ⟨L₀, D₀, V₀⟩) T.slice_zero)
    (ColumnTheory.HasValueWithin.refl (X := ⟨L₁, D₁, V₁⟩) T.slice_one)
  rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id] at key
  rw [GradedMap.upToFactor_comp, GradedMap.upToFactor_comp, Category.assoc]
  exact key

include hΘ hstep hsmall habsorb hwindow hmove in
/-- The five clauses of functoriality follow from the local statements. -/
theorem functorial_of_local :
    (∀ L : Link, ∃ D : LinkDiagram, D.Represents L) ∧
    (∀ (L : Link) (D D' : LinkDiagram) (V : D.Drawing L) (V' : D'.Drawing L)
      (e : D.Relabelling D'), V.IsMatched V' e.crossing e.circle →
      (∃ ρ, IsStepMap n (.relabel e) ρ ∧ ∀ i j, Function.Bijective (ρ i j j)) ∧
      ∀ ρ ρ', IsStepMap n (.relabel e) ρ → IsStepMap n (.relabel e) ρ' →
        ∃ a : ℚ, a ≠ 0 ∧ ρ' = a • ρ) ∧
    (∀ (L₀ L₁ : Link) (S : LinkCobordism L₀ L₁),
      (∀ J : S.Representation, ∃ ψ, IsMovieMap n J.movie ψ) ∧
      ∀ (D₀ D₁ : LinkDiagram) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁),
        (∃ φ, IsCobordismMap n S V₀ V₁ φ) ∧
        ∀ φ, IsCobordismMap n S V₀ V₁ φ →
          φ.degree = (1 - (n : ℤ)) * eulerCharacteristic S.carrier ∧
          ∀ φ', IsCobordismMap n S V₀ V₁ φ' → ∃ a : ℚ, a ≠ 0 ∧ φ' = a • φ) ∧
    (∀ (L : Link) (S : LinkCobordism L L), S.IsCylinder →
      ∀ (D : LinkDiagram) (V : D.Drawing L) (φ : GradedMap n D D),
        IsCobordismMap n S V V φ → ∃ a : ℚ, a ≠ 0 ∧ φ = a • GradedMap.id n D) ∧
    ∀ (L₀ L₁ L₂ : Link) (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂)
      (T : LinkCobordism L₀ L₂), S.IsComposite S' T →
      ∀ (D₀ D₁ D₂ : LinkDiagram) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁) (V₂ : D₂.Drawing L₂)
        (φ : GradedMap n D₀ D₁) (φ' : GradedMap n D₁ D₂) (χ : GradedMap n D₀ D₂),
        IsCobordismMap n S V₀ V₁ φ → IsCobordismMap n S' V₁ V₂ φ' →
          IsCobordismMap n T V₀ V₂ χ →
          ∃ a : ℚ, a ≠ 0 ∧ χ = a • GradedMap.comp φ φ' := by
  have hmovie : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {D₀ D₁ : LinkDiagram}
      {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁} (J : Movie T 0 V₀ 1 V₁),
      ∃ ψ, IsMovieMap n J ψ := fun J => exists_isMovieMap (hstep _) J subset_rfl
  refine ⟨fun L => ?_, fun _ _ _ _ _ e _ => ⟨exists_isStepMap_relabel n e,
    fun _ _ h h' => h.exists_eq_smul_of_relabel h'⟩, fun L₀ L₁ S => ⟨fun J => hmovie J.movie,
      fun D₀ D₁ V₀ V₁ => ?_⟩, fun L S hS D V φ hφ => ?_,
    fun L₀ L₁ L₂ S S' T hT D₀ D₁ D₂ V₀ V₁ V₂ φ φ' χ hφ hφ' hχ => ?_⟩
  · obtain ⟨_, _, w, -, hw⟩ := L.exists_closure
    exact ⟨_, hw⟩
  · obtain ⟨T, hT, ⟨J⟩⟩ := S.exists_isotopic_movie V₀ V₁
    obtain ⟨ψ, hψ⟩ := hmovie J
    refine ⟨?_, fun φ hφ => ⟨?_, fun φ' hφ' => GradedMap.upToFactor_eq_iff.1
      ((hφ.upToFactor_eq R hΘ hsmall habsorb hwindow hmove hT hψ).trans
        (hφ'.upToFactor_eq R hΘ hsmall habsorb hwindow hmove hT hψ).symm)⟩⟩
    · let I₀ : D₀.Relabelling D₀ := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
      let I₁ : D₁.Relabelling D₁ := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
      obtain ⟨ρ₀, hρ₀, -⟩ := exists_isStepMap_relabel n I₀
      obtain ⟨ρ₁, hρ₁, -⟩ := exists_isStepMap_relabel n I₁
      exact ⟨_, ⟨T, hT, D₀, D₁, V₀, V₁, J⟩, I₀, I₁, ⟨fun _ _ => rfl, fun _ => rfl⟩,
        ⟨fun _ _ => rfl, fun _ => rfl⟩, ψ, ρ₀, ρ₁, hψ, hρ₀, hρ₁, rfl⟩
    · obtain ⟨Q, e₀, e₁, -, -, ω, ρ₀, ρ₁, hω, hρ₀, hρ₁, rfl⟩ := hφ
      obtain ⟨_, _, _, _, h₀⟩ := (isStepMap_relabel_iff n).1 hρ₀
      obtain ⟨_, _, _, _, h₁⟩ := (isStepMap_relabel_iff n).1 hρ₁
      show ρ₀.degree + ω.degree + ρ₁.degree = _
      rw [h₀.1, h₁.1, hω.degree_eq, Q.degree_eq_eulerCharacteristic, zero_add, add_zero]
  · obtain rfl := hS.eq_product
    let I : D.Relabelling D := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
    let J : Movie (product L) 0 V 1 V := (Movie.nil V).cons (.relabel I) zero_lt_one
      (isSliceAt_product L ⟨zero_le_one, le_rfl⟩)
      (isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one
        (fun _ hτ => isSliceAt_product L hτ) (fun _ => rfl) fun _ => rfl)
    obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n I
    obtain ⟨a, ha, rfl⟩ := hρ.exists_eq_smul_id rfl rfl
    have hJ : IsMovieMap n J (GradedMap.comp (GradedMap.id n D) (a • GradedMap.id n D)) := by
      unfold IsMovieMap
      refine ⟨_, _, ?_, hρ, rfl⟩
      unfold IsMovieMap
      rfl
    have hid : φ.upToFactor = (GradedMap.id n D).upToFactor :=
      (hφ.upToFactor_eq R hΘ hsmall habsorb hwindow hmove (.refl _) hJ).trans
        (GradedMap.upToFactor_eq_iff.2 ⟨a, ha, by rw [GradedMap.id_comp]⟩).symm
    exact GradedMap.upToFactor_eq_iff.1 hid.symm
  · obtain ⟨S₁, S₁', hS₁, hS₁', hhalves⟩ := hT
    obtain ⟨S₂, hS₂, hin⟩ := S₁.exists_movie_isotopicRelCollars
      (IsSliceAt.isGenericOver_of_drawing S₁.slice_zero V₀)
      (IsSliceAt.isGenericOver_of_drawing S₁.slice_one V₁)
    obtain ⟨S₂', hS₂', hin'⟩ := S₁'.exists_movie_isotopicRelCollars
      (IsSliceAt.isGenericOver_of_drawing S₁'.slice_zero V₁)
      (IsSliceAt.isGenericOver_of_drawing S₁'.slice_one V₂)
    obtain ⟨T', hT', hhalves'⟩ := HasHalves.exists_isotopic hhalves hS₂ hS₂'
    obtain ⟨K⟩ := hin.nonempty_movie V₀ V₁
    obtain ⟨K'⟩ := hin'.nonempty_movie V₁ V₂
    obtain ⟨ψ, hψ⟩ := hmovie K
    obtain ⟨ψ', hψ'⟩ := hmovie K'
    obtain ⟨M, hM⟩ := exists_movie_halves hhalves' K K' hψ hψ'
    refine GradedMap.upToFactor_eq_iff.1 (Eq.symm ?_)
    rw [hχ.upToFactor_eq R hΘ hsmall habsorb hwindow hmove hT' hM, GradedMap.upToFactor_comp,
      GradedMap.upToFactor_comp,
      hφ.upToFactor_eq R hΘ hsmall habsorb hwindow hmove
        (hS₁.trans hS₂.isIsotopicRelBoundary) hψ,
      hφ'.upToFactor_eq R hΘ hsmall habsorb hwindow hmove
        (hS₁'.trans hS₂'.isIsotopicRelBoundary) hψ']

end Canon.LinkHomology.KhovanovRozansky
