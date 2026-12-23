import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LeftTensored

/-!
# Tensor stable bar colimits from good relative tensor products

With only one direction, tensoring a bar construction with an object on the left gives, up to
trimming, the bar construction of another algebra on the cellular maps, which tensoring on the
right preserves. So in every dimension algebras along lines have tensor stable bar colimits.

## Main results

* `Canon.EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.EnMonoidalQuasicategory

open MultiSimplex SSet

/-- An algebra in a diagram which is that of a monoidal quasicategory gives, with an object, one
whose bar construction is their tensor product, trimmed. -/
theorem exists_leftTensored_of_eq {C : EnMonoidalQuasicategory.{u} 1}
    {F : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}} (h : F = C.diagram)
    (s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) F) (hs : s.PreservesCocartesian (MultiSimplex.inert 1))
    {x : C.underlying _⦋0⦌} {m : C.underlying ⟶ C.underlying}
    (hm : C.IsBinaryTensor 0 (SSet.const x) (𝟙 _) m)
    (e : F.obj (op (one 1)) = C.underlying) :
    ∃ s' : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
        CellularOver two ⥤ MultiSimplex 1).op) F, s'.PreservesCocartesian (MultiSimplex.inert 1) ∧
      AreEquivalentMaps (barDiagram s' ≫ eqToHom e)
        (SSet.uliftFunctor.{u, 0}.map (nerveMap (trimBar two).op) ≫ barDiagram s ≫ eqToHom e ≫
          m) := by
  subst h
  obtain ⟨s', hs', hst⟩ := exists_leftTensored (k := two) (show 0 < 2 from two_pos) hs hm
  refine ⟨s', hs', ?_⟩
  rw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact hst

/-- In a monoidal quasicategory in which tensoring preserves bar colimits, algebras along the line
have tensor stable bar colimits. -/
theorem hasLineBarColimits_one (C : EnMonoidalQuasicategory.{u} 1)
    (hbar : HasBarColimits ((lineThrough 0).op ⋙ C.diagram)) : C.HasLineBarColimits := by
  intro j s hs
  obtain rfl := Subsingleton.elim j 0
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  have : SSet.Quasicategory (((lineThrough (0 : Fin 1)).op ⋙ C.diagram).obj (op (one 1))) :=
    C.isQuasicategory _
  obtain ⟨⟨η, hη⟩, -⟩ := hbar s hs
  let e := eqToHom (C.line_one_eq 0)
  let e' := eqToHom (C.line_one_eq 0).symm
  let U := SSet.uliftFunctor.{u, 0}
  let t : U.obj (nerve (BarIndex longEdge)ᵒᵖ) ⟶ U.obj (nerve (BarIndex longEdge)ᵒᵖ) ⊗ Δ[0] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  let H : Homotopy (barDiagram s) (SSet.const η.apex) :=
    Homotopy.ofCylinder (t ▷ Δ[1] ≫ η.hom)
      (by rw [ι₀_comp_assoc, η.hom_zero, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp])
      (by rw [ι₁_comp_assoc, η.hom_one, CartesianMonoidalCategory.lift_snd_assoc,
        yonedaEquiv_symm_zero, SSet.comp_const])
  have hH : coconeSpace_o.ofHomotopy H = η := by
    refine CoconeSimplex.ext rfl ?_
    show fst _ _ ▷ Δ[1] ≫ t ▷ Δ[1] ≫ η.hom = η.hom
    rw [← comp_whiskerRight_assoc, show fst _ Δ[0] ≫ t = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [t])
        (stdSimplex.isTerminalObj₀.hom_ext _ _), id_whiskerRight, Category.id_comp]
  rw [← hH] at hη
  let K := H.h ≫ e
  let z := e.app _ η.apex
  have hK : IsColimitCylinder K z :=
    isColimitCylinder_eqToHom _ ((isColimitCylinder_iff H).2 hη)
  refine ⟨K, z, H.h₀_assoc e, hK, fun i x y f hf ↦ ?_⟩
  obtain rfl := Subsingleton.elim i 0
  obtain ⟨m, hm, hmf⟩ := hf
  obtain ⟨g, hg⟩ := IsBinaryTensor.exists_tensor (C := C) 0 (𝟙 C.underlying) (SSet.const y)
  have hf' : AreEquivalentMaps (m ≫ g) f := ((hg.precomp m).congr (.of_eq (Category.comp_id m))
    (.of_eq (SSet.comp_const _ _)) (.refl _)).unique hmf
  have hleft : IsColimitCylinder (K ≫ m) (m.app _ z) :=
    isColimitCylinder_bar_comp_of_hasBarColimits hbar hs (.refl _) H hη (r := 0) zero_le_one
      (x := x) (by simpa using hm)
  let R := U.map (nerveMap (trimBar two).op)
  have hR : ∀ G : C.underlying ⟶ C.underlying,
      IsColimitCylinder (R ▷ Δ[1] ≫ K ≫ G) (G.app _ z) ↔ IsColimitCylinder (K ≫ G) (G.app _ z) :=
    fun G ↦ IsColimitCylinder.precomp_iff (by
      rw [← Category.assoc, hK.ι₁_eq_const, SSet.const_comp]) _ fun H H' ↦
        coconeSpace_o.isColimitCocone_reindex_final _
          (isWeakEquivalence_nerve_trimBar (k := two) (show 0 < 2 from two_pos)) H H'
  obtain ⟨H', hH', hH'c⟩ :=
    (isColimitCylinder_eqToHom (C.line_one_eq 0).symm ((hR m).2 hleft)).exists_homotopy
  have e₁ : ((lineThrough (0 : Fin 1)).op ⋙ C.diagram) = C.diagram := by
    rw [show lineThrough (0 : Fin 1) = 𝟭 (MultiSimplex 1) from Functor.hext
      (fun k ↦ funext fun j ↦ by fin_cases j; rfl) fun k l g ↦ Function.hfunext rfl fun j j' h ↦ by
        obtain rfl := eq_of_heq h
        fin_cases j
        rfl]
    rfl
  obtain ⟨s', hs', hst⟩ := exists_leftTensored_of_eq e₁ s hs hm (C.line_one_eq 0)
  have h := isColimitCylinder_bar_comp_of_hasBarColimits hbar hs' ?_ H' hH'c (r := 1) le_rfl
    (x := y) (by simpa using hg)
  · have back : e.app _ (e'.app _ (m.app _ z)) = m.app _ z := by
      change (e' ≫ e).app _ _ = _
      simp [e, e']
    rw [back, hH'] at h
    have h₂ : IsColimitCylinder ((R ▷ Δ[1] ≫ K) ≫ (m ≫ g)) ((m ≫ g).app _ z) := by
      simpa [Category.assoc] using h
    rw [IsColimitCylinder.comp_iff_of_areEquivalentMaps
      (fun H hH _ η ↦ isColimitCocone_map_iff_of_homotopy H hH η) ?_ hf', Category.assoc] at h₂
    · exact (hR f).1 h₂
    · exact ⟨_, Homotopy.ofCylinder _ rfl (by
        rw [ι₁_comp_assoc, hK.ι₁_eq_const, SSet.comp_const]), rfl⟩
  · refine (AreEquivalentMaps.of_eq ?_).trans ((hst.postcomp e').trans (.of_eq ?_))
    · simp [e']
    · simp only [Category.assoc, ι₀_comp_assoc, K, H.h₀_assoc]
      rfl

/-- If tensoring preserves bar colimits in every direction, algebras along lines have tensor
stable bar colimits. -/
theorem hasLineBarColimits_of_hasBarColimits {n : ℕ} (hn : 1 ≤ n)
    (C : EnMonoidalQuasicategory.{u} n)
    (hbar : ∀ j, HasBarColimits ((lineThrough j).op ⋙ C.diagram)) : C.HasLineBarColimits := by
  obtain rfl | h := hn.eq_or_lt
  · exact hasLineBarColimits_one C (hbar 0)
  · exact hasLineBarColimits h hbar

/-- If tensoring preserves bar colimits in every direction, the bar colimits along lines are
tensor stable. -/
theorem hasStableLineColimits_of_hasBarColimits {n : ℕ} (hn : 1 ≤ n)
    (C : EnMonoidalQuasicategory.{u} n)
    (hbar : ∀ j, HasBarColimits ((lineThrough j).op ⋙ C.diagram)) : C.HasStableLineColimits :=
  (hasLineBarColimits_of_hasBarColimits hn C hbar).hasStableLineColimits

end Canon.EnMonoidalQuasicategory
