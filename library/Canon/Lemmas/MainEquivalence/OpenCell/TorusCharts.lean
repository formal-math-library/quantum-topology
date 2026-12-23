import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.MainEquivalence.DeepBundles.AffineSpace
import Canon.Lemmas.MainEquivalence.OpenCell.GluedLines

/-!
# The degree of a torus bundle

The degrees of the lines of the characters of a torsor of a split torus on a smooth projective
connected curve are additive in the character.  Two such torsors have sections on the same two
affine charts, and the degrees are those of the transition functions.

## Main results

* `BunUnipotent.exists_commonCharts`: common charts.
* `BunUnipotent.TwoCharts.sectionDegree_eq`: degrees from the transition functions.
* `AlgebraicGeometry.SplitTorus.exists_degree`: the degree of a torus bundle.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace ClassicalLanglands BunUnipotent
open AlgebraicGeometry.SplitTorus ClassicalLanglands.CurveBridge
open scoped MonObj

namespace BunUnipotent

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] [IsIntegral C.left] {X X' : Type u} [AddCommGroup X]
  [AddCommGroup X'] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ X'] [Module.Finite ℤ X']

/-- A torus torsor has a section on an affine open containing finitely many given closed points. -/
theorem exists_section_of_finite (F : SchemeTorsor (scheme k X) C)
    (S : Finset (closedPoints C.left)) :
    ∃ (U : C.left.Opens) (hU : IsAffineOpen U) (s : chartSpec U ⟶ F.tot),
      s ≫ F.proj = chartι hU ∧ Nonempty U ∧ ∀ x ∈ S, x.1 ∈ U := by
  let _ : RightActObj (scheme k X) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  exact exists_isAffineOpen_section (C := C) (M := X) (π := F.proj) F.isPullback S

/-- **Two torus torsors have sections on the same two affine charts.** -/
theorem exists_commonCharts (F : SchemeTorsor (scheme k X) C) (F' : SchemeTorsor (scheme k X') C) :
    ∃ (U₀ U₁ : C.left.Opens) (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁),
      U₀ ⊔ U₁ = ⊤ ∧ IsAffineOpen (U₀ ⊓ U₁) ∧ Nonempty ↑(U₀ ⊓ U₁) ∧
      (∃ c : TwoCharts X C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
        (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right),
        c.chart₀ = chartι h₀ ∧ c.chart₁ = chartι h₁) ∧
      ∃ c : TwoCharts X' C F' (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
        (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right),
        c.chart₀ = chartι h₀ ∧ c.chart₁ = chartι h₁ := by
  have : C.left.IsSeparated := ⟨by rw [← terminal.comp_from C.hom]; infer_instance⟩
  have hgen : ∀ U : C.left.Opens, Nonempty U → genericPoint C.left ∈ U := fun U hU =>
    ((genericPoint_spec C.left).mem_open_set_iff U.2).2 (by simpa using hU.elim fun w => ⟨w.1, w.2⟩)
  have key : ∀ S : Finset (closedPoints C.left), ∃ (U : C.left.Opens) (hU : IsAffineOpen U)
      (s : chartSpec U ⟶ F.tot) (s' : chartSpec U ⟶ F'.tot), s ≫ F.proj = chartι hU ∧
        s' ≫ F'.proj = chartι hU ∧ genericPoint C.left ∈ U ∧ ∀ x ∈ S, x.1 ∈ U := fun S => by
    obtain ⟨U, hU, s, hs, hne, hS⟩ := exists_section_of_finite F S
    obtain ⟨U', hU', s', hs', hne', hS'⟩ := exists_section_of_finite F' S
    exact ⟨U ⊓ U', hU.inf hU', chartRes inf_le_left ≫ s, chartRes inf_le_right ≫ s',
      by rw [Category.assoc, hs, chartRes_chartι hU (hU.inf hU')],
      by rw [Category.assoc, hs', chartRes_chartι hU' (hU.inf hU')],
      ⟨hgen U hne, hgen U' hne'⟩, fun x hx => ⟨hS x hx, hS' x hx⟩⟩
  obtain ⟨U₀, h₀, s₀, s₀', hs₀, hs₀', hg₀, -⟩ := key ∅
  have hfin : {y : closedPoints C.left | y.1 ∉ U₀}.Finite :=
    ((finite_compl_of_nonempty C.hom U₀ ⟨_, hg₀⟩).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨trivial, hy⟩
  obtain ⟨U₁, h₁, s₁, s₁', hs₁, hs₁', hg₁, hS⟩ := key hfin.toFinset
  have hcov : U₀ ⊔ U₁ = ⊤ := top_le_iff.1 fun y _ => by
    rcases eq_genericPoint_or_isClosed C.hom y with rfl | hcl
    · exact Or.inl hg₀
    · by_cases hy : y ∈ U₀
      · exact Or.inl hy
      · exact Or.inr (hS ⟨y, hcl⟩ (hfin.mem_toFinset.2 hy))
  exact ⟨U₀, U₁, h₀, h₁, hcov, h₀.inf h₁, ⟨⟨_, hg₀, hg₁⟩⟩,
    exists_twoCharts_of_sections h₀ h₁ (h₀.inf h₁) hcov hs₀ hs₁,
    exists_twoCharts_of_sections h₀ h₁ (h₀.inf h₁) hcov hs₀' hs₁'⟩

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- **The degree of the line of a character** from the transition functions. -/
theorem TwoCharts.sectionDegree_eq [IsLocallyNoetherian C.left] {F : SchemeTorsor (scheme k X) C}
    {U₀ U₁ : C.left.Opens} [Nonempty U₀] [Nonempty U₁] [Nonempty ↑(U₀ ⊓ U₁)]
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁)) (hcov : U₀ ⊔ U₁ = ⊤)
    (c : TwoCharts X C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
    (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁) (χ : X) {U : C.left.Opens}
    {s : Γ(F.associatedBundle (FDComod.character k χ), U)} (hs : s ≠ 0) :
    (F.associatedBundle (FDComod.character k χ)).sectionDegree C.hom s =
      transitionDegree C.hom h₀ (c.point (Multiplicative.ofAdd χ) : Γ(C.left, U₀ ⊓ U₁)) := by
  obtain ⟨e₀, e₁, he₀, he₁, ht⟩ := c.exists_frames h₀ h₁ h₀₁ hc₀ hc₁ χ
  rw [sectionDegree_eq_of_frames C.hom hcov he₀ he₁ s hs]
  exact sectionDegree_frame_eq C.hom _ h₀ hcov he₀ he₁ ht

end BunUnipotent

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] [IsIntegral C.left] [IsLocallyNoetherian C.left] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The degree of a torus bundle**: the degrees of the lines of the characters are additive. -/
theorem exists_degree (F : SchemeTorsor (scheme k X) C) :
    ∃ d : X →+ ℤ, ∀ (χ : X) (U : C.left.Opens)
      (s : Γ(F.associatedBundle (FDComod.character k χ), U)), s ≠ 0 →
        (F.associatedBundle (FDComod.character k χ)).sectionDegree C.hom s = d χ := by
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, ⟨⟨y, hy⟩⟩, c, hc₀, hc₁⟩ := exists_curveTwoCharts (C := C) F
  have : Nonempty U₀ := ⟨⟨y, hy.1⟩⟩
  have : Nonempty U₁ := ⟨⟨y, hy.2⟩⟩
  have : Nonempty ↑(U₀ ⊓ U₁) := ⟨⟨y, hy⟩⟩
  refine ⟨AddMonoidHom.mk' (fun χ => transitionDegree C.hom h₀
      (c.point (Multiplicative.ofAdd χ) : Γ(C.left, U₀ ⊓ U₁))) fun χ χ' => ?_,
    fun χ U s hs => c.sectionDegree_eq h₀ h₁ h₀₁ hcov hc₀ hc₁ χ hs⟩
  rw [ofAdd_add, map_mul]
  exact transitionDegree_mul C.hom h₀ ((Group.isUnit _).map c.point) ((Group.isUnit _).map c.point)

end AlgebraicGeometry.SplitTorus

end
