import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedBundles
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps
import Canon.Lemmas.MainEquivalence.Slice.Contraction
import Canon.Lemmas.FurtherNotions.BunDeterminant.Centre
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Local systems with a reduction to a parabolic subgroup

A local system with a horizontal reduction to a parabolic subgroup lies in one class with the bundle
that comes from a local system for the Levi subgroup.

## Main results

* `ClassicalLanglands.BunPoint.SameClass.induced`: induced bundles of one class.
* `MainEquivalence.nonempty_torsorMapAlong_conjugation`: translation of a reduction by a point.
* `MainEquivalence.exists_levi_sameClass_of_reduction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SatakeTheory.Parabolic
open LanglandsTheory.BunPicard HopfAlgebra.BorelTorus PositiveGradedBialgebra LanglandsSpectral
open MonoidalCategory CartesianMonoidalCategory Opposite WithConv FurtherNotions.BunCentre
open AlgebraicGeometry.SchemeTorsor
open scoped MonObj

/-- Induced bundles of bundles of one class are of one class. -/
theorem ClassicalLanglands.BunPoint.SameClass.induced {k : Type u} [Field k]
    {X G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G'] (π : G ⟶ G') [IsMonHom π]
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] {E F : BunPoint X G}
    (h : E.SameClass F) :
    ((inducedFunctor X π).obj E).SameClass ((inducedFunctor X π).obj F) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨h₁, h₂, A, h₃, h₄, ⟨m⟩, ⟨n⟩⟩ := h
    exact BunPoint.Joined.sameClass ⟨h₁, h₂, (inducedFunctor X π).obj A, h₃, h₄,
      ⟨(inducedFunctor X π).map m⟩, ⟨(inducedFunctor X π).map n⟩⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

namespace MainEquivalence

variable {k H H' Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {Y : Over (Spec (CommRingCat.of k))} {π : H →ₐc[k] H'}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}

/-- Conjugation by a rational point, on the points of the group. -/
theorem comp_pointConjugation_mul (g : H →ₐ[k] k) {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    x ≫ algHomEquivSpec (pointConjugation g) * constant (toConv g) T =
      constant (toConv g) T * x := by
  have hc : constant (toConv g) ((Spec (.of H)).asOver (Spec (.of k))) =
      algHomEquivSpec ((Algebra.ofId k H).comp g) := by
    ext1
    exact (Spec.map_comp _ _).symm
  have h : Points.ofAlgHom k H (pointConjugation g) * constantPoint H g =
      constantPoint H g * universalPoint k H := by
    rw [← eq_mul_inv_iff_mul_eq]
    exact Units.ext (WithConv.ext (pointConjugation_eq g))
  have h' : algHomEquivSpec (pointConjugation g) * constant (toConv g) _ =
      constant (toConv g) _ * 𝟙 _ := by
    rw [hc, ← algHomEquivSpec_id]
    exact (algHomEquivSpec_mul (toConv (pointConjugation g)) (toConv _)).symm.trans
      ((congrArg (fun p : Points k H H => algHomEquivSpec p.val.ofConv) h).trans
        (algHomEquivSpec_mul (toConv _) (toConv _)))
  have := congrArg (x ≫ ·) h'
  simpa [MonObj.comp_mul, comp_constant] using this

/-- Translation of a map of torsors by a rational point conjugates the homomorphism. -/
theorem nonempty_torsorMapAlong_conjugation (w : TorsorMapAlong π Q P) (g : H →ₐ[k] k) :
    Nonempty (TorsorMapAlong (π.comp (pointConjugationHom g)) Q P) := by
  let c (T : Over (Spec (CommRingCat.of k))) : T ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
    (constant (toConv g) T)⁻¹
  have hc {T T' : Over (Spec (CommRingCat.of k))} (x : T' ⟶ T) : x ≫ c T = c T' := by
    rw [GrpObj.comp_inv, comp_constant]
  let x : Q.tot ⊗ (Spec (.of H')).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
    snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')
  have hx : snd _ _ ≫ algHomEquivSpec (π.comp (pointConjugationHom g) : H →ₐ[k] H') =
      x ≫ algHomEquivSpec (pointConjugation g) := by
    rw [Category.assoc, ← algHomEquivSpec_comp]
    rfl
  have hx' : x * c _ = c _ * (x ≫ algHomEquivSpec (pointConjugation g)) :=
    (eq_inv_mul_iff_mul_eq.2 ((mul_assoc _ _ _).symm.trans (mul_inv_eq_iff_eq_mul.2
      (comp_pointConjugation_mul g x).symm)))
  refine ⟨⟨lift w.hom (c _) ≫ P.act, ?_, ?_⟩⟩
  · rw [Category.assoc, P.act_proj, lift_fst_assoc, w.hom_proj]
  · have h₁ := P.action.act_mul (fst Q.tot _ ≫ w.hom) x (c _)
    have h₂ := P.action.act_mul (fst Q.tot _ ≫ w.hom) (c _)
      (x ≫ algHomEquivSpec (pointConjugation g))
    rw [hx', h₂] at h₁
    rw [comp_lift_assoc, comp_lift_assoc, hc, hc, w.act_hom, hx]
    exact h₁.symm

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [Algebra.FiniteType k H]
  [AddCommGroup Λ] {T : CharacterAction k H Λ} {l : Λ →+ ℤ}

/-- A local system with a reduction to a group that a rational point conjugates into an attractor is
of one class with one that comes from the fixed points. -/
theorem exists_levi_sameClass_of_reduction
    {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra)) {g : H →ₐ[k] k}
    (hg : ∀ f ∈ attractorIdeal T l, π (pointConjugation g f) = 0)
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (algSpec (.of k)).obj (op B.toBunPoint.algebra))} (c' : Q.ConnectionAlongFst)
    (w : TorsorMapAlong π Q B.toBunPoint.torsor) :
    ∃ σ : LocalSystemPoint X (leviGroup T l),
      Function.Bijective (algebraMap k σ.toBunPoint.algebra) ∧
        (leviBundle σ.toBunPoint).SameClass B.toBunPoint := by
  have := StatementNotions.isAffineHom_asOver k H
  have := StatementNotions.locallyOfFinitePresentation_asOver k H
  have : Algebra.FiniteType k (H ⧸ attractorIdeal T l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FiniteType k (H ⧸ fixedIdeal T l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨w'⟩ := nonempty_torsorMapAlong_conjugation w g
  let φ := quotientHom (π.comp (pointConjugationHom g)) hg
  have hφ : algHomEquivSpec (φ : H ⧸ attractorIdeal T l →ₐ[k] H') ≫ parabolicInclusion T l =
      algHomEquivSpec (π.comp (pointConjugationHom g) : H →ₐ[k] H') :=
    (algHomEquivSpec_comp _ _).symm
  obtain ⟨Q₁, c₁, w₁, -⟩ := exists_inducedBundle φ Q c'
  obtain ⟨Q₂, c₂, w₂, -⟩ := exists_inducedBundle (leviHom T l) Q₁ c₁
  have hid : X ◁ (algSpec (.of k)).map (𝟙 B.toBunPoint.algebra).op = 𝟙 _ := by simp
  let F : BunPoint X (parabolicGroup T l) := ⟨B.toBunPoint.algebra, Q₁⟩
  let v : TorsorMapAlong (π.comp (pointConjugationHom g)) Q
      (inducedAlong (parabolicInclusion T l) Q₁) :=
    { hom := w₁.hom ≫ toInducedAlong (parabolicInclusion T l) Q₁
      hom_proj := by rw [Category.assoc, toInducedAlong_proj, w₁.hom_proj]
      act_hom := by
        rw [← Category.assoc, w₁.act_hom, Category.assoc, act_toInducedAlong, comp_lift_assoc,
          lift_fst_assoc, lift_snd_assoc, Category.assoc, Category.assoc, hφ] }
  let v₂ : TorsorMapAlong (leviHom T l) Q₁ (inducedAlong (parabolicToLevi T l) Q₁) :=
    ⟨toInducedAlong _ Q₁, toInducedAlong_proj _ Q₁, act_toInducedAlong _ Q₁⟩
  let m : B.toBunPoint ⟶ (inducedFunctor X (parabolicInclusion T l)).obj F :=
    ⟨𝟙 _, mapAlong v w' (.idMap Q hid)⟩
  let σ : LocalSystemPoint X (leviGroup T l) := ⟨⟨B.toBunPoint.algebra, Q₂⟩, c₂⟩
  let m₂ : σ.toBunPoint ⟶ (inducedFunctor X (parabolicToLevi T l)).obj F :=
    ⟨𝟙 _, mapAlong v₂ w₂ (.idMap Q₁ hid)⟩
  refine ⟨σ, hB, ?_⟩
  have h₁ : σ.toBunPoint.SameClass ((inducedFunctor X (parabolicToLevi T l)).obj F) :=
    (BunPoint.joined_of_hom (E := σ.toBunPoint) (E' := (inducedFunctor X _).obj F) hB hB
      m₂).sameClass
  have h₂ : B.toBunPoint.SameClass ((inducedFunctor X (parabolicInclusion T l)).obj F) :=
    (BunPoint.joined_of_hom (E' := (inducedFunctor X _).obj F) hB hB m).sameClass
  exact (((h₁.induced (leviToParabolic T l)).induced (parabolicInclusion T l)).trans
    (sameClass_leviBundle_of_parabolic (F := F) hB)).trans h₂.symm

end MainEquivalence
