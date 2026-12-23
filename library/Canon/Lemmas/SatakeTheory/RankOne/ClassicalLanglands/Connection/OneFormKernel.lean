import Canon.Lemmas.ClassicalLanglands.Connection.TwistBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.ForgetfulHom
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.TwistFamily

/-!
# The kernel of the map forgetting the connection

On an abelian variety `A` with dual `B`, let `S` carry a universal family of line bundles with
connection whose group law is the tensor product. The points of `S` killed by the map to `B`
forgetting the connection are those whose bundle is trivial, and a trivial bundle carries exactly
the connections `d + θ` for the one-forms `θ`, so the kernel is the vector group of the one-forms.

## Main results

* `ClassicalLanglands.ConnectionLineBundle.hasOneFormKernel`: the kernel of the forgetful map.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry TensorProduct

namespace SatakeTheory.RankOne.ClassicalLanglands.ConnectionLineBundle

open SatakeTheory.RankOne _root_.ClassicalLanglands _root_.ClassicalLanglands.ConnectionLineBundle

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {A S B : Over (Spec (CommRingCat.of k))}
  [GrpObj A] [IsAbelianVariety A]

variable [GrpObj S] [GrpObj B] {P : ConnectionLineBundle A S}
  {Pd : RigidifiedLineBundle η[A] B} {π : S ⟶ B}

omit [IsAlgClosed k] [IsAbelianVariety A] in
/-- The sheaf of a twist of the trivial family is trivial. -/
theorem IsTwistOfTrivial.nonempty_iso_unit {T : Over (Spec (CommRingCat.of k))}
    {L : ConnectionLineBundle A T} {θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A}
    (h : L.IsTwistOfTrivial θ) :
    Nonempty (L.obj ≅ SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) := by
  obtain ⟨s, hs, -, -⟩ := h
  obtain ⟨e, -⟩ := Scheme.Modules.IsGenerator.exists_iso_unit (z := s) fun W hW => hs W hW
  exact ⟨e⟩

/-- A flat surjective homomorphism forgetting the connection has the vector group of the one-forms
as kernel. -/
theorem hasOneFormKernel [hm : IsMonHom π] [hf : Flat π.left]
    [hs : AlgebraicGeometry.Surjective π.left] (hd : IsDualAbelianVariety A B Pd)
    (ht : Pd.IsTensorLaw) (hP : P.IsUniversal) (hT : P.IsTensorLaw)
    (hπ : P.IsForgetfulMap Pd π) : P.HasOneFormKernel π := by
  have := IsAbelianVariety.isCommMonObj A
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  choose L hL using fun T => Internal.exists_isTwistOfTrivial (A := A) (T := T)
  choose g hg using fun T θ => (hP T (L T θ)).exists
  have hfamily : ∀ T θ (M : ConnectionLineBundle A T), Nonempty (Hom (g T θ) P M) →
      M.IsTwistOfTrivial θ := fun T θ M ⟨h⟩ =>
    IsTwistOfTrivial.Internal.of_hom ((hg T θ).some.nonempty_hom_id F h).some (hL T θ)
  have hpoint : ∀ T θ f (M : ConnectionLineBundle A T), Nonempty (Hom f P M) →
      M.IsTwistOfTrivial θ → f = g T θ := fun T θ f M ⟨h⟩ hM => by
    obtain ⟨c⟩ := hM.nonempty_hom_id (hL T θ)
    exact (hP T (L T θ)).unique (by simpa using nonempty_hom_comp h c) (hg T θ)
  have hadd : ∀ T θ θ', g T (θ + θ') = g T θ * g T θ' := fun T θ θ' =>
    (hT T (g T θ) (g T θ')).elim fun M₁ ⟨M₂, M, h₁, h₂, h, hM⟩ =>
      (hpoint T _ _ M h (IsTensor.Internal.isTwistOfTrivial hM (hfamily T θ M₁ h₁)
        (hfamily T θ' M₂ h₂))).symm
  refine ⟨hm, hf, hs, fun T => MonoidHom.mk' (fun x => g T x.toAdd) fun x y => hadd T _ _,
    fun T T' f θ => ?_, fun T => ⟨fun x y hxy => ?_, fun f => ⟨fun hf => ?_, ?_⟩, hfamily T⟩⟩
  · exact (exists_hom F f (L T θ)).elim fun N ⟨c⟩ =>
      hpoint T' _ _ N (nonempty_hom_comp (hg T θ).some c) ((hL T θ).pullForm c)
  · have hxy : g T x.toAdd = g T y.toAdd := hxy
    have hy : (L T x.toAdd).IsTwistOfTrivial y.toAdd := hfamily T _ _
      ((congrArg (fun q => Nonempty (Hom q P (L T x.toAdd))) hxy).mp (hg T x.toAdd))
    exact IsTwistOfTrivial.Internal.unique (hL T _) hy
  · exact (exists_hom F f P).elim fun M hM =>
      (hπ T f M hM).elim fun e => (hd.nonempty_pullback_one_iso_unit ht T).elim fun e' =>
        (exists_isTwistOfTrivial_of_iso (L := M)
          ⟨e ≪≫ eqToIso (congrArg (fun q => (Pd.pullback q).bundle.1) hf) ≪≫ e'⟩).elim
          fun θ hθ => ⟨Multiplicative.ofAdd θ, (hpoint T θ f M hM hθ).symm⟩
  · rintro ⟨x, rfl⟩
    exact (hπ T _ _ (hg T x.toAdd)).elim fun e => (hL T x.toAdd).nonempty_iso_unit.elim fun e' =>
      hd.eq_one_of_pullback_iso_unit ht ⟨e.symm ≪≫ e'⟩

end SatakeTheory.RankOne.ClassicalLanglands.ConnectionLineBundle

end
