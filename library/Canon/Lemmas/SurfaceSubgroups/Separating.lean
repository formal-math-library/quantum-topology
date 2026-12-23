import Canon.Hyperbolic.SurfaceSubgroups
import Canon.Lemmas.SurfaceSubgroups.MatrixGroup
import Canon.Lemmas.SurfaceSubgroups.Model.SurfaceSubgroup
import Canon.Lemmas.SurfaceSubgroups.Walls.Manifold

/-!
# Separating surface subgroups from glued pants

If the matrix group of a closed hyperbolic 3-manifold has good glued pants with a frame near every
frame, the manifold has quasi-Fuchsian surface subgroups whose limit curves separate any two
points at infinity, and its fundamental group is cubulated.

## Main results

* `SurfaceSubgroups.exists_separating_of_gluedPants`: the separating subgroups.
* `SurfaceSubgroups.exists_separating_and_cubulation_of_gluedPants`: with the cubulation.
-/

open scoped MatrixGroups
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (SignNear)

/-- Any two points at infinity are on different sides of the limit curve of a quasi-Fuchsian
surface subgroup that moves the geodesics spanned by the curve into a compact set. -/
theorem exists_separating_of_gluedPants {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hglue : ∀ Γ : Subgroup SL(2, ℂ), DiscreteTopology Γ → CompactSpace (SL(2, ℂ) ⧸ Γ) →
      -1 ∈ Γ → (∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ g : SL(2, ℂ), ∃ P : GluedPants Γ, P.IsGood R ε ∧
        ∃ s : P.Slot, SignNear ((P.frame s)⁻¹ * g) 1 (1 / 100))
    (S : CompleteStructure M) {p q : OnePoint ℂ} (hpq : p ≠ q) :
    ∃ H : S.QuasiFuchsianSurfaceSubgroup, Surface.IsSimpleClosedCurve (limitSet H.toSubgroup) ∧
      p ∉ limitSet H.toSubgroup ∧ q ∉ limitSet H.toSubgroup ∧
      connectedComponentIn (limitSet H.toSubgroup)ᶜ p ≠
        connectedComponentIn (limitSet H.toSubgroup)ᶜ q ∧
      ∃ B : Set UpperHalfSpace, IsCompact B ∧ ∀ y,
        (∃ a ∈ limitSet H.toSubgroup, ∃ b ∈ limitSet H.toSubgroup,
          visualDist y (toIdealSphere a) (toIdealSphere b) = 1) →
            ∃ γ ∈ H.toSubgroup, γ y ∈ B := by
  obtain ⟨Γ, hdisc, hcpt, hneg, htf, hΓS⟩ := exists_matrixGroup S
  obtain ⟨ε₀, R₁, hε₀, hsurf⟩ := GluedPants.exists_separating_subgroup
  have htors : ∀ γ ∈ Γ.map moebius, IsOfFinOrder γ → γ = 1 := by
    rintro γ ⟨m, hm, rfl⟩ hfin
    obtain ⟨k, hk, hmk⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    by_contra hne
    refine S.pow_ne_one (g := ⟨moebius m, hΓS m hm⟩) (fun h => hne (congrArg Subtype.val h))
      hk.ne' (Subtype.ext ?_)
    rw [SubmonoidClass.coe_pow]
    exact hmk
  obtain ⟨R₀, hR₀⟩ := hglue Γ hdisc hcpt hneg htf ε₀ hε₀
  obtain ⟨g, hgp, hgq⟩ := NearlyFuchsian.exists_frame_seeing hpq
  obtain ⟨P, hP, s, hs⟩ := hR₀ (max R₀ R₁) (le_max_left _ _) g
  obtain ⟨H, hH, hqF, hsg, hB, hsep⟩ := hsurf Γ P (max R₀ R₁) ε₀ htors (le_max_right _ _)
    hε₀.le le_rfl hP (s, false)
  obtain ⟨hp, hq, hne⟩ := hsep g p q hs hgp hgq
  refine ⟨⟨H, fun h hh => ?_, hqF, hsg⟩, hqF.isSimpleClosedCurve_limitSet, hp, hq, hne, hB⟩
  obtain ⟨m, hm, rfl⟩ := hH hh
  exact hΓS m hm

/-- Glued pants near every frame give separating surface subgroups and a cubulation. -/
theorem exists_separating_and_cubulation_of_gluedPants {M : Type} [TopologicalSpace M]
    [CompactSpace M]
    (hglue : ∀ Γ : Subgroup SL(2, ℂ), DiscreteTopology Γ → CompactSpace (SL(2, ℂ) ⧸ Γ) →
      -1 ∈ Γ → (∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ g : SL(2, ℂ), ∃ P : GluedPants Γ, P.IsGood R ε ∧
        ∃ s : P.Slot, SignNear ((P.frame s)⁻¹ * g) 1 (1 / 100))
    (S : CompleteStructure M) :
    (∀ p q : OnePoint ℂ, p ≠ q →
      ∃ H : S.QuasiFuchsianSurfaceSubgroup,
        p ∉ limitSet H.toSubgroup ∧ q ∉ limitSet H.toSubgroup ∧
        connectedComponentIn (limitSet H.toSubgroup)ᶜ p ≠
          connectedComponentIn (limitSet H.toSubgroup)ᶜ q) ∧
    ∀ m : M, ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X)
      (_ : MulAction (FundamentalGroup M m) X),
      K.IsCATZero ∧ K.IsCubicalAction (FundamentalGroup M m) ∧
        IsCancelSMul (FundamentalGroup M m) X ∧
        CompactSpace (MulAction.orbitRel.Quotient (FundamentalGroup M m) X) := by
  refine ⟨fun p q hpq => ?_, Walls.exists_cubulation_fundamentalGroup S fun p q hpq => ?_⟩ <;>
    obtain ⟨H, hJ, hp, hq, hne, hB⟩ := exists_separating_of_gluedPants hglue S hpq
  · exact ⟨H, hp, hq, hne⟩
  · exact ⟨H.toSubgroup, H.le_Γ, hJ, hp, hq, hne, hB⟩

end SurfaceSubgroups
