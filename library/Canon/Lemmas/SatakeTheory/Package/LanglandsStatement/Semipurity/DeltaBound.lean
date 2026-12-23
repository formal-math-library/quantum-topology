import Canon.Lemmas.LanglandsStatement.Semipurity.CoverVanishing
import Canon.Lemmas.LanglandsStatement.Semipurity.Stratification
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeltaLocalization
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.OrbitCount

/-!
# The bound for a module that is a delta module near a subset

Let a coherent D-module be, on affine opens with `n` coordinates covering a locally closed `Z`,
the delta module of the zero locus `Y ⊇ Z` of `s` of the coordinates, as a middle extension from an
orbit of codimension `s` is on the orbit. If `Z` has dimension at most `e`, the module has no
extensions by `O` with supports in `Z` in degrees `q < 2 n - s - 2 e`, that is below `s` plus twice
the codimension of `Z` in `Y`.

## Main results

* `Semipurity.subsingleton_ext_of_delta_cover`: the bound.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology Opposite
  DerivedGeometry ClassicalLanglands LanglandsStatement

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

open SatakePackage

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing

attribute [local instance 2000] ClassicalLanglands.opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- An affine open with `n` coordinates on which the sections are the delta module of the zero
locus of `s` of them, which contains the trace of `Z`. -/
def HasDeltaChart (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (Z : Set X.left)
    (n s : ℕ) (U : X.left.Opens) : Prop :=
  ∃ (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (S : Set (Fin n)),
    S.ncard = s ∧ (∀ i ∈ S, Disjoint Z (X.left.basicOpen (c.coord i) : Set X.left)) ∧
    Nonempty ((differentialOperatorsOn X U ⧸ deltaRelations hU c S)
      ≃ₗ[differentialOperatorsOn X U] dSections M U)

omit [Smooth X.hom] in
/-- Delta charts pass to basic opens. -/
theorem HasDeltaChart.basicOpen (hM : ((forgetAction X).obj M).IsQuasicoherent) {Z : Set X.left}
    {n s : ℕ} {U : X.left.Opens} (h : HasDeltaChart M Z n s U) (g : Γ(X.left, U)) :
    HasDeltaChart M Z n s (X.left.basicOpen g) := by
  obtain ⟨hU, c, S, hS, hZ, ⟨E⟩⟩ := h
  refine ⟨hU.basicOpen g, basicOpenCoordinates X hU g c, S, hS, fun i hi => ?_,
    nonempty_deltaEquiv_basicOpen hU c g S hM E⟩
  refine (hZ i hi).mono_right fun y hy => ?_
  rw [show (basicOpenCoordinates X hU g c).coord i =
      restrictSections X (X.left.basicOpen_le g) (c.coord i) from rfl] at hy
  exact ((Scheme.basicOpen_res _ _ _).le hy).2

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The bound on a subset covered by delta charts.** -/
theorem subsingleton_ext_of_delta_cover [NoetherianSpace X.left] (hM : IsCoherentDModule M)
    {Z : Set X.left} (hZ : IsLocallyClosed Z) {n s e : ℕ}
    (hcov : ∀ x ∈ Z, ∃ U : X.left.Opens, x ∈ U ∧ HasDeltaChart M Z n s U)
    (hdim : topologicalKrullDim Z ≤ (e : ℕ)) {q : ℕ} (hq : q + s + 2 * e < 2 * n) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) := by
  refine induction_on_generic_points (k := k)
    (P := fun Z' => Z' ⊆ Z → VanishBelow M (structureModule X) (q + 1) Z')
    (fun _ => vanishBelow_empty) (fun Z' O _ hO h h' hsub =>
      (h (Set.inter_subset_right.trans hsub)).of_open_closed hO (h' (Set.sdiff_subset.trans hsub)))
    (fun Z' hsub η hη W hW hηW hWZ => ?_) hZ subset_rfl hZ q (Nat.lt_succ_self q)
  obtain ⟨U, hηU, hchart⟩ := hcov η (hsub hη)
  obtain ⟨g₀, hg₀W, hηg₀⟩ := hchart.1.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨η, hηW⟩ hηU
  obtain ⟨hU₁, c₁, S, rfl, hSZ, ⟨E⟩⟩ := hchart.basicOpen hM.isQuasicoherent g₀
  obtain ⟨g, hηg, c, d, emb, hcoord, hSe, heq, -, hd⟩ := exists_adapted_piece hU₁ c₁ hηg₀
    (Z := Z') (by
      rw [← Set.inter_eq_left.2 (show (X.left.basicOpen g₀ : Set X.left) ⊆ W from hg₀W),
        Set.inter_assoc, hWZ, ← Set.inter_assoc])
    S fun i hi => Set.disjoint_left.1 (hSZ i hi) (hsub hη)
  refine ⟨_, (X.left.basicOpen g).isOpen, hηg, fun _ hY q' hq' => ?_⟩
  have hV := hU₁.basicOpen g
  have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (k := k) hV
  have : IsNoetherianRing Γ(X.left, X.left.basicOpen g) :=
    Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨E'⟩ := nonempty_deltaEquiv_basicOpen hU₁ c₁ g S hM.isQuasicoherent E
  have hrel := deltaRelations_eq_of_coord_eq hV (basicOpenCoordinates X hU₁ g c₁) c (S := S)
    fun i hi => hcoord i hi
  have hle : n - d ≤ e := by
    have h := hd.trans ((IsEmbedding.inclusion (Set.inter_subset_right.trans hsub)).isInducing
      |>.topologicalKrullDim_le.trans hdim)
    exact_mod_cast h
  exact subsingleton_ext_deltaModule hV c S emb hSe (isChartModule_of_isCoherentDModule _ hV hM)
    ((Submodule.quotEquivOfEq _ _ hrel.symm).trans E') hY heq (by omega)

end SatakePackage.Semipurity
