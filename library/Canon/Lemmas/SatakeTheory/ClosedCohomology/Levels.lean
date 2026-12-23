import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.SatakeTheory.ClosedCohomology.CupProduct
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Projection
import Canon.Lemmas.SatakeTheory.PinningPart2.CupFaithfulLevels

/-!
# Classes on the affine Grassmannian, in both descriptions

For a connected reductive group the families of classes of the levels in which each is the
restriction of the next are, under the comparison of the two descriptions of the cohomology of a
closed subset, those that satisfy the projection formula.

## Main results

* `SatakeTheory.forall_isRestriction_iff`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]

omit [IsAlgClosed k] in
/-- The degree of a fundamental class of the inclusion of a level is the codimension. -/
theorem dimensionLocus_le_of_isFundamentalClass {n d : ℕ}
    {γ : Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (structureModule (ρ.latticeAmbient n k))) d}
    (hγ : IsFundamentalClass γ) (q : ℕ) : dimensionLocus (ρ.latticeAmbient n k) q ≤
      (ρ.ambientInclusion n k).left ⁻¹ᵁ dimensionLocus (ρ.latticeAmbient (n + 1) k) (q + d) := by
  have := ρ.isClosedImmersion_ambientInclusion n k
  by_cases hq : dimensionLocus (ρ.latticeAmbient n k) q = ⊥
  · exact hq ▸ bot_le
  · rw [degree_eq_of_isFundamentalClass _ (ρ.dimensionLocus_le_preimage_ambientInclusion n) hγ hq]
    exact ρ.dimensionLocus_le_preimage_ambientInclusion n q

variable {n d : ℕ} {γ : Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k))) d}
  {a : ℕ} {Φ : ∀ n, closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a ≃ₗ[k]
    Paired.closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a}
  (hΦ : ∀ n x M, LivesOnPart ρ n M → ∀ (e : ℤ) (h : (pointPushforward _ e).obj M)
    (h' : (pointPushforward _ (e + a)).obj M),
    IsCupProduct x h h' ↔ Paired.IsCupProduct (Φ n x) h h')

include hΦ in
/-- Cup products by the restriction of a class to the level before are carried to cup products by
the class. -/
theorem IsRestriction.isCupProduct_gysinMap (hγ : IsFundamentalClass γ)
    {x' : closedCohomology (ρ.latticeAmbient (n + 1) k) (isClosed_grassmannianPart ρ (n + 1)) a}
    {x : closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a}
    (hx : IsRestriction γ x' x)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : LivesOnPart ρ n M) {e : ℤ} {h : (pointPushforward _ e).obj M}
    {h' : (pointPushforward _ (e + a)).obj M} (hh : Paired.IsCupProduct (Φ n x) h h') :
    Paired.IsCupProduct (Φ (n + 1) x') (((gysinMap γ e).app M).hom h)
      (((gysinMap γ (e + a)).app M).hom h') := by
  have := ρ.isClosedImmersion_ambientInclusion n k
  have hM' := livesOnPart_pushforward hM
  obtain ⟨w, hw, -⟩ := existsUnique_isCupProduct hM'.1 hM'.2 (Φ (n + 1) x')
    (((gysinMap γ e).app M).hom h)
  have hwe := hx.eq_gysinMap (CupTransfer.mem_grassmannianPart_succ n)
    (dimensionLocus_le_of_isFundamentalClass hγ) hγ
    ((hΦ n x M hM e h h').2 hh) ((hΦ (n + 1) x' _ hM' e _ w).2 hw)
  exact hwe ▸ hw

variable [ConnectedSpace (PrimeSpectrum H)] {T : Type u} [AddCommGroup T] [Module.Free ℤ T]
  [Module.Finite ℤ T] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H T)

include hΦ hG P in
/-- **Restriction to the level before is the projection formula.** -/
theorem isRestriction_iff (hγ : IsFundamentalClass γ)
    {x' : closedCohomology (ρ.latticeAmbient (n + 1) k) (isClosed_grassmannianPart ρ (n + 1)) a}
    {x : closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a} :
    IsRestriction γ x' x ↔ ∀ M, LivesOnPart ρ n M → ∀ (e : ℤ) (h : (pointPushforward _ e).obj M),
      ∃ h', Paired.IsCupProduct (Φ n x) h h' ∧ Paired.IsCupProduct (Φ (n + 1) x')
        (((gysinMap γ e).app M).hom h) (((gysinMap γ (e + a)).app M).hom h') := by
  have := ρ.isClosedImmersion_ambientInclusion n k
  refine ⟨fun hx M hM e h => ?_, fun H => ?_⟩
  · obtain ⟨h', hh, -⟩ := existsUnique_isCupProduct hM.1 hM.2 (Φ n x) h
    exact ⟨h', hh, hx.isCupProduct_gysinMap hΦ hγ hM hh⟩
  · obtain ⟨y, hy, -⟩ := existsUnique_isRestriction (isClosed_grassmannianPart ρ n)
      (isClosed_grassmannianPart ρ (n + 1)) (CupTransfer.mem_grassmannianPart_succ n)
      (dimensionLocus_le_of_isFundamentalClass hγ) hγ x'
    suffices hxy : Φ n x - Φ n y = 0 from
      (Φ n).injective (sub_eq_zero.1 hxy) ▸ hy
    refine grassmannianPart_class_eq_zero_of_closedCup_eq_zero hG P ρ n _ fun M hM e h => ?_
    obtain ⟨h', hh, hg⟩ := H M hM e h
    obtain ⟨h₁, hh₁, -⟩ := existsUnique_isCupProduct hM.1 hM.2 (Φ n y) h
    have hM' := livesOnPart_pushforward hM
    obtain rfl : h' = h₁ := (hγ (e + a) M).1 ((existsUnique_isCupProduct hM'.1 hM'.2 _ _).unique hg
      (hy.isCupProduct_gysinMap hΦ hγ hM hh₁))
    have hsub : ((Paired.closedCup (Φ n x - Φ n y) e).app M).hom h =
        ((Paired.closedCup (Φ n x) e).app M).hom h -
          ((Paired.closedCup (Φ n y) e).app M).hom h :=
      funext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)
    exact hsub.trans (sub_eq_zero.2 (hh.symm.trans hh₁))

include hΦ hG P in
/-- **The classes on the affine Grassmannian, in both descriptions.** -/
theorem forall_isRestriction_iff {d : ℕ → ℕ}
    {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)} (hγ : ∀ n, IsFundamentalClass (γ n))
    (x : ∀ n, closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) :
    (∀ n, IsRestriction (γ n) (x (n + 1)) (x n)) ↔
      (fun n => Φ n (x n)) ∈ Paired.grassmannianCohomology ρ γ a :=
  forall_congr' fun n => (isRestriction_iff hΦ hG P (hγ n)).trans
    ⟨fun H M hM hV => H M ⟨hM, hV⟩, fun H M hM => H M hM.1 hM.2⟩

end SatakeTheory

end
