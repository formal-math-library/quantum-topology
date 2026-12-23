import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupFaithful
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Levels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.SchubertClasses

/-!
# The levels of a class on the affine Grassmannian restrict

Cup product by classes on the part of a level is faithful on holonomic modules on it, the part
being paved by cells, and the Gysin maps respect it and are bijective. So in a class on the
affine Grassmannian each level is the restriction of the next.

## Main results

* `SatakeTheory.grassmannianPart_class_eq_zero_of_closedCup_eq_zero`
* `SatakeTheory.restrictsAt_of_mem_grassmannianCohomology`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation TopologicalSpace

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {a : ℕ}

include hG P in
/-- The extensions of `O_n` by itself with supports in the part of a level live in even degrees. -/
theorem subsingleton_ext_grassmannianPart_of_odd (N n r : ℕ) (hr : Odd r) :
    Subsingleton (Abelian.Ext.{u} ((extendByZero
      (isClosed_grassmannianPart ρ N).isLocallyClosed).obj
        (structureModuleOfDim (ρ.latticeAmbient N k) n))
      (structureModuleOfDim (ρ.latticeAmbient N k) n) r) := by
  obtain ⟨hfin, o, S, m, d, hcell, hdim, -, -, ⟨C, hC, -⟩, -⟩ := exists_cellStrata hG P ρ N
  have key : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z), S.closedUnion C = Z →
      Subsingleton (Abelian.Ext.{u} ((extendByZero hZ.isLocallyClosed).obj
        (structureModuleOfDim (ρ.latticeAmbient N k) n))
        (structureModuleOfDim (ρ.latticeAmbient N k) n) r) := by
    rintro Z hZ rfl
    obtain ⟨hf, hr'⟩ := finrank_ext_cells_ofDim S hcell hdim n C r
    have : IsEmpty {b // b ∈ C ∧ d b = n ∧ r = 2 * m b} :=
      ⟨fun b => Nat.not_even_iff_odd.2 hr ⟨m b.1, b.2.2.2.trans (two_mul _)⟩⟩
    rw [Nat.card_of_isEmpty] at hr'
    exact Module.finrank_zero_iff.1 hr'
  exact key (isClosed_grassmannianPart ρ N) hC

include hG P in
/-- **A class on the part of a level that cup product does not see is zero.** -/
theorem grassmannianPart_class_eq_zero_of_closedCup_eq_zero (N : ℕ)
    (x : Paired.closedCohomology (ρ.latticeAmbient N k) (isClosed_grassmannianPart ρ N) a)
    (h0 : ∀ M, LivesOnPart ρ N M → ∀ (e : ℤ) (h : (pointPushforward _ e).obj M),
      ((Paired.closedCup x e).app M).hom h = 0) : x = 0 :=
  closedCohomology_eq_zero_of_closedCup_eq_zero x
    (fun n m => by
      obtain ⟨D, hD, hDZ, hDn, hdim, hsurj⟩ := exists_surjective_restr_of_codimension hG P ρ N n m
      obtain ⟨η, hη⟩ := exists_natural_closedRestriction (isClosed_grassmannianPart ρ N) hD hDZ
      exact ⟨D, hD, hDZ, hDn, hdim, η, hsurj η (hη _)⟩)
    (subsingleton_ext_grassmannianPart_of_odd hG P ρ N)
    fun M hM hMD => h0 M ⟨hM, fun _ hV => LanglandsSatake.isZeroOn_of_isZero_stalkAb fun z hz =>
      hMD z fun hzZ => Set.disjoint_left.1 hV hz hzZ⟩

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

include hG P in
/-- **In a class on the affine Grassmannian each level is the restriction of the next.** -/
theorem restrictsAt_of_mem_grassmannianCohomology (hγ : ∀ n, IsFundamentalClass (γ n))
    {x : Paired.LevelClasses ρ a} (hx : x ∈ Paired.grassmannianCohomology ρ γ a) (n : ℕ) :
    CupTransfer.RestrictsAt γ n (x n) (x (n + 1)) := by
  have := ρ.isClosedImmersion_ambientInclusion n k
  obtain ⟨c, hc, -⟩ := CupTransfer.exists_restricts (ρ.ambientInclusion n k)
    (isClosed_grassmannianPart ρ n) (isClosed_grassmannianPart ρ (n + 1))
    (CupTransfer.mem_grassmannianPart_succ n) (hγ n) (x (n + 1))
  suffices hxc : x n = c from hxc ▸ hc
  refine sub_eq_zero.1 (grassmannianPart_class_eq_zero_of_closedCup_eq_zero hG P ρ n _
    fun M hM e h => ?_)
  have hcup := CupTransfer.isCupProduct_gysinMap (ρ.ambientInclusion n k)
    (isClosed_grassmannianPart ρ n) (isClosed_grassmannianPart ρ (n + 1))
    (CupTransfer.mem_grassmannianPart_succ n) (hγ n) hc hM.1
    (fun z hz => Semipurity.isZero_stalkAb_of_isZeroOn
      (hM.2 ⟨(grassmannianPart ρ n)ᶜ, (isClosed_grassmannianPart ρ n).isOpen_compl⟩
        disjoint_compl_left) (x := z) hz)
    ((isCupProduct_iff_eq_cupLinear hM.1 hM.2 c h _).2 rfl)
  have h₁ : cupLinear hM.1 hM.2 (x n) e h = cupLinear hM.1 hM.2 c e h :=
    (hγ n (e + a) M).1 ((gysinMap_cupLinear hx hM e h).trans
      (((isCupProduct_iff_eq_cupLinear _ _ _ _ _).1 hcup).symm))
  have hx₁ := (isCupProduct_iff_eq_cupLinear hM.1 hM.2 (x n) h _).2 rfl
  have hc₁ := (isCupProduct_iff_eq_cupLinear hM.1 hM.2 c h _).2 h₁
  have hsub : ((Paired.closedCup (x n - c) e).app M).hom h =
      ((Paired.closedCup (x n) e).app M).hom h - ((Paired.closedCup c e).app M).hom h :=
    funext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)
  exact hsub.trans (sub_eq_zero.2 (hx₁.symm.trans hc₁))

end SatakePackage.SatakeTheory

end
