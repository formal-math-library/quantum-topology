import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.SatakeTheory.Package.Comodule.Tannaka.Forgetful
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelClassPart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LowestWeightLine
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.RhoDegree

/-!
# The class of lowest degree of an irreducible object

A pinned equivalence takes a vector of weight `l` to a class of degree `⟨2ρ, l⟩` of any level, and
every class of that degree to a combination of such vectors. So for an irreducible representation
of highest weight `μ` the classes of degree `-⟨2ρ, μ⟩` of a level form a line, the one of the
lowest vectors, and there are none in lower degrees.

## Main results

* `SatakeTheory.exists_levelClass_eq_of_mem_weightSpace`
* `SatakeTheory.mem_biSup_weightSpace_levelClass`
* `SatakeTheory.exists_lowest_levelClass`: the line of lowest degree.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {P : Pinning k H X}
  {φ : Hd →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ X)} {e₀ : PointDerivation k Hd}
  {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [BraidedCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Monoidal]
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c φ e₀ S β)
  (V : FDComod k Hd) {n : ℕ}
  (hn : StableSystem.start (S.obj V).obj ≤ n)

include hG hγ hwt hS

/-- **A weight vector is a class of the level**, in the degree of the value of its weight at
`2ρ`. -/
theorem exists_levelClass_eq_of_mem_weightSpace {l : Module.Dual ℤ X} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V l) :
    ∃ h, (β.hom.app V).hom (levelClass ρ γ P.toBorelTorus (S.obj V) hn (l P.twoRho) h) = v := by
  rw [← hS.map_weight V l] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  have hz' : z ∈ (ρ.cohomologyGrading P.toBorelTorus γ).part (S.obj V) (l P.twoRho) := by
    rw [← biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ (S.obj V) (l P.twoRho)]
    refine Submodule.mem_iSup_of_mem l.toAddMonoidHom (Submodule.mem_iSup_of_mem rfl ?_)
    exact hwt _ _ ▸ hz
  rw [← range_levelClass hγ (S.obj V) hn] at hz'
  obtain ⟨h, rfl⟩ := hz'
  exact ⟨h, rfl⟩

/-- **A class of degree `e` of the level is a combination of vectors of the weights of value `e`
at `2ρ`.** -/
theorem mem_biSup_weightSpace_levelClass (e : ℤ)
    (h : (pointPushforward (ρ.latticeAmbient n k) e).obj
      (StableSystem.obj (S.obj V).obj n)) :
    (β.hom.app V).hom (levelClass ρ γ P.toBorelTorus (S.obj V) hn e h) ∈
      ⨆ (l : Module.Dual ℤ X) (_ : l P.twoRho = e), FDComod.weightSpace φ V l := by
  have hmem : levelClass ρ γ P.toBorelTorus (S.obj V) hn e h ∈
      ⨆ (l : X →+ ℤ) (_ : l P.twoRho = e),
        ρ.closureWeightPart P.toBorelTorus γ (S.obj V) l := by
    rw [biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ (S.obj V) e,
      ← range_levelClass hγ (S.obj V) hn]
    exact ⟨h, rfl⟩
  refine SetLike.le_def.1 ?_ (Submodule.mem_map_of_mem (f := (β.hom.app V).hom) hmem)
  simp only [Submodule.map_iSup]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l.toIntLinearMap hl (le_of_eq ?_)
  rw [← hwt, ← hS.map_weight V l.toIntLinearMap]
  rfl

omit [ConnectedSpace (PrimeSpectrum H)] hG [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [BraidedCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Monoidal] [S.Braided] hwt hS in
/-- Classes of a level that give the same vector are equal. -/
theorem eq_of_app_levelClass_eq {e : ℤ}
    {h h' : (pointPushforward (ρ.latticeAmbient n k) e).obj
      (StableSystem.obj (S.obj V).obj n)}
    (heq : (β.hom.app V).hom (levelClass ρ γ P.toBorelTorus (S.obj V) hn e h) =
      (β.hom.app V).hom (levelClass ρ γ P.toBorelTorus (S.obj V) hn e h')) : h = h' :=
  injective_levelClass hγ (S.obj V) hn e ((β.app V).toLinearEquiv.injective heq)

variable [ConnectedSpace (PrimeSpectrum Hd)] [Algebra.FiniteType k Hd] {ι : Type u} [Fintype ι]
  {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base} {Pd : Pinning k Hd (Module.Dual ℤ X)}

omit [ConnectedSpace (PrimeSpectrum H)] hG hγ hwt hS in
/-- The degree of a weight for the dual datum is its value at `2ρ`. -/
theorem apply_twoRho_eq_of_evalDegree (hev : evalDegree k P.twoRho = twoRhoCheckMap k b)
    (l : Module.Dual ℤ X) : l P.twoRho = R.toLinearMap l b.flip.twoRho :=
  Int.cast_injective (α := k) (DFunLike.congr_fun hev l)

/-- **The line of lowest degree.** For an irreducible representation of highest weight `μ` the
classes of degree `-⟨2ρ, μ⟩` of a level are the multiples of one non-zero class, whose vector is
of weight `ν`, the lowest, and the classes of lower degree are zero. -/
theorem exists_lowest_levelClass (hGd : IsReductive k Hd) (hR : Pd.HasBasedRootDatum R b)
    (hev : evalDegree k P.twoRho = twoRhoCheckMap k b) (hφ : φ = Pd.torus) [Simple V]
    {μ : Module.Dual ℤ X} (hμ : Pd.IsHighestWeight V μ) :
    ∃ (ν : Module.Dual ℤ X) (v : V)
      (h : (pointPushforward (ρ.latticeAmbient n k) (-μ P.twoRho)).obj
        (StableSystem.obj (S.obj V).obj n)),
      v ≠ 0 ∧ h ≠ 0 ∧ v ∈ FDComod.weightSpace Pd.torus V ν ∧ ν P.twoRho = -μ P.twoRho ∧
      (β.hom.app V).hom (levelClass ρ γ P.toBorelTorus (S.obj V) hn (-μ P.twoRho) h) = v ∧
      (∀ h', ∃ a : k, a • h = h') ∧
      ∀ e < -μ P.twoRho, Subsingleton ((pointPushforward (ρ.latticeAmbient n k) e).obj
        (StableSystem.obj (S.obj V).obj n)) := by
  subst hφ
  obtain ⟨ν, v, hv0, hv, hν, hline, hmin⟩ := exists_lowestWeight hGd hR hμ
  have hd := apply_twoRho_eq_of_evalDegree hev
  have hνe : ν P.twoRho = -μ P.twoRho := by rw [hd, hd, hν]
  obtain ⟨h, hh⟩ : ∃ h, (β.hom.app V).hom
      (levelClass ρ γ P.toBorelTorus (S.obj V) hn (-μ P.twoRho) h) = v :=
    hνe ▸ exists_levelClass_eq_of_mem_weightSpace hG hγ hwt hS V hn hv
  refine ⟨ν, v, h, hv0, fun h0 => hv0 ?_, hv, hνe, hh, fun h' => ?_, fun e he => ?_⟩
  · rw [← hh, h0, map_zero, map_zero]
    rfl
  · have hmem : (β.hom.app V).hom (levelClass ρ γ P.toBorelTorus (S.obj V) hn _ h') ∈
        FDComod.weightSpace Pd.torus V ν := by
      refine SetLike.le_def.1 (iSup₂_le fun l hl => ?_)
        (mem_biSup_weightSpace_levelClass hG hγ hwt hS V hn (-μ P.twoRho) h')
      by_cases hl0 : FDComod.weightSpace Pd.torus V l = ⊥
      · exact hl0 ▸ bot_le
      rw [(hmin l hl0).2 (by rw [← hd, ← hd, hl, hνe])]
    obtain ⟨a, ha⟩ := hline _ hmem
    refine ⟨a, eq_of_app_levelClass_eq (β := β) hγ V hn ?_⟩
    rw [map_smul, map_smul, hh]
    exact ha
  · have hle : (⨆ (l : Module.Dual ℤ X) (_ : l P.twoRho = e),
        FDComod.weightSpace Pd.torus V l) ≤ (⊥ : Submodule k V) := iSup₂_le fun l hl => by
      by_contra hl0
      have := (hmin l fun hb => hl0 hb.le).1
      rw [← hd, ← hd, hl, hνe] at this
      omega
    have hzero : ∀ h', (β.hom.app V).hom
        (levelClass ρ γ P.toBorelTorus (S.obj V) hn e h') = (0 : V) := fun h' =>
      (Submodule.mem_bot k).1 (hle (mem_biSup_weightSpace_levelClass hG hγ hwt hS V hn e h'))
    exact ⟨fun a b => eq_of_app_levelClass_eq (β := β) hγ V hn ((hzero a).trans (hzero b).symm)⟩

end SatakePackage.SatakeTheory

end
