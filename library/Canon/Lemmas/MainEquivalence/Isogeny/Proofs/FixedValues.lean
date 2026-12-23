import Canon.Lemmas.MainEquivalence.CentralCharacters.CellDatum
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.KernelPoints
import Canon.Lemmas.MainEquivalence.CentralCharacters.Types
import Canon.Lemmas.MainEquivalence.CentralCharacters.TypesAlong
import Canon.Lemmas.MainEquivalence.Groups.Adjoint

/-!
# The kernel of an isogeny fixes the values at lifted local systems

Let `F` be the kernel of an isogeny `G → G₂`.  It lies in the centre of `G` and acts on the vacuum
object.  The type of a local system that lifts to the dual group of `G₂` is a character of `G₂`.  So
`F` fixes the values there, if the characters of the centre that live there are powers of the type.

## Main definitions and results

* `SatakeTheory.MainEquivalence.LanglandsDatum.fixedValues`: the values that a central subgroup fixes.
* `SatakeTheory.MainEquivalence.fixedValues_eq_top`: the kernel of an isogeny fixes the values at the
  local systems that lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack MonoidalCategory HopfAlgebra
  AlgebraicGeometry.SchemeTorsor CategoryTheory.Triangulated
open scoped MonObj IsMulCommutative
open _root_.MainEquivalence (IsIsogeny)

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

section Isotypic

variable {C : Type*} [Category* C] [Preadditive C] {k : Type*} [Field k] [IsAlgClosed k]
  [CharZero k] [Linear k C] {F : Type*} [CommGroup F] [Finite F] (ρ : F →* CatCenter C)

/-- An element fixes a map if the characters whose projectors do not kill the map are trivial at the
element. -/
theorem app_comp_eq_self {M N : C} {a : M ⟶ N} {z : F}
    (h : ∀ χ : F →* kˣ, (centreAverage k (twistAction ρ χ)).app M ≫ a ≠ 0 → χ z = 1) :
    (ρ z).app M ≫ a = a := by
  have := Fintype.ofFinite (F →* kˣ)
  have h₁ : ∑ χ : F →* kˣ, (centreAverage k (twistAction ρ χ)).app M ≫ a = a := by
    have h₁ := congrArg (fun β : CatCenter C => β.app M ≫ a)
      (sum_centreAverage_twistAction (k := k) ρ)
    simp only [finsum_eq_sum_of_fintype] at h₁
    rw [show (∑ ψ, centreAverage k (twistAction ρ ψ)).app M =
      ∑ ψ, (centreAverage k (twistAction ρ ψ)).app M from NatTrans.app_sum _ _ _,
      Preadditive.sum_comp] at h₁
    exact h₁.trans (Category.id_comp _)
  conv_lhs => rw [← h₁, Preadditive.comp_sum]
  refine .trans (Finset.sum_congr rfl fun χ _ => ?_) h₁
  have h₂ := congrArg (fun β : CatCenter C => β.app M ≫ a)
    ((mul_comm _ _).trans (centreAverage_mul k (twistAction ρ χ) z))
  simp only [CatCenter.mul_app, Category.assoc, twistAction_app, Linear.smul_comp] at h₂
  by_cases h₀ : (centreAverage k (twistAction ρ χ)).app M ≫ a = 0
  · rw [h₀, Limits.comp_zero]
  · rwa [h χ h₀, Units.val_one, inv_one, one_smul] at h₂

end Isotypic

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd)

/-- The values that a central subgroup fixes. -/
def LanglandsDatum.fixedValues {F : Over (Spec (CommRingCat.of k))} [GrpObj F]
    {j : F ⟶ hopfGroup k H} [IsMonHom j] (hj : IsCentralPoint j) (N : D.Sheaves) (i : ℤ) :
    Submodule k (D.Value N i) where
  carrier := {a | ∀ z, (centralAction hj (fun z => bunCentre_mem_lineStabiliser hj z D.isDetLine)
    z).app D.vacuum ≫ a = a}
  zero_mem' _ := Limits.comp_zero
  add_mem' ha hb z := by rw [Preadditive.comp_add, ha, hb]
  smul_mem' c a ha z := by rw [Linear.comp_smul, ha]

variable [Algebra.FiniteType k Hd]
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} (hZ : IsCentralPoint (centreMap P))

/-- A point of the centre fixes the values at a local system if the characters that live there are
trivial at the point. -/
theorem LanglandsDatum.centreAction_app_comp_eq_self [Finite (CentrePoints P)]
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {z : CentrePoints P}
    (h : ∀ χ, ¬ D.IsKilledAt f (D.projector hZ χ) A → χ z = 1) {N : D.Sheaves}
    (hN : pointImages D.LS (localSystemPoint f A).pt N) (i : ℤ) (a : D.Value N i) :
    (D.centreAction hZ z).app D.vacuum ≫ a = a :=
  app_comp_eq_self _ fun χ hχ => h χ fun h' => hχ (h' N hN i a)

variable [ConnectedSpace (PrimeSpectrum Hd)] {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₂ : Type u}
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {P₂ : Pinning k H₂ Λ₂}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {φ : H₂ →ₐc[k] H} {g : Λ₂ →+ Λ} {φd : Hd →ₐc[k] Hd₂}

/-- **The kernel of an isogeny fixes the values** at the local systems that lift, if each character
that lives there is a power of the type. -/
theorem fixedValues_eq_top (hGd : IsReductive k Hd) (hGd₂ : IsReductive k Hd₂)
    (h : IsIsogeny P P₂ φ g) (hd : IsIsogeny Pd₂ Pd φd g.toIntLinearMap.dualMap.toAddMonoidHom)
    (hj : IsCentralPoint (kernelInclusion P g)) [Finite (CentrePoints P)] {a : Reduction φd X}
    (ha : Function.Bijective (algebraMap k a.small.toBunPoint.algebra))
    (hlive : ∀ {J : Type u} [Finite J]
      {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base} {x : Λ}
      {χ : CentrePoints P →* kˣ}, IsCellDatumOf Pd.toBorelTorus C b → HasType b a.bundle x →
        ¬ D.IsKilledAt f (D.projector hZ χ) a.bundle → ∃ n : ℤ, χ = centreCharacter P x ^ n)
    {N : D.Sheaves} (hN : IsPointSheaf D.LS (localSystemPoint f a.bundle).pt N) (i : ℤ) :
    D.fixedValues hj N i = ⊤ := by
  obtain ⟨J, _, C, b, hC⟩ := exists_isCellDatumOf hGd Pd.toBorelTorus
  obtain ⟨J₂, _, C₂, b₂, hC₂⟩ := exists_isCellDatumOf hGd₂ Pd₂.toBorelTorus
  obtain ⟨w, hw⟩ := exists_hasType hC₂ hGd₂ ha
  obtain ⟨G, adj, e⟩ := hN
  refine eq_top_iff.2 fun v _ z => ?_
  obtain ⟨z', hz, hz'⟩ := exists_centralAction_eq D h.simpleRoots_subset hj hZ z
  rw [hz']
  refine D.centreAction_app_comp_eq_self hZ (fun χ hχ => ?_) ⟨G, adj, _, e⟩ i v
  obtain ⟨n, rfl⟩ := hlive hC (hw.of_small hGd hGd₂ hd hC hC₂) hχ
  have h₀ := DFunLike.congr_fun (pointCharacter_add (k := k) (0 : Λ ⧸ g.range) 0) z
  rw [add_zero, MonoidHom.mul_apply, left_eq_mul] at h₀
  have hw₀ : ((g w : Λ) : Λ ⧸ g.range) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨w, rfl⟩
  rw [MonoidHom.zpow_apply, hz, hw₀, h₀, one_zpow]

end SatakeTheory.MainEquivalence

end
