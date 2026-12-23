import Canon.Lemmas.Algebra.Homology.BiexactTotal
import Canon.Lemmas.Homology.MapBifunctorMap
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.BifunctorComparison
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Localization.Prod

/-!
# Total complexes as functors of pairs of complexes

The total complexes of an additive functor of two variables form a functor of pairs of complexes.
If it keeps quasi-isomorphisms, it passes to derived categories.

## Main definitions and results

* `SatakeTheory.totalPairs`: the functor of pairs.
* `SatakeTheory.totalPairsIso`, `SatakeTheory.nonempty_comp_iso_totalPairs`: total complexes of functors
  that agree, possibly after a fully faithful functor.
* `SatakeTheory.derivedPairs`, `SatakeTheory.derivedPairsFactors`: the functor of derived categories.
* `SatakeTheory.isInvertedBy_totalPairs`: it exists for a functor that is exact in both variables.
-/

universe w w' w'' u

open CategoryTheory Limits HomologicalComplex
open ComplexShape (up)

noncomputable section

namespace SatakeTheory

section

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The total complexes of a functor of two variables, as a functor of pairs of complexes. -/
def totalPairs : CochainComplex C₁ ℤ × CochainComplex C₂ ℤ ⥤ CochainComplex D ℤ where
  obj K := mapBifunctor K.1 K.2 F (up ℤ)
  map φ := mapBifunctorMap φ.1 φ.2 F (up ℤ)
  map_id K := mapBifunctorMap_id F (up ℤ) K.1 K.2
  map_comp φ ψ := mapBifunctorMap_comp F (up ℤ) φ.1 ψ.1 φ.2 ψ.2

end

section

variable {C₁ C₂ D C₁' C₂' D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* C₁']
  [Category* C₂'] [Category* D'] [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  [Preadditive C₁'] [Preadditive C₂'] [Preadditive D']
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {F' : C₁' ⥤ C₂' ⥤ D'} [F'.Additive] [∀ X, (F'.obj X).Additive]
  {G₁ : C₁ ⥤ C₁'} [G₁.Additive] {G₂ : C₂ ⥤ C₂'} [G₂.Additive] {H : D ⥤ D'} [H.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ D' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (τ : G₁ ⋙ F' ⋙ (Functor.whiskeringLeft _ _ _).obj G₂ ⟶
    F ⋙ (Functor.whiskeringRight _ _ _).obj H) (hτ : ∀ A B, IsIso ((τ.app A).app B))

/-- If `F' (G₁ a) (G₂ b)` agrees with `H (F a b)`, so do the total complexes. -/
def totalPairsIso : (G₁.mapHomologicalComplex (up ℤ)).prod (G₂.mapHomologicalComplex (up ℤ)) ⋙
      totalPairs F' ≅ totalPairs F ⋙ H.mapHomologicalComplex (up ℤ) :=
  have := fun A B => isIso_totalComparison τ A B fun _ _ => hτ _ _
  let e A B := asIso (totalComparison τ A B)
  NatIso.ofComponents (fun K => e K.1 K.2) fun φ => totalComparison_naturality τ φ.1 φ.2

end

section

variable {C₁ C₂ D E : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* E]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] [Preadditive E]
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {T : E ⥤ E ⥤ E} [T.Additive] [∀ X, (T.obj X).Additive]
  {G₁ : C₁ ⥤ E} [G₁.Additive] {G₂ : C₂ ⥤ E} [G₂.Additive] {H : D ⥤ E} [H.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- Let `m` be a functor of pairs of certain complexes that is given by total complexes of `T`.  If
`T (G₁ a) (G₂ b)` agrees with `H (F a b)` for a fully faithful functor `H`, then `m` takes complexes
that are given by `G₁` and `G₂` to total complexes of `F`. -/
theorem nonempty_comp_iso_totalPairs [H.Full] [H.Faithful]
    (τ : G₁ ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj G₂ ⟶
      F ⋙ (Functor.whiskeringRight _ _ _).obj H) (hτ : ∀ A B, IsIso ((τ.app A).app B))
    {K₁ K₂ K₃ : Type*} [Category* K₁] [Category* K₂] [Category* K₃]
    {m : K₃ × K₃ ⥤ K₃} {j : K₃ ⥤ CochainComplex E ℤ}
    (hm : Nonempty (m ⋙ j ≅ j.prod j ⋙ totalPairs T)) {c : K₃ ⥤ CochainComplex D ℤ}
    (hc : c ⋙ H.mapHomologicalComplex (up ℤ) ≅ j) {a : K₁ ⥤ CochainComplex C₁ ℤ} {r : K₁ ⥤ K₃}
    (hr : r ⋙ j ≅ a ⋙ G₁.mapHomologicalComplex (up ℤ)) {b : K₂ ⥤ CochainComplex C₂ ℤ}
    {s : K₂ ⥤ K₃} (hs : s ⋙ j ≅ b ⋙ G₂.mapHomologicalComplex (up ℤ)) :
    Nonempty ((r.prod s ⋙ m) ⋙ c ≅ a.prod b ⋙ totalPairs F) :=
  hm.map fun i =>
    let e₁ : (r.prod s ⋙ m) ⋙ j ≅ (r ⋙ j).prod (s ⋙ j) ⋙ totalPairs T :=
      Functor.isoWhiskerLeft (r.prod s) (G := m ⋙ j) (H := j.prod j ⋙ totalPairs T) i
    let e₂ : (a ⋙ G₁.mapHomologicalComplex (up ℤ)).prod (b ⋙ G₂.mapHomologicalComplex (up ℤ)) ⋙
        totalPairs T ≅ (a.prod b ⋙ totalPairs F) ⋙ H.mapHomologicalComplex (up ℤ) :=
      Functor.isoWhiskerLeft (a.prod b) (H := totalPairs F ⋙ H.mapHomologicalComplex (up ℤ))
        (totalPairsIso τ hτ)
    ((Functor.FullyFaithful.ofFullyFaithful
      (H.mapHomologicalComplex (up ℤ))).whiskeringRight _).preimageIso
        (Functor.isoWhiskerLeft (r.prod s ⋙ m) hc ≪≫ e₁ ≪≫
          Functor.isoWhiskerRight (NatIso.prod hr hs) (totalPairs T) ≪≫ e₂)

end

section Derived

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁] [Abelian C₂]
  [Abelian D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)] [HasDerivedCategory.{w} D]

/-- Total complexes keep quasi-isomorphisms if exact functors to modules that reflect isomorphisms
make the functor exact in both variables. -/
theorem isInvertedBy_totalPairs {κ : Type*} {R : Type*} [Ring R] {G : κ → D ⥤ ModuleCat.{u} R}
    [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
    [∀ i, PreservesFiniteColimits (G i)]
    [∀ i, ∀ J : Type, PreservesColimitsOfShape (Discrete J) (G i)]
    [∀ L : HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    [∀ i a, (F.obj a ⋙ G i).PreservesHomology] [∀ i b, (F.flip.obj b ⋙ G i).PreservesHomology]
    (hG : JointlyReflectIsomorphisms G) :
    ((quasiIso C₁ (up ℤ)).prod (quasiIso C₂ (up ℤ))).IsInvertedBy
      (totalPairs F ⋙ DerivedCategory.Q) := by
  rintro ⟨K, L⟩ ⟨K', L'⟩ ⟨φ, ψ⟩ ⟨hφ, hψ⟩
  have h₁ : QuasiIso φ := (mem_quasiIso_iff φ).1 hφ
  have h₂ : QuasiIso ψ := (mem_quasiIso_iff ψ).1 hψ
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (CochainComplex.quasiIso_mapBifunctorMap_of_detect inferInstance inferInstance F G
      (fun f h => (hG.quasiIso_iff f).2 h) φ ψ)

variable [HasDerivedCategory.{w'} C₁] [HasDerivedCategory.{w''} C₂]
  (hF : ((quasiIso C₁ (up ℤ)).prod (quasiIso C₂ (up ℤ))).IsInvertedBy
    (totalPairs F ⋙ DerivedCategory.Q))

/-- The functor of derived categories of a functor of two variables whose total complexes keep
quasi-isomorphisms. -/
def derivedPairs : DerivedCategory C₁ × DerivedCategory C₂ ⥤ DerivedCategory D :=
  Localization.lift (totalPairs F ⋙ DerivedCategory.Q) hF
    (DerivedCategory.Q.prod DerivedCategory.Q)

/-- It is given by total complexes. -/
def derivedPairsFactors : DerivedCategory.Q.prod DerivedCategory.Q ⋙ derivedPairs F hF ≅
    totalPairs F ⋙ DerivedCategory.Q :=
  Localization.fac _ _ _

end Derived

end SatakeTheory

end
