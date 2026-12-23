import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.WordKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FactorKernels
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint

/-!
# The degrees of the kernels of sheaves

Sheaves on the tuples of points with a map of their neighbourhoods act on bundles by kernels, for
all labels of the module.  For a group with a character these kernels may live on the chains that
lose a given degree, and for any group they may have bounded poles.  The colours of words with
irreducible labels have such kernels.

## Main definitions and results

* `MainEquivalence.HasLosses`, `MainEquivalence.HasSheafPoles`: the conditions on the kernels.
* `MainEquivalence.LabelWord.hasLosses_colour`, `MainEquivalence.LabelWord.hasSheafPoles_colour`:
  words with irreducible labels.
* `MainEquivalence.hasLosses_value`, `MainEquivalence.hasSheafPoles_value`: irreducible labels.
* `MainEquivalence.HasSheafPoles.withFactor`: sheaves with a shift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite InfinityCat
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor ClassicalLanglands
open DerivedGeometry.Prestack (isStableCategory_qcoh toPoint point schemeDeRham)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryPoint entryValue nonempty_tuplePoint)

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {B : Prestack k} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {S : representationFamily X B ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hp : S ≫ automorphicFamily.proj k H X = representationFamily.proj X B) {n : ℕ}

section Definitions

variable (M : sheafColours (spreadPrestack X B (Labels.{u} n)))

/-- **The kernels of a sheaf live on the chains that lose the degree `w`**, in the character `W`. -/
def HasLosses (W : FDComod.{u, u} k H) (w : ℤ) : Prop :=
  ∀ {s : ℕ} {e : Fin (n + 1) → Fin s} {𝒦 : sheafColours (spreadPrestack X B (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (_ : IsActionKernel hp hG e 𝒦) {x} (_ : IsField ((labelsActionFibre L e).p.obj x))
    (_ : ¬ VanishesAt (toSkeleton ((toSheafColours _).obj (𝒦.obj M))) x), losesDegree L e W w x

/-- **The kernels of a sheaf have poles of order at most `ν`** in the irreducible representations
with the highest weight `ξ`. -/
def HasSheafPoles (P : Pinning k H Λ) (ξ : Λ) (ν : Fin (n + 1) → ℤ) : Prop :=
  ∀ {s : ℕ} {e : Fin (n + 1) → Fin s} {𝒦 : sheafColours (spreadPrestack X B (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (_ : IsActionKernel hp hG e 𝒦) {V : FDComod.{u, u} k H} (_ : Simple V)
    (_ : P.IsHighestWeight V ξ) {m : ℕ} (b : Module.Basis (Fin m) k V),
    HasKernelPoles (fun j => ∑ i with e i = j, ν i) (FDComod.coeff V b)
      (toSkeleton ((toSheafColours _).obj (𝒦.obj M)))

end Definitions

variable {hG hp} {M N : sheafColours (spreadPrestack X B (Labels.{u} n))} {W : FDComod.{u, u} k H}
  {w : ℤ} {P : Pinning k H Λ} {ξ : Λ} {ν : Fin (n + 1) → ℤ}

omit [IsAlgClosed k] in
theorem HasLosses.of_iso (h : HasLosses hG hp M W w) (i : M ≅ N) : HasLosses hG hp N W w :=
  fun {_ _ 𝒦} h𝒦 {_} hx hf => h h𝒦 hx (Prestack.toSkeleton_eq_toSkeleton_iff.2
    ⟨(toSheafColours _).mapIso (𝒦.mapIso i)⟩ ▸ hf)

theorem HasSheafPoles.of_iso (h : HasSheafPoles hG hp M P ξ ν) (i : M ≅ N) :
    HasSheafPoles hG hp N P ξ ν :=
  fun {_ _ 𝒦} h𝒦 {_} hV hV' {_} b => Prestack.toSkeleton_eq_toSkeleton_iff.2
    ⟨(toSheafColours _).mapIso (𝒦.mapIso i)⟩ ▸ h h𝒦 hV hV' b

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {A : Type u} [CommRing A]
  [HopfAlgebra k A] {Pd : Pinning k A (Module.Dual ℤ Λ)} {η : classifyingPoints k A ⟶ B.obj}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include hH hS

/-- **Sheaves with a shift** have the same poles. -/
theorem HasSheafPoles.withFactor {J : Discrete ℕ ⥤ sheafColours (point k)}
    (hJ : ∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _))
    (hJ' : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
          (toSheafColours Y).obj N)) (h : HasSheafPoles hG hp M P ξ ν) (d : ℕ) :
    HasSheafPoles hG hp (LabelWord.withFactor (J.obj ⟨d⟩) M) P ξ ν :=
  fun {_ _ _} h𝒦 {_} hV hV' {_} b {_} hY hf {_ _} hy => h h𝒦 hV hV' b hY
    (mt (h𝒦.vanishesAt_withFactor_iff hH hS hJ hJ' d M).2 hf) hy

variable [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] (hA : IsReductive k A)
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {G : _}
  (hR : IsRealisation η G) {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱]
  {V : 𝒱ᵒᵖ ⥤ sheafColours B}

include hA hdual hη hL

namespace LabelWord

variable (a : LabelWord x 𝒱) {d : Fin (a.length + 1) → ℤ}

/-- **The colour of a word with irreducible labels** has poles of at most their degrees. -/
theorem hasSheafPoles_colour (h₀ : ∃ U ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ ≤ d 0 ∧
      Nonempty (V.obj (op a.labels.1) ≅ hR.sheaves.obj U))
    (h : ∀ j, ∃ U ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ ≤ d j.succ ∧
      Nonempty (V.obj (op (a.labels.2 j)) ≅ hR.sheaves.obj U)) :
    HasSheafPoles hG hp (a.colour V) P ξ d :=
  fun {_ _ _} h𝒦 {_} _ hV {_} b => a.hasKernelPoles_colour hH hA hdual hη hL hS hR h𝒦 hV b h₀ h

/-- **The colour of a word with irreducible labels**, or labels that are zero, has the sum of their
degrees, for a group with a character. -/
theorem hasLosses_colour (hW : Module.finrank k W = 1) (hW' : FDComod.weightSpace P.torus W ξ = ⊤)
    (h₀ : ∃ U, Nonempty (V.obj (op a.labels.1) ≅ hR.sheaves.obj U) ∧
      ((∃ ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ = d 0) ∨ Subsingleton U))
    (h : ∀ j, ∃ U, Nonempty (V.obj (op (a.labels.2 j)) ≅ hR.sheaves.obj U) ∧
      ((∃ ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ = d j.succ) ∨ Subsingleton U)) :
    HasLosses hG hp (a.colour V) W (∑ j, d j) :=
  fun {_ _ _} h𝒦 {_} hx hf =>
    a.losesDegree_of_not_vanishesAt hH hA hdual hη hL hS hR h𝒦 hW hW' h₀ h hx hf

end LabelWord

variable {p : 𝒱} {d : ℤ}

/-- **The value of an irreducible label** has poles of at most its degree. -/
theorem hasSheafPoles_value (h : ∃ U ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ ≤ d ∧
      Nonempty (V.obj (op p) ≅ hR.sheaves.obj U)) :
    HasSheafPoles hG hp ((V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).obj (op p))
      P ξ fun _ => d :=
  (nonempty_tuplePoint X PUnit).elim fun y =>
    let a : LabelWord (y ≫ entryPoint X ⟨⟩) 𝒱 := ⟨0, (p, Fin.elim0), 𝟙_ _⟩
    HasSheafPoles.of_iso (M := a.colour V) (a.hasSheafPoles_colour hH hS hA hdual hη hL hR
      (d := fun _ => d) h fun j => j.elim0) (ρ_ _)

/-- **The value of an irreducible label**, or of one that is zero, has its degree, for a group with
a character. -/
theorem hasLosses_value (hW : Module.finrank k W = 1) (hW' : FDComod.weightSpace P.torus W ξ = ⊤)
    (h : ∃ U, Nonempty (V.obj (op p) ≅ hR.sheaves.obj U) ∧
      ((∃ ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ = d) ∨ Subsingleton U)) :
    HasLosses hG hp ((V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).obj (op p)) W d :=
  (nonempty_tuplePoint X PUnit).elim fun y =>
    let a : LabelWord (y ≫ entryPoint X ⟨⟩) 𝒱 := ⟨0, (p, Fin.elim0), 𝟙_ _⟩
    have e : ∑ _ : Fin (a.length + 1), d = d := Fin.sum_univ_one _
    HasLosses.of_iso (M := a.colour V) ((congrArg (HasLosses hG hp (a.colour V) W) e).mp
      (a.hasLosses_colour hH hS hA hdual hη hL hR (d := fun _ => d) hW hW' h fun j => j.elim0))
        (ρ_ _)

end MainEquivalence

end
