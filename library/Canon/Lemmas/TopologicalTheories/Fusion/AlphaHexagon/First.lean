/-
The first hexagon law of a central homomorphism for alpha induction.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.AlphaHTA1
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.ImageCells
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.PassJoin
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.Regular
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.JoinUnit
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HexagonEnd

/-!
# The first hexagon law of alpha induction

For passings that pass module transformations by their comparisons and tensor products by unitors,
comparisons of the half-braidings that commute two actions and join them respect the first
hexagonators.

* `FarTopology.Fusion.respectsFirstHexagon_alphaPseudo`: the law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- Two equal 2-morphisms between composites of three read as each other along identities. -/
theorem core_readsRefl₃ {D : Type*} [Bicategory D] {p q r t q' r' : D} {f : p ⟶ q} {g : q ⟶ r}
    {h : r ⟶ t} {f' : p ⟶ q'} {g' : q' ⟶ r'} {h' : r' ⟶ t} {K K₀ : f ≫ g ≫ h ⟶ f' ≫ g' ≫ h'}
    (e : K = K₀) :
    Reads K (readComp (Iso.refl f) (readComp (Iso.refl g) (Iso.refl h)))
      (readComp (Iso.refl f') (readComp (Iso.refl g') (Iso.refl h'))) K₀ := by
  subst e
  simp [Reads, readComp]

/-- The unitors of a monoidality cell are the cell between two bracketings. -/
theorem passTensorCell_eq_middleUnit {D : Type*} [Bicategory D] {o p r : D} (f : o ⟶ p)
    (g : p ⟶ r) : passTensorCell f g = middleUnit f g := by
  simp only [passTensorCell, middleUnit]
  bicategory

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a₀ : e ⟶ e}
  {μ : a₀ ≫ a₀ ⟶ a₀} {η : 𝟙 e ⟶ a₀}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- An image of a hexagonator at a point, inverted. -/
theorem reads_actHexR_inv (a b d : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin
    Reads (cellApp k A ((α.mapComp₃ _ _ _).symm ≪≫
        α.map₂Iso (Br.hexagonators.hexR a b d).symm ≪≫ α.mapComp₃ _ _ _).hom m)
      (readComp (Iso.refl (A.actHom (MB.tensorHom (Br.braiding.bApp a b) (𝟙 d)) (𝟙 m)))
        (readComp (Iso.refl (A.actHom (MB.assocApp b a d) (𝟙 m)))
          (Iso.refl (A.actHom (MB.tensorHom (𝟙 b) (Br.braiding.bApp a d)) (𝟙 m)))))
      (readComp (Iso.refl (A.actHom (MB.assocApp a b d) (𝟙 m)))
        (readComp (Iso.refl (A.actHom (Br.braiding.bApp a (MB.tensorObj b d)) (𝟙 m)))
          (Iso.refl (A.actHom (MB.assocApp b d a) (𝟙 m)))))
      (actHexR A Br.hexagonators a b d m).inv := by
  intro A α
  refine core_readsRefl₃ ?_
  rw [cellApp_alphaPseudo_mapIso3, mapIso3_symm]
  rfl

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
set_option maxHeartbeats 1000000 in
-- The cells of both pastings are unified with their readings.
/-- **Alpha induction respects the first hexagonators.** -/
theorem respectsFirstHexagon_alphaPseudo
    {χ : Bicategory.Equivalence
      (((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).prod
          (alphaPseudo Br.hexagonators k hlin)).comp
        (OppEnd.monoidal k (algModule MB μ η)).tensor)
      (MB.tensor.comp (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin))}
    {ι : Bicategory.Equivalence (OppEnd.monoidal k (algModule MB μ η)).tensorUnit.unit
      ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj MB.tensorUnit.unit)}
    {ω : ∀ x y z, TensorComparison.AssocCell χ.hom x y z}
    {ωn : TensorComparison.AssocCellNatural χ.hom ω}
    {γ : ∀ x, TensorComparison.LeftUnitCell χ.hom ι.hom x}
    {γn : TensorComparison.LeftUnitCellNatural χ.hom ι.hom γ}
    {δ : ∀ x, TensorComparison.RightUnitCell χ.hom ι.hom x}
    {δn : TensorComparison.RightUnitCellNatural χ.hom ι.hom δ}
    {ht₁ : TensorComparison.HTA1 χ.hom ω MB.pentagonator
      (OppEnd.monoidal k (algModule MB μ η)).pentagonator}
    {ht₂ : TensorComparison.HTA2 χ.hom ι.hom ω γ δ MB.twoUnitors
      (OppEnd.monoidal k (algModule MB μ η)).twoUnitors}
    (hχ : JoinSquares Br.hexagonators k hlin χ.hom)
    (hpair : ∀ x y, IsPairing Br.hexagonators k hlin x y (χ.hom.app (x, y)))
    (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      (hχ.readSource x y z m) (hχ.readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom)
    (h : ∀ b, TwoHalfBraiding (OppEnd.monoidal k (algModule MB μ η))
      ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj b))
    (hh : ∀ x, IsPassing Br.hexagonators k hlin x (h x).app)
    (hn : ∀ x, HasPassingSquares (hh x) (h x).squares)
    (hR : ∀ x, HasPassingMonoidality (hh x) (h x).monoidality)
    (u : ∀ b b', (h b).app ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj b') ≫
      χ.hom.app (b', b) ≅ χ.hom.app (b, b') ≫
        (alphaPseudo Br.hexagonators k hlin).map (Br.braiding.bApp b b'))
    (hu : ∀ x y m, cellApp k (algModule MB μ η) (u x y).hom m ≍
      (commuteJoin (algModule MB μ η) Br.braiding x y m).hom) :
    RespectsFirstHexagon Br
      { toPseudofunctor := alphaPseudo Br.hexagonators k hlin, χ := χ, ι := ι, ω := ω,
        ω_naturality := ωn, γ := γ, γ_naturality := γn, δ := δ, δ_naturality := δn,
        hta1 := ht₁, hta2 := ht₂ }
      h u := by
  intro a b d
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  let A := algModule MB μ η
  have hU : ∀ x y n, Reads (cellApp k A (u x y).hom n)
      (readComp ((hh x).appIso _ n) (hχ.appIso y x n))
      (readComp (hχ.appIso x y n) (Iso.refl _)) (commuteJoin A Br.braiding x y n).hom :=
    fun x y n => core_reads_heqComp _ _ _ (hu x y n)
  unfold centralHexagonA centralHexagonB
  exact OppEnd.firstHexagon_of_readings k A m (χ.hom.app (a, b)) (χ.hom.app (b, a))
    (χ.hom.app (b, d)) (χ.hom.app (a, d)) (χ.hom.app (d, a))
    (χ.hom.app (MB.tensorObj a b, d)) (χ.hom.app (a, MB.tensorObj b d))
    (χ.hom.app (MB.tensorObj b a, d)) (χ.hom.app (b, MB.tensorObj a d))
    (χ.hom.app (b, MB.tensorObj d a)) (χ.hom.app (MB.tensorObj b d, a))
    _ _ ((h a).app _) ((h a).app _) ((h a).app _) ((h a).app _)
    _ (ω a b d) (u a (MB.tensorObj b d)) _ (ω b d a) _ (u a b) (ω b a d) _ (u a d)
    ((h a).monoidality _ _)
    (hχ.appIso a b (A.actObj d m)) (hχ.appIso b a (A.actObj d m)) (hχ.appIso b d m)
    (hχ.appIso b d (A.actObj a m)) (hχ.appIso a d m) (hχ.appIso d a m)
    (hχ.appIso _ d m) (hχ.appIso a _ m) (hχ.appIso _ d m) (hχ.appIso b _ m) (hχ.appIso b _ m)
    (hχ.appIso _ a m)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (Iso.refl _)
    ((hh a).appIso _ (A.actObj d m)) ((hh a).appIso _ m) ((hh a).appIso _ m) ((hh a).appIso _ m)
    (actHexR A Br.hexagonators a b d m).symm (joinCell A a b d m)
    (commuteJoin A Br.braiding a (MB.tensorObj b d) m)
    (pairComparison A Br.hexagonators a b d m) (joinCell A b d a m)
    (actInvIdNat A (Br.braiding.bApp a b) d m)
    (commuteJoin A Br.braiding a b (A.actObj d m)) (joinCell A b a d m)
    (actInvMidNat A b (Br.braiding.bApp a d) m) (commuteJoin A Br.braiding a d m)
    (reads_actHexR_inv a b d m) (core_readsUnitor (hω a b d m)) (hU a _ m)
    (reads_squares_pairing (hh a) (hn a) (hpair b d) m) (core_readsUnitor (hω b d a m))
    (hχ.reads_idRight (Br.braiding.bApp a b) d m) (hU a b _) (core_readsUnitor (hω b a d m))
    (hχ.reads_idLeft b (Br.braiding.bApp a d) m) (hU a d m)
    ((hR a _ _ m).of_eq rfl (passTensorCell_eq_middleUnit _ _))
    (pairComparison_hexagon A Br.hexagonators a b d m)

end FarTopology.Fusion

end
