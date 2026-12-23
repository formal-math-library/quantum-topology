import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GeneratingSections

/-!
# The comparisons of inverse images and pairings are unique

The comparison of inverse images along a composite is fixed on the sections `1 ⊗ m`, and the
comparisons of pairings and the associator of external products on the sections `1 ⊗ φ (m, n)`,
so each is unique as soon as the values of the pairings generate.

## Main results

* `LanglandsSatake.IsPullbackComposition.eq`, `LanglandsSatake.IsPairingPullback.eq`,
  `LanglandsSatake.IsPairingAssociator.eq`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k]

/-- The comparison of inverse images along a composite is unique. -/
theorem IsPullbackComposition.eq {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {hfg : f ≫ g = h}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {γ γ' : transferPullback h M ⟶ transferPullback f (transferPullback g M)}
    (hγ : IsPullbackComposition hfg M γ) (hγ' : IsPullbackComposition hfg M γ') : γ = γ' := by
  subst hfg
  exact ((isGeneratedBy_univ M).transferPullback _).hom_ext fun _ ⟨⟨V, m⟩, _, e⟩ => by
    subst e
    exact (hγ _ V m le_rfl le_rfl).trans (hγ' _ V m le_rfl le_rfl).symm

variable {X Y Z X' Y' Z' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  {p : Z ⟶ X} {q : Z ⟶ Y} {p' : Z' ⟶ X'} {q' : Z' ⟶ Y'}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
  {E' : SheafOfModules.{u} (differentialOperatorSheaf Z')}

/-- The comparison of two pairings is unique when the values of the first generate. -/
theorem IsPairingPullback.eq {F : Z' ⟶ Z} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {φ : DModulePairing p q M N E} {φ' : DModulePairing p' q' M' N' E'}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {θ θ' : transferPullback F E ⟶ E'} (hp : p' ≫ a = F ≫ p) (hq : q' ≫ b = F ≫ q)
    (hE : IsGeneratedBy E (pairingSections φ Set.univ Set.univ))
    (hθ : IsPairingPullback F φ φ' u v θ) (hθ' : IsPairingPullback F φ φ' u v θ') : θ = θ' :=
  (hE.transferPullback F).hom_ext fun _ ⟨_, ⟨⟨U, m⟩, _, ⟨V, n⟩, _, es⟩, e⟩ => by
    subst es e
    have hW : F.left ⁻¹ᵁ (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) ≤
        p'.left ⁻¹ᵁ (a.left ⁻¹ᵁ U) ⊓ q'.left ⁻¹ᵁ (b.left ⁻¹ᵁ V) := fun x hx =>
      ⟨(congrArg (fun g : Z' ⟶ X => g.left x ∈ U) hp).mpr hx.1,
        (congrArg (fun g : Z' ⟶ Y => g.left x ∈ V) hq).mpr hx.2⟩
    exact (hθ _ U V m n le_rfl hW).trans (hθ' _ U V m n le_rfl hW).symm

variable {A B C P Q R L : Over (Spec (CommRingCat.of k))} [Smooth L.hom]
  {pA : P ⟶ A} {pB : P ⟶ B} {qP : R ⟶ P} {qC : R ⟶ C} {rB : Q ⟶ B} {rC : Q ⟶ C}
  {sA : L ⟶ A} {sQ : L ⟶ Q}
  {MA : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {MB : SheafOfModules.{u} (differentialOperatorSheaf B)}
  {MC : SheafOfModules.{u} (differentialOperatorSheaf C)}
  {EP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {ER : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {EQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {EL : SheafOfModules.{u} (differentialOperatorSheaf L)}

/-- The associator of external products is unique when the values of the pairings generate. -/
theorem IsPairingAssociator.eq {F : R ⟶ L} {φ : DModulePairing pA pB MA MB EP}
    {ψ : DModulePairing qP qC EP MC ER} {φ' : DModulePairing rB rC MB MC EQ}
    {ψ' : DModulePairing sA sQ MA EQ EL} {θ θ' : transferPullback F EL ⟶ ER}
    (hA : qP ≫ pA = F ≫ sA) (hB : qP ≫ pB = F ≫ sQ ≫ rB) (hC : qC = F ≫ sQ ≫ rC)
    (hψ' : IsGeneratedBy EL (pairingSections ψ' Set.univ Set.univ))
    (hφ' : IsGeneratedBy EQ (pairingSections φ' Set.univ Set.univ))
    (hθ : IsPairingAssociator F φ ψ φ' ψ' θ) (hθ' : IsPairingAssociator F φ ψ φ' ψ' θ') :
    θ = θ' :=
  ((IsGeneratedBy.pairing ψ' (isGeneratedBy_univ MA) hφ' hψ').transferPullback F).hom_ext
    fun _ ⟨_, ⟨⟨U, m⟩, _, ⟨_, _⟩, ⟨⟨V, n⟩, _, ⟨V', l⟩, _, et⟩, es⟩, e⟩ => by
      cases et
      subst es e
      have hW : F.left ⁻¹ᵁ (sA.left ⁻¹ᵁ U ⊓ sQ.left ⁻¹ᵁ (rB.left ⁻¹ᵁ V ⊓ rC.left ⁻¹ᵁ V')) ≤
          qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U ⊓ pB.left ⁻¹ᵁ V) ⊓ qC.left ⁻¹ᵁ V' := fun x hx =>
        ⟨⟨(congrArg (fun g : R ⟶ A => g.left x ∈ U) hA).mpr hx.1,
          (congrArg (fun g : R ⟶ B => g.left x ∈ V) hB).mpr hx.2.1⟩,
          (congrArg (fun g : R ⟶ C => g.left x ∈ V') hC).mpr hx.2.2⟩
      exact (hθ _ U V V' m n l le_rfl hW).trans (hθ' _ U V V' m n l le_rfl hW).symm

end SatakePackage.LanglandsSatake

end
