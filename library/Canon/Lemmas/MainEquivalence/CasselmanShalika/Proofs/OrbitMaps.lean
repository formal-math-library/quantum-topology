import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.PartTriangle

/-!
# Crystals on a locally closed part that have no maps to crystals that vanish there

Let a crystal vanish off a locally closed part, and let it have no maps to crystals that vanish on
this part.  Then its maps to any crystal are seen on the part.

## Main results

* `SatakeTheory.MainEquivalence.bijective_hoPullback_map_of_subsingleton`: crystals on a prestack.
* `SatakeTheory.MainEquivalence.bijective_colourPullback_orbitPoint`: crystals on a Whittaker orbit.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
  HopfAlgebra LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open LanglandsSpectral (sheafColours toSheafColours colourPullback sheafTensor
  isSymmetricMonoidalFunctor_pullback)
open SatakeTheory.OneLabel (ZeroOver framedChains)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {S O S' O' : Set B.obj} (h : CutOut B S O)
  (h' : CutOut B S' O') (hff : ∀ a a' : A.obj, Function.Bijective (F.map : (a ⟶ a') → _))
  (hF : ∀ b, IsReduced (B.p.obj b) → (b ∈ S ∩ O' ↔ ∃ a, Nonempty (F.obj a ⟶ b)))

include h h' hff hF

/-- **A crystal on a locally closed part without maps to crystals that vanish there**: its maps to
all crystals are seen on the part. -/
theorem bijective_hoPullback_map_of_subsingleton
    {M : StableHomotopy (isStableCategory_qcoh B.deRham)} (hO : ZeroOver O M)
    (hM : ∀ K, IsZero ((StableHomotopy.map (isStableCategory_qcoh B.deRham)
      (isStableCategory_qcoh A.deRham) (underlyingPullback (deRhamMap F))).obj K) →
        Subsingleton (M ⟶ K)) (N : StableHomotopy (isStableCategory_qcoh B.deRham)) :
    Function.Bijective ((StableHomotopy.map (isStableCategory_qcoh B.deRham)
      (isStableCategory_qcoh A.deRham) (underlyingPullback (deRhamMap F))).map : (M ⟶ N) → _) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh B.deRham)
    (hD := isStableCategory_qcoh A.deRham) (F := underlyingPullback (deRhamMap F))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  let G := StableHomotopy.map (isStableCategory_qcoh B.deRham) (isStableCategory_qcoh A.deRham)
    (underlyingPullback (deRhamMap F))
  change Function.Bijective (G.map : (M ⟶ N) → _)
  have hz {T : Set B.obj} (hT : ∀ a, IsReduced (A.p.obj a) → F.obj a ∈ T)
      {K : StableHomotopy (isStableCategory_qcoh B.deRham)} (hK : ZeroOver T K) :
      IsZero (G.obj K) :=
    isZero_iff_zeroOver_univ.2 fun y _ => zeroOver_pullback_iff.2 (fun y hy => hK y hy.1) y
      (hT _ (LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt y))
  obtain ⟨N₁, C, t, g, d, hT, hN₁, hC⟩ := exists_partTriangle h N
  obtain ⟨N₂, C₁, t₁, g₁, d₁, hT₁, hN₂, hC₁⟩ := exists_partTriangle h' N₁
  have ht : IsIso (G.map t) := (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hT)).1
    (hz (fun a ha => ((hF _ ((F.w_obj a).symm ▸ ha)).2 ⟨a, ⟨𝟙 _⟩⟩).1) hC)
  have hN₂' : IsZero (G.obj N₂) :=
    hz (fun a ha => ((hF _ ((F.w_obj a).symm ▸ ha)).2 ⟨a, ⟨𝟙 _⟩⟩).2) hN₂
  have hg : IsIso (G.map g₁) := (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hT₁)).1 hN₂'
  have h₀ (n : ℤ) (f : M ⟶ N₂⟦n⟧) : f = 0 :=
    have := hM (N₂⟦n⟧) (((shiftFunctor _ n).map_isZero hN₂').of_iso ((G.commShiftIso n).app N₂))
    Subsingleton.elim _ _
  have hb : Function.Bijective fun f : M ⟶ N₁ => f ≫ g₁ := by
    refine ⟨fun f f' hf => sub_eq_zero.1 ?_, fun f => ?_⟩
    · obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT₁ (f - f')
        ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 hf))
      have : x = 0 := (cancel_mono ((shiftFunctorZero (StableHomotopy _) ℤ).inv.app N₂)).1
        ((h₀ 0 _).trans zero_comp.symm)
      exact hx.trans ((congrArg (· ≫ _) this).trans zero_comp)
    · obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ hT₁ f (h₀ 1 _)
      exact ⟨x, hx.symm⟩
  have h₁ : Function.Bijective (G.map : (M ⟶ C₁) → _) :=
    bijective_hoPullback_map_inter h h' (coversLocus_of_forall hF) (fun a a' _ => hff a a') hO hC₁
  have h₂ : Function.Bijective (G.map : (M ⟶ N₁) → _) := by
    refine (Function.Bijective.of_comp_iff' (f := fun x => x ≫ G.map g₁)
      ((asIso (G.map g₁)).homToEquiv (Z := G.obj M)).bijective _).1 ?_
    refine (iff_of_eq (congrArg _ (funext fun f => ?_))).1 (h₁.comp hb)
    exact G.map_comp f g₁
  refine (Function.Bijective.of_comp_iff _ (bijective_comp_of_zeroOver h hT hC hO)).1 ?_
  refine (iff_of_eq (congrArg _ (funext fun f => ?_))).1
    (((asIso (G.map t)).homToEquiv (Z := G.obj M)).bijective.comp h₂)
  exact (G.map_comp f t).symm

/-- The same for sheaves of crystals. -/
theorem bijective_colourPullback_map_of_subsingleton {M : sheafColours B.deRham}
    (hM : OneLabel.zeroColours (avoiding B {b | ∃ a, Nonempty (F.obj a ⟶ b)}) M)
    (hM' : ∀ K, IsZero ((colourPullback (deRhamMap F)).obj K) → Subsingleton (M ⟶ K))
    (N : sheafColours B.deRham) :
    Function.Bijective ((colourPullback (deRhamMap F)).map : (M ⟶ N) → _) := by
  have : (toSheafColours B.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor B.deRham)
  have : (toSheafColours A.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor A.deRham)
  obtain ⟨M', hO, ⟨e⟩⟩ := hM
  let α := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap F))
  have hO' := (zeroOver_avoiding_iff (V := {b | ∃ a, Nonempty (F.obj a ⟶ b)}) h h'
    (fun f ⟨a, ⟨g⟩⟩ => ⟨a, ⟨g ≫ f⟩⟩) (fun b hb => (hF b hb).symm)).1 hO
  refine bijective_map_of_square (F := toSheafColours B.deRham) (F' := toSheafColours A.deRham) α
    (bijective_hoPullback_map_of_subsingleton h h' hff hF hO'.1 (fun K hK => ?_)
      ((toSheafColours B.deRham).objPreimage N)) e.symm
    ((toSheafColours B.deRham).objObjPreimageIso N).symm
  have := hM' _ ((isZero_colourPullback_iff_of_iso (Iso.refl _) F).2 hK)
  exact ⟨fun f g => (toSheafColours B.deRham).map_injective
    ((cancel_epi e.inv).1 (Subsingleton.elim _ _))⟩

end

section

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hlpos in
/-- **Crystals on a Whittaker orbit that have no maps to crystals that vanish there**: their maps to
all crystals are seen on the orbit. -/
theorem bijective_colourPullback_orbitPoint {κ : X →+ ℤ}
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : OneLabel.zeroColours (avoiding _
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) W)
    (h : ∀ K, IsZero ((colourPullback (deRhamMap (orbitPoint D b b.height κ))).obj K) →
      Subsingleton (W ⟶ K)) (T : sheafColours (framedChains k H 1).deRham) :
    Function.Bijective
      ((colourPullback (deRhamMap (orbitPoint D b b.height κ))).map : (W ⟶ T) → _) := by
  obtain ⟨S, O, S', O', hS, hS', hff, hF⟩ := exists_cutOut_orbitPoint hH R hroot hev htor hlpos
    (fun _ _ _ h => (b.height_add h).ge) κ
  exact bijective_colourPullback_map_of_subsingleton hS hS' hff hF hW h T

end

end SatakeTheory.MainEquivalence
