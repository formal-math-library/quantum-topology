import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ZeroLocusPerfect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.BoundedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.SpectralBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorMaps
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.BundleKernel
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Bounds of sheaves on torsors

Let `Y` be a prestack with a map to the classifying stack of a connected reductive group, and `P`
the torsor over `Y` that it gives.  A sheaf `M` on `Y` is a direct summand of the pushforward of its
pullback to `P`, which is the sum of the products of `M` with the irreducible representations.  So
`M` is bounded below if its pullback is, and there is a bound for the maps to the pullback from each
compact sheaf on `P` if there is one for the maps to all these products from each compact sheaf
on `Y`.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Theorems
2.3(1) and 2.4.

## Main results

* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_torsor`: sheaves bounded below.
* `SatakeTheory.CoarseFunctor.boundedMapsTo_torsor`: maps from compact sheaves.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement SatakeTheory.Tori
open SatakeTheory.DerivedFoundations (exists_isShift isShift_add)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A functor is faithful if the identity is a direct summand of a composite with it. -/
theorem faithful_of_retract {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (r : Retract (𝟭 C) (F ⋙ G)) : F.Faithful where
  map_injective {A B f g} h := by
    have key (f : A ⟶ B) : f = r.i.app A ≫ G.map (F.map f) ≫ r.r.app B := by
      have := r.i.naturality f
      dsimp at this
      rw [← reassoc_of% this, ← NatTrans.comp_app, r.retract]
      simp
    rw [key f, key g, h]

/-- The loops of an object of bounded degree that lie in negative degrees receive only zero maps
from connective objects. -/
theorem subsingleton_hom_of_mem_coconnectiveUpTo {C : SSet.{u}} (hC : IsStableCategory C)
    {P : Set (C _⦋0⦌)} {M x z : C _⦋0⦌} {n : ℤ}
    (hM : M ∈ coconnectiveUpTo C (rightOrthogonal C P) n) (hx : x ∈ P)
    (hz : IsShift C (-(n + 1)) M z) : Subsingleton (hoObj x ⟶ hoObj z) := by
  obtain ⟨y, hy, hyM⟩ := hM
  obtain ⟨y', hy'⟩ := exists_isSuspension_to hC y
  have h := isShift_add hC hyM hz
  rw [neg_add, add_neg_cancel_left] at h
  obtain ⟨i⟩ := IsShift.nonempty_iso hC (Iso.refl _) h ((isShift_one_of_isSuspension hy').neg hC)
  exact (i.homToEquiv (Z := hoObj x)).subsingleton_congr.2 (hy x hx y' hy')

/-- **Compact generators** of a compactly generated stable infinity-category, in the homotopy
category. -/
theorem exists_compact_generators {C : SSet.{u + 1}} (hC : IsStableCategory C)
    (h : InfinityCat.IsCompactlyGenerated.{u} C) :
    ∃ (ι : Type u) (G : ι → StableHomotopy hC), (∀ i, factorsFiniteSums.{u} _ (G i)) ∧
      ∀ X : StableHomotopy hC, (∀ i (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := additive_shiftFunctor_hoFunctor hC
  obtain ⟨S, _, hS, hdet⟩ := h.exists_detectsInvertible
  let G (s : Shrink.{u} S) : StableHomotopy hC := hoObj ((equivShrink S).symm s).1
  refine ⟨Shrink.{u} S, G, fun s =>
    (StableHomotopy.isCardinalCompact_iff h.2.1 _).1 (hS _ ((equivShrink S).symm s).2),
      fun X hX => isZero_of_forall_hom_eq_zero_of_detectsInvertible (suspensionShiftIso hC) hC hdet
        (N := X.as.as) fun s hs n f => ?_⟩
  have := hX (equivShrink S ⟨s, hs⟩) n
  rw [show G (equivShrink S ⟨s, hs⟩) = hoObj s from
    congrArg (fun t : S => hoObj t.1) (Equiv.symm_apply_apply _ _)] at this
  exact this f

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {Y B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (v : Y ⟶ B)

include hH hη

/-- Pullback to a torsor of a connected reductive group is faithful. -/
theorem faithful_sheafPullback_torsor : (sheafPullback (torsor.proj η v)).Faithful := by
  obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction v hη
  obtain ⟨r⟩ := nonempty_retract_torsor v hη hH adj
  exact faithful_sheafHomotopyMap (faithful_of_retract r)

/-- **Sheaves that are bounded below on a torsor** of a connected reductive group are bounded
below. -/
theorem isEventuallyCoconnective_of_torsor {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : IsEventuallyCoconnective (connectiveSheaves (torsor η v))
      ((underlyingPullback (torsor.proj η v)).app _ M)) :
    IsEventuallyCoconnective (connectiveSheaves Y) M := by
  have := faithful_sheafPullback_torsor hH hη v
  obtain ⟨n, hn⟩ := hM
  refine ⟨n, mem_coconnectiveUpTo_of_subsingleton_hom (isStableCategory_qcoh Y)
    fun x hx y hy => ?_⟩
  have h : Subsingleton ((sheafPullback (torsor.proj η v)).obj (hoObj x) ⟶
      (sheafPullback (torsor.proj η v)).obj (hoObj y)) :=
    subsingleton_hom_of_mem_coconnectiveUpTo (isStableCategory_qcoh (torsor η v)) hn
      (connectiveHo_pullback (torsor.proj η v) (M := hoObj x) hx)
      (isShift_underlyingPullback (torsor.proj η v) hy)
  exact (sheafPullback (torsor.proj η v)).map_injective.subsingleton

/-- A compact sheaf without maps to the products of a sheaf with representations has no maps to that
sheaf on the torsor. -/
theorem subsingleton_hom_torsor {K M : StableHomotopy (isStableCategory_qcoh Y)}
    (hK : factorsFiniteSums.{u} _ K) (h : ∀ (V : FDComod.{u, u} k H) (c : SheafClasses B),
      IsRepresentationClass η (degreeZero V) c →
        Subsingleton (K ⟶ (tensorClass (pullbackClass v c)).obj M)) :
    Subsingleton ((sheafPullback (torsor.proj η v)).obj K ⟶
      (sheafPullback (torsor.proj η v)).obj M) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hp := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  have ha := (isAffineMorphism_trivialTorsor hη).1
  have h' := isAffineMorphism_torsor_proj v hη
  obtain ⟨S, adjS, -⟩ := exists_affineProjection hm _ hp ha
  obtain ⟨Γ, adj, ⟨e⟩⟩ := exists_iso_tensorRight_of_affine hm _ h'.1 h'.2
  obtain ⟨i⟩ := nonempty_pullback_pushforward_iso _ hp ha adjS v
    (strictPullback.condition v _ hp).symm (strictPullback.isPullback_points v _ hp).flip adj
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (toSkeleton (S.obj (𝟙_ _)))
  obtain ⟨J, V, F, c, hF, ⟨L⟩, hc⟩ := exists_isColimit_regularSheaf hH hη adjS hE
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hE
  let T := toSheafColours B
  let T' : StableHomotopy (isStableCategory_qcoh Y) ⥤ sheafColours Y := toSheafColours Y
  let Ψ := T ⋙ colourPullback v ⋙ tensorLeft (T'.obj M)
  have : T.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor B)
  have : T'.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  have : PreservesColimitsOfShape (Discrete J) (colourPullback v) :=
    Tori.preservesCoproducts_pullbackColourMap (hq := hm) v J
  have : PreservesColimitsOfShape (Discrete J) (tensorLeft (T'.obj M)) :=
    Tori.preservesCoproducts_tensorLeft (hq := hm) (T'.obj M) J
  have key : Subsingleton (T'.obj K ⟶ Ψ.obj c.pt) := by
    have hΨ : PreservesColimitsOfShape (Discrete J) Ψ := inferInstance
    obtain ⟨L'⟩ := (hΨ.preservesColimit (K := Discrete.functor fun l => hoObj (F l))).preserves L
    have h₀ (g : K ⟶ T'.inv.obj (Ψ.obj c.pt)) : 𝟙 K ≫ g = 0 := by
      refine comp_eq_zero_of_isColimit hK (𝟙 K)
        (isColimitOfPreserves T'.inv L') (fun ⟨l⟩ f => ?_) g
      let o : sheafColours Y := (colourPullback v).obj (T.obj (hoObj (F l)))
      obtain ⟨a⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
      have ho : toSkeleton o = pullbackClass v (sheafClass (F l)) := toSkeleton_colourPullback v _
      rw [ho] at a
      have := h (V l) _ (hF l)
      have i := T'.inv.mapIso (a.app M) ≪≫ (T'.asEquivalence.unitIso.app _).symm
      exact (cancel_mono i.hom).1 (this.elim _ _)
    exact (T'.asEquivalence.toAdjunction.homEquiv K _).subsingleton_congr.2
      ⟨fun f g => (cancel_epi (𝟙 K)).1 ((h₀ f).trans (h₀ g).symm)⟩
  let t : Ψ.obj c.pt ≅ Γ.obj ((colourPullback (torsor.proj η v)).obj (T'.obj M)) :=
    whiskerLeftIso _ ((colourPullback v).mapIso (T.mapIso (eqToIso hc) ≪≫ j) ≪≫ i) ≪≫
      (e.app (T'.obj M)).symm
  let T'' := toSheafColours (torsor η v)
  have : T''.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor (torsor η v))
  let α := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (torsor.proj η v))
  exact ((Functor.FullyFaithful.ofFullyFaithful T'').homEquiv.trans (((α.app K).symm.homCongr
    (α.app M).symm).trans ((adj.homEquiv _ _).trans t.symm.homToEquiv))).subsingleton_congr.2 key

/-- **Sheaves that the compact sheaves see as bounded below**, with one bound for all products with
representations, are seen so on the torsor. -/
theorem boundedMapsTo_torsor (hY : IsPerfectArtinStack Y)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    (hM : ∀ K : StableHomotopy (isStableCategory_qcoh Y), factorsFiniteSums.{u} _ K → ∃ b : ℤ,
      ∀ (V : FDComod.{u, u} k H) (c : SheafClasses B), IsRepresentationClass η (degreeZero V) c →
        ∀ i > b, Subsingleton (K⟦i⟧ ⟶ (tensorClass (pullbackClass v c)).obj M))
    {K : StableHomotopy (isStableCategory_qcoh (torsor η v))} (hK : factorsFiniteSums.{u} _ K) :
    boundedMapsTo (C := StableHomotopy (isStableCategory_qcoh (torsor η v)))
      ((sheafPullback (torsor.proj η v)).obj M) K := by
  let q := torsor.proj η v
  let hC := isStableCategory_qcoh Y
  let hD := isStableCategory_qcoh (torsor η v)
  have h := isAffineMorphism_torsor_proj v hη
  have hd := leftFibrations_dgPointsMap q h.1
  have ha := isAffineMorphism_dgPointsMap q h.1 h.2
  obtain ⟨G, adj, -, -, hG, -⟩ := exists_affinePushforward q hd ha hC.quasicategory hD.quasicategory
  let F : StableHomotopy hC ⥤ StableHomotopy hD := StableHomotopy.map hC hD (underlyingPullback q)
  let R : StableHomotopy hD ⥤ StableHomotopy hC := StableHomotopy.map hD hC G.hom
  let a : F ⊣ R := adj.homotopyCategoryAdjunction
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hD)
    (preservesSmallColimits_underlyingPullback_field q)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hD) (hD := hC) hG
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := fun J =>
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _) hG J
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) (isCocomplete_qcoh Y)
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hD) (isCocomplete_qcoh _)
  have := hC.quasicategory
  have := hD.quasicategory
  have : LocallySmall.{u} (StableHomotopy hD) :=
    locallySmall_hoFunctor (qcoh_perfect_of_isAffineMorphism q hd ha hY).1.2.2.1
  obtain ⟨ι, g, hg, hgen⟩ := exists_compact_generators hC hY.2.1
  refine boundedMapsTo_of_adjunction a (fun X hX => ?_) hg hgen (fun l => ?_) hK
  · have : R.ReflectsIsomorphisms :=
      (isConservative_affinePushforward q hd ha adj).reflectsIsomorphisms_hoFunctor
    have : IsIso (R.map (0 : X ⟶ X)) := ⟨0, hX.eq_of_src _ _, hX.eq_of_src _ _⟩
    exact (IsZero.iff_id_eq_zero X).2 (isIsoZeroSelfEquiv X (isIso_of_reflects_iso _ R))
  · obtain ⟨b, hb⟩ := hM _ (hg l)
    refine ⟨b, fun n hn f => ?_⟩
    have := subsingleton_hom_torsor hH hη v ((factorsFiniteSums.{u} _).le_shift n _ (hg l))
      fun V c hc => hb V c hc n hn
    exact (a.homEquiv _ _).symm.injective (this.elim _ _)

end SatakeTheory.CoarseFunctor

end
