import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.LanglandsSpectral.CF.Proofs.JointlyConservative
import Canon.Lemmas.MainEquivalence.Isogeny.CouniversalSplit
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SliceCentre
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorsorPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange

/-!
# Direct images at charts whose slice is a union of torsor points

Let a map `T` of prestacks in groupoids forget a finite group in the centre of its source, and let
the slice of `T` at a point be covered by finitely many disjoint pseudo-torsor points for this
group. Then the maps from the value of a direct image along `T` at the point are the invariant
families of maps from the values at the pseudo-torsor points.

## Main results

* `SatakeTheory.MainEquivalence.isIso_of_forall_valuesAt`: isomorphisms are seen at points.
* `SatakeTheory.MainEquivalence.existsUnique_hom_of_isPseudoTorsorPoint`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory (sheafPullback_map_hoCentre_app)
open LanglandsSpectral (sliceTotal sliceMap isInvertibleEdge_of_forall_dmodPullback)
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Isomorphisms of crystals are seen at points** that reach each reduced point smooth locally. -/
theorem isIso_of_forall_valuesAt {X : ClassicalPrestack k} {I : Type*} {a : I → X.obj}
    (ha : ∀ x, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : I) (y : X.obj) (m : x ⟶ y), Nonempty (a i ⟶ y) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {M N : StableHomotopy (isStableCategory_qcoh X.deRham)} (f : M ⟶ N)
    (hf : ∀ i, IsIso ((valuesAt (a i)).map f)) : IsIso f := by
  have := Prestack.quasicategory_qcoh (deRham X)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq f
  refine (isInvertibleEdge_iff_isIso_class c).1 (isInvertibleEdge_of_forall_dmodPullback
    (fun b : {b // ∃ i, a i = b} => elementsProj X (coyoneda.obj (op b.1)))
    (fun x hx p => ?_) c fun b => ?_)
  · obtain ⟨i, y, m, hy, hm, hp⟩ := ha x hx p
    exact ⟨⟨a i, i, rfl⟩, ⟨a i, 𝟙 _⟩, y, m, hy, hm, hp⟩
  · obtain ⟨_, i, rfl⟩ := b
    have := Prestack.quasicategory_qcoh (deRham (elementsPrestack X (coyoneda.obj (op (a i)))))
    refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    have h := hf i
    have e : (valuesAt (a i)).map (Truncated.HomotopyCategory.homMk c.toTruncated) =
      Truncated.HomotopyCategory.homMk (c.map (Prestack.underlyingPullback
        (deRhamMap (elementsProj X (coyoneda.obj (op (a i))))))).toTruncated :=
      Truncated.mapHomotopyCategory_homMk _ _
    rw [e] at h
    exact h

/-- Universal arrows that a square keeps, in the triangulated categories of sheaves. -/
theorem bijective_of_isKeptUniversal {S T S' T' : Prestack k} {v : S' ⟶ S} {a : S ⟶ T}
    {a' : S' ⟶ T'} {w : T' ⟶ T} {h : v ≫ a = a' ≫ w}
    (H : ∀ {M N} {η : M ⟶ (Prestack.sheafPullback a).obj N},
      (Prestack.sheafPullback a).IsUniversalArrowTo η → Prestack.IsKeptUniversal h η)
    (e : hoPull a ⋙ hoPull v = hoPull w ⋙ hoPull a') {M N} {η : M ⟶ (hoPull a).obj N}
    (hη : (hoPull a).IsUniversalArrowTo η) (L : StableHomotopy (isStableCategory_qcoh T')) :
    Function.Bijective fun α : (hoPull w).obj N ⟶ L =>
      (hoPull v).map η ≫ eqToHom (Functor.congr_obj e N) ≫ (hoPull a').map α := by
  have h := H hη L
  simp only [Category.assoc] at h
  exact h

variable {W V : ClassicalPrestack k}
  (T : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {Γ : Type*} [Group Γ] (ρ : Γ →* W.baseCenter)
  (hρ : ∀ z b, T.map ((ρ z).1.app b) = 𝟙 (T.obj b)) {v : V.obj}

/-- **Universal arrows at a chart whose slice is a union of torsor points**: a map out of the target
is an invariant family of maps out of the source at these points. -/
theorem existsUnique_hom_of_isPseudoTorsorPoint [Finite Γ]
    (hv : HasSmoothElements (coyoneda.obj (op v)))
    {I : Type*} [Finite I] {a : I → (sliceTotal T v).obj}
    (ha : ∀ i, ComplementaryLemmas.IsPseudoTorsorPoint (sliceCentre T ρ hρ v) (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ {x}, (a i ⟶ x) → (a j ⟶ x) → Subsingleton ((sliceTotal T v).p.obj x))
    (hcov : ∀ x, IsReduced ((sliceTotal T v).p.obj x) →
      ∀ p : PrimeSpectrum ((sliceTotal T v).p.obj x),
      ∃ (i : I) (y : (sliceTotal T v).obj) (m : x ⟶ y), Nonempty (a i ⟶ y) ∧
        ((sliceTotal T v).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((sliceTotal T v).p.map m).hom.toRingHom))
    {M : StableHomotopy (isStableCategory_qcoh W.deRham)}
    {N : StableHomotopy (isStableCategory_qcoh V.deRham)} {η : M ⟶ (hoPull (deRhamMap T)).obj N}
    (hη : (hoPull (deRhamMap T)).IsUniversalArrowTo η) (L : crystalsAt v)
    (h : ∀ i, (valuesAt (a i)).obj ((hoPull (deRhamMap (elementsProj W _))).obj M) ⟶
      (valuesAt (a i)).obj ((hoPull (deRhamMap (sliceMap T v))).obj L))
    (hh : ∀ i z, (valuesAt (a i)).map ((hoPull (deRhamMap (elementsProj W _))).map
      ((crystalAction W (ρ z)).app M)) ≫ h i = h i) :
    ∃! α : (valuesAt v).obj N ⟶ L, ∀ i, (valuesAt (a i)).map
      ((hoPull (deRhamMap (elementsProj W _))).map η ≫
        eqToHom (Functor.congr_obj (hoPull_slice T v) N) ≫
          (hoPull (deRhamMap (sliceMap T v))).map α) = h i := by
  have := quasicategory_dgAlgebra k
  let π : (sliceTotal T v).toBasedCategory ⥤ᵇ W.toBasedCategory := elementsProj W _
  have hu := bijective_of_isKeptUniversal (CoarseFunctor.isKeptUniversal_sliceMap T hv)
    (hoPull_slice T v) hη L
  let C := StableHomotopy (isStableCategory_qcoh (sliceTotal T v).deRham)
  have hS {X Y : C} (f : X ⟶ Y) (hf : ∀ i, IsIso ((valuesAt (a i)).map f)) : IsIso f :=
    isIso_of_forall_valuesAt hcov f hf
  have hR (i : I) (Z : crystalsAt (a i)) : ∃ (R : C) (ε : (valuesAt (a i)).obj R ⟶ Z),
      (∀ N, Function.Bijective fun f : N ⟶ R => (valuesAt (a i)).map f ≫ ε) ∧
      (∀ V, Function.Bijective fun (g : V ⟶ (valuesAt (a i)).obj R) (z : Γ) =>
        g ≫ (valuesAt (a i)).map ((crystalAction _ (sliceCentre T ρ hρ v z)).app R) ≫ ε) ∧
      ∀ j, j ≠ i → IsZero ((valuesAt (a j)).obj R) := by
    obtain ⟨R, ε, h₁, h₂, h₃⟩ := (ha i).exists_couniversal Z
    exact ⟨R, ε, h₁, h₂, fun j hj => h₃ _ fun f g => hdisj i j hj.symm f g⟩
  have h₁ (z : Γ) : (crystalAction _ (sliceCentre T ρ hρ v z)).app
      ((hoPull (deRhamMap (sliceMap T v))).obj L) = 𝟙 _ := by
    have := Prestack.quasicategory_qcoh (deRham (sliceTotal T v))
    have := Prestack.quasicategory_qcoh
      (deRham (elementsPrestack V (coyoneda.obj (op v))))
    refine (sheafPullback_map_hoCentre_app (sliceMap T v) (sliceCentre T ρ hρ v z) 1
      (fun x => ?_) L).symm.trans ?_
    · exact CategoryOfElements.ext _ _ _ (hρ z x.1)
    · rw [map_one]
      exact CategoryTheory.Functor.map_id _ _
  have h₂ (z : Γ) : (crystalAction _ (sliceCentre T ρ hρ v z)).app
      ((hoPull (deRhamMap (elementsProj W _))).obj M) =
        (hoPull (deRhamMap (elementsProj W _))).map ((crystalAction W (ρ z)).app M) := by
    have := Prestack.quasicategory_qcoh (deRham (sliceTotal T v))
    have := Prestack.quasicategory_qcoh (deRham W)
    exact (sheafPullback_map_hoCentre_app (elementsProj W _)
      (sliceCentre T ρ hρ v z) (ρ z) (fun _ => rfl) M).symm
  obtain ⟨β, hβ, hβ'⟩ := existsUnique_map_of_couniversal_split (k := k)
    ((crystalAction (sliceTotal T v)).comp (sliceCentre T ρ hρ v)) (fun i => valuesAt (a i))
    hS hR h₁ h fun i z => (congrArg (fun t => (valuesAt (a i)).map t ≫ h i) (h₂ z)).trans (hh i z)
  obtain ⟨α, hα⟩ := hu.2 β
  exact ⟨α, fun i => (congrArg _ hα).trans (hβ i), fun α' hα' => hu.1 ((hβ' _ hα').trans hα.symm)⟩

end SatakeTheory.MainEquivalence

end
