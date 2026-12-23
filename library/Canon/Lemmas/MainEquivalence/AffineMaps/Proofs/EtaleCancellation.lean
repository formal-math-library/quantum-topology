import Canon.Lemmas.InfinityCat.LeftClasses.Cells
import Canon.Lemmas.MainEquivalence.AffineMaps.EtaleLiftings
import Canon.Lemmas.MainEquivalence.AffineMaps.Proofs.Coverings
import Canon.Lemmas.MainEquivalence.CompactValues.NoetherianFamilies

/-!
# Cancellation of étale maps

A map between two étale algebras over an animated algebra is étale.  So a map between two affine
families that are étale over noetherian algebras is such a family, too.

## Main results

* `DerivedGeometry.animatedAlgebras.IsEtale.of_comp`: algebras.
* `DerivedGeometry.isEtale_δ_one_of_isNoetherianRing`: maps that are étale over noetherian algebras
  compose.
* `DerivedGeometry.IsAffineMorphismWith.exists_of_pullback`: affine maps after a base change.
* `DerivedGeometry.isAffineMorphismWith_isEtale_of_comp`: families.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

/-- A ring map is étale if the composites with it and without it, after another, are. -/
theorem RingHom.Etale.of_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S}
    {g : S →+* T} (hf : f.Etale) (h : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.of_restrictScalars R S T

namespace DerivedGeometry

/-- **The second of two maps is étale** if the first and the composite are. -/
theorem animatedAlgebras.IsEtale.of_comp {k : Type u} [CommRing k] [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B C : (animatedAlgebras k) _⦋0⦌} {e₀₁ : Edge A B} {e₁₂ : Edge B C} {e₀₂ : Edge A C}
    (s : Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀₁ : animatedAlgebras.IsEtale e₀₁.edge)
    (h₀₂ : animatedAlgebras.IsEtale e₀₂.edge) : animatedAlgebras.IsEtale e₁₂.edge := by
  have := animatedAlgebras.quasicategory k
  refine isEtale_of_isCoCartesianEdge hT ?_ ?_
  · rw [← s.d₀]
    exact IsCoCartesianEdge.second_of_triangle (innerFibration_of_quasicategory_nerve _) _
      (by rw [s.d₂]; exact isCoCartesianEdge_of_isEtale hT h₀₁)
      (by rw [s.d₁]; exact isCoCartesianEdge_of_isEtale hT h₀₂)
  · have h {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :=
      homEquiv_map_piZero_iff RingHom.Etale.respectsIso e
    refine (h e₁₂).1 (((h e₀₁).2 h₀₁.2).of_comp ?_)
    have := (h e₀₂).2 h₀₂.2
    rwa [← nerve.homEquiv_comp (s.map (piZero k))] at this

/-- Maps that are étale when their source is noetherian compose. -/
theorem isEtale_δ_one_of_isNoetherianRing {k : Type u} [CommRing k] (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : IsNoetherianRing ((animatedAlgebras.piZeroChain ((animatedAlgebras k).δ 2 t)).obj
      (0 : Fin 2)) → animatedAlgebras.IsEtale ((animatedAlgebras k).δ 2 t))
    (h₀ : IsNoetherianRing ((animatedAlgebras.piZeroChain ((animatedAlgebras k).δ 0 t)).obj
      (0 : Fin 2)) → animatedAlgebras.IsEtale ((animatedAlgebras k).δ 0 t))
    (h : IsNoetherianRing ((animatedAlgebras.piZeroChain ((animatedAlgebras k).δ 1 t)).obj
      (0 : Fin 2))) : animatedAlgebras.IsEtale ((animatedAlgebras k).δ 1 t) := by
  let a := (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 t)
  let b := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 2 t)
  let c := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 t)
  let e₀₁ : Edge a b := Edge.mk ((animatedAlgebras k).δ 2 t) rfl rfl
  let e₁₂ : Edge b c := Edge.mk ((animatedAlgebras k).δ 0 t)
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm rfl
  let e₀₂ : Edge a c := Edge.mk ((animatedAlgebras k).δ 1 t)
    (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm
  have ha := (isNoetherianRing_piZeroChain_source e₀₂).1 h
  have h₁ := h₂ ((isNoetherianRing_piZeroChain_source e₀₁).2 ha)
  have hb := isNoetherianRing_of_finiteType e₀₁
    (RingHom.FiniteType.of_finitePresentation h₁.2.finitePresentation) ha
  exact animatedAlgebras.IsEtale.comp (e₀₁ := e₀₁) (e₁₂ := e₁₂) (e₀₂ := e₀₂)
    (Edge.CompStruct.mk t rfl rfl rfl) h₁ (h₀ ((isNoetherianRing_piZeroChain_source e₁₂).2 hb))

section

variable {B X Y T : SSet.{u}} [Quasicategory B] {q : Y ⟶ B} {S : Set (B _⦋1⦌)}

/-- A base change of an affine map over a point of `T` is one over its image. -/
theorem IsAffineMorphismWith.exists_of_pullback
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    (hq : leftFibrations q) {f : X ⟶ Y} (hf : leftFibrations f) {π : T ⟶ Y} (hπ : leftFibrations π)
    (h : IsAffineMorphismWith (π ≫ q) S (pullback.fst π f)) (t : T _⦋0⦌) :
    ∃ (T' : SSet.{u}) (π' : T' ⟶ Y) (s : T' _⦋0⦌) (v : (pullback π' f : SSet.{u}) _⦋0⦌)
      (e : Edge s ((pullback.fst π' f).app _ v)), leftFibrations π' ∧ IsStronglyInitial s ∧
        π'.app _ s = π.app _ t ∧ IsStronglyInitial v ∧ q.app _ (π'.app _ e.edge) ∈ S := by
  have hπq : leftFibrations (π ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hπ hq
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  have : Quasicategory T := quasicategory_of_leftFibrations hπ
  have hfst : leftFibrations (pullback.fst π f) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) π f hf
  have : Quasicategory (pullback π f : SSet.{u}) := quasicategory_of_leftFibrations hfst
  let ρ := altSlice.forget (SSet.const t : Δ[0] ⟶ T)
  have hρ : leftFibrations ρ := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity t
  obtain ⟨v, e, hv, he⟩ := h.exists_edge_pullback hcomp hinv hπq hρ hs
  let i := (pullbackRightPullbackFstIso π f ρ).hom
  have hi : (pullback.fst (ρ ≫ π) f).app _ (i.app _ v) =
      (pullback.fst ρ (pullback.fst π f)).app _ v :=
    congrArg (fun g => g.app _ v) (pullbackRightPullbackFstIso_hom_fst π f ρ)
  exact ⟨_, ρ ≫ π, sliceIdentity t, i.app _ v, e.ofEq rfl hi.symm,
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hρ hπ, hs,
    congrArg (π.app _) (SSet.yonedaEquiv_const t), (isStronglyInitial_app_iff_of_isIso i v).2 hv,
    he⟩

end

section

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y Z : SSet.{u + 1}} {p : Z ⟶ animatedAlgebras k}

/-- **Maps between families that are étale over noetherian algebras** are étale over noetherian
algebras. -/
theorem isAffineMorphismWith_isEtale_of_comp (hp : leftFibrations p) {f : X ⟶ Y}
    (hf : leftFibrations f) (hfa : IsAffineMorphism f) {g : Y ⟶ Z} (hg : leftFibrations g)
    (h₁ : IsAffineMorphismWith p {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj
      (0 : Fin 2)) → animatedAlgebras.IsEtale e} g)
    (h₂ : IsAffineMorphismWith p {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj
      (0 : Fin 2)) → animatedAlgebras.IsEtale e} (f ≫ g)) :
    IsAffineMorphismWith (g ≫ p) {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj
      (0 : Fin 2)) → animatedAlgebras.IsEtale e} f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hg
  have := quasicategory_of_leftFibrations hf
  have hgp := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hg hp
  let S : Set ((animatedAlgebras k) _⦋1⦌) := {e | IsNoetherianRing
    ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) → animatedAlgebras.IsEtale e}
  have hcomp (t : (animatedAlgebras k) _⦋2⦌) := isEtale_δ_one_of_isNoetherianRing t
  have hinv {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b) (he : IsInvertibleEdge e) :
      e.edge ∈ S := fun _ => animatedAlgebras.isEtale_of_isInvertibleEdge e he
  refine isAffineMorphismWith_of_forall (S := S) hcomp hinv hgp
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf hgp) fun y => ?_
  by_cases hy : HasNoetherianPiZero ((g ≫ p).app _ y)
  · let τ := altSlice.forget (SSet.const (g.app _ y) : Δ[0] ⟶ Z)
    have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
    have hs := HomInitial.isStronglyInitial_identity (g.app _ y)
    have hsy : τ.app _ (sliceIdentity (g.app _ y)) = g.app _ y := SSet.yonedaEquiv_const _
    have hn : HasNoetherianPiZero ((τ ≫ p).app _ (sliceIdentity (g.app _ y))) := by
      refine (congrArg HasNoetherianPiZero (congrArg (p.app _) hsy)).mpr hy
    obtain ⟨v₁, e₁, hv₁, he₁⟩ := h₁.exists_edge_pullback (S := S) hcomp hinv hp hτ hs
    obtain ⟨v₂, e₂, hv₂, he₂⟩ := h₂.exists_edge_pullback (S := S) hcomp hinv hp hτ hs
    replace he₁ := he₁ ((isNoetherianRing_piZeroChain_source (e₁.map (τ ≫ p))).2 hn)
    replace he₂ := he₂ ((isNoetherianRing_piZeroChain_source (e₂.map (τ ≫ p))).2 hn)
    let π := pullback.snd τ g
    have hπ : leftFibrations π :=
      MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) τ g hτ
    let i := (pullbackLeftPullbackSndIso τ g f).inv
    have hi : i ≫ pullback.fst π f ≫ pullback.fst τ g = pullback.fst τ (f ≫ g) :=
      pullbackLeftPullbackSndIso_inv_fst τ g f
    obtain ⟨α⟩ := hv₁.nonempty_edge ((pullback.fst π f).app _ (i.app _ v₂))
    obtain ⟨t⟩ := hs.nonempty_compStruct e₁ (α.map (pullback.fst τ g))
      (e₂.ofEq rfl (congrArg (fun m => m.app _ v₂) hi).symm)
    have hα := animatedAlgebras.IsEtale.of_comp (isEquivalence_toAnimated k) ((t.map τ).map p)
      he₁ he₂
    have h : τ.app _ ((pullback.fst τ g).app _ α.edge) = g.app _ (π.app _ α.edge) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := τ) (g := g)) _)
        α.edge
    rw [show (((α.map (pullback.fst τ g)).map τ).map p).edge =
      p.app _ (g.app _ (π.app _ α.edge)) from congrArg (p.app _) h] at hα
    have h := isAffineMorphismWith_of_isEtale
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hπ hgp)
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π f hf) hv₁
      ((isStronglyInitial_app_iff_of_isIso i v₂).2 hv₂) α hα
    replace h : IsAffineMorphismWith (π ≫ g ≫ p) S (pullback.fst π f) := { h with
      exists_initial := fun w => (h.exists_initial w).imp fun _ h => ⟨h.1, fun _ => h.2⟩ }
    obtain ⟨w, -, hw⟩ := LeftClass.exists_pullback_vertex (f := τ) (g := g) _ y hsy
    have := h.exists_of_pullback hcomp hinv hgp hf hπ w
    rwa [hw] at this
  · let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
    have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
    have hs := HomInitial.isStronglyInitial_identity y
    have hsy : τ.app _ (sliceIdentity y) = y := SSet.yonedaEquiv_const _
    obtain ⟨v, hv⟩ := hfa.exists_isStronglyInitial_pullback hτ hs
    obtain ⟨e⟩ := hs.nonempty_edge ((pullback.fst τ f).app _ v)
    refine ⟨_, τ, sliceIdentity y, v, e, hτ, hs, hsy, hv, fun hn => (hy ?_).elim⟩
    rw [← hsy]
    exact (isNoetherianRing_piZeroChain_source ((e.map τ).map (g ≫ p))).1 hn

end

end DerivedGeometry
