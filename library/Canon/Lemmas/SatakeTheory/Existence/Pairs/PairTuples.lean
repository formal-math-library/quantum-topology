import Canon.Lemmas.SatakeTheory.Existence.KeepsAt
import Canon.Lemmas.SatakeTheory.Existence.Pairs.PairFunctor

/-!
# Tuples of pairs

Let a category over the operators of the factorisation operad be the pullback of two others that
have tuples.  Then it has tuples: the pairs of tuples.

## Main results

* `SatakeTheory.PairOver.members_of_isStronglyCocartesian`: the members of a universal arrow are
  universal.
* `SatakeTheory.HasTuples.of_isPullbackFunctor`
-/

universe w v₂ v₃ v₄ u₂ u₃ u₄

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒜 : Type u₃} [Category.{v₃} 𝒜] {ℬ : Type u₄}
  [Category.{v₄} ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ}

/-- **The members of a universal arrow are universal** where universal arrows exist. -/
theorem PairOver.members_of_isStronglyCocartesian {𝒮 : Type*} [Category* 𝒮] {A : 𝒜 ⥤ 𝒮}
    {B : ℬ ⥤ 𝒮} (h : IsPullbackFunctor Φ Ψ B A) (hA : HasLifts A) (hB : HasLifts B) {R S : 𝒮}
    {f : R ⟶ S} {a a' : 𝒜} {b b' : ℬ} {x : PairOver Φ Ψ A B R a b} {y : PairOver Φ Ψ A B S a' b'}
    {u : x.obj ⟶ y.obj} (hu : (Ψ ⋙ B).IsStronglyCocartesian f u) :
    A.IsStronglyCocartesian f (x.fstMap y u) ∧ B.IsStronglyCocartesian f (x.sndMap y u) := by
  have := x.isHomLift_fst
  have := x.isHomLift_snd
  obtain ⟨c, φ, hφ⟩ := hA f (IsHomLift.codomain_eq A (𝟙 R) x.fst.hom)
  obtain ⟨d, ψ, hψ⟩ := hB f (IsHomLift.codomain_eq B (𝟙 R) x.snd.hom)
  obtain ⟨z⟩ := PairOver.nonempty h (IsHomLift.codomain_eq A f φ) (IsHomLift.codomain_eq B f ψ)
  let v := PairOver.map h x z f hφ.toIsHomLift hψ.toIsHomLift
  have hv : (Ψ ⋙ B).IsStronglyCocartesian f v :=
    PairOver.isStronglyCocartesian h (by simpa [v]) (by simpa [v])
  let e := IsCocartesian.codomainUniqueUpToIso (Ψ ⋙ B) f v u
  have he : (Ψ ⋙ B).IsHomLift (𝟙 S) e.hom :=
    inferInstanceAs ((Ψ ⋙ B).IsHomLift (𝟙 S) (IsCocartesian.map (Ψ ⋙ B) f v u))
  have hve : v ≫ e.hom = u := IsCocartesian.fac (Ψ ⋙ B) f v u
  have i₁ : IsIso (z.fstMap y e.hom) := by unfold PairOver.fstMap; infer_instance
  have i₂ : IsIso (z.sndMap y e.hom) := by unfold PairOver.sndMap; infer_instance
  have l₁ := PairOver.isHomLift_fstMap h (x := z) (y := y) he
  have l₂ := PairOver.isHomLift_sndMap (x := z) (y := y) he
  constructor
  · rw [← hve, PairOver.fstMap_comp x z y, PairOver.fstMap_map]
    simpa using (inferInstance : A.IsStronglyCocartesian (f ≫ 𝟙 S) (φ ≫ z.fstMap y e.hom))
  · rw [← hve, PairOver.sndMap_comp x z y, PairOver.sndMap_map]
    simpa using (inferInstance : B.IsStronglyCocartesian (f ≫ 𝟙 S) (ψ ≫ z.sndMap y e.hom))

variable {A : 𝒜 ⥤ FactorisationOperad.{w}} {B : ℬ ⥤ FactorisationOperad.{w}}
  {P : 𝒳 ⥤ FactorisationOperad.{w}}

/-- **Pairs of tuples** are the tuples of a pullback. -/
theorem HasTuples.of_isPullbackFunctor (hA : HasTuples A) (hB : HasTuples B)
    (h : IsPullbackFunctor Φ Ψ B A) (hP : Ψ ⋙ B = P) : HasTuples P := by
  subst hP
  have lA : HasLifts A := fun R S f x hx => hA.hasImages f x hx
  have lB : HasLifts B := fun R S f x hx => hB.hasImages f x hx
  refine ⟨fun {R S} f D hD => ?_, fun {R X D F} g hD hF E m hm φ hφ => ?_, fun Y z hz => ?_⟩
  · let x := PairOver.self (A := A) h hD
    have := x.isHomLift_fst
    obtain ⟨c, φ, hφ⟩ := lA f (IsHomLift.codomain_eq A (𝟙 R) x.fst.hom)
    obtain ⟨d, ψ, hψ⟩ := lB f hD
    obtain ⟨z⟩ := PairOver.nonempty h (IsHomLift.codomain_eq A f φ) (IsHomLift.codomain_eq B f ψ)
    exact ⟨z.obj, PairOver.map h x z f hφ.toIsHomLift hψ.toIsHomLift,
      PairOver.isStronglyCocartesian h (by simpa) (by simpa)⟩
  · let x := PairOver.self (A := A) h hD
    let y := PairOver.self (A := A) h hF
    let z := fun b => PairOver.self (A := A) h
      (IsHomLift.codomain_eq (Ψ ⋙ B) (positionMap X b) (m b))
    have := x.isHomLift_fst
    have := y.isHomLift_fst
    have hm' := fun b =>
      PairOver.members_of_isStronglyCocartesian h lA lB (x := y) (y := z b) (hm b)
    obtain ⟨θ₁, ⟨h₁, e₁⟩, u₁⟩ := hA.hasMembers g (IsHomLift.codomain_eq A (𝟙 R) x.fst.hom)
      (IsHomLift.codomain_eq A (𝟙 X) y.fst.hom) (fun b => y.fstMap (z b) (m b))
      (fun b => (hm' b).1) (fun b => x.fstMap (z b) (φ b)) fun b =>
        PairOver.isHomLift_fstMap h (x := x) (y := z b) (hφ b)
    obtain ⟨θ₂, ⟨h₂, e₂⟩, u₂⟩ := hB.hasMembers g hD hF (fun b => y.sndMap (z b) (m b))
      (fun b => (hm' b).2) (fun b => x.sndMap (z b) (φ b)) fun b =>
        PairOver.isHomLift_sndMap (x := x) (y := z b) (hφ b)
    refine ⟨PairOver.map h x y g h₁ h₂, ⟨PairOver.isHomLift_map h g h₁ h₂, fun b => ?_⟩,
      fun θ ⟨hθ, e⟩ => PairOver.hom_ext (x := x) (y := y) h ?_ ?_⟩
    · refine PairOver.hom_ext (x := x) (y := z b) h ?_ ?_
      · exact (PairOver.fstMap_comp x y (z b) _ (m b)).trans
          ((congrArg (· ≫ _) (PairOver.fstMap_map h g h₁ h₂)).trans (e₁ b))
      · exact (PairOver.sndMap_comp x y (z b) _ (m b)).trans
          ((congrArg (· ≫ _) (PairOver.sndMap_map h g h₁ h₂)).trans (e₂ b))
    · rw [PairOver.fstMap_map]
      exact u₁ _ ⟨PairOver.isHomLift_fstMap h (x := x) (y := y) hθ, fun b =>
        (PairOver.fstMap_comp x y (z b) θ (m b)).symm.trans (congrArg (x.fstMap (z b)) (e b))⟩
    · rw [PairOver.sndMap_map]
      exact u₂ _ ⟨PairOver.isHomLift_sndMap (x := x) (y := y) hθ, fun b =>
        (PairOver.sndMap_comp x y (z b) θ (m b)).symm.trans (congrArg (x.sndMap (z b)) (e b))⟩
  · let x := fun b => PairOver.self (A := A) h (hz b)
    have := fun b => (x b).isHomLift_fst
    obtain ⟨a, π, ha, hπ⟩ := hA.exists_tuple Y (fun b => Φ.obj (z b)) fun b =>
      IsHomLift.codomain_eq A (𝟙 _) (x b).fst.hom
    obtain ⟨b, ρ, hb, hρ⟩ := hB.exists_tuple Y (fun b => Ψ.obj (z b)) hz
    obtain ⟨y⟩ := PairOver.nonempty h ha hb
    have := y.isHomLift_snd
    exact ⟨y.obj, fun i => PairOver.map h y (x i) (positionMap Y i) (hπ i).toIsHomLift
      (hρ i).toIsHomLift, IsHomLift.domain_eq B (𝟙 Y) y.snd.hom, fun i =>
        PairOver.isStronglyCocartesian h (by simpa using hπ i) (by simpa using hρ i)⟩

end SatakeTheory
