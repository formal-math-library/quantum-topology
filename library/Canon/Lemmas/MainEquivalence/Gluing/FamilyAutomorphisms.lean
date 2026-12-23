import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.MainEquivalence.GluingAutomorphism

/-!
# Maps of a glued bundle differ by automorphisms

Let a torsor on a curve be glued by a point of the group over the ground field. Two maps of it to a
family of torsors differ by exactly one automorphism of the gluing over the algebra of the family,
and each automorphism changes a map to another one.

## Main results

* `MainEquivalence.GluingAutomorphism.exists_translateLeft_eq`: two maps differ by an automorphism.
* `MainEquivalence.GluingAutomorphism.exists_hom`: automorphisms change maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra HopfAlgebra.AffineTorsor
  TensorProduct LanglandsStatement ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

section

variable {k H R R' R'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R'']

/-- Points over the ground field are natural. -/
theorem constantPoint_naturality (θ : R →ₐ[k] R')
    (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k H) :
    pointsMap k H θ (constantPoint z R) = constantPoint z R' := by
  rw [constantPoint, constantPoint, pointsMap_pointsMap_apply]
  exact congrArg (fun q ↦ pointsMap k H q _) (Subsingleton.elim _ _)

/-- Changes of the parameters compose. -/
theorem GluingAutomorphism.map_map {γ : Points k H C.A} (U : GluingAutomorphism γ R)
    (θ : R →ₐ[k] R') (θ' : R' →ₐ[k] R'') : (U.map θ).map θ' = U.map (θ'.comp θ) := by
  have h {A : Type u} [CommRing A] [Algebra k A] : (Algebra.TensorProduct.map θ' (.id k A)).comp
      (Algebra.TensorProduct.map θ (.id k A)) = Algebra.TensorProduct.map (θ'.comp θ) (.id k A) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  exact GluingAutomorphism.ext (congrArg (fun q ↦ pointsMap k H q U.fst) h)
    (congrArg (fun q ↦ pointsMap k H q U.snd) h)

end

namespace GluingAutomorphism

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {τ₀ : Hom (Algebra.ofId k _) (unit k H) T.P₀}
  {τ₁ : Hom (Algebra.ofId k _) (unit k H) T.P₁} {γ : Points k H C.A} {f g : R →ₐ[k] R'}

/-- Maps with the same values on trivialisations are equal. -/
theorem eq_of_mapTrivialisation {φ ψ : TwoChartTorsor.Hom f T T'}
    (h₀ : φ.hom₀.mapTrivialisation τ₀ = ψ.hom₀.mapTrivialisation τ₀)
    (h₁ : φ.hom₁.mapTrivialisation τ₁ = ψ.hom₁.mapTrivialisation τ₁) : φ = ψ := by
  have e₀ : φ.hom₀ = ψ.hom₀ := τ₀.extend_unique (congrArg Hom.toAlgHom h₀)
  have e₁ : φ.hom₁ = ψ.hom₁ := τ₁.extend_unique (congrArg Hom.toAlgHom h₁)
  have e : φ.homOverlap = ψ.homOverlap := T.ι₀.extend_unique (φ.comm₀.trans
    ((congrArg (fun u : Hom _ T.P₀ T'.P₀ ↦ T'.ι₀.toAlgHom.comp u.toAlgHom) e₀).trans ψ.comm₀.symm))
  exact TwoChartTorsor.Hom.ext (congrArg Hom.toAlgHom e₀) (congrArg Hom.toAlgHom e₁)
    (congrArg Hom.toAlgHom e)

variable (hτ : translateLeft (pointsMap k H (Algebra.TensorProduct.includeRight : _ →ₐ[k] R ⊗[k] _)
    γ) (T.ι₁.mapTrivialisation τ₁) = T.ι₀.mapTrivialisation τ₀)

include hτ

/-- The images of the trivialisations of a glued family are glued by the same point. -/
theorem translateLeft_mapTrivialisation (φ : TwoChartTorsor.Hom f T T') :
    translateLeft (pointsMap k H (Algebra.TensorProduct.includeRight : _ →ₐ[k] R' ⊗[k] _) γ)
        (T'.ι₁.mapTrivialisation (φ.hom₁.mapTrivialisation τ₁)) =
      T'.ι₀.mapTrivialisation (φ.hom₀.mapTrivialisation τ₀) := by
  have h₀ : φ.homOverlap.mapTrivialisation (T.ι₀.mapTrivialisation τ₀) =
      T'.ι₀.mapTrivialisation (φ.hom₀.mapTrivialisation τ₀) :=
    Hom.ext (AlgHom.ext fun x ↦ DFunLike.congr_fun φ.comm₀ (τ₀.toAlgHom x))
  have h₁ : φ.homOverlap.mapTrivialisation (T.ι₁.mapTrivialisation τ₁) =
      T'.ι₁.mapTrivialisation (φ.hom₁.mapTrivialisation τ₁) :=
    Hom.ext (AlgHom.ext fun x ↦ DFunLike.congr_fun φ.comm₁ (τ₁.toAlgHom x))
  rw [← h₀, ← h₁, ← hτ, Hom.mapTrivialisation_translateLeft, pointsMap_pointsMap_apply]
  exact congrArg (fun j ↦ translateLeft (pointsMap k H j γ) _) (AlgHom.ext fun a ↦ by simp)

/-- **Two maps of a glued family differ by an automorphism.** -/
theorem exists_translateLeft_eq (φ : TwoChartTorsor.Hom f T T') (ψ : TwoChartTorsor.Hom g T T') :
    ∃ u : GluingAutomorphism γ R',
      translateLeft u.fst (φ.hom₀.mapTrivialisation τ₀) = ψ.hom₀.mapTrivialisation τ₀ ∧
        translateLeft u.snd (φ.hom₁.mapTrivialisation τ₁) = ψ.hom₁.mapTrivialisation τ₁ := by
  obtain ⟨u₀, h₀, -⟩ := existsUnique_translateLeft_eq (φ.hom₀.mapTrivialisation τ₀)
    (ψ.hom₀.mapTrivialisation τ₀)
  obtain ⟨u₁, h₁, -⟩ := existsUnique_translateLeft_eq (φ.hom₁.mapTrivialisation τ₁)
    (ψ.hom₁.mapTrivialisation τ₁)
  refine ⟨⟨u₀, u₁, (existsUnique_translateLeft_eq
    (T'.ι₁.mapTrivialisation (φ.hom₁.mapTrivialisation τ₁)) _).unique ?_ rfl⟩, h₀, h₁⟩
  have h := translateLeft_mapTrivialisation hτ ψ
  rw [← h₀, ← h₁, Hom.mapTrivialisation_translateLeft, Hom.mapTrivialisation_translateLeft,
    ← translateLeft_mapTrivialisation hτ φ, translateLeft_translateLeft,
    translateLeft_translateLeft] at h
  exact h

/-- **Automorphisms change the maps of a glued family.** -/
theorem exists_hom (φ : TwoChartTorsor.Hom f T T') (u : GluingAutomorphism γ R') :
    ∃ ψ : TwoChartTorsor.Hom f T T',
      translateLeft u.fst (φ.hom₀.mapTrivialisation τ₀) = ψ.hom₀.mapTrivialisation τ₀ ∧
        translateLeft u.snd (φ.hom₁.mapTrivialisation τ₁) = ψ.hom₁.mapTrivialisation τ₁ := by
  obtain ⟨F₀, h₀, -⟩ := τ₀.existsUnique_extend (χ := Algebra.TensorProduct.map f (.id k C.A₀))
    (fun c ↦ (AlgHom.commutes _ c).symm) (translateLeft u.fst (φ.hom₀.mapTrivialisation τ₀))
  obtain ⟨F₁, h₁, -⟩ := τ₁.existsUnique_extend (χ := Algebra.TensorProduct.map f (.id k C.A₁))
    (fun c ↦ (AlgHom.commutes _ c).symm) (translateLeft u.snd (φ.hom₁.mapTrivialisation τ₁))
  obtain ⟨F, hF, -⟩ := (T.ι₁.mapTrivialisation τ₁).existsUnique_extend
    (χ := Algebra.TensorProduct.map f (.id k C.A)) (fun c ↦ (AlgHom.commutes _ c).symm)
    (T'.ι₁.mapTrivialisation (translateLeft u.snd (φ.hom₁.mapTrivialisation τ₁)))
  have h : F.mapTrivialisation (T.ι₀.mapTrivialisation τ₀) =
      T'.ι₀.mapTrivialisation (translateLeft u.fst (φ.hom₀.mapTrivialisation τ₀)) := by
    have hF : F.mapTrivialisation (T.ι₁.mapTrivialisation τ₁) = _ := Hom.ext hF
    rw [← hτ, Hom.mapTrivialisation_translateLeft, hF,
      Hom.mapTrivialisation_translateLeft, Hom.mapTrivialisation_translateLeft,
      ← translateLeft_mapTrivialisation hτ φ, translateLeft_translateLeft,
      translateLeft_translateLeft, ← u.comm, pointsMap_pointsMap_apply]
    exact congrArg (fun j ↦ translateLeft (pointsMap k H j γ * _) _) (AlgHom.ext fun a ↦ by simp)
  have hf {A : Type u} [CommRing A] [Algebra k A] (i : A →ₐ[k] C.A) (x : R ⊗[k] A) :
      Algebra.TensorProduct.map f (.id k C.A) (Algebra.TensorProduct.map (.id k R) i x) =
        Algebra.TensorProduct.map (.id k R') i (Algebra.TensorProduct.map f (.id k A) x) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp
  have c₁ : F.toAlgHom.comp T.ι₁.toAlgHom = T'.ι₁.toAlgHom.comp F₁.toAlgHom :=
    congrArg Hom.toAlgHom (τ₁.extend_unique (T'' := T'.P)
      (χ := (Algebra.TensorProduct.map f (.id k C.A)).comp ((C.res₁ R).restrictScalars k))
      (e := F.comp T.ι₁ fun _ ↦ rfl) (e' := T'.ι₁.comp F₁ (hf C.i₁))
      (hF.trans (congrArg T'.ι₁.toAlgHom.comp h₁).symm))
  have c₀ : F.toAlgHom.comp T.ι₀.toAlgHom = T'.ι₀.toAlgHom.comp F₀.toAlgHom :=
    congrArg Hom.toAlgHom (τ₀.extend_unique (T'' := T'.P)
      (χ := (Algebra.TensorProduct.map f (.id k C.A)).comp ((C.res₀ R).restrictScalars k))
      (e := F.comp T.ι₀ fun _ ↦ rfl) (e' := T'.ι₀.comp F₀ (hf C.i₀))
      ((congrArg Hom.toAlgHom h).trans (congrArg T'.ι₀.toAlgHom.comp h₀).symm))
  exact ⟨⟨F₀.toAlgHom, F₁.toAlgHom, F.toAlgHom, F₀.map_algebraMap, F₁.map_algebraMap,
    F.map_algebraMap, F₀.isEquivariant, F₁.isEquivariant, F.isEquivariant, c₀, c₁⟩,
    (Hom.ext h₀).symm, (Hom.ext h₁).symm⟩

end GluingAutomorphism

end MainEquivalence

end
