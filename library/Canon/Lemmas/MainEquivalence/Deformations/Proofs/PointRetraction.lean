import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineOverlap

/-!
# Retractions onto closed points

A point of an affine prestack has a retraction, up to an equivalence, if its map of algebras has a
section.

## Main results

* `SatakeTheory.MainEquivalence.exists_retraction_of_comp_eq_id`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {O : Prestack k} {a z : O.points _⦋0⦌}
  (ha : IsStronglyInitial a) (e : SSet.Edge a z)

include ha

/-- A retraction onto a point, from a triangle of algebras. -/
theorem exists_retraction_pointSlice {τ : (animatedAlgebras k) _⦋2⦌}
    (h₀ : (animatedAlgebras k).δ 0 τ = O.proj.app _ e.edge)
    (h₁ : (animatedAlgebras k).δ 1 τ = (animatedAlgebras k).σ 0 (O.proj.app _ z)) :
    ∃ r : O ⟶ pointSlice O z, IsPointwiseEquivalence (pointSlice.toBase O z ≫ r) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base O
  have := pointSlice.quasicategory_base (pointSlice O z)
  let P := pointSlice O z
  let b := pointSlice.identityPoint O z
  have hb : IsStronglyInitial b := HomInitial.isStronglyInitial_identity z
  have hbz : P.proj.app _ b = O.proj.app _ z :=
    congrArg (O.proj.app _) (pointSlice.toBase_identityPoint O z)
  have hP : leftFibrations P.proj := P.property
  have : InnerFibration P.proj := hP.innerFibration
  obtain ⟨d, hd₁, hd⟩ := hP.exists_lift_edge b ((animatedAlgebras k).δ 2 τ)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).trans ((congrArg _ h₁).trans
      ((δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).trans hbz.symm)))
  obtain ⟨r, hr, hra⟩ := hP.exists_map_of_isStronglyInitial O.proj ha (P.points.δ 0 d)
    ((δ_naturality_apply P.proj 0 d).trans ((congrArg _ hd).trans
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).trans
        ((congrArg _ h₀).trans ((δ_naturality_apply O.proj 1 e.edge).symm.trans
          (congrArg _ e.src_eq))))))
  obtain ⟨t, ht₂, ht₀, ht⟩ := exists_triangle_over P.proj d (r.app _ e.edge)
    ((δ_naturality_apply r 1 e.edge).symm.trans ((congrArg _ e.src_eq).trans hra)).symm τ hd.symm
      (h₀.trans (congrArg (fun φ => φ.app _ e.edge) hr).symm)
  have ht₁ : P.proj.app _ (P.points.δ 1 t) = (animatedAlgebras k).σ 0 (O.proj.app _ z) :=
    (δ_naturality_apply P.proj 1 t).trans ((congrArg _ ht).trans h₁)
  obtain ⟨I⟩ := hP.isInvertibleEdge_of_map (e := P.points.δ 1 t)
    (ht₁ ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
  have hb₁ : P.points.δ 1 (P.points.δ 1 t) = b :=
    (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm.trans ((congrArg _ ht₂).trans hd₁)
  have hz : P.points.δ 0 (P.points.δ 1 t) = r.app _ z :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).trans ((congrArg _ ht₀).trans
      ((δ_naturality_apply r 0 e.edge).symm.trans (congrArg _ e.tgt_eq)))
  refine ⟨ObjectProperty.homMk (Over.homMk r hr),
    isPointwiseEquivalence_of_isStronglyInitial _ hb ?_⟩
  have h : IsStronglyInitial (r.app _ z) := hz ▸ (hb₁ ▸ hb : IsStronglyInitial
    (P.points.δ 1 (P.points.δ 1 t))).of_invStruct I
  exact (congrArg (r.app _) (pointSlice.toBase_identityPoint O z)) ▸ h

/-- **A retraction onto a point**, from a section of the map of algebras. -/
theorem exists_retraction_of_comp_eq_id {C : Type (u + 1)} [Category.{u} C]
    (F : (nerve C : SSet.{u + 1}) ⟶ animatedAlgebras k) {A B : C} {g : A ⟶ B} {σ : B ⟶ A}
    (hσ : σ ≫ g = 𝟙 B) (he : O.proj.app _ e.edge = F.app _ (nerve.edgeMk g).edge) :
    ∃ r : O ⟶ pointSlice O z, IsPointwiseEquivalence (pointSlice.toBase O z ≫ r) := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff σ g (𝟙 B)).2 hσ
  have hz : O.proj.app _ z = F.app (op ⦋0⦌) (nerveEquiv.symm B) :=
    (congrArg _ e.tgt_eq).symm.trans ((δ_naturality_apply O.proj 0 e.edge).trans
      ((congrArg _ he).trans ((δ_naturality_apply F 0 _).symm.trans
        (congrArg _ (nerve.edgeMk g).tgt_eq))))
  refine exists_retraction_pointSlice ha e (τ := F.app _ c.simplex)
    ((δ_naturality_apply F 0 _).symm.trans ((congrArg _ c.d₀).trans he.symm)) ?_
  rw [hz]
  refine (δ_naturality_apply F 1 _).symm.trans ((congrArg _ (c.d₁.trans ?_)).trans
    (σ_naturality_apply F 0 _))
  rw [nerve.edgeMk_id]
  rfl

end SatakeTheory.MainEquivalence
