import Canon.Lemmas.PDG.Derived.Fractions
import Canon.Lemmas.PDG.Derived.ShiftK0
import Canon.Lemmas.PDG.Morita.MapsCone
import Canon.Lemmas.PDG.Morita.TensorCone

/-!
# Morita invariance of the Grothendieck group

A functor between derived categories that takes compact objects to compact ones and exact triples
to exact triples gives a homomorphism of Grothendieck groups (`PDG.GrothendieckGroup.exists_map`).
Every exact triple over `A` comes from one over the ground ring along the Morita equivalence
(`PDG.MatrixFrame.Generator.exists_isExactTriple_lift`): a unital generator is a Morita generator
(`PDG.Mod.IsMorita`), and tensoring with such a module is an isomorphism of Grothendieck groups
(`PDG.Mod.IsMorita.exists_grothendieckGroup_equiv`).
-/

noncomputable section

open CategoryTheory Limits Module

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- A functor that preserves compactness and exact triples gives a map of Grothendieck groups. -/
theorem GrothendieckGroup.exists_map (F : DerivedCategory B ⥤ DerivedCategory A)
    (hc : ∀ X, IsCompact.{u} X → IsCompact.{u} (F.obj X))
    (ht : ∀ {X Y Z}, (∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') →
      ∃ f' g' w', IsExactTriple (X := F.obj X) (Y := F.obj Y) (Z := F.obj Z) f' g' w') :
    ∃ φ : GrothendieckGroup B →+ GrothendieckGroup A,
      ∀ X hX, φ (of X hX) = of (F.obj X) (hc X hX) :=
  exists_lift (fun X hX => of _ (hc X hX))
    (fun _ _ _ _ ⟨e⟩ => of_eq_of_iso _ _ (F.mapIso e))
    (fun _ _ _ _ _ _ h => of_eq_add _ _ _ (ht h))

/-- Tensoring with `P` is a Morita equivalence from `B`: it is an equivalence of the derived
categories along which exact triples lift. -/
structure Mod.IsMorita (B : Alg k p δ) (P : Mod A) : Prop where
  /-- It is an equivalence. -/
  isEquivalence : (P.derivedTensor (B := B)).IsEquivalence
  /-- Exact triples lift. -/
  exists_isExactTriple_lift : ∀ {X Y Z : DerivedCategory A},
    (∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') →
    ∃ X' Y' Z' : DerivedCategory B,
      (∃ f' g' w', IsExactTriple (X := X') (Y := Y') (Z := Z') f' g' w') ∧
      Nonempty (P.derivedTensor.obj X' ≅ X) ∧ Nonempty (P.derivedTensor.obj Y' ≅ Y) ∧
      Nonempty (P.derivedTensor.obj Z' ≅ Z)

namespace MatrixFrame.Generator

variable {D : MatrixFrame A} (G : Generator D)
  (hB : Function.Bijective (algebraMap k B.carrier)) (hG : G.IsUnital)

include hG in
/-- A module is, in the derived category, the generator tensored with its equivariant maps. -/
theorem nonempty_toDerived_iso (M : Mod A) :
    Nonempty ((G.P.derivedTensor (B := B)).obj (toDerived ((D.mapsFunctor hB).obj M)) ≅
      toDerived M) := by
  have : IsIso ((derivedQ A).map ((toHomotopy A).map ((G.adjunction hB).counit.app M))) :=
    Localization.inverts (derivedQ A) (quasiIso A) _ ⟨_, G.isQuasiIso_counit hB hG M, rfl⟩
  exact ⟨G.P.derivedTensorIso _ ≪≫ @asIso _ _ _ _ _ this⟩

include hB hG in
/-- Exact triples lift along the Morita equivalence. -/
theorem exists_isExactTriple_lift {X Y Z : DerivedCategory A}
    (h : ∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') :
    ∃ X' Y' Z' : DerivedCategory B,
      (∃ f' g' w', IsExactTriple (X := X') (Y := Y') (Z := Z') f' g' w') ∧
      Nonempty (G.P.derivedTensor.obj X' ≅ X) ∧ Nonempty (G.P.derivedTensor.obj Y' ≅ Y) ∧
      Nonempty (G.P.derivedTensor.obj Z' ≅ Z) := by
  obtain ⟨M, N, v, ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := exists_iso_of_isExactTriple h
  refine ⟨_, _, toDerived ((D.mapsFunctor hB).obj (Mod.cone v)),
    exists_isExactTriple ((D.mapsFunctor hB).map v) (Iso.refl _) (Iso.refl _)
      (toDerivedIso (D.nonempty_mapsConeIso hB v).some),
    ⟨(G.nonempty_toDerived_iso hB hG M).some ≪≫ eX.symm⟩,
    ⟨(G.nonempty_toDerived_iso hB hG N).some ≪≫ eY.symm⟩,
    ⟨(G.nonempty_toDerived_iso hB hG _).some ≪≫ eZ.symm⟩⟩

variable (hcard : (Fintype.card D.ι : k) ≠ 0)

include hB hG hcard in
/-- A unital generator of a frame of invertible rank is a Morita generator. -/
theorem isMorita : G.P.IsMorita B :=
  ⟨G.isEquivalence_derivedTensor hB hcard hG, fun h => G.exists_isExactTriple_lift hB hG h⟩

end MatrixFrame.Generator

namespace Mod.IsMorita

variable {P : Mod A} (h : P.IsMorita B)
  [HasCoproducts.{u} (DerivedCategory A)] [HasCoproducts.{u} (DerivedCategory B)]

include h in
/-- The Morita equivalence takes compact objects to compact ones. -/
theorem isCompact_derivedTensor {X : DerivedCategory B} (hX : IsCompact.{u} X) :
    IsCompact.{u} (P.derivedTensor.obj X) :=
  have := h.isEquivalence
  hX.map P.derivedTensor.asEquivalence

/-- Tensoring with a Morita generator is an isomorphism of Grothendieck groups. -/
theorem exists_grothendieckGroup_equiv :
    ∃ e : GrothendieckGroup B ≃+ GrothendieckGroup A, ∀ X hX,
      e (GrothendieckGroup.of X hX) =
        GrothendieckGroup.of (P.derivedTensor.obj X) (h.isCompact_derivedTensor hX) := by
  have := h.isEquivalence
  let E := (P.derivedTensor (B := B)).asEquivalence
  obtain ⟨φ, hφ⟩ := GrothendieckGroup.exists_map (P.derivedTensor (B := B))
    (fun X => h.isCompact_derivedTensor) fun t => exists_isExactTriple_derivedTensor t P
  obtain ⟨ψ, hψ⟩ := GrothendieckGroup.exists_map E.inverse (fun X hX => hX.map E.symm)
    fun {X Y Z} t => by
      obtain ⟨X', Y', Z', h', ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := h.exists_isExactTriple_lift t
      obtain ⟨M, N, v, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := exists_iso_of_isExactTriple h'
      exact exists_isExactTriple v (E.inverse.mapIso eX.symm ≪≫ (E.unitIso.app X').symm ≪≫ a)
        (E.inverse.mapIso eY.symm ≪≫ (E.unitIso.app Y').symm ≪≫ b)
        (E.inverse.mapIso eZ.symm ≪≫ (E.unitIso.app Z').symm ≪≫ c)
  refine ⟨φ.toAddEquiv ψ ?_ ?_, hφ⟩
  · refine GrothendieckGroup.hom_ext fun X hX => ?_
    rw [AddMonoidHom.comp_apply, hφ, hψ]
    exact GrothendieckGroup.of_eq_of_iso _ hX (E.unitIso.app X).symm
  · refine GrothendieckGroup.hom_ext fun X hX => ?_
    rw [AddMonoidHom.comp_apply, hψ, hφ]
    exact GrothendieckGroup.of_eq_of_iso _ hX (E.counitIso.app X)

end Mod.IsMorita

end PDG
