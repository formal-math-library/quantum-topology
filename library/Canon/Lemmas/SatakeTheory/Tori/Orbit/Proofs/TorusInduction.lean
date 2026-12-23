import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.TorusPerfect

/-!
# Induction for the local systems of a torus

A property of prestacks that holds for the point and for the local systems of the multiplicative
group, and is kept by products and by equivalences, holds for the local systems of every torus.  It
may depend on a rank that is additive in products.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.localSystems_torus_rank_induction`
* `SatakeTheory.localSystems_torus_induction`
-/

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- **Induction for the local systems of a torus**, for a property depending on the rank. -/
theorem localSystems_torus_rank_induction {P : ℕ → Prestack k → Prop}
    (hpoint : P 0 (Prestack.point k))
    (hprod : ∀ {a b : ℕ} {U V : Prestack k}, P a U → P b V → P (a + b) (Prestack.prod U V))
    (hequiv : ∀ {a : ℕ} {U V : Prestack k} (f : U ⟶ V),
      InfinityCat.IsEquivalence (Prestack.Hom.points f) → P a U → P a V)
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) (hGm : P 1 (localSystems X Z))
    {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) : P r (localSystems X BG) := by
  have hiso : ∀ {a : ℕ} {U V : Prestack k}, (U ≅ V) → P a U → P a V := fun {_ U V} i h => by
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations U.property
    have : IsIso (Prestack.Hom.points i.hom) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map i.hom))
    exact hequiv i.hom (isEquivalence_of_isIso _) h
  have key : ∀ s : ℕ, ∃ (M : Type) (_ : AddCommGroup M) (_ : M ≃+ (Fin s → ℤ)) (Y : Prestack k)
      (θ : classifyingPoints k (AddMonoidAlgebra k M) ⟶ Y.obj),
      IsClassifyingStack k (AddMonoidAlgebra k M) θ ∧ P s (localSystems X Y) := fun s => by
    induction s with
    | zero =>
      obtain ⟨θ, hθ⟩ := exists_isClassifyingStack_point (k := k)
        (H := AddMonoidAlgebra k (Fin 0 → ℤ)) fun R => ⟨fun p q => Units.ext
          (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun m => by
            rw [show m = 0 from Subsingleton.elim _ _, ← AddMonoidAlgebra.one_def, map_one,
              map_one]) (Subsingleton.elim _ _)))⟩
      exact ⟨_, inferInstance, AddEquiv.refl _, _, θ, hθ, hiso (localSystemsPointIso X).symm hpoint⟩
    | succ s ih =>
      obtain ⟨M, _, eM, Y, θ, hθ, h⟩ := ih
      obtain ⟨i⟩ := exists_affineGroupFunctor_prod_iso k ℤ M
      obtain ⟨θ', hθ'⟩ := exists_isClassifyingStack_prod hζ hθ i
      exact ⟨ℤ × M, inferInstance, (AddEquiv.prodCongr (AddEquiv.refl ℤ) eM).trans
          (Fin.consLinearEquiv ℤ fun _ : Fin (s + 1) => ℤ).toAddEquiv,
        _, θ', hθ', hiso (localSystemsProdIso X Z Y).symm (Nat.add_comm 1 s ▸ hprod hGm h)⟩
  obtain ⟨M, _, eM, Y, θ, hθ, h⟩ := key r
  let π : H ≃ₐc[k] AddMonoidAlgebra k M :=
    e.trans (AddMonoidAlgebra.domCongrBialgEquiv k k eM.symm)
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hθ.2.2 BG.obj BG.property hη.2.1) BG.property (classifyingPointsMap (π : H →ₐc[k] _) ≫ η)
  let f : Y ⟶ BG := ObjectProperty.homMk f₀
  obtain ⟨g, h₁, h₂⟩ := exists_inverse_of_isInducedClassifyingMap (f := f) hη hθ
    (π := (π : H →ₐc[k] AddMonoidAlgebra k M)) π.bijective hf
  exact hequiv (localSystemsMap X f) (isEquivalence_localSystemsMap X h₁ h₂) h

/-- **Induction for the local systems of a torus.** -/
theorem localSystems_torus_induction {P : Prestack k → Prop} (hpoint : P (Prestack.point k))
    (hprod : ∀ {U V : Prestack k}, P U → P V → P (Prestack.prod U V))
    (hequiv : ∀ {U V : Prestack k} (f : U ⟶ V),
      InfinityCat.IsEquivalence (Prestack.Hom.points f) → P U → P V)
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) (hGm : P (localSystems X Z))
    {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) : P (localSystems X BG) :=
  localSystems_torus_rank_induction X (P := fun _ => P) hpoint hprod hequiv hζ hGm hη e

end SatakeTheory

end
