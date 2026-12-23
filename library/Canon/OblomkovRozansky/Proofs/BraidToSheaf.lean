/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.BraidFactorization
import Canon.Lemmas.FurtherNotions.FullMonoidalSubcategory
import Canon.OblomkovRozansky.Statements

/-!
# The braid group in the convolution category of factorizations

The proof of the construction of the sheaf of a braid.

## Main results

* `OblomkovRozansky.braid_to_sheaf_proved`
-/

noncomputable section

open CategoryTheory MonoidalCategory MatrixFactorization Braid FurtherTheory
open EquivariantFactorization FurtherNotions.OblomkovRozansky

namespace OblomkovRozansky

/-- The proof of `OblomkovRozansky.braid_to_sheaf`.

Route: the convolution is associative by `OblomkovRozansky.convolutionAssociator`, with the pentagon
`OblomkovRozansky.convolutionAssociator_pentagon`, and has a unit by
`OblomkovRozansky.IsUnitFactorization.nonempty_leftUnitor` and
`OblomkovRozansky.IsUnitFactorization.nonempty_rightUnitor`.  This makes the category of all
factorizations monoidal (`OblomkovRozansky.exists_monoidalCategory_convolution`).  The structure
restricts to `MF_n` (`FurtherNotions.exists_monoidalCategory_fullSubcategory`), as convolution keeps the
factorizations of finite rank, up to isomorphism
(`FurtherNotions.OblomkovRozansky.exists_finite_convolutionObj`).  Of the relations between the
crossings, the inverses are `OblomkovRozansky.nonempty_iso_convolutionObj_positive_negative` and
`OblomkovRozansky.nonempty_iso_convolutionObj_negative_positive`; the exchange of distant crossings
is `OblomkovRozansky.nonempty_iso_far` and the cubic relation `OblomkovRozansky.nonempty_iso_cubic`,
both for the inverse crossings, from which those of the crossings follow
(`OblomkovRozansky.braidFactorization_relations`).  So a product of crossings depends only on the
braid of its word (`OblomkovRozansky.nonempty_wordFactorization_congr`), and the classes of the
products form the homomorphism of the braid group
(`OblomkovRozansky.exists_monoidHom_crossingProduct`).  The complex of a braid is the value of the
functor `OblomkovRozansky.closureFunctor` on its class, so it too depends only on the braid.
Departures: the unit and the crossings are given by matrices, in place of the extension lemmas of
pp. 12-13 and 40-42 (`OblomkovRozansky.isUnitFactorization_unitMatrixFactorization`,
`OblomkovRozansky.isPositiveCrossing_positiveCrossingFactorization`,
`OblomkovRozansky.isNegativeCrossing_negativeCrossingFactorization`).  The relations are proved for
factorizations on `𝒳_2` with the matrices of p. 78, to which the crossings are isomorphic
(`FurtherNotions.OblomkovRozansky.nonempty_strandCrossing_iso`).  They are proved for any number of
strands at once, by comparing resolutions of the forms on the images of the products on `𝒳_2`, in
place of the row operations, the reduction by Knörrer periodicity and the induction functors of
Oblomkov and Rozansky. -/
theorem braid_to_sheaf_proved (n : ℕ) (_hn : 1 ≤ n) :
    let MF := EquivariantHomotopyCategory (configurationSpace n 2) (potential n) (split := false)
    let ι : MF ⥤ LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) :=
      ObjectProperty.ι _
    ∃ (_ : MonoidalCategory MF) (C : Fin (n - 1) → Bool → MF),
      Nonempty (tensor MF ⋙ ι ≅ ι.prod ι ⋙ convolution n) ∧
      (∀ i s, Nonempty (ι.obj (C i s) ≅ (Quotient.functor _).obj (strandCrossing i s))) ∧
      (∀ i, Nonempty (C i true ⊗ C i false ≅ 𝟙_ MF) ∧ Nonempty (C i false ⊗ C i true ≅ 𝟙_ MF)) ∧
      (∀ i j : Fin (n - 1), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
        Nonempty (C i true ⊗ C j true ≅ C j true ⊗ C i true)) ∧
      (∀ i j : Fin (n - 1), i.val + 1 = j.val →
        Nonempty (C i true ⊗ C j true ⊗ C i true ≅ C j true ⊗ C i true ⊗ C j true)) ∧
      ∃ B : BraidGroup n →* Skeleton MF,
        (∀ w : List (Fin (n - 1) × Bool), B (BraidGroup.mk n (FreeGroup.mk w)) =
          (w.map fun a => toSkeleton (C a.1 a.2)).prod) ∧
        ∃ S : BraidGroup n → DerivedCategory n, ∀ β X, toSkeleton X = B β →
          Nonempty ((closureFunctor n).obj (ι.obj X) ≅ S β) := by
  intro MF ι
  obtain ⟨M, ⟨τ⟩, ⟨ε⟩, β, hβ⟩ := exists_monoidHom_crossingProduct n
  obtain ⟨_, ⟨_⟩⟩ : ∃ _ : MonoidalCategory MF, Nonempty ι.Monoidal :=
    FurtherNotions.exists_monoidalCategory_fullSubcategory _
      ⟨(homotopyClass n).obj (unitMatrixFactorization n),
        .of_basis (isUnitFactorization_unitMatrixFactorization n).choose, ⟨ε⟩⟩
      fun X Y (_ : Module.Finite ℂ X.as.carrier) (_ : Module.Finite ℂ Y.as.carrier) => by
        obtain ⟨Z, hZ, ⟨e⟩⟩ := exists_finite_convolutionObj X.as Y.as
        exact ⟨(homotopyClass n).obj Z, hZ, ⟨τ.app (X, Y) ≪≫ e⟩⟩
  have : ι.Full := ObjectProperty.full_ι _
  have : ι.Faithful := ObjectProperty.faithful_ι _
  have hC (i : Fin (n - 1)) (s : Bool) :
      Module.Finite ℂ (letterFactorization (i, s)).carrier := by
    cases s
    · exact .of_basis (isNegativeCrossing_negativeCrossingFactorization i).choose
    · exact .of_basis (isPositiveCrossing_positiveCrossingFactorization i).choose
  let C (i : Fin (n - 1)) (s : Bool) : MF :=
    ⟨(homotopyClass n).obj (letterFactorization (i, s)), hC i s⟩
  have hCi (i s) : Nonempty (ι.obj (C i s) ≅ (homotopyClass n).obj (strandCrossing i s)) :=
    (nonempty_strandCrossing_iso (i, s)).map Iso.symm
  -- the product of the classes of the crossings of a word
  let f (w : List (Fin (n - 1) × Bool)) : Skeleton MF :=
    (w.map fun a => toSkeleton (C a.1 a.2)).prod
  have hf (w) : Skeleton.monoidHom ι (f w) = β (BraidGroup.mk n (FreeGroup.mk w)) := by
    induction w with
    | nil => exact (map_one _).trans (map_one (β.comp (BraidGroup.mk n))).symm
    | cons a w ih =>
      have h : Skeleton.monoidHom ι (toSkeleton (C a.1 a.2)) =
          β (BraidGroup.mk n (FreeGroup.mk [a])) := (ι.mapSkeleton_obj_toSkeleton _).trans
        ((toSkeleton_eq_toSkeleton_iff.2 (hCi a.1 a.2)).trans (hβ [a]).symm)
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, ← h, ← ih, ← map_mul]
      rfl
  have key {w w'} (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
      f w = f w' :=
    ι.mapSkeleton_injective ((hf w).trans ((congrArg β h).trans (hf w').symm))
  have hiso {X Y : MF} (h : toSkeleton X = toSkeleton Y) : Nonempty (X ≅ Y) :=
    toSkeleton_eq_toSkeleton_iff.1 h
  let B : BraidGroup n →* Skeleton MF :=
    { toFun := fun β => f (exists_braidWord β).choose
      map_one' := key (w' := []) (exists_braidWord 1).choose_spec
      map_mul' := fun β γ => by
        refine (key (w' := (exists_braidWord β).choose ++ (exists_braidWord γ).choose) ?_).trans ?_
        · rw [(exists_braidWord _).choose_spec, ← FreeGroup.mul_mk, map_mul,
            (exists_braidWord β).choose_spec, (exists_braidWord γ).choose_spec]
        · simp only [f, List.map_append, List.prod_append] }
  refine ⟨_, C, ⟨(Functor.Monoidal.μNatIso ι).symm ≪≫ Functor.isoWhiskerLeft _ τ⟩, hCi,
    fun i => ⟨hiso ?_, hiso ?_⟩, fun i j h => hiso ?_, fun i j h => hiso ?_, B,
    fun w => key (exists_braidWord _).choose_spec,
    fun β => (closureFunctor n).obj (ι.obj ((fromSkeleton MF).obj (B β))),
    fun β X h => ⟨(closureFunctor n).mapIso (ι.mapIso (h ▸ (fromSkeletonToSkeletonIso X).symm))⟩⟩
  · simpa [f, Skeleton.toSkeleton_tensorObj, ← Skeleton.one_eq] using
      key (w := [(i, true), (i, false)]) (w' := []) (by simp [BraidGroup.mk_mk_eq_prod])
  · simpa [f, Skeleton.toSkeleton_tensorObj, ← Skeleton.one_eq] using
      key (w := [(i, false), (i, true)]) (w' := []) (by simp [BraidGroup.mk_mk_eq_prod])
  · simpa [f, Skeleton.toSkeleton_tensorObj] using
      key (w := [(i, true), (j, true)]) (w' := [(j, true), (i, true)])
        (by simpa [BraidGroup.mk_mk_eq_prod] using h.elim BraidGroup.σ_comm BraidGroup.σ_comm')
  · simpa [f, Skeleton.toSkeleton_tensorObj] using
      key (w := [(i, true), (j, true), (i, true)]) (w' := [(j, true), (i, true), (j, true)])
        (by simpa [BraidGroup.mk_mk_eq_prod, mul_assoc] using BraidGroup.σ_braid h)

end OblomkovRozansky

end
