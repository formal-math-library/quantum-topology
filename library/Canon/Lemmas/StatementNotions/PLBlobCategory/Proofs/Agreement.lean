/-
Over a field gluing and evaluation maps give the A∞ category of blob complexes.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.ProductGluing
import Canon.Lemmas.StatementNotions.PLBlobCategory.Agreement

/-!
# The A∞ category of blob complexes, constructed

Over a field the gluing maps of cylinders, the product fields and the evaluation maps form an A∞
category of blob complexes, and every other one agrees with it, up to homotopies of the actions of
families.  Likewise for the modules.

## Main results

* `PLBlob.LocalRelations.BlobCategory.nonempty_and_unique`: there is one category of blob complexes,
  up to homotopy.
* `PLBlob.LocalRelations.BlobCategory.exists_eq_sum_comp_push`: the category, constructed.
* `PLBlob.LocalRelations.BlobCategory.exists_right_eq_sum_comp_push`,
  `PLBlob.LocalRelations.BlobCategory.exists_left_eq_sum_comp_push`: the modules.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.BlobComplex FieldTheoryResults.BlobAction
open StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.LocalRelations.BlobCategory

open OneBall

/-- **Existence and uniqueness**: over a field the blob complexes of the cylinders on any manifold
`Y` form an A∞ category, for every system of fields and all local relations.  Any two of them have
the same composition and product morphisms, and their families act in the same way up to
homotopy. -/
theorem nonempty_and_unique {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : LocalRelations S K) {Y : Manifold n} (d : S.Field Y.bdry) : Nonempty (U.BlobCategory d) ∧
      ∀ A B : U.BlobCategory d, A.comp = B.comp ∧ A.product = B.product ∧
        ∀ x y, Nonempty (Homotopy (A.families x y) (B.families x y)) :=
  ⟨FurtherProofs.BlobGluing.nonempty_blobCategory U d, unique⟩

variable {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)} (U : LocalRelations S K)
  {Y : Manifold n} (d : S.Field Y.bdry)

/-- **The A∞ category of blob complexes, constructed.**  Over a field there are evaluation maps `e`
by which the chains on the homeomorphisms of `Y × [0, 1]` that are products on the boundary act on
its blob complexes.  For any such maps there is an A∞ category of blob complexes with the following
structure.

* The composition unites the diagrams on two adjacent cylinders, on their disjoint union `Z`, and
  glues them.
* The product morphisms are the product fields.
* A family `σ` of homeomorphisms of the interval acts as `e` lets its product `τ` with `Y` act.

Every other A∞ category of blob complexes has the same composition and product morphisms, and its
families act in the same way up to homotopy. -/
theorem exists_eq_sum_comp_push :
    (∀ x y, ∃ e : cylinderHomeoChains K Y ⊗ (U.cylinderComplex d x y).obj .unit ⟶
      (U.cylinderComplex d x y).obj .unit, IsEvaluationMap (Y := Y) U e) ∧
    ∀ {e : ∀ x y, cylinderHomeoChains K Y ⊗ (U.cylinderComplex d x y).obj .unit ⟶
        (U.cylinderComplex d x y).obj .unit} (_ : ∀ x y, IsEvaluationMap (Y := Y) U (e x y)),
    ∃ A : U.BlobCategory d,
      (∀ x y z {a b c : ℝ} (hab : a < b) (hbc : b < c), ∃ (Z : Manifold (n + 1))
        (i : Y.cylinder (.mk hab) → Z) (j : Y.cylinder (.mk hbc) → Z) (h : Manifold.IsSum i j)
        (g : GluingSequence Z (Y.cylinder (.mk (hab.trans hbc)))) (E : Set (S.Field Z.boundary))
        (hE : _) (hD : _), (g.proj ∘ i = Y.cylinderIncl (subset_left hab hbc) ∧
          g.proj ∘ j = Y.cylinderIncl (subset_right hab hbc)) ∧
            A.comp x y z hab hbc = U.sum (C'' := E) h hE ≫ U.push g hD) ∧
      (∀ x J, ∃ u, S.Restricts (Y.cylinderProj J) x.1 u ∧ A.product x J = U.ofField _ u) ∧
      (∀ x y {m q : ℕ} σ τ, IsProductFamily (m := m) σ τ →
        ∀ b : ((U.cylinderComplex d x y).obj .unit).X q,
          pairing (A.families x y) rfl (simplexChain K ⟨σ⟩) b =
            pairing (e x y) rfl (simplexChain K ⟨τ⟩) b) ∧
      ∀ B : U.BlobCategory d, B.comp = A.comp ∧ B.product = A.product ∧
        ∀ x y, Nonempty (Homotopy (B.families x y) (A.families x y)) := by
  obtain ⟨⟨A⟩, -⟩ := nonempty_and_unique U d
  exact ⟨fun x y => (A.actsByEvaluation_families x y).imp fun _ h => h.1,
    fun he => A.exists_eq_of_evaluation he⟩

variable {U d} {M : Manifold (n + 1)} (p : BoundaryPart M Y) {r : S.Field p.rest}
  (A : U.BlobCategory d) {ι : Y.bdry → p.rest}
  (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) (hr : S.Restricts ι r d)
include hι hr

/-- **The right module of blob complexes, constructed.**  If the field `r` on the rest of the
boundary of `M` restricts to `d`, then there is a right module whose action unites the diagrams on
`M` with a collar and on an adjacent cylinder, and glues them.  Every other one has the same action,
and its families act in the same way up to homotopy. -/
theorem exists_right_eq_sum_comp_push : ∃ R : A.RightModule p r,
    (∀ x y {a b c : ℝ} (hab : a < b) (hbc : b < c), ∃ (Z : Manifold (n + 1))
      (i : p.collar (.mk hab) _ (.inl rfl) → Z) (j : Y.cylinder (.mk hbc) → Z)
      (h : Manifold.IsSum i j) (g : GluingSequence Z (p.collar (.mk (hab.trans hbc)) _ (.inl rfl)))
      (E : Set (S.Field Z.boundary)) (hE : _) (hD : _),
        (g.proj ∘ i = p.collarIncl (subset_left hab hbc) ∧
          g.proj ∘ j = p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) ∧
          R.act x y hab hbc = (U.sum h hE : _ ⟶ U.blobComplex E) ≫ U.push g hD) ∧
    ∀ R' : A.RightModule p r, R'.act = R.act ∧
      ∀ x, Nonempty (Homotopy (R'.families x) (R.families x)) := by
  obtain ⟨R⟩ := FurtherProofs.BlobGluing.nonempty_rightModule U p A hι hr
  refine ⟨R, fun x y a b c hab hbc => ?_, fun R' => right_unique R' R⟩
  obtain ⟨Z, i, j, h, g, E, hE, hD, hi, hj, hm⟩ := (R.isGluingMap_act x y hab hbc).exists_eq_comp
  exact ⟨Z, i, j, h, g, E, hE, hD, ⟨hi, hj⟩, hm⟩

/-- **The left module of blob complexes, constructed.** -/
theorem exists_left_eq_sum_comp_push : ∃ L : A.LeftModule p r,
    (∀ x y {a b c : ℝ} (hab : a < b) (hbc : b < c), ∃ (Z : Manifold (n + 1))
      (i : Y.cylinder (.mk hab) → Z) (j : p.collar (.mk hbc) _ (.inr rfl) → Z)
      (h : Manifold.IsSum i j) (g : GluingSequence Z (p.collar (.mk (hab.trans hbc)) _ (.inr rfl)))
      (E : Set (S.Field Z.boundary)) (hE : _) (hD : _),
        (g.proj ∘ i = p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc) ∧
          g.proj ∘ j = p.collarIncl (subset_right hab hbc)) ∧
          L.act x y hab hbc = (U.sum h hE : _ ⟶ U.blobComplex E) ≫ U.push g hD) ∧
    ∀ L' : A.LeftModule p r, L'.act = L.act ∧
      ∀ x, Nonempty (Homotopy (L'.families x) (L.families x)) := by
  obtain ⟨L⟩ := FurtherProofs.BlobGluing.nonempty_leftModule U p A hι hr
  refine ⟨L, fun x y a b c hab hbc => ?_, fun L' => left_unique L' L⟩
  obtain ⟨Z, i, j, h, g, E, hE, hD, hi, hj, hm⟩ := (L.isGluingMap_act x y hab hbc).exists_eq_comp
  exact ⟨Z, i, j, h, g, E, hE, hD, ⟨hi, hj⟩, hm⟩

end PLBlob.LocalRelations.BlobCategory

end
