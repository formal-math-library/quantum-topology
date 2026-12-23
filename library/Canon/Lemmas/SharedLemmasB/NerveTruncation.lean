/-
The nerve of a 2-group of bimodule categories over the nerve of its categorical group.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.Naming
import Canon.Lemmas.TensorCat.Picard.Nerve.Pentagon
import Canon.TensorCat.Picard.CategoricalGroupNerve

/-!
# The nerve of a 2-group and the nerve of its truncation

Let `S` be a 2-subgroup of the Brauer–Picard 2-group and `P` its categorical group.  A simplex of
`TensorCat.BimodClass.sSet S` names a simplex of `FurtherTheory.FourthInvariant.classifyingSSet P`:
its bimodule categories name objects, its composites name morphisms, and the isomorphisms on its
tetrahedra, which the second nerve does not keep, make these morphisms associative.

## Main results

* `SharedLemmasB.NerveTruncation.truncate`: the named simplex; it respects faces and degeneracies,
  `truncate_pullback`.
* `SharedLemmasB.NerveTruncation.exists_truncate_eq_iff`: in every dimension exactly the simplices
  whose edges are names are hit.
* `SharedLemmasB.NerveTruncation.toClassifying`: the map of simplicial sets.
-/

noncomputable section

universe w t v₁ u₁

namespace SharedLemmasB.NerveTruncation

open CategoryTheory MonoidalCategory TensorCat TensorCat.BimodClass FurtherTheory

section Unit

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]

/-- An object of a categorical group with a multiplication is the unit. -/
theorem exists_unit_of_mul {X : P} (μ : X ⊗ X ⟶ X) :
    ∃ U : X ≅ 𝟙_ P, μ ≫ U.hom = (U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ P)).hom := by
  have := IsCategoricalGroup.isEquivalence_tensorRight X
  obtain ⟨f, hf⟩ := (tensorRight X).map_surjective (X := X) (Y := 𝟙_ P) (μ ≫ (λ_ X).inv)
  refine ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f), ?_⟩
  change f ▷ X = μ ≫ (λ_ X).inv at hf
  rw [asIso_hom, MonoidalCategory.tensorHom_def, hf, Category.assoc, Category.assoc,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

end Unit

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}

section

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]
  (pres : S.GroupPresentation P) {ι κ : Type}

/-- The simplex of the categorical group that a simplex of the 2-group names. -/
def truncate [Preorder ι] (x : S.Simplex ι) : FourthInvariant.Simplex P ι where
  edge i j p := pres.name (x.edge i j p)
  triangle p q := pres.compositeClass (x.triangle_isComposite p q)
  triangle_assoc p q r :=
    Eq.symm ((GroupPresentation.nonempty_assocIso_iff (pres.isEquiv_nameHom _).2
      (GroupPresentation.names_compositeClass (x.triangle_isComposite p q))
      (GroupPresentation.names_compositeClass (x.triangle_isComposite (p.trans q) r))
      (GroupPresentation.names_compositeClass (x.triangle_isComposite q r))
      (GroupPresentation.names_compositeClass (x.triangle_isComposite p (q.trans r)))).1
        ⟨x.tetrahedron p q r⟩)
  exists_unit _ := exists_unit_of_mul _

/-- Naming respects faces and degeneracies. -/
theorem truncate_pullback [Preorder ι] [Preorder κ] (x : S.Simplex κ) (f : ι →o κ) :
    truncate pres (x.pullback S f) = (truncate pres x).pullback f :=
  rfl

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

/-- Data of a simplex satisfy the pentagons after rescaling by their defects at the least vertex. -/
theorem defect_rescale_bot [LinearOrder ι] [OrderBot ι] (X : PreSimplex S ι) {i j l m n : ι}
    (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
    (X.rescale (X.defect ⊥)).defect i j l m n = 1 := by
  rw [X.defect_rescale _ p q r s, ← mul_div_assoc, div_eq_one]
  have := X.defect_cocycle (bot_le (a := i)) p q r s
  rw [mul_assoc] at this
  rw [mul_assoc, this, ← mul_assoc]

/-- **A simplex of the categorical group is named exactly when its edges are.** -/
theorem exists_truncate_eq_iff [LinearOrder ι] [OrderBot ι] (y : FourthInvariant.Simplex P ι) :
    (∃ x : S.Simplex ι, truncate pres x = y) ↔
      ∀ (i j : ι) (p : i ≤ j), ∃ M : S.Obj, pres.name M = y.edge i j p := by
  refine ⟨fun ⟨x, hx⟩ i j p => ⟨x.edge i j p, by rw [← hx]; rfl⟩, fun h => ?_⟩
  choose e he using h
  obtain ⟨edge, triangle, hassoc, hunit⟩ := y
  obtain rfl : (fun i j p => pres.name (e i j p)) = edge :=
    funext fun i => funext fun j => funext fun p => he i j p
  have hc : ∀ (i j l : ι) (p : i ≤ j) (q : j ≤ l), _ := fun i j l p q =>
    pres.exists_compositeClass_eq (M := e i j p) (N := e j l q) (L := e i l (p.trans q))
      (triangle p q)
  choose c hc hcl using hc
  let T : SimplexFrame S ι := ⟨e, fun p q => c _ _ _ p q⟩
  have hT : ∀ (i j l m : ι) (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      Nonempty (T.Tetrahedron p q r) := fun i j l m p q r => by
    rw [T.nonempty_tetrahedron_iff (fun _ _ => hc _ _ _ _ _) pres p q r]
    change pres.compositeClass (hc _ _ _ p q) ▷ _ ≫ pres.compositeClass (hc _ _ _ _ r) =
      _ ≫ _ ◁ pres.compositeClass (hc _ _ _ q r) ≫ pres.compositeClass (hc _ _ _ p _)
    rw [hcl, hcl, hcl, hcl]
    exact hassoc p q r
  let X : PreSimplex S ι := ⟨T, fun p q r => (hT _ _ _ _ p q r).some⟩
  refine ⟨(X.rescale (X.defect ⊥)).toSimplex (fun p q => hc _ _ _ p q)
    (defect_rescale_bot X), ?_⟩
  unfold truncate
  congr 1
  funext i j l p q
  exact hcl i j l p q

end

/-- The map from the nerve of the 2-group to the nerve of its categorical group. -/
def toClassifying {P : Type (max t (w + 1))} [Category.{max t (w + 1)} P] [MonoidalCategory P]
    [IsCategoricalGroup P] (pres : S.GroupPresentation P) :
    S.sSet ⟶ FourthInvariant.classifyingSSet P where
  app _ := ↾fun x => truncate pres x
  naturality _ _ _ := rfl

end SharedLemmasB.NerveTruncation
