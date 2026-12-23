import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ArrowPairs

/-!
# Maps of pairs and arrows

Let `b₀` be a point of a prestack in groupoids `B` over an affine scheme `S`, and `Y` a prestack
over `B`. A pair of a point of `Y` and a point of `S` whose images agree is a point of `Y` with an
arrow from `b₀` to its image, and the maps of pairs are the maps in `Y` that respect the arrows.

## Main definition

* `MainEquivalence.pairArrow`: the arrow of a pair.

## Main results

* `MainEquivalence.exists_pairHom`: maps that respect the arrows are maps of pairs.
* `MainEquivalence.pairArrow_pairsOfArrows`: the arrows of a family of pairs.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

section Squares

variable {C : Type*} [Category* C] {b x x' y y' : C} {i : x ≅ y} {i' : x' ≅ y'} {p : b ⟶ y}
  {p' : b ⟶ y'} {f : x ⟶ x'}

/-- Arrows to isomorphic objects and a map of the isomorphisms. -/
theorem comp_inv_comp {g : y ⟶ y'} (w : f ≫ i'.hom = i.hom ≫ g) (h : p ≫ g = p') :
    (p ≫ i.inv) ≫ f = p' ≫ i'.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, w, Iso.inv_hom_id_assoc, h]

/-- A map that respects the arrows gives one of the isomorphic objects. -/
theorem comp_conjugate (h : (p ≫ i.inv) ≫ f = p' ≫ i'.inv) : p ≫ i.inv ≫ f ≫ i'.hom = p' := by
  rw [← Category.assoc p, ← Category.assoc (p ≫ i.inv), h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end Squares

section Pairs

variable {k : Type u} [CommRing k] {Y B : ClassicalPrestack k}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {b₀ : B.obj}

/-- Maps under `b₀` between its pushforwards come from maps of algebras. -/
theorem exists_pointsTo_map_eq {a b : (coyoneda.obj (op (B.p.obj b₀))).Elements}
    {χ : pointLift b₀ a ⟶ pointLift b₀ b} (h : pointLiftHom b₀ a ≫ χ = pointLiftHom b₀ b) :
    ∃ φ : a ⟶ b, (pointsTo b₀).map φ = χ := by
  let e : a.1 ⟶ b.1 := eqToHom (obj_pointLift b₀ a).symm ≫ B.p.map χ ≫ eqToHom (obj_pointLift b₀ b)
  have he : a.2 ≫ e = b.2 := by
    have h' := congrArg (· ≫ eqToHom (obj_pointLift b₀ b)) (congrArg B.p.map h)
    simpa [map_pointLiftHom] using h'
  let φ : a ⟶ b := CategoryOfElements.homMk a b e he
  exact ⟨φ, ((existsUnique_pointLiftMap b₀ φ).choose_spec.2 χ ⟨by simp [φ, e], h⟩).symm⟩

/-- **The arrow of a pair**, from `b₀` to the image of its first point. -/
def pairArrow (a : FiberProductPoint τ (pointsTo b₀)) : b₀ ⟶ τ.obj a.fst :=
  pointLiftHom b₀ a.snd ≫ a.iso.inv

variable {a a' : FiberProductPoint τ (pointsTo b₀)}

/-- Maps of pairs respect the arrows. -/
theorem pairArrow_comp (n : a ⟶ a') : pairArrow a ≫ τ.map n.fst = pairArrow a' :=
  comp_inv_comp n.w (existsUnique_pointLiftMap b₀ n.snd).choose_spec.1.2

/-- Maps of pairs are determined by the maps of their first points. -/
theorem pairHom_ext {n n' : a ⟶ a'} (h : n.fst = n'.fst) : n = n' := by
  refine FiberProductPoint.Hom.ext h (CategoryOfElements.ext _ _ _ ?_)
  have h₁ := @IsHomLift.fac' _ _ _ _ (ofFunctor (coyoneda.obj (op (B.p.obj b₀)))).p _ _ _ _
    (Y.p.map n.fst) n.snd (FiberProductPoint.isHomLift_snd n)
  have h₂ := @IsHomLift.fac' _ _ _ _ (ofFunctor (coyoneda.obj (op (B.p.obj b₀)))).p _ _ _ _
    (Y.p.map n'.fst) n'.snd (FiberProductPoint.isHomLift_snd n')
  exact h₁.trans ((congrArg (fun m => eqToHom _ ≫ Y.p.map m ≫ eqToHom _) h).trans h₂.symm)

/-- **Maps that respect the arrows are maps of pairs.** -/
theorem exists_pairHom (m : a.fst ⟶ a'.fst) (h : pairArrow a ≫ τ.map m = pairArrow a') :
    ∃ n : a ⟶ a', n.fst = m := by
  obtain ⟨φ, hφ⟩ := exists_pointsTo_map_eq (comp_conjugate h)
  exact ⟨⟨m, φ, ((congrArg (a.iso.hom ≫ ·) hφ).trans (Iso.hom_inv_id_assoc _ _)).symm⟩, rfl⟩

end Pairs

/-- The arrows of a family of pairs. -/
theorem pairArrow_pairsOfArrows {k : Type u} [Field k] {Q Y B : ClassicalPrestack k}
    {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {b₀ : B.obj}
    (Θ : Q.toBasedCategory ⥤ᵇ Y.toBasedCategory) {β : ∀ q : Q.obj, b₀ ⟶ τ.obj (Θ.obj q)}
    (hβ : ∀ {q q' : Q.obj} (m : q ⟶ q'), β q ≫ τ.map (Θ.map m) = β q') (q : Q.obj) :
    pairArrow ((pairsOfArrows Θ hβ).obj q) = β q :=
  (existsUnique_hom_pointLift (β q)).choose_spec.1.2

end MainEquivalence

end
