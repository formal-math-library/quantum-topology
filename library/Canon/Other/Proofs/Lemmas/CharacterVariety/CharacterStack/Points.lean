import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationAlgebra

/-!
# Points of the character stack and the algebra of homomorphisms

Every point of the character stack receives a map from the universal point, and such a map is
determined by its conjugating element.
-/

noncomputable section

open CategoryTheory Opposite TensorProduct WithConv

namespace Canon

universe u

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {Γ : Type u} [Group Γ]

open CharacterStackPoint

namespace HomAlgebra

/-- The map at the composite of a homomorphism with a map of algebras. -/
theorem lift_map {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (ρ : Γ →* (affineGroupPoints k O).obj R) :
    lift (((affineGroupPoints k O).map f).hom.comp ρ) = f.hom.comp (lift ρ) :=
  algHom_ext fun γ o ↦ by
    rw [lift_coord, AlgHom.comp_apply, lift_coord]
    rfl

/-- The map at the universal homomorphism is the identity. -/
theorem lift_universal : lift (R := alg k O Γ) universal = AlgHom.id k (HomAlgebra k O Γ) :=
  algHom_ext fun γ o ↦ lift_coord (R := alg k O Γ) universal γ o

/-- The map of the universal point to a point. -/
def fromUniversal (p : CharacterStackPoint (affineGroupPoints k O) Γ) : point k O Γ ⟶ p :=
  ⟨CommAlgCat.ofHom (lift p.hom), 1, fun γ ↦ by
    rw [one_mul, inv_one, mul_one]
    exact map_lift_universal p.hom γ⟩

/-- A map out of the universal point is determined by its conjugating element. -/
theorem fromPoint_ext {p : CharacterStackPoint (affineGroupPoints k O) Γ} {f g : point k O Γ ⟶ p}
    (h : f.conj = g.conj) : f = g := by
  refine CharacterStackPoint.Hom.ext ?_ h
  refine CommAlgCat.hom_ext (algHom_ext fun γ o ↦ ?_)
  have e : (affineGroupPoints k O).map f.ringHom (universal γ) =
      (affineGroupPoints k O).map g.ringHom (universal γ) :=
    mul_left_cancel (mul_right_cancel ((f.conj_hom γ).trans ((g.conj_hom γ).symm.trans (by
        rw [h]))))
  exact congrArg (·.ofConv o) e

/-- The universal point extended to an algebra. -/
abbrev pointOver (R : CommAlgCat.{u} k) : CharacterStackPoint (affineGroupPoints k O) Γ :=
  ⟨baseChange R O Γ, ((affineGroupPoints k O).map (inclusion R)).hom.comp universal⟩

theorem lift_pointOver (R : CommAlgCat.{u} k) :
    lift (pointOver (O := O) (Γ := Γ) R).hom = Algebra.TensorProduct.includeRight := by
  rw [lift_map, lift_universal]
  rfl

/-- The map of the universal point to its extension which conjugates by a point of the group. -/
def conjArrow {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R) :
    point k O Γ ⟶ pointOver R :=
  ⟨CommAlgCat.ofHom (conjMap g), (affineGroupPoints k O).map (scalars R) g, fun γ ↦ by
    erw [map_lift_universal]
    rw [conjugate_apply, MonoidHom.comp_apply]
    group⟩

/-- The automorphism of an extended universal point given by a point of the group. -/
def conjSelf {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R) :
    pointOver (O := O) (Γ := Γ) R ⟶ pointOver R :=
  ⟨CommAlgCat.ofHom (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := HomAlgebra k O Γ))
      (conjMap g) fun _ _ ↦ .all _ _),
    (affineGroupPoints k O).map (scalars R) g, fun γ ↦ by
    refine Eq.trans ?_ ((conjArrow (Γ := Γ) g).conj_hom γ)
    have h : inclusion (O := O) (Γ := Γ) R ≫ CommAlgCat.ofHom (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := HomAlgebra k O Γ))
        (conjMap g) fun _ _ ↦ .all _ _) = CommAlgCat.ofHom (conjMap g) := by
      ext x
      simp
    rw [MonoidHom.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h]
    rfl⟩

/-- Maps out of an extended universal point are determined by the conjugating element and the
values on the scalars. -/
theorem pointOver_ext {R : CommAlgCat.{u} k} {q : CharacterStackPoint (affineGroupPoints k O) Γ}
    {f g : pointOver R ⟶ q} (hc : f.conj = g.conj)
    (hs : scalars R ≫ f.ringHom = scalars R ≫ g.ringHom) : f = g := by
  have h := congrArg CharacterStackPoint.Hom.ringHom
    (fromPoint_ext (f := fromUniversal _ ≫ f) (g := fromUniversal _ ≫ g)
      (by simp [fromUniversal, hc]))
  refine CharacterStackPoint.Hom.ext (CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_)) hc
  · exact congrArg CommAlgCat.Hom.hom hs
  · have h' : (f.ringHom.hom).comp (lift (pointOver (O := O) (Γ := Γ) R).hom) =
        (g.ringHom.hom).comp (lift (pointOver (O := O) (Γ := Γ) R).hom) :=
      congrArg CommAlgCat.Hom.hom h
    rw [lift_pointOver] at h'
    exact h'

@[simp]
theorem conjSelf_conj {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R) :
    (conjSelf (Γ := Γ) g).conj = (affineGroupPoints k O).map (scalars R) g :=
  rfl

theorem scalars_conjSelf {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R) :
    scalars (O := O) (Γ := Γ) R ≫ (conjSelf (Γ := Γ) g).ringHom = scalars R := by
  ext r
  simp [conjSelf]

/-- The change of algebra between extended universal points. -/
def pointOverMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    pointOver (O := O) (Γ := Γ) R ⟶ pointOver S :=
  ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom (AlgHom.id k _)), 1, fun γ ↦ by
    have h : inclusion R ≫ CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom (AlgHom.id k _)) =
        inclusion (O := O) (Γ := Γ) S := by
      ext x
      simp
    rw [one_mul, inv_one, mul_one, MonoidHom.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, h]
    rfl⟩

/-- Conjugations compose by the multiplication of the group. -/
theorem conjSelf_mul {R : CommAlgCat.{u} k} (g g' : (affineGroupPoints k O).obj R) :
    conjSelf (Γ := Γ) (g * g') = conjSelf g' ≫ conjSelf g := by
  refine pointOver_ext ?_ ?_
  · simp only [comp_conj, conjSelf_conj, map_mul, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, scalars_conjSelf]
  · rw [comp_ringHom, ← Category.assoc, scalars_conjSelf, scalars_conjSelf, scalars_conjSelf]

/-- The neutral element conjugates trivially. -/
theorem conjSelf_one {R : CommAlgCat.{u} k} :
    conjSelf (Γ := Γ) (1 : (affineGroupPoints k O).obj R) = 𝟙 (pointOver R) := by
  refine pointOver_ext ?_ ?_
  · simp
  · simp [scalars_conjSelf]

theorem scalars_pointOverMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    scalars R ≫ (pointOverMap (O := O) (Γ := Γ) f).ringHom = f ≫ scalars S := by
  ext r
  simp [pointOverMap]

theorem pointOverMap_conjSelf {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (affineGroupPoints k O).obj R) :
    conjSelf (Γ := Γ) g ≫ pointOverMap f =
      pointOverMap f ≫ conjSelf ((affineGroupPoints k O).map f g) := by
  refine pointOver_ext ?_ ?_
  · simp only [comp_conj, conjSelf_conj]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, scalars_pointOverMap]
    simp [pointOverMap]
  · rw [comp_ringHom, comp_ringHom, ← Category.assoc, scalars_conjSelf, scalars_pointOverMap,
      ← Category.assoc, scalars_pointOverMap, Category.assoc, scalars_conjSelf]

/-- The map of an extended universal point to a point over the same algebra. -/
def evalArrow (q : CharacterStackPoint (affineGroupPoints k O) Γ) : pointOver q.ring ⟶ q :=
  ⟨CommAlgCat.ofHom ((eval q.hom).restrictScalars k), 1, fun γ ↦ by
    have h : inclusion q.ring ≫ CommAlgCat.ofHom ((eval q.hom).restrictScalars k) =
        CommAlgCat.ofHom (lift q.hom) := by
      ext x
      simp
    rw [one_mul, inv_one, mul_one, MonoidHom.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, h]
    exact map_lift_universal q.hom γ⟩

end HomAlgebra

end Canon

end
