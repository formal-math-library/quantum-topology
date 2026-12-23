import Canon.Topology.Stratified.VariFramed

open CategoryTheory MonoidalCategory

namespace EuclideanStrictFraming

/-- Composing with an identity on the left of an enriched composite.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem eId_tensorHom_eComp {D : Type} [EnrichedCategory SSet.{0} D] {U : SSet.{0}} {P Q : D}
    (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    (eId SSet.{0} P ⊗ₘ m) ≫ eComp SSet.{0} P P Q = (λ_ U).hom ≫ m := by
  rw [tensorHom_def', Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_id_comp (V := SSet.{0}) P Q)).trans (Category.comp_id _)]
  exact leftUnitor_naturality m

/-- Composing with an identity on the right of an enriched composite.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D] {U : SSet.{0}} {P Q : D}
    (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q = (ρ_ U).hom ≫ m := by
  rw [tensorHom_def, Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_comp_id (V := SSet.{0}) P Q)).trans (Category.comp_id _)]
  exact rightUnitor_naturality m

/-- The left side of the naturality square of an identity graded transformation.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem unitBraiding_tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D]
    {U : SSet.{0}} {P Q : D} (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    ((𝟙_ (Center SSet.{0})).2.β U).hom ≫ (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q =
      (λ_ U).hom ≫ m := by
  change ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q = _
  rw [Category.assoc, tensorHom_eId_eComp, Iso.inv_hom_id_assoc]

/-- The identity composed with itself is the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem leftUnitor_inv_eId_tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D] (P : D) :
    (λ_ _).inv ≫ (eId SSet.{0} P ⊗ₘ eId SSet.{0} P) ≫ eComp SSet.{0} P P P = eId SSet.{0} P := by
  rw [eId_tensorHom_eComp, Iso.inv_hom_id_assoc]

/-- The dimension bundle of `ε` (as a tangent functor on `ℤ≥0`) is `ε` on the nose, on hom-objects.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem dimensionBundle_euclidean_map (X Y : NatPoset.Simplicial) :
    (Stratified.dimensionBundle NatPoset.euclidean).map X Y = NatPoset.euclidean.map X Y := by
  show (TopCat.toSSet.map (NatPoset.euclideanTop.map X Y) ≫
      TopCat.toSSet.map (VectInj.dimensionTop.map _ _)) ≫
      TopCat.toSSet.map (NatPoset.euclideanTop.map _ _) =
    TopCat.toSSet.map (NatPoset.euclideanTop.map X Y)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- The strict vari-framing of `ε : ℤ≥0 → Vectinj` read as a tangent functor on `ℤ≥0`: the
identity `ε_ε ≅ ε`, the dimension bundle of `ε` being `ε` itself.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def framing : Stratified.StrictVariFraming NatPoset.euclidean where
  hom :=
    { app X := eId SSet.{0} (NatPoset.euclidean.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (dimensionBundle_euclidean_map X Y)).trans
          (eId_tensorHom_eComp _).symm) }
  inv :=
    { app X := eId SSet.{0} (NatPoset.euclidean.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (dimensionBundle_euclidean_map X Y).symm).trans
          (eId_tensorHom_eComp _).symm) }
  hom_inv_id _ := leftUnitor_inv_eId_tensorHom_eId_eComp _
  inv_hom_id _ := leftUnitor_inv_eId_tensorHom_eId_eComp _

/-- The poset `[n]`: the objects `k ≤ n` of `ℤ≥0`, hom-space a point if `m ≤ k`, else empty.
See more: Ayala–Francis, The cobordism hypothesis, display (2) before Definition 2.24, pdf p. 14.
-/
abbrev Bounded (n : ℕ) : Type := {k : NatPoset // k.val ≤ n}

/-- `[n]` as a topological category.
See more: Ayala–Francis, The cobordism hypothesis, display (2) before Definition 2.24, pdf p. 14.
-/
noncomputable instance instEnrichedCategoryBounded (n : ℕ) :
    EnrichedCategory TopCat.{0} (Bounded n) where
  Hom m k := TopCat.of {_u : Unit // m.1.val ≤ k.1.val}
  id _ := TopCat.ofHom ⟨fun _ => ⟨(), le_rfl⟩, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => ⟨(), p.1.2.trans p.2.2⟩, continuous_of_const fun _ _ => rfl⟩
  id_comp _ _ := by ext
  comp_id _ _ := by ext
  assoc _ _ _ _ := by ext

/-- The source's display (2), `[n] → ℤ≥0 → Vectinj`, `ℝ⁰ ↪ ℝ¹ ↪ ⋯ ↪ ℝⁿ` (topological level).
See more: Ayala–Francis, The cobordism hypothesis, display (2) before Definition 2.24, pdf p. 14.
-/
noncomputable def boundedTop (n : ℕ) : EnrichedFunctor TopCat.{0} (Bounded n) VectInj where
  obj k := NatPoset.euclideanTop.obj k.1
  map m k := NatPoset.euclideanTop.map m.1 k.1
  map_id k := NatPoset.euclideanTop.map_id k.1
  map_comp l m k := NatPoset.euclideanTop.map_comp l.1 m.1 k.1

/-- The source's display (2) as a tangent functor on the simplicial `[n]`.
See more: Ayala–Francis, The cobordism hypothesis, display (2) before Definition 2.24, pdf p. 14.
-/
noncomputable abbrev bounded (n : ℕ) :
    EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} (Bounded n))
      VectInj.Simplicial :=
  EnrichedFunctor.transport TopCat.toSSet (boundedTop n)

/-- The dimension bundle of display (2) is display (2) on the nose, on hom-objects.
See more: Ayala–Francis, The cobordism hypothesis, display (2) before Definition 2.24, pdf p. 14.
-/
theorem dimensionBundle_bounded_map (n : ℕ)
    (X Y : TransportEnrichment TopCat.toSSet.{0} (Bounded n)) :
    (Stratified.dimensionBundle (bounded n)).map X Y = (bounded n).map X Y := by
  show (TopCat.toSSet.map ((boundedTop n).map X Y) ≫
      TopCat.toSSet.map (VectInj.dimensionTop.map _ _)) ≫
      TopCat.toSSet.map (NatPoset.euclideanTop.map _ _) =
    TopCat.toSSet.map ((boundedTop n).map X Y)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- The strict vari-framing of display (2), `[n] → Vectinj`, read as a tangent functor on `[n]`:
the identity, its dimension bundle being itself; its tangent spaces have dimension at most `n`.
See more: Ayala–Francis, The cobordism hypothesis, display (2) before Definition 2.24, pdf p. 14.
-/
noncomputable def boundedFraming (n : ℕ) : Stratified.StrictVariFraming (bounded n) where
  hom :=
    { app X := eId SSet.{0} ((bounded n).obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (dimensionBundle_bounded_map n X Y)).trans
          (eId_tensorHom_eComp _).symm) }
  inv :=
    { app X := eId SSet.{0} ((bounded n).obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (dimensionBundle_bounded_map n X Y).symm).trans
          (eId_tensorHom_eComp _).symm) }
  hom_inv_id _ := leftUnitor_inv_eId_tensorHom_eId_eComp _
  inv_hom_id _ := leftUnitor_inv_eId_tensorHom_eId_eComp _

/-- The tangent spaces of display (2) have dimension at most `n`.
See more: Ayala–Francis, The cobordism hypothesis, display (2) before Definition 2.24, pdf p. 14.
-/
theorem bounded_obj_dim_le (n : ℕ) (X : TransportEnrichment TopCat.toSSet.{0} (Bounded n)) :
    ((bounded n).obj X).dim ≤ n :=
  (show Bounded n from X).2

end EuclideanStrictFraming
