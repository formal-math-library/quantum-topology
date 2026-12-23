import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Exchange of two cones

A natural map between two additive functors sends a complex to the mapping cone of its values.
This operation commutes with mapping cones, naturally.

## Main results

* `StatementNotions.WebsterWilliamson.swapMap`: the comparison map.
* `StatementNotions.WebsterWilliamson.isIso_swapMap`: it is an isomorphism.
* `StatementNotions.WebsterWilliamson.swapMap_naturality`: it is natural.
-/

open CategoryTheory Limits CochainComplex HomComplex

namespace StatementNotions.WebsterWilliamson

noncomputable section

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D] {a b : D ⥤ D}
  [a.Additive] [b.Additive] (t : a ⟶ b)

/-- A natural map between two functors, on complexes. -/
abbrev natMap (K : CochainComplex D ℤ) :
    (a.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      (b.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
  (NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)).app K

/-- The map between the cones of a natural map at two complexes. -/
abbrev natCone {K L : CochainComplex D ℤ} (f : K ⟶ L) :
    mappingCone (natMap t K) ⟶ mappingCone (natMap t L) :=
  mappingCone.map _ _ ((a.mapHomologicalComplex _).map f) ((b.mapHomologicalComplex _).map f)
    ((NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)).naturality f).symm

theorem natCone_comp {K L M : CochainComplex D ℤ} (f : K ⟶ L) (g : L ⟶ M) :
    natCone t (f ≫ g) = natCone t f ≫ natCone t g := by
  rw [← mappingCone.map_comp]
  simp only [natCone, Functor.map_comp]

/-- The nullhomotopy of the composite of two maps of cones. -/
def swapCochain {K L : CochainComplex D ℤ} (φ : K ⟶ L) :
    Cochain (mappingCone (natMap t K)) (mappingCone (natMap t (mappingCone φ))) (-1) :=
  mappingCone.descCochain _
    (-((mappingCone.inl φ).map a).comp (mappingCone.inl _) (show (-1 : ℤ) + (-1) = -2 by lia))
    (((mappingCone.inl φ).map b).comp (Cochain.ofHom (mappingCone.inr _)) (add_zero _)) (by lia)

theorem δ_swapCochain {K L : CochainComplex D ℤ} (φ : K ⟶ L) :
    δ (-1) 0 (swapCochain t φ) = Cochain.ofHom (natCone t φ ≫ natCone t (mappingCone.inr φ)) := by
  have hn : (Cochain.ofHom (natMap t K)).comp (((mappingCone.inl φ).map b).comp
      (Cochain.ofHom (mappingCone.inr (natMap t (mappingCone φ)))) (add_zero _)) (zero_add _) =
      ((mappingCone.inl φ).map a).comp ((Cochain.ofHom (natMap t (mappingCone φ))).comp
        (Cochain.ofHom (mappingCone.inr (natMap t (mappingCone φ)))) (add_zero 0))
          (add_zero _) := by
    ext p q hpq
    have h := t.naturality ((mappingCone.inl φ).v p q hpq)
    simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
      Cochain.map_v, NatTrans.mapHomologicalComplex_app_f]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))
  rw [swapCochain, mappingCone.δ_descCochain _ _ _ _ _ (by lia)]
  simp only [δ_neg, δ_comp _ _ (show (-1 : ℤ) + (-1) = -2 by lia) 0 0 (-1) (by lia) (by lia)
    (by lia), mappingCone.δ_inl]
  rw [hn, mappingCone.ext_cochain_from_iff _ (-1) 0 (by lia), ← natCone_comp]
  constructor
  · simp [mappingCone.map]
  · simp [mappingCone.map]

/-- The map from the cone of a map of cones to the cone over the cone. -/
def swapMap {K L : CochainComplex D ℤ} (φ : K ⟶ L) :
    mappingCone (natCone t φ) ⟶ mappingCone (natMap t (mappingCone φ)) :=
  mappingCone.desc _ (swapCochain t φ) (natCone t (mappingCone.inr φ)) (δ_swapCochain t φ)

/-- The inverse of the map in one degree. -/
def swapInv {K L : CochainComplex D ℤ} (φ : K ⟶ L) (p : ℤ) :
    (mappingCone (natMap t (mappingCone φ))).X p ⟶ (mappingCone (natCone t φ)).X p :=
  (mappingCone.fst (natMap t (mappingCone φ))).1.v p (p + 1) rfl ≫
      (-(a.map ((mappingCone.fst φ).1.v (p + 1) (p + 1 + 1) rfl) ≫
        (mappingCone.inl (natMap t K)).v (p + 1 + 1) (p + 1) (by lia) ≫
        (mappingCone.inl (natCone t φ)).v (p + 1) p (by lia)) +
      a.map ((mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _)) ≫
        (mappingCone.inl (natMap t L)).v (p + 1) p (by lia) ≫
        (mappingCone.inr (natCone t φ)).f p) +
    (mappingCone.snd (natMap t (mappingCone φ))).v p p (add_zero _) ≫
      (b.map ((mappingCone.fst φ).1.v p (p + 1) rfl) ≫ (mappingCone.inr (natMap t K)).f (p + 1) ≫
        (mappingCone.inl (natCone t φ)).v (p + 1) p (by lia) +
      b.map ((mappingCone.snd φ).v p p (add_zero _)) ≫ (mappingCone.inr (natMap t L)).f p ≫
        (mappingCone.inr (natCone t φ)).f p)

set_option backward.isDefEq.respectTransparency false in
theorem isIso_swapMap {K L : CochainComplex D ℤ} (φ : K ⟶ L) : IsIso (swapMap t φ) := by
  have (p : ℤ) : IsIso ((swapMap t φ).f p) := by
    refine ⟨swapInv t φ p, ?_, ?_⟩
    · rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · rw [mappingCone.ext_from_iff _ (p + 1 + 1) (p + 1) rfl]
        constructor
        · simp [swapMap, swapCochain, swapInv, ← a.map_comp_assoc,
            Cochain.comp_v _ _ (show (-1 : ℤ) + (-1) = -2 by lia) (p + 1 + 1) (p + 1) p (by lia)
              (by lia)]
        · simp [swapMap, swapCochain, swapInv, ← b.map_comp_assoc]
      · rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
        constructor
        · simp [swapMap, swapInv, mappingCone.map, ← a.map_comp_assoc]
        · simp [swapMap, swapInv, mappingCone.map, ← b.map_comp_assoc]
    · rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
      constructor
      · simp [swapMap, swapCochain, swapInv, mappingCone.map,
            Cochain.comp_v _ _ (show (-1 : ℤ) + (-1) = -2 by lia) (p + 1 + 1) (p + 1) p (by lia)
              (by lia)]
        rw [← a.map_comp_assoc, ← a.map_comp_assoc, ← Preadditive.add_comp, ← a.map_add,
          mappingCone.id_X, a.map_id, Category.id_comp]
      · simp [swapMap, swapCochain, swapInv, mappingCone.map]
        rw [← b.map_comp_assoc, ← b.map_comp_assoc, ← Preadditive.add_comp, ← b.map_add,
          mappingCone.id_X, b.map_id, Category.id_comp]
  exact HomologicalComplex.Hom.isIso_of_components _

set_option backward.isDefEq.respectTransparency false in
theorem swapMap_naturality {K L K' L' : CochainComplex D ℤ} (φ : K ⟶ L) (φ' : K' ⟶ L')
    (f : K ⟶ K') (g : L ⟶ L') (h : φ ≫ g = f ≫ φ') :
    mappingCone.map (natCone t φ) (natCone t φ') (natCone t f) (natCone t g)
        (by rw [← natCone_comp, ← natCone_comp, h]) ≫ swapMap t φ' =
      swapMap t φ ≫ natCone t (mappingCone.map φ φ' f g h) := by
  ext p
  rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
  constructor
  · rw [mappingCone.ext_from_iff _ (p + 1 + 1) (p + 1) rfl]
    constructor
    · simp [swapMap, swapCochain, mappingCone.map,
        Cochain.comp_v _ _ (show (-1 : ℤ) + (-1) = -2 by lia) (p + 1 + 1) (p + 1) p (by lia)
          (by lia)]
      rw [← a.map_comp_assoc, ← a.map_comp_assoc, mappingCone.inl_v_desc_f]
      simp
    · simp [swapMap, swapCochain, mappingCone.map]
      rw [← b.map_comp_assoc, ← b.map_comp_assoc, mappingCone.inl_v_desc_f]
      simp
  · rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
    constructor
    · simp [swapMap, mappingCone.map]
      rw [← a.map_comp_assoc, ← a.map_comp_assoc, mappingCone.inr_f_desc_f]
      simp
    · simp [swapMap, mappingCone.map]
      rw [← b.map_comp_assoc, ← b.map_comp_assoc, mappingCone.inr_f_desc_f]
      simp

end

end StatementNotions.WebsterWilliamson
