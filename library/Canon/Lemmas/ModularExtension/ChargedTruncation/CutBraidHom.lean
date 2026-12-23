import Canon.Lemmas.ModularExtension.ChargedTruncation.CutHexagon
import Mathlib.Tactic.Module

/-!
# The hexagons between cut objects

* `HigherFusion.Truncation.cutAssocHom`, `cutAssocInvHom`, `cutBraidHom`, `cutBraidInvHom`: the
  twisted associator and braiding between cut products.
* `HigherFusion.Truncation.cut_hexagon`, `HigherFusion.Truncation.cut_hexagon'`: the hexagons of
  the twisted braiding and the twisted associator between the cut products.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first cut through the cut objects. -/
theorem cutLeft_eq [IsIdempotentComplete Z] (a b c : Z) :
    T.cutρ (a ⊗ b) ▷ c ≫ T.cutρ ((T.cutObj (a ⊗ b)).obj ⊗ c) ≫
      T.cutι ((T.cutObj (a ⊗ b)).obj ⊗ c) ≫ T.cutι (a ⊗ b) ▷ c = T.cutLeft a b c := by
  rw [cutρ_ι_assoc, T.cut_comp (T.cutι (a ⊗ b) ▷ c), ← comp_whiskerRight_assoc, cutρ_ι]
  rfl

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second cut through the cut objects. -/
theorem cutRight_eq [IsIdempotentComplete Z] (a b c : Z) :
    (α_ a b c).hom ≫ a ◁ T.cutρ (b ⊗ c) ≫ T.cutρ (a ⊗ (T.cutObj (b ⊗ c)).obj) ≫
      T.cutι (a ⊗ (T.cutObj (b ⊗ c)).obj) ≫ a ◁ T.cutι (b ⊗ c) ≫ (α_ a b c).inv =
        T.cutRight a b c := by
  rw [cutρ_ι_assoc, reassoc_of% T.cut_comp (a ◁ T.cutι (b ⊗ c)),
    ← whiskerLeft_comp_assoc, cutρ_ι]
  simp [cutRight]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first cut is idempotent. -/
theorem cutLeft_cutLeft (a b c : Z) : T.cutLeft a b c ≫ T.cutLeft a b c = T.cutLeft a b c := by
  rw [cutLeft, Category.assoc, reassoc_of% T.cut_comp (T.cut.app (a ⊗ b) ▷ c)]
  simp only [← comp_whiskerRight_assoc]
  exact congrArg₂ (fun g h => g ▷ c ≫ h) (T.cut_comp_cut _) (T.cut_comp_cut _)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second cut is idempotent. -/
theorem cutRight_cutRight (a b c : Z) :
    T.cutRight a b c ≫ T.cutRight a b c = T.cutRight a b c := by
  simp only [cutRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% T.cut_comp (a ◁ T.cut.app (b ⊗ c))]
  simp only [← whiskerLeft_comp_assoc]
  refine (congrArg (fun g => (α_ a b c).hom ≫ a ◁ g ≫ T.cut.app _ ≫ T.cut.app _ ≫ (α_ a b c).inv)
    (T.cut_comp_cut _)).trans ?_
  exact congrArg (fun h => (α_ a b c).hom ≫ a ◁ T.cut.app (b ⊗ c) ≫ h)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (T.cut_comp_cut _)))

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second cut, followed by the associator, through the cut objects. -/
theorem cutRight_eq' [IsIdempotentComplete Z] (a b c : Z) :
    (α_ a b c).hom ≫ a ◁ T.cutρ (b ⊗ c) ≫ T.cutρ (a ⊗ (T.cutObj (b ⊗ c)).obj) ≫
      T.cutι (a ⊗ (T.cutObj (b ⊗ c)).obj) ≫ a ◁ T.cutι (b ⊗ c) =
        T.cutRight a b c ≫ (α_ a b c).hom := by
  rw [← cutRight_eq]
  simp

variable [IsIdempotentComplete Z] {R : Type w} [CommRing R] [Linear R Z] (lam mu : R)

omit [IsIdempotentComplete Z] [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted composite absorbs the first cut. -/
theorem cutLeft_cutAssoc (a b c : Z) :
    T.cutLeft a b c ≫ T.cutAssoc lam a b c = T.cutAssoc lam a b c := by
  rw [cutAssoc, reassoc_of% T.cutLeft_cutLeft a b c]

omit [IsIdempotentComplete Z] [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted composite absorbs the second cut. -/
theorem cutAssoc_cutRight (a b c : Z) :
    T.cutAssoc lam a b c ≫ T.cutRight a b c = T.cutAssoc lam a b c := by
  simp only [cutAssoc, Category.assoc, T.cutRight_cutRight a b c]

omit [IsIdempotentComplete Z] [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The inverse composite absorbs the first cut. -/
theorem cutAssocInv_cutLeft (a b c : Z) :
    T.cutAssocInv lam a b c ≫ T.cutLeft a b c = T.cutAssocInv lam a b c := by
  simp only [cutAssocInv, Category.assoc, T.cutLeft_cutLeft a b c]

omit [IsIdempotentComplete Z] [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The inverse composite absorbs the second cut. -/
theorem cutRight_cutAssocInv (a b c : Z) :
    T.cutRight a b c ≫ T.cutAssocInv lam a b c = T.cutAssocInv lam a b c := by
  rw [cutAssocInv, reassoc_of% T.cutRight_cutRight a b c]

/-- The twisted associator between cut products. -/
noncomputable def cutAssocHom (a b c : Z) :
    (T.cutObj ((T.cutObj (a ⊗ b)).obj ⊗ c)).obj ⟶ (T.cutObj (a ⊗ (T.cutObj (b ⊗ c)).obj)).obj :=
  T.cutι _ ≫ T.cutι (a ⊗ b) ▷ c ≫ T.twistScalar lam a b c ≫ (α_ a b c).hom ≫
    a ◁ T.cutρ (b ⊗ c) ≫ T.cutρ _

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted associator is the composite of the twisted cuts. -/
theorem cutAssocHom_eq (a b c : Z) :
    T.cutAssocHom lam a b c = T.cutι _ ≫ T.cutι (a ⊗ b) ▷ c ≫ T.cutAssoc lam a b c ≫
      (α_ a b c).hom ≫ a ◁ T.cutρ (b ⊗ c) ≫ T.cutρ _ := by
  rw [cutAssocHom, cutAssoc, ← cutLeft_eq, ← cutRight_eq]
  simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]

/-- The inverse of the twisted associator between cut products. -/
noncomputable def cutAssocInvHom (a b c : Z) :
    (T.cutObj (a ⊗ (T.cutObj (b ⊗ c)).obj)).obj ⟶ (T.cutObj ((T.cutObj (a ⊗ b)).obj ⊗ c)).obj :=
  T.cutι _ ≫ a ◁ T.cutι (b ⊗ c) ≫ (α_ a b c).inv ≫ T.twistScalar lam a b c ≫
    T.cutρ (a ⊗ b) ▷ c ≫ T.cutρ _

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The inverse is the composite of the twisted cuts in the other order. -/
theorem cutAssocInvHom_eq (a b c : Z) :
    T.cutAssocInvHom lam a b c = T.cutι _ ≫ a ◁ T.cutι (b ⊗ c) ≫ (α_ a b c).inv ≫
      T.cutAssocInv lam a b c ≫ T.cutρ (a ⊗ b) ▷ c ≫ T.cutρ _ := by
  rw [cutAssocInvHom, cutAssocInv, ← cutLeft_eq, ← cutRight_eq]
  simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]

/-- The twisted braiding between cut products. -/
noncomputable def cutBraidHom (a b : Z) :
    (T.cutObj (a ⊗ b)).obj ⟶ (T.cutObj (b ⊗ a)).obj :=
  T.cutι _ ≫ T.cutBraid mu a b ≫ T.cutρ _

omit [MonoidalPreadditive Z] in
/-- The braiding of the cut product with an object, at the other end. -/
theorem cutRight_cutBraid (a b c : Z) :
    (α_ a b c).hom ≫ a ◁ T.cutρ (b ⊗ c) ≫ T.cutρ _ ≫
      T.cutBraidHom mu a (T.cutObj (b ⊗ c)).obj ≫ T.cutι _ ≫ T.cutι (b ⊗ c) ▷ a =
        T.cutRight a b c ≫ (α_ a b c).hom ≫ T.cutBraid mu a (b ⊗ c) := by
  have h : T.cutBraid mu a (T.cutObj (b ⊗ c)).obj ≫ T.cutι (b ⊗ c) ▷ a =
      a ◁ T.cutι (b ⊗ c) ≫ T.cutBraid mu a (b ⊗ c) := by
    simpa using (T.cutBraid_naturality mu (𝟙 a) (T.cutι (b ⊗ c))).symm
  rw [← cutRight_eq, cutBraidHom]
  simp only [Category.assoc, cutρ_ι_assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% T.cut_comp (T.cutBraid mu a (T.cutObj (b ⊗ c)).obj), ← Category.assoc
    (T.cut.app _) (T.cut.app _), T.cut_comp_cut, h]

omit [MonoidalPreadditive Z] in
/-- The braiding of the cut product with an object, at the other end. -/
theorem cutLeft_cutBraid (a b c : Z) :
    T.cutρ (a ⊗ b) ▷ c ≫ T.cutρ _ ≫ T.cutBraidHom mu (T.cutObj (a ⊗ b)).obj c ≫
      T.cutι _ ≫ c ◁ T.cutι (a ⊗ b) = T.cutLeft a b c ≫ T.cutBraid mu (a ⊗ b) c := by
  have h : T.cutBraid mu (T.cutObj (a ⊗ b)).obj c ≫ c ◁ T.cutι (a ⊗ b) =
      T.cutι (a ⊗ b) ▷ c ≫ T.cutBraid mu (a ⊗ b) c := by
    simpa using (T.cutBraid_naturality mu (T.cutι (a ⊗ b)) (𝟙 c)).symm
  rw [← cutLeft_eq, cutBraidHom]
  simp only [Category.assoc, cutρ_ι_assoc]
  rw [← reassoc_of% T.cut_comp (T.cutBraid mu (T.cutObj (a ⊗ b)).obj c), ← Category.assoc
    (T.cut.app _) (T.cut.app _), T.cut_comp_cut, h]

/-- The inverse of the twisted braiding between cut products. -/
noncomputable def cutBraidInvHom (mu' : R) (a b : Z) :
    (T.cutObj (b ⊗ a)).obj ⟶ (T.cutObj (a ⊗ b)).obj :=
  T.cutι _ ≫ (β_ a b).inv ≫ T.twistPair mu' a b ≫ T.cutρ _

omit [MonoidalPreadditive Z] in
/-- The twisted braiding between cut products is natural. -/
theorem cutBraidHom_naturality {a a' b b' : Z} (g : a ⟶ a') (h : b ⟶ b') :
    (T.cutι _ ≫ (g ⊗ₘ h) ≫ T.cutρ _) ≫ T.cutBraidHom mu a' b' =
      T.cutBraidHom mu a b ≫ T.cutι _ ≫ (h ⊗ₘ g) ≫ T.cutρ _ := by
  simp only [cutBraidHom, Category.assoc, cutρ_ι_assoc]
  rw [reassoc_of% T.cut_comp (T.cutBraid mu a' b'), reassoc_of% T.cut_comp (h ⊗ₘ g),
    T.cut_cutρ, reassoc_of% T.cutBraid_naturality mu g h]

omit [IsIdempotentComplete Z] [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- Multiplying by a number and by its inverse. -/
theorem twistPair_twistPair {mu' : R} (h : mu * mu' = 1) (a b : Z) :
    T.twistPair mu a b ≫ T.twistPair mu' a b = 𝟙 (a ⊗ b) := by
  have hx : (T.x.app a ⊗ₘ T.x.app b) ≫ (T.x.app a ⊗ₘ T.x.app b) = T.x.app a ⊗ₘ T.x.app b := by
    rw [tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (T.x_comp_x a) (T.x_comp_x b)
  simp only [twistPair, Preadditive.comp_add, Preadditive.add_comp, Linear.smul_comp,
    Linear.comp_smul, hx]
  simp only [Functor.id_obj, Category.id_comp, Category.comp_id]
  match_scalars <;> first | ring1 | linear_combination h

omit [MonoidalPreadditive Z] in
/-- The twisted braiding between cut products and its inverse. -/
theorem cutBraidHom_cutBraidInvHom {mu' : R} (h : mu * mu' = 1) (a b : Z) :
    T.cutBraidHom mu a b ≫ T.cutBraidInvHom mu' a b = 𝟙 _ ∧
      T.cutBraidInvHom mu' a b ≫ T.cutBraidHom mu a b = 𝟙 _ := by
  have h' : mu' * mu = 1 := by linear_combination h
  constructor
  · simp only [cutBraidHom, cutBraidInvHom, cutBraid, Category.assoc, cutρ_ι_assoc]
    rw [← reassoc_of% T.cut_comp (β_ a b).hom, Iso.hom_inv_id_assoc,
      reassoc_of% T.cut_comp (T.twistPair mu' a b), T.cut_cutρ,
      reassoc_of% T.twistPair_twistPair mu h a b, cutι_ρ]
  · simp only [cutBraidHom, cutBraidInvHom, cutBraid, Category.assoc, cutρ_ι_assoc]
    rw [← reassoc_of% T.cut_comp (T.twistPair mu' a b),
      reassoc_of% T.twistPair_twistPair mu' h' a b, reassoc_of% T.cut_comp (β_ a b).hom,
      T.cut_cutρ, Iso.inv_hom_id_assoc, cutι_ρ]

variable {τ k : R} [MonoidalLinear R Z] (hT : T.IsCoherent τ k) (hmu : mu * mu = lam * k)
include hT hmu

/-- **The first hexagon between cut products.** -/
theorem cut_hexagon {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) :
    T.cutAssocHom lam a b c ≫ T.cutBraidHom mu a (T.cutObj (b ⊗ c)).obj ≫
        T.cutAssocHom lam b c a =
      (T.cutι _ ≫ T.cutBraidHom mu a b ▷ c ≫ T.cutρ _) ≫ T.cutAssocHom lam b a c ≫
        (T.cutι _ ≫ b ◁ T.cutBraidHom mu a c ≫ T.cutρ _) := by
  have hL : T.cutAssocHom lam a b c ≫ T.cutBraidHom mu a (T.cutObj (b ⊗ c)).obj ≫
      T.cutAssocHom lam b c a = T.cutι _ ≫ T.cutι (a ⊗ b) ▷ c ≫ T.hexLeft lam mu a b c ≫
        (α_ b c a).hom ≫ b ◁ T.cutρ (c ⊗ a) ≫ T.cutρ _ := by
    rw [cutAssocHom_eq, cutAssocHom_eq, hexLeft]
    simp only [Category.assoc]
    rw [reassoc_of% T.cutRight_cutBraid mu a b c, reassoc_of% T.cutAssoc_cutRight lam a b c]
  have hR : (T.cutι _ ≫ T.cutBraidHom mu a b ▷ c ≫ T.cutρ _) ≫ T.cutAssocHom lam b a c ≫
      (T.cutι _ ≫ b ◁ T.cutBraidHom mu a c ≫ T.cutρ _) =
      T.cutι _ ≫ T.cutι (a ⊗ b) ▷ c ≫ T.hexRight lam mu a b c ≫
        (α_ b c a).hom ≫ b ◁ T.cutρ (c ⊗ a) ≫ T.cutρ _ := by
    rw [cutAssocHom_eq, hexRight, cutBraidHom, cutBraidHom]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% T.cutLeft_eq b a c, reassoc_of% T.cutRight_eq' b a c,
      reassoc_of% T.cutLeft_cutAssoc lam b a c, reassoc_of% T.cutAssoc_cutRight lam b a c]
  rw [hL, hR, T.cutBraid_hexagon lam mu hT hmu ha hb hc]

/-- **The second hexagon between cut products.** -/
theorem cut_hexagon' {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) :
    T.cutAssocInvHom lam a b c ≫ T.cutBraidHom mu (T.cutObj (a ⊗ b)).obj c ≫
        T.cutAssocInvHom lam c a b =
      (T.cutι _ ≫ a ◁ T.cutBraidHom mu b c ≫ T.cutρ _) ≫ T.cutAssocInvHom lam a c b ≫
        (T.cutι _ ≫ T.cutBraidHom mu a c ▷ b ≫ T.cutρ _) := by
  have hL : T.cutAssocInvHom lam a b c ≫ T.cutBraidHom mu (T.cutObj (a ⊗ b)).obj c ≫
      T.cutAssocInvHom lam c a b = T.cutι _ ≫ a ◁ T.cutι (b ⊗ c) ≫ (α_ a b c).inv ≫
        T.hexLeft' lam mu a b c ≫ T.cutρ (c ⊗ a) ▷ b ≫ T.cutρ _ := by
    rw [cutAssocInvHom_eq, cutAssocInvHom_eq, hexLeft']
    simp only [Category.assoc]
    rw [reassoc_of% T.cutLeft_cutBraid mu a b c, reassoc_of% T.cutAssocInv_cutLeft lam a b c]
  have hR : (T.cutι _ ≫ a ◁ T.cutBraidHom mu b c ≫ T.cutρ _) ≫ T.cutAssocInvHom lam a c b ≫
      (T.cutι _ ≫ T.cutBraidHom mu a c ▷ b ≫ T.cutρ _) =
      T.cutι _ ≫ a ◁ T.cutι (b ⊗ c) ≫ (α_ a b c).inv ≫
        T.hexRight' lam mu a b c ≫ T.cutρ (c ⊗ a) ▷ b ≫ T.cutρ _ := by
    have e : a ◁ T.cutρ (c ⊗ b) ≫ T.cutρ _ ≫ T.cutι _ ≫ a ◁ T.cutι (c ⊗ b) ≫
        (α_ a c b).inv = (α_ a c b).inv ≫ T.cutRight a c b := by
      rw [← cutRight_eq]
      simp
    rw [cutAssocInvHom_eq, hexRight', cutBraidHom, cutBraidHom]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% T.cutLeft_eq a c b, reassoc_of% e,
      reassoc_of% T.cutRight_cutAssocInv lam a c b, reassoc_of% T.cutAssocInv_cutLeft lam a c b]
  rw [hL, hR, T.cutBraid_hexagon' lam mu hT hmu ha hb hc]

end Truncation

end HigherFusion
