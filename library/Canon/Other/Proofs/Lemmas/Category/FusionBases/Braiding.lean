import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braided
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Change
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Map

/-!
# The scalars of a braiding in bases of the fusion spaces

A braiding is given in bases of the fusion spaces by one invertible scalar for each summand of a
product. These scalars solve both hexagon equations with the 6j-symbols, and they are unchanged
along a braided equivalence.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.FusionBases

universe v v' u u' w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]
  {L : Type w} {fusion : L → L → Finset L} {unit : L} (B : FusionBases k C fusion unit)

/-- The scalars `R` are those of the braiding in the bases: the inclusion of the summand `z` of
`x ⊗ y` followed by the braiding is `R x y z` times that of the summand `z` of `y ⊗ x`. -/
def HasBraiding (R : L → L → L → kˣ) : Prop :=
  ∀ x y z, z ∈ fusion x y →
    B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom = (R x y z : k) • B.incl y x z

include B in
/-- The fusion rules of a braided category are symmetric. -/
theorem fusion_comm (x y : L) : fusion x y = fusion y x := by
  have h : ∀ x y z, z ∈ fusion x y → z ∈ fusion y x := fun x y z hz => by
    obtain ⟨f, hf⟩ := (B.mem_fusion_iff x y z).1 hz
    refine (B.mem_fusion_iff y x z).2 ⟨f ≫ (β_ _ _).hom, fun e => hf ?_⟩
    rw [← cancel_mono (β_ (B.obj x) (B.obj y)).hom, e, zero_comp]
  exact Finset.ext fun z => ⟨h x y z, h y x z⟩

/-- Every braiding has scalars in any bases. -/
theorem exists_hasBraiding : ∃ R : L → L → L → kˣ, B.HasBraiding R := by
  classical
  let c : L → L → L → k := fun x y z =>
    B.isSplittingFamily.coeff ((B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom) ≫ B.proj y x z)
  refine ⟨fun x y z => if h : c x y z = 0 then 1 else Units.mk0 _ h, fun x y z hz => ?_⟩
  have he := B.eq_coeff_smul (B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom)
  have hc : c x y z ≠ 0 := fun h0 => B.isSplittingFamily.id_ne_zero z <| by
    have h' : B.incl x y z = 0 := by
      rw [← cancel_mono (β_ (B.obj x) (B.obj y)).hom, zero_comp, he,
        show B.isSplittingFamily.coeff _ = (0 : k) from h0, zero_smul]
    rw [← B.incl_proj x y z hz, h', zero_comp]
  simp only [dif_neg hc, Units.val_mk0]
  exact he

variable {B} {R : L → L → L → kˣ}

/-- The scalar of a summand read through the projection. -/
theorem HasBraiding.incl_braiding_proj (h : B.HasBraiding R) {x y z : L} (hz : z ∈ fusion x y) :
    B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom ≫ B.proj y x z = (R x y z : k) • 𝟙 _ := by
  rw [reassoc_of% (h x y z hz), Linear.smul_comp,
    B.incl_proj y x z (by rwa [B.fusion_comm y x])]

/-- Scalars of the braiding agree on the fusion rules. -/
theorem HasBraiding.eq (h : B.HasBraiding R) {R' : L → L → L → kˣ} (h' : B.HasBraiding R')
    {x y z : L} (hz : z ∈ fusion x y) : R x y z = R' x y z :=
  Units.ext <| B.isSplittingFamily.eq_of_smul_id_eq (i := z)
    ((h.incl_braiding_proj hz).symm.trans (h'.incl_braiding_proj hz))

/-- The scalars of the self-braiding do not depend on the bases. -/
theorem HasBraiding.eq_of_iso (h : B.HasBraiding R) {B' : FusionBases k C fusion unit}
    {R' : L → L → L → kˣ} (h' : B'.HasBraiding R') (e : ∀ x, B.obj x ≅ B'.obj x) {x z : L}
    (hz : z ∈ fusion x x) : R' x x z = R x x z := by
  let g : B.obj z ⟶ B.obj x ⊗ B.obj x :=
    (e z).hom ≫ B'.incl x x z ≫ ((e x).inv ⊗ₘ (e x).inv)
  have hg : g ≠ 0 := fun hg => B'.isSplittingFamily.id_ne_zero z <| by
    have h0 : B'.incl x x z = 0 := by
      rw [← cancel_epi (e z).hom, comp_zero, ← cancel_mono ((e x).inv ⊗ₘ (e x).inv), zero_comp,
        Category.assoc]
      exact hg
    rw [← B'.incl_proj x x z hz, h0, zero_comp]
  have h₁ : g ≫ (β_ _ _).hom = (R x x z : k) • g := by
    rw [B.eq_coeff_smul g, Linear.smul_comp, h x x z hz, smul_smul, smul_smul, mul_comm]
  have h₂ : g ≫ (β_ _ _).hom = (R' x x z : k) • g := by
    simp only [g, Category.assoc, BraidedCategory.braiding_naturality]
    rw [reassoc_of% (h' x x z hz), Linear.smul_comp, Linear.comp_smul]
  refine Units.ext (sub_eq_zero.1 ?_)
  by_contra hne
  refine hg ((smul_eq_zero_iff_right hne).1 ?_)
  rw [sub_smul, ← h₁, ← h₂, sub_self]

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]

/-- A braided equivalence keeps the scalars of the braiding. -/
theorem HasBraiding.map (h : B.HasBraiding R) : (B.map F).HasBraiding R := fun x y z hz => by
  have e := congrArg (fun g => F.map g ≫ Functor.OplaxMonoidal.δ F _ _) (h x y z hz)
  simp only [F.map_comp, F.map_smul, Functor.map_braiding, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, Linear.smul_comp] at e
  exact (Category.assoc _ _ _).trans e

end Map

section Rescale

/-- Rescaling the bases multiplies the scalars by the ratio of the factors. -/
theorem HasBraiding.rescale (h : B.HasBraiding R) (u : L → L → L → kˣ)
    (hl : ∀ x, u unit x x = 1) (hr : ∀ x, u x unit x = 1) :
    (B.rescale u hl hr).HasBraiding fun x y z => u x y z * (u y x z)⁻¹ * R x y z := by
  intro x y z hz
  show ((u x y z : k) • B.incl x y z) ≫ (β_ (B.obj x) (B.obj y)).hom =
    ((u x y z * (u y x z)⁻¹ * R x y z : kˣ) : k) • (u y x z : k) • B.incl y x z
  rw [Linear.smul_comp, h x y z hz, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
  congr 2
  rw [mul_assoc, mul_comm (R x y z), mul_assoc, inv_mul_cancel_left]

end Rescale

section Hexagon

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The scalars solve the hexagon equation with the 6j-symbols of the bases. -/
theorem HasBraiding.sum_symbol_mul (h : B.HasBraiding R) {x y z w p q' : L} (hp : p ∈ fusion x y)
    (hq' : q' ∈ fusion z x) (hw' : w ∈ fusion y q') :
    ∑ q ∈ fusion y z, B.symbol x y z w p q * R x q w * B.symbol y z x w q q' =
      R x y p * B.symbol y x z w p q' * R x z q' := by
  classical
  have hq'' : q' ∈ fusion x z := by rwa [B.fusion_comm x z]
  have hex := congrArg (fun g => B.inclLeft x y z w p ≫ g ≫ B.projRight y z x w q')
    (BraidedCategory.hexagon_forward (B.obj x) (B.obj y) (B.obj z))
  simp only [Category.assoc] at hex
  refine B.isSplittingFamily.eq_of_smul_id_eq (i := w) ?_
  have hL : ∀ q ∈ fusion y z, B.inclRight x y z w q ≫ (β_ (B.obj x) (B.obj y ⊗ B.obj z)).hom ≫
      (α_ _ _ _).hom ≫ B.projRight y z x w q' =
        ((R x q w : k) * B.symbol y z x w q q') • 𝟙 _ := fun q hq => by
    rw [inclRight, Category.assoc, BraidedCategory.braiding_naturality_right_assoc]
    by_cases hw : w ∈ fusion x q
    · rw [reassoc_of% (h x q w hw), Linear.smul_comp, mul_smul, ← B.inclLeft_projRight hq' hw',
        inclLeft, Category.assoc]
    · rw [B.incl_eq_zero hw, zero_comp, B.symbol_eq_zero y z x w q q'
        fun e => hw (by rw [B.fusion_comm x q]; exact e.2.1), mul_zero, zero_smul]
  have hR : ∀ q ∈ fusion x z, B.inclRight y x z w q ≫
      B.obj y ◁ (β_ (B.obj x) (B.obj z)).hom ≫ B.projRight y z x w q' =
        (if q = q' then (R x z q : k) else 0) • 𝟙 _ := fun q hq => by
    rw [inclRight, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h x z q hq,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    split_ifs with e
    · subst e
      rw [← Category.assoc, ← inclRight, B.inclRight_projRight hq' hw']
    · rw [← Category.assoc, ← inclRight, B.inclRight_projRight_of_ne y z x w e, smul_zero,
        zero_smul]
  have hRHS : B.inclLeft x y z w p ≫ (β_ (B.obj x) (B.obj y)).hom ▷ B.obj z =
      (R x y p : k) • B.inclLeft y x z w p := by
    rw [inclLeft, inclLeft, Category.assoc, ← comp_whiskerRight, h x y p hp,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  rw [reassoc_of% hRHS, Linear.smul_comp, B.inclLeft_associator_assoc,
    B.inclLeft_associator_assoc, Finset.smul_sum] at hex
  rw [Finset.sum_smul, mul_assoc, mul_smul]
  refine Eq.trans ?_ (hex.trans ?_)
  · exact Finset.sum_congr rfl fun q hq => by rw [hL q hq, mul_assoc, mul_smul]
  · rw [← Finset.smul_sum, Finset.sum_eq_single_of_mem q' hq'' fun q hq hne => by
      rw [hR q hq, if_neg hne, zero_smul, smul_zero], hR q' hq'', if_pos rfl]
    simp only [smul_smul]

/-- The scalars solve the first hexagon equation. -/
theorem HasBraiding.hexagon (h : B.HasBraiding R) {S : FusionSymbols k L} (hS : S.fusion = fusion)
    (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q) : S.Hexagon R := by
  intro x y z w p q' hp _ hq' hw'
  rw [hS] at hp hq' hw' ⊢
  simp only [← hF]
  exact h.sum_symbol_mul hp hq' hw'

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The scalars of the reverse braiding are the inverse ones with the factors exchanged. -/
theorem HasBraiding.reverse (h : B.HasBraiding R) :
    letI := reverseBraiding C
    B.HasBraiding fun x y z => (R y x z)⁻¹ := by
  intro x y z hz
  show B.incl x y z ≫ (β_ (B.obj y) (B.obj x)).inv = ((R y x z)⁻¹ : kˣ).val • B.incl y x z
  rw [← cancel_mono (β_ (B.obj y) (B.obj x)).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Linear.smul_comp, h y x z (by rwa [B.fusion_comm y x]), smul_smul]
  simp

/-- The scalars solve the second hexagon equation. -/
theorem HasBraiding.hexagon_inv (h : B.HasBraiding R) {S : FusionSymbols k L}
    (hS : S.fusion = fusion) (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q) :
    S.Hexagon fun x y z => (R y x z)⁻¹ :=
  have h' := h.reverse
  letI := reverseBraiding C
  h'.hexagon hS hF

end Hexagon

end Canon.FusionBases
