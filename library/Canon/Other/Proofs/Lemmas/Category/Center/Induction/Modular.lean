import Canon.Other.Proofs.Category.Center.Ribbon
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Fusion
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Twist
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre

/-!
# Modularity of the centre of a spherical fusion category

The centre has trivial Müger centre, and the sum over its simple objects of the inverse balancing
times the squared dimension is the dimension of the category.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon.DrinfeldCenter

universe w v u

/-- With the ribbon structure of the centre, the pivotal structure of the twist is the inherited
one. -/
theorem ribbonCategory_pivotalCategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] [IsSpherical C]
    (h : IsNondegenerateSpherical C) :
    (letI := ribbonCategory h; RibbonCategory.pivotalCategory) =
      (pivotalCategory : PivotalCategory (DrinfeldCenter C)) := by
  let := ribbonCategory h
  have : ∀ {P Q : PivotalCategory (DrinfeldCenter C)}, P.pivotalIso = Q.pivotalIso → P = Q := by
    rintro ⟨p, _, _⟩ ⟨q, _, _⟩ rfl
    rfl
  exact this (funext fun X => Iso.ext (balancing_comp_drinfeldMorphism X))

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (DrinfeldCenter C)]

include k in
/-- The Müger centre of the centre is trivial. -/
theorem hasTrivialMuegerCentre : HasTrivialMuegerCentre (DrinfeldCenter C) := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  have := simple_unit k (C := DrinfeldCenter C)
  obtain ⟨u, e, -, hI⟩ := exists_isInduced_rep (k := k) (C := C)
  refine hasTrivialMuegerCentre_of_simple fun W _ hW => ?_
  obtain ⟨hhom, n, a, v, htot⟩ := exists_total_of_muegerCentre hI W hW
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_nonzero W (hom_ext ?_)
    change 𝟙 W.1 = 0
    rw [← htot]
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, comp_zero]
  obtain ⟨f, hf⟩ := hhom (v j)
  have : IsIso f := isIso_of_hom_simple fun h => hj (by rw [← hf, h]; rfl)
  exact ⟨(asIso f).symm⟩

/-- The inverse balancings, weighted with the squared dimensions, sum to the dimension of the
category. -/
theorem sum_inv_balancing_mul_qdim_sq
    [Fintype (SimpleClass (DrinfeldCenter C))] :
    ∑ W : SimpleClass (DrinfeldCenter C),
      (endScalar k (balancing W.rep).hom)⁻¹ * qdim k W.rep.1 ^ 2 = globalDim k C := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have hs := isSplittingFamily_simpleRep k (C := C)
  have hZ := isSplittingFamily_simpleRep k (C := DrinfeldCenter C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h]))
  obtain ⟨u, e, hu, hI⟩ := exists_isInduced_rep (k := k) (C := C)
  choose I inc prj H using hI
  set t := fun W : SimpleClass (DrinfeldCenter C) => endScalar k (balancing W.rep).hom
  have ht : ∀ W, (balancing W.rep).hom = t W • 𝟙 W.rep := fun W => (endScalar_smul_id _).symm
  have ht0 : ∀ W, t W ≠ 0 := fun W h0 => id_nonzero W.rep (by
    rw [← (balancing W.rep).hom_inv_id, ht, h0, zero_smul, zero_comp])
  have htr : ∀ j : SimpleClass C, endScalar k (catTrace (balancing (I j.rep)).inv.f) =
      ∑ W : SimpleClass (DrinfeldCenter C),
        (finrank k (j.rep ⟶ W.rep.1) : k) * ((t W)⁻¹ * qdim k W.rep.1) := fun j => by
    have hsum : (balancing (I j.rep)).inv.f = ∑ W : SimpleClass (DrinfeldCenter C),
        ∑ b, ((t W)⁻¹ • (hZ.proj (I j.rep) W b ≫ hZ.incl (I j.rep) W b)).f := by
      have hnat : ∀ W b, hZ.incl (I j.rep) W b ≫ (balancing (I j.rep)).inv =
          (t W)⁻¹ • hZ.incl (I j.rep) W b := fun W b => by
        rw [Iso.comp_inv_eq, Linear.smul_comp, balancing_naturality, ht]
        simp [smul_smul, inv_mul_cancel₀ (ht0 W)]
      have : (balancing (I j.rep)).inv = ∑ W : SimpleClass (DrinfeldCenter C),
          ∑ b, (t W)⁻¹ • (hZ.proj (I j.rep) W b ≫ hZ.incl (I j.rep) W b) := by
        conv_lhs => rw [← Category.id_comp (balancing (I j.rep)).inv, ← hZ.total (I j.rep)]
        simp [Preadditive.sum_comp, hnat]
      rw [this]
      simp only [← forget_map, Functor.map_sum]
      rfl
    rw [hsum]
    simp only [endScalar_catTrace_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    have hb : ∀ b, endScalar k
        (catTrace ((t W)⁻¹ • (hZ.proj (I j.rep) W b ≫ hZ.incl (I j.rep) W b)).f) =
          (t W)⁻¹ * qdim k W.rep.1 := fun b => by
      change endScalar k (catTrace
        ((t W)⁻¹ • ((hZ.proj (I j.rep) W b).f ≫ (hZ.incl (I j.rep) W b).f))) = _
      rw [catTrace_smul, endScalar_smul, catTrace_comp_comm, ← comp_f, hZ.incl_proj, if_pos rfl,
        one_smul, id_f, catTrace_id, qdim]
    simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [GrothendieckRing.finrank_hom_comm k,
      ((H j.rep).homEquiv h1 (fun i => rightQuantumTrace_pivotalIso_inv i.rep)
        (by rw [hu, one_smul]; exact (catDim_congr e).trans catDim_unit) W.rep).finrank_eq]
  have hval : ∀ j : SimpleClass C, endScalar k (catTrace (balancing (I j.rep)).inv.f) =
      globalDim k C * (if j = u then 1 else 0) := fun j => by
    rw [(H j.rep).endScalar_catTrace_balancing_inv, globalDim_eq_sum_qdim_sq]
    simp only [sq]
    congr 1
    split_ifs with hj
    · subst hj
      rw [coevaluation_unitSwap_evaluation_self hs e, endScalar_id]
    · rw [coevaluation_unitSwap_evaluation_of_ne hs e hj, endScalar_eq_iff, zero_smul]
  calc
    _ = ∑ W : SimpleClass (DrinfeldCenter C), (t W)⁻¹ * qdim k W.rep.1 *
          ∑ j : SimpleClass C, (finrank k (j.rep ⟶ W.rep.1) : k) * qdim k j.rep := by
        simp only [← IsSplittingFamily.qdim_eq_sum_finrank hs, sq, mul_assoc, t]
    _ = ∑ j : SimpleClass C, qdim k j.rep * endScalar k (catTrace (balancing (I j.rep)).inv.f) := by
        simp only [htr, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [hval, hu]

end Canon.DrinfeldCenter
