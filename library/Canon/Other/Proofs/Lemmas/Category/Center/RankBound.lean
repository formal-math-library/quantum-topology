import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Modular
import Canon.Other.Proofs.Lemmas.Category.Center.Spherical
import Canon.Other.Proofs.Lemmas.Category.Center.SquaredDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.CentralizingEmbeddings
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.WeaklyIntegral
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The rank of the centre of a ribbon fusion category is bounded by the rank

A ribbon fusion category sits twice in its centre, by the braiding and by the inverse braiding,
with images that centralize each other; an object with isomorphic images is transparent. So the
rank of the centre, a modular category of the squared dimension, is bounded by the rank and the
Frobenius–Perron dimension of the Müger centre, which the rank bounds as well.
-/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] [BraidedCategory C]

omit [MonoidalPreadditive C] [RigidCategory C] in
/-- An object whose images by the braiding and by the inverse braiding are isomorphic is
transparent, when it is simple. -/
theorem muegerCentre_of_iso_ofBraidedInv {X Y : C} [Simple X]
    (e : (ofBraided C).obj X ≅ (ofBraidedInv C).obj Y) : muegerCentre C X := by
  rw [muegerCentre_iff]
  intro U
  obtain ⟨f, hf, hfiso⟩ : ∃ f : X ⟶ Y,
      f ▷ U ≫ (β_ U Y).inv = (β_ X U).hom ≫ U ◁ f ∧ IsIso f :=
    ⟨e.hom.f, e.hom.comm U, ((forget C).mapIso e).isIso_hom⟩
  rw [Centralizes, ← cancel_mono (f ▷ U), Category.assoc, Category.id_comp,
    ← BraidedCategory.braiding_naturality_right, ← Category.assoc, ← hf, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

open scoped Classical in
/-- The rank of the centre of a ribbon fusion category is at most the square of the rank times the
sum of the squared Frobenius–Perron dimensions of the transparent simple objects. -/
theorem simpleRank_le_sq [CharZero k] [RibbonCategory C] [Finite (SimpleClass C)] :
    (simpleRank (DrinfeldCenter C) : ℝ) ≤
      ((simpleRank C : ℝ) *
        ∑ s : SimpleClass C with muegerCentre C s.rep, fpDim k s.rep ^ 2) ^ 2 := by
  let P : PivotalCategory C := RibbonCategory.pivotalCategory
  have : IsSpherical C := RibbonCategory.isSpherical
  have hdim : globalDim k C ≠ 0 := globalDim_ne_zero_of_charZero k
  have hF := isFusionCategory_of_globalDim_ne_zero (k := k) (C := C) hdim
  have := IsMultifusionCategory.finite_simpleClass (C := DrinfeldCenter C) k
  have h := isNondegenerateSpherical_of_isFusionCategory k (C := C)
  let R := ribbonCategory h
  let PZ : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter C) := RibbonCategory.isSpherical
  have hne : globalDim k (DrinfeldCenter C) ≠ 0 := by
    rw [globalDim_eq_sq]; exact pow_ne_zero 2 hdim
  have hS : IsUnit (sMatrix k (DrinfeldCenter C)) :=
    (isUnit_sMatrix_iff k).2 ⟨by rwa [← globalDim_eq_sum_qdim_sq],
      hasTrivialMuegerCentre (k := k)⟩
  have hq : ∀ Z : DrinfeldCenter C, qdim k Z = qdim k Z.1 := fun Z => by
    refine Eq.trans ?_ (qdim_center (k := k) Z)
    rw [show PZ = _ from ribbonCategory_pivotalCategory h]
  have : (ofBraided C).Additive := ⟨fun {_ _ _ _} => hom_ext rfl⟩
  have : (ofBraidedInv C).Additive := ⟨fun {_ _ _ _} => hom_ext rfl⟩
  have : (ofBraided C).Linear k := ⟨fun _ _ => hom_ext rfl⟩
  have : (ofBraidedInv C).Linear k := ⟨fun _ _ => hom_ext rfl⟩
  have : (ofBraidedInv C).Full := ⟨fun f => ⟨f.f, hom_ext rfl⟩⟩
  have : (ofBraidedInv C).Faithful := ⟨fun h => congrArg (fun t => t.f) h⟩
  refine simpleRank_le_of_centralizing_embeddings (ofBraided C) (ofBraidedInv C)
    (fun X => hq _) (fun X => hq _) hS globalDim_eq_sq
    (fun X Y => hom_ext (β_ X Y).hom_inv_id) fun X Y ⟨e⟩ => ?_
  exact ⟨SimpleClass.eq_of_iso ((forget C).mapIso e), muegerCentre_of_iso_ofBraidedInv e⟩

/-- For each `N` the rank of the centre of a ribbon fusion category of rank at most `N` is
bounded. -/
theorem exists_bound_simpleRank (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (N : ℕ) :
    ∃ R : ℕ, ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
      [RibbonCategory C] [IsFusionCategory k C],
      simpleRank C ≤ N → simpleRank (DrinfeldCenter C) ≤ R := by
  obtain ⟨B, hB⟩ := exists_bound_sum_fpDim_sq_muegerCentre.{w, v, u} k N
  refine ⟨⌈((N : ℝ) * B) ^ 2⌉₊, fun C _ _ _ _ _ _ _ _ _ _ hN => ?_⟩
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  refine Nat.cast_le.1 (((simpleRank_le_sq (k := k) (C := C)).trans ?_).trans (Nat.le_ceil _))
  refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun s _ => sq_nonneg _)) ?_ 2
  exact mul_le_mul (Nat.cast_le.2 hN) (hB C hN) (Finset.sum_nonneg fun s _ => sq_nonneg _)
    (Nat.cast_nonneg _)

end Canon.DrinfeldCenter
