import Canon.Lemmas.DrinfeldCenter.RankBound
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.VecG.CenterLift

/-!
# Fully faithful functors onto fusion categories of small Frobenius–Perron dimension

A fully faithful linear functor between fusion categories over an algebraically closed field
is an equivalence as soon as the Frobenius–Perron dimension of the target is at most the rank
of the source (`TensorCat.essSurj_of_FPdimCat_le_rank`): the classes of simple objects of the
source give as many classes of the target, each of dimension at least `1`, so there is no
other class, and every object of the target is a direct sum of simple ones.  If the functor is
monoidal it preserves the dimensions, so it is enough that the dimension of the target is at
most that of the source (`TensorCat.essSurj_of_FPdimCat_le`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

/-- The rank of a fusion category over an algebraically closed field is at most its
Frobenius–Perron dimension: every class of simple objects has dimension at least `1`. -/
theorem rank_le_FPdimCat : (rank D : ℝ) ≤ FPdimCat k D := by
  classical
  have hfin : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  rw [FPdimCat, finsum_eq_sum_of_fintype, rank, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_one, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  exact one_le_pow₀ (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))

omit [IsAlgClosed k] in
include k in
/-- A fully faithful linear functor between fusion categories over an algebraically closed
field is essentially surjective when its essential image contains a representative of every
class of simple objects of the target. -/
theorem essSurj_of_forall_essImage_out (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (hall : ∀ a : SimpleClass D, F.essImage a.out) : F.EssSurj := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasKernels k D
  have hic : IsIdempotentComplete C := by
    obtain ⟨a, -⟩ := (inferInstance : IsFusion k C).abelian
    infer_instance
  refine Functor.essSurj_of_sum_comp_eq_id F fun Y => ?_
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k Y
  have hW : ∀ j : Fin n, ∃ W : C, Nonempty (F.obj W ≅ S j) := by
    intro j
    have := hS j
    obtain ⟨W, ⟨e⟩⟩ := hall (SimpleClass.mk (S j))
    exact ⟨W, ⟨e ≪≫ (SimpleClass.nonempty_out_mk_iso (S j)).some⟩⟩
  choose W hW using hW
  refine ⟨Fin n, inferInstance, W, fun j => i.hom ≫ b.π j ≫ (hW j).some.inv,
    fun j => (hW j).some.hom ≫ b.ι j ≫ i.inv, ?_⟩
  have h4 : ∀ j : Fin n, (i.hom ≫ b.π j ≫ (hW j).some.inv) ≫ (hW j).some.hom ≫ b.ι j ≫ i.inv =
      i.hom ≫ (b.π j ≫ b.ι j) ≫ i.inv := by
    intro j
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [h4]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
    Iso.hom_inv_id]


include k in
/-- A fully faithful linear functor between fusion categories over an algebraically closed
field is essentially surjective when the Frobenius–Perron dimension of the target is at most
the rank of the source. -/
theorem essSurj_of_FPdimCat_le_rank (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (h : FPdimCat k D ≤ rank C) : F.EssSurj := by
  classical
  have hfin : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hcard : Nat.card {a : SimpleClass D // F.essImage a.out} = rank C :=
    SimpleClass.card_essImage_out k F
  have hle : rank D ≤ rank C := by exact_mod_cast (rank_le_FPdimCat k (D := D)).trans h
  have hall : ∀ a : SimpleClass D, F.essImage a.out := by
    have h1 : (Finset.univ.filter fun a : SimpleClass D => F.essImage a.out).card =
        (Finset.univ : Finset (SimpleClass D)).card := by
      refine le_antisymm (Finset.card_le_card (Finset.filter_subset _ _)) ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard, Finset.card_univ,
        ← Nat.card_eq_fintype_card]
      exact hle
    intro a
    have h2 := (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h1.ge)
    have h3 : a ∈ Finset.univ.filter fun a : SimpleClass D => F.essImage a.out := by
      rw [h2]
      exact Finset.mem_univ a
    exact (Finset.mem_filter.1 h3).2
  exact essSurj_of_forall_essImage_out k F hall

/-- The Frobenius–Perron dimension of the source of a fully faithful linear monoidal functor
between fusion categories is the sum of `FPdim(a) ^ 2` over the classes `a` of simple objects of
the target in its essential image. -/
theorem FPdimCat_eq_sum_essImage (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] [Fintype (SimpleClass D)]
    [DecidablePred fun a : SimpleClass D => F.essImage a.out] :
    FPdimCat k C =
      ∑ a : SimpleClass D with F.essImage a.out, FPdim a.out ^ 2 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ := IsLocallyFinite.toAbelian k D
  have := IsLocallyFinite.hasKernels k C
  have := preservesFiniteLimits_of_isSemisimple k F
  have := preservesFiniteColimits_of_isSemisimple k F
  rw [FPdimCat, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun c _ => SimpleClass.mapOfFull k F c) (fun c _ => ?_)
    (fun c _ c' _ h => SimpleClass.mapOfFull_injective k F h) (fun a ha => ?_) fun c _ => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (SimpleClass.essImage_out_iff k F _).2 ⟨c, rfl⟩⟩
  · obtain ⟨c, hc⟩ := (SimpleClass.essImage_out_iff k F a).1 (Finset.mem_filter.1 ha).2
    exact ⟨c, Finset.mem_univ _, hc⟩
  · obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F c
    rw [FrobeniusPerron.FPdim_eq_of_iso j, FrobeniusPerron.FPdim_map_obj k k F c.out]

include k in
/-- A fully faithful linear monoidal functor between fusion categories over an algebraically
closed field is essentially surjective when the Frobenius–Perron dimension of the target is at
most that of the source. -/
theorem essSurj_of_FPdimCat_le (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (h : FPdimCat k D ≤ FPdimCat k C) : F.EssSurj := by
  classical
  have hfin : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  refine essSurj_of_forall_essImage_out k F fun a => ?_
  by_contra ha
  rw [FPdimCat_eq_sum_essImage k F, FPdimCat, finsum_eq_sum_of_fintype] at h
  have hlt : (∑ b : SimpleClass D with F.essImage b.out, FPdim b.out ^ 2) <
      ∑ b : SimpleClass D, FPdim b.out ^ 2 :=
    Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (Finset.mem_univ a)
      (fun hm => ha (Finset.mem_filter.1 hm).2)
      (pow_pos (lt_of_lt_of_le one_pos
        (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))) 2)
      fun b _ _ => sq_nonneg _
  exact absurd h (not_le.2 hlt)

end TensorCat
