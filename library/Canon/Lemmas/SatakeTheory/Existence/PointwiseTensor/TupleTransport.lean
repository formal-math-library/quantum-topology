import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Doubling

/-!
# Transports along natural maps of tuples in a family

Let `q : X ⟶ S × N(Fin_*)` be a coCartesian fibration and `g : K ⟶ S × N(Fin_*)`.  A natural map
between functors of pointed finite sets carries objects over the values of the first functor at the
tuples of `g` to objects over those of the second.  These transports exist, are unique up to natural
equivalence over the base, and compose.

See more: Lurie, *Higher algebra*, 2.4.3.

## Main definitions and results

* `InfinityCat.PointwiseTensor.IsTupleTransport`
* `InfinityCat.PointwiseTensor.exists_isTupleTransport`
* `InfinityCat.PointwiseTensor.IsTupleTransport.equivalent` and `IsTupleTransport.comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.PointwiseTensor

variable {X S K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} {F G H : FinPtd.{u} ⥤ FinPtd.{u}}
  {g : K ⟶ S ⊗ NFin.{u}} {α : F ⟶ G} {β : G ⟶ H} {a b c a' b' : K ⟶ X}

variable (S) in
/-- A functor of tuples, with the parameters kept. -/
def tupleMap (F : FinPtd.{u} ⥤ FinPtd.{u}) : S ⊗ NFin.{u} ⟶ S ⊗ NFin.{u} :=
  S ◁ nerveMap F

/-- It keeps the parameters. -/
theorem tupleMap_fst (F : FinPtd.{u} ⥤ FinPtd.{u}) :
    tupleMap S F ≫ fst S NFin.{u} = fst S NFin.{u} :=
  whiskerLeft_fst _ _

/-- It applies the functor to the tuple. -/
theorem tupleMap_snd (F : FinPtd.{u} ⥤ FinPtd.{u}) :
    tupleMap S F ≫ snd S NFin.{u} = snd S NFin.{u} ≫ nerveMap F :=
  whiskerLeft_snd _ _

/-- The base of a transport along a natural map of tuples. -/
def tupleHomotopy (g : K ⟶ S ⊗ NFin.{u}) (α : F ⟶ G) : K ⊗ Δ[1] ⟶ S ⊗ NFin.{u} :=
  lift (fst _ _ ≫ g ≫ fst S NFin.{u}) ((g ≫ snd S NFin.{u}) ▷ Δ[1] ≫ nerveHomotopy α)

/-- It starts at the values of the first functor. -/
theorem ι₀_tupleHomotopy (g : K ⟶ S ⊗ NFin.{u}) (α : F ⟶ G) :
    ι₀ ≫ tupleHomotopy g α = g ≫ tupleMap S F := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tupleHomotopy, Category.assoc, lift_fst, ι₀_fst_assoc, Category.assoc, tupleMap_fst]
  · rw [tupleHomotopy, Category.assoc, lift_snd, Category.assoc, tupleMap_snd]
    exact (ι₀_comp_assoc _ _).trans ((congrArg _ (ι₀_nerveHomotopy α)).trans (Category.assoc _ _ _))

/-- It ends at the values of the second functor. -/
theorem ι₁_tupleHomotopy (g : K ⟶ S ⊗ NFin.{u}) (α : F ⟶ G) :
    ι₁ ≫ tupleHomotopy g α = g ≫ tupleMap S G := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tupleHomotopy, Category.assoc, lift_fst, ι₁_fst_assoc, Category.assoc, tupleMap_fst]
  · rw [tupleHomotopy, Category.assoc, lift_snd, Category.assoc, tupleMap_snd]
    exact (ι₁_comp_assoc _ _).trans ((congrArg _ (ι₁_nerveHomotopy α)).trans (Category.assoc _ _ _))

/-- The base of a transport along an identity is constant. -/
theorem tupleHomotopy_id (g : K ⟶ S ⊗ NFin.{u}) (F : FinPtd.{u} ⥤ FinPtd.{u}) :
    tupleHomotopy g (𝟙 F) = fst _ _ ≫ g ≫ tupleMap S F := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tupleHomotopy, lift_fst, Category.assoc, Category.assoc, tupleMap_fst]
  · rw [tupleHomotopy, lift_snd, Category.assoc, Category.assoc, tupleMap_snd]
    exact (congrArg _ (nerveHomotopy_id F)).trans ((whiskerRight_fst_assoc _ _ _).trans
      (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)))

variable (q g α a b) in
/-- The objects `b` are the ends of a transport of the objects `a` along `α`. -/
def IsTupleTransport : Prop :=
  ∃ d : K ⊗ Δ[1] ⟶ X, d ≫ q = tupleHomotopy g α ∧ ι₀ ≫ d = a ∧ ι₁ ≫ d = b ∧
    ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ d))

/-- Operations on two copies are transports. -/
theorem IsOperation.isTupleTransport {α : double.{u} ⟶ 𝟭 FinPtd.{u}} {d : K ⊗ Δ[1] ⟶ X}
    (h : IsOperation q g α a b d) : IsTupleTransport q g α a b :=
  ⟨d, h.comp_family, h.start, h.finish, h.component⟩

/-- Objects over the values of a functor have a transport. -/
theorem exists_isTupleTransport (hq : IsCoCartesianFibration q) (α : F ⟶ G)
    (ha : a ≫ q = g ≫ tupleMap S F) : ∃ b, IsTupleTransport q g α a b := by
  obtain ⟨d, hd, hd₀, hdc⟩ := hq.exists_coCartesian_homotopy a (tupleHomotopy g α)
    (by rw [ι₀_tupleHomotopy, ha])
  exact ⟨_, d, hd, hd₀, rfl, hdc⟩

/-- A section that keeps coCartesian edges has transports between its values. -/
theorem isTupleTransport_section {U : S ⊗ NFin.{u} ⟶ X} (hU : U ≫ q = 𝟙 _)
    (hUc : ∀ e, IsCoCartesianEdge q (U.app _ e)) (g : K ⟶ S ⊗ NFin.{u}) (α : F ⟶ G) :
    IsTupleTransport q g α ((g ≫ tupleMap S F) ≫ U) ((g ≫ tupleMap S G) ≫ U) := by
  refine ⟨tupleHomotopy g α ≫ U, by rw [Category.assoc, hU, Category.comp_id], ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, ι₀_tupleHomotopy]
  · rw [← Category.assoc, ι₁_tupleHomotopy]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hUc _

namespace IsTupleTransport

/-- The start lies over the values of the first functor. -/
theorem start_comp (h : IsTupleTransport q g α a b) : a ≫ q = g ≫ tupleMap S F := by
  obtain ⟨d, hd, rfl, -, -⟩ := h
  rw [Category.assoc, hd, ι₀_tupleHomotopy]

/-- The end lies over the values of the second functor. -/
theorem finish_comp (h : IsTupleTransport q g α a b) : b ≫ q = g ≫ tupleMap S G := by
  obtain ⟨d, hd, -, rfl, -⟩ := h
  rw [Category.assoc, hd, ι₁_tupleHomotopy]

/-- Transports along an identity are natural equivalences. -/
theorem equivalent_of_id (hq : IsCoCartesianFibration q) (h : IsTupleTransport q g (𝟙 F) a b) :
    AreNaturallyEquivalentOver q a b := by
  have e := h.start_comp
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  exact (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨d, ⟨by rw [hd, tupleHomotopy_id, e], hdc⟩, rfl, rfl⟩

variable [Quasicategory S]

/-- **Transports of equivalent objects are equivalent.** -/
theorem equivalent (hq : IsCoCartesianFibration q) (h : IsTupleTransport q g α a b)
    (h' : IsTupleTransport q g α a' b') (ha : AreNaturallyEquivalentOver q a a') :
    AreNaturallyEquivalentOver q b b' := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  obtain ⟨d', hd', rfl, rfl, hdc'⟩ := h'
  have := quasicategory_tensor_NFin S
  exact hq.areNaturallyEquivalentOver_ends d d' (hd.trans hd'.symm) hdc hdc' ha

/-- **A transport of a transport** is a transport along the composite. -/
theorem comp (hq : InnerFibration q) (h : IsTupleTransport q g α a b)
    (h' : IsTupleTransport q g β b c) : IsTupleTransport q g (α ≫ β) a c := by
  obtain ⟨d, hd, rfl, rfl, hdc⟩ := h
  obtain ⟨d', hd', hdd, rfl, hdc'⟩ := h'
  have := quasicategory_tensor_NFin S
  let π : K ⊗ Δ[2] ⟶ S ⊗ NFin.{u} :=
    lift (fst _ _ ≫ g ≫ fst S NFin.{u}) ((g ≫ snd S NFin.{u}) ▷ Δ[2] ≫ nervePrism α β)
  have face {A B : FinPtd.{u} ⥤ FinPtd.{u}} (γ : A ⟶ B) (i : Fin 3)
      (hi : NFin.{u} ◁ stdSimplex.δ i ≫ nervePrism α β = nerveHomotopy γ) :
      K ◁ stdSimplex.δ i ≫ π = tupleHomotopy g γ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, tupleHomotopy, lift_fst, whiskerLeft_fst_assoc]
    · rw [Category.assoc, lift_snd, tupleHomotopy, lift_snd]
      exact (whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) hi)
  obtain ⟨e, he, he₀, he₁, hec⟩ := exists_composite_over hq d d' hdd.symm π
    ((face α 2 (δ_two_nervePrism α β)).trans hd.symm)
    ((face β 0 (δ_zero_nervePrism α β)).trans hd'.symm) hdc hdc'
  exact ⟨e, he.trans (face (α ≫ β) 1 (δ_one_nervePrism α β)), he₀, he₁, hec⟩

end IsTupleTransport

end InfinityCat.PointwiseTensor

end
