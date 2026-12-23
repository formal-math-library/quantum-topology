import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Maps from an object with a universal vector

Let `u : o ⟶ G s` be universal among the maps from `o` to the values of a functor `G`.  Maps from
`s` to `A` are vectors `o ⟶ G A`.  So `s` is compact if `o` is, and coordinates for the maps out of
`A` that are given by vectors in `G A` are given by maps from `s` to `A`.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_isUniversalArrowTo`
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_biproduct`
* `SatakeTheory.CoarseFunctor.bijective_comp_of_isUniversalArrowTo`
* `SatakeTheory.CoarseFunctor.exists_distTriang_obj`

-/

universe w

open CategoryTheory Limits Pretriangulated
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Shifts

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (L : C ⥤ D)
  [L.CommShift ℤ] {a o : C} {m : ℤ}

/-- Full functors keep the absence of maps to a shift. -/
theorem subsingleton_hom_map_shift [L.Full] (h : Subsingleton (a ⟶ o⟦m⟧)) :
    Subsingleton (L.obj a ⟶ (L.obj o)⟦m⟧) :=
  ((L.commShiftIso m).app o).homToEquiv.symm.subsingleton_congr.2 L.map_surjective.subsingleton

/-- Faithful functors reflect the absence of maps to a shift. -/
theorem subsingleton_hom_of_map_shift [L.Faithful] {o' : D} (i : L.obj o ≅ o')
    (h : Subsingleton (L.obj a ⟶ o'⟦m⟧)) : Subsingleton (a ⟶ o⟦m⟧) :=
  have : Subsingleton (L.obj a ⟶ L.obj (o⟦m⟧)) :=
    ((L.commShiftIso m).app o ≪≫ (shiftFunctor D m).mapIso i).homToEquiv.subsingleton
  L.map_injective.subsingleton

end Shifts

/-- Maps from a unit to a copy of it are multiples of each nonzero one. -/
theorem exists_eq_smul_of_ne_zero {K D : Type*} [Field K] [Category* D] [Preadditive D]
    [Linear K D] {u v : D} (i : u ≅ v) (hu : ∀ f : u ⟶ u, ∃ c : K, f = c • 𝟙 u) {a : u ⟶ v}
    (ha : a ≠ 0) (b : u ⟶ v) : ∃ c : K, b = c • a := by
  obtain ⟨c, hc⟩ := hu (a ≫ i.inv)
  obtain ⟨d, hd⟩ := hu (b ≫ i.inv)
  have hc₀ : c ≠ 0 := fun h => ha ((cancel_mono i.inv).1 (by rw [hc, h, zero_smul, zero_comp]))
  refine ⟨d * c⁻¹, (cancel_mono i.inv).1 ?_⟩
  rw [hd, Linear.smul_comp, hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]

/-- **Coordinates for the maps out of an object** by vectors are given by maps from an object with a
universal vector. -/
theorem bijective_comp_of_isUniversalArrowTo {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D}
    {o : D} {s : C} {u : o ⟶ G.obj s} (hu : G.IsUniversalArrowTo u) {A Y : C} {ι I : Type*}
    (e : ι ≃ I) {v : ι → (s ⟶ A)} {c : I → (o ⟶ G.obj A)} (hv : ∀ i, u ≫ G.map (v i) = c (e i))
    (h : Function.Bijective fun (f : A ⟶ Y) i => c i ≫ G.map f) :
    Function.Bijective fun (f : A ⟶ Y) i => v i ≫ f := by
  have hf (f : A ⟶ Y) (i : ι) : u ≫ G.map (v i ≫ f) = c (e i) ≫ G.map f := by
    rw [G.map_comp, ← Category.assoc, hv]
  refine ⟨fun f g hfg => h.1 (funext fun j => ?_), fun g => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective j
    exact (hf f i).symm.trans ((congrArg (u ≫ G.map ·) (congrFun hfg i)).trans (hf g i))
  · obtain ⟨f, hfg⟩ := h.2 fun j => u ≫ G.map (g (e.symm j))
    refine ⟨f, funext fun i => (hu _).1 ((hf f i).trans ((congrFun hfg (e i)).trans ?_))⟩
    rw [e.symm_apply_apply]

variable {C : Type*} [Category* C] [Preadditive C]

/-- Finite sums of copies of a compact object are compact. -/
theorem factorsFiniteSums_biproduct {ι : Type*} [Finite ι] [HasFiniteBiproducts C] {s : C}
    (hs : factorsFiniteSums.{w} C s) : factorsFiniteSums.{w} C (⨁ fun _ : ι => s) := by
  classical
  have := Fintype.ofFinite ι
  intro J Y _ f
  choose t ht using fun i => hs Y (biproduct.ι (fun _ => s) i ≫ f)
  refine ⟨Finset.univ.biUnion t, biproduct.hom_ext' _ _ fun i => ?_⟩
  rw [← Category.assoc]
  exact comp_sigmaRestrict_mono Y (Finset.subset_biUnion_of_mem t (Finset.mem_univ i)) (ht i)

/-- Objects with a universal vector are compact. -/
theorem factorsFiniteSums_of_isUniversalArrowTo {D : Type*} [Category* D] [Preadditive D]
    {G : C ⥤ D} [G.Additive] [HasCoproducts.{w} D]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] {o : D} {s : C} {u : o ⟶ G.obj s}
    (hu : G.IsUniversalArrowTo u) (ho : factorsFiniteSums.{w} D o) : factorsFiniteSums.{w} C s :=
  fun J Y _ f => by
    obtain ⟨t, ht⟩ := Triangulated.exists_finset_comp_map_sigmaRestrict G Y ho (u ≫ G.map f)
    refine ⟨t, (hu _).1 (Eq.trans ?_ ht)⟩
    change u ≫ G.map (f ≫ _) = _
    rw [G.map_comp, Category.assoc]

/-- A map has a cofibre among the values of an essentially surjective functor. -/
theorem exists_distTriang_obj {B : Type*} [Category* B] [HasShift C ℤ] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (L : B ⥤ C) [L.EssSurj] {a b : C}
    (f : a ⟶ b) : ∃ (K : B) (q : b ⟶ L.obj K) (d : _), Triangle.mk f q d ∈ distTriang C := by
  obtain ⟨K, q, d, hT⟩ := distinguished_cocone_triangle f
  let i := L.objObjPreimageIso K
  have h₁ : f ≫ 𝟙 b = 𝟙 a ≫ f := by simp
  have h₂ : (q ≫ i.inv) ≫ i.hom = 𝟙 b ≫ q := by simp
  have h₃ : (i.hom ≫ d) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 a) = i.hom ≫ d := by simp
  exact ⟨_, q ≫ i.inv, i.hom ≫ d, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) i h₁ h₂ h₃)⟩

end SatakeTheory.CoarseFunctor

end
