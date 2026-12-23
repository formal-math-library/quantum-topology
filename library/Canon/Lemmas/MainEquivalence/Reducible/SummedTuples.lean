import Canon.Lemmas.MainEquivalence.Reducible.SumsOfParts
import Canon.Lemmas.MainEquivalence.Reducible.TupleMaps
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Sums of objects and their products

A finite sum of objects is given by the maps to its summands and from them.  Additive functors take
sums to sums, products of sums are sums of products, and a map of sums is an isomorphism if the maps
of the summands are.

## Main definitions

* `SatakeTheory.MainEquivalence.opBicone`: the value of a contravariant functor at a sum.
* `SatakeTheory.MainEquivalence.productBicone`: products of sums.

## Main results

* `SatakeTheory.MainEquivalence.isIso_of_sum`: maps of sums.
* `SatakeTheory.MainEquivalence.total_productBicone`: products of sums are sums of products.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite

namespace SatakeTheory.MainEquivalence

section Sums

variable {𝒞 𝒰 J : Type*} [Category* 𝒞] [Preadditive 𝒞] [Category* 𝒰] [Preadditive 𝒰] [Fintype J]

/-- Additive functors keep sums. -/
theorem total_mapBicone (F : 𝒞 ⥤ 𝒰) [F.Additive] {A : J → 𝒞} {a : Bicone A}
    (h : ∑ j, a.π j ≫ a.ι j = 𝟙 a.pt) :
    ∑ j, (F.mapBicone a).π j ≫ (F.mapBicone a).ι j = 𝟙 (F.mapBicone a).pt :=
  (Finset.sum_congr rfl fun _ _ => (F.map_comp _ _).symm).trans
    ((F.map_sum _ _).symm.trans ((congrArg F.map h).trans (F.map_id _)))

/-- **A map of sums is an isomorphism** if the maps of the summands are. -/
theorem isIso_of_sum {A B : J → 𝒰} {a : Bicone A} {b : Bicone B}
    (ha : ∑ j, a.π j ≫ a.ι j = 𝟙 a.pt) (hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt) {f : a.pt ⟶ b.pt}
    {g : ∀ j, A j ⟶ B j} (hg : ∀ j, IsIso (g j)) (h : ∀ j, a.ι j ≫ f = g j ≫ b.ι j) : IsIso f := by
  refine ⟨∑ j, b.π j ≫ inv (g j) ≫ a.ι j, ?_, ?_⟩
  · rw [← Category.id_comp (f ≫ _), ← ha, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Category.assoc, reassoc_of% h j, Preadditive.comp_sum, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj
      simp [bicone_ι_π_ne_assoc _ hj.symm]
    · exact fun h => absurd (Finset.mem_univ j) h
  · rw [Preadditive.sum_comp, ← hb]
    exact Finset.sum_congr rfl fun j _ => by simp [h]

/-- Sums may be replaced by isomorphic objects. -/
theorem exists_sum_of_iso {A A' : J → 𝒞} {a : Bicone A} (h : ∑ j, a.π j ≫ a.ι j = 𝟙 a.pt) {T : 𝒞}
    {f : a.pt ⟶ T} (_ : IsIso f) {t : ∀ j, A j ⟶ A' j} {i : ∀ j, A' j ⟶ T}
    (h' : ∀ j, a.ι j ≫ f = t j ≫ i j) : ∃ p : ∀ j, T ⟶ A' j, ∑ j, p j ≫ i j = 𝟙 T := by
  refine ⟨fun j => inv f ≫ a.π j ≫ t j, ?_⟩
  have e (j) : (inv f ≫ a.π j ≫ t j) ≫ i j = inv f ≫ (a.π j ≫ a.ι j) ≫ f := by simp [h']
  simp only [e, ← Preadditive.comp_sum, ← Preadditive.sum_comp, h]
  simp

end Sums

section Values

variable {𝒱 𝒞 J : Type*} [Category* 𝒱] [Preadditive 𝒱] [Category* 𝒞] [Preadditive 𝒞]
  (V : 𝒱ᵒᵖ ⥤ 𝒞) {A : J → 𝒱} {b : Bicone A}

/-- **The value of a contravariant functor at a sum.** -/
def opBicone [V.PreservesZeroMorphisms] (b : Bicone A) : Bicone fun j => V.obj (op (A j)) where
  pt := V.obj (op b.pt)
  π j := V.map (b.ι j).op
  ι j := V.map (b.π j).op
  ι_π j j' := by
    classical
    rw [← V.map_comp, ← op_comp]
    rcases eq_or_ne j j' with rfl | h
    · simp
    · rw [bicone_ι_π_ne _ h.symm, dif_neg h, op_zero, V.map_zero]

theorem total_opBicone [V.Additive] [Fintype J] (hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt) :
    ∑ j, (opBicone V b).π j ≫ (opBicone V b).ι j = 𝟙 _ := by
  have h : ∑ j, V.map (b.ι j).op ≫ V.map (b.π j).op = 𝟙 (V.obj (op b.pt)) := by
    simp only [← V.map_comp, ← op_comp, ← V.map_sum, ← op_sum, hb]
    simp
  exact h

end Values

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [MonoidalCategory 𝒞] [MonoidalPreadditive 𝒞]
  {n : ℕ}

omit [Preadditive 𝒞] [MonoidalPreadditive 𝒞] in
theorem tensorTupleMap_comp {A B C : Fin n → 𝒞} (f : ∀ j, A j ⟶ B j) (g : ∀ j, B j ⟶ C j) :
    tensorTupleMap f ≫ tensorTupleMap g = tensorTupleMap fun j => f j ≫ g j :=
  ((tensorTuples 𝒞 n).map_comp f g).symm

/-- Products with a map that is zero. -/
theorem tensorTupleMap_eq_zero {A B : Fin n → 𝒞} {f : ∀ j, A j ⟶ B j} {j : Fin n} (h : f j = 0) :
    tensorTupleMap f = 0 := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases (fun h => ?_) (fun j h => ?_) j h
    · change f 0 ⊗ₘ _ = 0
      simp [h]
    · change _ ⊗ₘ tensorTupleMap (fun j => f j.succ) = 0
      rw [ih h]
      simp

variable {S : Type*} {J : Fin n → Type*} {A₀ : S → 𝒞} {A : ∀ j, J j → 𝒞}

/-- **Products of sums.** -/
def productBicone (b₀ : Bicone A₀) (b : ∀ j, Bicone (A j)) :
    Bicone fun r : S × ∀ j, J j => A₀ r.1 ⊗ tensorTuple fun j => A j (r.2 j) where
  pt := b₀.pt ⊗ tensorTuple fun j => (b j).pt
  π r := b₀.π r.1 ⊗ₘ tensorTupleMap fun j => (b j).π (r.2 j)
  ι r := b₀.ι r.1 ⊗ₘ tensorTupleMap fun j => (b j).ι (r.2 j)
  ι_π r r' := by
    rw [tensorHom_comp_tensorHom, tensorTupleMap_comp]
    rcases eq_or_ne r r' with rfl | h
    · simp [tensorTupleMap_id]
    · rw [dif_neg h]
      by_cases h₀ : r.1 = r'.1
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h' => h (Prod.ext h₀ h')
        rw [tensorTupleMap_eq_zero (j := j) (bicone_ι_π_ne _ hj), MonoidalPreadditive.tensor_zero]
      · rw [bicone_ι_π_ne _ h₀, MonoidalPreadditive.zero_tensor]

/-- **Products of sums are sums of products.** -/
theorem total_productBicone [Fintype S] [∀ j, Fintype (J j)] {b₀ : Bicone A₀}
    {b : ∀ j, Bicone (A j)} (h₀ : ∑ j, b₀.π j ≫ b₀.ι j = 𝟙 b₀.pt)
    (h : ∀ j, ∑ i, (b j).π i ≫ (b j).ι i = 𝟙 (b j).pt) :
    ∑ r, (productBicone b₀ b).π r ≫ (productBicone b₀ b).ι r = 𝟙 _ := by
  have key : ∑ r : S × ∀ j, J j, (b₀.π r.1 ⊗ₘ tensorTupleMap fun j => (b j).π (r.2 j)) ≫
      (b₀.ι r.1 ⊗ₘ tensorTupleMap fun j => (b j).ι (r.2 j)) =
        𝟙 (b₀.pt ⊗ tensorTuple fun j => (b j).pt) := by
    simp only [tensorHom_comp_tensorHom, tensorTupleMap_comp]
    rw [Fintype.sum_prod_type]
    simp only [← tensor_sum, ← sum_tensor, sum_tensorTupleMap fun j i => (b j).π i ≫ (b j).ι i, h,
      h₀, tensorTupleMap_id]
    simp
  exact key

end SatakeTheory.MainEquivalence

end
