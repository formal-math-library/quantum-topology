import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Bimodules
import Canon.Lemmas.SmallIndexSubfactors.Foundations.ConnectionTranspose

/-!
# Eight connections with unit rows give the eight objects

The morphisms between connections of a connected graph to itself are bounded by the rows at one
vertex. So eight connections with unit rows there, whose products with a further connection `a`
on the right have the rows of the extended Haagerup table and receive as many morphisms as this
table asks, give eight objects with these products in the image of a full faithful monoidal
functor. The table is symmetric, as is reciprocity, so one of each two opposite entries suffices.
When `a` is its own conjugate and conjugation exchanges the eight connections as the two short
arms are exchanged, the products on the left follow from those on the right by transposition.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_evenObjects_of_rows`
-/

open CategoryTheory Limits MonoidalCategory Module Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C] {K' : ObjectProperty C} {G : C} {K : StringGraph}

/-- The number of vertical edges of a connection of `K` to itself between two vertices. -/
noncomputable abbrev rowAt (γ : ConnCat K) (o x : K.V) : ℕ :=
  Connection.count (K := K) (L := K) γ o x

/-- The table of the paths of length two is symmetric. -/
theorem evenTable_comm (a b : Fin 8) : evenTable a b = evenTable b a :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Eight connections with unit rows give the eight objects.** -/
theorem exists_evenObjects_of_rows (hK : K.IsConnected) (a : ConnCat K) (d : Fin 8 → ConnCat K)
    (o : K.V) (w : Fin 8 → K.V) (hw : Function.Injective w) (hunit : Nonempty (d 0 ≅ 𝟙_ _))
    (hid : ∀ i, 𝟙 (d i) ≠ 0) (hrow : ∀ i x, rowAt (d i) o x = if w i = x then 1 else 0)
    (hrow_right : ∀ i x, rowAt (d i ⊗ a) o x = ∑ j, evenTable i j * if w j = x then 1 else 0)
    (hright : ∀ i j, evenTable i j ≤ finrank ℂ (d j ⟶ d i ⊗ a) ∨
      evenTable j i ≤ finrank ℂ (d i ⟶ d j ⊗ a))
    (hconj : Nonempty (connDual a ≅ a))
    (hdual : ∀ i, Nonempty (d (swap i) ≅ connDual (d i)))
    (Φ : ConnCat K ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    (hK' : K'.IsFrobeniusClass ℂ G) (hΦ : ∀ γ, K' (Φ.obj γ)) (e : Φ.obj a ≅ G) :
    ∃ T : Fin 8 → C, IsEvenObjects K' G T := by
  have hmap : ∀ γ δ : ConnCat K, finrank ℂ (Φ.obj γ ⟶ Φ.obj δ) = finrank ℂ (γ ⟶ δ) := fun γ δ =>
    (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := γ) (Y := δ))
      ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm
  have hle : ∀ γ δ : ConnCat K,
      finrank ℂ (γ ⟶ δ) ≤ ∑ x, rowAt δ o x * rowAt γ o x :=
    fun γ δ => Connection.finrank_hom_le_sum_count hK γ δ o
  have horth : ∀ i j, finrank ℂ (Φ.obj (d i) ⟶ Φ.obj (d j)) = if i = j then 1 else 0 := by
    intro i j
    have h := hle (d i) (d j)
    simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      hw.eq_iff, eq_comm (a := j)] at h
    rw [hmap]
    split_ifs with hij
    · subst hij
      rw [if_pos rfl] at h
      have := Connection.finite_hom hK (d i) (d i)
      have h1 : 0 < finrank ℂ (d i ⟶ d i) :=
        Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, hid i⟩
      omega
    · rw [if_neg hij] at h
      omega
  have hT : ∀ i, K' (Φ.obj (d i)) := fun i => hΦ _
  have hG : ∀ i, Φ.obj (d i) ⊗ G ≅ Φ.obj (d i ⊗ a) := fun i =>
    whiskerLeftIso (Φ.obj (d i)) e.symm ≪≫ Functor.Monoidal.μIso Φ (d i) a
  have hG' : ∀ i, G ⊗ Φ.obj (d i) ≅ Φ.obj (a ⊗ d i) := fun i =>
    whiskerRightIso e.symm (Φ.obj (d i)) ≪≫ Functor.Monoidal.μIso Φ a (d i)
  -- reciprocity and the adjoint exchange the two opposite entries
  have hrec : ∀ i j, finrank ℂ (d j ⟶ d i ⊗ a) = finrank ℂ (d i ⟶ d j ⊗ a) := fun i j => by
    rw [← hmap, ← ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl _) (hG i),
      ← hK'.finrank_tensorRight (hT j) (hT i),
      ObjectProperty.IsSchurClass.finrank_hom_congr (hG j) (Iso.refl _), hmap,
      finrank_hom_comm hK]
  have hmult : ∀ i j, finrank ℂ (d j ⟶ d i ⊗ a) = evenTable i j := fun i j => by
    have h := hle (d j) (d i ⊗ a)
    simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      hrow_right, hw.eq_iff, Finset.sum_ite_eq'] at h
    refine le_antisymm h ((hright i j).elim id fun h' => ?_)
    rwa [hrec, evenTable_comm]
  refine ⟨fun i => Φ.obj (d i), hT, horth, ?_, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨u⟩ := hunit
    exact ⟨Φ.mapIso u ≪≫ (Functor.Monoidal.εIso Φ).symm⟩
  · have hmult' : ∀ j, finrank ℂ (Φ.obj (d j) ⟶ Φ.obj (d i ⊗ a)) = evenTable i j := fun j =>
      (hmap _ _).trans (hmult i j)
    have hend : finrank ℂ (Φ.obj (d i ⊗ a) ⟶ Φ.obj (d i ⊗ a)) =
        ∑ j, finrank ℂ (Φ.obj (d j) ⟶ Φ.obj (d i ⊗ a)) ^ 2 := by
      obtain ⟨Z, -, -, hrem⟩ := hK'.toIsSchurClass.exists_remainder_finrank_end hT horth
        (hΦ (d i ⊗ a))
      have h := hle (d i ⊗ a) (d i ⊗ a)
      simp only [hrow_right, Finset.sum_mul, Finset.mul_sum] at h
      rw [Finset.sum_comm] at h
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_comm (γ := K.V),
        Finset.sum_ite_eq, Finset.mem_univ, if_true, hw.eq_iff, Finset.sum_ite_eq'] at h
      rw [hmap] at hrem ⊢
      simp only [hmult', sq] at hrem ⊢
      omega
    refine ObjectProperty.HasMultiplicity.of_iso hK'.toIsSchurClass
      ⟨hΦ _, fun W hW => ?_⟩ (hG i).symm
    rw [hK'.toIsSchurClass.finrank_hom_eq_sum_of_finrank_end_eq hT horth (hΦ _) hend hW]
    exact Finset.sum_congr rfl fun j _ => by rw [hmult']
  · obtain ⟨c⟩ := hconj
    obtain ⟨p⟩ := hdual i
    obtain ⟨q⟩ := hdual j
    obtain ⟨r⟩ := nonempty_connDual_tensor_iso a (d i)
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (hG' i) (Iso.refl _), hmap,
      ← finrank_hom_connDual hK, ← hmult (swap i) (swap j)]
    exact ObjectProperty.IsSchurClass.finrank_hom_congr q.symm
      (r ≪≫ MonoidalCategory.tensorIso p.symm c)

end ExtendedHaagerup

end SmallIndexSubfactors
