/-
The alternating complex of a system of functors to modules, on families of elements.
-/
import Canon.Lemmas.Supplements.FunctorHomology
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.Cech

/-!
# The alternating complex of a system of functors to modules

The cochains of such a complex are families of elements.  Additive maps from a system of modules to
the values of the functors give a map of cochains that commutes with the differentials.

## Main definitions and results

* `Supplements.CechFamilies.part`: the map of cochains.
* `Supplements.CechFamilies.part_d`: it commutes with the differentials.
-/

noncomputable section

open CategoryTheory Limits

namespace Supplements

variable {C : Type*} [Category C] {R : Type*} [Ring R]

namespace CechFamilies

variable {ι : Type} [Fintype ι] {H : Finset ι ⥤ C ⥤ ModuleCat.{0} R} {A : C} {i : ℕ}

theorem ext {x y : (FinsetComplex.obj H i).obj A} (h : ∀ S, S.card = i + 1 →
    (FinsetComplex.proj H i S).app A x = (FinsetComplex.proj H i S).app A y) : x = y :=
  pi_app_ext fun S => by
    have h1 := h S.1 S.2
    rwa [FinsetComplex.proj, dif_pos S.2] at h1

theorem exists_proj_app_eq (x : ∀ S, (H.obj S).obj A) : ∃ z : (FinsetComplex.obj H i).obj A,
    ∀ S, S.card = i + 1 → (FinsetComplex.proj H i S).app A z = x S := by
  obtain ⟨z, hz⟩ := exists_pi_app_eq (fun S : FinsetComplex.Simplex ι i => H.obj S.1) (A := A)
    fun S => x S.1
  refine ⟨z, fun S hS => ?_⟩
  rw [FinsetComplex.proj, dif_pos hS, hz ⟨S, hS⟩]

section Maps

variable {H' H'' : Finset ι ⥤ C ⥤ ModuleCat.{0} R} {α : H ⟶ H'} {β : H' ⟶ H''}

theorem proj_mapObj_app (x : (FinsetComplex.obj H i).obj A) {S : Finset ι} (hS : S.card = i + 1) :
    (FinsetComplex.proj H' i S).app A ((FinsetComplex.mapObj α i).app A x) =
      (α.app S).app A ((FinsetComplex.proj H i S).app A x) := by
  rw [FinsetComplex.proj, FinsetComplex.proj, dif_pos hS, dif_pos hS, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app, Pi.map_π]

theorem mapObj_injective (h : ∀ S, S.Nonempty → Function.Injective ((α.app S).app A)) :
    Function.Injective ((FinsetComplex.mapObj α i).app A) := fun x y hxy => ext fun S hS =>
  h S (Finset.card_pos.1 (hS ▸ i.succ_pos)) (by
    rw [← proj_mapObj_app x hS, hxy, proj_mapObj_app y hS])

theorem mapObj_surjective (h : ∀ S, S.Nonempty → Function.Surjective ((α.app S).app A)) :
    Function.Surjective ((FinsetComplex.mapObj α i).app A) := fun y => by
  have h1 : ∀ S, ∃ x, S.Nonempty → (α.app S).app A x = (FinsetComplex.proj H' i S).app A y :=
    fun S => by
      by_cases hS : S.Nonempty
      · obtain ⟨x, hx⟩ := h S hS ((FinsetComplex.proj H' i S).app A y)
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h => (hS h).elim⟩
  choose x hx using h1
  obtain ⟨z, hz⟩ := exists_proj_app_eq (i := i) x
  refine ⟨z, ext fun S hS => ?_⟩
  rw [proj_mapObj_app z hS, hz S hS, hx S (Finset.card_pos.1 (hS ▸ i.succ_pos))]

theorem mapObj_exact (h : ∀ S, S.Nonempty → ∀ x, (β.app S).app A x = 0 ↔ ∃ y, (α.app S).app A y = x)
    (x : (FinsetComplex.obj H' i).obj A) : (FinsetComplex.mapObj β i).app A x = 0 ↔
      ∃ y, (FinsetComplex.mapObj α i).app A y = x := by
  constructor
  · intro hx
    have h1 : ∀ S, ∃ y, S.card = i + 1 → (α.app S).app A y = (FinsetComplex.proj H' i S).app A x :=
      fun S => by
        by_cases hS : S.card = i + 1
        · obtain ⟨y, hy⟩ := (h S (Finset.card_pos.1 (hS ▸ i.succ_pos)) _).1 (by
            rw [← proj_mapObj_app x hS, hx, map_zero])
          exact ⟨y, fun _ => hy⟩
        · exact ⟨0, fun h => (hS h).elim⟩
    choose y hy using h1
    obtain ⟨z, hz⟩ := exists_proj_app_eq (i := i) y
    refine ⟨z, ext fun S hS => ?_⟩
    rw [proj_mapObj_app z hS, hz S hS, hy S hS]
  · rintro ⟨y, rfl⟩
    refine ext fun S hS => ?_
    rw [proj_mapObj_app _ hS, proj_mapObj_app y hS, map_zero]
    exact (h S (Finset.card_pos.1 (hS ▸ i.succ_pos)) _).2 ⟨_, rfl⟩

end Maps

/-- A component of the differential. -/
theorem proj_d_app [LinearOrder ι] {T : Finset ι} (hT : T.card = i + 2)
    (x : (FinsetComplex.obj H i).obj A) :
    (FinsetComplex.proj H (i + 1) T).app A ((FinsetComplex.d H i).app A x) =
      ∑ k ∈ T, FinsetComplex.sign k T • (FinsetComplex.trans H (Finset.erase_subset k T)).app A
        ((FinsetComplex.proj H i (T.erase k)).app A x) := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, FinsetComplex.d_proj _ _ hT,
    NatTrans.app_sum]
  show (∑ k ∈ T, (FinsetComplex.sign k T • (FinsetComplex.proj H i (T.erase k) ≫
    FinsetComplex.trans H (Finset.erase_subset k T))).app A).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

variable {B : Type} [CommRing B] {G : Finset ι ⥤ ModuleCat.{0} B}
  (φ : ∀ S, G.obj S →+ (H.obj S).obj A)

theorem exists_part (c : ↑(FinsetComplex.obj G i)) : ∃ x : (FinsetComplex.obj H i).obj A,
    ∀ S, (FinsetComplex.proj H i S).app A x = φ S (FinsetComplex.proj G i S c) := by
  obtain ⟨x, hx⟩ := exists_pi_app_eq (fun S : FinsetComplex.Simplex ι i => H.obj S.1) (A := A)
    fun S => φ S.1 (FinsetComplex.proj G i S.1 c)
  refine ⟨x, fun S => ?_⟩
  by_cases h : S.card = i + 1
  · rw [← hx ⟨S, h⟩, FinsetComplex.proj, dif_pos h]
  · have h1 : FinsetComplex.proj G i S c = 0 := by
      rw [FinsetComplex.proj, dif_neg h]
      rfl
    rw [h1, map_zero, FinsetComplex.proj, dif_neg h]
    rfl

/-- The cochain with given values. -/
def part (c : ↑(FinsetComplex.obj G i)) : (FinsetComplex.obj H i).obj A := (exists_part φ c).choose

@[simp]
theorem proj_part (c : ↑(FinsetComplex.obj G i)) (S : Finset ι) :
    (FinsetComplex.proj H i S).app A (part φ c) = φ S (FinsetComplex.proj G i S c) :=
  (exists_part φ c).choose_spec S

theorem part_add (c c' : ↑(FinsetComplex.obj G i)) : part φ (c + c') = part φ c + part φ c' :=
  ext fun S _ => by simp

theorem part_zero : part φ (0 : ↑(FinsetComplex.obj G i)) = 0 :=
  ext fun S _ => by simp

theorem part_sum {κ : Type*} (s : Finset κ) (c : κ → ↑(FinsetComplex.obj G i)) :
    part φ (∑ a ∈ s, c a) = ∑ a ∈ s, part φ (c a) :=
  ext fun S _ => by simp

variable [LinearOrder ι] {φ}

/-- Maps of the values that commute with the transitions give a map of cochains that commutes with
the differentials. -/
theorem part_d (hφ : ∀ {S T : Finset ι} (h : S ⊆ T), S.Nonempty → ∀ z,
      φ T (FinsetComplex.trans G h z) = (FinsetComplex.trans H h).app A (φ S z))
    (c : ↑(FinsetComplex.obj G i)) :
    part φ (FinsetComplex.d G i c) = (FinsetComplex.d H i).app A (part φ c) :=
  ext fun T hT => by
    rw [proj_part, OblomkovRozansky.proj_d_apply i hT, proj_d_app hT,
      OblomkovRozansky.familyBoundary, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_zsmul, proj_part, hφ]
    exact Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hk, hT]; exact i.succ_pos)

/-- The same for all differentials of the complexes. -/
theorem part_complex_d (hφ : ∀ {S T : Finset ι} (h : S ⊆ T), S.Nonempty → ∀ z,
      φ T (FinsetComplex.trans G h z) = (FinsetComplex.trans H h).app A (φ S z)) (i j : ℕ)
    (c : (FinsetComplex.complex G).X i) : part φ ((FinsetComplex.complex G).d i j c) =
      ((FinsetComplex.complex H).d i j).app A (part φ c) := by
  by_cases h : i + 1 = j
  · subst h
    rw [FinsetComplex.complex_d, FinsetComplex.complex_d]
    exact part_d hφ c
  · rw [HomologicalComplex.shape _ _ _ h, HomologicalComplex.shape _ _ _ h]
    exact part_zero φ

/-- Maps in the other direction lift cocycles. -/
theorem exists_cocycle {ψ : ∀ S, (H.obj S).obj A →+ G.obj S}
    (hψ : ∀ {S T : Finset ι} (h : S ⊆ T), S.Nonempty → ∀ z,
      ψ T ((FinsetComplex.trans H h).app A z) = FinsetComplex.trans G h (ψ S z))
    {x : (FinsetComplex.obj H i).obj A} (hx : (FinsetComplex.d H i).app A x = 0) :
    ∃ c : (FinsetComplex.complex G).X i, (∀ j, (FinsetComplex.complex G).d i j c = 0) ∧
      ∀ S, S.card = i + 1 →
        FinsetComplex.proj G i S c = ψ S ((FinsetComplex.proj H i S).app A x) := by
  obtain ⟨c, hc⟩ := OblomkovRozansky.exists_proj_eq (G := G) i fun S =>
    ψ S ((FinsetComplex.proj H i S).app A x)
  have h0 : FinsetComplex.d G i c = 0 := OblomkovRozansky.obj_ext fun T hT => by
    have h1 := congrArg (ψ T) (proj_d_app hT x)
    rw [hx, map_zero, map_zero, map_sum] at h1
    rw [OblomkovRozansky.proj_d_apply i hT, OblomkovRozansky.familyBoundary, map_zero, h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (T.erase k).card = i + 1 := by
      rw [Finset.card_erase_of_mem hk, hT]
      rfl
    rw [map_zsmul, hψ _ (Finset.card_pos.1 (hk' ▸ i.succ_pos)), hc _ hk']
  refine ⟨c, fun j => ?_, hc⟩
  by_cases h : i + 1 = j
  · subst h
    rw [FinsetComplex.complex_d]
    exact h0
  · rw [HomologicalComplex.shape _ _ _ h]
    rfl

end CechFamilies

end Supplements

end
