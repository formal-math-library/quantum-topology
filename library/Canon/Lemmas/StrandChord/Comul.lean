/-
The coproduct of the algebra of chord diagrams on strands and its bialgebra structure.
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Canon.StrandChord.Coproduct

/-!
# The bialgebra of chord diagrams on strands

The coproduct `ChordAlgebra.comul` is computed on the classes of diagrams and shown to be
multiplicative, coassociative and cocommutative, with counit the coefficient of the diagram
without chords.  This makes the algebra of chord diagrams a cocommutative bialgebra in which
the class of every diagram with one chord is primitive.
-/

namespace StrandChord

namespace Raw

variable {α M : Type*} [DecidableEq α] [AddCommMonoid M]

/-- Splitting a finite set into two parts and the first part again gives the same terms as
splitting it into two parts and the second part again. -/
theorem sum_powerset_sum_powerset_sdiff (T : Finset α)
    (G : Finset α → Finset α → Finset α → M) :
    ∑ C ∈ T.powerset, ∑ B ∈ C.powerset, G B (C \ B) (T \ C) =
      ∑ B ∈ T.powerset, ∑ B' ∈ (T \ B).powerset, G B B' ((T \ B) \ B') := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 subset_rfl⟩
  · rintro ⟨B, B'⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨C, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp only [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨B, B'⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have hd : Disjoint B B' := Finset.disjoint_sdiff.mono_right h.2
    simp only [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨C, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have e : (T \ B) \ (C \ B) = T \ C := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hT, hB⟩, hCB⟩
        exact ⟨hT, fun hC => hCB ⟨hC, hB⟩⟩
      · rintro ⟨hT, hC⟩
        exact ⟨⟨hT, fun hB => hC (h.2 hB)⟩, fun hCB => hC hCB.1⟩
    simp only [e]

end Raw

namespace ChordAlgebra

open Diagram TensorProduct

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The coproduct of the class of a diagram is the sum over the splittings of its chords. -/
theorem comul_of (D : Diagram ι) :
    comul R ι (of R ι D) =
      ∑ C ∈ D.chords.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw (D.chords \ C)) :=
  liftLinear_of R _ _ D

variable {ι}

/-- The coproduct of the class of the diagram of a valid raw chord set, as the sum over the
splittings of the raw chord set. -/
theorem comul_of_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    comul R ι (of R ι (ofRaw T)) =
      ∑ C ∈ T.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw (T \ C)) := by
  rw [comul_of]
  exact sum_powerset_chords_ofRaw hT fun X Y => of R ι X ⊗ₜ[R] of R ι Y

variable (ι)

/-- The coproduct of the unit is the unit. -/
theorem comul_one : comul R ι 1 = 1 := by
  rw [← map_one (of R ι), comul_of, chords_one, Finset.powerset_empty, Finset.sum_singleton,
    Finset.sdiff_self]
  show of R ι 1 ⊗ₜ[R] of R ι 1 = 1
  rw [map_one]
  rfl

variable {ι}

/-- The coproduct of the class of a stacked diagram is the product of the coproducts of the
classes of the two factors. -/
theorem comul_of_mul (D E : Diagram ι) :
    comul R ι (of R ι (D * E)) = comul R ι (of R ι D) * comul R ι (of R ι E) := by
  rw [comul_of, comul_of, comul_of,
    sum_powerset_chords_mul D E fun X Y => of R ι X ⊗ₜ[R] of R ι Y, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The coproduct is multiplicative. -/
theorem comul_mul (x y : ChordAlgebra R ι) :
    comul R ι (x * y) = comul R ι x * comul R ι y := by
  have h : (LinearMap.mul R (ChordAlgebra R ι)).compr₂ (comul R ι) =
      (LinearMap.mul R (ChordAlgebra R ι ⊗[R] ChordAlgebra R ι)).compl₁₂ (comul R ι)
        (comul R ι) := by
    refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
    refine LinearMap.ext_on_range (span_range_of R) fun E => ?_
    show comul R ι (of R ι D * of R ι E) = comul R ι (of R ι D) * comul R ι (of R ι E)
    rw [← map_mul, comul_of_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The class of a diagram with one chord is primitive. -/
theorem comul_of_of_degree_eq_one {D : Diagram ι} (h : D.degree = 1) :
    comul R ι (of R ι D) = of R ι D ⊗ₜ[R] 1 + 1 ⊗ₜ[R] of R ι D := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have h1 : ofRaw ({c} : Finset (Sym2 (ι × ℕ))) = D := by rw [← hc, ofRaw_chords]
  have h2 : ofRaw (∅ : Finset (Sym2 (ι × ℕ))) = 1 := rfl
  have hp : ({c} : Finset (Sym2 (ι × ℕ))).powerset = {∅, {c}} := by
    ext C
    rw [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [comul_of, hc, hp, Finset.sum_pair (Finset.singleton_ne_empty c).symm,
    Finset.sdiff_empty, Finset.sdiff_self, h1, h2, map_one, add_comm]

/-- The class of the diagram with one chord between two strands is primitive. -/
theorem comul_of_chord (i j : ι) :
    comul R ι (of R ι (chord i j)) =
      of R ι (chord i j) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] of R ι (chord i j) :=
  comul_of_of_degree_eq_one R (degree_chord i j)

variable (ι)

/-- The counit of the algebra of chord diagrams: the algebra map to the scalars that sends the
class of the diagram without chords to `1` and the class of every diagram with a chord to
`0`. -/
noncomputable def counit : ChordAlgebra R ι →ₐ[R] R :=
  lift R ι
    { toFun := fun D => if D.degree = 0 then 1 else 0
      map_one' := if_pos degree_one
      map_mul' := fun D E => by
        rw [degree_mul]
        by_cases hD : D.degree = 0 <;> by_cases hE : E.degree = 0 <;> simp [hD, hE] }
    (lift_rel R _ fun D p q r _ => by
      show (if _ then (1 : R) else 0) + (if _ then (1 : R) else 0) =
        (if _ then (1 : R) else 0) + (if _ then (1 : R) else 0)
      rw [degree_fourTerm, degree_fourTerm, degree_fourTerm, degree_fourTerm])

variable {ι}

/-- The counit on the class of a diagram. -/
theorem counit_of (D : Diagram ι) :
    counit R ι (of R ι D) = if D.degree = 0 then 1 else 0 :=
  lift_of R _ _ D

/-- The counit on the class of the diagram of a part of the chords of a diagram. -/
theorem counit_of_ofRaw {D : Diagram ι} {C : Finset (Sym2 (ι × ℕ))} (hC : C ⊆ D.chords) :
    counit R ι (of R ι (ofRaw C)) = if C = ∅ then 1 else 0 := by
  rw [counit_of, degree_ofRaw (D.isValid_chords.subset hC)]
  exact if_congr Finset.card_eq_zero rfl rfl

variable (ι)

/-- The coproduct is coassociative. -/
theorem comul_coassoc :
    (TensorProduct.assoc R (ChordAlgebra R ι) (ChordAlgebra R ι) (ChordAlgebra R ι)).toLinearMap ∘ₗ
        (comul R ι).rTensor (ChordAlgebra R ι) ∘ₗ comul R ι =
      (comul R ι).lTensor (ChordAlgebra R ι) ∘ₗ comul R ι := by
  refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
  have hl : ∀ C ∈ D.chords.powerset,
      TensorProduct.assoc R (ChordAlgebra R ι) (ChordAlgebra R ι) (ChordAlgebra R ι)
          ((comul R ι).rTensor (ChordAlgebra R ι)
            (of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw (D.chords \ C)))) =
        ∑ B ∈ C.powerset, of R ι (ofRaw B) ⊗ₜ[R]
          (of R ι (ofRaw (C \ B)) ⊗ₜ[R] of R ι (ofRaw (D.chords \ C))) := by
    intro C hC
    rw [LinearMap.rTensor_tmul,
      comul_of_ofRaw R (D.isValid_chords.subset (Finset.mem_powerset.mp hC)),
      TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun B _ => TensorProduct.assoc_tmul _ _ _
  have hr : ∀ C ∈ D.chords.powerset,
      (comul R ι).lTensor (ChordAlgebra R ι)
          (of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw (D.chords \ C))) =
        ∑ B ∈ (D.chords \ C).powerset, of R ι (ofRaw C) ⊗ₜ[R]
          (of R ι (ofRaw B) ⊗ₜ[R] of R ι (ofRaw ((D.chords \ C) \ B))) := by
    intro C _
    rw [LinearMap.lTensor_tmul,
      comul_of_ofRaw R (D.isValid_chords.subset Finset.sdiff_subset), TensorProduct.tmul_sum]
  show TensorProduct.assoc R (ChordAlgebra R ι) (ChordAlgebra R ι) (ChordAlgebra R ι)
      ((comul R ι).rTensor (ChordAlgebra R ι) (comul R ι (of R ι D))) =
    (comul R ι).lTensor (ChordAlgebra R ι) (comul R ι (of R ι D))
  rw [comul_of, map_sum, map_sum, map_sum, Finset.sum_congr rfl hl,
    Finset.sum_congr rfl hr]
  exact Raw.sum_powerset_sum_powerset_sdiff D.chords fun X Y Z =>
    of R ι (ofRaw X) ⊗ₜ[R] (of R ι (ofRaw Y) ⊗ₜ[R] of R ι (ofRaw Z))

/-- The counit is a left counit of the coproduct. -/
theorem rTensor_counit_comp_comul :
    (counit R ι).toLinearMap.rTensor (ChordAlgebra R ι) ∘ₗ comul R ι =
      TensorProduct.mk R R (ChordAlgebra R ι) 1 := by
  refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
  show (counit R ι).toLinearMap.rTensor (ChordAlgebra R ι) (comul R ι (of R ι D)) =
    (1 : R) ⊗ₜ[R] of R ι D
  rw [comul_of, map_sum, Finset.sum_eq_single ∅]
  · rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      counit_of_ofRaw R (Finset.empty_subset D.chords), if_pos rfl, Finset.sdiff_empty,
      ofRaw_chords]
  · intro C hC hne
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      counit_of_ofRaw R (Finset.mem_powerset.mp hC), if_neg hne, zero_tmul]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- The counit is a right counit of the coproduct. -/
theorem lTensor_counit_comp_comul :
    (counit R ι).toLinearMap.lTensor (ChordAlgebra R ι) ∘ₗ comul R ι =
      (TensorProduct.mk R (ChordAlgebra R ι) R).flip 1 := by
  refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
  show (counit R ι).toLinearMap.lTensor (ChordAlgebra R ι) (comul R ι (of R ι D)) =
    of R ι D ⊗ₜ[R] (1 : R)
  rw [comul_of, map_sum, Finset.sum_eq_single D.chords]
  · rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      counit_of_ofRaw R (Finset.sdiff_subset (s := D.chords) (t := D.chords)),
      if_pos (Finset.sdiff_self D.chords), ofRaw_chords]
  · intro C hC hne
    have hne' : D.chords \ C ≠ ∅ := fun h =>
      hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hC)
        (Finset.sdiff_eq_empty_iff_subset.mp h))
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      counit_of_ofRaw R Finset.sdiff_subset, if_neg hne', tmul_zero]
  · intro h
    exact absurd (Finset.mem_powerset.mpr subset_rfl) h

/-- The coproduct is cocommutative. -/
theorem comm_comp_comul :
    (TensorProduct.comm R (ChordAlgebra R ι) (ChordAlgebra R ι)).toLinearMap ∘ₗ comul R ι =
      comul R ι := by
  refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
  show TensorProduct.comm R (ChordAlgebra R ι) (ChordAlgebra R ι) (comul R ι (of R ι D)) =
    comul R ι (of R ι D)
  rw [comul_of, map_sum]
  refine Finset.sum_nbij' (fun C => D.chords \ C) (fun C => D.chords \ C) ?_ ?_ ?_ ?_ ?_
  · exact fun C _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  · exact fun C _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  · exact fun C hC => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hC)
  · exact fun C hC => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hC)
  · intro C hC
    rw [TensorProduct.comm_tmul, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hC)]

/-- The algebra of chord diagrams is a coalgebra: the coproduct sums over the splittings of
the chords of a diagram, and the counit is the coefficient of the diagram without chords. -/
noncomputable instance instCoalgebra : Coalgebra R (ChordAlgebra R ι) where
  comul := comul R ι
  counit := (counit R ι).toLinearMap
  coassoc := comul_coassoc R ι
  rTensor_counit_comp_comul := rTensor_counit_comp_comul R ι
  lTensor_counit_comp_comul := lTensor_counit_comp_comul R ι

/-- The algebra of chord diagrams is a bialgebra: its coproduct and its counit are algebra
maps. -/
noncomputable instance instBialgebra : Bialgebra R (ChordAlgebra R ι) :=
  Bialgebra.mk' R (ChordAlgebra R ι) (map_one (counit R ι)) (map_mul (counit R ι) _ _)
    (comul_one R ι) (comul_mul R _ _)

/-- The coalgebra of chord diagrams is cocommutative. -/
instance instIsCocomm : Coalgebra.IsCocomm R (ChordAlgebra R ι) :=
  ⟨comm_comp_comul R ι⟩

variable {ι}

/-- The coproduct of the class of a diagram with `n` chords has `2 ^ n` terms. -/
theorem augmentationSq_comul_of (D : Diagram ι) :
    augmentationSq R ι (comul R ι (of R ι D)) = 2 ^ D.degree := by
  rw [comul_of, map_sum, Finset.sum_congr rfl fun C _ => augmentationSq_tmul_of R _ _,
    Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rfl

end ChordAlgebra

end StrandChord
