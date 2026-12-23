/-
When the augmentation of a nearly exact complex of representations is bijective on homology.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import Mathlib.Algebra.Group.Nat.Even

/-!
# The augmentation of a nearly exact complex

Let `⋯ → K 2 → K 1 → K 0` be a complex of representations, exact in low degrees.  If on the
homology of degrees below `q` the differentials of even index are bijective and in degree `q`
the differential `K 2 → K 1` is zero, then `H_q(K 1) → H_q(K 0)` is bijective.  This replaces the
spectral sequence of the homological stability argument: by induction on the degree the cycle
modules of even index have no homology and those of odd index that of their ambient term.
-/

open CategoryTheory Limits groupHomology

noncomputable section

namespace StableMappingClass.GroupStability

variable {k G : Type} [CommRing k] [Group G]

/-- The map of homology in degree `j` induced by a morphism of representations. -/
abbrev homMap (j : ℕ) {A B : Rep.{0} k G} (f : A ⟶ B) : groupHomology A j ⟶ groupHomology B j :=
  map (MonoidHom.id G) f j

/-- Composites induce composites. -/
theorem homMap_comp_apply {j : ℕ} {A B C : Rep.{0} k G} (f : A ⟶ B) (g : B ⟶ C)
    (x : groupHomology A j) : homMap j (f ≫ g) x = homMap j g (homMap j f x) :=
  congrArg (fun h => h.hom x) (map_id_comp f g j)

/-- The zero morphism induces zero. -/
theorem homMap_zero_apply {j : ℕ} {A B : Rep.{0} k G} (x : groupHomology A j) :
    homMap j (0 : A ⟶ B) x = 0 := by
  have h : homMap j (0 : A ⟶ B) = 0 := (groupHomology.functor k G j).map_zero A B
  rw [h]
  rfl

variable (K : ℕ → Rep.{0} k G) (d : ∀ i, K (i + 1) ⟶ K i) (hd : ∀ i, d (i + 1) ≫ d i = 0)

/-- The module of cycles. -/
abbrev cycleRep (i : ℕ) : Rep.{0} k G := kernel (d i)

/-- The differential onto the cycles. -/
abbrev toCycleRep (i : ℕ) : K (i + 2) ⟶ cycleRep K d i := kernel.lift (d i) (d (i + 1)) (hd i)

/-- The sequence of cycles. -/
abbrev cycleSequence (i : ℕ) : ShortComplex (Rep.{0} k G) :=
  ShortComplex.mk (kernel.ι (d (i + 1))) (toCycleRep K d hd i) (by
    rw [← cancel_mono (kernel.ι (d i)), Category.assoc, kernel.lift_ι, kernel.condition,
      zero_comp])

/-- The sequence at the augmentation. -/
abbrev augmentationSequence : ShortComplex (Rep.{0} k G) :=
  ShortComplex.mk (kernel.ι (d 0)) (d 0) (kernel.condition _)

/-- Exactness at a term makes the differential onto its cycles surjective. -/
theorem toCycleRep_surjective (i : ℕ)
    (hex : ∀ x, (d i).hom x = 0 → ∃ y, (d (i + 1)).hom y = x) :
    Function.Surjective (toCycleRep K d hd i).hom := by
  intro z
  obtain ⟨y, hy⟩ := hex ((kernel.ι (d i)).hom z)
    (congrArg (fun f => f.hom z) (kernel.condition (d i)))
  refine ⟨y, (Rep.mono_iff_injective (kernel.ι (d i))).1 inferInstance ?_⟩
  exact (congrArg (fun f => f.hom y) (kernel.lift_ι (d i) (d (i + 1)) (hd i))).trans hy

/-- Exactness at a term makes the sequence of cycles short exact. -/
theorem cycleSequence_shortExact (i : ℕ)
    (hex : ∀ x, (d i).hom x = 0 → ∃ y, (d (i + 1)).hom y = x) :
    (cycleSequence K d hd i).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ <|
    isKernelOfComp (f := toCycleRep K d hd i) (kernel.ι (d i)) (d (i + 1)) (kernelIsKernel _) _
      (kernel.lift_ι _ _ _)
  mono_f := inferInstanceAs (Mono (kernel.ι (d (i + 1))))
  epi_g := (Rep.epi_iff_surjective _).2 (toCycleRep_surjective K d hd i hex)

variable {K d} {q : ℕ}
  (hex : ∀ i, i ≤ q → ∀ x, (d i).hom x = 0 → ∃ y, (d (i + 1)).hom y = x)
  (heven : ∀ j i, j < q → Even i → 2 ≤ i → j + i ≤ q + 2 → Function.Bijective (homMap j (d i)))

include hd hex heven in
/-- In low total degree the cycles of even index have no homology and those of odd index that of
the term that contains them. -/
theorem homMap_cycleRep : ∀ j, j < q → ∀ i, j + i ≤ q →
    (Even i → ∀ z : groupHomology (cycleRep K d i) j, z = 0) ∧
    (Odd i → Function.Bijective (homMap j (kernel.ι (d i)))) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj i hi
    have hsurj : Function.Surjective (homMap j (toCycleRep K d hd i)) := by
      rcases j with - | j
      · have : Epi (toCycleRep K d hd i) :=
          (Rep.epi_iff_surjective _).2 (toCycleRep_surjective K d hd i (hex i (by omega)))
        exact (ModuleCat.epi_iff_surjective _).1 inferInstance
      · have hS := cycleSequence_shortExact K d hd i (hex i (by omega))
        intro z
        refine (ShortComplex.moduleCat_exact_iff _).1
          (mapShortComplex₃_exact hS (i := j + 1) (j := j) rfl) z ?_
        have hcomp : homMap j (kernel.ι (d (i + 1))) (δ hS (j + 1) j rfl z) = 0 :=
          ShortComplex.moduleCat_zero_apply (mapShortComplex₁ hS (i := j + 1) (j := j) rfl) z
        rcases Nat.even_or_odd (i + 1) with he | ho
        · exact (ih j (by omega) (by omega) (i + 1) (by omega)).1 he _
        · exact ((ih j (by omega) (by omega) (i + 1) (by omega)).2 ho).1
            (hcomp.trans (map_zero _).symm)
    refine ⟨fun he z => ?_, fun ho => ?_⟩
    · obtain ⟨y, rfl⟩ := hsurj z
      obtain ⟨w, rfl⟩ := (heven j (i + 2) hj (he.add (by decide)) (by omega) (by omega)).2 y
      rw [← homMap_comp_apply, show d (i + 2) ≫ toCycleRep K d hd i = 0 by
        rw [← cancel_mono (kernel.ι (d i)), Category.assoc, kernel.lift_ι, hd, zero_comp],
        homMap_zero_apply]
    · have hb := heven j (i + 1) hj ho.add_one (by
        have : 0 < i := ho.pos
        omega) (by omega)
      have hc : ∀ y, homMap j (d (i + 1)) y =
          homMap j (kernel.ι (d i)) (homMap j (toCycleRep K d hd i) y) := fun y => by
        rw [← homMap_comp_apply, kernel.lift_ι]
      refine ⟨fun u v h => ?_, fun w => ?_⟩
      · obtain ⟨a, rfl⟩ := hsurj u
        obtain ⟨b, rfl⟩ := hsurj v
        rw [← hc, ← hc] at h
        rw [hb.1 h]
      · obtain ⟨y, hy⟩ := hb.2 w
        exact ⟨_, (hc y).symm.trans hy⟩

include hd hex heven in
/-- **The criterion.** -/
theorem bijective_homMap_augmentation (h0 : Function.Surjective (d 0).hom)
    (hone : ∀ x, homMap q (d 1) x = 0) : Function.Bijective (homMap q (d 0)) := by
  have hS : (augmentationSequence K d).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
      mono_f := inferInstanceAs (Mono (kernel.ι (d 0)))
      epi_g := (Rep.epi_iff_surjective _).2 h0 }
  have hS' := cycleSequence_shortExact K d hd 0 (hex 0 (by omega))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1 (mapShortComplex₂_exact hS q) x hx
    have hz : ∃ w, homMap q (toCycleRep K d hd 0) w = z := by
      rcases q with - | q
      · have : Epi (toCycleRep K d hd 0) :=
          (Rep.epi_iff_surjective _).2 (toCycleRep_surjective K d hd 0 (hex 0 le_rfl))
        exact (ModuleCat.epi_iff_surjective _).1
          (epi_map_0_of_epi (toCycleRep K d hd 0)) z
      · refine (ShortComplex.moduleCat_exact_iff _).1
          (mapShortComplex₃_exact hS' (i := q + 1) (j := q) rfl) z ?_
        exact ((homMap_cycleRep hd hex heven q (by omega) 1 le_rfl).2 odd_one).1
          ((ShortComplex.moduleCat_zero_apply
            (mapShortComplex₁ hS' (i := q + 1) (j := q) rfl) z).trans (map_zero _).symm)
    obtain ⟨w, rfl⟩ := hz
    exact (homMap_comp_apply _ _ w).symm.trans
      (by rw [kernel.lift_ι]; exact hone w)
  · rcases q with - | q
    · have : Epi (d 0) := (Rep.epi_iff_surjective _).2 h0
      exact (ModuleCat.epi_iff_surjective _).1 inferInstance y
    · exact (ShortComplex.moduleCat_exact_iff _).1
        (mapShortComplex₃_exact hS (i := q + 1) (j := q) rfl) y
        ((homMap_cycleRep hd hex heven q (by omega) 0 (by omega)).1 Even.zero _)

end StableMappingClass.GroupStability
