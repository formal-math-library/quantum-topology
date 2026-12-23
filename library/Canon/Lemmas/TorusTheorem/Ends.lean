/-
The two ends of a plane with respect to a cut.
-/
import Canon.Lemmas.TorusTheorem.Frame
import Mathlib.Order.Interval.Finset.Basic

/-!
# The ends of a plane with respect to a cut

If a framed subgroup `A` meets the subgroup of a cut only on the first axis, then the translates
of a point by `A` lie on one side of the cut far up the second axis, and on one side far down.
Where both ends avoid a set, only finitely many cosets of the first axis carry a point into it.
-/

open Set
open scoped Pointwise

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- The set lies in finitely many right cosets of the subgroup. -/
def CosetFinite (C : Subgroup G) (S : Set G) : Prop :=
  ∃ T : Finset G, ∀ x ∈ S, ∃ f ∈ T, x * f⁻¹ ∈ C

namespace CosetFinite

variable {C C' : Subgroup G} {S S' : Set G}

/-- A smaller set lies in as few cosets. -/
theorem mono (h : CosetFinite C S) (hS : S' ⊆ S) : CosetFinite C S' :=
  h.imp fun _ hT x hx => hT x (hS hx)

/-- A union of two such sets is one. -/
theorem union (h : CosetFinite C S) (h' : CosetFinite C S') : CosetFinite C (S ∪ S') := by
  classical
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  refine ⟨T ∪ T', ?_⟩
  rintro x (hx | hx)
  · exact (hT x hx).imp fun f hf => ⟨Finset.mem_union_left _ hf.1, hf.2⟩
  · exact (hT' x hx).imp fun f hf => ⟨Finset.mem_union_right _ hf.1, hf.2⟩

/-- A finite union of such sets is one. -/
theorem biUnion {ι : Type*} (s : Finset ι) {S : ι → Set G}
    (h : ∀ i ∈ s, CosetFinite C (S i)) : CosetFinite C (⋃ i ∈ s, S i) := by
  classical
  choose T hT using h
  refine ⟨s.attach.biUnion fun i => T i.1 i.2, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  obtain ⟨f, hf, hxf⟩ := hT i hi x hxi
  exact ⟨f, Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, hf⟩, hxf⟩

/-- The property passes to a larger subgroup. -/
theorem le (h : CosetFinite C S) (hC : C ≤ C') : CosetFinite C' S :=
  h.imp fun _ hT x hx => (hT x hx).imp fun _ hf => ⟨hf.1, hC hf.2⟩

/-- Right translation keeps the property. -/
theorem mul_right (h : CosetFinite C S) (f : G) : CosetFinite C {g | g * f⁻¹ ∈ S} := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨T.image (· * f), fun g hg => ?_⟩
  obtain ⟨t, ht, hgt⟩ := hT _ hg
  exact ⟨t * f, Finset.mem_image_of_mem _ ht, by simpa [mul_assoc] using hgt⟩

/-- Left translation by an element commuting with the subgroup keeps the property. -/
theorem mul_left (h : CosetFinite C S) {y : G} (hy : ∀ c ∈ C, Commute y c) :
    CosetFinite C {g | y⁻¹ * g ∈ S} := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨T.image (y * ·), fun g hg => ?_⟩
  obtain ⟨t, ht, hgt⟩ := hT _ hg
  refine ⟨y * t, Finset.mem_image_of_mem _ ht, ?_⟩
  rw [show g * (y * t)⁻¹ = y * (y⁻¹ * g * t⁻¹) * y⁻¹ by group, (hy _ hgt).eq,
    mul_inv_cancel_right]
  exact hgt

/-- Inside a subgroup, finitely many cosets of another are finitely many of the intersection. -/
theorem inf {A B : Subgroup G} (h : CosetFinite A S) (hS : S ⊆ B) :
    CosetFinite (A ⊓ B) S := by
  classical
  obtain ⟨T, hT⟩ := h
  let pick : G → G := fun f =>
    if hf : ∃ x ∈ B, x * f⁻¹ ∈ A then hf.choose else 1
  refine ⟨T.image pick, fun x hx => ?_⟩
  obtain ⟨f, hf, hxf⟩ := hT x hx
  have hex : ∃ y ∈ B, y * f⁻¹ ∈ A := ⟨x, hS hx, hxf⟩
  obtain ⟨hB, hA⟩ := hex.choose_spec
  refine ⟨pick f, Finset.mem_image_of_mem _ hf, ?_⟩
  simp only [pick, dif_pos hex]
  exact ⟨by simpa [mul_assoc] using A.mul_mem hxf (A.inv_mem hA),
    B.mul_mem (hS hx) (B.inv_mem hB)⟩

end CosetFinite

namespace Frame

variable {A B : Subgroup G} (F : Frame A)

/-- The translates of every point far up the second axis lie in `D`. -/
def EndIn (D : Set W) : Prop :=
  ∀ w : W, ∃ N : ℤ, ∀ i j, N ≤ j → F.elt i j • w ∈ D

variable {F}

/-- An end in two sets is in their intersection. -/
theorem EndIn.inter {D E : Set W} (hD : F.EndIn D) (hE : F.EndIn E) : F.EndIn (D ∩ E) := by
  intro w
  obtain ⟨N, hN⟩ := hD w
  obtain ⟨N', hN'⟩ := hE w
  exact ⟨max N N', fun i j hj => ⟨hN i j (le_trans (le_max_left _ _) hj),
    hN' i j (le_trans (le_max_right _ _) hj)⟩⟩

/-- An end in a set is in every larger set. -/
theorem EndIn.mono {D E : Set W} (hD : F.EndIn D) (h : D ⊆ E) : F.EndIn E :=
  fun w => (hD w).imp fun _ hN i j hj => h (hN i j hj)

/-- An end is not in a set and outside it. -/
theorem EndIn.not_compl {D : Set W} (hD : F.EndIn D) [Nonempty W] : ¬ F.EndIn Dᶜ := fun h => by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨N, hN⟩ := (hD.inter h) w
  exact (hN 0 N le_rfl).2 (hN 0 N le_rfl).1

/-- A set invariant under the second axis has its end on the side of each of its points. -/
theorem EndIn.mem_of_forall {D : Set W} (hD : F.EndIn D) {w : W}
    (h : ∀ n : ℤ, F.elt 0 n • w ∈ D ↔ w ∈ D) : w ∈ D := by
  obtain ⟨N, hN⟩ := hD w
  exact (h N).1 (hN 0 N le_rfl)

variable (F)

/-- Two points are on the same side far up and far down. -/
theorem exists_bound {D : Set W} (hD : IsCut B D) (hAB : A ⊓ B ≤ Subgroup.zpowers F.a)
    (w w' : W) :
    ∃ N : ℤ, ∀ i j, N ≤ j → (F.elt i j • w ∈ D ↔ F.elt i j • w' ∈ D) := by
  obtain ⟨T, hT⟩ := hD.2 w w'
  have hfin : {j : ℤ | ∃ i, ∃ f ∈ T, F.elt i j * f⁻¹ ∈ B}.Finite := by
    refine (T.finite_toSet.biUnion (t := fun f => {j : ℤ | ∃ i, F.elt i j * f⁻¹ ∈ B})
      fun f _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro j ⟨i, hi⟩ j' ⟨i', hi'⟩
      have hB : F.elt i j * (F.elt i' j')⁻¹ ∈ B := by
        simpa [mul_assoc] using B.mul_mem hi (B.inv_mem hi')
      have hA : F.elt i j * (F.elt i' j')⁻¹ ∈ A := A.mul_mem (F.elt_mem _ _)
        (A.inv_mem (F.elt_mem _ _))
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hAB ⟨hA, hB⟩)
      rw [F.a_zpow, F.elt_inv, F.elt_mul] at hm
      have := (F.elt_injective hm).2
      omega
    · rintro j ⟨i, f, hf, h⟩
      exact mem_biUnion (Finset.mem_coe.2 hf) ⟨i, h⟩
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun i j hj => by_contra fun h => ?_⟩
  obtain ⟨f, hf, hgf⟩ := hT _ h
  have := hM ⟨i, f, hf, hgf⟩
  omega

/-- Far up the second axis the translates of a point stay on one side. -/
theorem exists_const {D : Set W} (hD : IsCut B D) (hAB : A ⊓ B ≤ Subgroup.zpowers F.a)
    (w : W) : ∃ N : ℤ, ∀ i j, N ≤ j → (F.elt i j • w ∈ D ↔ F.elt 0 N • w ∈ D) := by
  obtain ⟨N₁, h₁⟩ := F.exists_bound hD hAB w (F.a • w)
  obtain ⟨N₂, h₂⟩ := F.exists_bound hD hAB w (F.b • w)
  refine ⟨max N₁ N₂, fun i j hj => ?_⟩
  have ha : F.a = F.elt 1 0 := by simp [Frame.elt]
  have hb : F.b = F.elt 0 1 := by simp [Frame.elt]
  have hrow : ∀ i, (F.elt i j • w ∈ D ↔ F.elt 0 j • w ∈ D) := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      refine Iff.trans ?_ ih
      have h := h₁ n j (le_trans (le_max_left _ _) hj)
      rw [smul_smul, ha, F.elt_mul, add_zero] at h
      exact h.symm
    | pred n ih =>
      refine Iff.trans ?_ ih
      have h := h₁ (-(n : ℤ) - 1) j (le_trans (le_max_left _ _) hj)
      rw [smul_smul, ha, F.elt_mul, add_zero, sub_add_cancel] at h
      exact h
  rw [hrow i]
  induction j, hj using Int.leInduction with
  | base => rfl
  | succ n hn ih =>
    refine Iff.trans ?_ (ih fun i => ?_)
    · have h := h₂ 0 n (le_trans (le_max_right _ _) hn)
      rw [smul_smul, hb, F.elt_mul, add_zero] at h
      exact h.symm
    · induction i using Int.induction_on with
      | zero => rfl
      | succ m ih' =>
        refine Iff.trans ?_ ih'
        have h := h₁ m n (le_trans (le_max_left _ _) hn)
        rw [smul_smul, ha, F.elt_mul, add_zero] at h
        exact h.symm
      | pred m ih' =>
        refine Iff.trans ?_ ih'
        have h := h₁ (-(m : ℤ) - 1) n (le_trans (le_max_left _ _) hn)
        rw [smul_smul, ha, F.elt_mul, add_zero, sub_add_cancel] at h
        exact h

/-- Each end is on one side of the cut. -/
theorem endIn_or_endIn_compl {D : Set W} (hD : IsCut B D)
    (hAB : A ⊓ B ≤ Subgroup.zpowers F.a) : F.EndIn D ∨ F.EndIn Dᶜ := by
  have key : ∀ w w', ∀ {N : ℤ}, (∀ i j, N ≤ j → F.elt i j • w ∈ D) →
      ∃ N', ∀ i j, N' ≤ j → F.elt i j • w' ∈ D := fun w w' N h => by
    obtain ⟨M, hM⟩ := F.exists_bound hD hAB w w'
    exact ⟨max N M, fun i j hj => (hM i j (le_trans (le_max_right _ _) hj)).1
      (h i j (le_trans (le_max_left _ _) hj))⟩
  by_cases h : ∃ w : W, ∃ N : ℤ, ∀ i j, N ≤ j → F.elt i j • w ∈ D
  · obtain ⟨w, N, hN⟩ := h
    exact Or.inl fun w' => key w w' hN
  · refine Or.inr fun w => ?_
    obtain ⟨N, hN⟩ := F.exists_const hD hAB w
    refine ⟨N, fun i j hj hm => h ⟨w, N, fun i' j' hj' => ?_⟩⟩
    exact (hN i' j' hj').2 ((hN i j hj).1 hm)

/-- A set out of both ends is met in finitely many cosets of a subgroup with a nonzero power of
the first axis. -/
theorem cosetFinite_of_endIn {C : Subgroup G} {m : ℤ} (hm : m ≠ 0) (hmC : F.a ^ m ∈ C)
    {D : Set W} (h₁ : F.EndIn Dᶜ) (h₂ : F.flip.EndIn Dᶜ) (w : W) :
    CosetFinite C {x | x ∈ A ∧ x • w ∈ D} := by
  classical
  obtain ⟨N₁, hN₁⟩ := h₁ w
  obtain ⟨N₂, hN₂⟩ := h₂ w
  refine ⟨(Finset.Ico 0 |m| ×ˢ Finset.Ioo (-N₂) N₁).image fun p => F.elt p.1 p.2, ?_⟩
  rintro x ⟨hxA, hxD⟩
  obtain ⟨i, j, rfl⟩ := F.exists_elt hxA
  have hj₁ : j < N₁ := by_contra fun h => hN₁ i j (not_lt.1 h) hxD
  have hj₂ : -N₂ < j := by_contra fun h => hN₂ i (-j) (by omega) (by simpa [flip_elt] using hxD)
  refine ⟨F.elt (i % m) j, Finset.mem_image.2 ⟨(i % m, j), Finset.mem_product.2
    ⟨Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hm, Int.emod_lt_abs _ hm⟩,
      Finset.mem_Ioo.2 ⟨hj₂, hj₁⟩⟩, rfl⟩, ?_⟩
  have hk : i + -(i % m) = m * (i / m) := by linarith [Int.mul_ediv_add_emod i m]
  rw [F.elt_inv, F.elt_mul, add_neg_cancel, hk, ← F.a_zpow, zpow_mul]
  exact C.zpow_mem hmC _

/-- A set out of both ends of each axis is met in finitely many elements. -/
theorem cosetFinite_bot_of_endIn {D : Set W} (h₁ : F.EndIn Dᶜ) (h₂ : F.flip.EndIn Dᶜ)
    (h₃ : F.swap.EndIn Dᶜ) (h₄ : F.swap.flip.EndIn Dᶜ) (w : W) :
    CosetFinite (⊥ : Subgroup G) {x | x ∈ A ∧ x • w ∈ D} := by
  classical
  obtain ⟨N₁, hN₁⟩ := h₁ w
  obtain ⟨N₂, hN₂⟩ := h₂ w
  obtain ⟨N₃, hN₃⟩ := h₃ w
  obtain ⟨N₄, hN₄⟩ := h₄ w
  refine ⟨(Finset.Ioo (-N₄) N₃ ×ˢ Finset.Ioo (-N₂) N₁).image fun p => F.elt p.1 p.2, ?_⟩
  rintro x ⟨hxA, hxD⟩
  obtain ⟨i, j, rfl⟩ := F.exists_elt hxA
  refine ⟨F.elt i j, Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2
    ⟨Finset.mem_Ioo.2 ⟨?_, ?_⟩, Finset.mem_Ioo.2 ⟨?_, ?_⟩⟩, rfl⟩, by simp⟩
  · exact by_contra fun h => hN₄ j (-i) (by omega) (by simpa [flip_elt, swap_elt] using hxD)
  · exact by_contra fun h => hN₃ j i (not_lt.1 h) (by simpa [swap_elt] using hxD)
  · exact by_contra fun h => hN₂ i (-j) (by omega) (by simpa [flip_elt] using hxD)
  · exact by_contra fun h => hN₁ i j (not_lt.1 h) hxD

end Frame

end TorusTheorem
