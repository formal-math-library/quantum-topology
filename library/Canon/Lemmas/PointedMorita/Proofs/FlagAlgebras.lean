import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.PointedMorita.Flats
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories

/-!
# Factorization algebras that are constructible for a flag

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  A factorization algebra that is
constructible for the hyperplanes is so for the flag of flats if, inside every slab between
hyperplanes perpendicular to an axis, its values do not change with the axes after this one.

## Main definitions

* `FactorizationHomology.Stratification.Inverts`: maps that invert the inclusion of a box.

## Main results

* `FactorizationHomology.Stratification.isConstructible_iff`
* `FactorizationHomology.Stratification.IsConstructible.lowerSets`
-/

universe u v

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat TopologicalSpace Set

noncomputable section

namespace InfinityCat

/-- A map out of a nerve that inverts a composite and its first factor inverts the second. -/
theorem isInvertibleEdge_app_of_comp {A : Type u} [Category.{v} A] {E : SSet.{max u v}}
    [Quasicategory E] (G : nerve A ⟶ E) {a b c : A} {f : a ⟶ b} {g : b ⟶ c}
    (hf : E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ f)))
    (hfg : E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ (f ≫ g)))) :
    E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ g)) := by
  have h₁ := (SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f).map G)).1 hf
  have h₂ := (SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk (f ≫ g)).map G)).1 hfg
  refine (SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk g).map G)).2 ?_
  rw [← Truncated.HomotopyCategory.homMk_comp_homMk
    ((((nerve.nonempty_compStruct_iff _ _ _).2 (rfl : f ≫ g = f ≫ g)).some).map G).toTruncated]
    at h₂
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁ h₂

end InfinityCat

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {X : Stratification n m} {r : SegalGamma}
  {C : SymmetricMonoidalInfinityCategory.{u}} {A : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total}

/-- A map out of the families of open subsets of some copies of `ℝⁿ` *inverts the inclusion* of the
box `a` in the box `b`, in the copies that belong to `s`. -/
def Inverts (A : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total) (s : Set (Fin r)) (a b : RnBox n) :
    Prop :=
  ∀ h : a ≤ b, C.total.IsInvertibleEdge (A.app (op ⦋1⦌) (ComposableArrows.mk₁
    (OpenFam.single.map (homOfLE ((copies s).monotone (RnBox.openSet_mono h))))))

/-- Constructible factorization algebras, in terms of boxes. -/
theorem isConstructible_iff {𝒯 : Set (Set (Fin n))} : X.IsConstructible 𝒯 C A ↔
    IsFactorizationAlgebra C A ∧ ∀ (s : Set (Fin r)) (a b : RnBox n),
      X.MeetSameFlats 𝒯 a.openSet.{u} b.openSet → Inverts A s a b := by
  refine and_congr_right fun _ => forall_congr' fun s => ⟨fun h a b hab hle => ?_, fun h => ?_⟩
  · exact (isInvertibleEdge_iff_edge _).1
      (h _ _ (RnBox.openSet_mono hle) a.isOpenBox b.isOpenBox hab)
  · intro U W hUW hU hW hUW'
    obtain ⟨a, rfl⟩ := hU.exists_eq
    obtain ⟨b, rfl⟩ := hW.exists_eq
    exact (isInvertibleEdge_iff_edge _).2 (h a b hUW' (RnBox.set_subset_iff.1 fun x hx =>
      hUW (show ULift.up x ∈ a.openSet from hx)))

theorem Inverts.trans {s : Set (Fin r)} {a b c : RnBox n} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : Inverts A s a b) (h₂ : Inverts A s b c) : Inverts A s a c := fun h => by
  have := isInvertibleEdge_app_comp A (h₁ hab) (h₂ hbc)
  rwa [← Functor.map_comp] at this

theorem Inverts.of_trans {s : Set (Fin r)} {a b c : RnBox n} (h₁ : Inverts A s a b) (hab : a ≤ b)
    (h₂ : Inverts A s a c) : Inverts A s b c := fun h =>
  isInvertibleEdge_app_of_comp A (h₁ hab) (by
    rw [← Functor.map_comp]
    exact h₂ (hab.trans h))

/-- **A factorization algebra that is constructible for the hyperplanes is so for the flag** if,
inside every slab perpendicular to an axis that contains no hyperplane, its values on boxes depend
only on the hyperplanes that are perpendicular to the axes before this one and meet the boxes. -/
theorem IsConstructible.lowerSets (hA : X.IsConstructible (range ({·})) C A)
    (h : ∀ (s : Set (Fin r)) (d : Fin n) (lo hi : ℝ) (a b : RnBox n), (∀ i, X.cut d i ∉ Ioo lo hi) →
      lo < b.lo d → b.hi d < hi → (∀ e < d, ∀ i,
        X.cut e i ∈ Ioo (a.lo e) (a.hi e) ↔ X.cut e i ∈ Ioo (b.lo e) (b.hi e)) →
          Inverts A s a b) : X.IsConstructible {T | IsLowerSet T} C A := by
  rw [isConstructible_iff] at hA ⊢
  refine ⟨hA.1, fun s a b hab hle => ?_⟩
  obtain hab | ⟨d, hd, hab⟩ := exists_of_meetSameFlats_lowerSets hle hab
  · exact hA.2 s a b hab hle
  obtain ⟨x, hx, hx'⟩ := exists_between (a.lo_lt_hi d)
  obtain ⟨y, hy, hy'⟩ := exists_between hx'
  -- the boxes with a shorter side in the direction `d`
  have key (c : RnBox n) (hc : a ≤ c) (hc' : c ≤ b) : c.withSide d hy ≤ c ∧
      Inverts A s (c.withSide d hy) c := by
    refine ⟨fun e => ?_, hA.2 s _ _ (meetSameFlats_singletons_iff.2 fun e i => ?_)⟩
    · rcases eq_or_ne e d with rfl | he
      · simpa [RnBox.withSide] using ⟨((hc e).1.trans_lt hx).le, (hy'.trans_le (hc e).2).le⟩
      · simp [RnBox.withSide, he]
    · rcases eq_or_ne e d with rfl | he
      · refine iff_of_false (fun h => hd i ?_) fun h =>
          hd i ⟨(hc' e).1.trans_lt h.1, h.2.trans_le (hc' e).2⟩
        simp only [RnBox.withSide, RnBox.lo_ofEnds, RnBox.hi_ofEnds, Function.update_self] at h
        exact ⟨((hle e).1.trans_lt hx).trans h.1, h.2.trans (hy'.trans_le (hle e).2)⟩
      · simp [RnBox.withSide, he]
  obtain ⟨h₁, h₁'⟩ := key a le_rfl hle
  obtain ⟨h₂, h₂'⟩ := key b hle le_rfl
  have h₃ : a.withSide d hy ≤ b.withSide d hy := fun e => by
    rcases eq_or_ne e d with rfl | he
    · simp [RnBox.withSide]
    · simpa [RnBox.withSide, he] using hle e
  refine h₁'.of_trans h₁ (Inverts.trans h₃ h₂ (h s d _ _ _ _ hd ?_ ?_ fun e he i => ?_) h₂') hle
  · simpa [RnBox.withSide] using (hle d).1.trans_lt hx
  · simpa [RnBox.withSide] using hy'.trans_le (hle d).2
  · simpa [RnBox.withSide, he.ne] using hab e he i

end FactorizationHomology.Stratification
