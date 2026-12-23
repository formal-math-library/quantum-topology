import Canon.Lemmas.MainEquivalence.CasselmanShalika.Degrees
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts

/-!
# Crystals on finitely many separated pieces

A closed set gives a triangle `N ⟶ M ⟶ C` of crystals, in which `N` vanishes off the set and `C`
vanishes on it.  Let finitely many pieces of a prestack enter a chain of closed sets one after the
other.  A crystal that vanishes off these pieces is built by triangles from its parts on the pieces,
so its degrees for a homological functor are built from those of the parts.

## Main definitions

* `SatakeTheory.MainEquivalence.reached`: the points that come from another prestack.
* `SatakeTheory.MainEquivalence.crystalRestriction`: pullback, on triangulated categories.

## Main results

* `SatakeTheory.MainEquivalence.exists_zeroOver_triangle`: the triangle.
* `SatakeTheory.MainEquivalence.isFilteredBy_of_separated`: the degrees.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated DerivedGeometry LanglandsTheory InfinityCat
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut avoiding deRhamSet)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **The triangle of a closed set.**  Its ends vanish over the points over which the crystal
vanishes, up to the set and its complement. -/
theorem exists_zeroOver_triangle {S O : Set X.obj} (h : CutOut X S O)
    (M : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    ∃ T ∈ distTriang (StableHomotopy (isStableCategory_qcoh X.deRham)), T.obj₂ = M ∧
      ZeroOver O T.obj₁ ∧ ZeroOver S T.obj₃ ∧
        ∀ Q : Set X.obj, (∀ {a b : X.obj}, (a ⟶ b) → a ∈ Q → b ∈ Q) →
          (ZeroOver (Q ∩ S) M → ZeroOver Q T.obj₁) ∧ (ZeroOver (Q ∩ O) M → ZeroOver Q T.obj₃) := by
  have hC := isStableCategory_qcoh X.deRham
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨T, hT, hM, hO, hS, hSM, hOM⟩ :=
    h.exists_triangle (𝟙 _) (suspensionShiftIso hC) (fun _ => Iff.rfl) M
  have hQ {Q : Set X.obj} (hQ : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ Q → b ∈ Q) (a b)
      (g : SSet.Edge a b) (ha : a ∈ deRhamSet X Q) : b ∈ deRhamSet X Q :=
    hQ (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints X))) ha
  refine ⟨T, hT, hM, fun y hy n => hO y hy n, fun y hy n => hS y hy n, fun Q hQ' =>
    ⟨fun hZ y hy n => ?_, fun hZ y hy n => ?_⟩⟩
  · exact h.homologyVanishes_of_subset (𝟙 _) T.obj₁.as.as (Q := deRhamSet X Q) (hQ hQ')
      (fun z hz hz' n => (hSM z hz' n).2 (hZ z ⟨hz, hz'⟩ n)) (fun z _ hz' n => hO z hz' n)
      (y := y) hy n
  · exact h.homologyVanishes_of_subset (𝟙 _) T.obj₃.as.as (Q := deRhamSet X Q) (hQ hQ')
      (fun z _ hz' n => hS z hz' n) (fun z hz hz' n => (hOM z hz' n).2 (hZ z ⟨hz, hz'⟩ n))
      (y := y) hy n

section Restriction

variable {E : ClassicalPrestack k} (g : E.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- The points that come from another prestack. -/
def reached : Set X.obj := {P | ∃ z, Nonempty (g.obj z ⟶ P)}

/-- The pullback of crystals, on triangulated categories. -/
abbrev crystalRestriction : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh E.deRham) :=
  StableHomotopy.map _ _ (underlyingPullback (deRhamMap g))

variable {g}

/-- The pullback of a crystal that vanishes over all points from the source is zero. -/
theorem isZero_crystalRestriction {O : Set X.obj}
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} (hM : ZeroOver O M)
    (h : ∀ z, IsReduced (E.p.obj z) → g.obj z ∈ O) : IsZero ((crystalRestriction g).obj M) := by
  refine isZero_iff_zeroOver_univ.2 fun y _ n => ?_
  exact zeroOver_pullback_iff.2 (fun y hy => hM y hy.1) y
    (h _ (LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt y)) n

variable (g) {T : Triangle (StableHomotopy (isStableCategory_qcoh X.deRham))}
  (hT : T ∈ distTriang _)

include hT

/-- The pullbacks of two objects of a triangle, when that of the third one is zero. -/
theorem nonempty_iso_of_isZero₃ (h : IsZero ((crystalRestriction g).obj T.obj₃)) :
    Nonempty ((crystalRestriction g).obj T.obj₁ ≅ (crystalRestriction g).obj T.obj₂) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh E.deRham)
    (F := underlyingPullback (deRhamMap g))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have : IsIso ((crystalRestriction g).map T.mor₁) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((crystalRestriction g).map_distinguished _ hT)).1 h
  exact ⟨asIso ((crystalRestriction g).map T.mor₁)⟩

/-- The pullbacks of two objects of a triangle, when that of the first one is zero. -/
theorem nonempty_iso_of_isZero₁ (h : IsZero ((crystalRestriction g).obj T.obj₁)) :
    Nonempty ((crystalRestriction g).obj T.obj₃ ≅ (crystalRestriction g).obj T.obj₂) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh E.deRham)
    (F := underlyingPullback (deRhamMap g))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have : IsIso ((crystalRestriction g).map T.mor₂) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((crystalRestriction g).map_distinguished _ hT)).1 h
  exact ⟨(asIso ((crystalRestriction g).map T.mor₂)).symm⟩

end Restriction

variable {J : Type*} {E : J → ClassicalPrestack k}
  (g : ∀ j, (E j).toBasedCategory ⥤ᵇ X.toBasedCategory) (o : J → ℤ) {Z : ℤ → Set X.obj}
  (hZ : ∀ n, CutOut X (Z n) (avoiding X (Z n)))
  (hZ' : ∀ n {a b : X.obj}, (a ⟶ b) → a ∈ Z n → b ∈ Z n) {A : Type*} [Category* A] [Abelian A]
  (G : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ A) [G.ShiftSequence ℤ] [G.IsHomological]

/-- A zero object has no degrees. -/
theorem degrees_of_isZero {M : StableHomotopy (isStableCategory_qcoh X.deRham)} (hM : IsZero M) :
    degrees G M = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun n hn => hn ?_
  have := Functor.additive_of_iso (G.isoShift n)
  exact (G.shift n).map_isZero hM

include hZ hZ' in
/-- **Filtration by pieces.**  Let the pieces `g j` enter the closed sets `Z n` at different numbers
`n = o j`.  Then the degrees of a crystal that vanishes off these pieces are built from those of its
parts on the pieces. -/
theorem isFilteredBy_of_separated (N : Finset J) (ho : Set.InjOn o N)
    (hg : ∀ j ∈ N, ∀ P ∈ reached (g j), Nontrivial (X.p.obj P) → ∀ n, P ∈ Z n ↔ o j ≤ n)
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : ZeroOver (avoiding X (⋃ j ∈ N, reached (g j))) M) {D : J → Set ℤ}
    (hD : ∀ j ∈ N, ∀ M', ZeroOver (avoiding X (reached (g j))) M' →
      Nonempty ((crystalRestriction (g j)).obj M' ≅ (crystalRestriction (g j)).obj M) →
        degrees G M' = D j) (hD' : ∀ j ∉ N, D j = ∅) : IsFilteredBy (degrees G M) D := by
  classical
  induction N using Finset.induction_on_max_value o generalizing M D with
  | empty =>
    have hM' : IsZero M := isZero_iff_zeroOver_univ.2 fun y _ n => hM y (fun c φ hc h => by
      simp at h) n
    rw [degrees_of_isZero G hM', show D = fun _ => ∅ from funext fun j => hD' j (by simp)]
    exact .empty
  | insert a s has hmax ih =>
    have ha := Finset.mem_insert_self a s
    have hlt {j} (hj : j ∈ s) : o j ≤ o a - 1 := by
      have := hmax j hj
      have := ho.ne (Finset.mem_insert_of_mem hj) ha (ne_of_mem_of_not_mem hj has)
      lia
    obtain ⟨T, hT, rfl, hO, hS, hQ⟩ := exists_zeroOver_triangle (hZ (o a - 1)) M
    -- the first object lives on the other pieces, the third one on the last piece
    have h₁ : ZeroOver (avoiding X (⋃ j ∈ s, reached (g j))) T.obj₁ :=
      (hQ _ OneLabel.mem_avoiding_of_hom).1 fun y hy => hM y fun c φ hc hc' => by
        obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 hc'
        obtain rfl | hj' := Finset.mem_insert.1 hj
        · have := (hg j hj c h hc _).1 (hZ' _ φ hy.2)
          lia
        · exact hy.1 c φ hc (Set.mem_iUnion₂.2 ⟨j, hj', h⟩)
    have h₃ : ZeroOver (avoiding X (reached (g a))) T.obj₃ :=
      (hQ _ OneLabel.mem_avoiding_of_hom).2 fun y hy => hM y fun c φ hc hc' => by
        obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 hc'
        obtain rfl | hj' := Finset.mem_insert.1 hj
        · exact hy.1 c φ hc h
        · exact hy.2 c φ hc ((hg j hj c h hc _).2 (hlt hj'))
    have hr₁ : IsZero ((crystalRestriction (g a)).obj T.obj₁) :=
      isZero_crystalRestriction hO fun z _ c φ hc h => by
        have := (hg a ha c ⟨z, ⟨φ⟩⟩ hc _).1 h
        lia
    have hr₃ {j} (hj : j ∈ s) : IsZero ((crystalRestriction (g j)).obj T.obj₃) :=
      isZero_crystalRestriction hS fun z hz => by
        have hz' : IsReduced (X.p.obj ((g j).obj z)) := (g j).w_obj z ▸ hz
        rcases subsingleton_or_nontrivial (X.p.obj ((g j).obj z)) with h | h
        · obtain ⟨t, ht⟩ := hZ (o a - 1) _ hz'
          exact (ht _ (𝟙 _) hz').1.2 fun _ _ => Subsingleton.elim _ _
        · exact (hg j (Finset.mem_insert_of_mem hj) _ ⟨z, ⟨𝟙 _⟩⟩ h _).2 (hlt hj)
    have key := ih (ho.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj)) h₁ (D := Function.update D a ∅)
      (fun j hj M' hM' ⟨e⟩ => by
        obtain ⟨i⟩ := nonempty_iso_of_isZero₃ (g j) hT (hr₃ hj)
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj has)]
        exact hD j (Finset.mem_insert_of_mem hj) M' hM' ⟨e ≪≫ i⟩)
      fun j hj => by
        by_cases hja : j = a
        · rw [hja, Function.update_self]
        · rw [Function.update_of_ne hja]
          exact hD' j (by simp [hja, hj])
    have h := key.update_of_distTriang hT (Function.update_self a ∅ D)
    rwa [hD a ha T.obj₃ h₃ (nonempty_iso_of_isZero₁ (g a) hT hr₁), Function.update_idem,
      Function.update_eq_self] at h

end SatakeTheory.MainEquivalence

end
