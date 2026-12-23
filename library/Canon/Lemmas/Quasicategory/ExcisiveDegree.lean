import Canon.Lemmas.Quasicategory.NerveColimitOver
import Canon.Lemmas.Quasicategory.NerveFunctionComplex
import Canon.Lemmas.Quasicategory.SignedSet
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# A functor that is homogeneous of exactly one degree

Let `SignedSet k` be the category of the subsets of a set of `k` elements in which a map takes each
element to an element with a sign; so it has the coproducts of at most `k` points and no others.
The functor to the ordered set `Prop` that is true at the nonempty sets is `n`-excisive exactly for
`k ≤ n`: a strongly cocartesian cube from the empty set to `n + 1` nonempty sets would give a
coproduct of `n + 1` points.  Its `(n - 1)`-excisive approximation is constantly true for `n ≤ k`
and the functor itself otherwise, so it is `n`-reduced exactly for `n ≤ k` and homogeneous of degree
`k` alone.  In several variables the functor that is true when one of the sets is nonempty has the
degree `d i` in the `i`-th variable.

## Main results

* `SSet.ExcisiveDegree.isNExcisive_occupied_iff`, `SSet.ExcisiveDegree.isNReduced_occupied_iff`.
* `SSet.ExcisiveDegree.isExcisiveInEachVariable_someOccupied_iff`,
  `SSet.ExcisiveDegree.isNReducedInEachVariable_someOccupied_iff`,
  `SSet.ExcisiveDegree.isNHomogeneous_someOccupied_iff`: homogeneous functors of several variables
  of every family of degrees.
-/

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet.ExcisiveDegree

open InitialVertex NerveCube NerveFunction

variable {k : ℕ}

/-- The cube of the subsets is strongly cocartesian: a set is the coproduct of its elements. -/
theorem isStronglyCocartesianCube_subsets {m : ℕ} (h : m ≤ k) :
    IsStronglyCocartesianCube (nerveMap (subsets h)) := fun T ↦
  (isColimitOver_nerveMap_iff _ _ _ _).2 (existsUnique_of_subsets h T)

/-- The value of a map to the nerve of `Prop` at an object. -/
noncomputable def val (G : nerve (SignedSet k) ⟶ nerve Prop) (U : SignedSet k) : Prop :=
  nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm U))

/-- The value of the composite of a diagram and a map to the nerve of `Prop`. -/
theorem value_nerveMap_comp {P : Type} [Preorder P] (H : P ⥤ SignedSet k)
    (G : nerve (SignedSet k) ⟶ nerve Prop) (a : P) : value (nerveMap H ≫ G) a = val G (H.obj a) :=
  congrArg (fun y ↦ nerveEquiv (G.app (op ⦋0⦌) y)) (ComposableArrows.ext₀ rfl)

/-- Values are monotone along maps. -/
theorem val_mono (G : nerve (SignedSet k) ⟶ nerve Prop) {U V : SignedSet k} (f : U ⟶ V) :
    val G U ≤ val G V := by
  have h := value_monotone (nerveMap (ComposableArrows.mk₁ f) ≫ G) (Fin.zero_le 1)
  rwa [value_nerveMap_comp, value_nerveMap_comp] at h

/-- The values at nonempty sets are equivalent, and the value at the empty set implies them. -/
theorem val_le (G : nerve (SignedSet k) ⟶ nerve Prop) {U V : SignedSet k}
    (h : U.set.Nonempty → V.set.Nonempty) : val G U ≤ val G V :=
  val_mono G fun x ↦ (⟨(h ⟨x.1, x.2⟩).choose, (h ⟨x.1, x.2⟩).choose_spec⟩, 1)

/-- A functor that is `n`-excisive for some `n` less than `k` and true at the nonempty sets is true
at the empty set. -/
theorem val_empty_of_isNExcisive {n : ℕ} (hn : n < k) {G : nerve (SignedSet k) ⟶ nerve Prop}
    (h : IsNExcisive n G) (hG : ∀ U, U.set.Nonempty → val G U) : val G ⟨∅⟩ := by
  have hc := ((isCartesianCube_iff _).1 (h _ (isStronglyCocartesianCube_subsets hn))).2
    (show True ∈ lowerBounds _ by
      rintro _ ⟨U, hU, rfl⟩ -
      rw [value_nerveMap_comp]
      exact hG _ (Finset.map_nonempty.2 hU)) trivial
  rwa [value_nerveMap_comp] at hc

/-- A functor that is true at the nonempty sets is `n`-excisive exactly when it is true at the empty
set or `n` is at least `k`. -/
theorem isNExcisive_iff {n : ℕ} {G : nerve (SignedSet k) ⟶ nerve Prop}
    (hG : ∀ U, U.set.Nonempty → val G U) : IsNExcisive n G ↔ val G ⟨∅⟩ ∨ k ≤ n := by
  refine ⟨fun h ↦ or_iff_not_imp_right.2 fun hn ↦
    val_empty_of_isNExcisive (not_le.1 hn) h hG, fun h q hq ↦ ?_⟩
  obtain ⟨⟨H⟩, rfl⟩ := nerveFunctor.map_surjective
    (X := Cat.of (ULift.{0} (Finset (Fin (n + 1))))) (Y := Cat.of (SignedSet k)) q
  change ULift.{0} (Finset (Fin (n + 1))) ⥤ SignedSet k at H
  refine (isCartesianCube_iff _).2 ⟨?_, fun y hy hy' ↦ ?_⟩
  · rintro _ ⟨U, -, rfl⟩
    exact value_monotone _ (Finset.empty_subset _)
  · have key : ∀ U : ULift.{0} (Finset (Fin (n + 1))), U.down.Nonempty → val G (H.obj U) :=
      fun U hU ↦ (value_nerveMap_comp H G U).mp (hy ⟨U, hU, rfl⟩ hy')
    refine (value_nerveMap_comp H G ⟨∅⟩).mpr ?_
    have he : ∀ U : SignedSet k, ¬ U.set.Nonempty → U = ⟨∅⟩ := fun ⟨U⟩ hU ↦
      congrArg SignedSet.mk (Finset.not_nonempty_iff_eq_empty.1 hU)
    by_cases h0 : (H.obj ⟨∅⟩).set.Nonempty
    · exact hG _ h0
    · rw [he _ h0]
      rcases h with h | h
      · exact h
      · obtain ⟨i, hi⟩ := exists_not_nonempty h (fun b β hβ ↦
          ((isColimitOver_nerveMap_iff _ _ _ H).1 (hq ⟨Finset.univ⟩) b β hβ).exists) h0
        rw [← he _ hi]
        exact key _ (Finset.singleton_nonempty i)

/-- The functor that is true at the nonempty subsets of a set of `k` elements is `n`-excisive
exactly for `k ≤ n`. -/
theorem isNExcisive_occupied_iff (k n : ℕ) : IsNExcisive n (nerveMap (occupied k)) ↔ k ≤ n :=
  (isNExcisive_iff (G := nerveMap (occupied k)) fun _ h ↦ h).trans
    (or_iff_right Finset.not_nonempty_empty)

section FunctionComplex

variable [NeZero k]

open scoped Classical in
/-- The empty set and the set of one element, as a functor on `Prop`. -/
noncomputable def subpoint (k : ℕ) [NeZero k] : Prop ⥤ SignedSet k where
  obj p := ⟨({0} : Finset (Fin k)).filter fun _ ↦ p⟩
  map f := incl (Finset.monotone_filter_right _ fun _ _ ↦ f.le)

/-- The subset given by a proposition is nonempty exactly when the proposition is true. -/
theorem nonempty_subpoint_iff (p : Prop) : ((subpoint k).obj p).set.Nonempty ↔ p := by
  by_cases h : p <;> simp [subpoint, h]

/-- The maps from the nerve of the signed sets to the nerve of `Prop` are the monotone maps
`Prop →o Prop`: they only see whether a set is empty. -/
noncomputable def funSignedIso (k : ℕ) [NeZero k] :
    (ihom (nerve (SignedSet k))).obj (nerve Prop) ≅ nerve (Prop →o Prop) where
  hom := (pre (nerveMap (subpoint k))).app (nerve Prop) ≫ funIso.hom
  inv := funIso.inv ≫ (pre (nerveMap (occupied k))).app (nerve Prop)
  hom_inv_id := by
    have h : (pre (nerveMap (subpoint k))).app (nerve Prop) ≫
        (pre (nerveMap (occupied k))).app (nerve Prop) =
        𝟙 ((ihom (nerve (SignedSet k))).obj (nerve Prop)) := by
      rw [← NatTrans.comp_app, ← pre_map]
      apply uncurry_injective
      rw [uncurry_pre, uncurry_id_eq_ev]
      refine nerve_hom_ext_of_vertices fun ⟨x, v⟩ ↦ ?_
      obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective x
      have h := nonempty_subpoint_iff (k := k) U.set.Nonempty
      have e : (nerveMap (occupied k) ≫ nerveMap (subpoint k)).app (op ⦋0⦌) (nerveEquiv.symm U) =
        nerveEquiv.symm ((subpoint k).obj U.set.Nonempty) := ComposableArrows.ext₀ rfl
      have hv : (homOfVertex v).app (op ⦋0⦌) (nerveEquiv.symm ((subpoint k).obj U.set.Nonempty)) =
          (homOfVertex v).app (op ⦋0⦌) (nerveEquiv.symm U) :=
        nerveEquiv.injective
          (le_antisymm (val_le (homOfVertex v) h.1) (val_le (homOfVertex v) h.2))
      exact (congrArg (fun y ↦ ((ihom.ev (nerve (SignedSet k))).app (nerve Prop)).app (op ⦋0⦌)
        (y, v)) e).trans ((NerveLimit.homOfVertex_app v _).symm.trans
          (hv.trans (NerveLimit.homOfVertex_app v _)))
    rw [Category.assoc, Iso.hom_inv_id_assoc, h]
  inv_hom_id := by
    have h : (pre (nerveMap (occupied k))).app (nerve Prop) ≫
        (pre (nerveMap (subpoint k))).app (nerve Prop) =
        𝟙 ((ihom (nerve Prop)).obj (nerve Prop)) := by
      have h : nerveMap (subpoint k) ≫ nerveMap (occupied k) = 𝟙 (nerve Prop) :=
        nerve_hom_ext_of_vertices fun x ↦
          ComposableArrows.ext₀ (propext (nonempty_subpoint_iff _))
      rw [← NatTrans.comp_app, ← pre_map, h, pre_id, NatTrans.id_app]
    rw [Category.assoc, reassoc_of% h, Iso.inv_hom_id]

/-- The monotone map of a functor. -/
theorem funSignedIso_app (v : ((ihom (nerve (SignedSet k))).obj (nerve Prop)) _⦋0⦌) (p : Prop) :
    nerveEquiv ((funSignedIso k).hom.app _ v) p = val (homOfVertex v) ((subpoint k).obj p) := by
  refine (congrArg (fun f : Prop →o Prop ↦ f p) (nerveEquiv_funHom _)).trans ?_
  change value (homOfVertex (((pre (nerveMap (subpoint k))).app (nerve Prop)).app _ v)) p = _
  rw [homOfVertex_pre_app_vertex, value_nerveMap_comp]

omit [NeZero k] in
/-- The values of a constant functor. -/
theorem val_const (p : Prop) (U : SignedSet k) :
    val (const (nerveEquiv.symm p) : nerve (SignedSet k) ⟶ nerve Prop) U = p :=
  congrArg (fun y : (nerve Prop) _⦋0⦌ ↦ nerveEquiv y) (const_app_zero _ _)

/-- A functor that is true at the nonempty sets is `n`-reduced exactly when it is true at the empty
set or `n` is at most `k`. -/
theorem isNReduced_iff {n : ℕ+} {G : nerve (SignedSet k) ⟶ nerve Prop}
    (hG : ∀ U, U.set.Nonempty → val G U) : IsNReduced n G ↔ val G ⟨∅⟩ ∨ (n : ℕ) ≤ k := by
  constructor
  · rintro ⟨c, hc, ht⟩
    by_contra! hne
    have h1 := ((isReflection_iff (funSignedIso k) _ c).1 hc).2 (diagramVertex G)
      (by rw [homOfVertex_diagramVertex_eq]; exact (isNExcisive_iff hG).2 (Or.inr (by omega)))
      le_rfl False
    have h2 := (isHomTerminal_iff (funSignedIso k) _).1 ht (OrderHom.const Prop True) False trivial
    have h3 := h1 h2
    rw [funSignedIso_app, homOfVertex_diagramVertex_eq] at h3
    exact hne.1 (val_le G (fun h ↦ absurd ((nonempty_subpoint_iff _).1 h) id) h3)
  · intro h
    let T := diagramVertex (const (nerveEquiv.symm True) : nerve (SignedSet k) ⟶ nerve Prop)
    have hT : ∀ p, nerveEquiv ((funSignedIso k).hom.app _ T) p = True := fun p ↦ by
      rw [funSignedIso_app, homOfVertex_diagramVertex_eq, val_const]
    obtain ⟨c, hc⟩ := exists_apex_eq (funSignedIso k) (yonedaEquiv.symm (diagramVertex G)) T
      fun t p ↦ by
        rw [hT]
        exact fun _ ↦ trivial
    refine ⟨c, (isReflection_iff (funSignedIso k) _ c).2 ⟨?_, fun v hv hxv p ↦ ?_⟩,
      (isHomTerminal_iff (funSignedIso k) _).2 fun m i ↦ ?_⟩
    · rw [hc, homOfVertex_diagramVertex_eq]
      exact (isNExcisive_iff fun U _ ↦ (val_const _ U).mpr trivial).2
        (Or.inl ((val_const _ _).mpr trivial))
    · have hle : ∀ U, val G U → val (homOfVertex v) U := fun U hU ↦ by
        have h1 := hxv U.set.Nonempty
        have h2 := nonempty_subpoint_iff (k := k) U.set.Nonempty
        rw [funSignedIso_app, funSignedIso_app, homOfVertex_diagramVertex_eq] at h1
        exact val_le _ h2.1 (h1 (val_le _ h2.2 hU))
      have h0 : val (homOfVertex v) ⟨∅⟩ := h.elim (hle _) fun hn ↦
        val_empty_of_isNExcisive (by have := n.pos; omega) hv fun U hU ↦ hle U (hG U hU)
      exact fun _ ↦ (funSignedIso_app v p).mpr
        (val_le _ (fun h ↦ absurd h Finset.not_nonempty_empty) h0)
    · rw [hc, hT]
      exact fun _ ↦ trivial

/-- The functor that is true at the nonempty subsets of a set of `k` elements is `n`-reduced
exactly for `n ≤ k`. -/
theorem isNReduced_occupied_iff (n : ℕ+) :
    IsNReduced n (nerveMap (occupied k)) ↔ (n : ℕ) ≤ k :=
  (isNReduced_iff (G := nerveMap (occupied k)) fun _ h ↦ h).trans
    (or_iff_right Finset.not_nonempty_empty)

end FunctionComplex

section SeveralVariables

variable {ι : Type} (d : ι → ℕ+)

/-- With the other variables frozen at `x` the functor is true when the set is nonempty or one of
the frozen sets is. -/
theorem val_sliceIncl (x : (∏ᶜ signedSets d) _⦋0⦌) (i : ι) (U : SignedSet (d i)) :
    val (sliceIncl (signedSets d) x i ≫ someOccupied d) U ↔
      U.set.Nonempty ∨ ∃ j ≠ i, (nerveEquiv ((Pi.π (signedSets d) j).app _ x)).set.Nonempty := by
  let y := (sliceIncl (signedSets d) x i).app (op ⦋0⦌) (nerveEquiv.symm U)
  have h1 : nerveEquiv ((Pi.π (signedSets d) i).app (op ⦋0⦌) y) = U :=
    congrArg (fun f : signedSets d i ⟶ signedSets d i ↦
      nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm U))) (NerveCube.sliceIncl_π_self _ x i)
  have h2 {j : ι} (h : i ≠ j) : nerveEquiv ((Pi.π (signedSets d) j).app (op ⦋0⦌) y) =
      nerveEquiv ((Pi.π (signedSets d) j).app _ x) :=
    (congrArg (fun f : signedSets d i ⟶ signedSets d j ↦
      nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm U))) (NerveCube.sliceIncl_π_of_ne _ x h)).trans
        (congrArg (fun z : (signedSets d j) _⦋0⦌ ↦ nerveEquiv z) (const_app_zero _ _))
  have h3 : val (sliceIncl (signedSets d) x i ≫ someOccupied d) U ↔
      ∃ j, (nerveEquiv ((Pi.π (signedSets d) j).app (op ⦋0⦌) y)).set.Nonempty := Iff.rfl
  rw [h3]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      exact Or.inl (h1 ▸ hj)
    · exact Or.inr ⟨j, Ne.symm hij, h2 hij ▸ hj⟩
  · rintro (h | ⟨j, hij, hj⟩)
    · exact ⟨i, h1.symm ▸ h⟩
    · exact ⟨j, (h2 hij.symm).symm ▸ hj⟩

/-- The family of empty sets. -/
noncomputable def emptySets : (∏ᶜ signedSets d) _⦋0⦌ :=
  (Pi.lift fun _ ↦ const (nerveEquiv.symm ⟨∅⟩) : (Δ[0] : SSet.{0}) ⟶ ∏ᶜ signedSets d).app _
    (stdSimplex.obj₀Equiv.symm 0)

/-- With the other sets empty the functor is false at the empty set. -/
theorem not_val_sliceIncl_emptySets (i : ι) :
    ¬ val (sliceIncl (signedSets d) (emptySets d) i ≫ someOccupied d) ⟨∅⟩ := by
  have hπ (j : ι) : nerveEquiv ((Pi.π (signedSets d) j).app _ (emptySets d)) = ⟨∅⟩ :=
    (congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ signedSets d j ↦
      nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (Pi.lift_π _ j)).trans
        (congrArg (fun z : (signedSets d j) _⦋0⦌ ↦ nerveEquiv z) (const_app_zero _ _))
  rw [val_sliceIncl]
  rintro (h | ⟨j, -, hj⟩)
  · exact Finset.not_nonempty_empty h
  · rw [hπ] at hj
    exact Finset.not_nonempty_empty hj

/-- The functor that is true when one of the sets is nonempty is excisive of degree `n i` in the
`i`-th variable exactly for `d i ≤ n i`. -/
theorem isExcisiveInEachVariable_someOccupied_iff (n : ι → ℕ) :
    IsExcisiveInEachVariable (signedSets d) n (someOccupied d) ↔ ∀ i, (d i : ℕ) ≤ n i := by
  have hG (i : ι) (x : (∏ᶜ signedSets d) _⦋0⦌) (U : SignedSet (d i)) (hU : U.set.Nonempty) :
      val (sliceIncl (signedSets d) x i ≫ someOccupied d) U :=
    (val_sliceIncl d x i U).2 (Or.inl hU)
  exact ⟨fun h i ↦ ((isNExcisive_iff (hG i _)).1 (h i (emptySets d))).resolve_left
    (not_val_sliceIncl_emptySets d i), fun h i x ↦ (isNExcisive_iff (hG i x)).2 (Or.inr (h i))⟩

/-- The functor that is true when one of the sets is nonempty is `n⃗`-reduced exactly for
`n⃗ ≤ d⃗`. -/
theorem isNReducedInEachVariable_someOccupied_iff (n : ι → ℕ+) :
    IsNReducedInEachVariable (signedSets d) n (someOccupied d) ↔ ∀ i, n i ≤ d i := by
  have hG (i : ι) (x : (∏ᶜ signedSets d) _⦋0⦌) (U : SignedSet (d i)) (hU : U.set.Nonempty) :
      val (sliceIncl (signedSets d) x i ≫ someOccupied d) U :=
    (val_sliceIncl d x i U).2 (Or.inl hU)
  exact ⟨fun h i ↦ ((isNReduced_iff (hG i _)).1 (h i (emptySets d))).resolve_left
    (not_val_sliceIncl_emptySets d i), fun h i x ↦ (isNReduced_iff (hG i x)).2 (Or.inr (h i))⟩

/-- The functor that is true when one of the sets is nonempty is `n⃗`-homogeneous for `n⃗ = d⃗`
only. -/
theorem isNHomogeneous_someOccupied_iff (n : ι → ℕ+) :
    IsNHomogeneous (signedSets d) n (someOccupied d) ↔ n = d := by
  refine (and_congr (isNReducedInEachVariable_someOccupied_iff d n)
    (isExcisiveInEachVariable_someOccupied_iff d _)).trans ⟨fun h ↦ ?_, ?_⟩
  · exact funext fun i ↦ le_antisymm (h.1 i) (h.2 i)
  · rintro rfl
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

end SeveralVariables

end SSet.ExcisiveDegree
