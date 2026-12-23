import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.KilledTower

/-!
# Objects with bounds on symmetric and exterior powers

Let `S n I` and `L n I` be commuting exact endofunctors of a triangulated category, indexed by
natural numbers `n` and finite sets `I` of coordinates, that behave like the symmetric and the
exterior powers of functors `W I`, where each further coordinate `i` is a map from `W (I + i)` to
the identity with fibre `W I`.  If `r + s` is at most the number of coordinates, an object killed by
`S (s + 1)` of the smallest and by `L (r + 1)` of the largest of the `W I` is built from objects
killed by some `W I`.

The proof is by induction on `s`.  An object killed by the composite of the functors
`S s (I + i)` is built from objects killed by one of them, and the composite vanishes: after each
`S s (I + i)` the coordinate `i` has a section, so that it splits off a line from `W J`.

## Main results

* `SatakeTheory.CoarseFunctor.prop_of_powers`: a triangulated property of the objects killed by some
  `W I` holds for all objects with such bounds.
-/

universe w v u

namespace SatakeTheory.CoarseFunctor

open CategoryTheory Limits Pretriangulated

variable {C : Type u} [Category.{v} C] {ι : Type*} [DecidableEq ι] {S L : ℕ → Finset ι → C ⥤ C}
  {U : ObjectProperty C}

/-- If, after `S s (I + i)`, a vanishing exterior power stays zero when its order is lowered and `i`
is removed from its coordinates, then the composite of enough of these functors vanishes. -/
theorem isZero_foldl_of_exteriorPower [HasZeroMorphisms C] [∀ n I, (S n I).PreservesZeroMorphisms]
    (hLS : ∀ m I n J X, Nonempty ((L m I).obj ((S n J).obj X) ≅ (S n J).obj ((L m I).obj X)))
    {s : ℕ} {I : Finset ι} (hU : ∀ i X, U X → U ((S s (insert i I)).obj X))
    (hzero : ∀ J X, U X → IsZero ((L 0 J).obj X) → IsZero X)
    (hsection : ∀ r J i, I ⊆ J → i ∉ J → ∀ X, U X →
      IsZero ((L (r + 1) (insert i J)).obj ((S s (insert i I)).obj X)) →
        IsZero ((L r J).obj ((S s (insert i I)).obj X)))
    (l : List ι) (hl : l.Nodup) {r : ℕ} (hr : r ≤ l.length) {J : Finset ι} (hIJ : I ⊆ J)
    (hJ : ∀ i ∈ l, i ∈ J ∧ i ∉ I) {X : C} (hX : U X) (hXJ : IsZero ((L r J).obj X)) :
    IsZero (l.foldl (fun Y i => (S s (insert i I)).obj Y) X) := by
  induction l generalizing r J X with
  | nil =>
    obtain rfl : r = 0 := by simpa using hr
    exact hzero J X hX hXJ
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨hiJ, hiI⟩ := hJ i List.mem_cons_self
    have hX' : IsZero ((L r J).obj ((S s (insert i I)).obj X)) :=
      ((S s (insert i I)).map_isZero hXJ).of_iso (hLS _ _ _ _ _).some
    cases r with
    | zero =>
      exact ih hl (Nat.zero_le _) hIJ (fun j hj => hJ j (List.mem_cons_of_mem _ hj)) (hU i X hX) hX'
    | succ r =>
      refine ih hl (Nat.le_of_succ_le_succ hr) (J := J.erase i)
        (Finset.subset_erase.2 ⟨hIJ, hiI⟩) (fun j hj => ?_) (hU i X hX)
        (hsection r _ i (Finset.subset_erase.2 ⟨hIJ, hiI⟩) (Finset.notMem_erase i J) X hX
          (by rwa [Finset.insert_erase hiJ]))
      obtain ⟨h₁, h₂⟩ := hJ j (List.mem_cons_of_mem _ hj)
      exact ⟨Finset.mem_erase.2 ⟨fun h => hi (h ▸ hj), h₁⟩, h₂⟩

variable [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [Fintype ι]

/-- **Objects with bounds on symmetric and exterior powers.**  Let the exact functors `S n I` and
`L n I` preserve countable coproducts and commute, and let `U` be a triangulated property closed
under countable coproducts and the `S n I`.  Suppose for `X` with `U` and `S (s + 1) I X = 0`, and
for a coordinate `i` outside `I`, that `S s (I + i)` makes some map `S s (I + i) X ⟶ X` an
epimorphism, and that on `S s (I + i) X` a vanishing `L (r + 1) (J + i)` forces `L r J` to vanish.
Then a triangulated property of the objects with `U` killed by some `S 1 I` holds for those killed
by `S (s + 1) I` and by `L (r + 1)` of all coordinates, if `r + s` is at most the number of
coordinates outside `I`. -/
theorem prop_of_powers [∀ n I, (S n I).CommShift ℤ] [∀ n I, (S n I).IsTriangulated]
    [∀ n I, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (S n I)]
    [∀ n I, (L n I).CommShift ℤ] [∀ n I, (L n I).IsTriangulated]
    [∀ n I, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (L n I)]
    (hSS : ∀ m I n J X, Nonempty ((S m I).obj ((S n J).obj X) ≅ (S n J).obj ((S m I).obj X)))
    (hLS : ∀ m I n J X, Nonempty ((L m I).obj ((S n J).obj X) ≅ (S n J).obj ((L m I).obj X)))
    [U.IsTriangulated] [U.IsClosedUnderIsomorphisms]
    [U.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hU : ∀ n I X, U X → U ((S n I).obj X))
    (hzero : ∀ J X, U X → IsZero ((L 0 J).obj X) → IsZero X)
    (hepi : ∀ s I i, i ∉ I → ∀ X, U X → IsZero ((S (s + 1) I).obj X) →
      ∃ c : (S s (insert i I)).obj X ⟶ X, Epi ((S s (insert i I)).map c))
    (hsection : ∀ r s I J i, I ⊆ J → i ∉ J → ∀ X, U X → IsZero ((S (s + 1) I).obj X) →
      IsZero ((L (r + 1) (insert i J)).obj ((S s (insert i I)).obj X)) →
        IsZero ((L r J).obj ((S s (insert i I)).obj X)))
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : ∀ I X, U X → IsZero ((S 1 I).obj X) → P X) {r s : ℕ} {I : Finset ι}
    (h : r + s + I.card ≤ Fintype.card ι) {X : C} (hX : U X) (hXI : IsZero ((S (s + 1) I).obj X))
    (hXr : IsZero ((L (r + 1) Finset.univ).obj X)) : P X := by
  induction s generalizing I X with
  | zero => exact hP I X hX hXI
  | succ s ih =>
    let K (F : C ⥤ C) : ObjectProperty C := killedBy (fun _ : Unit => F) [()]
    let Q : ObjectProperty C := K (S (s + 2) I) ⊓ K (L (r + 1) Finset.univ) ⊓ U
    have hQ : Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ)) := ⟨fun Y ⟨p⟩ =>
      ⟨⟨(K _).prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).1.1,
        (K _).prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).1.2⟩,
        U.prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).2⟩⟩
    have hK (i : ι) (Y : C) (hY : Q Y) : Q ((S (s + 1) (insert i I)).obj Y) :=
      ⟨⟨((S _ _).map_isZero hY.1.1).of_iso (hSS _ _ _ _ _).some,
        ((S _ _).map_isZero hY.1.2).of_iso (hLS _ _ _ _ _).some⟩, hU _ _ _ hY.2⟩
    let l := (Finset.univ \ I).toList
    have hl : ∀ i ∈ l, i ∉ I := fun i hi => (Finset.mem_sdiff.1 (Finset.mem_toList.1 hi)).2
    have hQX : Q X := ⟨⟨hXI, hXr⟩, hX⟩
    refine prop_of_killedBy (V := fun _ : {i // i ∉ I} => 𝟭 C)
      (W := fun i => S (s + 1) (insert i.1 I)) (fun i j => hSS _ _ _ _) (fun _ _ _ => ⟨Iso.refl _⟩)
      P Q (fun i Y hY => ⟨hK i Y hY, hepi _ _ _ i.2 Y hY.2 hY.1.1⟩) (l.attachWith _ hl)
      (fun i _ Y hY hi => ih ?_ hY.2 hi hY.1.2) X ⟨?_, hQX⟩
    · rw [Finset.card_insert_of_notMem i.2]
      omega
    · have hzl := isZero_foldl_of_exteriorPower (r := r + 1) hLS hK (fun J Y hY => hzero J Y hY.2)
        (fun r J i hIJ hi Y hY => hsection r _ I J i hIJ hi Y hY.2 hY.1.1) l
        (Finset.nodup_toList _) ?_ (Finset.subset_univ I)
        (fun i hi => ⟨Finset.mem_univ i, hl i hi⟩) hQX hXr
      · rw [← List.attachWith_map_subtype_val hl, List.foldl_map] at hzl
        exact hzl
      · rw [Finset.length_toList, Finset.card_sdiff_of_subset (Finset.subset_univ I),
          Finset.card_univ]
        omega

end SatakeTheory.CoarseFunctor
