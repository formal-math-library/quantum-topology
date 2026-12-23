import Canon.Lemmas.CategoryTheory.Triangulated.CompactBoundedBelow
import Canon.Lemmas.SatakeTheory.MainEquivalence.CohomologyValues
import Mathlib.Data.Int.LeastGreatest

/-!
# Exact functors that kill a complex

Let `Q ν` be bounded complexes in degrees at least zero, with weights `ν`, such that the higher
cohomology of `Q ν` is a finite sum of modules `H⁰ (Q μ)` of smaller weights.  Let `R ≠ 0` be a
bounded complex whose cohomology consists of such sums.  Then there is a weight `ν` such that for
every exact functor `F` with `F R = 0` and every common bound `b` for the `F (Q μ)` the value
`F (Q ν)` is in degrees at least `b + 1`: the lowest cohomology of `R` is sent to degrees at least
`b + 2`.

If functors `V j` that act in turn have values of this kind, every bound for all `V j T` can be
raised.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsLowestSum`
* `SatakeTheory.MainEquivalence.exists_ge_succ`
* `SatakeTheory.MainEquivalence.ge_of_isKilled`
-/

universe w v u

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {B : Type*}
  [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {t : TStructure B}

/-- The value of an additive functor at a finite sum is in degrees at least `b` if the values at the
summands are so. -/
theorem ge_obj_biproduct {E : Type*} [Category* E] [Preadditive E] (G : E ⥤ B) [G.Additive] {b : ℤ}
    {J : Type} [Finite J] (Y : J → E) [HasBiproduct Y] (h : ∀ j, t.ge b (G.obj (Y j))) :
    t.ge b (G.obj (⨁ Y)) := by
  have := Fintype.ofFinite J
  refine ((t.isGE_iff_orthogonal (b - 1) b (by lia) _).2 fun Z f hZ => ?_).ge
  have h0 (j : J) : f ≫ G.map (biproduct.π Y j) = 0 :=
    have : t.IsGE (G.obj (Y j)) b := ⟨h j⟩
    t.zero _ (b - 1) b (by lia)
  rw [← Category.comp_id f, ← G.map_id, ← biproduct.total (f := Y), G.map_sum,
    Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [G.map_comp, reassoc_of% h0 j, zero_comp]

variable {I : Type*} (Q : I → DerivedCategory A)

/-- The finite sums of the modules `H⁰ (Q μ)` with `μ` in `S`. -/
def IsLowestSum (S : Set I) : ObjectProperty A := fun X =>
  ∃ (n : ℕ) (μ : Fin n → I), (∀ j, μ j ∈ S) ∧
    Nonempty (X ≅ ⨁ fun j => (homologyFunctor A 0).obj (Q (μ j)))

variable {Q} {F : DerivedCategory A ⥤ B} [F.CommShift ℤ] [F.IsTriangulated] {b : ℤ}

theorem IsLowestSum.ge {S : Set I} {X : A} (hX : IsLowestSum Q S X)
    (h : ∀ μ ∈ S, t.ge b (F.obj ((singleFunctor A 0).obj ((homologyFunctor A 0).obj (Q μ)))))
    {n c : ℤ} (hc : c ≤ b + n) : t.ge c (F.obj ((singleFunctor A n).obj X)) := by
  obtain ⟨m, μ, hμ, ⟨e⟩⟩ := hX
  refine t.ge_antitone hc _ ((ge_obj_single_iff X n).2 ((t.ge b).prop_of_iso
    (F.mapIso ((singleFunctor A 0).mapIso e.symm)) ?_))
  exact ge_obj_biproduct (singleFunctor A 0 ⋙ F) _ fun j => h _ (hμ j)

variable {r : I → I → Prop} (hr : WellFounded r) [∀ ν, (Q ν).IsGE 0]
  (hd : ∀ ν, TStructure.t.minus (Q ν))
  (hQ : ∀ ν n, 0 < n → IsLowestSum Q {μ | r μ ν} ((homologyFunctor A n).obj (Q ν)))

include hr hd hQ

/-- **From the complexes to their lowest cohomology.** -/
theorem ge_lowest_of_forall (h : ∀ ν, t.ge b (F.obj (Q ν))) (ν : I) :
    t.ge b (F.obj ((singleFunctor A 0).obj ((homologyFunctor A 0).obj (Q ν)))) :=
  hr.induction (C := fun ν => t.ge b (F.obj ((singleFunctor A 0).obj
    ((homologyFunctor A 0).obj (Q ν))))) ν fun ν ih => by
    obtain ⟨m, hm : (Q ν).IsLE m⟩ := hd ν
    exact ge_lowest (m := m) (h ν) fun n hn => (hQ ν n hn).ge ih (by lia)

variable {R : DerivedCategory A} (hR0 : ¬ IsZero R) (hRb : TStructure.t.bounded R)
  (hR : ∀ n, IsLowestSum Q Set.univ ((homologyFunctor A n).obj R))

include hR0 hRb hR

/-- **The functors that kill a complex are in higher degrees at one of the `Q ν`**, with one weight
for all functors. -/
theorem exists_ge_succ : ∃ ν, ∀ (F : DerivedCategory A ⥤ B) [F.CommShift ℤ] [F.IsTriangulated],
    IsZero (F.obj R) → ∀ b, (∀ μ, t.ge b (F.obj (Q μ))) → t.ge (b + 1) (F.obj (Q ν)) := by
  obtain ⟨⟨i, hi : R.IsGE i⟩, m, hm : R.IsLE m⟩ := hRb
  obtain ⟨n, hn, hn'⟩ := Int.exists_least_of_bdd
    (P := fun n => ¬ IsZero ((homologyFunctor A n).obj R))
    ⟨i, fun n h => not_lt.1 fun h' => h (isZero_of_isGE R i n h')⟩ (by
      by_contra! h
      have : R.IsLE (i - 1) := (isLE_iff R (i - 1)).2 fun j _ => h j
      exact hR0 (TStructure.t.isZero R (i - 1) i))
  have : R.IsGE n := (isGE_iff R n).2 fun j hj => by_contra fun h => hj.not_ge (hn' j h)
  obtain ⟨l, μ, -, ⟨e⟩⟩ := hR n
  obtain ⟨j⟩ : Nonempty (Fin l) := by
    by_contra! h
    exact hn (((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ isEmptyElim)).of_iso e)
  refine ⟨μ j, fun F _ _ hF b h => ?_⟩
  have hM := ge_lowest_of_forall (F := F) hr hd hQ h
  have hn : t.IsGE ((singleFunctor A n ⋙ F).obj ((homologyFunctor A n).obj R)) (b + 2 + n) :=
    ⟨ge_lowest (m := m) (t.isGE_of_isZero hF _).ge fun n' hn' => (hR n').ge (fun μ _ => hM μ)
      (by lia)⟩
  have hj : t.ge (b + 2) (F.obj ((singleFunctor A 0).obj ((homologyFunctor A 0).obj (Q (μ j))))) :=
    (ge_obj_single_iff _ n).1 (CompactThick.isGE_of_retract t
      (((⟨biproduct.ι _ j, biproduct.π _ j, biproduct.ι_π_self _ j⟩ : Retract _ _).trans
        (Retract.ofIso e.symm)).map (singleFunctor A n ⋙ F)) (b + 2 + n)).ge
  obtain ⟨m', hm' : (Q (μ j)).IsLE m'⟩ := hd (μ j)
  refine ge_obj_of_homology (i := 0) (m := m') fun n' => ?_
  obtain hn' | rfl | hn' := lt_trichotomy n' 0
  · exact (t.isGE_of_isZero (F.map_isZero ((singleFunctor A n').map_isZero
      (isZero_of_isGE _ 0 n' hn'))) _).ge
  · exact t.ge_antitone (by lia) _ hj
  · exact (hQ (μ j) n' hn').ge (fun μ _ => hM μ) (by lia)

/-- **Bounds can be raised.**  Let `V` be functors that act in turn such that for each weight `ν`
every value is a summand of a value of `V (O ν)`.  For `T` in a class that they keep, let the values
of the `V (O ν)` at `T`, seen through `v`, be in the same degrees, up to one shift, as those of an
exact functor at the `Q ν` that kills `R`.  If all values at `T` are in degrees at least `b`, they
are in degrees at least `b'`, for all `b'`. -/
theorem ge_of_isKilled {C J : Type*} [Category* C] {V : J → C ⥤ C} {O : I → J} {v : C ⥤ B}
    {K : ObjectProperty C} (hK : ∀ j T, K T → K ((V j).obj T))
    (hV : ∀ j j' T, ∃ j'', Nonempty ((V j').obj ((V j).obj T) ≅ (V j'').obj T))
    (hO : ∀ ν j T, ∃ j', Nonempty (Retract ((V j).obj T) ((V (O ν)).obj ((V j').obj T))))
    (hv : ∀ T, K T → ∃ (F : DerivedCategory A ⥤ B) (_ : F.CommShift ℤ) (_ : F.IsTriangulated)
      (n : ℤ), IsZero (F.obj R) ∧
        ∀ ν b, t.ge b (F.obj (Q ν)) ↔ t.ge (b + n) (v.obj ((V (O ν)).obj T))) {T : C} (hT : K T)
    (h : ∀ j, t.ge b (v.obj ((V j).obj T))) (b' : ℤ) (j : J) :
    t.ge b' (v.obj ((V j).obj T)) := by
  obtain ⟨ν, hν⟩ := exists_ge_succ (B := B) (t := t) hr hd hQ hR0 hRb hR
  have key (c : ℤ) (h : ∀ j, t.ge c (v.obj ((V j).obj T))) (j : J) :
      t.ge (c + 1) (v.obj ((V j).obj T)) := by
    obtain ⟨j', ⟨e⟩⟩ := hO ν j T
    obtain ⟨F, _, _, n, hF, hv⟩ := hv _ (hK j' T hT)
    have : t.IsGE (v.obj ((V (O ν)).obj ((V j').obj T))) (c + 1) := ⟨by
      have := (hv ν (c - n + 1)).1 (hν F hF (c - n) fun μ => (hv μ _).2 ?_)
      · rwa [show c - n + 1 + n = c + 1 by lia] at this
      · obtain ⟨j'', ⟨a⟩⟩ := hV j' (O μ) T
        rw [sub_add_cancel]
        exact (t.ge c).prop_of_iso (v.mapIso a.symm) (h j'')⟩
    exact (CompactThick.isGE_of_retract t (e.map v) (c + 1)).ge
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b' ≤ b + n := ⟨(b' - b).toNat, by lia⟩
  have (n : ℕ) (j : J) : t.ge (b + n) (v.obj ((V j).obj T)) := by
    induction n generalizing j with
    | zero => simpa using h j
    | succ n ih => simpa [add_assoc] using key _ ih j
  exact t.ge_antitone hn _ (this n j)

end SatakeTheory.MainEquivalence
