import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SectionCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SeriesRows

/-!
# Coefficients of sections over a chart as fractions

Over the complement of the zeros of functions, multiplication by the functions is invertible.  So
a section over the complement is a fraction.  Its coefficients at a point are those of the
numerator, multiplied by an invertible power series in every variable.

## Main results

* `SatakeTheory.CoarseFunctor.rowMap_tupleRow_seriesRow`: multiplication by power series on
  coefficients in several variables.
* `SatakeTheory.CoarseFunctor.injective_and_range_of_operators`: the coefficients of the sections.
-/

open CategoryTheory PowerSeries

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Multiplication by a power series in every variable.** -/
theorem rowMap_tupleRow_seriesRow {R I ι M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] (u : ι → R⟦X⟧) (f : (ι → I × ℕ) → M) (q : ι → I × ℕ) :
    rowMap M (tupleRow fun i => seriesRow (u i)) f q =
      ∑ p ∈ Fintype.piFinset fun i => Finset.range ((q i).2 + 1),
        (∏ i, coeff ((q i).2 - p i) (u i)) • f fun i => ((q i).1, p i) := by
  classical
  have h : tupleRow (fun i => seriesRow (u i)) q =
      ∑ p ∈ Fintype.piFinset fun i => Finset.range ((q i).2 + 1),
        Finsupp.single (fun i => ((q i).1, p i)) (∏ i, coeff ((q i).2 - p i) (u i)) := by
    ext q'
    have h i : seriesRow (u i) (q i) (q' i) = ∑ p ∈ Finset.range ((q i).2 + 1),
        Finsupp.single ((q i).1, p) (coeff ((q i).2 - p) (u i)) (q' i) := by
      rw [seriesRow, ← Finset.Nat.sum_antidiagonal_swap, Finsupp.finsetSum_apply]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun m n => Finsupp.single ((q i).1, m) (coeff n (u i)) (q' i)) _
    rw [Finsupp.finsetSum_apply]
    refine (Finset.prod_congr rfl fun i _ => h i).trans ?_
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (fun i => ((q i).1, p i)) = q'
    · subst hp
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
      rw [Finsupp.single_eq_of_ne (Ne.symm hp)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Finsupp.single_eq_of_ne (Ne.symm hi))
  show Finsupp.linearCombination R f _ = _
  rw [h]
  simp

variable {k R ι : Type*} [Field k] [CommRing R] [Algebra k R] [Fintype ι] [DecidableEq ι] {d : ℕ}
  {T S D : Type*} [Category* T] [Category* S] [Category* D] [Preadditive T] [Preadditive S]
  [Preadditive D] [Linear k D]

/-- **Sections over a chart as fractions**: let the restriction `F` invert the maps `σ j`, and let
every section `v` of `A` over the chart have a multiple by some `σ j` that extends.  If the
coefficients of the maps `C j ⟶ A` are the products of given families, then the coefficients of the
sections determine them, and are the products of the unions of these families, multiplied by the
power series `u j i`. -/
theorem injective_and_range_of_operators {F : T ⥤ S} {G : S ⥤ D} {H : T ⥤ D} (φ : F ⋙ G ≅ H)
    [F.Additive] [G.Additive] {P A : T} {C : ℕ → T} {σ : ∀ j, C j ⟶ P}
    (hσ : ∀ j, IsIso (F.map (σ j)))
    (hA : ∀ v : F.obj P ⟶ F.obj A, ∃ (j : ℕ) (f : C j ⟶ A), F.map (σ j) ≫ v = F.map f)
    {O Q : D} {c₀ : (ι → ℕ) → (O ⟶ H.obj P)} {c : ∀ j, (ι → ℕ) → (O ⟶ H.obj (C j))}
    {u : ℕ → ι → k⟦X⟧ˣ} (hc : ∀ j q, c j q ≫ H.map (σ j) =
      ∑ p ∈ Fintype.piFinset fun i => Finset.range (q i + 1),
        (∏ i, coeff (q i - p i) ((u j i)⁻¹ : k⟦X⟧ˣ).1) • c₀ p)
    (r : (ι → Fin d) → (H.obj A ⟶ Q)) {M : Type*} [AddCommGroup M] [Module R M] (t : M ≃+ (O ⟶ Q))
    (ht : ∀ (a : k) m, t (algebraMap k R a • m) = a • t m)
    {E : ℕ → ι → Submodule R (Fin d × ℕ → R)}
    (hinj : ∀ j, Function.Injective fun (f : C j ⟶ A) (p : ι → Fin d × ℕ) =>
      c j (fun i => (p i).2) ≫ H.map f ≫ r fun i => (p i).1)
    (hrange : ∀ j, (Set.range fun (f : C j ⟶ A) (p : ι → Fin d × ℕ) =>
      c j (fun i => (p i).2) ≫ H.map f ≫ r fun i => (p i).1) =
        (t ∘ ·) '' (tupleSpan M (E j) : Set _))
    (hE : Monotone fun j i => (E j i).map (rowMap R (seriesRow (map (algebraMap k R) (u j i))))) :
    (Function.Injective fun (v : F.obj P ⟶ F.obj A) (p : ι → Fin d × ℕ) =>
      c₀ (fun i => (p i).2) ≫ fibreMapOn φ v ≫ r fun i => (p i).1) ∧
    (Set.range fun (v : F.obj P ⟶ F.obj A) (p : ι → Fin d × ℕ) =>
      c₀ (fun i => (p i).2) ≫ fibreMapOn φ v ≫ r fun i => (p i).1) = (t ∘ ·) ''
        (tupleSpan M (fun i => ⨆ j, (E j i).map
          (rowMap R (seriesRow (map (algebraMap k R) (u j i))))) : Set _) := by
  -- the coefficients of the sections and of the stages
  let x : (F.obj P ⟶ F.obj A) →+ (ι → Fin d × ℕ) → M := AddMonoidHom.mk' (fun v p =>
    t.symm (c₀ (fun i => (p i).2) ≫ fibreMapOn φ v ≫ r fun i => (p i).1)) fun v w => by
      funext p
      simp [fibreMapOn]
  let l j : (C j ⟶ A) →+ (F.obj P ⟶ F.obj A) := AddMonoidHom.mk' (fun f => inv (F.map (σ j)) ≫
    F.map f) fun f g => by simp
  let y j (f : C j ⟶ A) (p : ι → Fin d × ℕ) : M :=
    t.symm (c j (fun i => (p i).2) ≫ H.map f ≫ r fun i => (p i).1)
  have hl v : ∃ j f, l j f = v := by
    obtain ⟨j, f, h⟩ := hA v
    exact ⟨j, f, (IsIso.inv_comp_eq _).2 h.symm⟩
  have hx j (f : C j ⟶ A) : y j f = rowMap M (tupleRow fun i => seriesRow
      (map (algebraMap k R) ((u j i)⁻¹ : k⟦X⟧ˣ).1)) (x (l j f)) := by
    funext q
    rw [rowMap_tupleRow_seriesRow]
    have h : H.map f = H.map (σ j) ≫ fibreMapOn φ (l j f) := by
      rw [← NatIso.naturality_1 φ f, ← NatIso.naturality_1 φ (σ j)]
      simp [fibreMapOn, l]
    refine t.symm_apply_eq.2 ?_
    rw [h, Category.assoc, reassoc_of% hc, map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [coeff_map, ← map_prod, ht]
    simp [x]
  have hu j i : map (algebraMap k R) ((u j i)⁻¹ : k⟦X⟧ˣ).1 * map (algebraMap k R) (u j i) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have ht' : Function.Injective fun f : (ι → Fin d × ℕ) → M => t ∘ f := t.injective.comp_left
  obtain ⟨h, h'⟩ := injective_and_range_of_stages (x := x) hl (c := y)
    (fun j => (t.symm.injective.comp_left (α := ι → Fin d × ℕ)).comp (hinj j))
    (fun j => ht'.image_injective <| by
      rw [← hrange, ← Set.range_comp]
      exact congrArg Set.range (funext fun f => funext fun p => t.apply_symm_apply _))
    (fun j i => linearCombination_seriesRow_seriesRow (hu j i)) (fun j f => by
      rw [hx, rowMap_tupleRow_rowMap fun i => linearCombination_seriesRow_seriesRow
        ((mul_comm _ _).trans (hu j i))]) hE
  have hx' : (fun v p => c₀ (fun i => (p i).2) ≫ fibreMapOn φ v ≫ r fun i => (p i).1) =
      (t ∘ ·) ∘ x := funext fun v => funext fun p => (t.apply_symm_apply _).symm
  rw [hx', Set.range_comp, h']
  exact ⟨ht'.comp h, rfl⟩

end SatakeTheory.CoarseFunctor

end
