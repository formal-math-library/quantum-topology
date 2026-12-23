import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TupleSpan

/-!
# Crystals with given coefficients of sections over charts

Let the sections of crystals over a chart be the maps from one crystal `P`, like the crystal of
differential operators, so that vectors in the fibre of `P` at a point give coefficients of the
sections.  On a power of a curve the coefficients of the sections of interest are spanned by
products of families over a ring that acts on their values.  Two crystals in degree zero with the
same coefficients are isomorphic.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasChartValues`: the coefficients of the sections over a chart.
* `SatakeTheory.CoarseFunctor.productValues`: the coefficients spanned by products.

## Main results

* `SatakeTheory.CoarseFunctor.HasChartValues.comp`: linear maps of the values.
* `SatakeTheory.CoarseFunctor.exists_iso_of_chartValues`: crystals with the same coefficients.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat Triangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Families spanned by products, after a surjective linear map. -/
theorem map_compLeft_tupleSpan {R P M M' ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Fintype ι] {g : M →ₗ[R] M'} (hg : Function.Surjective g)
    (E : ι → Submodule R (P → R)) : (tupleSpan M E).map (g.compLeft (ι → P)) = tupleSpan M' E := by
  rw [tupleSpan, Submodule.map_span]
  refine congrArg _ (Set.ext fun f => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨e, he, m, rfl⟩, rfl⟩
    exact ⟨e, he, g m, funext fun p => map_smul g _ m⟩
  · rintro ⟨e, he, m, rfl⟩
    obtain ⟨m, rfl⟩ := hg m
    exact ⟨_, ⟨e, he, m, rfl⟩, funext fun p => map_smul g _ m⟩

variable {k : Type u} [Field k] [CharZero k]

section Values

variable {Z W : Prestack k} {w : W ⟶ Z} {z : point k ⟶ Z} {y : point k ⟶ W} (hy : y ≫ w = z)
  {P A : StableHomotopy (isStableCategory_qcoh Z)}
  {Q : StableHomotopy (isStableCategory_qcoh (point k))} {κ ν : Type*}
  (c : κ → (unitObject (point k) ⟶ (hoPull z).obj P)) (r : ν → ((hoPull z).obj A ⟶ Q))

/-- The coefficients at a point of a section of `A` over a chart, as a map from `P`. -/
def chartValues (v : (hoPull w).obj P ⟶ (hoPull w).obj A) (p : κ × ν) : unitObject (point k) ⟶ Q :=
  c p.1 ≫ fibreMapOn (hoPullComp hy) v ≫ r p.2

/-- The sections over a chart are determined by their coefficients, which are the families in
`E`. -/
def HasChartValues (E : Set (κ × ν → (unitObject (point k) ⟶ Q))) : Prop :=
  Function.Injective (chartValues hy c r) ∧ Set.range (chartValues hy c r) = E

end Values

section Products

variable {R : Type*} [CommRing R] {Q Q' : StableHomotopy (isStableCategory_qcoh (point k))}
  {ι : Type} [Fintype ι] {d : ℕ}

/-- The families of coefficients spanned by products of families over a ring `R` that acts on the
values. -/
def productValues (α : R →+* End Q) (E : ι → Submodule R (Fin d × ℕ → R)) :
    Set ((ι → ℕ) × (ι → Fin d) → (unitObject (point k) ⟶ Q)) :=
  letI := Module.compHom (unitObject (point k) ⟶ Q) α
  {e | (fun p : ι → Fin d × ℕ => e (Prod.snd ∘ p, Prod.fst ∘ p)) ∈
    tupleSpan (unitObject (point k) ⟶ Q) E}

variable {α : R →+* End Q} {α' : R →+* End Q'} {g : Q ⟶ Q'} (hg : ∀ r, α r ≫ g = g ≫ α' r)
  (hg' : Function.Bijective fun f : unitObject (point k) ⟶ Q => f ≫ g)

include hg hg'

theorem comp_mem_productValues_iff {E : ι → Submodule R (Fin d × ℕ → R)}
    {e : (ι → ℕ) × (ι → Fin d) → (unitObject (point k) ⟶ Q)} :
    (fun p => e p ≫ g) ∈ productValues α' E ↔ e ∈ productValues α E := by
  let _ := Module.compHom (unitObject (point k) ⟶ Q) α
  let _ := Module.compHom (unitObject (point k) ⟶ Q') α'
  let G : (unitObject (point k) ⟶ Q) →ₗ[R] (unitObject (point k) ⟶ Q') :=
    { toFun f := f ≫ g
      map_add' f f' := Preadditive.add_comp _ _ _ f f' g
      map_smul' r f := (Category.assoc f (α r) g).trans ((congrArg (f ≫ ·) (hg r)).trans
        (Category.assoc f g (α' r)).symm) }
  have h := map_compLeft_tupleSpan (g := G) hg'.2 E
  change G.compLeft _ _ ∈ tupleSpan _ E ↔ _ ∈ tupleSpan _ E
  rw [← h]
  refine ⟨fun ⟨f, hf, hfe⟩ => ?_, fun he => ⟨_, he, rfl⟩⟩
  rwa [funext fun p => hg'.1 (congrFun hfe p)] at hf

variable {Z W : Prestack k} {w : W ⟶ Z} {z : point k ⟶ Z} {y : point k ⟶ W} {hy : y ≫ w = z}
  {P A : StableHomotopy (isStableCategory_qcoh Z)}
  {c : (ι → ℕ) → (unitObject (point k) ⟶ (hoPull z).obj P)}

/-- **Coefficients after a linear map of the values.** -/
theorem HasChartValues.comp {r : (ι → Fin d) → ((hoPull z).obj A ⟶ Q)}
    {E : ι → Submodule R (Fin d × ℕ → R)} (h : HasChartValues hy c r (productValues α E)) :
    HasChartValues hy c (fun v => r v ≫ g) (productValues α' E) := by
  have key (v) : chartValues hy c (fun v => r v ≫ g) v = fun p => chartValues hy c r v p ≫ g :=
    funext fun p => by simp only [chartValues, Category.assoc]
  refine ⟨fun v v' hv => h.1 (funext fun p => hg'.1 ?_), Set.ext fun e => ⟨?_, fun he => ?_⟩⟩
  · rw [key, key] at hv
    exact congrFun hv p
  · rintro ⟨v, rfl⟩
    rw [key, comp_mem_productValues_iff hg hg', ← h.2]
    exact ⟨v, rfl⟩
  · choose f hf using fun p => hg'.2 (e p)
    obtain rfl : (fun p => f p ≫ g) = e := funext hf
    rw [comp_mem_productValues_iff hg hg', ← h.2] at he
    obtain ⟨v, rfl⟩ := he
    exact ⟨v, key v⟩

end Products

section Comparison

variable {Z : Prestack k} {t : TStructure (StableHomotopy (isStableCategory_qcoh Z))} {J : Type*}
  {W U : J → Prestack k} {w : ∀ j, W j ⟶ Z} {d : ∀ j, U j ⟶ W j}

/-- **Crystals with the same coefficients of sections over charts**: one in degree zero is the
truncation of the other. -/
theorem exists_iso_of_chartValues (ht : ReadsDegrees t fun j => chartSections (d j ≫ w j))
    (hw : ∀ j, ∃ (R : _ ⥤ _) (_ : hoPull (w j) ⊣ R), R.Full ∧ R.Faithful)
    {z : point k ⟶ Z} [(hoPull z).IsLeftAdjoint] {y : ∀ j, point k ⟶ W j}
    {hy : ∀ j, y j ≫ w j = z} {P : StableHomotopy (isStableCategory_qcoh Z)}
    (a : ∀ j, unitObject (U j) ⟶ (hoPull (d j)).obj ((hoPull (w j)).obj P))
    (ha : ∀ j K, Function.Bijective fun v : (hoPull (w j)).obj P ⟶ K => a j ≫ (hoPull (d j)).map v)
    {κ : Type*} {c : κ → (unitObject (point k) ⟶ (hoPull z).obj P)}
    (hc : ∀ Q (g g' : (hoPull z).obj P ⟶ Q), (∀ i, c i ≫ g = c i ≫ g') → g = g')
    {ν : Type} [Finite ν] {Q : StableHomotopy (isStableCategory_qcoh (point k))}
    (hQ : ∀ m < (0 : ℤ), ∀ f : unitObject (point k) ⟶ Q⟦m⟧, f = 0)
    {A B : StableHomotopy (isStableCategory_qcoh Z)} (hA : t.IsLE A 0) (hA' : t.IsGE A 0)
    {r : ν → ((hoPull z).obj A ⟶ Q)} {r' : ν → ((hoPull z).obj B ⟶ Q)}
    {E : J → Set (κ × ν → (unitObject (point k) ⟶ Q))}
    (hr : ∀ j, HasChartValues (hy j) c r (E j)) (hr' : ∀ j, HasChartValues (hy j) c r' (E j)) :
    ∃ q : ν → ((hoPull z).obj ((t.truncGE 0).obj ((t.truncLE 0).obj B)) ⟶ Q),
      (∀ i, (hoPull z).map ((t.truncGEπ 0).app _) ≫ q i =
        (hoPull z).map ((t.truncLEι 0).app B) ≫ r' i) ∧
      ∃ f : A ≅ (t.truncGE 0).obj ((t.truncLE 0).obj B), ∀ i, (hoPull z).map f.hom ≫ q i = r i := by
  obtain ⟨q, hq, f, hf, -⟩ := exists_iso_of_chartCoefficients ht hw hy a ha hc hQ hA hA' r r'
    (fun j => (hr j).1) (fun j => (hr' j).1) fun j => (hr j).2.trans (hr' j).2.symm
  exact ⟨q, hq, f, hf⟩

end Comparison

end SatakeTheory.CoarseFunctor

end
