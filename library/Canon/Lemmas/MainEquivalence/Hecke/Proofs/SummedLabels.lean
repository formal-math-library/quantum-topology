import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColourMaps
import Canon.Lemmas.MainEquivalence.Reducible.SummedTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# The colours of words in sums of labels

Let the labels of a word be sums.  The values of the word are the sum of those of the words in the
summands, and this sum is compatible with the arrow to the value of the product of all labels.

## Main definitions

* `MainEquivalence.LabelWord.labelValues`: the map of values of a map of labels.
* `MainEquivalence.LabelWord.valuesBicone`: the values of a word in sums of labels.

## Main results

* `MainEquivalence.LabelWord.total_valuesBicone`: they are a sum.
* `MainEquivalence.LabelWord.map_labelValues_comp_pullTotal`: the product of all labels.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal Limits

open DerivedGeometry.Prestack (toPoint point)

namespace SatakeTheory.SheafColours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {S : Type*} [Category* S]
  {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {Q Q' : NewLabels.{w} 0} {s : Q ⟶ Q'}
  {φ : Y.obj (op Q') ⟶ Y.obj (op Q)} (hφ : Y.map s.op = φ)

/-- Arrows of colours are natural. -/
theorem map_comp_arrow {A B : 𝒜 (Y.obj (op Q))} {A' B' : 𝒜 (Y.obj (op Q'))} {g : A ⟶ B}
    {f : (F.map φ).obj A ⟶ A'} {f' : (F.map φ).obj B ⟶ B'} {h : A' ⟶ B'}
    (w : (F.map φ).map g ≫ f' = f ≫ h) :
    (K.colour Q).map g ≫ K.arrow s hφ f' = K.arrow s hφ f ≫ (K.colour Q').map h := by
  subst hφ
  have h₁ := (K.restrict s).naturality g
  change (K.colour Q).map g ≫ (K.restrict s).app B ≫ (K.colour Q').map f' =
    ((K.restrict s).app A ≫ (K.colour Q').map f) ≫ (K.colour Q').map h
  rw [reassoc_of% h₁, Category.assoc, ← (K.colour Q').map_comp f h, ← w, (K.colour Q').map_comp]

end SatakeTheory.SheafColours

namespace MainEquivalence.LabelWord

attribute [local instance] additiveColours

private theorem comp_inv_comp {𝒞 : Type*} [Category* 𝒞] {a a' b b' c c' : 𝒞} {p : b ⟶ a} [IsIso p]
    {p' : b' ⟶ a'} [IsIso p'] {m : b' ⟶ b} {n : a' ⟶ a} (h : m ≫ p = p' ≫ n) {t : b ⟶ c}
    {t' : b' ⟶ c'} {f : c' ⟶ c} (h' : m ≫ t = t' ≫ f) : n ≫ inv p ≫ t = (inv p' ≫ t') ≫ f := by
  rw [← cancel_epi p', ← reassoc_of% h, IsIso.hom_inv_id_assoc, h', Category.assoc,
    IsIso.hom_inv_id_assoc]

private theorem map_comp_tensor {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* 𝒞]
    [MonoidalCategory 𝒞] (F : 𝒜 ⥤ 𝒞) [F.OplaxMonoidal] {a b c : 𝒜} {a' b' c' : 𝒞} {g : a ⟶ b}
    {f : F.obj a ⟶ a'} {f' : F.obj b ⟶ b'} {h : a' ⟶ b'} (w : F.map g ≫ f' = f ≫ h)
    (e : F.obj c ⟶ c') : F.map (g ▷ c) ≫ δ F b c ≫ (f' ⊗ₘ e) = (δ F a c ≫ (f ⊗ₘ e)) ≫ h ▷ c' := by
  rw [← δ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, w, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] {B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Braided]
  {Y Y' : Prestack k}

/-- Maps from pullbacks of sheaves are natural, with a factor from the point. -/
theorem map_whiskerRight_comp_mapWithFactor (E : sheafColours (point k)) {g : Y ⟶ Y'}
    {A A' : sheafColours Y'} {C C' : sheafColours Y} {a : A ⟶ A'} {f : (colourPullback g).obj A ⟶ C}
    {f' : (colourPullback g).obj A' ⟶ C'} {h : C ⟶ C'}
    (w : (colourPullback g).map a ≫ f' = f ≫ h) :
    (colourPullback g).map (a ▷ (colourPullback (toPoint Y')).obj E) ≫ mapWithFactor E f' =
      mapWithFactor E f ≫ h ▷ (colourPullback (toPoint Y)).obj E :=
  map_comp_tensor (colourPullback g) w _

section Labels

variable {n : ℕ} {L L' : 𝒱 × (Fin n → 𝒱)} (C : sheafColours (pointTuples X n)) (f : L ⟶ L')

/-- Maps of labels are maps of words. -/
abbrev ofLabels : Hom (x := x) ⟨n, L, C⟩ ⟨n, L', C⟩ :=
  .map (Prod.mkHom f (𝟙 C))

/-- **The map of values** of a map of labels. -/
def labelValues (v : Fin (n + 1) → (Y ⟶ B)) :
    valuesAt (x := x) V ⟨n, L', C⟩ v ⟶ valuesAt (x := x) V ⟨n, L, C⟩ v :=
  (V ⋙ colourPullback (v 0)).map f.1.op ⊗ₘ
    tensorTupleMap fun j => (V ⋙ colourPullback (v j.succ)).map (f.2 j).op

/-- The map of the products of all labels. -/
abbrev labelTotal : total (x := x) ⟨n, L', C⟩ ⟶ total (x := x) ⟨n, L, C⟩ :=
  (ofLabels C f).mapFactors fun _ => 𝟭 𝒱ᵒᵖ

/-- **Maps of labels commute with the arrow to the value of their product**, where all points are
equal. -/
theorem map_labelValues_comp_pullTotal {r : Y ⟶ Y'} {v : Y ⟶ B} {v' : Fin (n + 1) → (Y' ⟶ B)}
    (h : ∀ j, r ≫ v' j = v) :
    (colourPullback r).map (labelValues (x := x) V C f v') ≫ pullTotal (x := x) V ⟨n, L, C⟩ h =
      pullTotal (x := x) V ⟨n, L', C⟩ h ≫ (V ⋙ colourPullback v).map (labelTotal (x := x) C f) :=
  comp_inv_comp ((ofLabels (x := x) C f).mapValues_comp_pullProduct h)
    ((ofLabels (x := x) C f).mapFactors_comp_totalFactors (V ⋙ colourPullback v))

end Labels

variable [Preadditive 𝒱] [V.Additive] {n : ℕ} {S : Type*} {J : Fin n → Type*} {U : S → 𝒱}
  {W : ∀ j, J j → 𝒱} (b₀ : Bicone U) (b : ∀ j, Bicone (W j)) (C : sheafColours (pointTuples X n))

/-- The labels of a word in summands of the labels. -/
abbrev summandLabels (U : S → 𝒱) (W : ∀ j, J j → 𝒱) (r : S × ∀ j, J j) : 𝒱 × (Fin n → 𝒱) :=
  (U r.1, fun j => W j (r.2 j))

/-- The projection to the summands of the labels. -/
def toSummands (r : S × ∀ j, J j) : (b₀.pt, fun j => (b j).pt) ⟶ summandLabels U W r :=
  Prod.mkHom (b₀.π r.1) fun j => (b j).π (r.2 j)

/-- The value of a sum at a point. -/
private def pointBicone {S : Type*} {U : S → 𝒱} (b : Bicone U) (v : Y ⟶ B) :
    Bicone fun s => (colourPullback v).obj (V.obj (op (U s))) :=
  have := additive_colourPullback v
  opBicone (V ⋙ colourPullback v) b

/-- **The values of a word in sums of labels.** -/
def valuesBicone (v : Fin (n + 1) → (Y ⟶ B)) :
    Bicone fun r => valuesAt (x := x) V ⟨n, summandLabels U W r, C⟩ v :=
  have := monoidalPreadditive_colours Y
  (productBicone (pointBicone V b₀ (v 0)) fun j => pointBicone V (b j) (v j.succ) :)

variable {b₀ b} [Fintype S] [∀ j, Fintype (J j)] (h₀ : ∑ s, b₀.π s ≫ b₀.ι s = 𝟙 b₀.pt)
  (h : ∀ j, ∑ s, (b j).π s ≫ (b j).ι s = 𝟙 (b j).pt)

include h₀ h

omit [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [V.Braided] in
/-- **The values of a word are the sum** of those in the summands of its labels. -/
theorem total_valuesBicone (v : Fin (n + 1) → (Y ⟶ B)) :
    ∑ r, (valuesBicone (x := x) V b₀ b C v).π r ≫ (valuesBicone (x := x) V b₀ b C v).ι r =
      𝟙 _ := by
  have := monoidalPreadditive_colours Y
  have h' (j) := additive_colourPullback (v j)
  have key := total_productBicone (total_opBicone (V ⋙ colourPullback (v 0)) h₀)
    fun j => total_opBicone (V ⋙ colourPullback (v j.succ)) (h j)
  exact key

/-- The value of the product of all labels is the sum of those of the products of summands. -/
theorem exists_sum_labelTotal (v : Y ⟶ B) :
    ∃ p : ∀ r, (V ⋙ colourPullback v).obj (total (x := x) ⟨n, (b₀.pt, fun j => (b j).pt), C⟩) ⟶
        (V ⋙ colourPullback v).obj (total (x := x) ⟨n, summandLabels U W r, C⟩),
      ∑ r, p r ≫ (V ⋙ colourPullback v).map (labelTotal (x := x) C (toSummands b₀ b r)) = 𝟙 _ :=
  exists_sum_of_iso (total_valuesBicone (x := x) V C h₀ h fun _ => v)
    (f := totalValue (x := x) V ⟨n, (b₀.pt, fun j => (b j).pt), C⟩ v) (isIso_totalFactors _ _)
    (t := fun r => totalValue (x := x) V ⟨n, summandLabels U W r, C⟩ v) fun r =>
      (ofLabels (x := x) C (toSummands b₀ b r)).mapFactors_comp_totalFactors (V ⋙ colourPullback v)

end MainEquivalence.LabelWord

end
