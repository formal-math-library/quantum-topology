import Canon.Lemmas.MainEquivalence.Reducible.JoinedFactors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AbsorbedFactors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedTwice
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsWithFactor

/-!
# Products of words with a fixed factor

Let an invertible sheaf, times the value of the universal local system at `x` in a fixed label, be
its value in a further factor `K`.  Then the products of this sheaf with the words with the fixed
factor are the words with the further factor `K`.  They absorb further values at `x`.

## Main definition and results

* `MainEquivalence.LabelWord.absorbFactor`: the products, with
  `MainEquivalence.LabelWord.map_comp_absorbFactor` for maps of words.
* `MainEquivalence.LabelWord.mulWith_comp_absorbFactor`: further values at `x`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒰 𝒱 : Type*} [Category* 𝒰]
  [MonoidalCategory 𝒰] [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒰 ⥤ sheafColours B) [V.Monoidal]
  (D : 𝒱 ⥤ 𝒰) [D.Monoidal] {N : 𝒱} {χ : sheafColours (localSystems X B)} {K : 𝒰}

/-- **Products of a sheaf with words with a fixed factor.** -/
def absorbFactor (g : χ ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj N)) ≅
    (colourPullback (evaluationAt x B)).obj (V.obj K)) (a : LabelWord x 𝒱) :
    χ ⊗ (sheavesWith (D ⋙ V) N).obj a ≅ a.twist V D K :=
  joinFactor g _ ≪≫ a.twistIso V D K

/-- These products are natural for maps of words. -/
theorem map_comp_absorbFactor (g : χ ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj N)) ≅
    (colourPullback (evaluationAt x B)).obj (V.obj K)) {a b : LabelWord x 𝒱} (i : a ⟶ b) :
    χ ◁ (sheavesWith (D ⋙ V) N).map i ≫ (b.absorbFactor V D g).hom =
      (a.absorbFactor V D g).hom ≫ Hom.twist K i := by
  have h := joinFactor_naturality g (Hom.value (V := D ⋙ V) i)
  exact ((reassoc_of% h) _).trans ((congrArg (_ ≫ ·) (value_comp_twistIso V D K i)).trans
    (Category.assoc _ _ _).symm)

variable {K' : 𝒰} {L : 𝒱} (c : K' ⊗ D.obj L ≅ K)

/-- A word with a further factor absorbs a value in a label. -/
theorem whiskerLeft_multiplyWord_comp_twistIso (b : LabelWord x 𝒱) :
    (colourPullback (evaluationAt x B)).obj (V.obj K') ◁
      (multiplyWord x (D ⋙ V) (𝟭 𝒱) L b.labels.1 b.labels.2 b.crystal).hom ≫
        (((mul L).obj b).twistIso V D K').hom ≫ (b.absorb V D c).hom =
      (α_ _ _ _).inv ≫ (μ (V ⋙ colourPullback (evaluationAt x B)) K' (D.obj L) ≫
        (V ⋙ colourPullback (evaluationAt x B)).map c.hom) ▷ _ ≫ (b.twistIso V D K).hom := by
  let T {U U' : 𝒰} (u : U ⟶ U') := (labelWords x V D b.length).map
    (Prod.mkHom (Prod.mkHom u (𝟙 b.labels.2)) (𝟙 b.crystal))
  have hT {U₁ U₂ U₃ : 𝒰} (u : U₁ ⟶ U₂) (u' : U₂ ⟶ U₃) : T u ≫ T u' = T (u ≫ u') := by
    refine ((labelWords x V D b.length).map_comp _ _).symm.trans (congrArg _ ?_)
    exact Prod.ext (Prod.ext rfl (Category.comp_id _)) (Category.comp_id _)
  refine whiskerLeft_comp_absorb (multiplyWord_comp x V D b.labels.2 b.crystal L b.labels.1)
    (multiplyWord_naturality x V D K' (μ D L b.labels.1) (𝟙 b.labels.2) (𝟙 b.crystal))
    (multiplyWord_comp_multiplyWord x V D (D.obj b.labels.1) b.labels.2 b.crystal K' (D.obj L))
    (multiplyWord_comp_map x V D (D.obj b.labels.1) b.labels.2 b.crystal c.hom) ?_
  refine (congrArg (T _ ≫ ·) (hT _ _)).trans ((hT _ _).trans (congrArg T ?_))
  simp

/-- **The products absorb a further value** at `x`. -/
theorem mulWith_comp_absorbFactor {χ' : sheafColours (localSystems X B)}
    (p : χ' ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj L)) ≅ χ)
    {g : χ ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj N)) ≅
      (colourPullback (evaluationAt x B)).obj (V.obj K)}
    {g' : χ' ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj N)) ≅
      (colourPullback (evaluationAt x B)).obj (V.obj K')}
    (h : ((α_ _ _ _).hom ≫ χ' ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ p.hom ▷ _) ≫ g.hom =
      g'.hom ▷ _ ≫ μ (V ⋙ colourPullback (evaluationAt x B)) K' (D.obj L) ≫
        (V ⋙ colourPullback (evaluationAt x B)).map c.hom) (b : LabelWord x 𝒱) :
    χ' ◁ (mulWith (D ⋙ V) N L b).hom ≫ (((mul L).obj b).absorbFactor V D g').hom ≫
      (b.absorb V D c).hom = (α_ _ _ _).inv ≫ p.hom ▷ _ ≫ (b.absorbFactor V D g).hom :=
  whiskerLeft_comp_joinFactor h (whiskerLeft_multiplyWord_comp_twistIso V D c b)

end MainEquivalence.LabelWord

end
