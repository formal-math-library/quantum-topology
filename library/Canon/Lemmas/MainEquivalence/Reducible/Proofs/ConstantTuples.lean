import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedPoints
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoefficientAtZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.RepeatedZeros

/-!
# Universal arrows at a constant tuple

Let the inverse image of an equivariant sheaf on tuples be, at the ordered zeros of the universal
section of a line, a crystal that comes from the base up to a twist.  If the group acts trivially on
the fibre of the sheaf at a constant tuple, and the rank is large, the universal arrow to a sheaf on
the lines is bijective on the sections of this fibre.

## Main results

* `MainEquivalence.SectionOfLine.IsOrderedZeros.bijective_comp`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open HopfAlgebra ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement
open LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence DerivedGeometry
open SatakeTheory.CoarseFunctor Pretriangulated
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh SheafClasses)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback moduleCrystal)

namespace MainEquivalence

section Abstract

variable {𝒮 𝒯 𝒩 𝒟₀ 𝒢 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒩] [Category* 𝒟₀]
  [Category* 𝒢]

/-- Arrows at a point. -/
private theorem bijective_comp_of_square {s : 𝒮 ⥤ 𝒟₀} {R : 𝒮 ⥤ 𝒯} {t : 𝒯 ⥤ 𝒢} {θ : 𝒟₀ ⥤ 𝒢} [θ.Full]
    [θ.Faithful] (hθ : R ⋙ t = s ⋙ θ) {F : 𝒩 ⥤ 𝒯} {J : 𝒩 ⥤ 𝒢} (hJ : F ⋙ t = J) {K L : 𝒮} {u : K ⟶ L}
    {N Q : 𝒩} {τ : N ⟶ Q} {e : F.obj N ⟶ R.obj K} {β : F.obj Q ≅ R.obj L}
    (w : e ≫ R.map u = F.map τ ≫ β.hom) (he : IsIso (t.map e)) {A : 𝒟₀}
    (h : Function.Bijective fun f : A ⟶ s.obj K => f ≫ s.map u) {I : 𝒢} (ε : θ.obj A ≅ I) :
    Function.Bijective fun f : I ⟶ J.obj N => f ≫ J.map τ := by
  subst hJ
  have h₂ : Function.Bijective fun f : I ⟶ θ.obj (s.obj K) => f ≫ θ.map (s.map u) := by
    refine (Function.Bijective.of_comp_iff _ (ε.homFromEquiv.bijective.comp
      ⟨θ.map_injective, θ.map_surjective⟩)).1 ((congrArg Function.Bijective
        (funext fun f => ?_)).mp ((ε.homFromEquiv.bijective.comp
          ⟨θ.map_injective, θ.map_surjective⟩).comp h))
    simp
  refine bijective_comp_of_iso h₂ (asIso (t.map e) ≪≫ eqToIso (Functor.congr_obj hθ K))
    (eqToIso (Functor.congr_obj hθ _).symm ≪≫ t.mapIso β.symm) ?_
  have h₃ := Functor.congr_hom hθ u
  simp only [Functor.comp_obj, Functor.comp_map] at h₃
  have h₄ : F.map τ = e ≫ R.map u ≫ β.inv := by rw [reassoc_of% w, β.hom_inv_id, Category.comp_id]
  simp [h₄, h₃]

end Abstract

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Universal arrows at a constant tuple**: `ht` is a section with one repeated zero. -/
theorem SectionOfLine.IsOrderedZeros.bijective_comp {X T : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {ℓ v : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
    {m : ℓ ⟶ v} {s : SectionOfLine v.torsor} (hs : IsUniversalSection m s) {n : ℕ}
    {x : Fin n → v.algebra} (hx : IsSectionCoordinates m s x) {ι : Type u} [Fintype ι]
    {p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))} {y : ι → (T ⟶ X)}
    {a : Equiv.Perm ι → (T ⟶ T)} (o : (s.pullback (X ◁ unimodularMap x)).IsOrderedZeros p y a)
    {N : TupleSheaf X ι} {Q : sheafColours (tuplesDeRham X ι)} {τ : N.obj ⟶ Q}
    {C E : SchemeCrystals ((algSpec (.of k)).obj (op ℓ.algebra))} {r : ℤ}
    (hC : ((moduleCrystal k ℓ.algebra).inv.obj C).IsLE r) (hr : r + 2 < n)
    {x₀ : (algSpec (.of k)).obj (op (.of k k)) ⟶ X}
    {w : (SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op ℓ.algebra))))ˣ}
    (hw : ∀ z, (∀ i, z ≫ y i = x₀) → inverseClass (z ≫ p)
      (inverseClass (unimodularMap x ≫ (algSpec (.of k)).map m.map.op) w.val) = 1)
    {K : SchemeCrystals ((algSpec (.of k)).obj (op (.of k (UnimodularCover x))))}
    (κ : K ≅ (hoTensor (inverseClass (unimodularMap x ≫ (algSpec (.of k)).map m.map.op) w.val)).obj
      ((schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj C))
    {β : (colourPullback (tupleMap y)).obj Q ≅
      (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
        ((schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj E)}
    {e : (N.restrict o.comp_mul o.comp_zero).obj ⟶
      (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj K}
    (he : IsUniversalInvariant (fun _ : Unit =>
      quotientArrows o.comp_proj (N.restrict o.comp_mul o.comp_zero)) fun _ => e)
    {u : K ⟶ (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj E}
    (hu : (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).IsUniversalArrowTo u)
    (hβ : e ≫ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).map u =
      (colourPullback (tupleMap y)).map τ ≫ β.hom)
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} (f : ℓ ⟶ ⟨_, L⟩)
    {t : SectionOfLine L} (ht : t.HasZeros fun _ : ι => x₀)
    (hN : ∀ w, ∃ h, (colourPullback (tupleMap fun _ => x₀)).map (N.move w).hom = eqToHom h) :
    Function.Bijective fun g : 𝟙_ _ ⟶ (colourPullback (tupleMap fun _ => x₀)).obj N.obj =>
      g ≫ (colourPullback (tupleMap fun _ => x₀)).map τ := by
  have : Algebra.Smooth k v.algebra := hx.isFreeExtension.smooth_of_smooth
  have := Algebra.Smooth.comp k v.algebra (UnimodularCover x)
  have hS : IsSeparatedFiniteType ((algSpec (.of k)).obj (op (.of k (UnimodularCover x)))) :=
    ⟨isSeparated_algSpec _, locallyOfFiniteType_algSpec _, inferInstance⟩
  obtain ⟨z, hz, hzf⟩ := o.exists_point hs hx f ht
  have he₀ := o.isIso_map hS hz hN he
  obtain ⟨ε⟩ := InfinityCat.Operators.nonempty_objColour_iso_unit (C := sheafTensor
    ((schemeDeRham k).obj ((algSpec (.of k)).obj (op (.of k k)))))
      ((Prestack.isUnitVertex_structureSheaf _).isUnitObject (sheafTensor _).isSymmetricMonoidal)
  let I : SchemeCrystals ((algSpec (.of k)).obj (op (.of k k))) := CoarseFunctor.unitObject _
  have h₂ := bijective_comp_schemeInverse_of_twist (Iso.refl I) hx.isFreeExtension hC hr w κ hu
    ((Category.assoc _ _ _).trans hzf) (hw z hz)
  let θ : SchemeCrystals ((algSpec (.of k)).obj (op (.of k k))) ⥤
    sheafColours ((schemeDeRham k).obj _) := toSheafColours _
  have : θ.IsEquivalence := isEquivalence_toSheafColours ((schemeDeRham k).obj _)
  refine bijective_comp_of_square (𝒮 := SchemeCrystals _)
    (𝒟₀ := SchemeCrystals ((algSpec (.of k)).obj (op (.of k k)))) (s := schemeInverse (z ≫ p))
    (R := toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p))
    (t := colourPullback ((schemeDeRham k).map z)) (θ := θ) ?_ (F := colourPullback (tupleMap y))
    (J := colourPullback (tupleMap fun _ => x₀)) ?_ hβ he₀ h₂ ε
  · exact (Functor.assoc _ _ _).trans ((congrArg (toSheafColours _ ⋙ ·)
      (colourPullback_of_comp ((schemeDeRham k).map_comp z p).symm)).trans
        (sheafPullback_comp_toSheafColours ((schemeDeRham k).map (z ≫ p))).symm)
  · exact colourPullback_of_comp ((schemeDeRham_map_comp_tupleMap z y).trans
      (congrArg tupleMap (funext hz)))

end MainEquivalence

end
