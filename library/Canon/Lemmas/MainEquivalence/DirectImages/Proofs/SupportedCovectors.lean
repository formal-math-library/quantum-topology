import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.TwistCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ValueCovectors

/-!
# Local points of a covector and covectors of a prestack

Let a crystal on `T × Spec R` be given by a crystal `F` on a prestack `W`, locally on the reduced
schemes over `T`.  The local points of a covector of `Spec R` are then points of `W` with a covector
of `F` that agrees with it.  Conversely, near a smooth open part of the support such a point gives
the covector to all extensions of the crystal by zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_covector_of_mem_localPoints`: local points.
* `SatakeTheory.MainEquivalence.mem_characteristicPoints_of_isTwistAlong`: the smooth part of the
  support.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory LanglandsSpectral
open LanglandsStatement (testScheme testHom)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {α : A →ₐ[k] End F}
  {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {T : Over (Spec (CommRingCat.of k))} {S : Set T.left}
  (hS : IsClosed S) {E : SchemeCrystals (T ⊗ testScheme R)} {γ : A →ₐ[k] End E}
  (hE : vanishesOff (T ⊗ testScheme R) ((fst T (testScheme R)).left ⁻¹' S) E) {x : W.obj}
  [IsDomain (W.p.obj x)] (hx : IsField (W.p.obj x)) {χ : A →ₐ[k] W.p.obj x} {z : R ⟶ W.p.obj x}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}
  {s : testScheme (W.p.obj x) ⟶ T ⊗ testScheme R}

include hS hE hx

/-- **Local points of a covector** are points of `W` with a covector that agrees with it. -/
theorem exists_covector_of_mem_localPoints (hW : W.HasAffineDiagonal) {w₁ : W.obj}
    [Algebra.Smooth k (W.p.obj w₁)] (hw₁ : W.HasInfinitesimalLifting w₁) {n : ℕ}
    (c₁ : CoordinateSystem k (W.p.obj w₁) (Fin n)) (g₁ : w₁ ⟶ x)
    {Q : ∀ ⦃B : CommAlgCat.{u} k⦄ ⦃w : W.obj⦄,
      (testScheme B ⟶ T) → (B ⟶ W.p.obj w) → (R ⟶ W.p.obj w) → (w ⟶ x) → Prop}
    (hs : s ∈ localPoints γ χ θ)
    (hQ : ∀ (B : CommAlgCat.{u} k) (a : testScheme B ⟶ T) (y : B ⟶ W.p.obj x),
      _root_.IsReduced B → Algebra.FiniteType k B → Set.range a.left ⊆ S →
        testHom y ≫ a = s ≫ fst _ _ → ∃ (f : B) (w : W.obj) (ρ : awayAlgebra f ⟶ W.p.obj w)
          (σ : R ⟶ W.p.obj w) (u : w ⟶ x), toAway f ≫ ρ ≫ W.p.map u = y ∧ σ ≫ W.p.map u = z ∧
            IsValueAlong γ α (testHom (toAway f) ≫ a) ρ σ ∧ Q (testHom (toAway f) ≫ a) ρ σ u) :
    ∃ (B : CommAlgCat.{u} k) (w : W.obj) (a : testScheme B ⟶ T) (ρ : B ⟶ W.p.obj w)
      (σ : R ⟶ W.p.obj w) (u : w ⟶ x) (Φ : Covector x), Q a ρ σ u ∧ Joint.IsCharacteristic α χ Φ ∧
        AgreesAlong ρ σ u Φ θ :=
  let ⟨_, B, _, a, w, ρ, σ, u, _, _, _, hq, hQ, hz, hG, hv, hθ⟩ :=
    exists_isValueAlong_of_mem_localPoints hS hE hx hs hQ
  let ⟨Φ, hΦ⟩ := exists_covector_of_mem_characteristicPoints hq hG hx hz hW hw₁ c₁ g₁ hv hθ
  ⟨B, w, a, ρ, σ, u, Φ, hQ, hΦ⟩

/-- **Covectors of extensions by zero** near a smooth part of the support. -/
theorem mem_characteristicPoints_of_isTwistAlong
    (hW : W.HasAffineDiagonal) (hx' : ∀ p : Polynomial (W.p.obj x), p.Splits)
    {Y : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] {b : Y ⟶ T} [IsImmersion b.left] {O : Set T.left} (hO : IsOpen O)
    (hb : Set.range b.left = S ∩ O) {y : testScheme (W.p.obj x) ⟶ Y} (hy : y ≫ b = s ≫ fst _ _)
    (hz : s ≫ snd _ _ = testHom z)
    (hQ : ∀ (B : CommAlgCat.{u} k) (l : testScheme B ⟶ Y) (t : B ⟶ W.p.obj x),
      IsOpenImmersion l.left → testHom t ≫ l = y → ∃ (f : B) (w : W.obj)
        (ρ : awayAlgebra f ⟶ W.p.obj w) (σ : R ⟶ W.p.obj w) (u : w ⟶ x),
          toAway f ≫ ρ ≫ W.p.map u = t ∧ σ ≫ W.p.map u = z ∧
            IsTwistAlong γ α (testHom (toAway f) ≫ l ≫ b) ρ σ ∧
              ∃ Φ : Covector x, Joint.IsCharacteristic α χ Φ ∧ Agrees σ u Φ θ)
    {C V : Over (Spec (CommRingCat.of k))} [IsAffine C.left] [Smooth C.hom] {i : V ⟶ C} {a : V ⟶ T}
    [IsClosedImmersion i.left] [IsOpenImmersion a.left] {G : SchemeCrystals (C ⊗ testScheme R)}
    {δ : A →ₐ[k] End G}
    (e : (schemeInverse (i ▷ testScheme R)).obj G ≅ (schemeInverse (a ▷ testScheme R)).obj E)
    (he : ∀ r, (schemeInverse (i ▷ testScheme R)).map (δ r) ≫ e.hom =
      e.hom ≫ (schemeInverse (a ▷ testScheme R)).map (γ r))
    (hG : vanishesOff (C ⊗ testScheme R) (Set.range (i ▷ testScheme R).left) G)
    {v : testScheme (W.p.obj x) ⟶ V ⊗ testScheme R} (hv : v ≫ a ▷ testScheme R = s) :
    v ≫ i ▷ testScheme R ∈
      Joint.characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C (testScheme R))) δ χ θ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq, ⟨_, hΦ, hθ⟩, hz, hG, ht, h⟩ :=
    exists_isTwistAlong hS hE hx hO hb hy hz
      (Q := fun _ _ _ _ σ u => ∃ Φ, Joint.IsCharacteristic α χ Φ ∧ Agrees σ u Φ θ) hQ e he hG hv
  h (mem_characteristicPoints_of_covector hq hG hx hx' hz
    (fun _ _ _ _ h h' => hW.haveSmoothCoproduct h h') ht hΦ hθ)

end SatakeTheory.MainEquivalence

end
