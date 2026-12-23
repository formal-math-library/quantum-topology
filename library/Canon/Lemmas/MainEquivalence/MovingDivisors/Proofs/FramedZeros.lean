import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedFamilies
import Canon.Lemmas.MainEquivalence.Push.SectionOrders

/-!
# Framed points at the zeros of a section

A section of a line over a smooth domain has, after an extension of the domain, zeros whose graphs
do not meet.  Given a bundle, these zeros become framed points of it, at which the section has the
multiplicities of the zeros as its orders.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.exists_framedPoints`: the framed points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- **Bundles have framed points at the zeros of a section** after an extension. -/
theorem SectionOfLine.HasDegree.exists_framedPoints {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {m : ℕ} (hs : s.HasDegree m) {P : BunPoint X (hopfGroup k H)} (g : P.algebra ⟶ S)
    {A : CommAlgCat.{u} k} [Algebra.Smooth k A] [IsDomain A] (f : S ⟶ A) :
    ∃ (Q : BunPoint X (hopfGroup k H)) (φ : P ⟶ Q) (e : A ⟶ Q.algebra) (J : Type u)
      (_ : Fintype J) (n : J → ℕ) (F : J → FramedPoint Q),
      g ≫ f ≫ e = φ.map ∧ Algebra.Smooth k Q.algebra ∧ IsDomain Q.algebra ∧
      Function.Injective e.hom ∧ (∀ j, 0 < n j) ∧ AreApart (fun j => (F j).point) ∧
      (s.pullback (X ◁ (algSpec (.of k)).map (f ≫ e).op)).HasZeros
        (fun i : Σ j, Fin (n j) => (F i.1).point) ∧
      ∀ j, (F j).HasOrder (AlgHom.id k _)
        (s.pullback (X ◁ (algSpec (.of k)).map (f ≫ e).op)) (n j) := by
  obtain ⟨A₁, f₁, J, _, q, y, _, _, hf₁, hq, hy, hz⟩ :=
    SectionOfLine.exists_hasZeros_of_isDomain _ (hs.pullback f)
  -- frames of the bundle and of the line
  obtain ⟨A₂, f₂, _, _, hf₂, hP⟩ := exists_frames_of_injective y
    (P.torsor.pullback (X ◁ testHom (g ≫ f ≫ f₁)))
  obtain ⟨A₃, f₃, _, _, hf₃, hℓ⟩ := exists_frames_of_injective (fun j => testHom f₂ ≫ y j)
    (ℓ.pullback (X ◁ testHom (f ≫ f₁ ≫ f₂)))
  -- coordinates
  have : Nonempty (testScheme A₁).left := inferInstanceAs (Nonempty (PrimeSpectrum A₁))
  obtain ⟨a, ha, hV⟩ := exists_coordinates_of_isUnit y (U := ⊤) fun j => top_ne_bot
  choose V c hV hc _ hx using hV
  -- a smooth extension
  obtain ⟨d, hd, hd'⟩ := LanglandsTheory.exists_ne_zero_and_smooth_away (k := k) A₃
  let b : A₃ := d * f₃.hom (f₂.hom a)
  have hb : b ≠ 0 := mul_ne_zero hd fun h =>
    ha (hf₂ (hf₃ (h.trans (by rw [map_zero, map_zero]))))
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors hb
  let f₄ : A₃ ⟶ .of k (Localization.Away b) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A₃ (Localization.Away b))
  have h₁ : Algebra.Smooth k (Localization.Away b) := hd' _
  have h₂ : IsDomain (Localization.Away b) := IsLocalization.isDomain_localization hM
  have hu : IsUnit ((f₂ ≫ f₃ ≫ f₄).hom a) := isUnit_of_dvd_unit
    (map_dvd (algebraMap A₃ (Localization.Away b)) (dvd_mul_left _ _))
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b)
  let r : A₁ ⟶ .of k (Localization.Away b) := f₂ ≫ f₃ ≫ f₄
  let Q : BunPoint X (hopfGroup k H) :=
    ⟨.of k (Localization.Away b), P.torsor.pullback (X ◁ testHom (g ≫ f ≫ f₁ ≫ r))⟩
  let φ : P ⟶ Q := ⟨g ≫ f ≫ f₁ ≫ r, .ofPullback _ _⟩
  have key (j : J) : ∃ F : FramedPoint Q, F.point = testHom r ≫ y j := by
    obtain ⟨l, hl⟩ := hP (f₃ ≫ f₄) (j := j) rfl
    obtain ⟨σ⟩ := nonempty_pointSection φ (f := g ≫ f ≫ f₁) (g := r) (by simp [φ]) hl
    exact ⟨⟨_, σ, V j, hV j, c j, hc j, hx j r hu⟩, rfl⟩
  choose F hF using key
  have hF₁ : AreApart fun j => (F j).point := by
    rw [funext hF]
    exact fun i j h => (hy h).restrict (testHom r).left
  have hF₂ : (s.pullback (X ◁ (algSpec (.of k)).map (f ≫ f₁ ≫ r).op)).HasZeros
      fun i : Σ j, Fin (Nat.card {i // q i = j}) => (F i.1).point := by
    rw [funext fun i : Σ j, Fin (Nat.card {i // q i = j}) => hF i.1]
    refine hasZeros_comp (f := f ≫ f₁) (φ := r) (Category.assoc _ _ _) ?_
    exact (hz.fibres (q := q) (y := y) fun _ => rfl).of_mapOver (whiskerLeft_algSpec_comp X _ _)
      ((MapOver.ofPullback _ _).comp (.ofPullback _ _)) (.ofPullback _ _) (Category.assoc _ _ _) rfl
  refine ⟨Q, φ, f₁ ≫ r, J, inferInstance, fun j => Nat.card {i // q i = j}, F, rfl, h₁, h₂, ?_,
    fun j => ?_, hF₁, hF₂, fun j => ?_⟩
  · exact (IsLocalization.injective (Localization.Away b) hM).comp ((hf₃.comp hf₂).comp hf₁)
  · obtain ⟨i, hi⟩ := hq j
    exact Nat.card_pos_iff.2 ⟨⟨⟨i, hi⟩⟩, inferInstance⟩
  · have hx (j) : movedPoint (F j).point (AlgHom.id k _) = (F j).point := by
      rw [movedPoint]
      exact (congrArg (· ≫ (F j).point) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)
    have hx' : testHom (f₃ ≫ f₄) ≫ testHom f₂ ≫ y j = movedPoint (F j).point (AlgHom.id k _) := by
      rw [hx, hF, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
    obtain ⟨l, hl⟩ := hℓ f₄ (j := j) hx'
    let σ := seriesOn (F j).isAffineOpen (F j).isCoordinate ((F j).isDiscIn (AlgHom.id k _))
    have w : (σ ≫ l ≫ ℓ.pullbackFst _) ≫ ℓ.proj = (σ ≫ pointDiscι _) ≫
        X ◁ (algSpec (.of k)).map (f ≫ f₁ ≫ r).op := by
      rw [Category.assoc, Category.assoc, ℓ.pullbackFst_proj, reassoc_of% hl, Category.assoc]
      refine congrArg (fun t => σ ≫ pointDiscι _ ≫ t)
        ((whiskerLeft_algSpec_comp X (f ≫ f₁ ≫ f₂) (f₃ ≫ f₄)).trans ?_)
      simp only [r, Category.assoc]
    exact hasOrder_of_hasZeros F hF₁ (by simpa only [hx] using hF₂) j
      ((ℓ.isPullback_pullbackFst _).lift_snd _ _ w)

end MainEquivalence

end
