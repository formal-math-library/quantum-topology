import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.FramedAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Invert
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.FrameDerivation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChartDerivation

/-!
# The point of the gerbe over an algebra of frames

Let two charts of framed bundles in the gerbe of square roots be given, the second one at a larger
twist. Over the second chart there is a point of the gerbe with a map from the first chart, on which
the Atiyah algebra of the second chart acts by derivations that kill the functions of the first one.
The maps out of the first chart that are equal to maps out of the second one on the generators of
the roots, and have frames at the next smaller twist, factor through it.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.exists_functionalPoint`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry LanglandsStatement
open ClassicalLanglands.BunG.TwoChartTorsor (surjective_cech_mono)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (AffineTorsor IsSelfPairing)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.Presentation SatakeTheory.CoarseFunctor.Detect

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Detection

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {m : ℤ} {a : ℕ}
  {Q : FrameScheme C.toTwoChartCurve c m a} {w : SquareRootPoint L} {W : Restriction C w.point}
  {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → w.point.algebra}
  {δ : w.root}

/-- Maps out of a chart of the gerbe through a point with a frame of its bundle. -/
theorem comp_eq_of_frame (hc : FDComod.IsComatrix (k := k) c) (hw : IsGerbeChart Q W v y δ)
    {b z p : SquareRootPoint L} {B : Restriction C b.point} {Z : Restriction C z.point}
    {P : Restriction C p.point} {F : Type u} [CommRing F] [Algebra k F]
    {i : b.point.algebra →ₐ[k] F} {T : TwoChartTorsor H C.toTwoChartCurve F}
    (h : TwoChartTorsor.Hom i B.family T) {w₀ : Fin a → T.P₀.rows c × T.P₁.rows c} {s : b ⟶ z}
    {φ : F →ₐ[k] z.point.algebra} {g : TwoChartTorsor.Hom φ T Z.family}
    (hg : (g.comp h).maps = (B.hom Z s.point).maps) {t : w ⟶ z}
    (ht : (W.hom Z t.point).mapPair ∘ v = g.mapPair ∘ w₀) {f : b ⟶ p} {t₁ : w ⟶ p}
    {ψ : F →ₐ[k] p.point.algebra} {e : TwoChartTorsor.Hom ψ T P.family}
    (he : (e.comp h).maps = (B.hom P f.point).maps)
    (hew : e.mapPair ∘ w₀ = (W.hom P t₁.point).mapPair ∘ v) {γ : z ⟶ p} (hγ : s ≫ γ = f)
    (hφ : γ.point.map.hom.comp φ = ψ)
    (hy : ∀ i, γ.point.map.hom (t.point.map.hom (y i)) = t₁.point.map.hom (y i))
    (hδ : γ.root (t.root δ) = t₁.root δ) : t ≫ γ = t₁ := by
  subst hγ
  have h₁ : ((Z.hom P γ.point).comp g).maps = e.maps := h.maps_eq_of_comp hφ.symm <|
    (TwoChartTorsor.Hom.maps_comp_congr hg rfl).trans
      ((congrArg TwoChartTorsor.Hom.maps (B.hom_comp Z P s.point γ.point)).symm.trans he.symm)
  exact hw.hom_ext hc P ((W.mapPair_hom_comp Z P t.point γ.point v).trans
    ((congrArg ((Z.hom P γ.point).mapPair ∘ ·) ht).trans
      ((TwoChartTorsor.Hom.mapPair_comp_eq h₁ w₀).trans hew))) hy hδ

/-- **Derivations that kill the frame and the coordinates** of a map out of a chart, and move the
generator of the root like that of another point, kill the functions of the chart. -/
theorem base_eq_zero_of_unit [CharZero k] (hc : FDComod.IsComatrix (k := k) c)
    (hw : IsGerbeChart Q W v y δ) {b z : SquareRootPoint L} {B : Restriction C b.point}
    {Z : Restriction C z.point} {s : b ⟶ z} {t : w ⟶ z} {δ' : b.root}
    (hδ' : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b.point)
      {δ'} = ⊤) {u : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z.point}
    (hu₀ : IsUnit u) (hu : u • t.root δ = s.root δ') {x : Atiyah B.family} {x' : Atiyah Z.family}
    (hx : FamilyDerivation.ofSource (B.hom Z s.point) x =
      FamilyDerivation.ofTarget (B.hom Z s.point) x')
    (hux : x'.base u = HMul.hMul (β := z.point.algebra)
      (s.point.map.hom ((rootForm B hδ').1 x)) u)
    (hv : ∀ i, x'.mapPair ((W.hom Z t.point).mapPair (v i)) = 0)
    (hy : ∀ i, x'.base (t.point.map.hom (y i)) = 0) (f : w.point.algebra) :
    x'.base (t.point.map.hom f) = 0 := by
  have h₁ := base_eq_rootForm_sub_mul Z (span_root_eq_top s hδ')
    (span_root_eq_top t hw.span_eq_top) hu x'
  rw [hux, map_rootForm B Z hδ' s hx] at h₁
  have h₂ {p q r : z.point.algebra} (h : p * r = (p - q) * r) : r * q = r * 0 := by
    linear_combination h
  exact hw.base_eq_zero hc t Z hv hy (hu₀.mul_left_cancel (h₂ h₁)) f

/-- A point of the gerbe over a localisation of an algebra over the functions of another point. -/
theorem exists_lift_away (b : SquareRootPoint L) {F : Type u} [CommRing F] [Algebra k F]
    (i : b.point.algebra →ₐ[k] F) (r : F) :
    ∃ (z : SquareRootPoint L) (_ : Restriction C z.point) (s : b ⟶ z)
      (φ : F →ₐ[k] z.point.algebra), s.point.map.hom = φ.comp i ∧
        letI := φ.toRingHom.toAlgebra
        IsLocalization.Away r z.point.algebra := by
  have h := (squareRootGerbe L).exists_lift_iso b
    (CommAlgCat.ofHom ((IsScalarTower.toAlgHom k F (Localization.Away r)).comp i))
  obtain ⟨(z : SquareRootPoint L), s, (e : _ ≅ z.point.algebra), hs⟩ := h
  let φ : F →ₐ[k] z.point.algebra :=
    e.hom.hom.comp (IsScalarTower.toAlgHom k F (Localization.Away r))
  refine ⟨z, restriction C _, s, φ, congrArg CommAlgCat.Hom.hom hs, ?_⟩
  let := φ.toRingHom.toAlgebra
  let ψ : Localization.Away r ≃ₐ[F] z.point.algebra :=
    { (CommAlgCat.algEquivOfIso e).toRingEquiv with commutes' := fun r ↦ rfl }
  exact IsLocalization.isLocalization_of_algEquiv (.powers r) ψ

/-- **The map out of a chart to the point over an algebra with a frame**, where the coordinates pair
with the functions of the frame to a unit. -/
theorem exists_hom_of_frame (hc : FDComod.IsComatrix (k := k) c) (hw : IsGerbeChart Q W v y δ)
    {b : SquareRootPoint L} (B : Restriction C b.point) {δ' : b.root}
    (hδ' : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b.point)
      {δ'} = ⊤) {F : Type u} [CommRing F] [Algebra k F] {i : b.point.algebra →ₐ[k] F}
    {T : TwoChartTorsor H C.toTwoChartCurve F} (h : TwoChartTorsor.Hom i B.family T)
    (hT : Function.Surjective (T.cech c (m - 1))) {w₀ : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hw₀ : T.IsFrame c m w₀) {x : Q.A →ₐ[k] F} (hx : Q.IsPoint x T w₀) (u : Fˣ)
    (y₀ : Fin (Nat.card Q.ι) → F) :
    ∃ (z : SquareRootPoint L) (s : b ⟶ z) (t : w ⟶ z) (φ : F →ₐ[k] z.point.algebra)
      (Z : Restriction C z.point) (g : TwoChartTorsor.Hom φ T Z.family),
      (letI := φ.toRingHom.toAlgebra;
        IsLocalization.Away (∑ i, x (partFunctions Q i) * y₀ i) z.point.algebra) ∧
        φ.comp i = s.point.map.hom ∧ (g.comp h).maps = (B.hom Z s.point).maps ∧
          (W.hom Z t.point).mapPair ∘ v = g.mapPair ∘ w₀ ∧
            (∀ i, t.point.map.hom (y i) = φ (y₀ i)) ∧
              HSMul.hSMul (α := (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z.point)
                (φ u) (t.root δ) = s.root δ' := by
  have h₁ := exists_lift_away (C := C) b i (∑ i, x (partFunctions Q i) * y₀ i)
  obtain ⟨z, Z, s, φ, hs, hloc⟩ := h₁
  have h₂ := h.exists_factor hs (B.hom Z s.point)
  obtain ⟨g, hg⟩ := h₂
  have hy : IsUnit (∑ i, φ.comp x (partFunctions Q i) * φ (y₀ i)) := by
    let := φ.toRingHom.toAlgebra
    have h₃ : IsUnit (φ (∑ i, x (partFunctions Q i) * y₀ i)) :=
      IsLocalization.Away.algebraMap_isUnit (S := z.point.algebra) _
    rw [map_sum] at h₃
    simpa only [map_mul, AlgHom.comp_apply] using h₃
  have hu : φ u * φ (u⁻¹ : Fˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  let S := (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z.point
  have h₃ := hw.existsUnique_hom Z (g.surjective_cech hc hT)
    (g.isFrame hc (surjective_cech_mono hT (by omega)) hw₀) (Q.map g hx) _ hy
    (ε := HSMul.hSMul (α := (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z.point)
      (φ (u⁻¹ : Fˣ)) (s.root δ')) ?_
  · obtain ⟨t, ⟨ht, hty, htδ⟩, -⟩ := h₃
    refine ⟨z, s, t, φ, Z, g, hloc, hs.symm, hg, ht, hty, ?_⟩
    exact (congrArg _ htδ).trans ((smul_smul (M := S) _ _ _).trans
      ((congrArg (fun r : S ↦ r • s.root δ') hu).trans (one_smul S _)))
  · exact (Submodule.span_singleton_smul_eq (R := S)
      (.of_mul_eq_one _ ((mul_comm _ _).trans hu)) _).trans (span_root_eq_top s hδ')

/-- **The functions of a chart are horizontal** over an algebra with a horizontal frame. -/
theorem derivation_eq_zero_of_frame [CharZero k] (hc : FDComod.IsComatrix (k := k) c)
    (hw : IsGerbeChart Q W v y δ) {b z : SquareRootPoint L} {B : Restriction C b.point}
    {Z : Restriction C z.point} {δ' : b.root}
    (hδ' : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b.point)
      {δ'} = ⊤) {F : Type u} [CommRing F] [Algebra k F] {i : b.point.algebra →ₐ[k] F}
    {T : TwoChartTorsor H C.toTwoChartCurve F} {h : TwoChartTorsor.Hom i B.family T}
    {w₀ : Fin a → T.P₀.rows c × T.P₁.rows c} {s : b ⟶ z} {φ : F →ₐ[k] z.point.algebra}
    (hs : s.point.map.hom = φ.comp i) {g : TwoChartTorsor.Hom φ T Z.family}
    (hg : (g.comp h).maps = (B.hom Z s.point).maps) {t : w ⟶ z}
    (ht : (W.hom Z t.point).mapPair ∘ v = g.mapPair ∘ w₀) {u : Fˣ}
    (hu : HSMul.hSMul (α := (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z.point)
      (φ u) (t.root δ) = s.root δ') {y₀ : Fin (Nat.card Q.ι) → F}
    (hy : ∀ i, t.point.map.hom (y i) = φ (y₀ i)) {x : Atiyah B.family} {x' : Atiyah T}
    (hx : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h x')
    (hx' : ∀ i, x'.mapPair (w₀ i) = 0) (hux : x'.base u = i ((rootForm B hδ').1 x) * u)
    (hyx : ∀ i, x'.base (y₀ i) = 0) {D : z.point.algebra →ₗ[k] z.point.algebra}
    (hD : ∀ f g, D (f * g) = D f * g + f * D g) (hDφ : ∀ f, D (φ f) = φ (x'.base f))
    (f : w.point.algebra) : D (t.point.map.hom f) = 0 := by
  have h₁ := exists_atiyah_of_derivation g x' hD hDφ
  obtain ⟨x₁, rfl, hx₁⟩ := h₁
  have h₂ (i) : x₁.mapPair ((W.hom Z t.point).mapPair (v i)) = 0 :=
    (congrArg x₁.mapPair (congrFun ht i)).trans (mapPair_eq_zero_of_ofSource_eq hx₁ (hx' i))
  have h₃ (i) : x₁.base (t.point.map.hom (y i)) = 0 := by rw [hy, hDφ, hyx, map_zero]
  have h₄ : x₁.base (φ u) = s.point.map.hom ((rootForm B hδ').1 x) * φ u := by
    rw [hDφ, hux, map_mul, hs, AlgHom.comp_apply]
  exact base_eq_zero_of_unit hc hw hδ' (u.isUnit.map φ) hu
    (ofSource_eq_ofTarget_of_maps hs hg hx hx₁) h₄ h₂ h₃ f

/-- **Maps out of a chart factor** through the point over an algebra with a frame. -/
theorem exists_comp_eq_of_frame (hc : FDComod.IsComatrix (k := k) c) (hw : IsGerbeChart Q W v y δ)
    {b z p : SquareRootPoint L} {B : Restriction C b.point} {Z : Restriction C z.point}
    {P : Restriction C p.point} {δ' : b.root} {F : Type u} [CommRing F] [Algebra k F]
    {i : b.point.algebra →ₐ[k] F} {T : TwoChartTorsor H C.toTwoChartCurve F}
    (h : TwoChartTorsor.Hom i B.family T) {w₀ : Fin a → T.P₀.rows c × T.P₁.rows c} {s : b ⟶ z}
    {φ : F →ₐ[k] z.point.algebra} (hs : s.point.map.hom = φ.comp i)
    {g : TwoChartTorsor.Hom φ T Z.family} (hg : (g.comp h).maps = (B.hom Z s.point).maps)
    {x : Q.A →ₐ[k] F} (hx : Q.IsPoint x T w₀) {y₀ : Fin (Nat.card Q.ι) → F}
    (hloc : letI := φ.toRingHom.toAlgebra;
      IsLocalization.Away (∑ i, x (partFunctions Q i) * y₀ i) z.point.algebra) {t : w ⟶ z}
    (ht : (W.hom Z t.point).mapPair ∘ v = g.mapPair ∘ w₀)
    (hy : ∀ i, t.point.map.hom (y i) = φ (y₀ i)) {u : F}
    (hu : HSMul.hSMul (α := (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z.point)
      (φ u) (t.root δ) = s.root δ') {f : b ⟶ p} {t₁ : w ⟶ p} (hf : f.root δ' = t₁.root δ)
    {ψ : F →ₐ[k] p.point.algebra} (hψ : f.point.map.hom = ψ.comp i)
    {e : TwoChartTorsor.Hom ψ T P.family} (he : (e.comp h).maps = (B.hom P f.point).maps)
    (hew : e.mapPair ∘ w₀ = (W.hom P t₁.point).mapPair ∘ v) (hψu : ψ u = 1)
    (hψy : ∀ i, ψ (y₀ i) = t₁.point.map.hom (y i)) : ∃ γ : z ⟶ p, t ≫ γ = t₁ := by
  have h₁ := hw.isUnit_map hc P t₁ (hew ▸ Q.map e hx)
  let := φ.toRingHom.toAlgebra
  have h₂ : IsUnit (ψ (∑ i, x (partFunctions Q i) * y₀ i)) := by
    simpa only [map_sum, map_mul, hψy, AlgHom.comp_apply] using h₁
  let χ : z.point.algebra →+* p.point.algebra := IsLocalization.Away.lift _ h₂
  have h₃ (r : F) : χ (φ r) = ψ r := IsLocalization.Away.lift_eq _ h₂ r
  have h₄ (r : k) : χ (algebraMap k z.point.algebra r) = algebraMap k p.point.algebra r := by
    rw [← φ.commutes, h₃, ψ.commutes]
  let χ' : z.point.algebra →ₐ[k] p.point.algebra := { χ with commutes' := h₄ }
  have h₅ : χ'.comp φ = ψ := AlgHom.ext h₃
  have h₆ : f.point.map = s.point.map ≫ CommAlgCat.ofHom χ' := CommAlgCat.hom_ext <| by
    rw [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, hs, ← AlgHom.comp_assoc, h₅, hψ]
  have h₇ := (squareRootGerbe L).exists_factor s f (CommAlgCat.ofHom χ') h₆
  obtain ⟨γ, hγ, hγf⟩ := h₇
  have h₈ : γ.point.map.hom.comp φ = ψ := (congrArg (fun q ↦ q.hom.comp φ) hγ).trans h₅
  have h₉ (i) : γ.point.map.hom (t.point.map.hom (y i)) = t₁.point.map.hom (y i) := by
    rw [hy, ← hψy, ← h₈, AlgHom.comp_apply]
  have hr := (γ.root_smul (φ u) (t.root δ)).symm.trans
    ((congrArg γ.root hu).trans ((DFunLike.congr_fun (congrArg (fun q ↦ q.root) hγf) δ').trans hf))
  have hu₁ : γ.point.map.hom (φ u) = 1 := (DFunLike.congr_fun h₈ u).trans hψu
  let S := (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj p.point
  exact ⟨γ, comp_eq_of_frame hc hw h hg ht he hew hγf h₈ h₉ ((one_smul S _).symm.trans
    ((congrArg (fun r : S ↦ r • γ.root (t.root δ)) hu₁).symm.trans hr))⟩

/-- **The point of the gerbe over an algebra of frames.**  Forms with values in the tensor product
of its functions with a complex are exact if those with values in the tensor products with the good
bundles of large exponent are. -/
theorem exists_functionalPoint [CharZero k] (hc : FDComod.IsComatrix (k := k) c)
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) (hw : IsGerbeChart Q W v y δ) {j a' : ℕ}
    {Q' : FrameScheme C.toTwoChartCurve c (m + j) a'} {b : SquareRootPoint L}
    {B : Restriction C b.point} {v' : Fin a' → B.family.P₀.rows c × B.family.P₁.rows c}
    {y' : Fin (Nat.card Q'.ι) → b.point.algebra} {δ' : b.root} (hb : IsGerbeChart Q' B v' y' δ')
    [Algebra.Smooth k b.point.algebra] [Module.Finite b.point.algebra (Atiyah B.family)]
    [Module.Projective b.point.algebra (Atiyah B.family)] {d : ℕ} (hd : 2 * m < d) {a₁ : ℕ}
    (ha : a' = a + n * Module.finrank k
      (C.toTwoChartCurve.A₁ ⧸ Ideal.span {C.toTwoChartCurve.s ^ j}))
    (ha₁ : a' = a₁ + n * Module.finrank k
      (C.toTwoChartCurve.A₁ ⧸ Ideal.span {C.toTwoChartCurve.s ^ (j + 1)})) :
    ∃ (z : SquareRootPoint L) (s : b ⟶ z) (t : w ⟶ z), Algebra.Smooth k z.point.algebra ∧
      (∀ {p : SquareRootPoint L} (P : Restriction C p.point) (f : b ⟶ p) (t₁ : w ⟶ p),
        f.root δ' = t₁.root δ → ∀ v₁ : Fin a₁ → P.family.P₀.rows c × P.family.P₁.rows c,
          P.family.IsFrame c (m - 1) v₁ → ∃ γ : z ⟶ p, t ≫ γ = t₁) ∧
      letI := s.point.map.hom.toRingHom.toAlgebra
      ∃ (_ : LieRingModule (Atiyah B.family) z.point.algebra)
        (_ : IsFlatConnection b.point.algebra (Atiyah B.family) z.point.algebra),
        (∀ (x : Atiyah B.family) (f g : z.point.algebra), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) ∧
        (∀ (x : Atiyah B.family) (f : w.point.algebra), ⁅x, t.point.map.hom f⁆ = 0) ∧
        ∀ (K : Type u) [AddCommGroup K] [Module b.point.algebra K]
          [LieRingModule (Atiyah B.family) K] [IsFlatConnection b.point.algebra (Atiyah B.family) K]
          (δ : Module.End b.point.algebra K) (l₀ : ℤ → ℤ → ℕ),
          (∀ (i e : ℤ) (l j : ℕ), l₀ i e ≤ l → (j : ℤ) = e + l * (a₁ + a) →
            IsFormExact (Atiyah B.family) (δ.lTensor (GoodBundle hb.isFrame
              (rootForm B hb.span_eq_top) (Ideal.span {C.toTwoChartCurve.t ^ d}) i l j))) →
              IsFormExact (Atiyah B.family) (δ.lTensor z.point.algebra) := by
  have h := exists_framedAlgebra hc hσ (surjective_cech_mono hb.surjective_cech (by omega))
    hb.isFrame (rootForm B hb.span_eq_top) hd ha ha₁ (Fin (Nat.card Q.ι))
  obtain ⟨F, _, _, _, _, _, _, T, h₀, w₀, u, y₀, hsm, hT, hw₀, hF, hkill, hu, hy₀, huniv, hex⟩ := h
  have h₁ := Q.existsUnique_point hT hw₀
  obtain ⟨x₀, hx₀, -⟩ := h₁
  have h₂ := exists_hom_of_frame hc hw B hb.span_eq_top h₀ hT hw₀ hx₀ u y₀
  obtain ⟨z, s, t, φ, Z, g, hloc, hs, hg, htv, hty, htu⟩ := h₂
  refine ⟨z, s, t, ?_, fun {p} P f t₁ hf v₁ hv₁ ↦ ?_, ?_⟩
  · let := φ.toRingHom.toAlgebra
    have : IsScalarTower k F z.point.algebra := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
    have : Algebra.Smooth F z.point.algebra :=
      .of_isLocalization_Away (∑ i, x₀ (partFunctions Q i) * y₀ i)
    exact .comp k F z.point.algebra
  · let := f.point.map.hom.toRingHom.toAlgebra
    have : IsScalarTower k b.point.algebra p.point.algebra :=
      .of_algebraMap_eq fun r ↦ (f.point.map.hom.commutes r).symm
    have h₃ := huniv (B.hom P f.point) ((W.hom P t₁.point).surjective_cech hc hw.surjective_cech)
      hv₁ ((W.hom P t₁.point).isFrame hc (surjective_cech_mono hw.surjective_cech (by omega))
        hw.isFrame) 1 fun i ↦ t₁.point.map.hom (y i)
    obtain ⟨ψ, e, he, hew, hψu, hψy⟩ := h₃
    exact exists_comp_eq_of_frame hc hw h₀ hs.symm hg hx₀ hloc htv hty htu hf
      (ψ := ψ.restrictScalars k) (AlgHom.ext fun r ↦ (ψ.commutes r).symm) he hew hψu hψy
  · let := φ.toRingHom.toAlgebra
    let := s.point.map.hom.toRingHom.toAlgebra
    have : IsScalarTower b.point.algebra F z.point.algebra :=
      .of_algebraMap_eq fun r ↦ (DFunLike.congr_fun hs r).symm
    have : IsScalarTower k b.point.algebra z.point.algebra :=
      .of_algebraMap_eq fun r ↦ (s.point.map.hom.commutes r).symm
    have hz (x : Atiyah B.family) : ⁅x, ∑ i, x₀ (partFunctions Q i) * y₀ i⁆ = 0 := by
      obtain ⟨x', hx, -, hxw⟩ := hkill x
      rw [lie_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hF, hy₀, mul_zero, add_zero, ← hx, base_eq_zero_of_isPoint hc hT hw₀ hx₀ hxw, zero_mul]
    have h₃ := exists_invert (A := b.point.algebra) (L := Atiyah B.family) (C := F) hF hz
      z.point.algebra
    obtain ⟨_, _, hG, hFG, hexG⟩ := h₃
    refine ⟨inferInstance, inferInstance, hG, fun x f ↦ ?_,
      fun K _ _ _ _ δ l₀ hK ↦ hexG (hex K δ l₀ hK)⟩
    obtain ⟨x', hx, hxx', hxw⟩ := hkill x
    obtain ⟨D, hD, -⟩ := exists_linearMap_eq_lie hG x
    exact (hD _).symm.trans (derivation_eq_zero_of_frame hc hw hb.span_eq_top hs.symm hg htv htu hty
      hxx' hxw ((hx u).trans ((hu x).trans (Algebra.smul_def _ _))) (fun i ↦ (hx _).trans (hy₀ x i))
      (fun f g ↦ by simp only [hD, hG]) (fun f ↦ by rw [hD, hx]; exact (hFG x f).symm) f)

end SatakeTheory.CoarseFunctor.Detection
