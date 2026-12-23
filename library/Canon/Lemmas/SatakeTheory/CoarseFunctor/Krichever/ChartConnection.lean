import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenPair
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Charts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.MovedPoints

/-!
# Connections from derivations on two charts

Let `X` be covered by two open charts with étale coordinates and let a torsor on `X × Spec R` be
given on the charts by affine torsors with equivariant derivations over the vector fields of the
coordinates, whose restrictions to the overlap are proportional with invertible factors. Then the
torsor has a connection along `X` with these derivations.

## Main results

* `SatakeTheory.CoarseFunctor.Krichever.exists_connection_of_isOpenPair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst)
open BeilinsonDrinfeldGrassmannian (IsOpenPair)
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (IsDisplacement coordinate)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Krichever

/-- An algebra map moved by a multiple of square zero of a derivation. -/
theorem exists_algHom_add {k A T : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing T]
    [Algebra k T] (δ : Derivation k A A) (F : A →ₐ[k] T) {e : T} (he : e * e = 0) :
    ∃ G : A →ₐ[k] T, ∀ a, G a = F a + e * F (δ a) :=
  ⟨AlgHom.ofLinearMap (F.toLinearMap + LinearMap.mulLeft k e ∘ₗ F.toLinearMap ∘ₗ (δ : A →ₗ[k] A))
    (by simp) fun a b => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
        map_mul]
      linear_combination (-(F (δ a) * F (δ b))) * he, fun _ => rfl⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A] {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- Maps into the product of an open chart with the parameters are determined by their points. -/
theorem mono_prodChart (R : Type u) [CommRing R] [Algebra k R]
    (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) [Mono j] : Mono (prodChart j R) := by
  refine ⟨fun a b h => (isPullback_prodChart j R).hom_ext h ?_⟩
  rw [← cancel_mono j, Category.assoc, Category.assoc, ← (isPullback_prodChart j R).w,
    reassoc_of% h]

variable {r : AffineRestriction P (prodChart j R)} {δ : Derivation k r.torsor.A r.torsor.A}
  {T : Type u} [CommRing T] [Algebra k T]

/-- Maps out of the restriction to an open chart are determined by their points. -/
theorem algHom_ext_of_mono [Mono j] {F G : r.torsor.A →ₐ[k] T}
    (h : algHomEquivSpec F ≫ r.point = algHomEquivSpec G ≫ r.point) : F = G := by
  have := mono_prodChart R j
  refine r.algHom_ext h (algHomEquivSpec.injective ((cancel_mono (prodChart j R)).1 ?_))
  rw [← ConnectionAlongFst.algHomEquivSpec_point_proj, h,
    ConnectionAlongFst.algHomEquivSpec_point_proj]

/-- **Displacements of a point are determined by their points of the base.** -/
theorem eq_of_isDisplacement [Mono j] {z u : R ⊗[k] A} (hu : IsUnit u)
    (hz : δ (algebraMap _ _ z) = algebraMap _ _ u)
    {p x x' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (h : IsDisplacement r δ p x)
    (h' : IsDisplacement r δ p x') (hx : x ≫ P.proj = x' ≫ P.proj) : x = x' := by
  obtain ⟨F, G, e, rfl, rfl, he, hG⟩ := h
  obtain ⟨F', G', e', hF, rfl, he', hG'⟩ := h'
  obtain rfl := algHom_ext_of_mono hF
  have := mono_prodChart R j
  have hb := algHomEquivSpec.injective ((cancel_mono (prodChart j R)).1
    ((ConnectionAlongFst.algHomEquivSpec_point_proj r G).symm.trans
      (hx.trans (ConnectionAlongFst.algHomEquivSpec_point_proj r G'))))
  have hzz : G (algebraMap _ _ z) = G' (algebraMap _ _ z) := DFunLike.congr_fun hb z
  have hee : e = e' := by
    rw [hG, hG', hz, add_right_inj] at hzz
    exact ((hu.map (algebraMap (R ⊗[k] A) r.torsor.A)).map F').mul_right_cancel hzz
  rw [show G = G' from AlgHom.ext fun a => by rw [hG, hG', hee]]

/-- **A displacement over a smaller chart is one for the restricted derivation.** -/
theorem isDisplacement_restrict {A' : Type u} [CommRing A'] [Algebra k A'] [Mono j]
    {j' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X} {r' : AffineRestriction P (prodChart j' R)}
    {δ' : Derivation k r'.torsor.A r'.torsor.A} {ψ : R ⊗[k] A →ₐ[k] R ⊗[k] A'}
    {φ : AffineTorsor.Hom ψ r.torsor r'.torsor}
    (hφ : algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point) {g : R ⊗[k] A'} (hg : IsUnit g)
    (hres : φ.IsRestriction g δ δ') {p x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
    (h : IsDisplacement r δ p x) {w : R ⊗[k] A' →ₐ[k] T}
    (hw : p ≫ P.proj = algHomEquivSpec w ≫ prodChart j' R) : IsDisplacement r' δ' p x := by
  obtain ⟨F, G, e, rfl, rfl, he, hG⟩ := h
  obtain ⟨F', hF', -⟩ := r'.exists_algHom _ w hw
  have hpt : ∀ f : r'.torsor.A →ₐ[k] T,
      algHomEquivSpec (f.comp φ.toAlgHom) ≫ r.point = algHomEquivSpec f ≫ r'.point := fun f => by
    rw [algHomEquivSpec_comp_assoc, hφ]
  have hF : F'.comp φ.toAlgHom = F := algHom_ext_of_mono ((hpt F').trans hF')
  obtain ⟨g', hg'⟩ := hg.exists_right_inv
  have hgg : F' (algebraMap _ _ g') * F' (algebraMap _ _ g) = 1 := by
    rw [← map_mul, ← map_mul, mul_comm, hg', map_one, map_one]
  have he' : (e * F' (algebraMap _ _ g')) * (e * F' (algebraMap _ _ g')) = 0 := by
    rw [mul_mul_mul_comm, he, zero_mul]
  obtain ⟨G', hG'⟩ := exists_algHom_add δ' F' he'
  refine ⟨F', G', _, hF', (hpt G').symm.trans (congrArg (algHomEquivSpec · ≫ r.point)
    (AlgHom.ext fun a => ?_)), he', hG'⟩
  have hFa : ∀ b, F' (φ.toAlgHom b) = F b := DFunLike.congr_fun hF
  rw [AlgHom.comp_apply, hG', hres, map_mul, hFa, hFa, hG]
  linear_combination (e * F (δ a)) * hgg

/-- A point of the product over a chart of the first factor is one of the chart of the product. -/
theorem exists_algHom_prodChart_of_fst
    {w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (h : ∃ f : A →ₐ[k] T, algHomEquivSpec f ≫ j = w ≫ fst _ _) :
    ∃ u : R ⊗[k] A →ₐ[k] T, algHomEquivSpec u ≫ prodChart j R = w := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨u, hu⟩ := algHomEquivSpec.surjective
    ((isPullback_prodChart j R).lift w (algHomEquivSpec f) hf.symm)
  exact ⟨u, by rw [hu, IsPullback.lift_fst]⟩

variable (r) in
/-- Near every point of the spectrum of values over a chart a point of the torsor is one of the
restriction to the chart. -/
theorem exists_algHom_point_away [IsOpenImmersion j.left]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (q : PrimeSpectrum T)
    (hq : (p ≫ P.proj ≫ fst _ _).left q ∈ Set.range j.left) :
    ∃ s : T, s ∉ q.asIdeal ∧ ∃ F : r.torsor.A →ₐ[k] Localization.Away s,
      algHomEquivSpec F ≫ r.point =
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫ p := by
  obtain ⟨s, hs, f, hf⟩ := DeRhamCrystal.exists_away j _ q hq
  obtain ⟨u, hu⟩ := exists_algHom_prodChart_of_fst (R := R) (j := j)
    (w := algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫ p ≫ P.proj)
    ⟨f, by simpa only [Category.assoc] using hf⟩
  obtain ⟨F, hF, -⟩ := r.exists_algHom _ u (by rw [hu, Category.assoc])
  exact ⟨s, hs, F, hF⟩

variable [IsSeparated X.hom]

section Existence

variable [Algebra (Polynomial k) A] [IsScalarTower k (Polynomial k) A]
  [Algebra.FormallyEtale (Polynomial k) A] {D : Derivation k A A}

/-- **Near every point of the spectrum of values over a chart displacements exist.** -/
theorem exists_isDisplacement_away [IsOpenImmersion j.left]
    (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ)
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)))
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : p ≫ P.proj = c ≫ firstSnd X ▷ _)
    (q : PrimeSpectrum T) (hq : (p ≫ P.proj ≫ fst _ _).left q ∈ Set.range j.left) :
    ∃ s : T, s ∉ q.asIdeal ∧
      ∃ z : (Spec (.of (Localization.Away s))).asOver (Spec (.of k)) ⟶ P.tot,
        z ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫
          c ≫ firstFst X ▷ _ ∧
        IsDisplacement r δ
          (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫ p) z := by
  have : Mono j.left := inferInstance
  obtain ⟨s, hs, F, hF⟩ := exists_algHom_point_away r p q hq
  set ℓ := algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s))
  have hu : (ℓ ≫ c) ≫ firstSnd X ▷ _ = (algHomEquivSpec F ≫ r.point) ≫ P.proj := by
    rw [hF, Category.assoc, Category.assoc, hp]
  have hclose := isClose_firstOver ((ℓ ≫ c) ≫ fst _ _)
  obtain ⟨v, hv⟩ := exists_algHom_prodChart_of_fst (R := R) (j := j)
    (w := (ℓ ≫ c) ≫ firstFst X ▷ _) (by
      rw [Category.assoc (ℓ ≫ c), whiskerRight_fst, ← Category.assoc (ℓ ≫ c)]
      refine hclose.exists_comp_eq j ⟨(F.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A)).comp
        Algebra.TensorProduct.includeRight, ?_⟩
      rw [algHomEquivSpec_comp_assoc, ← prodChart_fst j R, ← Category.assoc,
        ← ConnectionAlongFst.algHomEquivSpec_point_proj, ← hu]
      simp only [Category.assoc, whiskerRight_fst])
  obtain ⟨G, e, he, -, hG, hGv⟩ := LanglandsSpectral.exists_displaced hD hδ hu hv.symm
  refine ⟨s, hs, algHomEquivSpec G ≫ r.point, ?_, F, G, e, hF, rfl, he, hG⟩
  rw [ConnectionAlongFst.algHomEquivSpec_point_proj, hGv, hv, Category.assoc]

end Existence

section TwoCharts

variable {A₀ A₁ L : Type u} [CommRing A₀] [Algebra k A₀] [CommRing A₁] [Algebra k A₁]
  [CommRing L] [Algebra k L] [Algebra (Polynomial k) A₀] [IsScalarTower k (Polynomial k) A₀]
  [Algebra.FormallyEtale (Polynomial k) A₀] [Algebra (Polynomial k) A₁]
  [IsScalarTower k (Polynomial k) A₁] [Algebra.FormallyEtale (Polynomial k) A₁]
  {j₀ : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X} {j₁ : (Spec (.of A₁)).asOver (Spec (.of k)) ⟶ X}
  {i₀ : A₀ →ₐ[k] L} {i₁ : A₁ →ₐ[k] L} {D₀ : Derivation k A₀ A₀} {D₁ : Derivation k A₁ A₁}
  {r₀ : AffineRestriction P (prodChart j₀ R)} {r₁ : AffineRestriction P (prodChart j₁ R)}
  {δ₀ : Derivation k r₀.torsor.A r₀.torsor.A} {δ₁ : Derivation k r₁.torsor.A r₁.torsor.A}
  {r : AffineRestriction P (prodChart (algHomEquivSpec i₀ ≫ j₀) R)}
  {δ : Derivation k r.torsor.A r.torsor.A} {ψ₀ : R ⊗[k] A₀ →ₐ[k] R ⊗[k] L}
  {ψ₁ : R ⊗[k] A₁ →ₐ[k] R ⊗[k] L} {φ₀ : AffineTorsor.Hom ψ₀ r₀.torsor r.torsor}
  {φ₁ : AffineTorsor.Hom ψ₁ r₁.torsor r.torsor} {g₀ g₁ : R ⊗[k] L}

omit [IsScalarTower k (Polynomial k) A₀] [Algebra.FormallyEtale (Polynomial k) A₀]
  [Algebra (Polynomial k) A₁] [IsScalarTower k (Polynomial k) A₁]
  [Algebra.FormallyEtale (Polynomial k) A₁] [IsSeparated X.hom] in
/-- **Displacements of a point in two charts are determined by their points of the base.** -/
theorem eq_of_isDisplacement_of_isDisplacement [Mono j₀] [Mono j₁]
    (hi : IsPullback (algHomEquivSpec i₀) (algHomEquivSpec i₁) j₀ j₁)
    (hD₀ : D₀ (algebraMap (Polynomial k) A₀ Polynomial.X) = 1)
    (hδ₀ : r₀.torsor.IsConnectionOver (baseDerivation R D₀) δ₀)
    (hφ₀ : algHomEquivSpec φ₀.toAlgHom ≫ r₀.point = r.point)
    (hφ₁ : algHomEquivSpec φ₁.toAlgHom ≫ r₁.point = r.point) (hg₀ : IsUnit g₀) (hg₁ : IsUnit g₁)
    (h₀ : φ₀.IsRestriction g₀ δ₀ δ) (h₁ : φ₁.IsRestriction g₁ δ₁ δ)
    {p x x' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (h : IsDisplacement r₀ δ₀ p x)
    (h' : IsDisplacement r₁ δ₁ p x') (hx : x ≫ P.proj = x' ≫ P.proj) : x = x' := by
  have : Mono (algHomEquivSpec i₀) := ⟨fun a b hab => hi.hom_ext hab (by
    rw [← cancel_mono j₁, Category.assoc, Category.assoc, ← hi.w, reassoc_of% hab])⟩
  have : Mono (algHomEquivSpec i₀ ≫ j₀) := mono_comp _ _
  obtain ⟨w, hw⟩ : ∃ w : R ⊗[k] L →ₐ[k] T,
      algHomEquivSpec w ≫ prodChart (algHomEquivSpec i₀ ≫ j₀) R = p ≫ P.proj := by
    obtain ⟨F, -, -, hF, -⟩ := h
    obtain ⟨F', -, -, hF', -⟩ := h'
    have e := congrArg (· ≫ P.proj ≫ fst _ _) (hF.trans hF'.symm)
    simp only [← Category.assoc, ConnectionAlongFst.algHomEquivSpec_point_proj] at e
    simp only [Category.assoc, prodChart_fst, ← algHomEquivSpec_comp_assoc] at e
    obtain ⟨f, hf⟩ := algHomEquivSpec.surjective (hi.lift _ _ e)
    refine exists_algHom_prodChart_of_fst ⟨f, ?_⟩
    rw [← hF, ConnectionAlongFst.algHomEquivSpec_point_proj, hf, IsPullback.lift_fst_assoc,
      Category.assoc, prodChart_fst, algHomEquivSpec_comp_assoc]
  refine eq_of_isDisplacement (z := ψ₀ (coordinate R A₀)) hg₀ ?_
    (isDisplacement_restrict hφ₀ hg₀ h₀ h hw.symm)
    (isDisplacement_restrict hφ₁ hg₁ h₁ h' hw.symm) hx
  rw [← φ₀.map_algebraMap, h₀, hδ₀.apply_algebraMap]
  simp [hD₀, ← Algebra.TensorProduct.one_def]

/-- **Equivariant derivations over the vector fields of two charts that agree on the overlap are
those of a connection.** -/
theorem exists_connection_of_isOpenPair (hj : IsOpenPair j₀ j₁)
    (hi : IsPullback (algHomEquivSpec i₀) (algHomEquivSpec i₁) j₀ j₁)
    (hD₀ : D₀ (algebraMap (Polynomial k) A₀ Polynomial.X) = 1)
    (hD₁ : D₁ (algebraMap (Polynomial k) A₁ Polynomial.X) = 1)
    (hδ₀ : r₀.torsor.IsConnectionOver (baseDerivation R D₀) δ₀)
    (hδ₁ : r₁.torsor.IsConnectionOver (baseDerivation R D₁) δ₁)
    (hφ₀ : algHomEquivSpec φ₀.toAlgHom ≫ r₀.point = r.point)
    (hφ₁ : algHomEquivSpec φ₁.toAlgHom ≫ r₁.point = r.point) (hg₀ : IsUnit g₀) (hg₁ : IsUnit g₁)
    (h₀ : φ₀.IsRestriction g₀ δ₀ δ) (h₁ : φ₁.IsRestriction g₁ δ₁ δ) :
    ∃ C : P.ConnectionAlongFst, C.HasDerivation r₀ δ₀ ∧ C.HasDerivation r₁ δ₁ := by
  have := hj.left
  have := hj.right
  have : Mono j₀ := Over.mono_of_mono_left j₀
  have : Mono j₁ := Over.mono_of_mono_left j₁
  have hu₀ : δ₀ (algebraMap (R ⊗[k] A₀) _ (coordinate R A₀)) = algebraMap (R ⊗[k] A₀) _ 1 := by
    rw [hδ₀.apply_algebraMap]
    simp [hD₀, ← Algebra.TensorProduct.one_def]
  have hu₁ : δ₁ (algebraMap (R ⊗[k] A₁) _ (coordinate R A₁)) = algebraMap (R ⊗[k] A₁) _ 1 := by
    rw [hδ₁.apply_algebraMap]
    simp [hD₁, ← Algebra.TensorProduct.one_def]
  obtain ⟨e, he, hC⟩ := exists_pullbackIso_of_moved_locally (d := firstDiag X ▷ _)
    SchemeTorsor.firstDiag_whisker_snd SchemeTorsor.firstDiag_whisker_fst
    (fun T _ _ p x => IsDisplacement r₀ δ₀ p x ∨ IsDisplacement r₁ δ₁ p x)
    (fun T _ _ c p hp q => by
      rcases hj.covers ((p ≫ P.proj ≫ fst _ _).left q) with hq | hq
      · obtain ⟨s, hs, z, hz, h⟩ := exists_isDisplacement_away hD₀ hδ₀ c p hp q hq
        exact ⟨s, hs, z, hz, .inl h⟩
      · obtain ⟨s, hs, z, hz, h⟩ := exists_isDisplacement_away hD₁ hδ₁ c p hp q hq
        exact ⟨s, hs, z, hz, .inr h⟩)
    (fun h φ => h.imp (·.comp φ) (·.comp φ))
    (fun h g => h.imp (IsDisplacement.act hδ₀.isEquivariant · g)
      (IsDisplacement.act hδ₁.isEquivariant · g))
    (fun h h' hx => by
      rcases h with h | h <;> rcases h' with h' | h'
      · exact eq_of_isDisplacement isUnit_one hu₀ h h' hx
      · exact eq_of_isDisplacement_of_isDisplacement hi hD₀ hδ₀ hφ₀ hφ₁ hg₀ hg₁ h₀ h₁ h h' hx
      · exact (eq_of_isDisplacement_of_isDisplacement hi hD₀ hδ₀ hφ₀ hφ₁ hg₀ hg₁ h₀ h₁ h' h
          hx.symm).symm
      · exact eq_of_isDisplacement isUnit_one hu₁ h h' hx)
    fun T _ _ p q => by
      rcases hj.covers ((p ≫ P.proj ≫ fst _ _).left q) with hq | hq
      · obtain ⟨s, hs, F, hF⟩ := exists_algHom_point_away r₀ p q hq
        exact ⟨s, hs, .inl ⟨F, F, 0, hF, hF, zero_mul 0, fun a => by simp⟩⟩
      · obtain ⟨s, hs, F, hF⟩ := exists_algHom_point_away r₁ p q hq
        exact ⟨s, hs, .inr ⟨F, F, 0, hF, hF, zero_mul 0, fun a => by simp⟩⟩
  exact ⟨⟨e, he⟩, fun T _ _ F G e₀ he₀ hG c hp hc =>
      hC T c _ _ hp hc.symm (.inl ⟨F, G, e₀, rfl, rfl, he₀, hG⟩),
    fun T _ _ F G e₀ he₀ hG c hp hc =>
      hC T c _ _ hp hc.symm (.inr ⟨F, G, e₀, rfl, rfl, he₀, hG⟩)⟩

end TwoCharts

end SatakeTheory.CoarseFunctor.Krichever

end
