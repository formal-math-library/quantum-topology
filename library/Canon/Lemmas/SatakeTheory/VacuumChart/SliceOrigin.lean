import Canon.Lemmas.SatakeTheory.VacuumChart.Slice
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusSectionPoints

/-!
# The atlas of exponentials and its origin

Products of exponentials are an atlas of the bundles with fixed torus bundle. It maps to the bundle
induced from the torus bundle at the origin alone, there by the given map of families.

## Main result

* `SatakeTheory.CoarseFunctor.exists_bundlePoint_origin`
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open RightComodule HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan
open AlgebraicGeometry.SplitTorus PositiveGradedBialgebra LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong)
open LanglandsStatement.BunUnipotentPoint (IsTorusSection ofField)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

attribute [local instance] BunUnipotentPoint.IsTorusSection.finitePresentation_torus

universe u

namespace SatakeTheory.CoarseFunctor

/-- A composite of maps of torsors that fixes a section is the identity. -/
private theorem apply_eq_of_section {k H B B' B'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B'']
    {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} {T'' : AffineTorsor k H B''}
    {φ : B →ₐ[k] B'} {φ' : B' →ₐ[k] B''} {φ'' : B'' →ₐ[k] B} (f : AffineTorsor.Hom φ T T')
    (f' : AffineTorsor.Hom φ' T' T'') (f'' : AffineTorsor.Hom φ'' T'' T)
    (hφ : ∀ b, φ'' (φ' (φ b)) = b) (s : T.A →ₐ[B] B)
    (hs : ∀ a, s (f''.toAlgHom (f'.toAlgHom (f.toAlgHom a))) = s a) (a : T) :
    f''.toAlgHom (f'.toAlgHom (f.toAlgHom a)) = a :=
  DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (AffineTorsor.Hom.ext_of_section s
    (f := (f''.comp f' (χ := φ''.comp φ') fun _ ↦ rfl).comp f (χ := AlgHom.id k B)
      fun b ↦ (hφ b).symm) (g := .id T) hs)) a

/-- A section of a reduction as a point of the bundle. -/
private theorem over₀_reduction {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H']
    [Algebra.FinitePresentation k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
    [Algebra k R] {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {T : TwoChartTorsor H C.toTwoChartCurve R} {U : TwoChartTorsor H' C.toTwoChartCurve R}
    {q₀ : T.P₀.torsor.tot ⟶ E.tot} {q₁ : T.P₁.torsor.tot ⟶ E.tot}
    {z₀ : U.P₀.torsor.tot ⟶ Z.tot} {z₁ : U.P₁.torsor.tot ⟶ Z.tot}
    {z : LanglandsSpectral.TorsorMapAlong π Z E} {r : FamilyAlong π T U}
    (hr : IsRealisationAlong q₀ q₁ z₀ z₁ z r)
    {γ : H →ₐ[k] R ⊗[k] C.toTwoChartCurve.A} {Φ : T.Frame γ}
    {γ' : H' →ₐ[k] R ⊗[k] C.toTwoChartCurve.A} {Φ' : U.Frame γ'}
    (h : ∀ a, Φ.over₀ a = Φ'.over₀ (r.hom.toAlgHom a)) :
    algHomEquivSpec (Φ.over₀.restrictScalars k) ≫ T.ι₀.specMap ≫ q₀ =
      (algHomEquivSpec (Φ'.over₀.restrictScalars k) ≫ U.ι₀.specMap ≫ z₀) ≫ z.hom := by
  have h₁ : (algHomEquivSpec (Φ.over₀.restrictScalars k) : _ ⟶ T.P.torsor.tot) =
      (algHomEquivSpec (Φ'.over₀.restrictScalars k) : _ ⟶ U.P.torsor.tot) ≫
        r.hom.torsorMapAlong.hom :=
    (congrArg algHomEquivSpec (AlgHom.ext h)).trans (algHomEquivSpec_comp _ _)
  have h₂ : r.hom.torsorMapAlong.hom ≫ T.ι₀.specMap =
      U.ι₀.specMap ≫ r.hom₀.torsorMapAlong.hom :=
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg _ r.comm₀).trans (algHomEquivSpec_comp _ _))
  have h₃ : r.hom₀.torsorMapAlong.hom ≫ q₀ = z₀ ≫ z.hom := hr.comm₀
  have h₄ : r.hom.torsorMapAlong.hom ≫ T.ι₀.specMap ≫ q₀ = (U.ι₀.specMap ≫ z₀) ≫ z.hom := by
    rw [reassoc_of% h₂, h₃, Category.assoc]
  exact (congrArg (· ≫ T.ι₀.specMap ≫ q₀) h₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (algHomEquivSpec (Φ'.over₀.restrictScalars k) ≫ ·) h₄).trans
      (Category.assoc _ _ _).symm))

section Frame

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {D : TwoChartCover X.hom}
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))

/-- A map of bundles that takes sections to sections is a map of families that does so. -/
private theorem over₀_hom {y y' : BunUnipotentPoint P X F} (m : y ⟶ y')
    (W : Restriction (H := H) D y.groupPoint) (W' : Restriction (H := H) D y'.groupPoint)
    {x : (c.frame y.borel.algebra).piece₀ ⟶ y.borel.torsor.tot}
    {x' : (c.frame y'.borel.algebra).piece₀ ⟶ y'.borel.torsor.tot}
    (hx : x' ≫ m.borel.torsor.hom = (c.frameMap m.borel.map).map₀ ≫ x)
    {γ : H →ₐ[k] y.borel.algebra ⊗[k] D.toTwoChartCurve.A}
    {γ' : H →ₐ[k] y'.borel.algebra ⊗[k] D.toTwoChartCurve.A} {Φ : W.family.Frame γ}
    (hΦ : algHomEquivSpec (Φ.over₀.restrictScalars k) ≫ W.family.ι₀.specMap ≫ W.map₀ =
      chartSwap _ _ ≫ (c.frame y.borel.algebra).res₀ ≫ x ≫ y.toGroup)
    {Φ' : W'.family.Frame γ'}
    (hΦ' : algHomEquivSpec (Φ'.over₀.restrictScalars k) ≫ W'.family.ι₀.specMap ≫ W'.map₀ =
      chartSwap _ _ ≫ (c.frame y'.borel.algebra).res₀ ≫ x' ≫ y'.toGroup) (a : W.family.P) :
    Φ'.over₀ ((W.hom W' m.group).map a) =
      Algebra.TensorProduct.map m.group.map.hom (.id k D.toTwoChartCurve.A) (Φ.over₀ a) := by
  have h₁ := (AffineTorsor.Hom.specMap_comm_iff W.family.ι₀ (W.hom W' m.group).homOverlap
    (W.hom W' m.group).hom₀ W'.family.ι₀).1 (W.hom W' m.group).comm₀
  have h₂ := (W.hom_spec W' m.group).1
  have h₃ : (W.hom W' m.group).homOverlap.specMap ≫ W.family.ι₀.specMap ≫ W.map₀ =
      W'.family.ι₀.specMap ≫ W'.map₀ ≫ m.group.torsor.hom :=
    ((reassoc_of% h₁) W.map₀).trans (congrArg (W'.family.ι₀.specMap ≫ ·) h₂)
  have h₄ := chartSwap_chartFunctor (chartAlg X.hom (D.U₀ ⊓ D.U₁)) m.borel.map
  have h₅ := (c.frameMap m.borel.map).res₀_map
  have h₆ : (chartSwap (chartAlg X.hom (D.U₀ ⊓ D.U₁)) y'.borel.algebra ≫
      (c.frame y'.borel.algebra).res₀ ≫ x' ≫ y'.toGroup) ≫ m.group.torsor.hom =
        algHomEquivSpec (Algebra.TensorProduct.map m.borel.map.hom (.id k _)) ≫
          chartSwap _ _ ≫ (c.frame y.borel.algebra).res₀ ≫ x ≫ y.toGroup := by
    simp only [Category.assoc]
    rw [← m.hom_toGroup, reassoc_of% hx, reassoc_of% h₅, reassoc_of% h₄]
  refine AffineTorsor.section_apply (k := k) (H := H) (W.hom W' m.group).homOverlap
    (W.family.ι₀.isBaseChange.comp W.isRealisation.isBaseChange₀) ?_ a
  refine (congrArg (algHomEquivSpec (Φ'.over₀.restrictScalars k) ≫ ·) h₃).trans ?_
  refine ((reassoc_of% hΦ') m.group.torsor.hom).trans (h₆.trans ?_)
  exact congrArg₂ (fun f g ↦ algHomEquivSpec (Algebra.TensorProduct.map (CommAlgCat.Hom.hom f)
    (.id k (chartAlg X.hom (D.U₀ ⊓ D.U₁)))) ≫ g) m.group_map.symm hΦ.symm

open scoped MonObj in
omit [Algebra.FinitePresentation k H] in
/-- A section over the torus bundle gives sections on the charts, with those of the torus bundle. -/
private theorem exists_torusFrame (hc₀ : c.chart₀ = chartι D.isAffineOpen₀)
    (hc₁ : c.chart₁ = chartι D.isAffineOpen₁) {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.productHom) (hρ : ∀ f, P.productHom (ρ f) = f ⊗ₜ[k] 1)
    {E : SchemeTorsor P.borelGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
    {u : E.tot ⟶ F.tot} {hu : InducesTorusTorsor (fst X _) E F u}
    {G : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
    {w : E.tot ⟶ G.tot} {hw : InducesGroupTorsor (𝟙 _) E G w}
    {s : (ofField hu hw).torusTorsor.tot ⟶ E.tot} (hs : IsTorusSection s)
    (B : Restriction (H := AddMonoidAlgebra k Λ) D ⟨.of k k, (ofField hu hw).torusTorsor⟩) :
    ∃ (t₀ t₁ : _) (Φ : B.family.Frame
        (TwoChartTorsor.torusTransition (C := D.toTwoChartCurve) c.point)),
      algHomEquivSpec (Φ.over₀.restrictScalars k) ≫ B.family.ι₀.specMap ≫ B.map₀ =
        chartSwap _ _ ≫ (c.frame (.of k k)).res₀ ≫ t₀ ∧
      (c.frame (.of k k)).IsTransition (borelProjection ρ) P.torusInclusion P.radicalInclusion E u
        (t₀ ≫ s) (t₁ ≫ s) (radicalPoint _ 1) := by
  obtain ⟨t₀, t₁, h₀, h₁, ht, he⟩ := hs.exists_isTransition hinj hρ (c.frame (.of k k))
  have hp : chartSwap _ (.of k k) ≫ (c.frame (.of k k)).point =
      algHomEquivSpec (TwoChartTorsor.torusTransition (C := D.toTwoChartCurve) c.point) :=
    chartSwap_charPoint (chartAlg X.hom (D.U₀ ⊓ D.U₁)) (.of k k) c.point
  obtain ⟨Φ, hΦ⟩ := exists_frame_of_sections c hc₀ hc₁ B h₀ h₁ ht hp
  exact ⟨t₀, t₁, Φ, hΦ, by rw [map_one]; exact he⟩

end Frame

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  (hG : IsReductive k H) {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  (D : TwoChartCover X.hom)
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)
  {E₀ : SchemeTorsor P.toBorelTorus.borelGroup
    (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))} {u₀ : E₀.tot ⟶ F.tot}
  (hu₀ : InducesTorusTorsor (fst X _) E₀ F u₀)
  {G₀ : SchemeTorsor P.toBorelTorus.ambientGroup
    (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))} {w₀ : E₀.tot ⟶ G₀.tot}
  (hw₀ : InducesGroupTorsor (𝟙 _) E₀ G₀ w₀)
  {s₀ : (ofField hu₀ hw₀).torusTorsor.tot ⟶ E₀.tot} (hs₀ : IsTorusSection s₀)
  (A₀ : Restriction (H := H) D ⟨.of k k, G₀⟩)
  (B₀ : Restriction (H := AddMonoidAlgebra k Λ) D ⟨.of k k, (ofField hu₀ hw₀).torusTorsor⟩)
  {r₀ : FamilyAlong P.torus A₀.family B₀.family}
  (hr₀ : IsRealisationAlong A₀.map₀ A₀.map₁ B₀.map₀ B₀.map₁ hs₀.toGroup r₀)
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hc₀ hc₁ hr₀ in
/-- **The atlas of exponentials** has the bundle induced from the torus bundle at its origin, and
maps to it there alone. -/
theorem exists_bundlePoint_origin {r : ℕ} {χ : Fin r → Λ} (hχ : ∀ i, -χ i ∈ P.positiveRoots)
    (hχ₀ : ∀ i, χ i ≠ 0) {v : Fin r → A₀.family.P.rows fun i j ↦ antipode k (d j i)}
    (hv : ∀ i, v i ∈ weightRows r₀.hom _ (χ i))
    (hbasis : ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₀.hom _ ψ, ∃! a : Fin r → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (A₀.family.cech _ 0))
    {T' : TwoChartTorsor H D.toTwoChartCurve (MvPolynomial (Fin r) k)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) A₀.family T')
    {η : Fin r → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r₀ hd (hχ₀ i) (hv i)).1 a)) :
    ∃ (E : SchemeTorsor P.toBorelTorus.borelGroup
        (X ⊗ affineBase (.of k (MvPolynomial (Fin r) k))))
      (u : E.tot ⟶ F.tot) (hu : InducesTorusTorsor (fst X _) E F u)
      (G : SchemeTorsor P.toBorelTorus.ambientGroup
        (X ⊗ affineBase (.of k (MvPolynomial (Fin r) k))))
      (w : E.tot ⟶ G.tot) (hw : InducesGroupTorsor (𝟙 _) E G w)
      (W : Restriction (H := H) D ⟨.of k (MvPolynomial (Fin r) k), G⟩)
      (h : TwoChartTorsor.Hom (AlgHom.id k (MvPolynomial (Fin r) k))
        (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) W.family),
      let a₀ : BunUnipotentPoint P.toBorelTorus X F :=
        ⟨⟨.of k (MvPolynomial (Fin r) k), E⟩, u, hu, G, w, hw⟩
      (∃ f₀ : a₀ ⟶ ofField hu₀ hw₀, (∀ i, f₀.borel.map.hom (.X i) = 0) ∧
        ∀ x, (W.hom A₀ f₀.group).map (h.map (j.map x)) = x) ∧
      (∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f f' : a₀ ⟶ y),
        (∀ i, f'.borel.map.hom (.X i) = 0) → ∀ i, f.borel.map.hom (.X i) = 0) ∧
      (∃ N : ℕ, (∀ deg : Λ →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < deg α) →
          N = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg)) ∧
        ∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
          (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
            ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
              ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      ∀ ψ l, HasRootFunctionals c ψ l → ∃ value : Fin r → k,
        (∀ i, value i ≠ 0 → ∃ h : -χ i ∈ P.simpleRoots, l ⟨_, h⟩ ≠ 0) ∧
          (∀ α, l α ≠ 0 → ∃ i, -χ i = α ∧ value i ≠ 0) ∧
            lineValue ψ a₀ = ∑ i, value i • (.X i : MvPolynomial (Fin r) k) := by
  classical
  obtain ⟨_, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨t₀, t₁, F₀, hF₀, he⟩ := exists_torusFrame c hc₀ hc₁ hinj hρ hs₀ B₀
  obtain ⟨F₁, hF₁⟩ := TwoChartTorsor.Frame.exists_ofReduction r₀ F₀
  obtain ⟨E, u, hu, G, w, hw, W, h, x, ⟨γ, F', hF', hh⟩, horigin, honly, hN, hψ⟩ :=
    exists_slicePoint_section hG D c hc₀ hc₁ r₀ F₀ hd hρ hχ hχ₀ hv hbasis j hη
  obtain ⟨f₀, hf₀, hx⟩ := horigin (y := ofField hu₀ hw₀) he
    (CommAlgCat.ofHom (MvPolynomial.aeval 0)) (by simp)
  refine ⟨E, u, hu, G, w, hw, W, h, ⟨f₀, fun i ↦ by rw [hf₀]; simp, ?_⟩, honly, hN, hψ⟩
  have h₁ : (chartSwap _ _ ≫ (c.frame (.of k k)).res₀ ≫ t₀) ≫ s₀ ≫ w₀ =
      chartSwap _ _ ≫ (c.frame (.of k k)).res₀ ≫ (t₀ ≫ s₀) ≫ w₀ := by simp only [Category.assoc]
  have h₂ := over₀_hom c f₀ W A₀ hx hF' (Φ' := F₁)
    ((over₀_reduction hr₀ hF₁).trans ((congrArg (· ≫ s₀ ≫ w₀) hF₀).trans h₁))
  have h₃ (z : k ⊗[k] D.toTwoChartCurve.A) :
      Algebra.TensorProduct.map f₀.group.map.hom (.id k D.toTwoChartCurve.A)
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k))
          (.id k D.toTwoChartCurve.A) z) = z := by
    induction z with
    | zero => simp only [map_zero]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
    | tmul x y => exact congrArg (· ⊗ₜ[k] y) (f₀.group.map.hom.commutes x)
  exact apply_eq_of_section j.homOverlap h.homOverlap (W.hom A₀ f₀.group).homOverlap
    (fun z ↦ (congrArg _ (DFunLike.congr_fun Algebra.TensorProduct.map_id _)).trans (h₃ z)) F₁.over₀
      fun a ↦ (h₂ _).trans ((congrArg _ (hh a)).trans ((h₃ _).trans (hF₁ a).symm))

end SatakeTheory.CoarseFunctor
