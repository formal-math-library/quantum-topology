import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.ClosedFamily
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Rows
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemCoproducts
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.ComoduleValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.RowGenerators

/-!
# Direct images of closed families of local systems

A closed equivariant family of framed local systems over `B` with parameters in `R` has a direct
image on the product of the affine scheme of `R` with the stack of local systems.  The rows of its
sections that transform by a comatrix are finitely generated on smooth charts.

## Main result

* `SatakeTheory.MainEquivalence.exists_rowGenerators`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet TensorProduct Coalgebra HopfAlgebra
  DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack LanglandsSpectral
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral.TwoChartSystem (algebra of ofHom)

namespace SatakeTheory.MainEquivalence

/-- A map out of a tensor product, over the first factor and over the ground ring. -/
private theorem lift_eq_productMap {k R P W : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing P] [Algebra k P] [CommRing W] [Algebra k W] [Algebra R W] [IsScalarTower k R W]
    {f : R →ₐ[k] W} (hf : ∀ r, algebraMap R W r = f r) (g : P →ₐ[k] W) (z : R ⊗[k] P) :
    Algebra.TensorProduct.lift (Algebra.ofId R W) g (fun _ _ => Commute.all _ _) z =
      Algebra.TensorProduct.productMap f g z := by
  induction z with
  | zero => simp
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  | tmul r x => simp [Algebra.ofId_apply, hf]

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {S Y : Prestack k}
  {Φ : Over.mk (nerveMap (algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}
  {R : CommAlgCat.{u} k} {Ψ : Over.mk (nerveMap (StructuredArrow.proj R (algebra H F) ⋙
    algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (prod S Y).obj}
  {D : ∀ z : (prod S Y).points _⦋0⦌, DirectImage (pointSlice.toBase (prod S Y) z)}
  {hΨ : Ψ.left ≫ Hom.points (prod.snd S Y) =
    nerveMap (StructuredArrow.proj R (algebra H F)) ≫ Φ.left}
  {y : Y.points _⦋0⦌} {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {N : TwoChartTorsor H C B} {DN : N.Connection F}

variable (R DN) in
/-- A family with parameters in `R`. -/
abbrev overParameters : StructuredArrow R (algebra H F) :=
  StructuredArrow.mk (Y := of DN) (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R B))

/-- A map of families with parameters in `R`. -/
abbrev overMap {B' : Type u} [CommRing B'] [Algebra k B'] [Algebra R B'] [IsScalarTower k R B']
    {f : B →ₐ[k] B'} {N' : TwoChartTorsor H C B'} {D' : N'.Connection F} (h : Hom f N N')
    (hD : h.Carries DN D') (hf : ∀ r, f (algebraMap R B r) = algebraMap R B' r) :
    overParameters R DN ⟶ overParameters R D' :=
  StructuredArrow.homMk (ofHom h hD) (CommAlgCat.hom_ext (AlgHom.ext hf))

variable (V : ChartValues D hΨ y) {P : Type u} [CommRing P] [Algebra k P]
  {U : TwoChartTorsor H C P} {DU : U.Connection F} (hU : IsSmoothCover DU)
  {w : C.A →ₐ[k] k} {φ : N.FrameAt w} (hN : IsClosedFamily R DN φ DU) {ρ : B →ₐ[k] B ⊗[k] H}
  (hρ : ∀ r, ρ (algebraMap R B r) = algebraMap R B r ⊗ₜ 1) {N₂ : TwoChartTorsor H C (B ⊗[k] H)}
  {D₂ : N₂.Connection F} {φ₂ : N₂.FrameAt w} {c : Hom Algebra.TensorProduct.includeLeft N N₂}
  {e : Hom ρ N N₂} (hc : c.Carries DN D₂) (he : e.Carries DN D₂) (hcφ : c.IsTwist φ φ₂)
  (heφ : e.CarriesFrame φ φ₂)
  {T : (H →ₗ[k] k) →ₗ[k] ((diagramImages Ψ D).obj (overParameters R DN) ⟶
    (diagramImages Ψ D).obj (overParameters R DN))}
  (hT : ∀ ξ, ∃ κ : (diagramImages Ψ D).obj (overParameters R D₂) ⟶
    (diagramImages Ψ D).obj (overParameters R DN),
      (∀ h : H, (diagramImages Ψ D).map (overMap c hc fun _ => rfl) ≫
        (diagramScalar D hΨ (overParameters R D₂) (1 ⊗ₜ[k] h : B ⊗[k] H)).asHom ≫ κ = ξ h • 𝟙 _) ∧
          T ξ = (diagramImages Ψ D).map (overMap e he hρ) ≫ κ)
  (hT₁ : T counit = 𝟙 _)
  (hT₂ : ∀ ξ η, T ξ ≫ T η = T (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul))

include V hU hN hcφ heφ hT hT₁ hT₂

/-- **The rows of sections** of the direct image of a closed equivariant family are finitely
generated on charts. -/
theorem exists_rowGenerators {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ}
    {a : Fin n → Fin n → H} (ha : FDComod.IsComatrix (k := k) a)
    {E : StableHomotopy (isStableCategory_qcoh (prod S Y))}
    {ι : E ⟶ ⨁ fun _ : Fin n => (diagramImages Ψ D).obj (overParameters R DN)}
    {π : (⨁ fun _ : Fin n => (diagramImages Ψ D).obj (overParameters R DN)) ⟶ E} (hE : ι ≫ π = 𝟙 E)
    (hE' : ∀ i j, biproduct.ι _ i ≫ π ≫ ι ≫ biproduct.π _ j = T (rowCoefficient μ a i j)) :
    ∃ (p : ℕ) (s : Fin p → ChartSections y E), ∀ t : ChartSections y E,
      ∃ f : Fin p → End (unitObject (prod S (pointSlice Y y))), t = ∑ l, f l ≫ s l := by
  obtain ⟨W, u, v, ⟨h⟩, hu⟩ := V.exists_isColimit (overParameters R DN)
  obtain ⟨φW, hφ⟩ := u.1.map.exists_frame (w := w) (u.1.base.hom.comp φ.toAlgHom)
    fun x => congrArg u.1.base.hom (φ.apply_algebraMap x)
  obtain ⟨T', D', m, n', b, hm, hb, hcb, heb, hv, hσ⟩ :=
    TwoChartSystem.exists_actionArrow hc he hcφ heφ h hφ
  have hp : IsPushout ((algebra H F).map u) ((algebra H F).map (ofHom c hc))
      ((algebra H F).map m) ((algebra H F).map b) := by
    have h₁ := CommAlgCat.isPushout_includeLeft (H := H) u.1.base.hom
    rw [← hm, ← hb] at h₁
    exact h₁
  obtain ⟨h₂⟩ := nonempty_isColimit_of_isPushout_map (algebra H F)
    (fun c z _ h => TwoChartSystem.existsUnique_factor c z h) hcb.symm hp h
  let σ : W.toChartFamily.base →ₐ[k] W.toChartFamily.base ⊗[k] H := n'.1.base.hom
  have hmb (x : W.toChartFamily.base) (g : H) :
      x ⊗ₜ g = b.1.base.hom (1 ⊗ₜ g) * m.1.base.hom x := by
    rw [hm, hb]
    simp
  have key (ξ : H →ₗ[k] k) (s : ChartSections y ((diagramImages Ψ D).obj (overParameters R DN))) :
      V.value _ u v (s.map (T ξ)) =
        TensorProduct.rid k _ (ξ.lTensor _ (σ.toLinearMap (V.value _ u v s))) := by
    obtain ⟨κ, hκ, hκ'⟩ := hT ξ
    rw [hκ']
    exact V.value_operator (N := overParameters R DN) (N₂ := overParameters R D₂)
      (c := overMap c hc fun _ => rfl) (e := overMap e he hρ)
      (i := (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)) (W₂ := of D') (a := b) h h₂ hcb
      heb.symm hv (σ := σ.toLinearMap) (μ := AddMonoidHom.id _) hmb (fun _ => rfl) hκ s
  have hL : Function.Bijective (V.value (overParameters R DN) u v) := V.bijective_value _ h
  let ρW : RightComodule k H W.toChartFamily.base := rightComoduleOfOperators σ.toLinearMap
    (fun x => by
      obtain ⟨s, rfl⟩ := hL.2 x
      refine (key counit s).symm.trans (congrArg _ ?_)
      rw [hT₁]
      simp [ChartSections.map])
    (fun ξ η x => by
      obtain ⟨s, rfl⟩ := hL.2 x
      refine Eq.trans (Eq.trans (congrArg (fun x => TensorProduct.rid k _ (ξ.lTensor _
        (σ.toLinearMap x))) (key η s).symm) (key ξ _).symm)
          (Eq.trans (congrArg (V.value _ u v) ?_) (key _ s))
      rw [← hT₂]
      simp [ChartSections.map])
  let : Algebra R W.toChartFamily.base :=
    (u.1.base.hom.comp (IsScalarTower.toAlgHom k R B)).toRingHom.toAlgebra
  have : IsScalarTower k R W.toChartFamily.base := .of_algebraMap_eq fun x =>
    ((u.1.base.hom.comp (IsScalarTower.toAlgHom k R B)).commutes x).symm
  have hN' : IsClosedFamily R DN φ V.base.connection := hN.of_isSmoothCover hU
  have hσR (r : R) : σ (algebraMap R W.toChartFamily.base r) = algebraMap R _ r ⊗ₜ[k] (1 : H) := by
    have h₁ : σ (u.1.base.hom (algebraMap R B r)) = b.1.base.hom (ρ (algebraMap R B r)) :=
      congrArg (fun m : of DN ⟶ of D' => m.1.base.hom (algebraMap R B r)) heb
    refine h₁.trans ?_
    rw [hρ, hb]
    simp
    rfl
  obtain ⟨p, f, hf, hf'⟩ := IsClosedFamily.exists_eq_sum_rows (W := W.toChartFamily.base) hN' hμ ha
    (fun _ => rfl) hu.flat (TwoChartSystem.isUniversalPair_of_isColimit h) hφ hσR hσ
  refine ⟨p, V.exists_generators h ρW key hμ ha hE hE' (e := f) hf fun z hz => ?_⟩
  obtain ⟨r, hr⟩ := hf' z hz
  refine ⟨r, fun j => (hr j).trans (Finset.sum_congr rfl fun l _ => congrArg (· * f l j) ?_)⟩
  exact lift_eq_productMap (f := u.1.base.hom.comp (IsScalarTower.toAlgHom k R B)) (fun _ => rfl)
    v.1.base.hom (r l)

end SatakeTheory.MainEquivalence
