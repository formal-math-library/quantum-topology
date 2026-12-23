import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCharts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ValueCharts
import Canon.Lemmas.MainEquivalence.SmoothLifts.ProductCharts

/-!
# Covectors of crystals that are given by another one along a closed subscheme

Let `F` be a crystal on a prestack, and let a crystal on `Spec P × Spec R` live on a closed part
`Spec B × Spec R`, where it is given by `F`.  If it has the covector `(0, θ)` at a point, then `F`
has a covector there that agrees with `θ`.

## Main result

* `SatakeTheory.MainEquivalence.exists_covector_of_mem_characteristicPoints`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct
open LanglandsTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open LanglandsStatement (testScheme testHom)
open Algebra.TensorProduct (productMap)

/-- Linear forms on tangent vectors in coordinates. -/
theorem DerivedGeometry.CoordinateSystem.apply_eq_sum {k D K : Type*} [CommRing k] [CommRing D]
    [CommRing K] [Algebra k D] [Algebra k K] {n : ℕ} (d : CoordinateSystem k D (Fin n))
    (π : D →ₐ[k] K) (Θ : tangentVectors π →ₗ[K] K) (v : tangentVectors π) :
    Θ v = ∑ l, v.1 (d.coord l) * Θ (d.tangentVector π l) := by
  refine (congrArg Θ (d.eq_sum_tangentVector π v)).trans ?_
  simp

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {R P D K : CommAlgCat.{u} k}

theorem testHom_injective : Function.Injective (testHom (R := R) (R' := D)) := fun φ ψ h => by
  have h₁ := Spec.map_injective (congrArg Over.Hom.left h)
  exact CommAlgCat.hom_ext (AlgHom.ext fun r => congr($h₁ r))

/-- The values of a covector of an affine scheme are those at the universal point. -/
theorem toFun_toPoint {z : R ⟶ K}
    (θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z))
    {w : ((Scheme.schemePoints (.of k)).obj (testScheme R)).Elements}
    (m : ((Scheme.schemePoints (.of k)).obj (testScheme R)).elementsMk R (𝟙 _) ⟶ w)
    (g : w ⟶ ((Scheme.schemePoints (.of k)).obj (testScheme R)).elementsMk K (testHom z))
    (v : tangentVectors ((ofFunctor ((Scheme.schemePoints (.of k)).obj
      (testScheme R))).p.map g).hom) (v' : tangentVectors z.hom)
    (hv : ∀ r, v.1 (m.val.hom r) = v'.1 r) :
    θ.toFun (toPoint z) v' = θ.toFun g v := by
  have h : m ≫ g = toPoint z := CategoryOfElements.ext _ _ _
    (testHom_injective ((Category.comp_id _).symm.trans (m ≫ g).2))
  refine Eq.trans ?_ (θ.map_comp m g v)
  have h' (g' : _ ⟶ _) (hg : g' = toPoint z)
      (v₀ : tangentVectors ((ofFunctor ((Scheme.schemePoints (.of k)).obj
        (testScheme R))).p.map g').hom) (h₀ : ∀ r, v'.1 r = v₀.1 r) :
      θ.toFun (toPoint z) v' = θ.toFun g' v₀ := by
    subst hg
    exact congrArg _ (Subtype.ext (LinearMap.ext h₀))
  exact h' (m ≫ g) h _ fun r => (hv r).symm

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] [Algebra.Smooth k P]
  [Algebra.Smooth k R] {G : SchemeCrystals (testScheme P ⊗ testScheme R)} {δ : A →ₐ[k] End G}

/-- Let `D` be smooth over the products of `Spec P` with `Spec R` and with `Spec R₁`.  If a crystal
on `Spec P × Spec R` becomes on `D` a crystal on `Spec R₁`, multiplied with one on `Spec P`, then
its covectors that vanish along `Spec P` come from covectors of the crystal on `Spec R₁`. -/
theorem exists_isCharacteristic_of_mem {R₁ : CommAlgCat.{u} k} [Algebra.Smooth k R₁]
    [Algebra.Smooth k D] [IsDomain K] (hK : IsField K) {φ : P ⟶ D} {a : R ⟶ D} {b : R₁ ⟶ D}
    {κ : D ⟶ K} {χ : A →ₐ[k] K} (h₁ : (productMap φ.hom a.hom).toRingHom.Smooth)
    (h₂ : (productMap b.hom φ.hom).toRingHom.Smooth) {n : ℕ} (c : CoordinateSystem k R₁ (Fin n))
    {N : SchemeCrystals (testScheme P)} {M : AffineCrystals k R₁} {μ : A →ₐ[k] End M}
    (hN : IsMultiple ((schemeInverse (testHom φ)).obj N)
      (((affineInverse b.hom).mapEndAlgHom M).comp μ)
        (((schemeInverse (lift (testHom φ) (testHom a))).mapEndAlgHom G).comp δ))
    {y : ((Scheme.schemePoints (.of k)).obj (testScheme P ⊗ testScheme R)).obj K}
    (hy : testHom κ ≫ lift (testHom φ) (testHom a) = y) {z : R ⟶ K}
    {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}
    (hθ : y ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd _ _)) δ χ θ) :
    ∃ (j : ℤ) (η : Fin n → K), c.IsCharacteristic (sectionAction μ j)
      (productMap χ (κ.hom.comp b.hom)).toRingHom η ∧
        ∀ v ∈ tangentVectors κ.hom, (∀ s, v (φ.hom s) = 0) → ∀ v' : tangentVectors z.hom,
          (∀ r, v (a.hom r) = v'.1 r) → θ.toFun (toPoint z) v' =
            ∑ l, v (b.hom (c.coord l)) * η l := by
  obtain ⟨hz, hθ⟩ := hθ
  obtain ⟨P', D', _, _, _, _, m, p, e, d, i, φ', j, κ', hP', hD', hφ', hκ', hj, hv, hb⟩ :=
    exists_coordinates_factor hK φ.hom κ.hom
  let j' := CommAlgCat.ofHom j
  let κ'' := CommAlgCat.ofHom κ'
  let f : testScheme (.of k D') ⟶ testScheme P ⊗ testScheme R :=
    testHom j' ≫ lift (testHom φ) (testHom a)
  have hf : Smooth f.left := by
    have := smooth_lift_testHom h₁
    have : Smooth (testHom j').left := HasRingHomProperty.Spec_iff.2 hj
    exact inferInstanceAs (Smooth ((testHom j').left ≫ (lift (testHom φ) (testHom a)).left))
  have hf' : ((Scheme.schemePoints (.of k)).map f).app K (testHom κ'') = y := by
    have h₃ : testHom κ'' ≫ testHom j' = testHom κ := by
      rw [← testHom_comp]
      exact congrArg testHom (CommAlgCat.hom_ext hκ')
    rw [← hy, ← h₃, Category.assoc]
    rfl
  have : Smooth (testScheme P).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 inferInstance)
  have := smooth_tensor_testScheme (testScheme P) R
  have := isSeparated_tensor_testScheme (testScheme P) R
  have h₃ := (isCharacteristic_comap_iff_of_smooth hK χ f δ hf' (θ.comap _ hz)).2 hθ
  obtain ⟨l, h₄⟩ := (isCharacteristic_affine_iff d hK (toPoint κ'')).1 h₃
  have h₅ := hN.schemeInverse_comp (testHom j') (φ' := testHom (CommAlgCat.ofHom φ'))
    (i := testHom (CommAlgCat.ofHom i)) (by
      rw [← testHom_comp, ← testHom_comp]
      exact congrArg testHom (CommAlgCat.hom_ext hφ'.symm)) (testHom_comp b j').symm (f' := f) rfl
  obtain ⟨t, η, hη, h₆⟩ := exists_isCharacteristic_of_isMultiple c e d (hb b.hom h₂) h₅ h₄
  have h₇ : κ'.comp (j.comp b.hom) = κ.hom.comp b.hom := by rw [← hκ']; rfl
  refine ⟨t, η, h₇ ▸ hη, fun v hv₁ hv₂ v' hv' => ?_⟩
  obtain ⟨v₁, hv₃, rfl⟩ := exists_tangentVector_comp_eq hj.formallySmooth κ' (D := v) (hκ' ▸ hv₁)
  refine Eq.trans ?_ (h₆ v₁ hv₃ fun s => LinearMap.congr_fun (hv (v₁ ∘ₗ φ'.toLinearMap)
    (comp_mem_tangentVectors φ' hv₃ fun _ => rfl)
      fun p => (congrArg v₁ (AlgHom.congr_fun hφ' p)).trans (hv₂ p)) s)
  let g := mapTo ((Scheme.schemePoints (.of k)).map (snd (testScheme P) (testScheme R))) hz
    (mapTo ((Scheme.schemePoints (.of k)).map f) hf' (toPoint κ''))
  refine Eq.trans ?_ (d.apply_eq_sum κ' (θ.toFun g) ⟨v₁, hv₃⟩)
  have hf₂ : testHom (a ≫ j') = f ≫ snd _ _ := by
    rw [Category.assoc, lift_snd, ← testHom_comp]
  let m : ((Scheme.schemePoints (.of k)).obj (testScheme R)).elementsMk R (𝟙 _) ⟶
      (CategoryOfElements.map ((Scheme.schemePoints (.of k)).map
        (snd (testScheme P) (testScheme R)))).obj ((CategoryOfElements.map
          ((Scheme.schemePoints (.of k)).map f)).obj (((Scheme.schemePoints (.of k)).obj
            (testScheme (.of k D'))).elementsMk (.of k D') (𝟙 _))) :=
    CategoryOfElements.homMk _ _ (a ≫ j') ((Category.comp_id _).trans
      (hf₂.trans (congrArg (· ≫ snd _ _) (Category.id_comp f).symm)))
  exact toFun_toPoint θ m g ⟨v₁, hv₃⟩ v' hv'

variable {B : CommAlgCat.{u} k} {W : ClassicalPrestack k}
  {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {α : A →ₐ[k] End F} {q : P ⟶ B}
  (hq : Function.Surjective q.hom) {w x : W.obj} {ρ : B ⟶ W.p.obj w} {σ : R ⟶ W.p.obj w}
  (hG : vanishesOff (testScheme P ⊗ testScheme R) (Set.range (testHom q ▷ testScheme R).left) G)
  [IsDomain (W.p.obj x)] (hx : IsField (W.p.obj x)) {u : w ⟶ x} {χ : A →ₐ[k] W.p.obj x}
  {z : R ⟶ W.p.obj x} (hz : σ ≫ W.p.map u = z)
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}

include hq hG hx hz in
/-- **Covectors of a crystal that is given by `F` along a closed subscheme** come from `F`.  The
prestack has affine diagonal and a smooth chart with coordinates at the point. -/
theorem exists_covector_of_mem_characteristicPoints (hW : W.HasAffineDiagonal) {w₁ : W.obj}
    [Algebra.Smooth k (W.p.obj w₁)] (hw₁ : W.HasInfinitesimalLifting w₁) {n : ℕ}
    (c₁ : CoordinateSystem k (W.p.obj w₁) (Fin n)) (g₁ : w₁ ⟶ x)
    (h : IsValueAlong δ α (testHom q) ρ σ)
    (hθ : lift (testHom (ρ ≫ W.p.map u) ≫ testHom q) (testHom z) ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd (testScheme P) (testScheme R)))
        δ χ θ) :
    ∃ Φ : Covector x, IsCharacteristic α χ Φ ∧ AgreesAlong ρ σ u Φ θ := by
  obtain ⟨v, m, n', hv, hft⟩ := hW w w₁
  obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := hv u g₁
  have hB : Algebra.FiniteType k B := .of_surjective q.hom hq
  have hw : Algebra.FiniteType k (W.p.obj w) := by
    have h₀ : Algebra.FiniteType k (B ⊗[k] R) := .trans (S := B) inferInstance inferInstance
    rw [← RingHom.finiteType_algebraMap, ← AlgHom.comp_algebraMap (productMap ρ.hom σ.hom)]
    exact (RingHom.FiniteType.of_finitePresentation h.smooth.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 h₀)
  have hv' := hft hw inferInstance
  have hm : (W.p.map m).hom.toRingHom.Smooth := smooth_of_coproduct hw₁ hv
  have h₁ : (productMap (ρ ≫ W.p.map m).hom (σ ≫ W.p.map m).hom).toRingHom.Smooth := by
    have h₂ : productMap (ρ ≫ W.p.map m).hom (σ ≫ W.p.map m).hom =
        (W.p.map m).hom.comp (productMap ρ.hom σ.hom) :=
      Algebra.TensorProduct.ext' fun _ _ => by simp
    rw [h₂]
    exact h.smooth.comp hm
  have h₂ : (productMap (ρ ≫ W.p.map m).hom (W.p.map n').hom).toRingHom.Smooth := by
    have h₀ : Algebra.FiniteType k (B ⊗[k] W.p.obj w₁) :=
      .trans (S := B) inferInstance inferInstance
    exact smooth_of_formallySmooth
      (h.hasRelativeLifting.formallySmooth_of_coproduct m n' fun _ f g => hv f g)
  obtain ⟨D, S', _, _, _, _, φ, a, b, l, π, κ', hD, ha, hb, hπ, hker, e₁, e₂, e₃, e₄, hl⟩ :=
    exists_product_chart hx hq h₁ h₂ (W.p.map t).hom
  let φ' : P ⟶ .of k D := CommAlgCat.ofHom φ
  let a' : R ⟶ .of k D := CommAlgCat.ofHom a
  let b' : W.p.obj w₁ ⟶ .of k D := CommAlgCat.ofHom b
  let l' : W.p.obj v ⟶ .of k S' := CommAlgCat.ofHom l
  let π' : CommAlgCat.of k D ⟶ .of k S' := CommAlgCat.ofHom π
  let κ : CommAlgCat.of k S' ⟶ W.p.obj x := CommAlgCat.ofHom κ'
  have hφ : φ' ≫ π' = q ≫ ρ ≫ W.p.map m ≫ l' := CommAlgCat.hom_ext e₁
  have ha₁ : a' ≫ π' = σ ≫ W.p.map m ≫ l' := CommAlgCat.hom_ext e₂
  have hb₁ : b' ≫ π' = W.p.map n' ≫ l' := CommAlgCat.hom_ext e₃
  have hl₁ : l' ≫ κ = W.p.map t := CommAlgCat.hom_ext e₄
  obtain ⟨N, hN⟩ := exists_isMultiple_chart (α := α) hq hπ hker hG h.isMultipleBy hφ ha₁ hb₁
  have hφ₁ : φ' ≫ π' ≫ κ = q ≫ ρ ≫ W.p.map (m ≫ t) := by
    rw [← Category.assoc, hφ, W.p.map_comp, ← hl₁]
    simp only [Category.assoc]
  have ha₂ : a' ≫ π' ≫ κ = z := by
    rw [← Category.assoc, ha₁, ← hz, W.p.map_comp, ← hl₁]
    simp only [Category.assoc]
  have hb₂ : b' ≫ π' ≫ κ = W.p.map (n' ≫ t) := by
    rw [← Category.assoc, hb₁, W.p.map_comp, ← hl₁, Category.assoc]
  have hy : testHom (π' ≫ κ) ≫ lift (testHom φ') (testHom a') =
      lift (testHom (ρ ≫ W.p.map (m ≫ t)) ≫ testHom q) (testHom z) := by
    rw [comp_lift, ← testHom_comp, ← testHom_comp, hφ₁, ha₂, testHom_comp]
  obtain ⟨j, η, hη, h₃⟩ := exists_isCharacteristic_of_mem hx ha (φ := φ') (a := a') (b := b')
    (κ := π' ≫ κ) hb c₁ hN hy hθ
  have hη' : c₁.IsCharacteristic (chartAction α w₁ j)
      (productMap χ (W.p.map (n' ≫ t)).hom).toRingHom η := by
    rw [← hb₂]
    exact (isCharacteristic_restriction_iff w₁).2 hη
  obtain ⟨Φ, rfl, hΦ⟩ := exists_covector_of_isCharacteristic α χ
    (fun _ _ _ _ h h' => hW.haveSmoothCoproduct h h') hx hw₁ c₁ (n' ≫ t) (fun b => by
      obtain ⟨v, m, n, h, -⟩ := hW w₁ b
      exact ⟨v, m, n, fun _ f g => h f g⟩) hη'
  refine ⟨Φ, hΦ, fun E₀ E' hE hE' => ?_⟩
  obtain ⟨E₁, hE₁, h₄⟩ := exists_tangentVector_comp_eq hm.formallySmooth (W.p.map t).hom
    (D := E₀.1) (by
      have h₅ : (W.p.map t).hom.comp (W.p.map m).hom = (W.p.map (m ≫ t)).hom :=
        congrArg CommAlgCat.Hom.hom (W.p.map_comp m t).symm
      rw [h₅]
      exact E₀.2)
  obtain ⟨E₂, hE₂, h₅⟩ := exists_tangentVector_comp_eq hl.formallySmooth κ' (D := E₁) (e₄ ▸ hE₁)
  have h₆ (r : W.p.obj w) : E₂ (l ((W.p.map m).hom r)) = E₀.1 r :=
    (LinearMap.congr_fun h₅ _).trans (LinearMap.congr_fun h₄ r)
  have h₇ := h₃ (E₂ ∘ₗ π.toLinearMap) (comp_mem_tangentVectors π hE₂ fun _ => rfl)
    (fun s => (congrArg E₂ (AlgHom.congr_fun e₁ s)).trans ((h₆ _).trans (hE (q.hom s)))) E'
      fun r => (congrArg E₂ (AlgHom.congr_fun e₂ r)).trans ((h₆ _).trans (hE' r))
  refine Eq.trans ?_ h₇.symm
  have h₈ : E₀ = ⟨_, ClassicalPrestack.comp_mem_tangentVectors m t hE₁⟩ := Subtype.ext h₄.symm
  rw [h₈, Φ.map_comp m t ⟨E₁, hE₁⟩, ← Φ.map_comp n' t ⟨E₁, hE₁⟩]
  exact (c₁.apply_eq_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => congrArg (· * _)
    ((LinearMap.congr_fun h₅ _).symm.trans (congrArg E₂ (AlgHom.congr_fun e₃ (c₁.coord i)).symm)))

end SatakeTheory.MainEquivalence

end
