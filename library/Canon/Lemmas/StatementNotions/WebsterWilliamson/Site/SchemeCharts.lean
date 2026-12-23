import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Canon.StatementNotions.WebsterWilliamson.WeilSystem

/-!
# Charts and schemes over a quotient stack

The objects of the lisse-étale site of a quotient stack are charts, for every level, and the linear
maps between charts of one level are the maps of schemes. Conversely, a chart has a scheme for every
power of the Frobenius automorphism, on which a semilinear map is linear.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open QuotientStack

namespace QuotientStack.LisseEtale

/-- A smooth scheme over a quotient stack as a chart of level `m`. -/
def toChart (p : LisseEtale S F) (m : ℕ) : Chart S F :=
  letI := p.structureMap.toRingHom.toAlgebra
  haveI : IsScalarTower k F p.ring := .of_algebraMap_eq fun c ↦ (p.structureMap.commutes c).symm
  haveI : Algebra.FiniteType F p.ring := p.finiteType
  .mk p.ring p.point p.isSmooth m

variable {p q r : LisseEtale S F} {l m n : ℕ}

/-- A morphism of schemes over a quotient stack as a map of charts. -/
def chartMap (f : p ⟶ q) (h : m ≤ n) : p.toChart m ⟶ q.toChart n :=
  .mk (p := p.toChart m) (q := q.toChart n) f.algHom 0 (DFunLike.congr_fun f.comp_structureMap)
    f.translation f.translation_smul h

theorem chartMap_comp (f : p ⟶ q) (g : q ⟶ r) (h : l ≤ m) (h' : m ≤ n) :
    chartMap f h ≫ chartMap g h' = chartMap (f ≫ g) (h.trans h') :=
  Chart.Hom.ext rfl (add_zero 0) rfl

/-- The map from a scheme to its conjugate under the Frobenius automorphism, as a map of charts. -/
def chartConj (p : LisseEtale S F) (m : ℕ) :
    p.toChart m ⟶ ((conj (Chart.frobenius k F).symm).obj p).toChart m :=
  .mk (p := p.toChart m) (q := ((conj (Chart.frobenius k F).symm).obj p).toChart m)
    (AlgHom.id k p.ring) 1
    (fun c ↦ congrArg p.structureMap ((Chart.frobenius k F).symm_apply_apply c)) 1
    ((one_smul _ _).trans (mapPoint_id _).symm) le_rfl

theorem chartConj_comp (f : p ⟶ q) (h : m ≤ n) :
    p.chartConj m ≫ chartMap ((conj (Chart.frobenius k F).symm).map f) h =
      chartMap f h ≫ q.chartConj n := by
  have h₁ : (AlgHom.id k p.ring).comp f.algHom = f.algHom.comp (AlgHom.id k q.ring) := rfl
  have h₂ : mapGroup (AlgHom.id k p.ring) f.translation * 1 =
      mapGroup f.algHom 1 * f.translation := by
    rw [mapGroup_id, map_one, mul_one, one_mul]
  have h₀ : (1 : ℤ) + 0 = 0 + 1 := rfl
  exact Chart.Hom.ext h₁ h₀ h₂

variable (S F) in
/-- The lisse-étale site as the site of the charts of level `m` with linear maps. -/
@[simps]
def charts (m : ℕ) : LisseEtale S F ⥤ Chart S F where
  obj p := p.toChart m
  map f := chartMap f le_rfl
  map_comp f g := (chartMap_comp f g le_rfl le_rfl).symm

end QuotientStack.LisseEtale

namespace QuotientStack.Chart

/-- The scheme of a chart, where `F` acts through the inverse of the `n`-th power of the Frobenius
automorphism. -/
def scheme (p : Chart S F) (n : ℤ) : LisseEtale S F :=
  ⟨⟨.of k p.ring, (IsScalarTower.toAlgHom k F p.ring).comp (frobenius k F ^ n).symm.toAlgHom,
    p.point⟩, .comp (RingHom.finiteType_algebraMap.2 inferInstance)
      (.of_surjective _ (frobenius k F ^ n).symm.surjective), p.isSmooth⟩

variable {p q r : Chart S F} {l m n : ℤ}

/-- A map of charts is linear over `F` as a map between suitable conjugates. -/
def schemeMap (f : p ⟶ q) (h : f.power + n = m) : p.scheme m ⟶ q.scheme n :=
  .mk (p := p.scheme m) (q := q.scheme n) f.algHom (AlgHom.ext fun c ↦ by
    have e : (frobenius k F ^ n)⁻¹ = frobenius k F ^ f.power * (frobenius k F ^ m)⁻¹ := by
      rw [← h, zpow_add, mul_inv_rev, ← mul_assoc, ((Commute.refl _).zpow_zpow _ _).inv_right.eq,
        mul_assoc, mul_inv_cancel, mul_one]
    exact (congrArg (fun σ : F ≃ₐ[k] F ↦ f.algHom (algebraMap F q.ring (σ c))) e).trans
      (f.algHom_frobenius ((frobenius k F ^ m)⁻¹ c))) f.translation f.translation_smul

theorem schemeMap_id (h : (𝟙 p : p ⟶ p).power + n = n) : schemeMap (𝟙 p) h = 𝟙 (p.scheme n) :=
  LisseEtale.Hom.ext rfl rfl

theorem schemeMap_comp {f : p ⟶ q} {g : q ⟶ r} (h : f.power + m = l) (h' : g.power + n = m)
    (h'' : (f ≫ g).power + n = l) : schemeMap (f ≫ g) h'' = schemeMap f h ≫ schemeMap g h' :=
  LisseEtale.Hom.ext rfl rfl

variable (p) in
/-- The conjugate of a conjugate is the next conjugate. -/
def succ (h : m + 1 = n) : (LisseEtale.conj (frobenius k F).symm).obj (p.scheme m) ⟶ p.scheme n :=
  .mk (p := (LisseEtale.conj (frobenius k F).symm).obj (p.scheme m)) (q := p.scheme n)
    (AlgHom.id k p.ring) (AlgHom.ext fun c ↦ by
      have e : (frobenius k F ^ n)⁻¹ = (frobenius k F ^ m)⁻¹ * (frobenius k F)⁻¹ := by
        rw [← h, add_comm, zpow_add, zpow_one, mul_inv_rev]
      exact congrArg (fun σ : F ≃ₐ[k] F ↦ algebraMap F p.ring (σ c)) e) 1
    ((one_smul _ _).trans (mapPoint_id _).symm)

end QuotientStack.Chart

end WebsterWilliamson
