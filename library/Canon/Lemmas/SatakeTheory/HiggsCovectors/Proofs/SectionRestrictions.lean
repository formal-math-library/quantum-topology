import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.PointRestriction
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.SectionCovectors

/-!
# Covectors of sections and of restrictions to points

Let the covectors of a crystal on the product of a prestack with a curve vanish along the curve.
Each covector of its sections over a chart of the curve is one of the restriction of the crystal to
some point of this chart.

## Main results

* `SatakeTheory.MainEquivalence.IsSectionAction.exists_withConstant`
* `SatakeTheory.MainEquivalence.IsSectionAction.exists_atConstant`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
  SatakeTheory.Transforms LanglandsSpectral SatakeTheory.Tori TensorProduct
open Algebra.TensorProduct (includeLeft)
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {ι : Type u} {w : (pointsStack X ι).obj}
  [Algebra.Smooth k ((pointsStack X ι).p.obj w)] [IsDomain ((pointsStack X ι).p.obj w)]
  (hw : (pointsStack X ι).HasInfinitesimalLifting w)
  (t : CoordinateSystem k ((pointsStack X ι).p.obj w) (Fin 1))
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]

include hw t

/-- **Covectors of sections over a chart of a curve** are covectors of the restriction to some point
of the chart. -/
theorem IsSectionAction.exists_withConstant {G : ClassicalPrestack k}
    {N : StableHomotopy (isStableCategory_qcoh (G.prod (pointsStack X ι)).deRham)}
    {T : StableHomotopy (isStableCategory_qcoh G.deRham)} {γ : K →ₐ[k] End N}
    {β : K ⊗[k] (pointsStack X ι).p.obj w →ₐ[k] End T} (hβ : IsSectionAction γ β)
    (hP : (G.prod (pointsStack X ι)).HasFibreProducts)
    (hγ : ∀ ⦃x : (G.prod (pointsStack X ι)).obj⦄ (ζ : Covector x), IsCovectorOf γ ζ →
      ∃ ξ : Covector x.fst, ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ x)
        (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)
    {z : G.obj} [Algebra.Smooth k (G.p.obj z)] (hz : G.HasInfinitesimalLifting z) {n : ℕ}
    (a : CoordinateSystem k (G.p.obj z) (Fin n)) {j : ℤ} {E : Type u} [Field E]
    {q : (K ⊗[k] (pointsStack X ι).p.obj w) ⊗[k] G.p.obj z →+* E} {η : Fin n → E}
    (h : a.IsCharacteristic (chartAction β a j) q η) :
    ∃ p : ι → (testScheme (CommAlgCat.of k k) ⟶ X),
      ∀ {F' : StableHomotopy (isStableCategory_qcoh G.deRham)} {γ' : K →ₐ[k] End F'}
        (e : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (deRhamMap (withConstant p G)))).obj N),
        (∀ s, γ' s ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (γ s)) →
          a.IsCharacteristic (chartAction γ' a j) (q.comp (Algebra.TensorProduct.map
            (includeLeft : K →ₐ[k] K ⊗[k] (pointsStack X ι).p.obj w)
              (AlgHom.id k (G.p.obj z))).toRingHom) η := by
  by_contra hcon
  let Γ := pointsStack X ι
  -- the product of the charts
  obtain ⟨v, f, g, hfg⟩ := (isProduct_prod G Γ).exists_tensorPoint z w
  have he {y : (G.prod Γ).obj} (f' : z ⟶ y.fst) (g' : w ⟶ y.snd) :
      ∃! φ : v ⟶ y, f ≫ φ.fst = f' ∧ g ≫ φ.snd = g' :=
    (isProduct_prod G Γ).existsUnique_of_tensorPoint hfg f' g'
  let φ : G.p.obj z →ₐ[k] (G.prod Γ).p.obj v := (G.p.map f).hom
  let ψ : Γ.p.obj w →ₐ[k] (G.prod Γ).p.obj v := (Γ.p.map g ≫ eqToHom v.base_eq).hom
  have hb : Function.Bijective (Algebra.TensorProduct.productMap ψ φ) :=
    bijective_productMap_prod he
  have hb' : Function.Bijective (Algebra.TensorProduct.productMap φ ψ) :=
    AlgHom.bijective_productMap_swap hb
  have : Algebra.Smooth k ((G.prod Γ).p.obj v) :=
    have : Algebra.Smooth k (Γ.p.obj w ⊗[k] G.p.obj z) := .comp k (Γ.p.obj w) _
    .of_equiv (AlgEquiv.ofBijective _ hb)
  obtain ⟨c, hc, hc', -⟩ := CoordinateSystem.exists_prod hb a t
  obtain ⟨Θ, h₁, h₂, h₃⟩ := hβ f g hb' a t c hc hc' j
  -- the covector on the product
  have hγ' (j : ℤ) (L : Type u) [Field L] (q : K ⊗[k] (G.prod Γ).p.obj v →+* L)
      (η : Fin (n + 1) → L) (h : c.IsCharacteristic (chartAction γ c j) q η) :
      η (Fin.last n) = 0 :=
    eq_zero_of_forall_isCovectorOf hP (.prod he hz hw) (fun x g ζ hζ => by
      obtain ⟨ξ, hξ⟩ := hγ ζ hζ
      exact (hξ g _).trans ((congrFun (ξ.coordinates_eq_snoc hc g.fst) _).trans
        (Fin.snoc_last _ _))) h
  let i : G.p.obj z ⊗[k] Γ.p.obj w ≃ₐ[k] (G.prod Γ).p.obj v := .ofBijective _ hb'
  let σ : K ⊗[k] (G.prod Γ).p.obj v ≃ₐ[k] (K ⊗[k] Γ.p.obj w) ⊗[k] G.p.obj z :=
    (Algebra.TensorProduct.congr .refl (i.symm.trans (Algebra.TensorProduct.comm k _ _))).trans
      (Algebra.TensorProduct.assoc k k k K _ _).symm
  have hσ (s : K) (r : G.p.obj z) (b : Γ.p.obj w) : σ (s ⊗ₜ (φ r * ψ b)) = (s ⊗ₜ b) ⊗ₜ r := by
    have h : i.symm (φ r * ψ b) = r ⊗ₜ b := i.symm_apply_eq.2 rfl
    simp [σ, h]
  have h₄ := CoordinateSystem.IsCharacteristic.of_sections hb' Θ h₁ h₂ h₃ (hγ' j) h
    (q' := q.comp σ.toAlgHom.toRingHom) fun s r b => congrArg q (hσ s r b)
  -- its restriction to a point
  obtain ⟨ε, hε⟩ := h₄.exists_restriction hb' hc hc' (hγ' j)
  let p : ι → (testScheme (CommAlgCat.of k k) ⟶ X) := fun l => testHom (CommAlgCat.ofHom ε) ≫ w.2 l
  let m : w ⟶ (⟨.of k k, p⟩ : Γ.obj) := CategoryOfElements.homMk _ _ (CommAlgCat.ofHom ε) rfl
  refine hcon ⟨p, fun {F' γ'} e he' => ?_⟩
  obtain ⟨π, h₅, h₆, h₇, h₈, h₉⟩ :=
    exists_chartCohomology_withConstant hb' m hc hc' hγ' e he' j
  have h : σ.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k K) φ) =
      Algebra.TensorProduct.map includeLeft (AlgHom.id k (G.p.obj z)) :=
    Algebra.TensorProduct.ext' fun s r => by simpa using hσ s r 1
  exact (iff_of_eq (congrArg₂ (fun f η => a.IsCharacteristic (chartAction γ' a j)
    (q.comp (AlgHom.toRingHom f)) η) h (funext fun l => Fin.snoc_castSucc ..))).1
      (hε h₅ h₆ h₇ h₈ h₉)

/-- **Covectors of sections of half-twisted crystals** over a chart of a curve are covectors of the
restriction to some point of the chart. -/
theorem IsSectionAction.exists_atConstant {W : ClassicalPrestack k} {L : StackLine W}
    {N : HoHalfTwistedProd L (pointsStack X ι)} {T : HoHalfTwisted L}
    {γ : K →ₐ[k] End ((onGerbeProd L _).obj N)}
    {β : K ⊗[k] (pointsStack X ι).p.obj w →ₐ[k] End ((onGerbe L).obj T)}
    (hβ : IsSectionAction γ β) (hP : ((squareRootGerbe L).prod (pointsStack X ι)).HasFibreProducts)
    (hγ : ∀ ⦃x : ((squareRootGerbe L).prod (pointsStack X ι)).obj⦄ (ζ : Covector x),
      IsCovectorOf γ ζ → ∃ ξ : Covector x.fst,
        ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X ι)).obj⦄ (g : w ⟶ x)
          (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
            ζ.toFun g D = ξ.toFun g.fst D)
    {z : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj z)]
    (hz : (squareRootGerbe L).HasInfinitesimalLifting z) {n : ℕ}
    (a : CoordinateSystem k ((squareRootGerbe L).p.obj z) (Fin n)) {j : ℤ} {E : Type u} [Field E]
    {q : (K ⊗[k] (pointsStack X ι).p.obj w) ⊗[k] (squareRootGerbe L).p.obj z →+* E} {η : Fin n → E}
    (h : a.IsCharacteristic (chartAction β a j) q η) :
    ∃ p : ι → (testScheme (CommAlgCat.of k k) ⟶ X),
      ∀ {γ' : K →ₐ[k] End ((onGerbe L).obj ((StableHomotopy.map
        (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
          (atConstant L p)).obj N))},
        (∀ s, ∃ f : N ⟶ N, (onGerbeProd L _).map f = γ s ∧ (onGerbe L).map ((StableHomotopy.map
          (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
            (atConstant L p)).map f) = γ' s) →
          a.IsCharacteristic (chartAction γ' a j) (q.comp (Algebra.TensorProduct.map
            (includeLeft : K →ₐ[k] K ⊗[k] (pointsStack X ι).p.obj w)
              (AlgHom.id k ((squareRootGerbe L).p.obj z))).toRingHom) η := by
  obtain ⟨p, hp⟩ := hβ.exists_withConstant hw t hP hγ hz a h
  refine ⟨p, fun hγ' => ?_⟩
  obtain ⟨e, he⟩ := exists_iso_atConstant hγ'
  exact hp e he

end SatakeTheory.MainEquivalence

end
