import Canon.Lemmas.DerivedGeometry.SmoothCrystals.RelativeCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.FibreCovectors

/-!
# Covectors of sections over a chart of a curve

Let a noetherian algebra act on a crystal on the product of a prestack with a curve, and let its
covectors vanish along the curve.  The sections over a chart of the curve are a crystal on the
prestack, on which the functions on the chart act.  Its covectors are those of the given crystal.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsSectionAction`: sections over a chart.
* `SatakeTheory.MainEquivalence.IsSectionAction.forall_isCovectorOf`: covectors of sections.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.Transforms
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Z Γ : ClassicalPrestack k} {N : StableHomotopy (isStableCategory_qcoh (Z.prod Γ).deRham)}
  {T : StableHomotopy (isStableCategory_qcoh Z.deRham)} {K : Type u} [CommRing K] [Algebra k K]
  {γ : K →ₐ[k] End N} {w : Γ.obj} {β : K ⊗[k] Γ.p.obj w →ₐ[k] End T}

/-- The crystal `T`, with an action of `K` and of the functions on the chart `w`, gives the sections
of `N` over `w`: its cohomology on a chart is that of `N` on the product of the chart with `w`. -/
def IsSectionAction (γ : K →ₐ[k] End N) (β : K ⊗[k] Γ.p.obj w →ₐ[k] End T) : Prop :=
  ∀ {z : Z.obj} [Algebra.Smooth k (Z.p.obj z)] {e : (Z.prod Γ).obj}
    [Algebra.Smooth k ((Z.prod Γ).p.obj e)] (f : z ⟶ e.fst) (g : w ⟶ e.snd),
    let φ : Z.p.obj z →ₐ[k] (Z.prod Γ).p.obj e := (Z.p.map f).hom
    let ψ : Γ.p.obj w →ₐ[k] (Z.prod Γ).p.obj e := (Γ.p.map g ≫ eqToHom e.base_eq).hom
    Function.Bijective (Algebra.TensorProduct.productMap φ ψ) →
      ∀ {n : ℕ} (a : CoordinateSystem k (Z.p.obj z) (Fin n))
        (t : CoordinateSystem k (Γ.p.obj w) (Fin 1))
        (c : CoordinateSystem k ((Z.prod Γ).p.obj e) (Fin (n + 1))),
        (∀ l : Fin n, c.coord l.castSucc = φ (a.coord l)) → c.coord (Fin.last n) = ψ (t.coord 0) →
          ∀ j : ℤ, ∃ Θ : (chartCohomology z j).obj T ≃+ (chartCohomology e j).obj N,
            (∀ r x, Θ (mulOperator (k := k) r • x) = mulOperator (k := k) (φ r) • Θ x) ∧
            (∀ i x, Θ (a.derivOperator i • x) = c.derivOperator i.castSucc • Θ x) ∧
            ∀ s r x, Θ (((chartCohomology z j).map (β (s ⊗ₜ r))).hom x) =
              mulOperator (k := k) (ψ r) • ((chartCohomology e j).map (γ s)).hom (Θ x)

/-- **Covectors of sections** over a chart of a curve are among those along the first factor. -/
theorem IsSectionAction.forall_isCovectorOf [IsNoetherianRing K] (hβ : IsSectionAction γ β)
    (hZ : Z.HasFibreProducts) (hP : (Z.prod Γ).HasFibreProducts) [Algebra.Smooth k (Γ.p.obj w)]
    (hw : Γ.HasInfinitesimalLifting w) (t : CoordinateSystem k (Γ.p.obj w) (Fin 1))
    {Q : ∀ ⦃x : Z.obj⦄, Covector x → Prop}
    (hγ : ∀ ⦃x : (Z.prod Γ).obj⦄ (ζ : Covector x), IsCovectorOf γ ζ → ∃ ξ : Covector x.fst, Q ξ ∧
      ∀ ⦃w : (Z.prod Γ).obj⦄ (g : w ⟶ x) (D : tangentVectors (Z.p.map g.fst).hom),
        ζ.toFun g D = ξ.toFun g.fst D) ⦃x : Z.obj⦄ (ξ : Covector x) (hξ : IsCovectorOf β ξ) :
    Q ξ := by
  obtain ⟨hx, hcl, χ, z, hz, n, a, g₀, _, j, h⟩ := hξ
  -- the product of the charts
  obtain ⟨e, f, g, hfg⟩ := (isProduct_prod Z Γ).exists_tensorPoint z w
  have he {y : (Z.prod Γ).obj} (f' : z ⟶ y.fst) (g' : w ⟶ y.snd) :
      ∃! φ : e ⟶ y, f ≫ φ.fst = f' ∧ g ≫ φ.snd = g' :=
    (isProduct_prod Z Γ).existsUnique_of_tensorPoint hfg f' g'
  let φ : Z.p.obj z →ₐ[k] (Z.prod Γ).p.obj e := (Z.p.map f).hom
  let ψ : Γ.p.obj w →ₐ[k] (Z.prod Γ).p.obj e := (Γ.p.map g ≫ eqToHom e.base_eq).hom
  have hb : Function.Bijective (Algebra.TensorProduct.productMap ψ φ) :=
    bijective_productMap_prod he
  have hb' : Function.Bijective (Algebra.TensorProduct.productMap φ ψ) := by
    have h₀ : Algebra.TensorProduct.productMap φ ψ = (Algebra.TensorProduct.productMap ψ φ).comp
        (Algebra.TensorProduct.comm k _ _).toAlgHom :=
      Algebra.TensorProduct.ext' fun r b => by simp [mul_comm]
    rw [h₀]
    exact hb.comp (Algebra.TensorProduct.comm k _ _).bijective
  have : Algebra.Smooth k ((Z.prod Γ).p.obj e) :=
    have : Algebra.Smooth k (Γ.p.obj w ⊗[k] Z.p.obj z) := .comp k (Γ.p.obj w) _
    .of_equiv (AlgEquiv.ofBijective _ hb)
  obtain ⟨c, hc, hc', -⟩ := CoordinateSystem.exists_prod hb a t
  obtain ⟨Θ, h₁, h₂, h₃⟩ := hβ f g hb' a t c hc hc' j
  -- the point of the product
  obtain ⟨y, rfl, m, hm⟩ := exists_prod_lift x
    (CommAlgCat.ofHom (χ.comp Algebra.TensorProduct.includeRight))
  obtain ⟨σ, ⟨rfl, rfl⟩, -⟩ := he (y := y) g₀ m
  let := hx.toField
  have : IsDomain ((Z.prod Γ).p.obj y) := hx.isDomain
  have h₄ := CoordinateSystem.IsCharacteristic.of_sections hb' Θ h₁ h₂ h₃ (α := chartAction γ c j)
    (fun L _ q η hq => eq_zero_of_forall_isCovectorOf hP (.prod he hz hw) (fun x g ζ hζ => by
      obtain ⟨ξ, -, hξ⟩ := hγ ζ hζ
      exact (hξ g _).trans ((congrFun (ξ.coordinates_eq_snoc hc g.fst) _).trans
        (Fin.snoc_last _ _))) hq) h
    (q' := (Algebra.TensorProduct.productMap (χ.comp Algebra.TensorProduct.includeLeft)
      ((Z.prod Γ).p.map σ).hom).toRingHom) fun s r b => by
        have h₅ : ((Z.prod Γ).p.map σ).hom (φ r * ψ b) =
            (Z.p.map (f ≫ σ.fst)).hom r * χ (1 ⊗ₜ b) := (map_mul _ _ _).trans
          (congrArg₂ (· * ·) (prod_map_fst (p := f) σ r) ((prod_map_snd (q := g) σ b).trans
            (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm) b)))
        have h₆ : χ (s ⊗ₜ b) = χ (s ⊗ₜ 1) * χ (1 ⊗ₜ b) := by simp [← map_mul]
        refine (congrArg (χ (s ⊗ₜ 1) * ·) h₅).trans (Eq.trans ?_
          (congrArg (· * (Z.p.map (f ≫ σ.fst)).hom r) h₆.symm))
        ring
  obtain ⟨ζ, hζ, h₅⟩ := exists_isCharacteristic hP hx (.prod he hz hw) c σ ⟨inferInstance, j, h₄⟩
  obtain ⟨ξ', hξ', h₆⟩ := hγ ζ ⟨hx, hcl, _, hζ⟩
  have h₇ : ξ = ξ' := Covector.eq_of_coordinates_eq hz
    (fun b => (hZ z b).imp fun _ h => h.imp fun _ h => h.imp fun _ h _ f g => h.1 f g) a
      (g := f ≫ σ.fst) (Fin.snoc_injective2 (α := fun _ => Z.p.obj y.fst) (h₅.symm.trans
        ((funext fun l => h₆ σ _).trans (ξ'.coordinates_eq_snoc hc σ.fst)))).1
  exact h₇ ▸ hξ'

end SatakeTheory.MainEquivalence

end
