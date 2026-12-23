import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CovectorDensity
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CurveCharts
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.PointRestriction

/-!
# Covectors of the members of a family along a curve

Let the covectors of a crystal on the product of a prestack with a curve be isotropic and constant
along the curve.  Each of them is a covector of the restriction to some point of the curve.  So the
covectors over the constants of the restrictions are dense among the covectors of the family.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCovectorOf_withConstant`: each covector is one of a member.
* `SatakeTheory.MainEquivalence.exists_isConstantCovectorOf_member`: density.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor.Joint SatakeTheory.Transforms
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {ι : Type u} {G : ClassicalPrestack k}
  (hG : G.HasFibreProducts)
  {F : StableHomotopy (isStableCategory_qcoh (G.prod (pointsStack X ι)).deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] {β : K →ₐ[k] End F}
  {z : G.obj} (hz : G.HasInfinitesimalLifting z) [Algebra.Smooth k (G.p.obj z)]
  {w : (pointsStack X ι).obj} [Algebra.Smooth k ((pointsStack X ι).p.obj w)]
  [IsDomain ((pointsStack X ι).p.obj w)] {v : (G.prod (pointsStack X ι)).obj}
  (hv : (G.prod (pointsStack X ι)).HasInfinitesimalLifting v)
  [Algebra.Smooth k ((G.prod (pointsStack X ι)).p.obj v)] {f : z ⟶ v.fst} {g : w ⟶ v.snd}
  (h : Function.Bijective (Algebra.TensorProduct.productMap (G.p.map f).hom
    ((pointsStack X ι).p.map g ≫ eqToHom v.base_eq).hom)) {n : ℕ}
  {s : CoordinateSystem k (G.p.obj z) (Fin n)}
  {t : CoordinateSystem k ((pointsStack X ι).p.obj w) (Fin 1)}
  {c : CoordinateSystem k ((G.prod (pointsStack X ι)).p.obj v) (Fin (n + 1))}
  (hs : ∀ l : Fin n, c.coord l.castSucc = (G.p.map f).hom (s.coord l))
  (ht : c.coord (Fin.last n) = ((pointsStack X ι).p.map g ≫ eqToHom v.base_eq).hom (t.coord 0))
  {y : (G.prod (pointsStack X ι)).obj} (m : v ⟶ y) {ζ : Covector y}

include hG hz hv h hs ht m

/-- **Covectors of a family** along the curve are covectors of its restriction to some point. -/
theorem exists_isCovectorOf_withConstant (hGT : (G.prod (pointsStack X ι)).HasFibreProducts)
    (hβ : ∀ ⦃x : (G.prod (pointsStack X ι)).obj⦄ (ζ : Covector x), IsCovectorOf β ζ →
      ∃ ξ : Covector x.fst, ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ x)
        (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)
    (hζ : IsCovectorOf β ζ) {ξ : Covector y.fst}
    (hξ : ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ y)
      (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D) :
    ∃ p : ι → (testScheme (CommAlgCat.of k k) ⟶ X),
      ∀ {F' : StableHomotopy (isStableCategory_qcoh G.deRham)} {γ : K →ₐ[k] End F'}
        (e : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (deRhamMap (withConstant p G)))).obj F),
        (∀ a, γ a ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (β a)) → IsCovectorOf γ ξ := by
  obtain ⟨hy, hcl, χ, hχ⟩ := hζ
  have : IsDomain ((G.prod (pointsStack X ι)).p.obj y) := hy.isDomain
  have : IsDomain (G.p.obj y.fst) := hy.isDomain
  obtain ⟨_, i, hi⟩ := (isCharacteristic_iff hGT hy hv c m).1 hχ
  have hα (j : ℤ) (L : Type u) [Field L] (q) (η : Fin (n + 1) → L)
      (h : c.IsCharacteristic (chartAction β c j) q η) : η (Fin.last n) = 0 :=
    eq_zero_of_forall_isCovectorOf hGT hv (fun x g ζ hζ => by
      obtain ⟨ξ, hξ⟩ := hβ ζ hζ
      exact (hξ g _).trans ((congrFun (ξ.coordinates_eq_snoc hs g.fst) _).trans
        (Fin.snoc_last _ _))) h
  let := hy.toField
  let φ : G.p.obj z →ₐ[k] (G.prod (pointsStack X ι)).p.obj v := (G.p.map f).hom
  let ψ : (pointsStack X ι).p.obj w →ₐ[k] (G.prod (pointsStack X ι)).p.obj v :=
    ((pointsStack X ι).p.map g ≫ eqToHom v.base_eq).hom
  have hφψ : Function.Bijective (Algebra.TensorProduct.productMap φ ψ) := h
  have h₆ := CoordinateSystem.IsCharacteristic.exists_restriction hφψ hs ht (hα i) hi
  obtain ⟨σ, hσ⟩ := h₆
  let p : ι → (testScheme (CommAlgCat.of k k) ⟶ X) := fun l => testHom (CommAlgCat.ofHom σ) ≫ w.2 l
  let e₀ : w ⟶ (⟨.of k k, p⟩ : (pointsStack X ι).obj) :=
    CategoryOfElements.homMk _ _ (CommAlgCat.ofHom σ) rfl
  refine ⟨p, fun {F' γ} e he => ?_⟩
  have h₀ := exists_chartCohomology_withConstant h e₀ hs ht hα e he i
  obtain ⟨π, h₁, h₂, h₃, h₄, h₅⟩ := h₀
  have key := hσ h₁ h₂ h₃ h₄ h₅
  have h₇ : (Algebra.TensorProduct.productMap χ ((G.prod (pointsStack X ι)).p.map m).hom).comp
      (Algebra.TensorProduct.map (AlgHom.id k K) φ) =
        Algebra.TensorProduct.productMap χ (G.p.map (f ≫ m.fst)).hom := by
    refine Algebra.TensorProduct.ext' fun a r => ?_
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (fun f => χ a * f.hom r) (G.p.map_comp f m.fst)).symm.trans
        (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).symm)
  have h₈ : (fun l : Fin n => ζ.coordinates c m l.castSucc) = ξ.coordinates s (f ≫ m.fst) :=
    funext fun l => (hξ m _).trans ((congrFun (ξ.coordinates_eq_snoc hs m.fst) _).trans
      (Fin.snoc_castSucc _ _ _))
  exact ⟨hy, hcl, χ, (isCharacteristic_iff hG hy hz s (f ≫ m.fst)).2 ⟨inferInstance, i,
    (iff_of_eq (congrArg₂ (fun f η => s.IsCharacteristic (chartAction γ s i)
      (AlgHom.toRingHom f) η) h₇ h₈)).1 key⟩⟩

/-- **Covectors over the constants of a family** along the curve are covectors of its members. -/
theorem exists_isConstantCovectorOf_withConstant [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] [Subsingleton ι] (i : ι)
    (hβ : ∀ ⦃x : (G.prod (pointsStack X ι)).obj⦄ (ζ : Covector x), IsCovectorOf β ζ →
      ζ.IsIsotropic ∧ ∃ ξ : Covector x.fst, ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ x)
        (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)
    (hζ : IsConstantCovectorOf β ζ) :
    ∃ p : ι → (testScheme (CommAlgCat.of k k) ⟶ X),
      ∀ {F' : StableHomotopy (isStableCategory_qcoh G.deRham)} {γ : K →ₐ[k] End F'}
        (e : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (deRhamMap (withConstant p G)))).obj F),
        (∀ a, γ a ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (β a)) →
          ∃ ξ : Covector y.fst, IsConstantCovectorOf γ ξ ∧
            ∀ l, ξ.coordinates s (f ≫ m.fst) l = ζ.coordinates c m l.castSucc := by
  obtain ⟨hy, y₂, m₂, ζ₂, hext, hζ₂⟩ := hζ
  obtain ⟨-, ξ₂, hξ₂⟩ := hβ ζ₂ hζ₂
  have hβ' ⦃x : (G.prod (pointsStack X ι)).obj⦄ (ζ : Covector x) (hζ : IsCovectorOf β ζ) :=
    (hβ ζ hζ).2
  obtain ⟨p, hp⟩ := exists_isCovectorOf_withConstant hG hz hv h hs ht (m ≫ m₂)
    (hasFibreProducts_prod_pointsStack i hG) hβ' hζ₂ hξ₂
  refine ⟨p, fun {F' γ} e he => ?_⟩
  have hγ ⦃x : G.obj⦄ (ξ : Covector x) (hξ : IsCovectorOf γ ξ) : ξ.IsIsotropic := by
    obtain ⟨ζ, hζ, h⟩ := exists_isCovectorOf_of_withConstant i p hG hβ' e he hξ
    intro D
    exact (h (𝟙 _) D).symm.trans ((hβ ζ hζ).1 D)
  have hy₂ (l) : ζ₂.coordinates c (m ≫ m₂) l =
      ((G.prod (pointsStack X ι)).p.map m₂).hom (ζ.coordinates c m l) :=
    hext m _ _ fun a => congrArg (fun f => f.hom (c.deriv l a))
      ((G.prod (pointsStack X ι)).p.map_comp m m₂)
  let ρ := ((G.prod (pointsStack X ι)).p.map m₂).hom
  have hρ (a) (ha : ρ a = 0) : a = 0 := by
    obtain ⟨r, rfl⟩ := hy.2 a
    let := hζ₂.1.toField
    rw [AlgHom.commutes, map_eq_zero] at ha
    rw [ha, map_zero]
  obtain ⟨ξ, hξ, h₁⟩ := exists_coordinates_eq hG hγ hz s (f ≫ (m ≫ m₂).fst) (hp e he)
    (y := y.fst) hy (f ≫ m.fst) (η := fun l => ζ.coordinates c m l.castSucc) fun P hP => by
      refine hρ _ ((MvPolynomial.eval₂_comp_left ρ.toRingHom _ _ P).trans (Eq.trans ?_ hP))
      refine congrArg₂ (fun f η => P.eval₂ f η) ?_ (funext fun l => ?_)
      · exact RingHom.ext fun r => congrArg (fun f => f.hom r)
          ((G.p.map_comp (f ≫ m.fst) m₂.fst).symm.trans
            (congrArg G.p.map (Category.assoc f m.fst m₂.fst)))
      · exact (hy₂ _).symm.trans ((hξ₂ (m ≫ m₂) _).trans
          ((congrFun (ξ₂.coordinates_eq_snoc hs (m ≫ m₂).fst) _).trans (Fin.snoc_castSucc _ _ _)))
  exact ⟨ξ, hξ, congrFun h₁⟩

omit hv h hs ht m in
/-- **Covectors over the constants of the members** of a family along the curve are dense: a
function that is not zero at a covector of the family is not zero at one of them. -/
theorem exists_isConstantCovectorOf_member [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] [IsIntegral X.left] [Subsingleton ι] (i : ι)
    (hβ : ∀ ⦃x : (G.prod (pointsStack X ι)).obj⦄ (ζ : Covector x), IsCovectorOf β ζ →
      ζ.IsIsotropic ∧ ∃ ξ : Covector x.fst, ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ x)
        (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)
    (hζ : IsCovectorOf β ζ) {ξ : Covector y.fst}
    (hξ : ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ y)
      (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)
    (s : CoordinateSystem k (G.p.obj z) (Fin n)) (g : z ⟶ y.fst)
    {P : MvPolynomial (Fin n) (G.p.obj z)}
    (hP : P.eval₂ (G.p.map g).hom.toRingHom (ξ.coordinates s g) ≠ 0) :
    ∃ p : ι → (testScheme (CommAlgCat.of k k) ⟶ X),
      ∀ {F' : StableHomotopy (isStableCategory_qcoh G.deRham)} {γ : K →ₐ[k] End F'}
        (e : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (deRhamMap (withConstant p G)))).obj F),
        (∀ a, γ a ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (β a)) →
          ∃ (x : G.obj) (h : z ⟶ x) (ξ' : Covector x), IsConstantCovectorOf γ ξ' ∧
            P.eval₂ (G.p.map h).hom.toRingHom (ξ'.coordinates s h) ≠ 0 ∧
              ∀ P' : MvPolynomial (Fin n) (G.p.obj z),
                P'.eval₂ (G.p.map g).hom.toRingHom (ξ.coordinates s g) = 0 →
                  P'.eval₂ (G.p.map h).hom.toRingHom (ξ'.coordinates s h) = 0 := by
  have hy : IsField ((pointsStack X ι).p.obj y.snd) :=
    (CommAlgCat.algEquivOfIso (eqToIso y.base_eq)).toMulEquiv.isField hζ.1
  obtain ⟨w, hw, _, _, ⟨t⟩, ⟨a⟩⟩ := exists_chart_pointsStack i 1 hy
  obtain ⟨v, f, g₀, hfg⟩ := (isProduct_prod G (pointsStack X ι)).exists_tensorPoint z w
  have he {x : (G.prod (pointsStack X ι)).obj} (f' : z ⟶ x.fst) (g' : w ⟶ x.snd) :
      ∃! φ : v ⟶ x, f ≫ φ.fst = f' ∧ g₀ ≫ φ.snd = g' :=
    (isProduct_prod G (pointsStack X ι)).existsUnique_of_tensorPoint hfg f' g'
  obtain ⟨φ, ⟨rfl, rfl⟩, -⟩ := he g a
  obtain ⟨-, -, _, -⟩ := exists_coordinates_of_bijective hfg t s
  obtain ⟨c, hc, hc', -, -⟩ := CoordinateSystem.exists_prod hfg s t
  have hv : (G.prod (pointsStack X ι)).HasInfinitesimalLifting v := .prod he hz hw
  let Q (P : MvPolynomial (Fin n) (G.p.obj z)) :
      MvPolynomial (Fin (n + 1)) ((G.prod (pointsStack X ι)).p.obj v) :=
    MvPolynomial.rename Fin.castSucc (P.map (G.p.map f).hom.toRingHom)
  have key {x : (G.prod (pointsStack X ι)).obj} (m : v ⟶ x) {ζ : Covector x} {ξ : Covector x.fst}
      (h : ∀ l : Fin n, ξ.coordinates s (f ≫ m.fst) l = ζ.coordinates c m l.castSucc)
      (P : MvPolynomial (Fin n) (G.p.obj z)) :
      (Q P).eval₂ ((G.prod (pointsStack X ι)).p.map m).hom.toRingHom (ζ.coordinates c m) =
        P.eval₂ (G.p.map (f ≫ m.fst)).hom.toRingHom (ξ.coordinates s (f ≫ m.fst)) := by
    refine (MvPolynomial.eval₂_rename _ _ _ _).trans ((MvPolynomial.eval₂_map _ _ _ _).trans ?_)
    exact congrArg₂ (fun f η => P.eval₂ f η) (RingHom.ext fun r =>
      congrArg (fun f => f.hom r) (G.p.map_comp f m.fst).symm) (funext fun l => (h l).symm)
  have h₀ := key φ (ζ := ζ) (ξ := ξ) fun l => ((hξ φ _).trans ((congrFun
    (ξ.coordinates_eq_snoc hc φ.fst) _).trans (Fin.snoc_castSucc _ _ _))).symm
  obtain ⟨x, m, ζ', hζ', h₁, h₂⟩ := exists_isConstantCovectorOf
    (hasFibreProducts_prod_pointsStack i hG) (fun x ζ hζ => (hβ ζ hζ).1) hv c φ
    hζ (f := Q P) (by rwa [h₀])
  obtain ⟨p, hp⟩ := exists_isConstantCovectorOf_withConstant hG hz hv
    (AlgHom.bijective_productMap_swap hfg) hc hc' m i hβ hζ'
  refine ⟨p, fun e he => ?_⟩
  obtain ⟨ξ', hξ', h₃⟩ := hp e he
  exact ⟨x.fst, f ≫ m.fst, ξ', hξ', by rwa [← key m h₃], fun P' hP' => by
    rw [← key m h₃]
    exact h₂ _ ((h₀ P').trans hP')⟩

end SatakeTheory.MainEquivalence

end
