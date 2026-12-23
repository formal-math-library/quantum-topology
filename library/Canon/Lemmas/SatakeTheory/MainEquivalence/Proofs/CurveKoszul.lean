import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChartArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CurvePoints
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ConstantCovectors
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.ParameterCovectors

/-!
# Koszul complexes of a family along the curve

Let the covectors of a half-twisted crystal with a point of the curve as a parameter be constant
along the curve, and let a chart of the gerbe isolate those with given values.  Then the twisted
restriction to the affine space in the chart is exact at all points of the curve if it is so at one.

## Main results

* `SatakeTheory.MainEquivalence.hasInfinitesimalLifting_pointsStack`: charts of the curve.
* `SatakeTheory.MainEquivalence.exactAt_sliceKoszul_atConstant_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral
  SatakeTheory.Tori SatakeTheory.CoarseFunctor.Joint SatakeTheory.Transforms Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Algebra

variable {k A B R : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] {f : A →ₐ[k] R} {g : B →ₐ[k] R}

/-- The factors of a tensor product may be exchanged. -/
private theorem bijective_productMap_comm
    (h : Function.Bijective (Algebra.TensorProduct.productMap g f)) :
    Function.Bijective (Algebra.TensorProduct.productMap f g) := by
  have h1 : Algebra.TensorProduct.productMap f g = (Algebra.TensorProduct.productMap g f).comp
      (Algebra.TensorProduct.comm k A B).toAlgHom := by ext <;> simp
  rw [h1]
  exact h.comp (Algebra.TensorProduct.comm k A B).bijective

/-- The kernel of the restriction to a point of the second factor. -/
private theorem ker_eq_span (h : Function.Bijective (Algebra.TensorProduct.productMap f g))
    {ε : R →ₐ[k] A} (hε : ∀ a, ε (f a) = a) {e : B →ₐ[k] k}
    (he : ∀ b, ε (g b) = algebraMap k A (e b)) {u : B} (hu : RingHom.ker e = Ideal.span {u}) :
    RingHom.ker ε = Ideal.span {g u} := by
  have h1 := Algebra.TensorProduct.ker_of_bijective_productMap h (f' := AlgHom.id k A)
    (g' := Algebra.ofId k A) (σ := AlgHom.id k A) (τ := e) ?_ Function.surjective_id
    (fun x => ⟨algebraMap k B x, e.commutes x⟩) (AlgHom.ext hε) (AlgHom.ext he)
  · have h2 : RingHom.ker (AlgHom.id k A) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id
    rw [h1, hu, Ideal.map_span, Set.image_singleton, h2, Ideal.map_bot, bot_sup_eq]
  · have h2 : Algebra.TensorProduct.productMap (AlgHom.id k A) (Algebra.ofId k A) =
        (Algebra.TensorProduct.rid k k A).toAlgHom := by ext; simp
    rw [h2]
    exact (Algebra.TensorProduct.rid k k A).bijective

end Algebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Affine open sets are points with one label that lift along thickenings. -/
theorem hasInfinitesimalLifting_pointsStack {ι : Type u} [Subsingleton ι] (i : ι)
    {B : CommAlgCat.{u} k} (j : (algSpec (.of k)).obj (op B) ⟶ X) [IsOpenImmersion j.left] :
    (pointsStack X ι).HasInfinitesimalLifting ⟨B, fun _ => j⟩ := by
  intro t t₀ π hs hz f
  obtain ⟨g, hg⟩ := hasInfinitesimalLifting_of_isOpenImmersion j ((evalLabel X ι i).map π) hs hz
    ((evalLabel X ι i).map f)
  have h : g.1 ≫ π.1 = f.1 := congrArg Subtype.val hg
  refine ⟨CategoryOfElements.homMk _ _ g.1 (funext fun l => ?_), CategoryOfElements.ext _ _ _ h⟩
  rw [← Subsingleton.elim i l]
  exact g.2

variable [IsAlgClosed k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Restriction

variable {ι : Type u} [Subsingleton ι] (i₀ : ι) {Y : ClassicalPrestack k}
  (hX : (Y.prod (pointsStack X ι)).HasFibreProducts) {a : Y.obj} {n : ℕ}
  (S : SliceChart Y a n) {c : Fin n → k} (hc : ∀ i, S.weight i ≠ 1 → c i = 0) {I : Finset (Fin n)}
  {v : Fin n → Derivation k (Y.p.obj S.point) (Y.p.obj S.point)} (hv : S.IsDualFrame c I v)
  {F : StableHomotopy (isStableCategory_qcoh (Y.prod (pointsStack X ι)).deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] {β : K →ₐ[k] End F}
  (hβ : ∀ ⦃x : (Y.prod (pointsStack X ι)).obj⦄ (ζ : Covector x), IsCovectorOf β ζ →
    ∃ ξ : Covector x.fst, S.Isolates c I ξ ∧ ∀ ⦃w : (Y.prod (pointsStack X ι)).obj⦄ (g : w ⟶ x)
      (D : tangentVectors (Y.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)

/-- The restriction of a crystal with a parameter to a point. -/
private abbrev restriction (F : StableHomotopy (isStableCategory_qcoh
    (Y.prod (pointsStack X ι)).deRham)) (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    StableHomotopy (isStableCategory_qcoh Y.deRham) :=
  (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (underlyingPullback (deRhamMap (withConstant (fun _ => x) Y)))).obj F

include i₀ hX hv hβ in
/-- The case of two points of a chart of the curve. -/
private theorem exactAt_sliceKoszul_chartPoint {B : CommAlgCat.{u} k} [IsDomain B]
    [Algebra.Smooth k B] (t : CoordinateSystem k B (Fin 1))
    (j : (algSpec (.of k)).obj (op B) ⟶ X) [IsOpenImmersion j.left] {e e' : B →ₐ[k] k}
    (he : ∀ f, f = e ∨ f = e' →
      RingHom.ker f = Ideal.span {t.coord 0 - algebraMap k B (f (t.coord 0))}) (q m : ℤ)
    (h : haveI := S.smooth
      (S.sliceKoszul hc
        ((chartCohomology S.point q).obj (restriction F (chartPoint j e)))).ExactAt m) :
    haveI := S.smooth
    (S.sliceKoszul hc
      ((chartCohomology S.point q).obj (restriction F (chartPoint j e')))).ExactAt m := by
  have := S.smooth
  let T := pointsStack X ι
  let v₀ : T.obj := ⟨B, fun _ => j⟩
  have hv₀ : T.HasInfinitesimalLifting v₀ := hasInfinitesimalLifting_pointsStack i₀ j
  have : Algebra.Smooth k (T.p.obj v₀) := inferInstanceAs (Algebra.Smooth k B)
  have : IsDomain (T.p.obj v₀) := inferInstanceAs (IsDomain B)
  let t₀ (f : B →ₐ[k] k) : CoordinateSystem k (T.p.obj v₀) (Fin 1) :=
    CoordinateSystem.translate t fun _ => f (t.coord 0)
  obtain ⟨P, p, r, hP₀⟩ := (isProduct_prod Y T).exists_tensorPoint S.point v₀
  have hP {y : (Y.prod T).obj} (f : S.point ⟶ y.fst) (g : v₀ ⟶ y.snd) :
      ∃! φ : P ⟶ y, p ≫ φ.fst = f ∧ r ≫ φ.snd = g :=
    (isProduct_prod Y T).existsUnique_of_tensorPoint hP₀ f g
  have hP' {y y' : (Y.prod T).obj} (i : P ⟶ y') [IsIso i] (f : S.point ⟶ y.fst) (g : v₀ ⟶ y.snd) :
      ∃! φ : y' ⟶ y, (p ≫ i.fst) ≫ φ.fst = f ∧ (r ≫ i.snd) ≫ φ.snd = g := by
    obtain ⟨φ, ⟨h₁, h₂⟩, h₃⟩ := hP f g
    have hi : i ≫ inv i ≫ φ = φ := IsIso.hom_inv_id_assoc i φ
    exact ⟨inv i ≫ φ, ⟨(Category.assoc _ _ _).trans ((congrArg (fun φ => p ≫ φ.fst) hi).trans h₁),
      (Category.assoc _ _ _).trans ((congrArg (fun φ => r ≫ φ.snd) hi).trans h₂)⟩,
      fun ψ ⟨h, h'⟩ => (IsIso.eq_inv_comp i).2 (h₃ (i ≫ ψ) ⟨(Category.assoc _ _ _).symm.trans h,
        (Category.assoc _ _ _).symm.trans h'⟩)⟩
  -- the chart of the product at a point of the curve
  have key {f : B →ₐ[k] k}
      (hf : RingHom.ker f = Ideal.span {t.coord 0 - algebraMap k B (f (t.coord 0))}) :
      ∃ (a' : (Y.prod T).obj) (S' : SliceChart (Y.prod T) a' (n + 1)) (i : P ⟶ S'.point)
        (_ : IsIso i) (ε : (Y.prod T).p.obj S'.point →ₐ[k] Y.p.obj S.point)
        (v' : Fin (n + 1) → _),
        S'.weight = Fin.snoc S.weight 0 ∧
        (∀ l : Fin n, S'.coordinates.coord l.castSucc =
          (Y.p.map (p ≫ i.fst)).hom (S.coordinates.coord l)) ∧
        S'.coordinates.coord (Fin.last n) =
          (T.p.map (r ≫ i.snd) ≫ eqToHom S'.point.base_eq).hom ((t₀ f).coord 0) ∧
        S'.IsDualFrame (Fin.snoc c 0) (I.map Fin.castSuccEmb) v' ∧
        (∀ y, ε ((Y.p.map (p ≫ i.fst)).hom y) = y) ∧
        RingHom.ker ε = Ideal.span {S'.coordinates.coord (Fin.last n)} ∧
        haveI := S'.smooth
        Nonempty ((derivedPullback ε).obj ((chartComplex S'.point).obj F) ≅
          (chartComplex S.point).obj (restriction F (chartPoint j f))) := by
    let x : ι → (testScheme (CommAlgCat.of k k) ⟶ X) := fun _ => chartPoint j f
    let e₀ : v₀ ⟶ groundPoint x := ⟨CommAlgCat.ofHom f, rfl⟩
    obtain ⟨a', -, -, S', i, -, _, -, -, hw, -, hp, hr, hfr⟩ := S.exists_prod hv₀ p r hP
      (t₀ f) (z := groundPoint x) Function.bijective_id e₀ hf
    obtain ⟨v', hv'⟩ := hfr c I v hv
    let s := withConstant x Y
    let c₀ : groundPoint x ⟶ (constantPoints x Y).obj S.point := constantMap fun _ => rfl
    obtain ⟨μ, ⟨hμ, hμ'⟩, -⟩ := hP (y := s.obj S.point) (𝟙 S.point) (e₀ ≫ c₀)
    let ε : (Y.prod T).p.obj S'.point →ₐ[k] Y.p.obj S.point := (imageMap s (inv i ≫ μ)).hom
    have hi : i ≫ inv i ≫ μ = μ := IsIso.hom_inv_id_assoc i μ
    have hε (y : Y.p.obj S.point) : ε ((Y.p.map (p ≫ i.fst)).hom y) = y := by
      have h1 : (p ≫ i.fst) ≫ (inv i ≫ μ).fst = 𝟙 S.point :=
        (Category.assoc _ _ _).trans ((congrArg (fun φ => p ≫ φ.fst) hi).trans hμ)
      exact (prod_map_fst (p := p ≫ i.fst) (inv i ≫ μ) y).trans
        ((congrArg (fun φ => (Y.p.map φ).hom y) h1).trans
          (congrArg (fun φ => φ.hom y) (Y.p.map_id S.point)))
    have hε' (b : B) : ε ((T.p.map (r ≫ i.snd) ≫ eqToHom S'.point.base_eq).hom b) =
        algebraMap k _ (f b) := by
      have h1 : (r ≫ i.snd) ≫ (inv i ≫ μ).snd = e₀ ≫ c₀ :=
        (Category.assoc _ _ _).trans ((congrArg (fun φ => r ≫ φ.snd) hi).trans hμ')
      exact (prod_map_snd (q := r ≫ i.snd) (inv i ≫ μ) b).trans
        (congrArg (fun φ : v₀ ⟶ (s.obj S.point).snd =>
          (T.p.map φ ≫ eqToHom (s.obj S.point).base_eq).hom b) h1)
    have := S'.smooth
    obtain ⟨E⟩ := nonempty_map_comp_chartComplex s (inv i ≫ μ)
    exact ⟨a', S', i, inferInstance, ε, v', hw, hp, hr, hv', hε,
      (ker_eq_span (bijective_productMap_comm (bijective_productMap_prod (hP' i))) hε hε' hf).trans
        (congrArg (fun u => Ideal.span {u}) hr.symm), ⟨E.app F⟩⟩
  obtain ⟨a₂, S₂, i₂, _, ε₂, v₂, hw₂, hp₂, hr₂, hv₂, hε₂, hl₂, ⟨E₂⟩⟩ := key (he e (.inl rfl))
  obtain ⟨a₁, S₁, i₁, _, ε₁, v₁, hw₁, hp₁, hr₁, hv₁, hε₁, hl₁, ⟨E₁⟩⟩ := key (he e' (.inr rfl))
  have hi : i₁ ≫ inv i₁ ≫ i₂ = i₂ := IsIso.hom_inv_id_assoc i₁ i₂
  have hpi : (p ≫ i₁.fst) ≫ (inv i₁ ≫ i₂).fst = p ≫ i₂.fst :=
    (Category.assoc _ _ _).trans (congrArg (fun φ => p ≫ φ.fst) hi)
  have hri : (r ≫ i₁.snd) ≫ (inv i₁ ≫ i₂).snd = r ≫ i₂.snd :=
    (Category.assoc _ _ _).trans (congrArg (fun φ => r ≫ φ.snd) hi)
  let g₁ : B →ₐ[k] (Y.prod T).p.obj S₁.point :=
    (T.p.map (r ≫ i₁.snd) ≫ eqToHom S₁.point.base_eq).hom
  let g₂ : B →ₐ[k] (Y.prod T).p.obj S₂.point :=
    (T.p.map (r ≫ i₂.snd) ≫ eqToHom S₂.point.base_eq).hom
  have hJ (b : B) : ((Y.prod T).p.map (inv i₁ ≫ i₂)).hom (g₁ b) = g₂ b :=
    (prod_map_snd (q := r ≫ i₁.snd) (inv i₁ ≫ i₂) b).trans (congrArg (fun φ : v₀ ⟶ S₂.point.snd =>
      (T.p.map φ ≫ eqToHom S₂.point.base_eq).hom b) hri)
  have hg₂ : S₂.coordinates.coord (Fin.last n) = ((Y.prod T).p.map (inv i₁ ≫ i₂)).hom
      (g₁ ((t₀ e').coord 0)) + algebraMap k _ (e' (t.coord 0) - e (t.coord 0)) := by
    refine hr₂.trans (Eq.trans ?_ (congrArg (· + _) (hJ _).symm))
    change g₂ (t.coord 0 - algebraMap k B (e (t.coord 0))) =
      g₂ (t.coord 0 - algebraMap k B (e' (t.coord 0))) + _
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_sub, sub_add_sub_cancel]
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (Y.p.obj S.point))) q
  refine (exactAt_sliceKoszul_congr S hc (H.mapIso E₁)).1 (exactAt_sliceKoszul_of_parameter hX hβ
    (j := inv i₁ ≫ i₂) (t := t₀ e') (g := g₁)
    (bijective_productMap_comm (bijective_productMap_prod (hP' i₁))) hw₁ hw₂ hp₁ ?_ hr₁ hg₂ hc hv₁
    hv₂ hε₁ hl₁ ?_ hl₂ ((exactAt_sliceKoszul_congr S hc (H.mapIso E₂)).2 h))
  · rwa [hpi]
  · rwa [hpi]

end Restriction

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {a : (squareRootGerbe L).obj} {n : ℕ} (S : SliceChart (squareRootGerbe L) a n) {c : Fin n → k}
  (hc : ∀ j, S.weight j ≠ 1 → c j = 0) {I : Finset (Fin n)}
  {v : Fin n → Derivation k ((squareRootGerbe L).p.obj S.point)
    ((squareRootGerbe L).p.obj S.point)} (hv : S.IsDualFrame c I v)
  {N : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))} {K : Type u} [CommRing K]
  [IsNoetherianRing K] [Algebra k K]
  {β : K →ₐ[k] End ((onGerbeProd L _).obj N)}
  (hβ : ∀ ⦃x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (ζ : Covector x),
    IsCovectorOf β ζ → ∃ ξ : Covector x.fst, S.Isolates c I ξ ∧
      ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (g : w ⟶ x)
        (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
          ζ.toFun g D = ξ.toFun g.fst D)

include hv hβ

/-- **The twisted restriction to an affine space does not depend on the point of the curve.** -/
theorem exactAt_sliceKoszul_atConstant_iff
    (p p' : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) (q m : ℤ) :
    haveI := S.smooth
    (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
        (atConstant L p)).obj N)))).ExactAt m ↔
    (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
        (atConstant L p')).obj N)))).ExactAt m := by
  have := S.smooth
  let G := squareRootGerbe L
  let T := pointsStack X (Labels.{u} 0)
  have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift (Fin 1)))
  let i₀ : Labels.{u} 0 := ⟨0⟩
  have e (p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) :
      (onGerbe L).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L p)).obj N) =
          restriction ((onGerbeProd L T).obj N) (p i₀) := by
    have hp : (fun _ => p i₀) = p := funext fun i => congrArg p (Subsingleton.elim i₀ i)
    have h : atConstant L p ≫ (halfTwisted L).ι = (halfTwistedProd L T).ι ≫
        underlyingPullback (deRhamMap (withConstant p G)) := negatedPullback_ι _ _
    rw [restriction, hp]
    exact Functor.congr_obj ((StableHomotopy.map_comp _ _).symm.trans
      ((congrArg (StableHomotopy.map _ _) h).trans (StableHomotopy.map_comp _ _))) N
  have hX : (G.prod T).HasFibreProducts :=
    (isProduct_comp_evalLabel i₀ (isProduct_prod G T)).hasFibreProducts
      (hasFibreProducts_squareRootGerbe_bunStack L) (hasFibreProducts_schemePoints X)
  have key (p p' : testScheme (CommAlgCat.of k k) ⟶ X) (h : (S.sliceKoszul hc
      ((chartCohomology S.point q).obj (restriction ((onGerbeProd L T).obj N) p))).ExactAt m) :
      (S.sliceKoszul hc
        ((chartCohomology S.point q).obj (restriction ((onGerbeProd L T).obj N) p'))).ExactAt m :=
    of_curve (E := fun x => (S.sliceKoszul hc ((chartCohomology S.point q).obj
      (restriction ((onGerbeProd L T).obj N) x))).ExactAt m) (fun B _ _ t j _ f f' hf h =>
        exactAt_sliceKoszul_chartPoint i₀ hX S hc hv hβ t j hf q m h) h
  rw [e, e]
  exact ⟨key _ _, key _ _⟩

end SatakeTheory.MainEquivalence

end
