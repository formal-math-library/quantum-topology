import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.RationalCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.RestrictedCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ConstantCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.RationalCovectors
import Canon.Lemmas.SatakeTheory.VacuumChart.ProductChart

/-!
# Covectors at points of the curve

Let the covectors of a half-twisted crystal with a point of the curve as a parameter vanish along
the curve.  Then the covectors of its restrictions to points of the curve are covectors of the
crystal: on suitable charts the fixed point is the zero set of a coordinate.

## Main results

* `SatakeTheory.MainEquivalence.exists_chart_withConstant`: the charts.
* `SatakeTheory.MainEquivalence.exists_isCovectorOf_of_atConstant`: the covectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.Transforms
  LanglandsSpectral SatakeTheory.Tori TensorProduct
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.Joint (chartAction)

/-- The coordinates of a covector on a point with one more coordinate. -/
theorem DerivedGeometry.ClassicalPrestack.Covector.coordinates_eq_snoc {k : Type u} [Field k]
    {Y : ClassicalPrestack k} {w v x : Y.obj} (ξ : Covector x) {n : ℕ}
    {s : CoordinateSystem k (Y.p.obj w) (Fin n)} {c : CoordinateSystem k (Y.p.obj v) (Fin (n + 1))}
    {m : w ⟶ v} (hc : ∀ i, c.coord i.castSucc = (Y.p.map m).hom (s.coord i)) (g : v ⟶ x) :
    ξ.coordinates c g = Fin.snoc (ξ.coordinates s (m ≫ g)) 0 := by
  funext j
  rw [ξ.coordinates_comp s c m g j]
  simp only [← hc, c.deriv_coord]
  induction j using Fin.lastCases with
  | last => simp [eq_comm (a := Fin.last n)]
  | cast j => simp

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {G : ClassicalPrestack k}

section Chart

variable {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] {ι : Type u}
  [Subsingleton ι] (p : ι → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- **Charts around a constant point**: a chart of a prestack is the zero set of a further
coordinate in a chart of its product with the curve. -/
theorem exists_chart_withConstant (i : ι) {w : G.obj} (hw : G.HasInfinitesimalLifting w)
    [Algebra.Smooth k (G.p.obj w)] {n : ℕ} (s : CoordinateSystem k (G.p.obj w) (Fin n)) :
    ∃ (v : (G.prod (pointsStack X ι)).obj)
      (_ : (G.prod (pointsStack X ι)).HasInfinitesimalLifting v)
      (_ : Algebra.Smooth k ((G.prod (pointsStack X ι)).p.obj v))
      (c : CoordinateSystem k ((G.prod (pointsStack X ι)).p.obj v) (Fin (n + 1))) (m : w ⟶ v.fst)
      (φ : v ⟶ (withConstant p G).obj w), m ≫ φ.fst = 𝟙 w ∧
        RingHom.ker ((G.prod (pointsStack X ι)).p.map φ).hom = Ideal.span {c.coord (Fin.last n)} ∧
          ∀ i, c.coord i.castSucc = (G.p.map m).hom (s.coord i) := by
  let T := pointsStack X ι
  let q := fiberProductFst G.toFinal T.toFinal
  let r := (fiberProductSnd G.toFinal T.toFinal).comp (evalLabel X ι i)
  have h : IsProduct q r := isProduct_comp_evalLabel i (isProduct_prod G T)
  obtain ⟨u, hu, _, t, e, he⟩ := exists_chart_rationalPoint 1 (p i)
  let z := (withConstant p G).obj w
  let z₀ : (schemePoints X).obj := ⟨.of k k, p i⟩
  let a : z₀ ⟶ r.obj z :=
    CategoryOfElements.homMk _ _ (CommAlgCat.ofHom (Algebra.ofId k _)) rfl
  obtain ⟨v, m, n', hv⟩ := h.exists_tensorPoint w u
  obtain ⟨φ, ⟨h₁, h₂⟩, -⟩ := h.existsUnique_of_tensorPoint hv (e' := z) (𝟙 w) (e ≫ a)
  obtain ⟨-, -, hs, -⟩ := exists_coordinates_of_bijective hv t s
  obtain ⟨c, hc, hc', -, -⟩ := CoordinateSystem.exists_prod hv s t
  refine ⟨v, h.hasInfinitesimalLifting hw hu hv, hs, c, m, φ, h₁, ?_, hc⟩
  have h' : Function.Bijective (Algebra.TensorProduct.productMap (Algebra.ofId k (G.p.obj w))
      (AlgHom.id k (G.p.obj w))) := by
    have h₃ : Algebra.TensorProduct.productMap (Algebra.ofId k (G.p.obj w))
        (AlgHom.id k (G.p.obj w)) = (Algebra.TensorProduct.lid k (G.p.obj w)).toAlgHom :=
      Algebra.TensorProduct.ext' fun a b => by simp [Algebra.ofId_apply, Algebra.smul_def]
    rw [h₃]
    exact (Algebra.TensorProduct.lid k (G.p.obj w)).bijective
  let σ : (schemePoints X).p.obj u →ₐ[k] k := ((schemePoints X).p.map e).hom
  have h₃ : (imageMap q (w := z) (𝟙 w)).hom = AlgHom.id k (G.p.obj w) :=
    congrArg CommAlgCat.Hom.hom ((Category.comp_id _).trans (G.p.map_id w))
  refine (Algebra.TensorProduct.ker_of_bijective_productMap hv h' (σ := σ)
    (τ := AlgHom.id k (G.p.obj w)) (fun b => ⟨algebraMap k _ b, AlgHom.commutes σ b⟩)
    Function.surjective_id
    (congrArg CommAlgCat.Hom.hom ((imageMap_map r n' φ).symm.trans (congrArg (imageMap r) h₂)))
    ((congrArg CommAlgCat.Hom.hom ((imageMap_map q m φ).symm.trans
      (congrArg (imageMap q) h₁))).trans h₃)).trans ?_
  have h₄ : RingHom.ker σ = Ideal.span {t.coord 0} :=
    he.trans (congrArg Ideal.span (Set.range_unique (f := t.coord)))
  rw [h₄, (RingHom.injective_iff_ker_eq_bot _).1 (Function.injective_id (α := G.p.obj w)),
    Ideal.map_span, Set.image_singleton, ← hc', Ideal.map_bot, sup_bot_eq]

end Chart

/-- **Restrictions to points of the curve**, as crystals with the action of an algebra. -/
theorem exists_iso_atConstant [CharZero k] {A : Type*} [CommRing A] [Algebra k A] {W : ClassicalPrestack k}
    {L : StackLine W} {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
    {N : HoHalfTwistedProd L (pointsStack X ι)} {β : A →ₐ[k] End ((onGerbeProd L _).obj N)}
    {p : ι → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {γ : A →ₐ[k] End ((onGerbe L).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L p)).obj N))}
    (hγ : ∀ a, ∃ f : N ⟶ N, (onGerbeProd L _).map f = β a ∧ (onGerbe L).map ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
        (atConstant L p)).map f) = γ a) :
    ∃ e : (onGerbe L).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L p)).obj N) ≅
      (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (deRhamMap (withConstant p (squareRootGerbe L))))).obj
          ((onGerbeProd L _).obj N),
      ∀ a, γ a ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (β a) := by
  let i := isStableCategory_halfTwistedProd L (pointsStack X ι)
  let j := isStableCategory_halfTwisted L
  let q (Y : ClassicalPrestack k) := isStableCategory_qcoh Y.deRham
  let P := underlyingPullback (deRhamMap (withConstant p (squareRootGerbe L)))
  have h₀ : atConstant L p ≫ (halfTwisted L).ι = (halfTwistedProd L _).ι ≫ P :=
    negatedPullback_ι _ _
  have h : StableHomotopy.map i j (atConstant L p) ⋙ StableHomotopy.map j (q _) (halfTwisted L).ι =
      StableHomotopy.map i (q _) (halfTwistedProd L _).ι ⋙ StableHomotopy.map (q _) (q _) P := by
    rw [← StableHomotopy.map_comp, h₀, StableHomotopy.map_comp]
  refine ⟨(eqToIso h).app N, fun a => ?_⟩
  obtain ⟨f, hf, hf'⟩ := hγ a
  rw [← hf, ← hf']
  exact (eqToIso h).hom.naturality f

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]

/-- If the covectors of a crystal vanish on a coordinate field, then so do those of its modules with
values in any field. -/
theorem eq_zero_of_forall_isCovectorOf {Y : ClassicalPrestack k} (hY : Y.HasFibreProducts)
    {F : StableHomotopy (isStableCategory_qcoh Y.deRham)} {α : K →ₐ[k] End F} {w : Y.obj}
    [Algebra.Smooth k (Y.p.obj w)] (hw : Y.HasInfinitesimalLifting w) {n : ℕ}
    {c : CoordinateSystem k (Y.p.obj w) (Fin n)} {j : Fin n}
    (h₀ : ∀ ⦃x : Y.obj⦄ (g : w ⟶ x) (ζ : Covector x), IsCovectorOf α ζ → ζ.coordinates c g j = 0)
    {i : ℤ} {L : Type u} [Field L] {q : K ⊗[k] Y.p.obj w →+* L} {η : Fin n → L}
    (h : c.IsCharacteristic (chartAction α c i) q η) : η j = 0 := by
  let τ := algebraMap L (AlgebraicClosure L)
  let _ : Algebra k (AlgebraicClosure L) := ((τ.comp q).comp (algebraMap k _)).toAlgebra
  let q' : K ⊗[k] Y.p.obj w →ₐ[k] AlgebraicClosure L := ⟨τ.comp q, fun _ => rfl⟩
  have hq : Algebra.TensorProduct.productMap (q'.comp Algebra.TensorProduct.includeLeft)
      ((q'.comp Algebra.TensorProduct.includeRight).comp (Y.p.map (𝟙 w)).hom) = q' :=
    Algebra.TensorProduct.ext' fun a b => by simp [← map_mul]
  obtain ⟨x, m, e, ζ, hζ, -, hη⟩ := exists_isCovectorOf hY hw c (𝟙 w) (i := i) (η := τ ∘ η) _ _
    ((congrArg (fun f => c.IsCharacteristic (chartAction α c i) (AlgHom.toRingHom f) (τ ∘ η))
      hq).mpr ((c.isCharacteristic_comp_iff _ τ.injective _ _).2 h))
  rw [← map_eq_zero τ, ← map_eq_zero_iff e e.injective]
  exact (hη j).symm.trans (h₀ _ ζ hζ)

/-- **Covectors of the restriction to a point of the curve**, for crystals on the product. -/
theorem exists_isCovectorOf_of_withConstant {X : Over (Spec (CommRingCat.of k))}
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] {ι : Type u} [Subsingleton ι] (i : ι)
    (p : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) (hG : G.HasFibreProducts)
    {F : StableHomotopy (isStableCategory_qcoh (G.prod (pointsStack X ι)).deRham)}
    {F' : StableHomotopy (isStableCategory_qcoh G.deRham)} {β : K →ₐ[k] End F} {γ : K →ₐ[k] End F'}
    (hβ : ∀ ⦃x : (G.prod (pointsStack X ι)).obj⦄ (ζ : Covector x), IsCovectorOf β ζ →
      ∃ ξ : Covector x.fst, ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ x)
        (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)
    (e : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (deRhamMap (withConstant p G)))).obj F)
    (he : ∀ a, γ a ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (β a)) {z : G.obj}
    {ξ : Covector z} (hξ : IsCovectorOf γ ξ) : ∃ ζ : Covector ((withConstant p G).obj z),
      IsCovectorOf β ζ ∧ ∀ ⦃w : (G.prod (pointsStack X ι)).obj⦄ (g : w ⟶ (withConstant p G).obj z)
        (D : tangentVectors (G.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D := by
  obtain ⟨hz, hcl, χ, w, hw, n, s, g, _, q, h⟩ := hξ
  have : IsDomain (G.p.obj z) := hz.isDomain
  obtain ⟨v, hv, _, c, m, φ, hm, hφ, hc⟩ := exists_chart_withConstant p i hw s
  have hm' (r : G.p.obj w) : (G.p.map φ.fst).hom ((G.p.map m).hom r) = r :=
    congrArg (fun f => f.hom r) ((G.p.map_comp m φ.fst).symm.trans
      ((congrArg G.p.map hm).trans (G.p.map_id w)))
  have hGT := (isProduct_comp_evalLabel i (isProduct_prod G (pointsStack X ι))).hasFibreProducts hG
    (hasFibreProducts_schemePoints X)
  have h₁ (i : ℤ) (L : Type u) [Field L] (q) (η : Fin (n + 1) → L)
      (h : c.IsCharacteristic (chartAction β c i) q η) : η (Fin.last n) = 0 := by
    refine eq_zero_of_forall_isCovectorOf hGT hv (fun x g ζ hζ => ?_) h
    obtain ⟨ξ, hξ⟩ := hβ ζ hζ
    exact (hξ g _).trans ((congrFun (ξ.coordinates_eq_snoc hc g.fst) _).trans (Fin.snoc_last _ _))
  have h₂ : Function.Surjective (imageMap (withConstant p G) φ).hom := fun r => ⟨_, hm' r⟩
  have h₃ : RingHom.ker (imageMap (withConstant p G) φ).hom = Ideal.span {c.coord (Fin.last n)} :=
    hφ
  have h₄ (i : Fin n) : (imageMap (withConstant p G) φ).hom (c.coord i.castSucc) = s.coord i :=
    (congrArg (G.p.map φ.fst).hom (hc i)).trans (hm' _)
  have key := isCharacteristic_of_restriction (withConstant p G) φ h₂ h₃ h₄ h₁ e he h
  let ζ : Covector ((withConstant p G).obj z) :=
    { toFun := fun _ g => ξ.toFun g.fst
      map_comp := fun _ _ m g D => ξ.map_comp m.fst g.fst D }
  refine ⟨ζ, ⟨hz, hcl, χ, v, hv, n + 1, c, φ ≫ (withConstant p G).map g, inferInstance, q, ?_⟩,
    fun _ _ _ => rfl⟩
  have h₅ : ζ.coordinates c (φ ≫ (withConstant p G).map g) =
      (Fin.snoc (ξ.coordinates s g) 0 : Fin (n + 1) → G.p.obj z) :=
    (ξ.coordinates_eq_snoc hc (φ.fst ≫ g)).trans
      (congrArg (fun g => (Fin.snoc (ξ.coordinates s g) 0 : Fin (n + 1) → G.p.obj z))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hm).trans (Category.id_comp g))))
  have h₆ : Algebra.TensorProduct.productMap χ
      ((G.prod (pointsStack X ι)).p.map (φ ≫ (withConstant p G).map g)).hom =
        (Algebra.TensorProduct.productMap χ (G.p.map g).hom).comp
          (Algebra.TensorProduct.map (AlgHom.id k K) (imageMap (withConstant p G) φ).hom) :=
    Algebra.TensorProduct.ext' fun a r =>
      (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
        ((congrArg (fun f => χ a * f.hom r) (G.p.map_comp φ.fst g)).trans
          (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).symm)
  exact (iff_of_eq (congrArg₂ (fun f η => c.IsCharacteristic (chartAction β c q)
    (AlgHom.toRingHom f) η) h₆ h₅)).2 key

/-- **Covectors of the restriction to a point of the curve.** -/
theorem exists_isCovectorOf_of_atConstant [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
    {N : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))}
    {β : K →ₐ[k] End ((onGerbeProd L _).obj N)}
    (hβ : ∀ ⦃x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (ζ : Covector x),
      IsCovectorOf β ζ → ∃ ξ : Covector x.fst,
        ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (g : w ⟶ x)
          (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
            ζ.toFun g D = ξ.toFun g.fst D)
    (p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    {γ : K →ₐ[k] End ((onGerbe L).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L p)).obj N))}
    (hγ : ∀ a, ∃ f : N ⟶ N, (onGerbeProd L _).map f = β a ∧ (onGerbe L).map ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
        (atConstant L p)).map f) = γ a)
    {z : (squareRootGerbe L).obj} {ξ : Covector z} (hξ : IsCovectorOf γ ξ) :
    ∃ ζ : Covector ((withConstant p (squareRootGerbe L)).obj z), IsCovectorOf β ζ ∧
      ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄
        (g : w ⟶ (withConstant p (squareRootGerbe L)).obj z)
        (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
          ζ.toFun g D = ξ.toFun g.fst D := by
  have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
  obtain ⟨e, he⟩ := exists_iso_atConstant hγ
  exact exists_isCovectorOf_of_withConstant (ULift.up 0) p
    (hasFibreProducts_squareRootGerbe_bunStack L) hβ e he hξ

end SatakeTheory.MainEquivalence

end
