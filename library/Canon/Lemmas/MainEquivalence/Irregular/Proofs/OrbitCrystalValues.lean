import Canon.Lemmas.MainEquivalence.Covectors.ClosedFieldRoots
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ValuesAlong
import Canon.Lemmas.MainEquivalence.Hecke.LatticeLoops
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.BundleFamily
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.JetVariations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers

/-!
# Values of orbit crystals

A crystal on bundles makes a crystal with parameters on the affine Grassmannian, and a half-twisted
crystal on the lattices, with the jets of a section as parameters, if arcs act on it.  Near a loop,
this crystal is given by the crystal on bundles, and the covectors of the changed bundles have
values on its fields.

## Main results

* `SatakeTheory.MainEquivalence.exists_isValueAlong`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  TensorProduct LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra LanglandsSpectral
open DerivedGeometry.Prestack (isStableCategory_qcoh schemeDeRham)
open LaurentSeries (mapCoeffAlgHom)
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory Opposite
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.MainEquivalence

/-- Maps from a reduced and a smooth algebra factor through a reduced algebra, smooth over the first
one. -/
theorem exists_smooth_coproduct {k : Type u} [Field k] {B J K : CommAlgCat.{u} k} [IsReduced B]
    [Algebra.Smooth k J] (y : B ⟶ K) (z : J ⟶ K) :
    ∃ (C : CommAlgCat.{u} k) (r : B ⟶ C) (s : J ⟶ C) (κ : C ⟶ K), IsReduced C ∧
      (Algebra.TensorProduct.productMap r.hom s.hom).toRingHom.Smooth ∧ r ≫ κ = y ∧ s ≫ κ = z := by
  refine ⟨.of k (B ⊗[k] J), CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight,
    CommAlgCat.ofHom (Algebra.TensorProduct.productMap y.hom z.hom), ?_, ?_,
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _),
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)⟩
  · exact SatakeTheory.isReduced_of_smooth B (B ⊗[k] J)
  · have h : Algebra.TensorProduct.productMap (R := k) (A := B) (B := J)
        Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight = AlgHom.id k _ :=
      Algebra.TensorProduct.ext' fun b j => by simp
    exact Eq.mpr (congrArg (fun f : B ⊗[k] J →ₐ[k] B ⊗[k] J => f.toRingHom.Smooth) h) (.id _)

/-- Loops with lattices from one family change by arcs. -/
theorem exists_arc_of_latticeFamily {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ρ : MatrixRealisation k H} {N : ℕ} {A B K : CommAlgCat.{u} k} {q : A ⟶ B} {y : B ⟶ K}
    {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g) {γ : LoopGroup k H K}
    (hγ : OneLabel.HasLevel ρ N γ) {a : testScheme A ⟶ ρ.latticeAmbient N k}
    (e : loopPointOver hg = testHom q ≫ a) (h : testHom (q ≫ y) ≫ a = loopPointOver hγ) :
    ∃ d, γ * ArcGroup.toLoopGroup k H K d = pointsMap k H (mapCoeffAlgHom y.hom) g := by
  have he : loopPointOver hγ = loopPointOver (hg.push y) := by
    rw [← map_loopPointOver hg, e, ← h]
    exact (congrArg (· ≫ a) ((algSpec (.of k)).map_comp _ _)).trans (Category.assoc _ _ _)
  obtain ⟨d, hd⟩ := (loopPointOver_eq_iff _ _).1 he
  exact ⟨d, hd.trans (DiscChange.loops_ofUnit_one _ _)⟩

/-- A map of the points underneath lifts to square roots, along with the values of covectors. -/
theorem exists_hom_rootCovector {k : Type u} [Field k] {X : ClassicalPrestack k}
    {L : StackLine X} {a b : SquareRootPoint L} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (e : X.p.obj b.point ≅ .of k Ω) {x : X.obj} {h : x ⟶ a.point} (hh : IsIso (X.p.map h))
    (t : x ⟶ b.point) :
    ∃ u : a ⟶ b, X.p.map h ≫ (squareRootGerbe L).p.map u = X.p.map t ∧
      ∀ (ξ : Covector b.point) (D : tangentVectors ((squareRootGerbe L).p.map u).hom)
        (y : X.p.obj b.point), (∀ D' : tangentVectors (X.p.map t).hom,
          (∀ c, D'.1 c = D.1 ((X.p.map h).hom c)) → ξ.toFun t D' = y) →
            (rootCovector ξ).toFun u D = y := by
  have := X.isStronglyCocartesian h
  have : IsIso h := Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map h) h
  obtain ⟨u, hu⟩ := exists_squareRootPoint_hom a b e (inv h ≫ t)
  have hu' : h ≫ u.point = t := by rw [hu, IsIso.hom_inv_id_assoc]
  subst hu'
  exact ⟨u, (X.p.map_comp _ _).symm, fun ξ D _ hy => (ξ.map_comp h u.point D).symm.trans
    (hy ⟨_, comp_mem_tangentVectors h u.point D.2⟩ fun _ => rfl)⟩

section Multiples

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : CommAlgCat.{u} k} {W : ClassicalPrestack k}
  {Θ : StableHomotopy (isStableCategory_qcoh W.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham)}
  {A : Type u} [CommRing A] [Algebra k A] {F : StableHomotopy (isStableCategory_qcoh W.deRham)}
  {α : A →ₐ[k] End F}

/-- Multiples of the values at a framed loop are multiples of those of the crystal. -/
theorem isMultipleBy_of_framedLoop {w : W.obj} {f f' : R ⟶ W.p.obj w} (hf : f = f')
    {l l' : LoopGroup k H (W.p.obj w)} (hl : l = l')
    (i : Θ ⋙ chartRestriction (framedLoop f' l') ≅ chartRestriction w) {𝒱 : Type*} [Category* 𝒱]
    {Φ : 𝒱 ⥤ sheafColours ((schemeDeRham k).obj (testScheme (W.p.obj w)))}
    {Y : sheafColours ((schemeDeRham k).obj (testScheme (W.p.obj w)))} {y : A → (Y ⟶ Y)}
    (h : IsMultipleBy Φ y (fun a =>
      (toSheafColours _).map ((chartRestriction (framedLoop f l)).map (Θ.map (α a))))) :
    IsMultipleBy Φ y (fun a => (toSheafColours _).map ((chartRestriction w).map (α a))) := by
  subst hf hl
  exact h.of_iso_right ((toSheafColours _).mapIso (i.app F)) fun a =>
    ((toSheafColours _).map_comp _ _).symm.trans ((congrArg (toSheafColours _).map
      (i.hom.naturality (α a))).trans ((toSheafColours _).map_comp _ _))

variable [Algebra.Smooth k H] {m : ℕ} {ρ : MatrixRealisation k H} {N₀ : ℕ}
  {E : SchemeCrystals (ρ.latticeAmbient N₀ k ⊗ testScheme (jetBase H R m))} {ε : A →ₐ[k] End E}

/-- **The orbit crystal at a framed loop.** -/
theorem IsValueAlong.of_framedLoop {B C : CommAlgCat.{u} k} {g : LoopGroup k H B}
    {hg : OneLabel.HasLevel ρ N₀ g} (h : ∀ (C : CommAlgCat.{u} k) (r : B ⟶ C)
      (s : jetBase H R m ⟶ C), IsMultipleBy (colourPullback ((schemeDeRham k).map (testHom r)))
        (fun a => (toSheafColours _).map
          ((schemeInverse (lift (testHom r ≫ loopPointOver hg) (testHom s))).map (ε a)))
        (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (ofBase H R m ≫ s)
          (pointsMap k H (mapCoeffAlgHom s.hom) (jetLoop (𝟙 _)) *
            pointsMap k H (mapCoeffAlgHom r.hom) g))).map (Θ.map (α a)))))
    {a : testScheme B ⟶ ρ.latticeAmbient N₀ k} (ha : loopPointOver hg = a)
    (r : B ⟶ C) (s : jetBase H R m ⟶ C)
    (hrs : (Algebra.TensorProduct.productMap r.hom s.hom).toRingHom.Smooth)
    {f : R ⟶ C} (hf : ofBase H R m ≫ s = f) {l : LoopGroup k H C}
    (hl : jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g = l)
    {w : W.obj} {κ : C ⟶ W.p.obj w} (_ : IsIso κ) (hκ : HasRelativeLifting (r ≫ κ))
    (i : Θ ⋙ chartRestriction (framedLoop (f ≫ κ) (pointsMap k H (mapCoeffAlgHom κ.hom) l)) ≅
      chartRestriction w) :
    IsValueAlong ε α a (r ≫ κ) (s ≫ κ) where
  smooth := by
    have h := hrs.comp (RingHom.Smooth.of_bijective (f := κ.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso κ))
    refine Eq.mp (congrArg RingHom.Smooth ?_) h
    exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.ext' (g := κ.hom.comp
      (Algebra.TensorProduct.productMap r.hom s.hom)) (h := Algebra.TensorProduct.productMap
        (r ≫ κ).hom (s ≫ κ).hom) fun a b => by simp)
  hasRelativeLifting := hκ
  isMultipleBy := by
    subst ha hf hl
    have hl : pointsMap k H (mapCoeffAlgHom (s ≫ κ).hom) (jetLoop (𝟙 _)) *
        pointsMap k H (mapCoeffAlgHom (r ≫ κ).hom) g =
      pointsMap k H (mapCoeffAlgHom κ.hom)
        (jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g) := by
      rw [map_mul, map_jetLoop, map_jetLoop, Category.id_comp]
      rfl
    exact isMultipleBy_of_framedLoop (Category.assoc _ _ _).symm hl i (h _ _ _)

end Multiples

section Covectors

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)} {m : ℕ}
  {B C : CommAlgCat.{u} k} {ρ : MatrixRealisation k H} {N₀ : ℕ} {g : LoopGroup k H B}
  (hg : HasLevel ρ N₀ g) (hm : 2 * N₀ ≤ m) (r : B ⟶ C) (s : jetBase H P.algebra m ⟶ C)
  {f : P.algebra ⟶ C} (hf : ofBase H P.algebra m ≫ s = f) {l : LoopGroup k H C}
  (hl : jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g = l) {K : Type u} [Field K] [Algebra k K]

include hg hm hf hl in
/-- **Covectors at a root over a bundle with the jet of its section, changed by a loop.** -/
theorem RegluedRoot.exists_hom_ofGenerator [IsAlgClosed K] (hm0 : m ≠ 0) {γ : LoopGroup k H K}
    {z : jetBase H P.algebra m ⟶ .of k K} (c : RegluedRoot L P f (loopSection k H C l))
    (M : Glueing ((P.push (ofBase H P.algebra m ≫ z)).move (loopSection k H (.of k K)
      (jetLoop z * γ)))) {e₀ : L.module M.toBun}
    (he₀ : Submodule.span ((bunStack X (hopfGroup k H)).p.obj M.toBun) {e₀} = ⊤)
    (κ : C ⟶ .of k K) (hz : s ≫ κ = z) (e : ArcGroup k H K)
    (he : pointsMap k H (mapCoeffAlgHom (r ≫ κ).hom) g = γ * ArcGroup.toLoopGroup k H K e) :
    ∃ u : c.point ⟶ (SquareRootPoint.ofGenerator M.toBun e₀ he₀ : (squareRootGerbe L).obj),
      c.hom.map ≫ (squareRootGerbe L).p.map u = κ ∧
      ∀ (ξ : Covector (X := bunStack X (hopfGroup k H)) M.toBun)
        (D : DerivedGeometry.tangentVectors ((squareRootGerbe L).p.map u).hom)
        (v : PointDerivation k H) (i : ℕ), (∀ b, D.1 ((r ≫ c.hom.map).hom b) = 0) →
          (∀ p a, ∀ n < m, D.1 ((s ≫ c.hom.map).hom (jetCoordinate p n a)) = if i ≤ n then
            z.hom (jetCoordinate p (n - i) (PointDerivation.leftInvariant v a)) else 0) →
          (rootCovector (L := L) (P := .ofGenerator M.toBun e₀ he₀) ξ).toFun u D =
            M.loopForm ξ (tangentAdjoint γ⁻¹ (loopVector K v i)) := by
  obtain ⟨t, ht', h⟩ := exists_hom_loopForm hg hm r s hf hl hm0 c.glueing M κ hz e he
  let b : SquareRootPoint L := .ofGenerator M.toBun e₀ he₀
  have h' := exists_hom_rootCovector (a := c.point) (b := b)
    (Iso.refl (CommAlgCat.of k K)) (h := c.hom) c.isIso t
  obtain ⟨u, hu, h'⟩ := h'
  refine ⟨u, hu.trans ht', fun ξ D v i hr hs => h' ξ D _ fun D' hD => ?_⟩
  exact h ξ D' v i (fun b => (hD _).trans (hr b)) fun p a n hn => (hD _).trans (hs p a n hn)

end Covectors

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] [Algebra.Smooth k H]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)}
  (hP : ∀ E : Glueing P, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) E.toBun)
  {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
    StableHomotopy (isStableCategory_qcoh (framedLoops H P.algebra).deRham)}
  (hΘ : IsBundleFamily P Θ) {A : Type u} [CommRing A] [Algebra k A] {m : ℕ}
  [Algebra.Smooth k (jetBase H P.algebra m)] {ρ : MatrixRealisation k H} {N₀ : ℕ}
  (hm : 2 * N₀ ≤ m) (hm0 : m ≠ 0)
  {E : SchemeCrystals (ρ.latticeAmbient N₀ k ⊗ testScheme (jetBase H P.algebra m))}
  {ε : A →ₐ[k] End E} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {z : jetBase H P.algebra m ⟶ .of k Ω} {γ : LoopGroup k H Ω}
  (M : Glueing ((P.push (ofBase H P.algebra m ≫ z)).move
    (loopSection k H (.of k Ω) (jetLoop z * γ)))) {e₀ : L.module M.toBun}
  (he₀ : Submodule.span ((bunStack X (hopfGroup k H)).p.obj M.toBun) {e₀} = ⊤)

include hP hΘ hm hm0

/-- The orbit crystal near the point of a loop is given by the crystal on the gerbe. -/
theorem exists_isValueAlong_loopPointOver
    {F : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)} {α : A →ₐ[k] End F}
    {B : CommAlgCat.{u} k} [IsReduced B] {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N₀ g)
    (hE : ∀ (C : CommAlgCat.{u} k) (r : B ⟶ C) (s : jetBase H P.algebra m ⟶ C),
      IsMultipleBy (colourPullback ((schemeDeRham k).map (testHom r)))
        (fun a => (toSheafColours _).map
          ((schemeInverse (lift (testHom r ≫ loopPointOver hg) (testHom s))).map (ε a)))
        (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (ofBase H P.algebra m ≫ s)
          (pointsMap k H (mapCoeffAlgHom s.hom) (jetLoop (𝟙 _)) *
            pointsMap k H (mapCoeffAlgHom r.hom) g))).map (Θ.map (α a)))))
    {a : testScheme B ⟶ ρ.latticeAmbient N₀ k} (ha : loopPointOver hg = a) (y : B ⟶ .of k Ω)
    {d : ArcGroup k H Ω}
    (hd : γ * ArcGroup.toLoopGroup k H Ω d = pointsMap k H (mapCoeffAlgHom y.hom) g) :
    ∃ (w : (squareRootGerbe L).obj) (r : B ⟶ (squareRootGerbe L).p.obj w)
      (s : jetBase H P.algebra m ⟶ (squareRootGerbe L).p.obj w)
      (u : w ⟶ (SquareRootPoint.ofGenerator M.toBun e₀ he₀ : (squareRootGerbe L).obj)),
      r ≫ (squareRootGerbe L).p.map u = y ∧ s ≫ (squareRootGerbe L).p.map u = z ∧
        IsValueAlong ε α a r s ∧
          ∀ (ξ : Covector (X := bunStack X (hopfGroup k H)) M.toBun)
            (D : tangentVectors ((squareRootGerbe L).p.map u).hom) (v : PointDerivation k H)
            (i : ℕ), (∀ b, D.1 (r.hom b) = 0) →
              (∀ p a, ∀ n < m, D.1 (s.hom (jetCoordinate p n a)) = if i ≤ n then
                z.hom (jetCoordinate p (n - i) (PointDerivation.leftInvariant v a)) else 0) →
              (rootCovector (L := L) (P := .ofGenerator M.toBun e₀ he₀) ξ).toFun u D =
                M.loopForm ξ (tangentAdjoint γ⁻¹ (loopVector Ω v i)) := by
  obtain ⟨C, r, s, κ, hC, hrs, h₁, h₂⟩ := exists_smooth_coproduct y z
  have hc := hΘ.exists_iso C (ofBase H P.algebra m ≫ s)
    (jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g)
  refine hc.elim fun c hi => hi.elim fun i => ?_
  have he : pointsMap k H (mapCoeffAlgHom (r ≫ κ).hom) g =
      γ * ArcGroup.toLoopGroup k H Ω d := by rw [h₁, hd]
  have hu := c.exists_hom_ofGenerator hg hm r s rfl rfl hm0 M he₀ κ h₂ d he
  refine hu.elim fun u hu => ?_
  have hl := c.hasRelativeLifting hP hg hm r s rfl rfl hrs.formallySmooth
  have hv := IsValueAlong.of_framedLoop hE ha r s hrs rfl rfl (κ := c.hom.map) c.isIso hl i
  exact ⟨c.point, r ≫ c.hom.map, s ≫ c.hom.map, u,
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hu.1).trans h₁),
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hu.1).trans h₂), hv, hu.2⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
  (hE : ∀ (B C : CommAlgCat.{u} k) [IsReduced B] (g : LoopGroup k H B)
    (hg : OneLabel.HasLevel ρ N₀ g) (r : B ⟶ C) (s : jetBase H P.algebra m ⟶ C),
    IsMultipleBy (colourPullback ((schemeDeRham k).map (testHom r)))
      (fun a => (toSheafColours _).map
        ((schemeInverse (lift (testHom r ≫ loopPointOver hg) (testHom s))).map (ε a)))
      (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (ofBase H P.algebra m ≫ s)
        (pointsMap k H (mapCoeffAlgHom s.hom) (jetLoop (𝟙 _)) *
          pointsMap k H (mapCoeffAlgHom r.hom) g))).map (Θ.map (α a)))))
  (hγ : OneLabel.HasLevel ρ N₀ γ)

include hG T hE in
/-- **The orbit crystal on reduced schemes over the lattices**, near the lattice of a loop, is given
by the crystal on the gerbe.  The covectors of the bundle that the loop makes have, along the fields
on jets, the values of their linear form at conjugates. -/
theorem exists_isValueAlong (B : CommAlgCat.{u} k) [IsReduced B]
    (a : testScheme B ⟶ ρ.latticeAmbient N₀ k) (ha : Set.range a.left ⊆ latticeLocus ρ N₀ N₀)
    (y : B ⟶ .of k Ω) (hy : testHom y ≫ a = loopPointOver hγ) :
    ∃ (f : B) (w : (squareRootGerbe L).obj) (r : awayAlgebra f ⟶ (squareRootGerbe L).p.obj w)
      (s : jetBase H P.algebra m ⟶ (squareRootGerbe L).p.obj w)
      (u : w ⟶ (SquareRootPoint.ofGenerator M.toBun e₀ he₀ : (squareRootGerbe L).obj)),
      toAway f ≫ r ≫ (squareRootGerbe L).p.map u = y ∧ s ≫ (squareRootGerbe L).p.map u = z ∧
        IsValueAlong ε α (testHom (toAway f) ≫ a) r s ∧
          ∀ (ξ : Covector (X := bunStack X (hopfGroup k H)) M.toBun)
            (D : tangentVectors ((squareRootGerbe L).p.map u).hom) (v : PointDerivation k H)
            (i : ℕ), (∀ b, D.1 (r.hom b) = 0) →
              (∀ p a, ∀ n < m, D.1 (s.hom (jetCoordinate p n a)) = if i ≤ n then
                z.hom (jetCoordinate p (n - i) (PointDerivation.leftInvariant v a)) else 0) →
              (rootCovector (L := L) (P := .ofGenerator M.toBun e₀ he₀) ξ).toFun u D =
                M.loopForm ξ (tangentAdjoint γ⁻¹ (loopVector Ω v i)) := by
  have hf := exists_loop_of_lattice hG T le_rfl (R := B) a ha
    (PrimeSpectrum.comap y.hom.toRingHom ⊥)
  refine hf.elim fun f hf => hf.2.elim fun g hg => hg.elim fun hg e => ?_
  -- the field point lies in the open part where the loop is defined
  refine (exists_toAway_comp_eq y (isUnit_iff_ne_zero.2 hf.1)).elim fun y₁ hy₁ => ?_
  refine (exists_arc_of_latticeFamily hg hγ (q := toAway f) (y := y₁) e (by rwa [hy₁])).elim
    fun d hd => ?_
  have h := exists_isValueAlong_loopPointOver hP hΘ hm hm0 M he₀ hg (fun C r s => hE _ C g hg r s)
    e y₁ hd
  exact h.elim fun w h => h.elim fun r h => h.elim fun s h => h.elim fun u h =>
    ⟨f, w, r, s, u, (congrArg (toAway f ≫ ·) h.1).trans hy₁, h.2⟩

end SatakeTheory.MainEquivalence

end
