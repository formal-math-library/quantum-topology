import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.AffineNeighbourhoods
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AdaptedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ProductBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ShiftedCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothImages

/-!
# Characteristic covectors of crystals given by modifications

Where the types form a smooth scheme with a crystal that has a shifted structure sheaf as a retract,
covectors of the crystal that is modified give covectors of the crystal on the product.

## Main results

* `SatakeTheory.Transforms.IsAdapted.isHit`: the covectors on a chart.
* `SatakeTheory.Transforms.IsModified.exists_isHit`: the statement.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory Opposite
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct
open AlgebraicGeometry (Spec Scheme algSpec IsOpenImmersion)

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [Field k] {X Y : ClassicalPrestack k}

/-- **The pullback of a covector along a smooth map of charts** determines it. -/
theorem eq_of_pullback_eq_of_smooth {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {b : Y.obj}
    {w x : X.obj} {m : b ⟶ f.obj w} (hm : (imageMap f m).hom.toRingHom.FormallySmooth)
    (hb : Y.HasInfinitesimalLifting b) (hY : Y.HasFibreProducts) (g : w ⟶ x)
    {η η' : Covector (f.obj x)} (h : η.pullback f = η'.pullback f) : η = η' := by
  refine eq_of_toFun_eq hb (fun b' => (hY b b').imp fun _ h => h.imp fun _ h => h.imp
    fun _ h _ f g => h.1 f g) (g := m ≫ f.map g) (LinearMap.ext fun D => ?_)
  let τ := algebraIso f x
  have hτ (a : Y.p.obj b) : τ ((Y.p.map (m ≫ f.map g)).hom a) =
      (X.p.map g).hom ((imageMap f m).hom a) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (imageMap_map f m g)) a
  obtain ⟨E, hE, hED⟩ := exists_tangentVector_comp_eq hm (X.p.map g).hom
    (D := τ.toLinearMap ∘ₗ D.1) fun a a' => by
      refine (congrArg τ (D.2 a a')).trans ?_
      rw [map_add, map_mul, map_mul, hτ, hτ]
      rfl
  have key (ζ : Covector (f.obj x)) :
      ζ.toFun (m ≫ f.map g) D = τ.symm ((ζ.pullback f).toFun g ⟨E, hE⟩) := by
    refine (toFun_congr ζ rfl (LinearMap.ext fun a => ?_)).trans
      ((ζ.map_comp m (f.map g) (pushTangent f g ⟨E, hE⟩)).trans (τ.symm_apply_apply _).symm)
    exact (τ.symm_apply_eq.2 (LinearMap.congr_fun hED a)).symm
  rw [key η, key η', h]

/-- Extensions of covectors along isomorphisms are unique. -/
theorem IsExtension.eq_of_isIso {x y : X.obj} {m : x ⟶ y} [IsIso m] {ξ : Covector x}
    {ζ ζ' : Covector y} (h : ξ.IsExtension m ζ) (h' : ξ.IsExtension m ζ') : ζ = ζ' := by
  refine toFun_injective (funext fun w => funext fun g => LinearMap.ext fun D => ?_)
  let D₀ : tangentVectors (X.p.map (g ≫ inv m)).hom :=
    ⟨(X.p.map (inv m)).hom.toLinearMap ∘ₗ D.1, fun a b => by
      rw [Functor.map_comp]
      simp [D.2 a b]⟩
  have hm (a : X.p.obj y) : (X.p.map m).hom ((X.p.map (inv m)).hom a) = a := by
    simp
  have hg : g = (g ≫ inv m) ≫ m := by simp
  have key {θ : Covector y} (hθ : ξ.IsExtension m θ) :
      θ.toFun g D = (X.p.map m).hom (ξ.toFun (g ≫ inv m) D₀) :=
    (toFun_congr θ hg (D' := ⟨D.1, hg ▸ D.2⟩) rfl).trans (hθ _ D₀ _ fun a => (hm _).symm)
  exact (key h).trans (key h').symm

end DerivedGeometry.ClassicalPrestack.Covector

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

/-- A smooth map from a product of smooth algebras is smooth on the second factor. -/
theorem smooth_of_productMap {R S C : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing C] [Algebra k C] {φ : R →ₐ[k] C}
    {ψ : S →ₐ[k] C} (h : (Algebra.TensorProduct.productMap φ ψ).toRingHom.Smooth) :
    ψ.toRingHom.Smooth ∧ Algebra.Smooth k C := by
  have h1 : (algebraMap S (S ⊗[k] R)).Smooth := RingHom.smooth_algebraMap.2 inferInstance
  have h2 : ψ.toRingHom.Smooth := by
    have h3 := h1.comp ((RingHom.Smooth.of_bijective
      (Algebra.TensorProduct.comm k S R).bijective).comp h)
    exact (congrArg RingHom.Smooth (RingHom.ext fun c =>
      Algebra.TensorProduct.productMap_right_apply φ ψ c)).mp h3
  refine ⟨h2, RingHom.smooth_algebraMap.1 ?_⟩
  rw [← ψ.comp_algebraMap]
  exact (RingHom.smooth_algebraMap.2 inferInstance).comp h2

/-- A map out of a product of algebras is smooth if it is so on the tensor product. -/
theorem smooth_of_productMap_comp {R S C D : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] [CommRing C] [Algebra k C] [CommRing D] [Algebra k D] {φ : R →ₐ[k] C}
    {ψ : S →ₐ[k] C} (h : Function.Bijective (Algebra.TensorProduct.productMap φ ψ)) {g : C →ₐ[k] D}
    (hg : (Algebra.TensorProduct.productMap (g.comp φ) (g.comp ψ)).toRingHom.Smooth) :
    g.toRingHom.Smooth := by
  let ε := AlgEquiv.ofBijective _ h
  have h1 : Algebra.TensorProduct.productMap (g.comp φ) (g.comp ψ) = g.comp ε.toAlgHom :=
    Algebra.TensorProduct.ext' fun c c' => by simp [ε]
  have h2 : g = (g.comp ε.toAlgHom).comp ε.symm.toAlgHom :=
    AlgHom.ext fun c => (congrArg g (ε.apply_symm_apply c)).symm
  rw [h2, ← h1]
  exact (RingHom.Smooth.of_bijective (f := ε.symm.toRingEquiv.toRingHom) ε.symm.bijective).comp hg

/-- **Smooth charts in a smooth open part** of a scheme, through a point with values in a field. -/
theorem exists_chart_openPart {Γ : Over (Spec (.of k))} (U : Γ.left.Opens)
    [AlgebraicGeometry.Smooth (U.ι ≫ Γ.hom)] {y : (schemePoints Γ).obj}
    (hy : IsField ((schemePoints Γ).p.obj y)) (hyU : support y ⊆ U) :
    ∃ (v : (schemePoints (openPart U)).obj) (_ : (schemeMap (openPartι U)).obj v ⟶ y) (n : ℕ)
      (_ : CoordinateSystem k ((schemePoints Γ).p.obj ((schemeMap (openPartι U)).obj v)) (Fin n)),
      (schemePoints Γ).HasInfinitesimalLifting ((schemeMap (openPartι U)).obj v) ∧
        Algebra.Smooth k ((schemePoints Γ).p.obj ((schemeMap (openPartι U)).obj v)) := by
  have : AlgebraicGeometry.Smooth (openPart U).hom := ‹AlgebraicGeometry.Smooth (U.ι ≫ Γ.hom)›
  obtain ⟨L, z⟩ := y
  change (algSpec (.of k)).obj (op L) ⟶ Γ at z
  have hL : IsField L := hy
  let := hL.toField
  let p : PrimeSpectrum L := ⊥
  have hp : z.left p ∈ U := hyU ⟨p, rfl⟩
  have : AlgebraicGeometry.IsClosedImmersion (𝟙 (openPart U) : openPart U ⟶ openPart U).left :=
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion (𝟙 _))
  obtain ⟨R, r, -, -, hR, hr, ⟨ρ, hρ⟩, -, -⟩ :=
    exists_affine_neighbourhood (𝟙 (openPart U)) ⊤ ⟨z.left p, hp⟩ fun _ _ => trivial
  let ι := r ≫ openPartι U
  have hι : IsOpenImmersion ι.left := inferInstanceAs (IsOpenImmersion (r.left ≫ U.ι))
  obtain ⟨g, hg⟩ := exists_hom_of_range_subset ι z (by
    rintro _ ⟨q, rfl⟩
    refine ⟨ρ, (congrArg U.ι hρ).trans (congrArg z.left ?_)⟩
    exact Subsingleton.elim (α := PrimeSpectrum L) p q)
  let y₀ : (schemePoints Γ).obj := ⟨R, ι⟩
  let y : (schemePoints Γ).obj := ⟨L, z⟩
  let γ : y₀ ⟶ y := CategoryOfElements.homMk _ _ g hg
  have : Algebra.Smooth k ((schemePoints Γ).p.obj y₀) := hR
  obtain ⟨y₁, m, g₁, n, c, -, hm, hlift⟩ := exists_coordinates_near hy γ
  have hy₁ := hlift (hasInfinitesimalLifting_of_isOpenImmersion ι)
  have : Algebra.Smooth k ((schemePoints Γ).p.obj y₁) := smooth_of_smooth_map hm
  obtain ⟨v, rfl⟩ : ∃ v, (schemeMap (openPartι U)).obj v = y₁ :=
    ⟨⟨y₁.1, (algSpec (.of k)).map m.1.op ≫ r⟩, Sigma.ext rfl (heq_of_eq
      ((Category.assoc ((algSpec (.of k)).map m.1.op) r (openPartι U)).trans m.2))⟩
  exact ⟨v, g₁, n, c, hy₁, this⟩

section Characters

variable {W Z B : ClassicalPrestack k} {p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {A : Type u} [CommRing A] [Algebra k A]
  {x : Z.obj} (χ : A →ₐ[k] Z.p.obj x) {w v : W.obj}

/-- The character at the image of a second point. -/
theorem imageCharacter_comp_map (m : x ⟶ p.obj w) (i : w ⟶ v) :
    imageCharacter p q χ (m ≫ p.map i) =
      (B.p.map (q.map i)).hom.comp (imageCharacter p q χ m) := by
  refine AlgHom.ext fun a => (algebraIso q v).injective ?_
  refine ((algebraIso q v).apply_symm_apply _).trans (Eq.trans ?_ (algebraIso_map q i _).symm)
  refine Eq.trans ?_ (congrArg (W.p.map i).hom ((algebraIso q w).apply_symm_apply _).symm)
  refine (congrArg (algebraIso p v) ?_).trans (algebraIso_map p i _)
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (Z.p.map_comp m (p.map i))) _

end Characters

variable [CharZero k]

section Crystals

variable {X Y : ClassicalPrestack k}

/-- **Inverse images on an affine scheme** whose universal value is an image factor. -/
theorem Crystals.exists_pull_iso_comp (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {R : CommAlgCat.{u} k} (F : (affinePoints R).toBasedCategory ⥤ᵇ Y.toBasedCategory) {v : X.obj}
    (m : f.obj v ⟶ F.obj (universalPoint R)) :
    ∃ G : (affinePoints R).toBasedCategory ⥤ᵇ X.toBasedCategory,
      Nonempty (pull F ≅ pull f ⋙ pull G) := by
  let φ : X.p.obj v ⟶ R := eqToHom (f.w_obj v).symm ≫ imageMap F m
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack v ((affineMap φ).obj (universalPoint R))
  rw [universalHom_affineMap] at hn
  let G := (affineMap φ).comp (pointPrestack v)
  have h1 : Y.p.map (f.map n) ≫ eqToHom ((G.comp f).w_obj (universalPoint R)) = imageMap F m := by
    have h2 := imageMap_comp G f (𝟙 (f.obj v)) (z := universalPoint R) n
    rw [Category.id_comp] at h2
    refine h2.trans ?_
    have h3 : imageMap G (w := universalPoint R) n = φ := hn
    have h4 : imageMap f (𝟙 (f.obj v)) = (eqToIso (f.w_obj v)).hom := by
      rw [imageMap, CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    rw [h3, h4]
    exact (eqToIso (f.w_obj v)).hom_inv_id_assoc (imageMap F m)
  exact ⟨G, Crystals.pull_comp G f ▸ nonempty_pull_iso m (G := G.comp f) (f.map n) h1.symm⟩

end Crystals

section Retracts

variable {Γ : Over (Spec (.of k))} {W : ClassicalPrestack k} {K : Crystals (schemePoints Γ)}

/-- Retracts of restrictions to affine schemes over an open part. -/
theorem nonempty_retract_atPoint {F : W.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory}
    {U : Γ.left.Opens} {d : ℤ}
    (hK : Nonempty (Retract ((𝟙_ (Crystals _))⟦d⟧) ((openPull U).obj K)))
    {y : (schemePoints (openPart U)).obj} {w : W.obj}
    (n : (schemeMap (openPartι U)).obj y ⟶ F.obj w) :
    Nonempty (Retract ((𝟙_ (Crystals (affinePoints (W.p.obj w))))⟦d⟧) ((atPoint F w).obj K)) := by
  obtain ⟨ρ⟩ := hK
  obtain ⟨μ, -⟩ := exists_hom_pointPrestack w (universalPoint (W.p.obj w))
  obtain ⟨G, ⟨i⟩⟩ := Crystals.exists_pull_iso_comp (schemeMap (openPartι U))
    ((pointPrestack w).comp F) (n ≫ F.map μ)
  let e : (𝟙_ (Crystals (affinePoints (W.p.obj w))))⟦d⟧ ≅ (Crystals.pull G).obj ((𝟙_ _)⟦d⟧) :=
    (shiftFunctor _ d).mapIso (Functor.Monoidal.εIso (Crystals.pull G)) ≪≫
      (((Crystals.pull G).commShiftIso d).app _).symm
  exact ⟨(Retract.ofIso e).trans ((ρ.map (Crystals.pull G)).trans (.ofIso (i.app K).symm))⟩

end Retracts

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Transport

variable {W Z B : ClassicalPrestack k} {p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {A : Type u} [CommRing A] [Algebra k A]
  {N : Crystals B} {ν : A →ₐ[k] End N} {x : Z.obj} {χ : A →ₐ[k] Z.p.obj x} {ξ : Covector x}

/-- Equal covectors at a point are so at isomorphic points. -/
theorem IsEqualPoint.comp_map {w v : W.obj} {m : x ⟶ p.obj w} (h : IsEqualPoint p q ν χ ξ m)
    (i : w ⟶ v) [IsIso i] (hZ : Z.HasFibreProducts) (hB : B.HasFibreProducts)
    (hx : Crystals.HasChartAt x) (hb : Crystals.HasChartAt (q.obj w)) :
    IsEqualPoint p q ν χ ξ (m ≫ p.map i) := by
  obtain ⟨hw, hc, _, η, ξ', hξ, hη, hN⟩ := h
  obtain ⟨z, hz, _, ⟨a⟩⟩ := hx
  obtain ⟨b, hb, _, ⟨b'⟩⟩ := hb
  have hW : IsField (W.p.obj w) := (algebraIso q w).symm.toMulEquiv.isField hw
  obtain ⟨ξ'', hξ'⟩ := Covector.exists_isExtension hZ hz (a ≫ m) (isField_map p hW) (p.map i) ξ'
  obtain ⟨η', hη'⟩ := Covector.exists_isExtension hB hb b' hw (q.map i) η
  have hv : IsField (W.p.obj v) :=
    (CommAlgCat.algEquivOfIso (W.p.mapIso (asIso i))).symm.toMulEquiv.isField hW
  have hqv : IsField (B.p.obj (q.obj v)) := isField_map q hv
  have : IsDomain (B.p.obj (q.obj v)) := hqv.isDomain
  refine ⟨hqv, isAlgClosed_of_ringEquiv (CommAlgCat.algEquivOfIso
    (B.p.mapIso (asIso (q.map i)))).toRingEquiv hw hc hqv, this, η', ξ'', hξ.comp hξ', ?_, ?_⟩
  · exact (hη'.pullback q).eq_of_isIso (hη ▸ hξ'.pullback p)
  · rw [imageCharacter_comp_map]
    exact hN.of_isExtension hw hη'

end Transport

variable {Γ : Over (Spec (.of k))} [AlgebraicGeometry.IsSeparated Γ.hom]
  {W E B Z : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory}
  {r : W.toBasedCategory ⥤ᵇ E.toBasedCategory} {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {K : Crystals (schemePoints Γ)}
  {N : Crystals B} {P : Crystals E} {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}

/-- **Covectors at adapted points.** -/
theorem IsAdapted.isHit (hE : IsProduct s t) (hZ : Z.HasFibreProducts) (hB : B.HasFibreProducts)
    {z : Z.obj} {y : (schemePoints Γ).obj} {b : B.obj} {w : W.obj} {m : z ⟶ s.obj (r.obj w)}
    {n : y ⟶ t.obj (r.obj w)} {l : b ⟶ q.obj w} (h : IsAdapted s t r q K ν π m n l)
    (hz : Z.HasInfinitesimalLifting z) (hy : (schemePoints Γ).HasInfinitesimalLifting y)
    (hb : B.HasInfinitesimalLifting b) [Algebra.Smooth k (Z.p.obj z)]
    [Algebra.Smooth k ((schemePoints Γ).p.obj y)] [Algebra.Smooth k (B.p.obj b)] {nz ny nb : ℕ}
    (cz : CoordinateSystem k (Z.p.obj z) (Fin nz))
    (cy : CoordinateSystem k ((schemePoints Γ).p.obj y) (Fin ny))
    (cb : CoordinateSystem k (B.p.obj b) (Fin nb)) {d : ℤ}
    (hK : Nonempty (Retract ((𝟙_ (Crystals (affinePoints (W.p.obj w))))⟦d⟧)
      ((atPoint (r.comp t) w).obj K)))
    {u : (affinePoints (W.p.obj w)).obj} {x : Z.obj} {χ : A →ₐ[k] Z.p.obj x} {ξ : Covector x}
    {a : x ⟶ (r.comp s).obj ((pointPrestack w).obj u)}
    (ha : IsEqualPoint (r.comp s) q ν χ ξ a) :
    IsHit s π χ ξ (r.obj ((pointPrestack w).obj u)) := by
  obtain ⟨hq, -, hq', η, ξ', hξ, hη, hN⟩ := ha
  let C := W.p.obj w
  let X₁ := affinePoints C
  let P₁ := pointPrestack w
  obtain ⟨hl, hC⟩ := smooth_of_productMap h.smooth_result
  have hW : IsField (W.p.obj (P₁.obj u)) := (algebraIso q (P₁.obj u)).symm.toMulEquiv.isField hq
  have hu : IsField (X₁.p.obj u) := (algebraIso P₁ u).symm.toMulEquiv.isField hW
  have : IsDomain (X₁.p.obj u) := hu.isDomain
  have hP : IsField (E.p.obj (r.obj (P₁.obj u))) := isField_map r hW
  have hP' : IsDomain (E.p.obj (r.obj (P₁.obj u))) := hP.isDomain
  obtain ⟨μ, hμ⟩ := exists_hom_pointPrestack w (universalPoint C)
  rw [universalHom_universalPoint] at hμ
  have : Algebra.Smooth k (X₁.p.obj (universalPoint C)) := hC
  obtain ⟨v, i, g, n₁, c₁, -, hi, hv⟩ := exists_coordinates_near (X := X₁) hu (universalHom u)
  have hv := hv (hasInfinitesimalLifting_universalPoint C)
  have : Algebra.Smooth k (X₁.p.obj v) := smooth_of_smooth_map hi
  have hX₁ : X₁.HasFibreProducts := hasFibreProducts_schemePoints _
  have hE' := hE.hasFibreProducts hZ (hasFibreProducts_schemePoints Γ)
  -- maps from charts
  have key {Y : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) {c : Y.obj}
      {j : c ⟶ F.obj w} (hj : (imageMap F j).hom.toRingHom.Smooth) :
      ∃ j' : c ⟶ (P₁.comp F).obj v, (imageMap (P₁.comp F) j').hom.toRingHom.Smooth := by
    let j₁ : c ⟶ (P₁.comp F).obj (universalPoint C) := j ≫ F.map μ
    refine ⟨j₁ ≫ (P₁.comp F).map i, ?_⟩
    have h1 : imageMap (P₁.comp F) j₁ = imageMap F j :=
      (imageMap_comp P₁ F j μ).trans ((congrArg (imageMap F j ≫ ·) hμ).trans (Category.comp_id _))
    rw [imageMap_map, h1]
    exact hj.comp hi
  -- covectors of the results
  let χ₁ : A →ₐ[k] X₁.p.obj u := (algebraIso (P₁.comp r) u).toAlgHom.comp (pointCharacter s χ a)
  obtain ⟨jq, hjq⟩ := key q hl
  have : IsDomain (B.p.obj ((P₁.comp q).obj u)) := hq'
  have : IsDomain (E.p.obj ((P₁.comp r).obj u)) := hP'
  have hχ : (algebraIso (P₁.comp q) u).symm.toAlgHom.comp χ₁ =
      imageCharacter (r.comp s) q χ a := by
    refine AlgHom.ext fun c => (algebraIso (P₁.comp q) u).injective ?_
    refine ((algebraIso (P₁.comp q) u).apply_symm_apply _).trans ?_
    refine (Covector.algebraIso_comp P₁ r _).trans
      (Eq.trans ?_ (Covector.algebraIso_comp P₁ q _).symm)
    refine congrArg (algebraIso P₁ u)
      (Eq.trans ?_ ((algebraIso q (P₁.obj u)).apply_symm_apply _).symm)
    exact (Covector.algebraIso_comp r s _).symm
  have h₁ : Crystals.IsCharacteristic (mapAction (atPoint q w) ν) χ₁ (η.pullback (P₁.comp q)) :=
    (Crystals.isCharacteristic_pull_iff (P₁.comp q) jq hjq cb (g := g) c₁ hX₁ hB hu hv hb).2
      ⟨η, rfl, (congrArg (fun χ => Crystals.IsCharacteristic ν χ η) hχ).mpr hN⟩
  have h₂ := h₁.tensor_shift hu d
  have h₃ : Crystals.IsCharacteristic (tensorAction ((atPoint (r.comp t) w).obj K)
      (mapAction (atPoint q w) ν)) χ₁ (η.pullback (P₁.comp q)) := by
    obtain ⟨ρ⟩ := hK
    refine h₂.of_retract (ρ.i ▷ _) (ρ.r ▷ _) ?_ fun c => ?_
    · rw [← comp_whiskerRight, ρ.retract, id_whiskerRight]
    · exact whisker_exchange ρ.r _
  obtain ⟨κ, hκ⟩ := h.exists_iso
  have h₄ : Crystals.IsCharacteristic (mapAction (atPoint r w) π) χ₁ (η.pullback (P₁.comp q)) :=
    (Crystals.isCharacteristic_congr κ hκ).2 h₃
  -- covectors of the crystal on the product
  obtain ⟨e₀, m₀, n₀, h₀⟩ := hE.exists_tensorPoint z y
  obtain ⟨φ, ⟨rfl, rfl⟩, -⟩ := hE.existsUnique_of_tensorPoint h₀ m n
  obtain ⟨-, -, _, ⟨ce⟩⟩ := exists_coordinates_of_bijective h₀ cy cz
  have he₀ := hE.hasInfinitesimalLifting hz hy h₀
  have hφ : (imageMap r φ).hom.toRingHom.Smooth := by
    have h₆ := h.smooth
    rw [imageMap_comp r t n₀ φ, imageMap_comp r s m₀ φ] at h₆
    exact smooth_of_productMap_comp h₀ h₆
  obtain ⟨jr, hjr⟩ := key r hφ
  obtain ⟨η', hη', h₅⟩ := (Crystals.isCharacteristic_pull_iff (P₁.comp r) jr hjr ce (g := g) c₁ hX₁
    hE' hu hv he₀).1 h₄
  obtain rfl : η' = ξ'.pullback s :=
    Covector.eq_of_pullback_eq_of_smooth hjr.formallySmooth he₀ hE' g
      (hη'.trans ((Covector.pullback_comp P₁ q η).trans ((congrArg (Covector.pullback P₁)
        (hη.trans (Covector.pullback_comp r s ξ'))).trans (Covector.pullback_comp P₁ r _).symm)))
  refine ⟨a, hP, hP', ξ', hξ, ?_⟩
  have h₇ : (algebraIso (P₁.comp r) u).symm.toAlgHom.comp χ₁ = pointCharacter s χ a :=
    AlgHom.ext fun c => (algebraIso (P₁.comp r) u).symm_apply_apply _
  exact (congrArg (fun χ => Crystals.IsCharacteristic π χ (ξ'.pullback s)) h₇).mp h₅

/-- **Covectors of crystals given by modifications.** -/
theorem IsModified.exists_isHit (hE : IsProduct s t) (h : IsModified r t q K ν π)
    (hB : B.HasFibreProducts) (hB' : HasCharts B) (hZ : Z.HasFibreProducts)
    (U : Γ.left.Opens) [AlgebraicGeometry.Smooth (U.ι ≫ Γ.hom)] (d : ℤ)
    (hK : Nonempty (Retract ((𝟙_ (Crystals _))⟦d⟧) ((openPull U).obj K))) {x : Z.obj}
    (hx : IsField (Z.p.obj x)) (hx' : Crystals.HasChartAt x) {χ : A →ₐ[k] Z.p.obj x}
    {ξ : Covector x} {e : E.obj} (m : x ⟶ s.obj e) (he : IsField (E.p.obj e))
    (heU : support (t.obj e) ⊆ U)
    (hw : ∀ (w : W.obj) (n : e ⟶ r.obj w), IsField (W.p.obj w) → ∃ (v : W.obj) (f : w ⟶ v),
      IsEqualPoint (r.comp s) q ν χ ξ (m ≫ s.map (n ≫ r.map f))) :
    ∃ (e' : E.obj) (_ : e ⟶ e'), IsHit s π χ ξ e' := by
  obtain ⟨z₀, hz₀, _, ⟨a₀⟩⟩ := id hx'
  obtain ⟨z, i, a, nz, cz, -, hi, hz⟩ := exists_coordinates_near hx a₀
  have hz := hz hz₀
  have : Algebra.Smooth k (Z.p.obj z) := smooth_of_smooth_map hi
  obtain ⟨y, c, ny, cy, hy, _⟩ := exists_chart_openPart U (isField_map t he) heU
  obtain ⟨w, m', n', b, l, hw', hb, _, ⟨nb, ⟨cb⟩⟩, v, f, g, hv, -⟩ :=
    IsModified.exists_isAdapted hE h hB hB' hz he (a ≫ m) c
  obtain ⟨v', f', h'⟩ := hw v g hv
  let F := pointPrestack w
  let u := (affineMap (W.p.map (f ≫ f'))).obj (universalPoint (W.p.obj v'))
  obtain ⟨μ, hμ⟩ := exists_hom_pointPrestack w u
  rw [universalHom_affineMap] at hμ
  obtain ⟨j, hj, -⟩ := W.exists_factor (f ≫ f') μ (eqToHom (F.w_obj u).symm)
    ((comp_eqToHom_iff (F.w_obj u) _ _).1 hμ)
  have : IsIso (W.p.map j) := hj ▸ (eqToIso (F.w_obj u).symm).isIso_hom
  have := isIso_of_isIso_map j
  have h'' := h'.comp_map j hZ hB hx' ⟨b, hb, ‹_›, ⟨l ≫ q.map (f ≫ f')⟩⟩
  exact ⟨r.obj (F.obj u), g ≫ r.map (f' ≫ j), hw'.isHit hE hZ hB hz hy hb cz cy cb
    (nonempty_retract_atPoint hK n') h''⟩

end SatakeTheory.Transforms

end
