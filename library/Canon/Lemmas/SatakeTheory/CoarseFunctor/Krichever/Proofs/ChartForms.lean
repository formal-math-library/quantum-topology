import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FormFunctionals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ParameterFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionExpansions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionPairings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SeriesProducts

/-!
# Forms over a chart of a curve

Let a family of local systems on a curve be given by a torsor with connection, with a frame at a
point.  A form on the tensor product of the bundle of a representation with the crystal of
differential operators over a chart is determined by its values on the vectors at the point, and
these are the Taylor coefficients of the sections of the bundle.

## Main results

* `SatakeTheory.CoarseFunctor.ChartColumns.functionAt_sectionPairing`: the functions from a form and
  sections, on infinitesimal neighbourhoods of the point.
* `SatakeTheory.CoarseFunctor.ChartColumns.hasFormValues`: the values of forms.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack HopfAlgebra
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori LaurentSeries TensorProduct
open LanglandsSpectral.RankOne RightComodule
open ClassicalLanglands (LocalSystemPoint)
open LanglandsTheory.CrystalPoint (finiteTypePoints)

attribute [local instance 2000] HahnSeries.instAlgebra

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Linear functions of the vectors of an object, for another form of the ring and the module. -/
theorem existsUnique_linearMap {C : Type*} [Category* C] [Preadditive C] {U N : C} {Λ M G : Type*}
    [CommRing Λ] [AddCommGroup M] [Module Λ M] {F : End U →+* Λ} (hF : Function.Bijective F)
    {E : (U ⟶ N) →+ M} (hE : Function.Bijective E) (hEF : ∀ (κ : End U) u, E (κ ≫ u) = F κ • E u)
    {p : G → (U ⟶ N) → End U} (hp : ∀ {l : (U ⟶ N) → End U}, (∀ u u', l (u + u') = l u + l u') →
      (∀ (κ : End U) u, l (κ ≫ u) = κ ≫ l u) → ∃! g, ∀ u, p g u = l u) (l : M →ₗ[Λ] Λ) :
    ∃! g, ∀ u, F (p g ((Equiv.ofBijective E hE).symm u)) = l u := by
  let F' := RingEquiv.ofBijective F hF
  refine (existsUnique_congr fun g => ?_).1 (hp (l := fun u => F'.symm (l (E u)))
    (fun u u' => by rw [map_add, map_add, map_add]) fun κ u => ?_)
  · refine (Equiv.ofBijective E hE).symm.surjective.forall.trans (forall_congr' fun u => ?_)
    rw [RingEquiv.eq_symm_apply, show E ((Equiv.ofBijective E hE).symm u) = u from
      (Equiv.ofBijective E hE).apply_symm_apply u]
    rfl
  · rw [hEF, map_smul, smul_eq_mul, mul_comm, map_mul]
    exact congrArg (F'.symm (l (E u)) * ·) (F'.symm_apply_apply κ)

/-- A neighbourhood of a point in a chart is constant there. -/
theorem prodFst_comp_atPoint {k : Type u} [Field k] {S V W Y Y' : Prestack k} {o : V ⟶ W}
    [Mono o] {d : Y ⟶ V} {z : point k ⟶ W} {z' : point k ⟶ V} {g : Y' ⟶ Y} (hz' : z' ≫ o = z)
    (h : g ≫ d ≫ o = toPoint Y' ≫ z) :
    prod.fst S Y' ≫ atPoint S z' = prod.map (𝟙 S) g ≫ prod.map (𝟙 S) d := by
  have h' : toPoint Y' ≫ z' = g ≫ d := by
    rw [← cancel_mono o, Category.assoc, Category.assoc, hz', h]
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, atPoint, prod.lift_fst, Category.comp_id, Category.assoc, prod.map_fst,
      ← Category.assoc, prod.map_fst, Category.comp_id, Category.comp_id]
  · rw [Category.assoc, atPoint, prod.lift_snd, Category.assoc, prod.map_snd, ← Category.assoc,
      ← Category.assoc, prod.map_snd, Category.assoc (prod.snd S Y') g d, ← h', ← Category.assoc]
    exact congrArg (· ≫ z') (toPoint_ext _ _)

/-- The maps of the rings over the classical points. -/
theorem tensorAlgebra_map_apply {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (R : CommAlgCat.{u} k) {q q' : ReductionPoint X} (m : q ⟶ q') (x : R ⊗[k] q.1.obj) :
    ((tensorAlgebra X R).map m).hom x =
      Algebra.TensorProduct.map (AlgHom.id k R) m.1.hom.hom x :=
  rfl

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {S : Prestack k}
  {R : CommAlgCat.{u} k}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
  {q : ReductionPoint X} {Y : Prestack k} {c : Y ⟶ schemeDeRham X}
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}

/-- The values of functions in equal rings. -/
theorem functionAt_heq {Y : Prestack k} {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {A B : CommAlgCat.{u} k} (e : A = B) (h : IsOverResolution v A) (h' : IsOverResolution v B)
    (a : End (unitObject Y)) : functionAt h a ≍ functionAt h' a := by
  subst e
  rfl

/-- The values of combinations of functions on the two factors. -/
theorem IsChartPoint.functionAt_sum_comp (hv : IsChartPoint R P q c y v)
    (hy : IsOverResolution y q.1.obj) {φ : R → End (unitObject S)}
    (hφ : ∀ r, functionAt hv.isOverResolution (pullFunction (prod.fst S Y) (φ r)) =
      ((includeLeft X R).app q).hom r) {n N : ℕ} {κ : Fin n → End (unitObject (prod S Y))}
    {α : Fin n → R ⊗[k] q.1.obj} (hκ : ∀ l, functionAt hv.isOverResolution (κ l) = α l)
    (τ : End (unitObject Y)) (r : Fin n × ℕ → R) :
    functionAt hv.isOverResolution (∑ l, κ l ≫ ∑ b ∈ Finset.range N,
        pullFunction (prod.snd S Y) (τ ^ b) ≫ pullFunction (prod.fst S Y) (φ (r (l, b)))) =
      (∑ l, α l *
        ∑ b ∈ Finset.range N, (1 ⊗ₜ functionAt hy τ) ^ b * r (l, b) ⊗ₜ 1 : R ⊗[k] q.1.obj) := by
  have hc (a b : End (unitObject (prod S Y))) : functionAt hv.isOverResolution (a ≫ b) =
    functionAt hv.isOverResolution a * functionAt hv.isOverResolution b :=
      (map_mul (functionAt hv.isOverResolution) b a).trans (mul_comm _ _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => (hc _ _).trans (congrArg₂ (· * ·) (hκ l) ?_)
  refine (map_sum (functionAt hv.isOverResolution) _ _).trans (Finset.sum_congr rfl fun b _ =>
    (hc _ _).trans (congrArg₂ (· * ·) ?_ (hφ _)))
  refine (hv.functionAt_pullFunction_snd hy _).trans ?_
  rw [map_pow]
  exact map_pow ((includeRight X R).app q).hom _ b

/-- Every classical point has an affine chart. -/
theorem exists_pointChart (q : ReductionPoint X) :
    ∃ (Y : Prestack k) (c : Y ⟶ schemeDeRham X) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      IsStronglyInitial y ∧ IsOverResolution y q.1.obj ∧
        (dgPointsMap c).app (op ⦋0⦌) y =
          (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q) := by
  let z := (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q)
  have h := pointSlice.dgPointsMap_identityDGPoint (schemeDeRham X) z
  refine ⟨pointSlice (schemeDeRham X) z.1.1, pointSlice.toBase _ _, pointSlice.identityDGPoint _ z,
    pointSlice.isStronglyInitial_identityDGPoint _ z (isEquivalence_toAnimated k), ?_, h⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra
    (pointSlice.toBase (schemeDeRham X) z.1.1)) (op ⦋0⦌)) _).symm.trans ?_
  refine (congrArg ((dgPoints.algebra (schemeDeRham X)).app (op ⦋0⦌)) h).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (LanglandsTheory.CrystalPoint.finiteTypePoints_algebra X) (op ⦋0⦌)) (nerveEquiv.symm q)

variable [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {BG V : Prestack k}

attribute [local instance] preadditiveColours monoidalPreadditiveColours

/-- **The values of the pairing of a form** on an infinitesimal neighbourhood of the point. -/
theorem ChartColumns.functionAt_sectionPairing
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {n : ℕ} {c : Fin n → Fin n → H}
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hP : IsTensorPoints (k := k) A.toBunPoint.algebra P) {f : S ⟶ localSystems X BG}
    {K : StableHomotopy (isStableCategory_qcoh BG)}
    (β : ChartColumns A (fun l a => antipode k (c a l)) P f K)
    {φ : A.toBunPoint.algebra ≃ₐ[k] End (unitObject S)} {x₀ q : ReductionPoint X}
    (hφ : ∀ {q : ReductionPoint X} (_ : x₀ ⟶ q) {Y : Prestack k} {c : Y ⟶ schemeDeRham X}
      {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint (k := k) A.toBunPoint.algebra P q c y v) (r : A.toBunPoint.algebra),
        functionAt hv.isOverResolution (pullFunction (prod.fst S Y) (φ r)) =
          ((includeLeft X A.toBunPoint.algebra).app q).hom r)
    -- the point
    {z : point k ⟶ schemeDeRham X} {z₀ : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : IsStronglyInitial z₀)
    (hz : (dgPointsMap z).app _ z₀ = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm x₀))
    -- the bundle
    {O : ColoursQCoh hm BG} (i : (toColours hm BG).obj K ≅ O)
    {g₀ : point k ⟶ BG} {ξ : Fin n → (𝟙_ _ ⟶ (pullbackColourMap hm g₀).obj O)}
    (hf : toPoint S ≫ g₀ = f ≫ atPoint _ z ≫ universalMap X BG)
    (hf' : prod.snd S (point k) ≫ g₀ = prod.map f z ≫ universalMap X BG)
    {t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
      (pointRestriction A x₀).torsor}
    (hr : ∀ {v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint (k := k) A.toBunPoint.algebra P x₀ z z₀ v) (a : Fin n),
      (β.column hv (restrictSection hf' (pointVector hm i (ξ a)))).1 =
        fun l => t₀.toAlgHom (c a l))
    -- the chart
    {o : V ⟶ schemeDeRham X} [Mono o] {d : Y ⟶ V} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hq : (dgPointsMap (d ≫ o)).app _ y = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q))
    {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint (k := k) A.toBunPoint.algebra P q (d ≫ o) y v)
    {z' : point k ⟶ V} (hz' : z' ≫ o = z)
    -- the expansions over the chart
    {e : q.1.obj →ₐ[k] k⸨X⸩} {h : k⸨X⸩}
    {δ : Derivation k (pointRestriction A q).torsor.A (pointRestriction A q).torsor.A}
    {ε : (pointRestriction A q).torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H}
    (hA : HasTaylorExpansion A t₀ e ε)
    (hε : IsTorsorExpansion (P := (pointRestriction A q).torsor) e h δ ε)
    -- the crystal
    {D : StableHomotopy (isStableCategory_qcoh (schemeDeRham X))}
    {D' : ColoursQCoh hm (schemeDeRham X)} (j : (toColours hm _).obj D ≅ D')
    {δ' : ℕ → (𝟙_ _ ⟶ (pullbackColourMap hm z).obj D')} {a : unitObject Y ⟶ (hoPull (d ≫ o)).obj D}
    (ha : ∀ {q' : ReductionPoint X} (m : q ⟶ q') (t : q'.1.obj) (N : ℕ) (_ : t ^ N = 0)
      (_ : ∀ f, m.1.hom.hom f = ∑ j ∈ Finset.range N, (e f).coeff j • t ^ j) {Y' : Prestack k}
      {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (_ : IsStronglyInitial y')
      (hv : IsOverResolution y' q'.1.obj) {g : Y' ⟶ Y} {E : Edge y ((dgPointsMap g).app _ y')}
      (_ : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge = (resolvedPoints k).app (op ⦋1⦌)
        (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge) (hg : g ≫ d ≫ o = toPoint Y' ≫ z)
      (τ : End (unitObject Y')) (_ : functionAt hv τ = t), restrictSection hg a =
        ∑ b ∈ Finset.range N, (τ ^ b) ≫
          restrictSection (g := toPoint Y') rfl (pointVector hm j (δ' b)))
    (g : (pullbackColourMap hm (prod.map f o ≫ universalMap X BG)).obj O ⊗
      (pullbackColourMap hm (prod.snd S V ≫ o)).obj D' ⟶ 𝟙_ _) {q' : ReductionPoint X}
    (ρ : x₀ ⟶ q') (ν : q ⟶ q') {t : q'.1.obj} {N : ℕ} (ht : t ^ N = 0)
    (hν : ∀ f, ν.1.hom.hom f = ∑ b ∈ Finset.range N, (e f).coeff b • t ^ b)
    {r : Fin n × ℕ → A.toBunPoint.algebra} (hg : ∀ p, colourFunction hm S (φ (r p)) =
      formValue (colourPullbacks hm) (toPoint_comp_eq_system hz' hf) (toPoint_comp_eq_snd hz')
        (ξ p.1) (δ' p.2) g)
    (u : unitObject (prod S Y) ⟶ (hoPull (prod.map f (d ≫ o) ≫ universalMap X BG)).obj K) :
    ((tensorAlgebra X A.toBunPoint.algebra).map ν).hom
        (functionAt hv.isOverResolution (sectionPairing i j (prodMap_onChart f rfl)
          (prodMap_snd_comp S d o) g u (restrictSection (g := prod.snd S Y) rfl a))) =
      (∑ l, (∑ b ∈ Finset.range N, (columnSeries ε (β.column hv u) l).coeff b ⊗ₜ (t ^ b)) *
        ∑ b ∈ Finset.range N, (1 ⊗ₜ t) ^ b * r (l, b) ⊗ₜ 1 :
          A.toBunPoint.algebra ⊗[k] q'.1.obj) := by
  obtain ⟨v₀, hv₀⟩ := hP.exists_isChartPoint hz₀ hz
  obtain ⟨Y', d', y', hy', hy'', hq'⟩ := exists_pointChart q'
  obtain ⟨g₁, hg₁, E, hE⟩ := exists_chartMap hy' hq hq' ν
  obtain ⟨g₂, hg₂, E₀, hE₀⟩ := exists_chartMap hy' hz hq' ρ
  obtain rfl : g₂ = toPoint Y' := toPoint_ext _ _
  obtain ⟨v', hv'⟩ := hP.exists_isChartPoint hy' hq'
  obtain ⟨τ, rfl⟩ := (bijective_functionAt hy' hy'').2 t
  choose κ hκ using fun l => (bijective_functionAt hv'.isStronglyInitial hv'.isOverResolution).2
    (∑ b ∈ Finset.range N, (columnSeries ε (β.column hv u) l).coeff b ⊗ₜ (functionAt hy'' τ ^ b) :
      A.toBunPoint.algebra ⊗[k] q'.1.obj)
  have h' : IsOverResolution v' ((connectionTorsors k H X).obj (A, q')).base := hv'.isOverResolution
  have hu := β.restrictSection_eq_sum hv₀ hv hA hε (fun a l => (congrFun (hr hv₀ a) l).trans (by
    rw [antipode_antipode_of_commRing])) ρ ν ht hν hg₂ hE₀ hg₁ hE hv' h' u
      fun l => (eq_of_heq (functionAt_heq rfl h' hv'.isOverResolution (κ l))).trans (hκ l)
  have hga : g₁ ≫ d ≫ o = toPoint Y' ≫ z := hg₁.trans hg₂.symm
  have ha' := ha ν _ N ht hν hy' hy'' hE hga τ rfl
  -- the maps of the product with the neighbourhood
  have w₁ : toPoint (prod S Y') ≫ g₀ = prod.map f d' ≫ universalMap X BG := by
    rw [← prodMap_onChart f hg₂, ← hf', ← Category.assoc]
    exact congrArg (· ≫ g₀) (toPoint_ext _ _)
  have w₂ : prod.map (𝟙 S) g₁ ≫ prod.snd S Y ≫ d ≫ o = prod.snd S Y' ≫ toPoint Y' ≫ z := by
    rw [← Category.assoc, prod.map_snd, Category.assoc, hga]
  have w₃ : toPoint (prod S Y') ≫ z = prod.snd S Y' ≫ toPoint Y' ≫ z := by
    rw [← Category.assoc]
    exact congrArg (· ≫ z) (toPoint_ext _ _)
  have hU : restrictSection (prodMap_onChart f hg₁) u =
      ∑ l, κ l ≫ restrictSection w₁ (pointVector hm i (ξ l)) :=
    hu.trans (Finset.sum_congr rfl fun l _ => congrArg (_ ≫ ·) (restrictSection_restrictSection hf'
      (prodMap_onChart f hg₂) (toPoint_ext _ _) w₁ _))
  have hV := restrictSection_prodSnd_eq_sum hga ha' w₂ w₃
  refine Eq.trans ?_ (hv'.functionAt_sum_comp hy'' (φ := φ) (N := N) (hφ ρ hv') hκ τ r)
  refine (hP.functionAt_pullFunction_map hv hv' hg₁ E hE _).symm.trans (congrArg _ ?_)
  exact pullFunction_sectionPairing i j (prodMap_onChart f rfl) (prodMap_snd_comp S d o) g
    (toPoint_comp_eq_system hz' hf) (toPoint_comp_eq_snd hz') (prodFst_comp_atPoint hz' hga)
    (prodMap_onChart f hg₁) w₂ w₁ w₃ hU hV (f := fun l b => φ (r (l, b))) fun l b => hg (l, b)

/-- **Forms over a chart are the Taylor coefficients of sections.** -/
theorem ChartColumns.hasFormValues
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    -- the representation
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    -- the family of local systems and its sections
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hP : IsTensorPoints (k := k) A.toBunPoint.algebra P) {f : S ⟶ localSystems X BG}
    {K : StableHomotopy (isStableCategory_qcoh BG)}
    (β : ChartColumns A (fun l a => antipode k (c a l)) P f K)
    {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    {φ : A.toBunPoint.algebra ≃ₐ[k] End (unitObject S)} {x₀ q : ReductionPoint X}
    (hφ : ∀ {q : ReductionPoint X} (_ : x₀ ⟶ q) {Y : Prestack k} {c : Y ⟶ schemeDeRham X}
      {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint (k := k) A.toBunPoint.algebra P q c y v) (r : A.toBunPoint.algebra),
        functionAt hv.isOverResolution (pullFunction (prod.fst S Y) (φ r)) =
          ((includeLeft X A.toBunPoint.algebra).app q).hom r)
    -- the point
    {z : point k ⟶ schemeDeRham X} {z₀ : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : IsStronglyInitial z₀)
    (hz : (dgPointsMap z).app _ z₀ = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm x₀))
    -- the bundle
    {O O' : ColoursQCoh hm BG} [ExactPairing O O'] (hO : toSkeleton O ∈ connectiveClasses BG)
    (hO' : toSkeleton O' ∈ connectiveClasses BG) (i : (toColours hm BG).obj K ≅ O)
    {g₀ : point k ⟶ BG} {ξ : Fin n → (𝟙_ _ ⟶ (pullbackColourMap hm g₀).obj O)}
    (hf : toPoint S ≫ g₀ = f ≫ atPoint _ z ≫ universalMap X BG)
    (hf' : prod.snd S (point k) ≫ g₀ = prod.map f z ≫ universalMap X BG)
    {t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
      (pointRestriction A x₀).torsor}
    (hr : ∀ {v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint (k := k) A.toBunPoint.algebra P x₀ z z₀ v) (a : Fin n),
      (β.column hv (restrictSection hf' (pointVector hm i (ξ a)))).1 =
        fun l => t₀.toAlgHom (c a l))
    -- the chart
    {o : V ⟶ schemeDeRham X} [Mono o] {d : Y ⟶ V} (hd : IsUniversallyLeftAdjointable d)
    (hd' : leftFibrations (Hom.points d)) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y)
    (hq : (dgPointsMap (d ≫ o)).app _ y = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q))
    {z' : point k ⟶ V} (hz' : z' ≫ o = z)
    -- the expansions over the chart
    {e : q.1.obj →ₐ[k] k⸨X⸩} (he : ∀ f, ∀ m < 0, (e f).coeff m = 0)
    (he' : ∀ N : ℕ, ∃ (q' : ReductionPoint X) (_ : x₀ ⟶ q') (m : q ⟶ q') (t : q'.1.obj),
      t ^ N = 0 ∧ (LinearIndependent k fun j : Fin N => t ^ (j : ℕ)) ∧
        ∀ f, m.1.hom.hom f = ∑ j ∈ Finset.range N, (e f).coeff j • t ^ j) {h : k⸨X⸩}
    {δ : Derivation k (pointRestriction A q).torsor.A (pointRestriction A q).torsor.A}
    {ε : (pointRestriction A q).torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H}
    (hA : HasTaylorExpansion A t₀ e ε)
    (hε : IsTorsorExpansion (P := (pointRestriction A q).torsor) e h δ ε)
    {B U : Subalgebra k k⸨X⸩} (hBU : B ≤ U)
    {T : Subalgebra (functionsOver A.toBunPoint.algebra B) (A.toBunPoint.algebra⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T) (hεT : Set.range ε = chartFunctions U T)
    -- the crystal
    {D : StableHomotopy (isStableCategory_qcoh (schemeDeRham X))}
    {D' : ColoursQCoh hm (schemeDeRham X)} (j : (toColours hm _).obj D ≅ D')
    {δ' : ℕ → (𝟙_ _ ⟶ (pullbackColourMap hm z).obj D')} {a : unitObject Y ⟶ (hoPull (d ≫ o)).obj D}
    (ha : ∀ K, Function.Bijective fun v : (hoPull o).obj D ⟶ K =>
      a ≫ (hoPullComp (f := d) (g := o) rfl).inv.app _ ≫ (hoPull d).map v)
    (ha' : ∀ {q' : ReductionPoint X} (m : q ⟶ q') (t : q'.1.obj) (N : ℕ) (_ : t ^ N = 0)
      (_ : ∀ f, m.1.hom.hom f = ∑ j ∈ Finset.range N, (e f).coeff j • t ^ j) {Y' : Prestack k}
      {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (_ : IsStronglyInitial y')
      (hv : IsOverResolution y' q'.1.obj) {g : Y' ⟶ Y} {E : Edge y ((dgPointsMap g).app _ y')}
      (_ : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge = (resolvedPoints k).app (op ⦋1⦌)
        (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge) (hg : g ≫ d ≫ o = toPoint Y' ≫ z)
      (τ : End (unitObject Y')) (_ : functionAt hv τ = t), restrictSection hg a =
        ∑ b ∈ Finset.range N, (τ ^ b) ≫
          restrictSection (g := toPoint Y') rfl (pointVector hm j (δ' b))) :
    HasFormValues (colourPullbacks hm) (toPoint_comp_eq_system hz' hf) (toPoint_comp_eq_snd hz') ξ
      δ' (fun r => colourFunction hm S (φ r)) ((regularSections U c T).map
        (taylorCoeff A.toBunPoint.algebra n) : Set (Fin n × ℕ → A.toBunPoint.algebra)) := by
  obtain ⟨v, hv⟩ := hP.exists_isChartPoint hy hq
  have h' : IsOverResolution v ((connectionTorsors k H X).obj (A, q)).base := hv.isOverResolution
  -- the functions and the sections of the chart
  obtain ⟨F, hF, hF'⟩ : ∃ F : End (unitObject (prod S Y)) →+* A.toBunPoint.algebra ⊗[k] q.1.obj,
      (∀ κ, F κ = functionAt hv.isOverResolution κ) ∧ ∀ κ, F κ = functionAt h' κ :=
    ⟨functionAt hv.isOverResolution, fun _ => rfl, fun κ => eq_of_heq (functionAt_heq rfl _ _ κ)⟩
  have hb : Function.Bijective F :=
    (funext hF : ⇑F = _) ▸ bijective_functionAt hv.isStronglyInitial hv.isOverResolution
  let E : _ →+ columnSections (fun l a => antipode k (c a l)) (pointRestriction A q).torsor :=
    β.column hv
  have hE κ u : E (κ ≫ u) = F κ • E u := (β.column_comp hv h' κ u).trans
    (congrArg (fun r : A.toBunPoint.algebra ⊗[k] q.1.obj => r • E u) (hF' κ).symm)
  let E' := Equiv.ofBijective E (β.bijective_column hv)
  -- the functions from the forms
  let b : unitObject (prod S Y) ⟶ (hoPull (prod.snd S Y ≫ d ≫ o)).obj D := restrictSection rfl a
  let val (g : (pullbackColourMap hm (prod.map f o ≫ universalMap X BG)).obj O ⊗
      (pullbackColourMap hm (prod.snd S V ≫ o)).obj D' ⟶ 𝟙_ _) (p : Fin n × ℕ) :=
    φ.symm ((colourFunction hm S).symm (formValue (colourPullbacks hm)
      (toPoint_comp_eq_system hz' hf) (toPoint_comp_eq_snd hz') (ξ p.1) (δ' p.2) g))
  let pair (g : (pullbackColourMap hm (prod.map f o ≫ universalMap X BG)).obj O ⊗
      (pullbackColourMap hm (prod.snd S V ≫ o)).obj D' ⟶ 𝟙_ _)
      (u : unitObject (prod S Y) ⟶ (hoPull (prod.map f (d ≫ o) ≫ universalMap X BG)).obj K) :=
    sectionPairing i j (prodMap_onChart f rfl) (prodMap_snd_comp S d o) g u b
  have hval g p : colourFunction hm S (φ (val g p)) = formValue (colourPullbacks hm)
      (toPoint_comp_eq_system hz' hf) (toPoint_comp_eq_snd hz') (ξ p.1) (δ' p.2) g :=
    (congrArg (colourFunction hm S) (φ.apply_symm_apply _)).trans (RingEquiv.apply_symm_apply _ _)
  have hfn g u : expandOver A.toBunPoint.algebra e (F (pair g (E'.symm u))) =
      ∑ l, HahnSeries.ofPowerSeries ℤ _ (PowerSeries.mk fun n => val g (l, n)) *
        columnSeries ε u l := by
    refine expandOver_eq_sum_of_truncations he (((mem_regularSections_iff hμ hc hgen hBU hT hεT
      hc.transpose_antipode).2 fun l => ⟨_, hε.apply_eq_colCoord u l⟩).1) fun N => ?_
    obtain ⟨q', ρ, ν, t, ht, hli, hν⟩ := he' N
    refine ⟨q'.1.obj, inferInstance, inferInstance, ν.1.hom.hom, t, ht, hli, hν, ?_⟩
    have h := β.functionAt_sectionPairing hP hφ hz₀ hz i hf hf' hr hq hv hz' hA hε j ha' g ρ ν ht hν
      (hval g) (E'.symm u)
    rw [show β.column hv (E'.symm u) = u from E'.apply_symm_apply u] at h
    rw [hF]
    refine (tensorAlgebra_map_apply (k := k) A.toBunPoint.algebra ν _).symm.trans (Eq.trans ?_ h)
    exact congrArg _ (congrArg _ rfl)
  have hG (l : columnSections (fun l a => antipode k (c a l)) (pointRestriction A q).torsor
      →ₗ[A.toBunPoint.algebra ⊗[k] q.1.obj] A.toBunPoint.algebra ⊗[k] q.1.obj) :
      ∃! g, ∀ u, F (pair g (E'.symm u)) = l u :=
    existsUnique_linearMap (E := E) hb (β.bijective_column hv) hE (p := pair)
      (existsUnique_sectionPairing (O' := O') i hw hy hd hd' j ha hO hO' (prodMap_onChart f rfl)) l
  obtain ⟨h₁, h₂⟩ := hε.injective_and_range_value hμ hc hgen hBU hT hεT hfn hG
  refine ⟨fun g g' hg => h₁ (funext fun p => congrArg (fun x => φ.symm
    ((colourFunction hm S).symm x)) (congrFun hg p)), ?_⟩
  rw [← h₂, ← Set.range_comp]
  exact congrArg Set.range (funext fun g => funext fun p => (hval g p).symm)

end SatakeTheory.CoarseFunctor

end
