import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GenericRestriction
import Canon.Lemmas.RingTheory.ExcessPushout
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.FibreCovectors

/-!
# Restrictions of crystals to points of the curve

Let `z` be a chart of a prestack and `w` a chart of a curve with one coordinate, and let the
covectors of a crystal on the product vanish along the curve.  The cohomology modules on `z` of the
restriction of the crystal to a point of `w` are the quotients of those on the product of `z` and
`w` by the functions on `w` that vanish at this point.

## Main results

* `SatakeTheory.Transforms.exists_chartCohomology_point`: maps of prestacks in general.
* `SatakeTheory.MainEquivalence.exists_chartCohomology_withConstant`: points of the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.Transforms LanglandsSpectral
  SatakeTheory.Tori TensorProduct
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartAction chartCohomology)

/-- The kernel of the restriction of functions on a product to a point of the second factor. -/
private theorem mul_mem_span_of_point {k A B R : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] {φ : A →ₐ[k] R} {ψ : B →ₐ[k] R}
    (h : Function.Surjective (Algebra.TensorProduct.productMap φ ψ)) {σ : B →ₐ[k] k}
    {ρ : R →ₐ[k] A} (h₁ : ∀ a, ρ (φ a) = a) (h₂ : ∀ b, ρ (ψ b) = algebraMap k A (σ b)) {u t : B}
    (hu : ∀ b, σ b = 0 → u * b ∈ Ideal.span {t}) {x : R} (hx : ρ x = 0) :
    ψ u * x ∈ Ideal.span {ψ t} := by
  have key (x : R) : ψ u * (x - φ (ρ x)) ∈ Ideal.span {ψ t} := by
    obtain ⟨x, rfl⟩ := h x
    induction x with
    | zero => simp
    | add x y hx hy =>
      simpa only [map_add, add_sub_add_comm, mul_add] using add_mem hx hy
    | tmul a b =>
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hu (b - algebraMap k B (σ b)) (by simp))
      refine Ideal.mem_span_singleton.2 ⟨φ a * ψ c, ?_⟩
      have h₃ := congrArg ψ hc
      rw [map_mul, map_sub, AlgHom.commutes, map_mul] at h₃
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, h₁, h₂, map_mul, AlgHom.commutes,
        ← mul_sub, mul_left_comm, h₃]
      ring
  simpa [hx] using key x

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj}
  [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w) {n : ℕ}
  {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] {φ : X.p.obj w →ₐ[k] Y.p.obj b}
  {ψ : B →ₐ[k] Y.p.obj b} (h : Function.Surjective (Algebra.TensorProduct.productMap φ ψ))
  {σ : B →ₐ[k] k} (h₁ : ∀ a, (imageMap f m).hom (φ a) = a)
  (h₂ : ∀ b, (imageMap f m).hom (ψ b) = algebraMap k _ (σ b))
  {c : CoordinateSystem k (Y.p.obj b) (Fin (n + 1))} {s : CoordinateSystem k (X.p.obj w) (Fin n)}
  {t : CoordinateSystem k B (Fin 1)} (hs : ∀ i : Fin n, c.coord i.castSucc = φ (s.coord i))
  (ht : c.coord (Fin.last n) = ψ (t.coord 0))
  {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {F' : StableHomotopy (isStableCategory_qcoh X.deRham)} {K : Type u} [CommRing K]
  [Algebra k K] {β : K →ₐ[k] End F} {γ : K →ₐ[k] End F'}
  (hβ : ∀ (i : ℤ) (L : Type u) [Field L] (q : K ⊗[k] Y.p.obj b →+* L) (η : Fin (n + 1) → L),
    c.IsCharacteristic (chartAction β c i) q η → η (Fin.last n) = 0)
  (e : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (underlyingPullback (deRhamMap f))).obj F)
  (he : ∀ a, γ a ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (β a))

include h h₁ h₂ hs ht hβ he

/-- **The cohomology modules of the restriction of a crystal** on a product with a curve to a point
of the curve. -/
theorem exists_chartCohomology_point (q : ℤ) :
    ∃ π : (chartCohomology b q).obj F →+ (chartCohomology w q).obj F',
      Function.Surjective π ∧
      (∀ x, π x = 0 ↔ x ∈ AddSubgroup.closure
        {y | ∃ b z, σ b = 0 ∧ mulOperator (k := k) (ψ b) • z = y}) ∧
      (∀ a x, π (mulOperator (k := k) (φ a) • x) = mulOperator (k := k) a • π x) ∧
      (∀ i x, π (c.derivOperator i.castSucc • x) = s.derivOperator i • π x) ∧
      ∀ a x, π ((chartAction β c q a).hom x) = (chartAction γ s q a).hom (π x) := by
  have := Algebra.FiniteType.isNoetherianRing k B
  have h₃ := (t.translate fun _ => σ (t.coord 0)).exists_mul_mem_span σ fun i => by
    rw [Subsingleton.elim i 0]
    simp [CoordinateSystem.translate]
  obtain ⟨u, hu, hu'⟩ := h₃
  rw [Set.range_unique] at hu'
  have ht' : ψ (t.coord 0 - algebraMap k B (σ (t.coord 0))) =
      c.coord (Fin.last n) - algebraMap k _ (σ (t.coord 0)) := by
    rw [ht, map_sub, AlgHom.commutes]
  have h₄ := exists_chartCohomology_restriction f m (fun a => ⟨_, h₁ a⟩) (c := c) (s := s)
    (fun l => (congrArg _ (hs l)).trans (h₁ _)) hβ e he (r := σ (t.coord 0)) (v := ψ u)
    ((congrArg _ ht).trans (h₂ _)) (by rw [h₂, hu, map_one])
    (fun x hx => by rw [← ht']; exact mul_mem_span_of_point h h₁ h₂ hu' hx) q
  obtain ⟨π, h₅, h₆, h₇, h₈, h₉⟩ := h₄
  refine ⟨π, h₅, fun x => (h₆ x).trans ?_, fun a x => (h₇ _ x).trans (by rw [h₁]), h₈, h₉⟩
  have h₀ : σ (t.coord 0 - algebraMap k B (σ (t.coord 0))) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [← ht']
  exact (CoordinateSystem.mem_closure_mulOperator_smul_iff h₀ hu hu').symm

end SatakeTheory.Transforms

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {G : ClassicalPrestack k} {z : G.obj} {w : (pointsStack X ι).obj}
  {v : (G.prod (pointsStack X ι)).obj} {f : z ⟶ v.fst} {g : w ⟶ v.snd}
  (h : Function.Bijective (Algebra.TensorProduct.productMap (G.p.map f).hom
    ((pointsStack X ι).p.map g ≫ eqToHom v.base_eq).hom))
  {p : ι → (testScheme (CommAlgCat.of k k) ⟶ X)} (e : w ⟶ (⟨.of k k, p⟩ : (pointsStack X ι).obj))

include h

/-- **Products of points** map to the points with constant labels. -/
theorem exists_hom_withConstant : ∃ φ : v ⟶ (withConstant p G).obj z,
    (∀ a, (imageMap (withConstant p G) φ).hom ((G.p.map f).hom a) = a) ∧
    ∀ b, (imageMap (withConstant p G) φ).hom (((pointsStack X ι).p.map g ≫
      eqToHom v.base_eq).hom b) = algebraMap k _ (((pointsStack X ι).p.map e).hom b) := by
  let q := fiberProductFst G.toFinal (pointsStack X ι).toFinal
  let r := fiberProductSnd G.toFinal (pointsStack X ι).toFinal
  let z' := (withConstant p G).obj z
  let z₀ : (pointsStack X ι).obj := ⟨.of k k, p⟩
  let a : z₀ ⟶ r.obj z' := CategoryOfElements.homMk _ _ (CommAlgCat.ofHom (Algebra.ofId k _)) rfl
  obtain ⟨φ, ⟨h₁, h₂⟩, -⟩ := (isProduct_prod G (pointsStack X ι)).existsUnique_of_tensorPoint
    (AlgHom.bijective_productMap_swap h) (e' := z') (𝟙 z) (e ≫ a)
  refine ⟨φ, fun x => ?_, fun b => ?_⟩
  · exact congrArg (fun f => f.hom x) (((imageMap_map q f φ).symm.trans
      (congrArg (imageMap q) h₁)).trans ((Category.comp_id _).trans (G.p.map_id z)))
  · exact congrArg (fun f => f.hom b) ((imageMap_map r g φ).symm.trans (congrArg (imageMap r) h₂))

/-- **The cohomology of the restriction of a crystal** to a point of the curve, on a chart. -/
theorem exists_chartCohomology_withConstant [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [Algebra.Smooth k (G.p.obj z)] [Algebra.Smooth k ((pointsStack X ι).p.obj w)]
    [Algebra.Smooth k ((G.prod (pointsStack X ι)).p.obj v)] {n : ℕ}
    {s : CoordinateSystem k (G.p.obj z) (Fin n)}
    {t : CoordinateSystem k ((pointsStack X ι).p.obj w) (Fin 1)}
    {c : CoordinateSystem k ((G.prod (pointsStack X ι)).p.obj v) (Fin (n + 1))}
    (hs : ∀ l : Fin n, c.coord l.castSucc = (G.p.map f).hom (s.coord l))
    (ht : c.coord (Fin.last n) = ((pointsStack X ι).p.map g ≫ eqToHom v.base_eq).hom (t.coord 0))
    {K : Type u} [CommRing K] [Algebra k K]
    {F : StableHomotopy (isStableCategory_qcoh (G.prod (pointsStack X ι)).deRham)}
    {F' : StableHomotopy (isStableCategory_qcoh G.deRham)} {β : K →ₐ[k] End F} {γ : K →ₐ[k] End F'}
    (hβ : ∀ (j : ℤ) (L : Type u) [Field L] (q : K ⊗[k] (G.prod (pointsStack X ι)).p.obj v →+* L)
      (η : Fin (n + 1) → L), c.IsCharacteristic (chartAction β c j) q η → η (Fin.last n) = 0)
    (e' : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (deRhamMap (withConstant p G)))).obj F)
    (he' : ∀ a, γ a ≫ e'.hom = e'.hom ≫ (StableHomotopy.map _ _ _).map (β a)) (j : ℤ) :
    letI φ : G.p.obj z →ₐ[k] (G.prod (pointsStack X ι)).p.obj v := (G.p.map f).hom
    letI ψ : (pointsStack X ι).p.obj w →ₐ[k] (G.prod (pointsStack X ι)).p.obj v :=
      ((pointsStack X ι).p.map g ≫ eqToHom v.base_eq).hom
    ∃ π : (chartCohomology v j).obj F →+ (chartCohomology z j).obj F',
      Function.Surjective π ∧
      (∀ x, π x = 0 ↔ x ∈ AddSubgroup.closure
        {y | ∃ b y', ((pointsStack X ι).p.map e).hom b = 0 ∧ mulOperator (k := k) (ψ b) • y' = y}) ∧
      (∀ a x, π (mulOperator (k := k) (φ a) • x) = mulOperator (k := k) a • π x) ∧
      (∀ l x, π (c.derivOperator l.castSucc • x) = s.derivOperator l • π x) ∧
      ∀ a x, π ((chartAction β c j a).hom x) = (chartAction γ s j a).hom (π x) := by
  have h₀ := exists_hom_withConstant h e
  obtain ⟨φ, h₁, h₂⟩ := h₀
  exact exists_chartCohomology_point (withConstant p G) φ h.2 h₁ h₂ hs ht hβ e' he' j

end SatakeTheory.MainEquivalence

end
