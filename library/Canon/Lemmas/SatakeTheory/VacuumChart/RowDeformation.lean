import Canon.Lemmas.SatakeTheory.VacuumChart.OriginFields

/-!
# The deformation of a family along a row

A row of the adjoint bundle of a torsor on a two-chart curve changes the gluing over the dual
numbers. If the row comes from a reduction to a subgroup the deformation has a reduction, too. Its
Kodaira–Spencer class is the class of the row.

## Main result

* `SatakeTheory.CoarseFunctor.exists_rowDeformation`
-/

noncomputable section

open TensorProduct DerivedGeometry TrivSqZeroExt
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong algHom_ext_of_hom)

universe u

namespace SatakeTheory.CoarseFunctor

section Torsor

variable {k H B B' D : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing D] [Algebra k D] {σ : B →ₐ[k] D} {ρ : D →ₐ[k] B}
  {p : D →ₗ[k] B} {ε : D} (h : IsDualBase σ ρ p ε) {P : AffineTorsor k H B}

include h

/-- The element `ε` reduces to zero. -/
theorem IsDualBase.apply_epsilon : ρ ε = 0 := by
  have h₁ := h.decomp ε
  rw [h.part_epsilon, map_one, mul_one, right_eq_add] at h₁
  rw [← h.retract (ρ ε), h₁, map_zero]

/-- The automorphism `1 + ε η` of the trivial deformation of a torsor for a derivation `η` over the
base. -/
theorem IsDualBase.exists_twist {E : AffineTorsor k H D} (s : AffineTorsor.Hom σ P E)
    {η : Module.End k P} (hη : η ∈ verticalDerivations P) :
    ∃ θ : AffineTorsor.Hom (AlgHom.id k D) E E,
      (∀ a, θ.toAlgHom (s.toAlgHom a) = s.toAlgHom a + algebraMap D E ε * s.toAlgHom (η a)) ∧
        ∀ (r : AffineTorsor.Hom ρ E P) a, r.toAlgHom (θ.toAlgHom a) = r.toAlgHom a := by
  obtain ⟨F, hF⟩ := h.exists_hom s hη (v := σ) (by simp)
  have hθ a := (s.extend_apply (χ := AlgHom.id k D) (fun _ ↦ rfl) F a).trans (hF a)
  refine ⟨_, hθ, fun r ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom
    (s.ext_of_apply (e := r.comp _ fun _ ↦ rfl) fun a ↦ (congrArg r.toAlgHom (hθ a)).trans ?_))⟩
  rw [map_add, map_mul, r.map_algebraMap, h.apply_epsilon, map_zero, zero_mul, add_zero]
  rfl

/-- **Derivations along a map of torsors that are zero on the base** are derivations of the target
over its base. -/
theorem IsDualBase.exists_vertical {ψ : B' →ₐ[k] B} {Q : AffineTorsor k H B'}
    {g : AffineTorsor.Hom ψ Q P} {δ : Q →ₗ[k] P} (hδ : IsTorsorDerivation g 0 δ) :
    ∃ η ∈ verticalDerivations P, ∀ a, η (g.toAlgHom a) = δ a := by
  let s := P.baseChangeHom σ
  let r := s.extend (fun b ↦ (h.retract b).symm) (AffineTorsor.Hom.id P)
  have hr (a) : r.toAlgHom (s.toAlgHom a) = a := s.extend_apply _ _ a
  obtain ⟨q, hq, hq', hq₂⟩ := h.exists_part s r hr
  obtain ⟨F, hF⟩ := h.exists_hom s hδ (v := σ.comp ψ) (by simp)
  let G := g.extend (χ := σ) (fun _ ↦ rfl) F
  have hG (a) : G.toAlgHom (g.toAlgHom a) = F.toAlgHom a := g.extend_apply _ F a
  have hrG : r.comp G (fun b ↦ (h.retract b).symm) = AffineTorsor.Hom.id P :=
    g.ext_of_apply fun a ↦ (congrArg r.toAlgHom ((hG a).trans (hF a))).trans (by
      rw [map_add, map_mul, hr, r.map_algebraMap, h.apply_epsilon, map_zero, zero_mul, add_zero]
      rfl)
  have h₀ : p ∘ₗ σ.toLinearMap = 0 := LinearMap.ext fun x ↦ by
    simpa [h.part_one] using h.part_mul x 1
  refine ⟨_, h₀ ▸ h.isTorsorDerivation s hq hq' hq₂ G
    (DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom hrG)), fun a ↦ ?_⟩
  have h₁ := (congrArg q ((hG a).trans (hF a))).trans (map_add q _ _)
  rw [hq] at h₁
  refine h₁.trans ?_
  have := hq 1 (g.toAlgHom a)
  rw [h.part_epsilon, map_one, one_mul, add_eq_right]
  simpa [h.part_one] using this

end Torsor

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

section Chart

variable [Algebra.FiniteType k H] {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- A derivation along a map of families over the overlap that comes from one of a chart, both zero
on the base, is an adjoint row of the chart. -/
theorem IsTorsorDerivation.exists_adjointDerivation {R A A' B B' : Type u} [CommRing R]
    [Algebra k R] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] R ⊗[k] A} {ψ' : B' →ₐ[k] R ⊗[k] A'}
    {χ : B →ₐ[k] B'} {χ' : R ⊗[k] A →ₐ[k] R ⊗[k] A'} {Q : AffineTorsor k H B}
    {Q' : AffineTorsor k H B'} {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R ⊗[k] A')}
    {g : AffineTorsor.Hom ψ Q P} {g' : AffineTorsor.Hom ψ' Q' P'} {i : AffineTorsor.Hom χ Q Q'}
    {i' : AffineTorsor.Hom χ' P P'}
    (hg : ∀ a, g'.toAlgHom (i.toAlgHom a) = i'.toAlgHom (g.toAlgHom a)) {δ : Q →ₗ[k] P}
    {δ' : Q' →ₗ[k] P'} (h : IsTorsorDerivation g 0 δ) (h' : IsTorsorDerivation g' 0 δ')
    (hδ : ∀ a, δ' (i.toAlgHom a) = i'.toAlgHom (δ a)) :
    ∃ w, ∀ a, δ' a = (adjointDerivation P' hd (i'.mapRows w)).1 (g'.toAlgHom a) := by
  obtain ⟨η, hη, he⟩ := (isDualBase_tensorProduct k R A).exists_vertical h
  obtain ⟨w, hw⟩ := (adjointDerivation P hd).surjective ⟨η, hη⟩
  have h₀ := IsTorsorDerivation.precomp (e := g') (g := g') (g' := AffineTorsor.Hom.id P')
    (fun _ ↦ rfl) (adjointDerivation P' hd (i'.mapRows w)).2
  rw [LinearMap.zero_comp] at h₀
  refine ⟨w, LinearMap.congr_fun (h'.ext_of_apply i h₀ fun a ↦ ?_)⟩
  show δ' _ = (adjointDerivation P' hd (i'.mapRows w)).1 (g'.toAlgHom (i.toAlgHom a))
  rw [hδ, hg, ← apply_adjointDerivation, hw, he]

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
  {T : TwoChartTorsor H C R} {T₀ : TwoChartTorsor H C k}
  {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- **The class of derivations along the map to a member of a family**: if those over the charts
differ by an adjoint row on the overlap, its class is that of their values on the coordinates. -/
theorem sub_sum_mem_range_cech (c : CoordinateSystem k R (Fin n)) {z : R →ₐ[k] k}
    (p : TwoChartTorsor.Hom z T T₀) (hp : ∀ i, ∃ e₀ e₁, ExtendChartLifts T (c.deriv i) e₀ e₁ ∧
      ∀ a, p.map (e₀ a - e₁ a) = (adjointDerivation T₀.P hd (κ i)).1 (p.map a))
    {v : T₀.P.rows fun i j ↦ antipode k (d j i)} {D : R →ₗ[k] k}
    (hD : ∀ a b, D (a * b) = z a * D b + z b * D a) {δ₀ : T.P₀ →ₗ[k] T₀.P₀} {δ₁ : T.P₁ →ₗ[k] T₀.P₁}
    {δ : T.P →ₗ[k] T₀.P} (h₀ : IsTorsorDerivation p.hom₀ (D.rTensor C.A₀) δ₀)
    (h₁ : IsTorsorDerivation p.hom₁ (D.rTensor C.A₁) δ₁)
    (h : IsTorsorDerivation p.homOverlap (D.rTensor C.A) δ)
    (e₀ : ∀ a, δ (T.ι₀.toAlgHom a) = T₀.ι₀.toAlgHom (δ₀ a))
    (e₁ : ∀ a, δ (T.ι₁.toAlgHom a) = T₀.ι₁.toAlgHom (δ₁ a) +
      (adjointDerivation T₀.P hd v).1 (p.map (T.ι₁.toAlgHom a))) :
    v - ∑ l, D (c.coord l) • κ l ∈ LinearMap.range (T₀.cech _ 0) := by
  -- the derivation of the parameters
  obtain ⟨D', f₀, f₁, hf, hDt⟩ : ∃ D' f₀ f₁, ExtendChartLifts T D' f₀ f₁ ∧
      ∀ l, D' (c.coord l) = algebraMap k R (D (c.coord l)) := by
    classical
    choose f₀ f₁ hf hκ using hp
    refine ⟨_, _, _, ExtendChartLifts.sum Finset.univ fun l ↦
      (hf l).smul (algebraMap k R (D (c.coord l))), fun l ↦ ?_⟩
    change Derivation.coeFnAddMonoidHom _ _ = _
    simp [Derivation.coeFnAddMonoidHom, Algebra.algebraMap_eq_smul_one]
  have hDz (x) : z (D' x) = D x := by
    let : Algebra R k := z.toRingHom.toAlgebra
    have : IsScalarTower k R k := .of_algebraMap_eq fun x ↦ (z.commutes x).symm
    exact DFunLike.congr_fun (c.derivation_ext (d := (Algebra.linearMap R k).compDer D')
      (e := Derivation.mk' D hD) fun l ↦ (congrArg z (hDt l)).trans (z.commutes _)) x
  obtain ⟨y, hy⟩ := hf.exists_sum_add_cech p hp
  obtain ⟨d₀, hd₀, hr₀⟩ := hf.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := hf.exists₁
  have hb (A : Type u) [CommRing A] [Algebra k A] : D.rTensor A -
      (Algebra.TensorProduct.map z (AlgHom.id k A)).toLinearMap ∘ₗ (D' : R →ₗ[k] R).rTensor A =
        0 := TensorProduct.ext' fun x a ↦ by
    show D x ⊗ₜ[k] a - z (D' x) ⊗ₜ[k] a = 0
    rw [hDz, sub_self]
  -- the rows on the charts
  have hv₀ := h₀.sub (hd₀.postcomp (g' := p.hom₀) fun _ ↦ rfl)
  have hv₁ := h₁.sub (hd₁.postcomp (g' := p.hom₁) fun _ ↦ rfl)
  have hv₂ := h.sub (hf.isDerivation₀.postcomp (g' := p.homOverlap) fun _ ↦ rfl)
  have hv₃ := (h.sub (hf.isDerivation₁.postcomp (g' := p.homOverlap) fun _ ↦ rfl)).sub
    ((adjointDerivation T₀.P hd v).2.precomp (e := p.homOverlap) (g := p.homOverlap) fun _ ↦ rfl)
  rw [hb] at hv₀ hv₁ hv₂ hv₃
  rw [LinearMap.zero_comp, sub_zero] at hv₃
  obtain ⟨w₀, hw₀⟩ := hv₀.exists_adjointDerivation hd (hom_map_ι₀ p) hv₂ (i := T.ι₀)
    (i' := T₀.ι₀) fun a ↦ by
      show δ (T.ι₀.toAlgHom a) - p.map (f₀ (T.ι₀.toAlgHom a)) =
        T₀.ι₀.toAlgHom (δ₀ a - p.map₀ (d₀ a))
      rw [e₀, hr₀, hom_map_ι₀, map_sub]
  obtain ⟨w₁, hw₁⟩ := hv₁.exists_adjointDerivation hd (hom_map_ι₁ p) hv₃ (i := T.ι₁)
    (i' := T₀.ι₁) fun a ↦ by
      show δ (T.ι₁.toAlgHom a) - p.map (f₁ (T.ι₁.toAlgHom a)) -
        (adjointDerivation T₀.P hd v).1 (p.map (T.ι₁.toAlgHom a)) =
          T₀.ι₁.toAlgHom (δ₁ a - p.map₁ (d₁ a))
      rw [e₁, hr₁, hom_map_ι₁ p (d₁ a), map_sub]
      abel
  refine ⟨y + (w₀, w₁), (adjointDerivation T₀.P hd).injective (Subtype.ext
    (LinearMap.ext fun x ↦ ?_))⟩
  have hz : Function.Surjective z := fun x ↦ ⟨algebraMap k R x, z.commutes x⟩
  obtain ⟨a, rfl⟩ := p.homOverlap.surjective
    (TensorProduct.map_surjective hz Function.surjective_id) x
  have hadd (x y) : (adjointDerivation T₀.P hd (x + y)).1 (p.map a) =
      (adjointDerivation T₀.P hd x).1 (p.map a) + (adjointDerivation T₀.P hd y).1 (p.map a) := by
    rw [map_add]
    rfl
  have hsub (x y) : (adjointDerivation T₀.P hd (x - y)).1 (p.map a) =
      (adjointDerivation T₀.P hd x).1 (p.map a) - (adjointDerivation T₀.P hd y).1 (p.map a) := by
    rw [map_sub]
    rfl
  have h₃ := hy a
  simp only [hDz, map_sub, hadd] at h₃
  have h₄ : δ a - p.map (f₀ a) =
      (adjointDerivation T₀.P hd (T₀.ι₀.mapRows w₀)).1 (p.map a) := hw₀ a
  have h₅ : δ a - p.map (f₁ a) - (adjointDerivation T₀.P hd v).1 (p.map a) =
      (adjointDerivation T₀.P hd (T₀.ι₁.mapRows w₁)).1 (p.map a) := hw₁ a
  have h₆ : T₀.cech (fun i j ↦ antipode k (d j i)) 0 (w₀, w₁) =
      T₀.ι₀.mapRows w₀ - T₀.ι₁.mapRows w₁ := by
    simp [TwoChartTorsor.cech]
  show (adjointDerivation T₀.P hd _).1 (p.map a) = (adjointDerivation T₀.P hd _).1 (p.map a)
  rw [map_add, h₆, hadd, hsub, hsub]
  linear_combination -h₃ - h₄ + h₅

end Chart

section Reduction

variable {π : H →ₐc[k] H'} {B D : Type u} [CommRing B] [Algebra k B] [CommRing D] [Algebra k D]
  {σ : B →ₐ[k] D} {ρ : D →ₐ[k] B} {P : AffineTorsor k H B} {Q : AffineTorsor k H' B}
  {E : AffineTorsor k H D} {F : AffineTorsor k H' D}

/-- Retractions commute with a reduction if their sections do. -/
theorem comp_eq_comp_of_section (s : AffineTorsor.Hom σ P E) (s' : AffineTorsor.Hom σ Q F)
    (t : AffineTorsor.Hom ρ E P) (t' : AffineTorsor.Hom ρ F Q)
    (ht : ∀ a, t.toAlgHom (s.toAlgHom a) = a) (ht' : ∀ a, t'.toAlgHom (s'.toAlgHom a) = a)
    {q : HomAlong π (AlgHom.id k B) P Q} {q' : HomAlong π (AlgHom.id k D) E F}
    (hq : q'.toAlgHom.comp s.toAlgHom = s'.toAlgHom.comp q.toAlgHom) :
    q.toAlgHom.comp t.toAlgHom = t'.toAlgHom.comp q'.toAlgHom := by
  refine algHom_ext_of_hom s (fun b ↦ ?_) ?_
  · simp only [AlgHom.comp_apply, t.map_algebraMap, q.map_algebraMap, q'.map_algebraMap,
      t'.map_algebraMap, AlgHom.id_apply]
  · rw [AlgHom.comp_assoc _ q'.toAlgHom, hq]
    exact AlgHom.ext fun a ↦ by simp only [AlgHom.comp_apply, ht, ht']

end Reduction

section Deformation

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {E : TwoChartTorsor H C (TrivSqZeroExt R' R')}
  {s : TwoChartTorsor.Hom (inlAlgHom k R' R') T' E} {q : TwoChartTorsor.Hom (fstHom k R' R') E T'}

/-- A map of families to the trivial deformation with the gluing changed by `1 + ε η` gives
derivations over the charts that differ by `η` on the overlap. -/
theorem exists_isTorsorDerivation_of_twist (hqs : (q.comp s).maps = (TwoChartTorsor.Hom.id T').maps)
    {θ : AffineTorsor.Hom (AlgHom.id k (TrivSqZeroExt R' R' ⊗[k] C.A)) E.P E.P}
    {η : Module.End k T'.P}
    (hθ : ∀ a, θ.toAlgHom (s.map a) = s.map a + paramHom E.P (inr 1) * s.map (η a))
    {φ : R →ₐ[k] TrivSqZeroExt R' R'} (F : TwoChartTorsor.Hom φ T (E.twist θ)) {f : R →ₐ[k] R'}
    {h : TwoChartTorsor.Hom f T T'} (h₀ : ∀ a, q.map₀ (F.map₀ a) = h.map₀ a)
    (h₁ : ∀ a, q.map₁ (F.map₁ a) = h.map₁ a) (h₂ : ∀ a, q.map (F.map a) = h.map a) :
    let D := (sndHom R' R').restrictScalars k ∘ₗ φ.toLinearMap
    ∃ δ₀ δ₁ δ, IsTorsorDerivation h.hom₀ (D.rTensor C.A₀) δ₀ ∧
      IsTorsorDerivation h.hom₁ (D.rTensor C.A₁) δ₁ ∧
        IsTorsorDerivation h.homOverlap (D.rTensor C.A) δ ∧
          (∀ a, δ (T.ι₀.toAlgHom a) = T'.ι₀.toAlgHom (δ₀ a)) ∧
            ∀ a, δ (T.ι₁.toAlgHom a) = T'.ι₁.toAlgHom (δ₁ a) + η (h.map (T.ι₁.toAlgHom a)) := by
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hqs
  obtain ⟨δ₀, hδ₀, e₀⟩ := exists_isTorsorDerivation (s := s.hom₀) (r := q.hom₀)
    (DFunLike.congr_fun hqs.1) (g := h.hom₀) F.hom₀ h₀
  obtain ⟨δ₁, hδ₁, e₁⟩ := exists_isTorsorDerivation (s := s.hom₁) (r := q.hom₁)
    (DFunLike.congr_fun hqs.2.1) (g := h.hom₁) F.hom₁ h₁
  obtain ⟨δ, hδ, e⟩ := exists_isTorsorDerivation (s := s.homOverlap) (r := q.homOverlap)
    (DFunLike.congr_fun hqs.2.2) (g := h.homOverlap) F.homOverlap h₂
  refine ⟨δ₀, δ₁, δ, hδ₀, hδ₁, hδ, fun a ↦ ?_, fun a ↦ ?_⟩
  · refine (isDualBase_tensorProduct k R' C.A).eq_of_epsilon_mul_eq s.homOverlap
      (add_left_cancel ((e (T.ι₀.toAlgHom a)).symm.trans ((hom_map_ι₀ F a).trans ?_)))
    refine (congrArg E.ι₀.toAlgHom (e₀ a)).trans ?_
    rw [map_add, map_mul]
    exact congrArg₂ (· + ·) ((hom_map_ι₀ s _).symm.trans (congrArg s.map (hom_map_ι₀ h a).symm))
      (congrArg₂ (· * ·) (ι₀_paramHom E _) (hom_map_ι₀ s _).symm)
  · refine (isDualBase_tensorProduct k R' C.A).eq_of_epsilon_mul_eq s.homOverlap
      (add_left_cancel ((e (T.ι₁.toAlgHom a)).symm.trans ((hom_map_ι₁ F a).trans ?_)))
    have h₃ : E.ι₁.toAlgHom (F.map₁ a) = s.map (h.map (T.ι₁.toAlgHom a)) +
        paramHom E.P (inr 1) * s.map (T'.ι₁.toAlgHom (δ₁ a)) := by
      refine (congrArg E.ι₁.toAlgHom (e₁ a)).trans ?_
      rw [map_add, map_mul]
      exact congrArg₂ (· + ·) ((hom_map_ι₁ s _).symm.trans (congrArg s.map (hom_map_ι₁ h a).symm))
        (congrArg₂ (· * ·) (ι₁_paramHom E _) (hom_map_ι₁ s _).symm)
    refine (congrArg θ.toAlgHom h₃).trans ?_
    have h₄ : θ.toAlgHom (paramHom E.P (inr 1)) = paramHom E.P (inr 1) := θ.map_algebraMap _
    have h₅ : paramHom E.P (inr 1) * paramHom E.P (inr 1) = 0 := by
      rw [← map_mul, inr_mul_inr, map_zero]
    show _ = s.map (h.map (T.ι₁.toAlgHom a)) + paramHom E.P (inr 1) * s.map (T'.ι₁.toAlgHom (δ₁ a) +
      η (h.map (T.ι₁.toAlgHom a)))
    rw [map_add, map_mul, h₄, hθ, hθ, map_add]
    linear_combination s.map (η (T'.ι₁.toAlgHom (δ₁ a))) * h₅

end Deformation

variable {π : H →ₐc[k] H'} {C : TwoChartCurve k} [Algebra.FiniteType k H] {r : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {T₀ : TwoChartTorsor H C k}
  {Z₀ : TwoChartTorsor H' C k} (q : FamilyAlong π T₀ Z₀)

/-- **The deformation of a torsor along a row** that comes from a reduction `Z₀`: a torsor over the
dual numbers with a reduction. The maps of a family with coordinates to it move the coordinates by
the class of the row. -/
theorem exists_rowDeformation (v : T₀.P.rows fun i j ↦ antipode k (d j i)) {η : Module.End k Z₀.P}
    (hη : η ∈ verticalDerivations Z₀.P)
    (hv : ∀ a, q.hom.toAlgHom ((adjointDerivation T₀.P hd v).1 a) = η (q.hom.toAlgHom a)) :
    ∃ (T₁ : TwoChartTorsor H C (DualNumber k)) (Z₁ : TwoChartTorsor H' C (DualNumber k))
      (q₁ : FamilyAlong π T₁ Z₁) (e : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T₁ T₀)
      (e' : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) Z₁ Z₀), q₁.Commutes q e e' ∧
        ∀ {R : Type u} [CommRing R] [Algebra k R] {n : ℕ} (c : CoordinateSystem k R (Fin n))
          {T : TwoChartTorsor H C R} {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}
          {z : R →ₐ[k] k} (p : TwoChartTorsor.Hom z T T₀) (_ : ∀ i, ∃ e₀ e₁,
            ExtendChartLifts T (c.deriv i) e₀ e₁ ∧
              ∀ a, p.map (e₀ a - e₁ a) = (adjointDerivation T₀.P hd (κ i)).1 (p.map a))
          {φ : R →ₐ[k] DualNumber k} (_ : ∀ x, (φ x).fst = z x) (h : TwoChartTorsor.Hom φ T T₁)
          (_ : ∀ a, e.map (h.map a) = p.map a),
          v - ∑ l, (φ (c.coord l)).snd • κ l ∈ LinearMap.range (T₀.cech _ 0) := by
  obtain ⟨E, s, t, hst⟩ := exists_dualFamily T₀
  obtain ⟨E', s', t', hst'⟩ := exists_dualFamily Z₀
  obtain ⟨q', hq'⟩ := q.exists_familyAlong_hom s s'
  have hst₀ := hst
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hst₀ hst'
  have hI := isDualBase_tensorProduct k k C.A
  obtain ⟨θ, hθ, hθt⟩ := hI.exists_twist s.homOverlap (adjointDerivation T₀.P hd v).2
  obtain ⟨θ', hθ', hθt'⟩ := hI.exists_twist s'.homOverlap hη
  have hqθ : q'.hom.toAlgHom.comp θ.toAlgHom = θ'.toAlgHom.comp q'.hom.toAlgHom := by
    refine algHom_ext_of_hom s.homOverlap (fun b ↦ ?_) (AlgHom.ext fun a ↦ ?_)
    · simp only [AlgHom.comp_apply, θ.map_algebraMap, q'.hom.map_algebraMap, θ'.map_algebraMap,
        AlgHom.id_apply]
    · have hs (a) : q'.hom.toAlgHom (s.homOverlap.toAlgHom a) =
          s'.homOverlap.toAlgHom (q.hom.toAlgHom a) := DFunLike.congr_fun hq'.comp a
      simp only [AlgHom.comp_apply, hθ, map_add, map_mul, hs, hθ', hv, q'.hom.map_algebraMap,
        AlgHom.id_apply]
  refine ⟨E.twist θ, E'.twist θ', ⟨q'.hom₀, q'.hom₁, q'.hom, q'.comm₀, ?_⟩,
    t.ofTwist (hθt t.homOverlap), t'.ofTwist (hθt' t'.homOverlap), ⟨?_, ?_, ?_⟩, ?_⟩
  · show q'.hom.toAlgHom.comp (θ.toAlgHom.comp E.ι₁.toAlgHom) =
      (θ'.toAlgHom.comp E'.ι₁.toAlgHom).comp q'.hom₁.toAlgHom
    rw [← AlgHom.comp_assoc, hqθ, AlgHom.comp_assoc, q'.comm₁, ← AlgHom.comp_assoc]
  · exact comp_eq_comp_of_section s.hom₀ s'.hom₀ t.hom₀ t'.hom₀ (DFunLike.congr_fun hst₀.1)
      (DFunLike.congr_fun hst'.1) (q := q.hom₀) (q' := q'.hom₀) hq'.comp₀
  · exact comp_eq_comp_of_section s.hom₁ s'.hom₁ t.hom₁ t'.hom₁ (DFunLike.congr_fun hst₀.2.1)
      (DFunLike.congr_fun hst'.2.1) (q := q.hom₁) (q' := q'.hom₁) hq'.comp₁
  · exact comp_eq_comp_of_section s.homOverlap s'.homOverlap t.homOverlap t'.homOverlap
      (DFunLike.congr_fun hst₀.2.2) (DFunLike.congr_fun hst'.2.2) (q := q.hom) (q' := q'.hom)
      hq'.comp
  · intro R _ _ n c T κ z p hp φ hφ h hh
    obtain ⟨p', hp₀, hp₁, hp₂⟩ : ∃ p' : TwoChartTorsor.Hom ((fstHom k k k).comp φ) T T₀,
        (∀ a, t.map₀ (h.map₀ a) = p'.map₀ a) ∧ (∀ a, t.map₁ (h.map₁ a) = p'.map₁ a) ∧
          ∀ a, t.map (h.map a) = p'.map a :=
      ⟨(t.ofTwist (hθt t.homOverlap)).comp h, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hpp (a) : p'.map a = p.map a := (hp₂ a).symm.trans (hh a)
    obtain ⟨δ₀, δ₁, δ, h₀, h₁, h₂, e₀, e₁⟩ :=
      exists_isTorsorDerivation_of_twist hst hθ h hp₀ hp₁ hp₂
    have hL (x y) : (φ (x * y)).snd = (φ x).fst * (φ y).snd + (φ y).fst * (φ x).snd := by
      rw [map_mul, snd_mul]
      simp [mul_comm]
    exact sub_sum_mem_range_cech (D := (sndHom k k).restrictScalars k ∘ₗ φ.toLinearMap) hd c p'
      (by simpa only [hpp] using hp) hL h₀ h₁ h₂ e₀ e₁

end SatakeTheory.CoarseFunctor

end
