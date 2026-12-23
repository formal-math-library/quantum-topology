import Canon.Lemmas.MainEquivalence.Chart.SmoothLocus

/-!
# Infinitesimal automorphisms of a fibre of a submersive family

An infinitesimal automorphism of a fibre of a submersive family of torsors extends to one of the
family, over a derivation of the parameters that vanishes at the point. On tangent vectors of the
parameters this derivation acts by the commutator with the given automorphism.

## Main results

* `SatakeTheory.CoarseFunctor.IsSubmersive.exists_ofSource_eq_ofTarget`
* `SatakeTheory.CoarseFunctor.ExtendChartLifts.lie`
* `SatakeTheory.CoarseFunctor.map_lie_sub_lie`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Lift

attribute [local instance] AffineTorsor.rowsModule

variable [Algebra.FiniteType k H] {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing A] [Algebra k A] {φ : R →ₐ[k] R'} {P : AffineTorsor k H (R ⊗[k] A)}
  {P' : AffineTorsor k H (R' ⊗[k] A)}

/-- Vertical derivations lift along surjective changes of the parameters. -/
theorem exists_verticalDerivation_lift (hφ : Function.Surjective φ)
    (f : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A)) P P')
    {η : Module.End k P'} (hη : η ∈ verticalDerivations P') :
    ∃ η' ∈ verticalDerivations P, ∀ a, f.toAlgHom (η' a) = η (f.toAlgHom a) := by
  let : Algebra R R' := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  obtain ⟨e, he⟩ : ∃ e : R' ⊗[R] P.rows _ ≃ₗ[R'] P'.rows _,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : A)) • f.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (f := f) hc
  obtain ⟨w, hw⟩ := (adjointDerivation P' hd).surjective ⟨η, hη⟩
  obtain ⟨v, rfl⟩ : ∃ v, f.mapRows v = w := by
    obtain ⟨t, rfl⟩ := e.surjective w
    clear hw
    induction t with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add t t' h h' =>
      obtain ⟨v, hv⟩ := h
      obtain ⟨v', hv'⟩ := h'
      exact ⟨v + v', by rw [map_add, map_add, hv, hv']⟩
    | tmul s v =>
      obtain ⟨r, rfl⟩ := hφ s
      exact ⟨(r ⊗ₜ[k] (1 : A)) • v, by rw [f.mapRows_smul, he]; simp⟩
  exact ⟨_, (adjointDerivation P hd v).2, fun a ↦ (apply_adjointDerivation hd f v a).trans
    (LinearMap.congr_fun (congrArg Subtype.val hw) _)⟩

end Lift

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- On a submersive family a vertical derivation over the overlap that vanishes at a point is the
difference of extensions of lifts of one derivation to the two charts, all of which vanish there. -/
theorem IsSubmersive.exists_isCorrection [Algebra.FiniteType k H] (hT : IsSubmersive T)
    {φ : R →ₐ[k] R'} (hφ : Function.Surjective φ) (q : TwoChartTorsor.Hom φ T T')
    {δ : Module.End k T.P} (hδ : δ ∈ verticalDerivations T.P) (h : ∀ a, q.map (δ a) = 0) :
    ∃ D δ₀ δ₁ ε₀ ε₁, IsCorrection q (TwoChartTorsor.Hom.id T).hom₀ (TwoChartTorsor.Hom.id T).hom₁
      (TwoChartTorsor.Hom.id T).homOverlap (TwoChartTorsor.Hom.id T).homOverlap D δ₀ δ₁ ε₀ ε₁ ∧
        ε₀ - ε₁ = δ := by
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  obtain ⟨w, hw⟩ := (adjointDerivation T.P hd).surjective ⟨δ, hδ⟩
  obtain rfl : (adjointDerivation T.P hd w).1 = δ := congrArg Subtype.val hw
  have hw₀ : q.homOverlap.mapRows w = 0 := by
    refine (adjointDerivation T'.P hd).injective (Subtype.ext (LinearMap.ext fun x ↦ ?_))
    obtain ⟨a, rfl⟩ := q.homOverlap.surjective (TwoChartTorsor.surjective_map_id hφ _) x
    rw [← apply_adjointDerivation, map_zero]
    exact h a
  refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) ?_ (fun x y _ _ hx hy ↦ ?_)
    (mem_closure_of_mapRows_eq_zero hc q.homOverlap hφ (TwoChartTorsor.Hom.id T).homOverlap hw₀)
  · obtain ⟨i, v, hi, rfl⟩ := hx
    obtain ⟨D, e₀, e₁, h, he⟩ := hT _ (adjointDerivation T.P hd v).2
    obtain ⟨D', δ₀, δ₁, h'⟩ := IsCorrection.of_extendChartLifts (p := q) hi h
      (f₀ := (TwoChartTorsor.Hom.id T).hom₀) (f₁ := (TwoChartTorsor.Hom.id T).hom₁)
      (g₀ := (TwoChartTorsor.Hom.id T).homOverlap) (g₁ := (TwoChartTorsor.Hom.id T).homOverlap)
      (fun _ ↦ rfl) fun _ ↦ rfl
    refine ⟨D', δ₀, δ₁, _, _, h', LinearMap.ext fun a ↦ ?_⟩
    rw [adjointDerivation_smul_apply]
    exact (mul_sub (paramHom T.P i) (e₀ a) (e₁ a)).symm.trans
      (congrArg (paramHom T.P i * ·) (LinearMap.congr_fun he a))
  · exact ⟨0, 0, 0, 0, 0, .zero .., by simp⟩
  · obtain ⟨D, δ₀, δ₁, ε₀, ε₁, h, he⟩ := hx
    obtain ⟨D', δ₀', δ₁', ε₀', ε₁', h', he'⟩ := hy
    exact ⟨_, _, _, _, _, h.add h', by rw [add_sub_add_comm, he, he', map_add]; rfl⟩

/-- An equivariant derivation over zero is vertical. -/
theorem IsTorsorDerivation.mem_verticalDerivations {B : Type u} [CommRing B] [Algebra k B]
    {P : AffineTorsor k H B} {ψ : B →ₐ[k] B} {i : AffineTorsor.Hom ψ P P}
    (hi : ∀ a, i.toAlgHom a = a) {δ : Module.End k P} (h : IsTorsorDerivation i 0 δ) :
    δ ∈ verticalDerivations P :=
  ⟨fun a b ↦ by simpa [hi] using h.leibniz a b, h.isEquivariant, h.apply_algebraMap⟩

/-- **Infinitesimal automorphisms of a fibre extend to a submersive family**, over a derivation of
the parameters that vanishes at the point. -/
theorem IsSubmersive.exists_ofSource_eq_ofTarget [Algebra.FiniteType k H] (hT : IsSubmersive T)
    {φ : R →ₐ[k] R'} (hφ : Function.Surjective φ) (q : TwoChartTorsor.Hom φ T T') {t : Atiyah T'}
    (ht : t.base = 0) :
    ∃ x : Atiyah T, FamilyDerivation.ofSource q x = FamilyDerivation.ofTarget q t := by
  obtain ⟨v₀, h₀, hs₀⟩ := exists_verticalDerivation_lift hφ q.hom₀
    (IsTorsorDerivation.mem_verticalDerivations (fun _ ↦ rfl) (by simpa [ht] using t.isDerivation₀))
  obtain ⟨v₁, h₁, hs₁⟩ := exists_verticalDerivation_lift hφ q.hom₁
    (IsTorsorDerivation.mem_verticalDerivations (fun _ ↦ rfl) (by simpa [ht] using t.isDerivation₁))
  have hv := IsTorsorDerivation.mem_verticalDerivations (fun _ ↦ rfl)
    (show IsTorsorDerivation (TwoChartTorsor.Hom.id T').homOverlap 0 t.map by
      simpa [ht] using t.isDerivation)
  obtain ⟨w₀, hw₀, hr₀⟩ := IsTorsorDerivation.exists_extend (d := 0) (d' := 0)
    (i := AffineTorsor.Hom.id T.P₀) (i' := AffineTorsor.Hom.id T.P)
    (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₀ (fun _ ↦ by simp) h₀
  obtain ⟨w₁, hw₁, hr₁⟩ := IsTorsorDerivation.exists_extend (d := 0) (d' := 0)
    (i := AffineTorsor.Hom.id T.P₁) (i' := AffineTorsor.Hom.id T.P)
    (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₁ (fun _ ↦ by simp) h₁
  have hq : IsTorsorDerivation q.homOverlap 0 (t.map ∘ₗ q.map.toLinearMap) := by
    have := (show IsTorsorDerivation (AffineTorsor.Hom.id T'.P) 0 t.map from hv).precomp
      (g := q.homOverlap) (e := q.homOverlap) fun _ ↦ rfl
    rwa [LinearMap.zero_comp] at this
  have hq₀ : q.map.toLinearMap ∘ₗ w₀ = t.map ∘ₗ q.map.toLinearMap := by
    have := hw₀.postcomp (g' := q.homOverlap) (e := q.homOverlap) fun _ ↦ rfl
    refine IsTorsorDerivation.ext_of_apply T.ι₀ this (by simpa using hq) fun a ↦ ?_
    show q.map (w₀ (T.ι₀.toAlgHom a)) = t.map (q.map (T.ι₀.toAlgHom a))
    rw [hr₀, q.map_ι₀, q.map_ι₀, t.map_ι₀]
    exact congrArg T'.ι₀.toAlgHom (hs₀ a)
  have hq₁ : q.map.toLinearMap ∘ₗ w₁ = t.map ∘ₗ q.map.toLinearMap := by
    have := hw₁.postcomp (g' := q.homOverlap) (e := q.homOverlap) fun _ ↦ rfl
    refine IsTorsorDerivation.ext_of_apply T.ι₁ this (by simpa using hq) fun a ↦ ?_
    show q.map (w₁ (T.ι₁.toAlgHom a)) = t.map (q.map (T.ι₁.toAlgHom a))
    rw [hr₁, q.map_ι₁, q.map_ι₁, t.map_ι₁]
    exact congrArg T'.ι₁.toAlgHom (hs₁ a)
  obtain ⟨D, δ₀, δ₁, ε₀, ε₁, h, he⟩ := hT.exists_isCorrection hφ q (sub_mem hw₁ hw₀) fun a ↦ by
    rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun (hq₁.trans hq₀.symm) a
  have he' : w₀ + ε₀ = w₁ + ε₁ := by rw [add_comm w₀, ← sub_eq_sub_iff_add_eq_add, he]
  refine ⟨{
    base := D
    map₀ := v₀ + δ₀
    map₁ := v₁ + δ₁
    map := w₀ + ε₀
    leibniz := h.leibniz
    isDerivation₀ := ?_
    isDerivation₁ := ?_
    isDerivation := ?_
    map_ι₀ := fun a ↦ ?_
    map_ι₁ := fun a ↦ ?_ }, FamilyDerivation.ext (LinearMap.ext fun r ↦ ?_)
      (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)⟩
  · have := IsTorsorDerivation.add (g := (TwoChartTorsor.Hom.id T).hom₀) (d := 0)
      ⟨h₀.leibniz, h₀.isEquivariant, h₀.apply_algebraMap⟩ h.isDerivation₀
    rwa [zero_add] at this
  · have := IsTorsorDerivation.add (g := (TwoChartTorsor.Hom.id T).hom₁) (d := 0)
      ⟨h₁.leibniz, h₁.isEquivariant, h₁.apply_algebraMap⟩ h.isDerivation₁
    rwa [zero_add] at this
  · have := IsTorsorDerivation.add (g := (TwoChartTorsor.Hom.id T).homOverlap) (d := 0)
      ⟨hw₀.leibniz, hw₀.isEquivariant, hw₀.apply_algebraMap⟩ h.isDerivationOverlap₀
    rwa [zero_add] at this
  · rw [LinearMap.add_apply, LinearMap.add_apply, hr₀, h.map_ι₀, map_add]
  · rw [he', LinearMap.add_apply, LinearMap.add_apply, hr₁, h.map_ι₁, map_add]
  · exact (h.apply_eq_zero r).trans (LinearMap.congr_fun ht _).symm
  · exact (map_add q.map₀ (v₀ a) (δ₀ a)).trans (by rw [h.apply_eq_zero₀, add_zero]; exact hs₀ a)
  · exact (map_add q.map₁ (v₁ a) (δ₁ a)).trans (by rw [h.apply_eq_zero₁, add_zero]; exact hs₁ a)
  · exact (map_add q.map (w₀ a) (ε₀ a)).trans (by
      rw [h.apply_eq_zeroOverlap, add_zero]; exact LinearMap.congr_fun hq₀ a)

/-- **Derivations of the family act on chart lifts** by commutators. -/
theorem ExtendChartLifts.lie {D : Derivation k R R} {e₀ e₁ : Module.End k T.P}
    (h : ExtendChartLifts T D e₀ e₁) (x : Atiyah T) :
    ExtendChartLifts T ⁅x.toDerivation, D⁆ ⁅x.map, e₀⁆ ⁅x.map, e₁⁆ := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      ((⁅x.toDerivation, D⁆ : Derivation k R R) : R →ₗ[k] R).rTensor A =
        x.base.rTensor A ∘ₗ (D : R →ₗ[k] R).rTensor A -
          (D : R →ₗ[k] R).rTensor A ∘ₗ x.base.rTensor A := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_sub]
    rfl
  refine ⟨?_, ?_, ⟨⁅x.map₀, d₀⁆, ?_, fun a ↦ ?_⟩, ⟨⁅x.map₁, d₁⁆, ?_, fun a ↦ ?_⟩⟩
  · rw [hc]; exact x.isDerivation.lie (fun _ ↦ rfl) h.isDerivation₀
  · rw [hc]; exact x.isDerivation.lie (fun _ ↦ rfl) h.isDerivation₁
  · rw [hc]; exact x.isDerivation₀.lie (fun _ ↦ rfl) hd₀
  · show x.map (e₀ _) - e₀ (x.map _) = T.ι₀.toAlgHom (x.map₀ (d₀ a) - d₀ (x.map₀ a))
    rw [hr₀, x.map_ι₀, x.map_ι₀, hr₀, map_sub]
  · rw [hc]; exact x.isDerivation₁.lie (fun _ ↦ rfl) hd₁
  · show x.map (e₁ _) - e₁ (x.map _) = T.ι₁.toAlgHom (x.map₁ (d₁ a) - d₁ (x.map₁ a))
    rw [hr₁, x.map_ι₁, x.map_ι₁, hr₁, map_sub]

/-- **Isotropy acts on tangent vectors by the adjoint action**: if a derivation of the family
restricts to `t` at a point and the Kodaira–Spencer class of `D` there is `η`, then that of the
commutator is `⁅t, η⁆`. -/
theorem map_lie_sub_lie {φ : R →ₐ[k] R'} {q : TwoChartTorsor.Hom φ T T'} {x : Atiyah T}
    {t : Atiyah T'} (hx : FamilyDerivation.ofSource q x = FamilyDerivation.ofTarget q t)
    {e₀ e₁ : Module.End k T.P} {η : Module.End k T'.P} (h : ∀ a, q.map (e₀ a - e₁ a) = η (q.map a))
    (a : T.P) : q.map (⁅x.map, e₀⁆ a - ⁅x.map, e₁⁆ a) = ⁅t.map, η⁆ (q.map a) := by
  have hm (b : T.P) : q.map (x.map b) = t.map (q.map b) :=
    LinearMap.congr_fun (congrArg FamilyDerivation.map hx) b
  show q.map (x.map (e₀ a) - e₀ (x.map a) - (x.map (e₁ a) - e₁ (x.map a))) =
    t.map (η (q.map a)) - η (t.map (q.map a))
  rw [← h, ← hm, ← hm, ← h, ← map_sub, map_sub x.map]
  congr 1
  abel

/-- At a point where one derivation of the parameters vanishes, another one followed by it is the
opposite of the commutator. -/
theorem Atiyah.map_apply_base {φ : R →ₐ[k] R'} {x : Atiyah T} (hx : ∀ r, φ (x.base r) = 0)
    (D : Derivation k R R) (r : R) : φ (D (x.base r)) = -φ (⁅x.toDerivation, D⁆ r) := by
  show _ = -φ (x.base (D r) - D (x.base r))
  rw [map_sub, hx, zero_sub, neg_neg]

end SatakeTheory.CoarseFunctor
