import Canon.Lemmas.MainEquivalence.Chart.InfinitesimalLift
import Canon.Lemmas.MainEquivalence.Chart.TwistedGrading

/-!
# Kodaira–Spencer classes at a point

A family of torsors on a curve has a Kodaira–Spencer class at every bundle of the family, for each
derivation of the parameters. It is a vertical derivation over the overlap, up to differences of
vertical derivations over the two charts, and depends only on the value of the derivation at the
point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_extendChartLifts`: derivations of the parameters have lifts to
  the charts.
* `SatakeTheory.CoarseFunctor.ExtendChartLifts.mem_extensions`: the class of a derivation that
  vanishes at the point.
* `SatakeTheory.CoarseFunctor.exists_classForm`: linear forms on the classes are forms on the
  derivations of the parameters.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {φ : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- Derivations of the parameters have lifts to the charts. -/
theorem exists_extendChartLifts [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (T : TwoChartTorsor H C R) (D : Derivation k R R) : ∃ e₀ e₁, ExtendChartLifts T D e₀ e₁ := by
  obtain ⟨d₀, hd₀⟩ := IsTorsorDerivation.exists_lift hμ (i := (TwoChartTorsor.Hom.id T).hom₀)
    (fun _ ↦ rfl) (paramDerivation D C.A₀)
  obtain ⟨d₁, hd₁⟩ := IsTorsorDerivation.exists_lift hμ (i := (TwoChartTorsor.Hom.id T).hom₁)
    (fun _ ↦ rfl) (paramDerivation D C.A₁)
  obtain ⟨e₀, he₀, h₀⟩ := IsTorsorDerivation.exists_extend
    (i' := (TwoChartTorsor.Hom.id T).homOverlap) (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₀
    (d' := paramDerivation D C.A) (paramDerivation_map D C.i₀) hd₀
  obtain ⟨e₁, he₁, h₁⟩ := IsTorsorDerivation.exists_extend
    (i' := (TwoChartTorsor.Hom.id T).homOverlap) (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₁
    (d' := paramDerivation D C.A) (paramDerivation_map D C.i₁) hd₁
  exact ⟨e₀, e₁, he₀, he₁, ⟨d₀, hd₀, h₀⟩, ⟨d₁, hd₁, h₁⟩⟩

variable {D : Derivation k R R} {e₀ e₁ : Module.End k T.P}

/-- Chart lifts of a derivation of the parameters have a class at each restriction of the family. -/
theorem ExtendChartLifts.exists_class (hφ : Function.Surjective φ) (p : TwoChartTorsor.Hom φ T T')
    (h : ExtendChartLifts T D e₀ e₁) :
    ∃ θ ∈ verticalDerivations T'.P, ∀ a, θ (p.map a) = p.map (e₀ a - e₁ a) := by
  have h₁ := h.isDerivation₀.sub h.isDerivation₁
  rw [sub_self] at h₁
  have h₂ := h₁.postcomp (g' := p.homOverlap) (e := p.homOverlap) fun _ ↦ rfl
  rw [LinearMap.comp_zero] at h₂
  exact h₂.exists_verticalDerivation (TwoChartTorsor.surjective_map_id hφ _)

/-- The class of a derivation does not change with the parameters. -/
theorem ExtendChartLifts.exists_extend_class (hφ : Function.Surjective φ)
    {p : TwoChartTorsor.Hom φ T T'} (h : ExtendChartLifts T D e₀ e₁) {θ : Module.End k T'.P}
    (hθ : ∀ a, θ (p.map a) = p.map (e₀ a - e₁ a)) {R₁ : Type u} [CommRing R₁] [Algebra k R₁]
    {ψ : R →ₐ[k] R₁} {χ : R₁ →ₐ[k] R'} (hχ : Function.Surjective χ) {T₁ : TwoChartTorsor H C R₁}
    (f : TwoChartTorsor.Hom ψ T T₁) {q : TwoChartTorsor.Hom χ T₁ T'}
    (hq : ∀ a, q.map (f.map a) = p.map a) {D' : Derivation k R₁ R₁}
    (hD : ∀ r, D' (ψ r) = ψ (D r)) :
    ∃ e₀' e₁', ExtendChartLifts T₁ D' e₀' e₁' ∧ ∀ a, θ (q.map a) = q.map (e₀' a - e₁' a) := by
  obtain ⟨e₀', e₁', h', h₀, h₁⟩ := h.exists_extend f hD
  obtain ⟨θ', -, hθ'⟩ := h'.exists_class hχ q
  obtain rfl : θ = θ' := LinearMap.ext fun b ↦ by
    obtain ⟨a, rfl⟩ := p.homOverlap.surjective (TwoChartTorsor.surjective_map_id hφ _) b
    change θ (p.map a) = θ' (p.map a)
    rw [hθ, ← hq, ← hq, hθ', h₀, h₁, map_sub f.map]
  exact ⟨e₀', e₁', h', hθ'⟩

/-- **The class of a derivation that vanishes at the point** is a difference of vertical
derivations over the charts. -/
theorem ExtendChartLifts.mem_extensions (hφ : Function.Surjective φ)
    {p : TwoChartTorsor.Hom φ T T'} (hD : ∀ r, φ (D r) = 0) (h : ExtendChartLifts T D e₀ e₁)
    {θ : Module.End k T'.P} (hθ : ∀ a, θ (p.map a) = p.map (e₀ a - e₁ a)) :
    θ ∈ extensions T'.ι₀ ⊔ extensions T'.ι₁ := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      (Algebra.TensorProduct.map φ (AlgHom.id k A)).toLinearMap ∘ₗ
        (D : R →ₗ[k] R).rTensor A = 0 := TensorProduct.ext' fun r a ↦ by simp [hD]
  obtain ⟨x₀, hx₀, hs₀⟩ := (hc C.A ▸ h.isDerivation₀.postcomp (g' := p.homOverlap)
    (e := p.homOverlap) fun _ ↦ rfl).exists_verticalDerivation
      (TwoChartTorsor.surjective_map_id hφ _)
  obtain ⟨x₁, hx₁, hs₁⟩ := (hc C.A ▸ h.isDerivation₁.postcomp (g' := p.homOverlap)
    (e := p.homOverlap) fun _ ↦ rfl).exists_verticalDerivation
      (TwoChartTorsor.surjective_map_id hφ _)
  obtain ⟨y₀, hy₀, ht₀⟩ := (hc C.A₀ ▸ hd₀.postcomp (g' := p.hom₀)
    (e := p.hom₀) fun _ ↦ rfl).exists_verticalDerivation
      (TwoChartTorsor.surjective_map_id hφ _)
  obtain ⟨y₁, hy₁, ht₁⟩ := (hc C.A₁ ▸ hd₁.postcomp (g' := p.hom₁)
    (e := p.hom₁) fun _ ↦ rfl).exists_verticalDerivation
      (TwoChartTorsor.surjective_map_id hφ _)
  have hθ' : θ = x₀ - x₁ := LinearMap.ext fun b ↦ by
    obtain ⟨a, rfl⟩ := p.homOverlap.surjective (TwoChartTorsor.surjective_map_id hφ _) b
    exact (hθ a).trans ((map_sub p.map _ _).trans (congrArg₂ _ (hs₀ a).symm (hs₁ a).symm))
  rw [hθ']
  refine Submodule.sub_mem _ (Submodule.mem_sup_left ⟨hx₀, y₀, hy₀, fun b ↦ ?_⟩)
    (Submodule.mem_sup_right ⟨hx₁, y₁, hy₁, fun b ↦ ?_⟩)
  · obtain ⟨a, rfl⟩ := p.hom₀.surjective (TwoChartTorsor.surjective_map_id hφ _) b
    have h₁ : x₀ (p.map (T.ι₀.toAlgHom a)) = p.map (e₀ (T.ι₀.toAlgHom a)) := hs₀ _
    rw [p.map_ι₀, hr₀, p.map_ι₀] at h₁
    exact h₁.trans (congrArg T'.ι₀.toAlgHom (ht₀ a).symm)
  · obtain ⟨a, rfl⟩ := p.hom₁.surjective (TwoChartTorsor.surjective_map_id hφ _) b
    have h₁ : x₁ (p.map (T.ι₁.toAlgHom a)) = p.map (e₁ (T.ι₁.toAlgHom a)) := hs₁ _
    rw [p.map_ι₁, hr₁, p.map_ι₁] at h₁
    exact h₁.trans (congrArg T'.ι₁.toAlgHom (ht₁ a).symm)

/-- **A linear form on the classes** depends only on the values of the derivation at the point. -/
theorem ExtendChartLifts.apply_eq (hφ : Function.Surjective φ) {p : TwoChartTorsor.Hom φ T T'}
    {l : Module.Dual k (Module.End k T'.P)}
    (hl : extensions T'.ι₀ ⊔ extensions T'.ι₁ ≤ LinearMap.ker l) (h : ExtendChartLifts T D e₀ e₁)
    {D' : Derivation k R R} {e₀' e₁' : Module.End k T.P} (h' : ExtendChartLifts T D' e₀' e₁')
    (hD : ∀ r, φ (D r) = φ (D' r)) {θ θ' : Module.End k T'.P}
    (hθ : ∀ a, θ (p.map a) = p.map (e₀ a - e₁ a))
    (hθ' : ∀ a, θ' (p.map a) = p.map (e₀' a - e₁' a)) : l θ = l θ' := by
  have := (h.add (h'.smul (-1))).mem_extensions hφ (p := p) (θ := θ - θ') (by simp [hD])
    fun a ↦ by
      simp [hθ, hθ']
      ring
  rw [← sub_eq_zero, ← map_sub]
  exact hl this

/-- Vertical derivations over a chart, on the overlap, come from the family. -/
theorem exists_mem_extensions [Algebra.FiniteType k H] {A A' : Type u} [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] (hφ : Function.Surjective φ) {P : AffineTorsor k H (R ⊗[k] A)}
    {P' : AffineTorsor k H (R' ⊗[k] A)} {Q : AffineTorsor k H (R ⊗[k] A')}
    {Q' : AffineTorsor k H (R' ⊗[k] A')} {χ : R ⊗[k] A →ₐ[k] R ⊗[k] A'}
    {χ' : R' ⊗[k] A →ₐ[k] R' ⊗[k] A'} {i : AffineTorsor.Hom χ P Q} {i' : AffineTorsor.Hom χ' P' Q'}
    (f : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A)) P P')
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A')) Q Q')
    (h : ∀ a, g.toAlgHom (i.toAlgHom a) = i'.toAlgHom (f.toAlgHom a)) {x : Module.End k Q'}
    (hx : x ∈ extensions i') : ∃ w ∈ extensions i, ∀ a, x (g.toAlgHom a) = g.toAlgHom (w a) := by
  obtain ⟨hx, y, hy, hr⟩ := hx
  obtain ⟨d, hd, hs⟩ := exists_verticalDerivation_lift hφ f hy
  obtain ⟨w, hw, ht⟩ := IsTorsorDerivation.exists_extend (d := 0) (d' := 0)
    (i := AffineTorsor.Hom.id P) (i' := AffineTorsor.Hom.id Q)
    (fun _ ↦ rfl) (fun _ ↦ rfl) i (fun _ ↦ by simp) hd
  refine ⟨w, ⟨hw, d, hd, ht⟩, fun a ↦ ?_⟩
  have h₁ : IsTorsorDerivation (AffineTorsor.Hom.id Q') 0 x := hx
  have h₂ := h₁.precomp (g := g) (e := g) fun _ ↦ rfl
  have h₃ := hw.postcomp (g' := g) (e := g) fun _ ↦ rfl
  refine LinearMap.congr_fun (IsTorsorDerivation.ext_of_apply i (by simpa using h₂)
    (by simpa using h₃) fun a ↦ ?_) a
  change x (g.toAlgHom (i.toAlgHom a)) = g.toAlgHom (w (i.toAlgHom a))
  rw [h, hr, ht, h, hs]

/-- Vertical derivations over the charts are lifts of the derivation zero of the parameters. -/
theorem extendChartLifts_zero {e₀ e₁ : Module.End k T.P} (h₀ : e₀ ∈ extensions T.ι₀)
    (h₁ : e₁ ∈ extensions T.ι₁) : ExtendChartLifts T 0 e₀ e₁ := by
  obtain ⟨h₀, d₀, hd₀, hr₀⟩ := h₀
  obtain ⟨h₁, d₁, hd₁, hr₁⟩ := h₁
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      ((0 : Derivation k R R) : R →ₗ[k] R).rTensor A = 0 := by
    rw [Derivation.coe_zero_linearMap, LinearMap.rTensor_zero]
  refine ⟨?_, ?_, ⟨d₀, ?_, hr₀⟩, d₁, ?_, hr₁⟩
  · rw [hc]; exact ⟨h₀.leibniz, h₀.isEquivariant, h₀.apply_algebraMap⟩
  · rw [hc]; exact ⟨h₁.leibniz, h₁.isEquivariant, h₁.apply_algebraMap⟩
  · rw [hc]; exact ⟨hd₀.leibniz, hd₀.isEquivariant, hd₀.apply_algebraMap⟩
  · rw [hc]; exact ⟨hd₁.leibniz, hd₁.isEquivariant, hd₁.apply_algebraMap⟩

/-- Differences of vertical derivations over the charts of the bundle at a point come from the
family, without moving the parameters. -/
theorem exists_extendChartLifts_zero [Algebra.FiniteType k H] (hφ : Function.Surjective φ)
    (p : TwoChartTorsor.Hom φ T T') {θ : Module.End k T'.P}
    (hθ : θ ∈ extensions T'.ι₀ ⊔ extensions T'.ι₁) :
    ∃ e₀ e₁, ExtendChartLifts T 0 e₀ e₁ ∧ ∀ a, θ (p.map a) = p.map (e₀ a - e₁ a) := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := Submodule.mem_sup.1 hθ
  obtain ⟨w₀, hw₀, hs₀⟩ := exists_mem_extensions hφ p.hom₀ p.homOverlap p.map_ι₀ h₀
  obtain ⟨w₁, hw₁, hs₁⟩ := exists_mem_extensions hφ p.hom₁ p.homOverlap p.map_ι₁ h₁
  exact ⟨w₀, -w₁, extendChartLifts_zero hw₀ (neg_mem hw₁), fun a ↦
    (congrArg₂ (· + ·) (hs₀ a) (hs₁ a)).trans (by simp; rfl)⟩

/-- **Linear forms on the classes** of a family at a point of the parameters are forms on the
derivations of the parameters. -/
theorem exists_classForm [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {z : R →ₐ[k] k} {T₀ : TwoChartTorsor H C k} (p : TwoChartTorsor.Hom z T T₀)
    {l : Module.Dual k (Module.End k T₀.P)}
    (hl : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker l) :
    ∃ l' : Derivation k R R →ₗ[k] k, (∀ f D, l' (f • D) = z f * l' D) ∧
      ∀ D e₀ e₁ θ, ExtendChartLifts T D e₀ e₁ → (∀ a, θ (p.map a) = p.map (e₀ a - e₁ a)) →
        l' D = l θ := by
  have hz : Function.Surjective z := fun a ↦ ⟨algebraMap k R a, z.commutes a⟩
  choose e₀ e₁ h using exists_extendChartLifts hμ T
  choose θ hθ hp using fun D ↦ (h D).exists_class hz p
  have hf (f : R) (D : Derivation k R R) : l (θ (f • D)) = z f * l (θ D) := by
    rw [← smul_eq_mul, ← map_smul]
    refine (h _).apply_eq hz hl ((h D).smul f) (fun _ ↦ rfl) (hp _) fun a ↦ ?_
    rw [LinearMap.smul_apply, hp, LinearMap.smul_apply, LinearMap.smul_apply, ← smul_sub,
      smul_eq_mul, map_mul, Algebra.smul_def]
    exact congrArg (· * _) ((paramHom_algebraMap T₀.P (z f)).symm.trans
      (p.homOverlap.apply_paramHom f).symm)
  refine ⟨⟨⟨fun D ↦ l (θ D), fun D D' ↦ ?_⟩, fun c D ↦ ?_⟩, hf, fun D e₀' e₁' θ' h' hθ' ↦ ?_⟩
  · rw [← map_add]
    refine (h _).apply_eq hz hl ((h D).add (h D')) (fun _ ↦ rfl) (hp _) fun a ↦ ?_
    rw [LinearMap.add_apply, hp, hp, ← map_add, LinearMap.add_apply, LinearMap.add_apply,
      add_sub_add_comm]
  · refine .trans ?_ ((hf (algebraMap k R c) D).trans (congrArg (· * _) (z.commutes c)))
    exact (h _).apply_eq hz hl (h _) (fun r ↦ by simp [Algebra.smul_def]) (hp _) (hp _)
  · exact (h D).apply_eq hz hl h' (fun _ ↦ rfl) (hp D) hθ'

end SatakeTheory.CoarseFunctor
