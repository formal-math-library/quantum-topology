/-
Path transports glue along a seam with a collapse.
-/
import Canon.Lemmas.Bordism.GluingTransport

/-!
# Path transports glue along a seam with a collapse

Let two closed parts cover a space, and let a homotopy of the identity keep each part and push open neighbourhoods of the parts into them.  Then two path transports on the
parts that agree on the paths in the intersection come from exactly one on the space.  The
neighbourhoods glue by the theorem of Seifert and van Kampen, and a gauge transformation by the
transports of the tracks puts the restrictions back.

## Main results

* `PathTransport.existsUnique_of_collapse`
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

universe u v

namespace PathTransport

variable {X A B : Type u} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {G : Type v} [Group G]

/-- A homotopy of the identity that keeps the range of an embedding, read on its domain. -/
theorem exists_lift_homotopy {e : C(A, X)} (he : IsEmbedding e) {E : C(X, X)}
    (K : (ContinuousMap.id X).Homotopy E) (hK : ∀ τ a, K (τ, e a) ∈ range e) :
    ∃ (c : C(A, A)) (F : (ContinuousMap.id A).Homotopy c),
      (∀ a, e (c a) = E (e a)) ∧ ∀ τ a, e (F (τ, a)) = K (τ, e a) := by
  let g : C(I × A, X) := K.toContinuousMap.comp ⟨fun p => (p.1, e p.2), by fun_prop⟩
  have hg : ∀ p, g p ∈ range e := fun p => hK p.1 p.2
  let G' : C(I × A, A) := g.liftOfEmbedding he hg
  have hG : ∀ p, e (G' p) = K (p.1, e p.2) := fun p =>
    ContinuousMap.apply_liftOfEmbedding he g hg p
  refine ⟨G'.comp ⟨fun a => ((1 : I), a), by fun_prop⟩,
    { toFun := G'
      continuous_toFun := G'.continuous
      map_zero_left := fun a => he.injective ?_
      map_one_left := fun _ => rfl }, fun a => ?_, fun τ a => hG (τ, a)⟩
  · rw [hG, K.apply_zero]
    rfl
  · show e (G' (1, a)) = _
    rw [hG, K.apply_one]

variable {e₁ : C(A, X)} {e₂ : C(B, X)}

/-- **Path transports glue along a seam with a collapse.** -/
theorem existsUnique_of_collapse (h₁ : IsEmbedding e₁) (h₂ : IsEmbedding e₂)
    (hcover : range e₁ ∪ range e₂ = univ) {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V)
    (hU₁ : range e₁ ⊆ U) (hV₂ : range e₂ ⊆ V) {E : C(X, X)}
    (K : (ContinuousMap.id X).Homotopy E) (hK₁ : ∀ τ a, K (τ, e₁ a) ∈ range e₁)
    (hK₂ : ∀ τ b, K (τ, e₂ b) ∈ range e₂)
    (hU : ∀ x ∈ U, E x ∈ range e₁) (hV : ∀ x ∈ V, E x ∈ range e₂)
    (ρ₁ : PathTransport A G) (ρ₂ : PathTransport B G)
    (hρ : ∀ {a a' : A} {b b' : B} (p : Path a a') (q : Path b b'),
      (∀ t, e₁ (p t) = e₂ (q t)) → ρ₁.toFun p = ρ₂.toFun q) :
    ∃! ρ : PathTransport X G, ρ.comap e₁ = ρ₁ ∧ ρ.comap e₂ = ρ₂ := by
  classical
  obtain ⟨c₁, F₁, hc₁, hF₁⟩ := exists_lift_homotopy h₁ K hK₁
  obtain ⟨c₂, F₂, hc₂, hF₂⟩ := exists_lift_homotopy h₂ K hK₂
  let eU : C(U, A) := (E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding h₁
    fun x => hU x.1 x.2
  let eV : C(V, B) := (E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding h₂
    fun x => hV x.1 x.2
  have heU : ∀ x : U, e₁ (eU x) = E x := fun x => ContinuousMap.apply_liftOfEmbedding h₁ _ _ x
  have heV : ∀ x : V, e₂ (eV x) = E x := fun x => ContinuousMap.apply_liftOfEmbedding h₂ _ _ x
  have hUV : U ∪ V = univ :=
    univ_subset_iff.1 (hcover ▸ union_subset_union hU₁ hV₂)
  have hσ : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U) (hp' : ∀ t, p t ∈ V),
      (ρ₁.comap eU).toFun (p.subtypeMk hp) = (ρ₂.comap eV).toFun (p.subtypeMk hp') :=
    fun p hp hp' => hρ ((p.subtypeMk hp).map eU.continuous) ((p.subtypeMk hp').map eV.continuous)
      fun t => (heU ((p.subtypeMk hp) t)).trans (heV ((p.subtypeMk hp') t)).symm
  obtain ⟨Ψ, ⟨hΨU, hΨV⟩, hΨuniq⟩ :=
    existsUnique_of_isOpen_union hUo hVo hUV (ρ₁.comap eU) (ρ₂.comap eV) hσ
  -- the gauge function of the tracks
  let k : X → G := fun x =>
    if hx : x ∈ range e₁ then ρ₁.toFun (F₁.evalAt hx.choose)
    else if hx' : x ∈ range e₂ then ρ₂.toFun (F₂.evalAt hx'.choose) else 1
  have hkl : ∀ a, k (e₁ a) = ρ₁.toFun (F₁.evalAt a) := fun a => by
    have hx : e₁ a ∈ range e₁ := ⟨a, rfl⟩
    simp only [k, dif_pos hx]
    rw [h₁.injective hx.choose_spec]
  have hkr : ∀ b, k (e₂ b) = ρ₂.toFun (F₂.evalAt b) := fun b => by
    by_cases hx : e₂ b ∈ range e₁
    · obtain ⟨a, ha⟩ := hx
      rw [← ha, hkl]
      exact hρ _ _ fun s => (hF₁ s a).trans (ha ▸ (hF₂ s b).symm)
    · have hx' : e₂ b ∈ range e₂ := ⟨b, rfl⟩
      simp only [k, dif_neg hx, dif_pos hx']
      rw [h₂.injective hx'.choose_spec]
  -- the restrictions of the glued transport
  have hΨ₁ : ∀ {a a' : A} (γ : Path a a'),
      Ψ.toFun (γ.map e₁.continuous) = (k (e₁ a))⁻¹ * ρ₁.toFun γ * k (e₁ a') := by
    intro a a' γ
    have hm : ∀ t, (γ.map e₁.continuous) t ∈ U := fun t => hU₁ ⟨_, rfl⟩
    have e1 : Ψ.toFun (γ.map e₁.continuous) =
        (ρ₁.comap eU).toFun ((γ.map e₁.continuous).subtypeMk hm) := by
      rw [← hΨU]
      exact Ψ.toFun_congr _ _ fun _ => rfl
    have e2 : (ρ₁.comap eU).toFun ((γ.map e₁.continuous).subtypeMk hm) =
        (ρ₁.comap c₁).toFun γ :=
      ρ₁.toFun_congr _ _ fun t => h₁.injective ((heU _).trans (hc₁ _).symm)
    rw [e1, e2, ρ₁.comap_eq_gauge_of_homotopy F₁, hkl, hkl]
    rfl
  have hΨ₂ : ∀ {b b' : B} (γ : Path b b'),
      Ψ.toFun (γ.map e₂.continuous) = (k (e₂ b))⁻¹ * ρ₂.toFun γ * k (e₂ b') := by
    intro b b' γ
    have hm : ∀ t, (γ.map e₂.continuous) t ∈ V := fun t => hV₂ ⟨_, rfl⟩
    have e1 : Ψ.toFun (γ.map e₂.continuous) =
        (ρ₂.comap eV).toFun ((γ.map e₂.continuous).subtypeMk hm) := by
      rw [← hΨV]
      exact Ψ.toFun_congr _ _ fun _ => rfl
    have e2 : (ρ₂.comap eV).toFun ((γ.map e₂.continuous).subtypeMk hm) =
        (ρ₂.comap c₂).toFun γ :=
      ρ₂.toFun_congr _ _ fun t => h₂.injective ((heV _).trans (hc₂ _).symm)
    rw [e1, e2, ρ₂.comap_eq_gauge_of_homotopy F₂, hkr, hkr]
    rfl
  refine ⟨Ψ.gauge fun x => (k x)⁻¹, ⟨?_, ?_⟩, fun ρ hr => ?_⟩
  · refine ext' fun {a a'} γ => ?_
    show ((k (e₁ a))⁻¹)⁻¹ * Ψ.toFun (γ.map e₁.continuous) * (k (e₁ a'))⁻¹ = ρ₁.toFun γ
    rw [hΨ₁]
    group
  · refine ext' fun {b b'} γ => ?_
    show ((k (e₂ b))⁻¹)⁻¹ * Ψ.toFun (γ.map e₂.continuous) * (k (e₂ b'))⁻¹ = ρ₂.toFun γ
    rw [hΨ₂]
    group
  · have hE : ρ.comap E = Ψ := by
      refine hΨuniq _ ⟨?_, ?_⟩
      · refine ext' fun γ => ?_
        rw [← hr.1]
        exact ρ.toFun_congr _ _ fun t => (heU _).symm
      · refine ext' fun γ => ?_
        rw [← hr.2]
        exact ρ.toFun_congr _ _ fun t => (heV _).symm
    have hκ : (fun x => ρ.toFun (K.evalAt x)) = k := by
      funext x
      rcases (hcover.symm ▸ mem_univ x : x ∈ range e₁ ∪ range e₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [hkl, ← hr.1]
        exact ρ.toFun_congr _ _ fun t => (hF₁ t a).symm
      · rw [hkr, ← hr.2]
        exact ρ.toFun_congr _ _ fun t => (hF₂ t b).symm
    rw [← hE, ρ.comap_eq_gauge_of_homotopy K, hκ, gauge_gauge]
    simp only [mul_inv_cancel]
    rw [gauge_one]
    rfl

end PathTransport

end
