/-
A family of curves with a map of parameters, and the classes of its isomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FiniteAutomorphisms

/-!
# The data of a chart

A chart at `C` is built from a family `D` of curves near `C` with maps `h` of `C` into them, a set
`E` of test points, a change of parameters `Λ` and hyperplanes outside which the curves are
smooth: `IsSliceData` lists what is used of them.  From it `C` has finitely many automorphisms
and an isomorphism between curves of the family near `C` has a class, which finitely many test
points decide.

## Main definitions

* `Carries`, `IsSliceData`.

## Main results

* `IsSliceData.finite_automorphisms`, `IsSliceData.exists_classes`.
-/

open Set Filter Topology Function Metric
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n d m r : ℕ} {κ : Type}

/-- The isomorphism `e`, read by the maps `h`, sends `x` into `V`. -/
def Carries {C : StableNodalCurve g n} {D : (Fin m → ℂ) → StableNodalCurve g n}
    (h : ∀ w, C.carrier → (D w).carrier) {a b : Fin m → ℂ}
    (e : RiemannSurface.Biholomorph (D a).carrier (D b).carrier) (x : C.carrier)
    (V : Set C.carrier) : Prop :=
  e.toEquiv (h a x) ∈ h b '' V

/-- What a chart at `C` of dimension `d` uses of a family `D` over an open set `U` of `ℂ^m`, of
the maps `h` of `C` into its curves, the test points `E`, the change of parameters `Λ` and the
hyperplanes `l i = 0`. -/
structure IsSliceData (d : ℕ) (C : StableNodalCurve g n)
    (D : (Fin m → ℂ) → StableNodalCurve g n) (h : ∀ w, C.carrier → (D w).carrier)
    (E : Set C.carrier) (Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ)
    (l : κ → (Fin m → ℂ) →L[ℂ] ℂ) (U : Set (Fin m → ℂ)) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  /-- The curve at `0` is `C`, by `h 0`. -/
  base : ∃ e : RiemannSurface.Biholomorph C.carrier (D 0).carrier,
    IsNodalIso C (D 0) e ∧ ∀ x, h 0 x = e.toEquiv x
  continuousOn : ContinuousOn (fun w => StableNodalCurve.Moduli.mk (D w)) U
  nhds : ∀ V ∈ 𝓝 (0 : Fin m → ℂ),
    (fun w => StableNodalCurve.Moduli.mk (D w)) '' V ∈ 𝓝 (StableNodalCurve.Moduli.mk (D 0))
  injOn : ∀ K, IsCompact K → Disjoint K (C.branchSet ∪ range C.mark) →
    ∀ᶠ w in 𝓝 (0 : Fin m → ℂ), InjOn (h w) K
  /-- Isomorphisms between curves tending to `C` have limits along subsequences. -/
  limit : ∀ (p p' : ℕ → Fin m → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
      (D (p' k)).carrier), Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
    (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C,
      TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) ⇑γ
  isOpen_test : IsOpen E
  test_subset : Disjoint E (C.branchSet ∪ range C.mark)
  separate : ∀ γ ∈ automorphisms C, ∀ δ ∈ automorphisms C, γ ≠ δ →
    ∃ x ∈ E, γ x ∈ E ∧ γ x ≠ δ x
  differentiable : ∃ W : Set ((Fin m → ℂ) × (Fin r → ℂ)), IsOpen W ∧ 0 ∈ W ∧
    DifferentiableOn ℂ Λ W
  apply_zero : ∀ᶠ w in 𝓝 (0 : Fin m → ℂ), Λ (w, 0) = w
  injective_deriv : ∀ v, fderiv ℂ Λ 0 (0, v) = 0 → v = 0
  finrank : d + r = m
  /-- The curve at a changed parameter is that at the parameter, near the identity. -/
  retract : ∀ T : Finset (C.carrier × Set C.carrier), (∀ t ∈ T, t.1 ∈ E ∧ t.2 ∈ 𝓝 t.1) →
    ∀ᶠ q in 𝓝 (0 : (Fin m → ℂ) × (Fin r → ℂ)), ∃ e, IsNodalIso (D (Λ q)) (D q.1) e ∧
      ∀ t ∈ T, Carries h e t.1 t.2
  /-- Isomorphisms tending to the identity change the parameters by `Λ`. -/
  rigid : ∀ (p p' : ℕ → Fin m → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
      (D (p' k)).carrier), Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
    (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) →
    TendsToIso atTop h (p := p) (p' := p') (fun k => ⇑(e k).toEquiv) id →
    ∃ v : ℕ → Fin r → ℂ, Tendsto v atTop (𝓝 0) ∧ ∀ᶠ k in atTop, Λ (p k, v k) = p' k ∧
      (v k = 0 → p k = p' k → ∀ x, HEq ((e k).toEquiv x) x)
  /-- Every automorphism is near isomorphisms between nearby curves. -/
  exists_iso : ∀ γ ∈ automorphisms C, ∀ T : Finset (C.carrier × Set C.carrier),
    (∀ t ∈ T, t.1 ∈ E ∧ t.2 ∈ 𝓝 (γ t.1)) → ∀ V ∈ 𝓝 (0 : Fin m → ℂ),
      ∀ᶠ w in 𝓝 0, ∃ w' ∈ V, ∃ e, IsNodalIso (D w) (D w') e ∧ ∀ t ∈ T, Carries h e t.1 t.2
  /-- Isomorphisms between converging curves have limits, read at the test points. -/
  closed : ∀ (a b : Fin m → ℂ) (p p' : ℕ → Fin m → ℂ) (e : ∀ k,
      RiemannSurface.Biholomorph (D (p k)).carrier (D (p' k)).carrier), a ∈ U → b ∈ U →
    Tendsto p atTop (𝓝 a) → Tendsto p' atTop (𝓝 b) →
    (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) →
    ∃ ε, IsNodalIso (D a) (D b) ε ∧ ∀ x ∈ E, ∀ K, IsCompact K → K ⊆ E →
      (∀ k, Carries h (e k) x K) → Carries h ε x K
  nonzero : ∀ i, l i ≠ 0
  /-- At `C` every hyperplane is preserved to first order. -/
  deriv_eq_zero : ∀ i v, l i (fderiv ℂ Λ 0 (0, v)) = 0
  /-- Off the hyperplanes an isomorphism extends holomorphically to nearby curves. -/
  extend : ∀ a ∈ U, (∀ i, l i a ≠ 0) → ∀ b ∈ U, ∀ e, IsNodalIso (D a) (D b) e →
    ∃ ψ : (Fin m → ℂ) → Fin m → ℂ, (∃ W ∈ 𝓝 a, DifferentiableOn ℂ ψ W) ∧ ψ a = b ∧
      ∀ T : Finset (C.carrier × Set C.carrier), (∀ t ∈ T, t.1 ∈ E ∧ IsOpen t.2 ∧ t.2 ⊆ E ∧
        Carries h e t.1 t.2) →
        ∀ᶠ w in 𝓝 a, ∃ e', IsNodalIso (D w) (D (ψ w)) e' ∧ ∀ t ∈ T, Carries h e' t.1 t.2
  /-- Off the hyperplanes the curves form ball families. -/
  ballFamily : ∀ φ : (Fin d → ℂ) → Fin m → ℂ, DifferentiableOn ℂ φ (ball 0 1) →
    (∀ b ∈ ball (0 : Fin d → ℂ) 1, φ b ∈ U ∧ ∀ i, l i (φ b) ≠ 0) →
    StableNodalCurve.IsBallFamily d fun b => D (φ b)
  /-- Ball families lift through every curve of the family isomorphic to their centre. -/
  lift : ∀ B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n, StableNodalCurve.IsBallFamily d B →
    ∀ a ∈ U, Isomorphic (D a) (B ⟨0, mem_ball_self one_pos⟩) →
      ∃ ρ > (0 : ℝ), ∃ ψ : (Fin d → ℂ) → Fin m → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧ ψ 0 = a ∧
        ∀ b (hb : b ∈ ball (0 : Fin d → ℂ) 1), b ∈ ball (0 : Fin d → ℂ) ρ →
          StableNodalCurve.Moduli.mk (D (ψ b)) = StableNodalCurve.Moduli.mk (B ⟨b, hb⟩)

namespace IsSliceData

variable {C : StableNodalCurve g n} {D : (Fin m → ℂ) → StableNodalCurve g n}
  {h : ∀ w, C.carrier → (D w).carrier} {E : Set C.carrier}
  {Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ} {l : κ → (Fin m → ℂ) →L[ℂ] ℂ}
  {U : Set (Fin m → ℂ)}

/-- `C` has finitely many automorphisms. -/
theorem finite_automorphisms (H : IsSliceData d C D h E Λ l U) :
    Finite (automorphisms C) :=
  finite_automorphisms_of_family H.base H.limit H.differentiable H.apply_zero H.injective_deriv
    H.finrank H.rigid

/-- **Classes and their tests.**  Isomorphisms near `C` have classes, multiplicatively; for every
automorphism finitely many test points, each with two compact neighbourhoods `K ⊂ K'` of its
image, decide the class: one of the class sends them into the `K`, and one sending them into the
`K'` has the class. -/
theorem exists_classes (H : IsSliceData d C D h E Λ l U) :
    ∃ (cls : ∀ a b, RiemannSurface.Biholomorph (D a).carrier (D b).carrier → automorphisms C)
      (T : automorphisms C → Finset (C.carrier × Set C.carrier × Set C.carrier))
      (W : Set (Fin m → ℂ)), IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧
      (∀ γ, ∀ t ∈ T γ, t.1 ∈ E ∧ t.2.1 ∈ 𝓝 ((γ : Equiv.Perm C.carrier) t.1) ∧
        IsCompact t.2.1 ∧ t.2.1 ⊆ interior t.2.2 ∧ t.2.2 ⊆ E) ∧
      (∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ e e', IsNodalIso (D a) (D b) e → IsNodalIso (D b) (D c) e' →
        cls a c (biholTrans e e') = cls b c e' * cls a b e) ∧
      (∀ a ∈ W, ∀ b ∈ W, ∀ e, IsNodalIso (D a) (D b) e →
        (∀ t ∈ T (cls a b e), Carries h e t.1 t.2.1) ∧
        ∀ γ, (∀ t ∈ T γ, Carries h e t.1 t.2.2) → cls a b e = γ) ∧
      ∀ (p p' : ℕ → Fin m → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
          (D (p' k)).carrier), Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
        (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) → (∀ k, cls _ _ (e k) = 1) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) id := by
  classical
  have := H.finite_automorphisms
  have := C.compactSpace
  cases nonempty_fintype (automorphisms C)
  obtain ⟨cls, hlimcls, ⟨W₀, hW₀, hmul⟩, hone⟩ := exists_isoClass H.injOn H.limit
  -- isomorphisms of a class are near it, uniformly
  have hnear : ∀ (γ : automorphisms C) (x : C.carrier), x ∉ C.branchSet ∪ range C.mark →
      ∀ V ∈ 𝓝 ((γ : Equiv.Perm C.carrier) x), ∀ᶠ q : (Fin m → ℂ) × (Fin m → ℂ) in 𝓝 (0, 0),
        ∀ e, IsNodalIso (D q.1) (D q.2) e → cls q.1 q.2 e = γ → Carries h e x V := by
    intro γ x hx V hV
    by_contra hne
    simp only [not_eventually, not_forall] at hne
    obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently hne
    choose e he hc hbad using hbad
    obtain ⟨φ, hφ, δ, hδ, hl⟩ := H.limit (fun k => (q k).1) (fun k => (q k).2) e
      (continuous_fst.tendsto' _ _ rfl |>.comp hq) (continuous_snd.tendsto' _ _ rfl |>.comp hq) he
    have hδγ : γ = ⟨δ, hδ⟩ := by
      obtain ⟨k, hk⟩ := (hlimcls atTop _ _ (fun k => e (φ k)) ⟨δ, hδ⟩
        ((continuous_snd.tendsto' _ _ rfl |>.comp hq).comp hφ.tendsto_atTop) hl).exists
      exact (hc _).symm.trans hk
    subst hδγ
    obtain ⟨N, hN, hev⟩ := hl x hx V hV
    obtain ⟨k, hk⟩ := hev.exists
    exact hbad _ (hk (mem_of_mem_nhds hN))
  -- tests
  have : Nonempty C.carrier := C.connected.toNonempty.elim fun z => ⟨z.out⟩
  have hsep : ∀ γ δ : automorphisms C, ∃ (x : C.carrier) (K K' K₂ : Set C.carrier),
      γ ≠ δ → (x ∈ E ∧ K ∈ 𝓝 ((γ : Equiv.Perm C.carrier) x) ∧ IsCompact K ∧ K ⊆ interior K' ∧
        K' ⊆ E ∧ K₂ ∈ 𝓝 ((δ : Equiv.Perm C.carrier) x) ∧ Disjoint K' K₂ ∧ IsCompact (K' ∪ K₂) ∧
        Disjoint (K' ∪ K₂) (C.branchSet ∪ range C.mark)) := by
    intro γ δ
    by_cases hne : γ = δ
    · exact ⟨Classical.arbitrary _, ∅, ∅, ∅, fun h' => absurd hne h'⟩
    obtain ⟨x, hx, hγx, hne'⟩ := H.separate _ γ.2 _ δ.2 (Subtype.coe_injective.ne hne)
    have hxs : x ∉ C.branchSet ∪ range C.mark := disjoint_left.1 H.test_subset hx
    obtain ⟨A, B, hA, hB, hAB, hc, hs⟩ := exists_disjoint_compact_nhds
      (notMem_special_of_mem_automorphisms γ.2 hxs)
      (notMem_special_of_mem_automorphisms δ.2 hxs) hne'
    obtain ⟨K', hK', hK's, hK'c⟩ := local_compact_nhds
      (inter_mem hA (H.isOpen_test.mem_nhds hγx))
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (interior_mem_nhds.2 hK')
    obtain ⟨B', hB', hB's, hB'c⟩ := local_compact_nhds hB
    refine ⟨x, K, K', B', fun _ => ⟨hx, hK, hKc, hKs, fun y hy => (hK's hy).2, hB',
      hAB.mono (fun y hy => (hK's hy).1) hB's, hK'c.union hB'c, hs.mono_left ?_⟩⟩
    exact union_subset_union (fun y hy => (hK's hy).1) hB's
  choose x K K' K₂ hK using hsep
  obtain ⟨T, hT⟩ : ∃ T : automorphisms C → Finset (C.carrier × Set C.carrier × Set C.carrier),
      ∀ γ t, t ∈ T γ ↔ ∃ δ, γ ≠ δ ∧ t = (x γ δ, K γ δ, K' γ δ) :=
    ⟨fun γ => (Finset.univ.filter fun δ => γ ≠ δ).image fun δ => (x γ δ, K γ δ, K' γ δ),
      fun γ t => by simp [eq_comm]⟩
  have hxs : ∀ γ δ, γ ≠ δ → x γ δ ∉ C.branchSet ∪ range C.mark := fun γ δ hne =>
    disjoint_left.1 H.test_subset (hK γ δ hne).1
  have hgood : ∀ᶠ q : (Fin m → ℂ) × (Fin m → ℂ) in 𝓝 (0, 0), ∀ γ δ : automorphisms C, γ ≠ δ →
      InjOn (h q.2) (K' γ δ ∪ K₂ γ δ) ∧
      (∀ e, IsNodalIso (D q.1) (D q.2) e → cls q.1 q.2 e = γ → Carries h e (x γ δ) (K γ δ)) ∧
      ∀ e, IsNodalIso (D q.1) (D q.2) e → cls q.1 q.2 e = δ → Carries h e (x γ δ) (K₂ γ δ) := by
    refine eventually_all.2 fun γ => eventually_all.2 fun δ => ?_
    by_cases hne : γ = δ
    · exact Eventually.of_forall fun _ h' => absurd hne h'
    obtain ⟨-, hK₀, -, -, -, hK₂, -, hc, hs⟩ := hK γ δ hne
    filter_upwards [(continuous_snd.tendsto' ((0 : Fin m → ℂ), (0 : Fin m → ℂ)) _ rfl).eventually
      (H.injOn _ hc hs), hnear γ _ (hxs γ δ hne) _ hK₀, hnear δ _ (hxs γ δ hne) _ hK₂]
      with q h₁ h₂ h₃ _
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hQ'⟩ := mem_nhds_prod_iff.1 hgood
  obtain ⟨W, hW, hWo, h0W⟩ := _root_.mem_nhds_iff.1
    (inter_mem hW₀ (inter_mem (H.isOpen.mem_nhds H.zero_mem) (inter_mem hQ₁ hQ₂)))
  refine ⟨cls, T, W, hWo, h0W, fun w hw => (hW hw).2.1, fun γ t ht => ?_,
    fun a ha b hb c hc => hmul a (hW ha).1 b (hW hb).1 c (hW hc).1, fun a ha b hb e he => ?_, hone⟩
  · obtain ⟨δ, hne, rfl⟩ := (hT γ t).1 ht
    obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := hK γ δ hne
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  have key := hQ' (mk_mem_prod (hW ha).2.2.1 (hW hb).2.2.2)
  refine ⟨fun t ht => ?_, fun γ hγ => ?_⟩
  · obtain ⟨δ, hne, rfl⟩ := (hT _ t).1 ht
    exact (key _ δ hne).2.1 e he rfl
  · by_contra hne
    obtain ⟨hinj, -, h₂⟩ := key γ _ (Ne.symm hne)
    obtain ⟨y₁, hy₁, e₁⟩ := hγ _ ((hT γ _).2 ⟨_, Ne.symm hne, rfl⟩)
    obtain ⟨y₂, hy₂, e₂⟩ := h₂ e he rfl
    exact disjoint_left.1 (hK γ _ (Ne.symm hne)).2.2.2.2.2.2.1 hy₁
      (hinj (Or.inl hy₁) (Or.inr hy₂) (e₁.trans e₂.symm) ▸ hy₂)

end IsSliceData

end StableMappingClass.Moduli
