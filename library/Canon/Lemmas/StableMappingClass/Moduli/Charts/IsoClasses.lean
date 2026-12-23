/-
The automorphism that an isomorphism of curves near a stable curve is near.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation

/-!
# Classes of isomorphisms near a stable curve

A family of stable curves near `C` comes with maps of the normalisation of `C` into theirs.
Isomorphisms between the curves **tend to** an automorphism of `C` along a filter when, read by
these maps, they converge to it off the special points.  If isomorphisms between curves tending to
`C` always do so along a subsequence, and are eventually the identity when they tend to it, then
`C` has finitely many automorphisms and every isomorphism between curves near `C` has the class
of the automorphism it is near, multiplicatively.

## Main definitions

* `TendsToIso`.

## Main results

* `TendsToIso.comp`, `finite_automorphisms_of_rigid`, `exists_isoClass`.
-/

open Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {P : Type*} {α : Type*} {C : StableNodalCurve g n} {D : P → StableNodalCurve g n}
  {h : ∀ p, C.carrier → (D p).carrier}

/-- The maps `e a`, read by the maps `h`, tend to `γ` off the special points of `C`. -/
def TendsToIso (l : Filter α) (h : ∀ p, C.carrier → (D p).carrier) {p p' : α → P}
    (e : ∀ a, (D (p a)).carrier → (D (p' a)).carrier) (γ : C.carrier → C.carrier) : Prop :=
  ∀ x ∉ C.branchSet ∪ range C.mark, ∀ V ∈ 𝓝 (γ x), ∃ N ∈ 𝓝 x,
    ∀ᶠ a in l, MapsTo (fun y => e a (h (p a) y)) N (h (p' a) '' V)

/-- An automorphism keeps the special points. -/
theorem notMem_special_of_mem_automorphisms {γ : Equiv.Perm C.carrier}
    (hγ : γ ∈ automorphisms C) {x : C.carrier} (hx : x ∉ C.branchSet ∪ range C.mark) :
    γ x ∉ C.branchSet ∪ range C.mark := by
  obtain ⟨e, he, rfl⟩ := mem_automorphisms.1 hγ
  rintro (h | ⟨i, hi⟩)
  · exact hx (Or.inl (he.mem_branchSet_iff.1 h))
  · exact hx (Or.inr ⟨i, e.toEquiv.injective ((he.2 i).symm.trans hi)⟩)

/-- Limits compose. -/
theorem TendsToIso.comp {l : Filter α} {p p' p'' : α → P}
    {e : ∀ a, (D (p a)).carrier → (D (p' a)).carrier}
    {e' : ∀ a, (D (p' a)).carrier → (D (p'' a)).carrier} {γ δ : Equiv.Perm C.carrier}
    (hγ : γ ∈ automorphisms C) (he : TendsToIso l h e γ) (he' : TendsToIso l h e' δ) :
    TendsToIso l h (fun a => e' a ∘ e a) (δ * γ : Equiv.Perm C.carrier) := by
  intro x hx V hV
  obtain ⟨N', hN', hev'⟩ := he' (γ x) (notMem_special_of_mem_automorphisms hγ hx) V hV
  obtain ⟨N, hN, hev⟩ := he x hx N' hN'
  refine ⟨N, hN, ?_⟩
  filter_upwards [hev, hev'] with a ha ha' y hy
  obtain ⟨y', hy', hyy⟩ := ha hy
  have h' : h (p' a) y' = e a (h (p a) y) := hyy
  show e' a (e a (h (p a) y)) ∈ _
  rw [← h']
  exact ha' hy'

/-- Reindexing keeps a limit. -/
theorem TendsToIso.comp_tendsto {β : Type*} {l : Filter α} {l' : Filter β} {p p' : α → P}
    {e : ∀ a, (D (p a)).carrier → (D (p' a)).carrier} {γ : C.carrier → C.carrier}
    (he : TendsToIso l h e γ) {φ : β → α} (hφ : Tendsto φ l' l) :
    TendsToIso l' h (p := p ∘ φ) (p' := p' ∘ φ) (fun b => e (φ b)) γ := fun x hx V hV =>
  (he x hx V hV).imp fun _ ⟨hN, hev⟩ => ⟨hN, hφ.eventually hev⟩

variable [TopologicalSpace P] {p₀ : P}

/-- A point off the special points has disjoint compact neighbourhoods free of them from another. -/
theorem exists_disjoint_compact_nhds {y z : C.carrier} (hy : y ∉ C.branchSet ∪ range C.mark)
    (hz : z ∉ C.branchSet ∪ range C.mark) (hne : y ≠ z) :
    ∃ K₁ K₂ : Set C.carrier, K₁ ∈ 𝓝 y ∧ K₂ ∈ 𝓝 z ∧ Disjoint K₁ K₂ ∧ IsCompact (K₁ ∪ K₂) ∧
      Disjoint (K₁ ∪ K₂) (C.branchSet ∪ range C.mark) := by
  have := C.compactSpace
  set B := C.branchSet ∪ range C.mark
  have hB : IsClosed B := ((finite_branchSet C).union (finite_range _)).isClosed
  obtain ⟨U, V, hU, hV, hyU, hzV, hUV⟩ := t2_separation hne
  obtain ⟨K₁, hK₁, hK₁s, hK₁c⟩ := local_compact_nhds ((hU.sdiff hB).mem_nhds ⟨hyU, hy⟩)
  obtain ⟨K₂, hK₂, hK₂s, hK₂c⟩ := local_compact_nhds ((hV.sdiff hB).mem_nhds ⟨hzV, hz⟩)
  refine ⟨K₁, K₂, hK₁, hK₂, hUV.mono (hK₁s.trans sdiff_subset) (hK₂s.trans sdiff_subset),
    hK₁c.union hK₂c, disjoint_left.2 ?_⟩
  rintro w (hw | hw) hwB
  exacts [(hK₁s hw).2 hwB, (hK₂s hw).2 hwB]

/-- Two automorphisms that agree off the special points are equal. -/
theorem automorphisms_ext {γ δ : Equiv.Perm C.carrier} (hγ : γ ∈ automorphisms C)
    (hδ : δ ∈ automorphisms C) (h' : ∀ x ∉ C.branchSet ∪ range C.mark, γ x = δ x) : γ = δ := by
  obtain ⟨e, -, rfl⟩ := mem_automorphisms.1 hγ
  obtain ⟨e', -, rfl⟩ := mem_automorphisms.1 hδ
  have hdense : Dense ((C.branchSet ∪ range C.mark)ᶜ) := by
    have : ∀ x : C.carrier, (𝓝[≠] x).NeBot := fun x => by
      have ht : Tendsto (chartAt ℂ x).symm (𝓝[≠] (chartAt ℂ x x)) (𝓝[≠] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ x).tendsto_symm
          (mem_chart_source ℂ x)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with w hw hwt heq
        exact hw (((chartAt ℂ x).right_inv hwt).symm.trans
          (congrArg (chartAt ℂ x) (show (chartAt ℂ x).symm w = x from heq)))
      exact ht.neBot
    rw [compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite ((finite_branchSet C).union (finite_range _))
  exact Equiv.ext fun x => congrFun (Continuous.ext_on hdense
    e.mdifferentiable_toFun.continuous e'.mdifferentiable_toFun.continuous h') x

/-- **A rigid curve has finitely many automorphisms**, when sequences of automorphisms have
convergent subsequences and those tending to the identity are eventually trivial. -/
theorem finite_automorphisms_of_rigid
    (hcompact : ∀ γ : ℕ → automorphisms C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ : automorphisms C,
      ∀ x ∉ C.branchSet ∪ range C.mark, ∀ V ∈ 𝓝 ((δ : Equiv.Perm C.carrier) x),
        ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop, MapsTo (γ (φ k) : Equiv.Perm C.carrier) N V)
    (hdiscrete : ∀ γ : ℕ → automorphisms C, (∀ x ∉ C.branchSet ∪ range C.mark, ∀ V ∈ 𝓝 x,
      ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop, MapsTo (γ k : Equiv.Perm C.carrier) N V) →
        ∃ k₀, ∀ k ≥ k₀, γ k = 1) : Finite (automorphisms C) := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → automorphisms C, Injective γ :=
    ⟨_, (Infinite.natEmbedding (automorphisms C)).injective⟩
  obtain ⟨φ, hφ, δ, hδ⟩ := hcompact γ
  obtain ⟨k₀, hk₀⟩ := hdiscrete (fun k => δ⁻¹ * γ (φ k)) fun x hx V hV => by
    obtain ⟨e, -, he⟩ := mem_automorphisms.1 δ.2
    have hV' : (δ : Equiv.Perm C.carrier) '' V ∈ 𝓝 ((δ : Equiv.Perm C.carrier) x) := by
      rw [← he]
      exact ((biholHomeomorph e).isOpenMap.image_mem_nhds hV : _)
    obtain ⟨N, hN, hev⟩ := hδ x hx _ hV'
    refine ⟨N, hN, hev.mono fun k hk y hy => ?_⟩
    obtain ⟨v, hv, hvy⟩ := hk hy
    show ((δ : Equiv.Perm C.carrier))⁻¹ ((γ (φ k) : Equiv.Perm C.carrier) y) ∈ V
    rw [← hvy, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact hv
  have h₁ := inv_mul_eq_one.1 (hk₀ k₀ le_rfl)
  have h₂ := inv_mul_eq_one.1 (hk₀ (k₀ + 1) (Nat.le_succ _))
  exact absurd (hφ.injective (hγ (h₁.symm.trans h₂))) (Nat.succ_ne_self k₀).symm

/-- **Classes of isomorphisms.**  If isomorphisms between curves tending to `C` tend to
automorphisms along subsequences, the isomorphisms near `C` have classes: the class is eventually
the limit, and it is multiplicative near `C`. -/
theorem exists_isoClass [FirstCountableTopology P] [Finite (automorphisms C)]
    (hinj : ∀ K, IsCompact K → Disjoint K (C.branchSet ∪ range C.mark) →
      ∀ᶠ q in 𝓝 p₀, InjOn (h q) K)
    (hlim : ∀ (p p' : ℕ → P) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
        (D (p' k)).carrier), Tendsto p atTop (𝓝 p₀) → Tendsto p' atTop (𝓝 p₀) →
      (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C,
        TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) ⇑γ) :
    ∃ cls : ∀ q q', RiemannSurface.Biholomorph (D q).carrier (D q').carrier → automorphisms C,
      (∀ {β : Type} (l : Filter β) (p p' : β → P)
        (e : ∀ b, RiemannSurface.Biholomorph (D (p b)).carrier (D (p' b)).carrier)
        (γ : automorphisms C), Tendsto p' l (𝓝 p₀) →
        TendsToIso l h (fun b => ⇑(e b).toEquiv) ⇑(γ : Equiv.Perm C.carrier) →
          ∀ᶠ b in l, cls _ _ (e b) = γ) ∧
      (∃ U ∈ 𝓝 p₀, ∀ q ∈ U, ∀ q' ∈ U, ∀ q'' ∈ U, ∀ e e', IsNodalIso (D q) (D q') e →
        IsNodalIso (D q') (D q'') e' → cls q q'' (biholTrans e e') = cls q' q'' e' * cls q q' e) ∧
      ∀ (p p' : ℕ → P) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
          (D (p' k)).carrier), Tendsto p atTop (𝓝 p₀) → Tendsto p' atTop (𝓝 p₀) →
        (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) → (∀ k, cls _ _ (e k) = 1) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) id := by
  classical
  -- test points telling automorphisms apart, with disjoint targets
  have hsep : ∀ γ δ : automorphisms C, γ ≠ δ → ∃ x ∉ C.branchSet ∪ range C.mark,
      ∃ K₁ K₂ : Set C.carrier, K₁ ∈ 𝓝 ((γ : Equiv.Perm C.carrier) x) ∧
        K₂ ∈ 𝓝 ((δ : Equiv.Perm C.carrier) x) ∧ Disjoint K₁ K₂ ∧ IsCompact (K₁ ∪ K₂) ∧
        Disjoint (K₁ ∪ K₂) (C.branchSet ∪ range C.mark) := by
    intro γ δ hne
    obtain ⟨x, hx, hxne⟩ : ∃ x ∉ C.branchSet ∪ range C.mark,
        (γ : Equiv.Perm C.carrier) x ≠ (δ : Equiv.Perm C.carrier) x := by
      by_contra! hall
      exact hne (Subtype.ext (automorphisms_ext γ.2 δ.2 hall))
    exact ⟨x, hx, exists_disjoint_compact_nhds (notMem_special_of_mem_automorphisms γ.2 hx)
      (notMem_special_of_mem_automorphisms δ.2 hx) hxne⟩
  have : Nonempty C.carrier := C.connected.toNonempty.elim fun z => ⟨z.out⟩
  choose! x hx K₁ K₂ hK₁ hK₂ hKd hKc hKB using hsep
  -- `e` passes the test of `γ`
  obtain ⟨Test, hTest⟩ : ∃ Test : ∀ q q', RiemannSurface.Biholomorph (D q).carrier
      (D q').carrier → automorphisms C → Prop, Test = fun q q' e γ => ∀ δ, γ ≠ δ →
        e.toEquiv (h q (x γ δ)) ∈ h q' '' K₁ γ δ ∧ e.toEquiv (h q (x δ γ)) ∈ h q' '' K₂ δ γ :=
    ⟨_, rfl⟩
  have htest_unique : ∀ᶠ q' in 𝓝 p₀, ∀ q e (γ δ : automorphisms C),
      Test q q' e γ → Test q q' e δ → γ = δ := by
    have hall : ∀ᶠ q' in 𝓝 p₀, ∀ γ δ : automorphisms C, γ ≠ δ →
        InjOn (h q') (K₁ γ δ ∪ K₂ γ δ) := eventually_all.2 fun γ => eventually_all.2 fun δ => by
      by_cases hne : γ = δ
      · exact Eventually.of_forall fun _ h' => absurd hne h'
      · exact (hinj _ (hKc γ δ hne) (hKB γ δ hne)).mono fun q hq _ => hq
    filter_upwards [hall] with q' hq' q e γ δ hγ hδ
    by_contra hne
    rw [hTest] at hγ hδ
    obtain ⟨y₁, hy₁, h₁⟩ := (hγ δ hne).1
    obtain ⟨y₂, hy₂, h₂⟩ := (hδ γ (Ne.symm hne)).2
    exact disjoint_left.1 (hKd γ δ hne) hy₁
      (hq' γ δ hne (Or.inl hy₁) (Or.inr hy₂) (h₁.trans h₂.symm) ▸ hy₂)
  obtain ⟨cls, hclsdef⟩ : ∃ cls : ∀ q q', RiemannSurface.Biholomorph (D q).carrier
      (D q').carrier → automorphisms C,
      cls = fun q q' e => if he : ∃ γ, Test q q' e γ then he.choose else 1 := ⟨_, rfl⟩
  have hmain : ∀ {β : Type} (l : Filter β) (p p' : β → P)
      (e : ∀ b, RiemannSurface.Biholomorph (D (p b)).carrier (D (p' b)).carrier)
      (γ : automorphisms C), Tendsto p' l (𝓝 p₀) →
      TendsToIso l h (fun b => ⇑(e b).toEquiv) ⇑(γ : Equiv.Perm C.carrier) →
        ∀ᶠ b in l, cls _ _ (e b) = γ := by
    intro β l p p' e γ hp' he
    have htest : ∀ᶠ b in l, Test _ _ (e b) γ := by
      rw [hTest]
      refine eventually_all.2 fun δ => ?_
      by_cases hne : γ = δ
      · exact Eventually.of_forall fun _ h' => absurd hne h'
      obtain ⟨N, hN, hev⟩ := he _ (hx γ δ hne) _ (hK₁ γ δ hne)
      obtain ⟨N', hN', hev'⟩ := he _ (hx δ γ (Ne.symm hne)) _ (hK₂ δ γ (Ne.symm hne))
      filter_upwards [hev, hev'] with b hb hb' _
      exact ⟨hb (mem_of_mem_nhds hN), hb' (mem_of_mem_nhds hN')⟩
    filter_upwards [htest, hp'.eventually htest_unique] with b hb huniq
    rw [hclsdef]
    simp only [dif_pos (⟨γ, hb⟩ : ∃ γ, Test _ _ (e b) γ)]
    exact huniq _ _ _ _ (Exists.choose_spec _) hb
  refine ⟨cls, fun l p p' e γ => hmain l p p' e γ, ?_, ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨Us, hUs⟩ := (𝓝 p₀).exists_antitone_basis
    choose q hq q' hq' q'' hq'' e e' he he' hbad using fun k => hne (Us k) (hUs.mem k)
    have hq₀ := hUs.tendsto hq
    have hq₁ := hUs.tendsto hq'
    have hq₂ := hUs.tendsto hq''
    obtain ⟨φ, hφ, γ, hγ, hlγ⟩ := hlim q q' e hq₀ hq₁ he
    obtain ⟨ψ, hψ, δ, hδ, hlδ⟩ := hlim (q' ∘ φ) (q'' ∘ φ) (fun k => e' (φ k))
      (hq₁.comp hφ.tendsto_atTop) (hq₂.comp hφ.tendsto_atTop) fun k => he' _
    have hlγ' := hlγ.comp_tendsto hψ.tendsto_atTop
    have hcomp := hlγ'.comp hγ hlδ
    have ht₁ := (hq₁.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
    have ht₂ := (hq₂.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
    obtain ⟨γδ, hγδ⟩ : ∃ c : automorphisms C, c = ⟨δ, hδ⟩ * ⟨γ, hγ⟩ := ⟨_, rfl⟩
    have hγδ' : (γδ : Equiv.Perm C.carrier) = δ * γ := by rw [hγδ]; rfl
    obtain ⟨k, ⟨h₁, h₂⟩, h₃⟩ := (((hmain atTop _ _ _ ⟨γ, hγ⟩ ht₁ hlγ').and
      (hmain atTop _ _ (fun k => e' (φ (ψ k))) ⟨δ, hδ⟩ ht₂ hlδ)).and
      (hmain atTop _ _ (fun k => biholTrans (e (φ (ψ k))) (e' (φ (ψ k))))
        γδ ht₂ (hγδ' ▸ hcomp))).exists
    simp only [Function.comp_apply] at h₁ h₂ h₃
    exact hbad _ (by rw [h₃, h₂, h₁, hγδ])
  · intro p p' e hp hp' he h1
    obtain ⟨φ, hφ, γ, hγ, hl⟩ := hlim p p' e hp hp' he
    obtain ⟨k, hk⟩ := (hmain atTop _ _ (fun k => e (φ k)) ⟨γ, hγ⟩
      (hp'.comp hφ.tendsto_atTop) hl).exists
    rw [h1] at hk
    refine ⟨φ, hφ, ?_⟩
    have : γ = 1 := congrArg Subtype.val hk.symm
    rw [this] at hl
    exact hl

end StableMappingClass.Moduli
