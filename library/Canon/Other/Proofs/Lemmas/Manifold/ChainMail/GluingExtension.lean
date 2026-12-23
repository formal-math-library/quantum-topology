import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.GluingComposition

/-!
# Gluing some of the pieces

Data may have pieces that no disc meets, and pieces may be replaced by homeomorphic ones with
corresponding discs. The glued manifold of the pieces that are met, beside the untouched pieces,
is then glued from the data.

## Main results

* `SphereGluingData.IsGlued.extend`: further pieces and homeomorphic pieces;
* `SphereGluingData.IsGluedBy.isGlued`: reading a single target as the glued manifold.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.SphereGluingData

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ι ι₀ σ : Type} [Finite σ] {D₀ : SphereGluingData ι₀ σ} {D : SphereGluingData ι σ}
  {φ : ι₀ → ι} {N : ClosedOrientedManifold 3}

/-- The glued manifold, beside the pieces off the range, for pieces homeomorphic to some of those
of the data with all their discs. -/
theorem IsGlued.extend (hφ : Injective φ)
    (e : ∀ z, (D₀.part z).carrier ≃ₜ (D.part (φ z)).carrier)
    (he : ∀ z, IsTopologicallyOrientationPreserving (D₀.part z).orientation
      (D.part (φ z)).orientation (e z))
    (hdisc : ∀ s b (v : E3), ‖v‖ ≤ 1 →
      Sigma.map (β₂ := fun a => (D.part a).carrier) φ (fun z => e z) (D₀.discIn s b v) =
        D.discIn s b v)
    (h : D₀.IsGlued N) :
    ∃ (q : ι → Option {a // a ∉ range φ}) (f : ∀ a, (D.part a).carrier →
        ((q a).elim N fun a => D.part a.1).carrier),
      (∀ z, q (φ z) = none) ∧ (∀ a ha, q a = some ⟨a, ha⟩) ∧
      D.IsGluedBy (fun c : Option {a // a ∉ range φ} => c.elim N fun a => D.part a.1) q f := by
  classical
  obtain ⟨g, hg⟩ := h
  let Q : Option {a // a ∉ range φ} → ClosedOrientedManifold 3 := fun c =>
    c.elim N fun a => D.part a.1
  let Φ : D₀.Parts → D.Parts := Sigma.map φ fun z => e z
  have hex : ∀ a, ∃ m : Σ c, ((D.part a).carrier → (Q c).carrier),
      (∀ z (hz : φ z = a), m = ⟨none, fun x => g z ((e z).symm (hz ▸ x))⟩) ∧
      ∀ ha, m = ⟨some ⟨a, ha⟩, id⟩ := fun a => by
    by_cases ha : a ∈ range φ
    · obtain ⟨z₀, rfl⟩ := ha
      refine ⟨⟨none, fun x => g z₀ ((e z₀).symm x)⟩, fun z hz => ?_, fun h => absurd ⟨z₀, rfl⟩ h⟩
      obtain rfl := hφ hz
      rfl
    · exact ⟨⟨some ⟨a, ha⟩, id⟩, fun z hz => absurd ⟨z, hz⟩ ha, fun _ => rfl⟩
  choose m hm₀ hm₁ using hex
  refine ⟨fun a => (m a).1, fun a => (m a).2,
    fun z => show (m (φ z)).1 = none by rw [hm₀ _ z rfl],
    fun a ha => show (m a).1 = some ⟨a, ha⟩ by rw [hm₁ a ha], ?_⟩
  set F := D.gluingMap Q (fun a => (m a).1) fun a => (m a).2
  have hFΦ : ∀ y : D₀.Parts, F (Φ y) = ⟨none, g y.1 y.2⟩ := fun ⟨z, x⟩ => by
    show (⟨(m (φ z)).1, (m (φ z)).2 (e z x)⟩ : Σ c, (Q c).carrier) = _
    rw [hm₀ _ z rfl]
    exact congrArg (fun w => (⟨none, g z w⟩ : Σ c, (Q c).carrier)) ((e z).symm_apply_apply x)
  have hFs : ∀ a (ha : a ∉ range φ) x, F ⟨a, x⟩ = ⟨some ⟨a, ha⟩, x⟩ := fun a ha x => by
    show (⟨(m a).1, (m a).2 x⟩ : Σ c, (Q c).carrier) = _
    rw [hm₁ a ha]
    rfl
  have hΦi : Injective Φ := Injective.sigma_map hφ fun z => (e z).injective
  have hcases : ∀ x : D.Parts, (∃ y, Φ y = x) ∨ x.1 ∉ range φ := fun ⟨a, x⟩ => by
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨z, rfl⟩ := not_not.1 h
    exact ⟨⟨z, (e z).symm x⟩, congrArg (Sigma.mk (φ z)) ((e z).apply_symm_apply x)⟩
  have hball : ∀ y s b (v : E3), ‖v‖ ≤ 1 → (Φ y = D.discIn s b v ↔ y = D₀.discIn s b v) :=
    fun y s b v hv => by rw [← hdisc s b v hv]; exact hΦi.eq_iff
  have hpiece : ∀ s b, D.piece s b ∈ range φ := fun s b =>
    ⟨_, congrArg Sigma.fst (hdisc s b 0 (by simp))⟩
  have hext : ∀ y, Φ y ∈ D.exterior ↔ y ∈ D₀.exterior := fun y => by
    simp only [mem_exterior_iff]
    exact forall₂_congr fun s b => forall₂_congr fun v hv => (hball y s b v hv.le).not
  have hout : ∀ x : D.Parts, x.1 ∉ range φ → x ∈ D.exterior := fun x hx =>
    mem_exterior_iff.2 fun s b v _ h => hx (congrArg Sigma.fst h ▸ hpiece s b)
  have hcont : ∀ a, ContinuousOn (fun x => F ⟨a, x⟩)
      (Sigma.mk (β := fun a => (D.part a).carrier) a ⁻¹' D.exterior) := fun a => by
    by_cases ha : a ∈ range φ
    · obtain ⟨z, rfl⟩ := ha
      have hF : ∀ x, F ⟨φ z, x⟩ = ⟨none, g z ((e z).symm x)⟩ := fun x => by
        refine Eq.trans (congrArg F ?_) (hFΦ ⟨z, (e z).symm x⟩)
        exact congrArg (Sigma.mk (φ z)) ((e z).apply_symm_apply x).symm
      refine ContinuousOn.congr ?_ fun x _ => hF x
      refine (continuous_sigmaMk (σ := fun c => (Q c).carrier) (i := none)).comp_continuousOn ?_
      refine ((IsEmbedding.sigmaMk (σ := fun _ : Unit => N.carrier)
        (i := ())).isInducing.continuousOn_iff.2 ?_)
      exact hg.continuousOn.comp ((continuous_sigmaMk (σ := fun z => (D₀.part z).carrier)
        (i := z)).comp (e z).symm.continuous).continuousOn fun x hx => (hext _).1 <| by
          show (⟨φ z, e z ((e z).symm x)⟩ : D.Parts) ∈ _
          rw [(e z).apply_symm_apply]
          exact hx
    · exact ContinuousOn.congr (continuous_sigmaMk (σ := fun c => (Q c).carrier)
        (i := some ⟨a, ha⟩)).continuousOn fun x _ => hFs a ha x
  refine ⟨fun x hx => ?_, ?_, fun x hx y hy => ?_, fun a => ?_⟩
  · obtain ⟨a, x⟩ := x
    rw [ContinuousWithinAt, ← (IsOpenEmbedding.sigmaMk (σ := fun a => (D.part a).carrier)
      (i := a)).map_nhdsWithin_preimage_eq, tendsto_map'_iff]
    exact (hcont a) x hx
  · rintro ⟨_ | ⟨a, ha⟩, w⟩ -
    · obtain ⟨y, hy, e'⟩ := hg.surjOn (mem_univ (⟨(), w⟩ : Σ _ : Unit, N.carrier))
      exact ⟨Φ y, (hext y).2 hy, (hFΦ y).trans
        (congrArg (Sigma.mk (β := fun c => (Q c).carrier) none) (eq_of_heq (Sigma.mk.inj e').2))⟩
    · exact ⟨⟨a, w⟩, hout _ ha, hFs a ha w⟩
  · change F x = F y ↔ _
    rcases hcases x with ⟨x, rfl⟩ | hx' <;> rcases hcases y with ⟨y, rfl⟩ | hy'
    · rw [hFΦ, hFΦ, hΦi.eq_iff]
      refine Iff.trans ?_ (Iff.trans (hg.eq_iff x ((hext x).1 hx) y ((hext y).1 hy))
        (or_congr_right (exists₂_congr fun s b => exists_congr fun v => and_congr_right fun hv =>
          and_congr (hball x s b v (mem_sphere_zero_iff_norm.1 hv).le).symm
            (hball y s _ v (mem_sphere_zero_iff_norm.1 hv).le).symm)))
      exact ⟨fun e' => congrArg (Sigma.mk (β := fun _ : Unit => N.carrier) ())
          (eq_of_heq (Sigma.mk.inj e').2),
        fun e' => congrArg (Sigma.mk (β := fun c => (Q c).carrier) none)
          (eq_of_heq (Sigma.mk.inj e').2)⟩
    · obtain ⟨a, y⟩ := y
      rw [hFΦ, hFs a hy']
      refine iff_of_false (fun e' => Option.some_ne_none _ (congrArg Sigma.fst e').symm) ?_
      rintro (e' | ⟨s, b, v, -, -, e'⟩)
      · exact hy' ⟨_, congrArg Sigma.fst e'⟩
      · exact hy' (congrArg Sigma.fst e' ▸ hpiece s _)
    · obtain ⟨a, x⟩ := x
      rw [hFΦ, hFs a hx']
      refine iff_of_false (fun e' => Option.some_ne_none _ (congrArg Sigma.fst e')) ?_
      rintro (e' | ⟨s, b, v, -, e', -⟩)
      · exact hx' ⟨_, (congrArg Sigma.fst e').symm⟩
      · exact hx' (congrArg Sigma.fst e' ▸ hpiece s _)
    · obtain ⟨a, x⟩ := x
      obtain ⟨a', y⟩ := y
      rw [hFs a hx', hFs a' hy']
      refine ⟨fun e' => .inl ?_, ?_⟩
      · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 e'
        obtain rfl : a = a' := congrArg Subtype.val (Option.some.inj h₁)
        rw [eq_of_heq h₂]
      · rintro (e' | ⟨s, b, v, -, e', -⟩)
        · obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 e'
          rw [eq_of_heq h₂]
        · exact absurd (congrArg Sigma.fst e' ▸ hpiece s _) hx'
  · change IsTopologicallyOrientationPreserving ((D.part a).orientation.restrict (D.interior a))
      (Q (m a).1).orientation fun x : D.interior a => (m a).2 x
    by_cases ha : a ∈ range φ
    · obtain ⟨z, rfl⟩ := ha
      rw [hm₀ _ z rfl]
      have hint : ∀ x ∈ D.interior (φ z), (e z).symm x ∈ D₀.interior z := fun x hx h' => by
        obtain ⟨s, hs⟩ := mem_iUnion.1 h'
        obtain ⟨b, v, hv, ev⟩ := mem_iUnion.1 hs
        rw [mem_closedBall_zero_iff] at hv
        refine notMem_interior_of_eq_discIn (s := s) (b := b) hv ?_ hx
        refine Eq.trans ?_ ((hball ⟨z, (e z).symm x⟩ s b v hv).2 ev.symm)
        exact congrArg (Sigma.mk (φ z)) ((e z).apply_symm_apply x).symm
      refine isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨((hg.continuousOn_interior z).comp_continuous
          ((e z).symm.continuous.comp continuous_subtype_val) fun x => hint x.1 x.2 :), fun x => ?_⟩
      refine (isTopologicallyOrientationPreservingAt_restrict_iff (n := 3)
        (o' := N.orientation) (f := fun y => g z ((e z).symm y)) x).2 ?_
      exact (isTopologicallyOrientationPreservingAt_comp_iff (n := 3) (g := g z)
        (o'' := N.orientation)
        isOpen_univ (mem_univ _)
        (e z).symm.continuous.continuousOn (e z).symm.injective.injOn (D₀.interior z).isOpen
        (hint x x.2) (hg.continuousOn_interior z) (hg.injOn_interior z)
        ((he z).homeomorph_symm.at _)).2 (hg.at_interior (hint x x.2))
    · rw [hm₁ a ha]
      exact isTopologicallyOrientationPreserving_of_mdifferentiable
        ((contMDiff_subtype_val (I := 𝓡 3) (M := (D.part a).carrier) (U := D.interior a)
          (n := ∞)).mdifferentiable (by simp))
        (ManifoldOrientation.isOrientationPreserving_restrict (D.part a).orientation (D.interior a))

variable {κ : Type} {Q : κ → ClosedOrientedManifold 3} {q : ι → κ}
  {f : ∀ a, (D.part a).carrier → (Q (q a)).carrier}

/-- A gluing into one manifold presents it as glued from the data. -/
theorem IsGluedBy.isGlued (h : D.IsGluedBy Q q f) (c₀ : κ) (hc : ∀ c, c = c₀) :
    D.IsGlued (Q c₀) := by
  have hu' : ∀ c (h : c = c₀), let v : (Q c).carrier → (Q c₀).carrier := fun x => h ▸ x
      Continuous v ∧ Injective v ∧ Surjective v ∧
        IsTopologicallyOrientationPreserving (Q c).orientation (Q c₀).orientation v := by
    rintro c rfl
    exact ⟨continuous_id, injective_id, surjective_id,
      isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
        (isOrientationPreserving_id _)⟩
  let u : ∀ c, (Q c).carrier → (Q c₀).carrier := fun c x => hc c ▸ x
  let U : (Σ c, (Q c).carrier) → Σ _ : Unit, (Q c₀).carrier := fun z => ⟨(), u z.1 z.2⟩
  have hu := fun c => hu' c (hc c)
  have hUi : Injective U := by
    rintro ⟨c, x⟩ ⟨c', y⟩ e
    obtain rfl : c = c' := (hc c).trans (hc c').symm
    exact congrArg (Sigma.mk c) ((hu c).2.1 (eq_of_heq (Sigma.mk.inj e).2))
  refine ⟨fun a => u (q a) ∘ f a, ?_, ?_, fun x hx y hy => ?_, fun a => ?_⟩
  · exact (continuous_sigma (f := U) fun c =>
      continuous_sigmaMk.comp (hu c).1).comp_continuousOn h.continuousOn
  · rintro ⟨_, w⟩ -
    obtain ⟨v, hv⟩ := (hu c₀).2.2.1 w
    obtain ⟨x, hx, e⟩ := h.surjOn (mem_univ (⟨c₀, v⟩ : Σ c, (Q c).carrier))
    exact ⟨x, hx, (congrArg U e).trans (congrArg (Sigma.mk ()) hv)⟩
  · exact Iff.trans (show U (D.gluingMap Q q f x) = U (D.gluingMap Q q f y) ↔ _ from hUi.eq_iff)
      (h.eq_iff x hx y hy)
  · refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨(hu _).1.comp (h.orientation a).1, fun x => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_restrict_iff (f := u (q a) ∘ f a) x).2 ?_
    exact (isTopologicallyOrientationPreservingAt_comp_iff (D.interior a).isOpen x.2
      (h.continuousOn_interior a) (h.injOn_interior a) isOpen_univ (mem_univ _)
      (hu _).1.continuousOn (hu _).2.1.injOn (h.at_interior x.2)).2 ((hu _).2.2.2.at _)

end Canon.SphereGluingData
