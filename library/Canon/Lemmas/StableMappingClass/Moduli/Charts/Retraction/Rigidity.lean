/-
Rigidity of the families of covers.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Determinacy
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Main

/-!
# Rigidity

Isomorphisms between model curves that tend to the identity and carry the cover of the target to
a member of the family change the parameters by the contour parameters, and are the identity
where both the member and the parameter stay the same: their inverses tend to the identity along
subsequences, and a map near the identity that respects the cover fixes the outer core.

## Main results

* `CoverDiscs.IsCoverFamily.eventually_rigid`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} {pole : P → V → C.carrier}
  {h : ∀ (v : Param F.crit C.nodes n) (hv : ‖v‖ < 1 / 8), C.carrier → F.Carrier v hv}

/-- **Rigidity.**  Isomorphisms between model curves near `C` that tend to the identity, and
carry the cover of the target to the member at `(p k, v k)` of the family, have as target
parameter the contour parameter of that member; where `v k = 0` and the parameters agree they
are the identity. -/
theorem IsCoverFamily.eventually_rigid (hG : F.IsCoverFamily f P r pole G O)
    (hF : F.Normalises f P r)
    (hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      h v hv x = F.ofCore v hv x)
    (hinj : ∀ K, IsCompact K → Disjoint K (C.branchSet ∪ range C.mark) →
      ∀ᶠ v in 𝓝 0, ∀ hv, InjOn (h v hv) K)
    (hlim : ∀ (p p' : ℕ → Param F.crit C.nodes n) (hp : ∀ k, ‖p k‖ < 1 / 8)
      (hp' : ∀ k, ‖p' k‖ < 1 / 8)
      (e : ∀ k, RiemannSurface.Biholomorph (F.curve (p k) ⟨f, P, r, hF⟩ (hp k)).carrier
        (F.curve (p' k) ⟨f, P, r, hF⟩ (hp' k)).carrier),
      Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) → (∀ k, IsNodalIso _ _ (e k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C, ∀ x ∉ C.branchSet ∪ range C.mark,
        ∀ U ∈ 𝓝 (γ x), ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop, MapsTo
          (fun y => (e (φ k)).toEquiv (h (p (φ k)) (hp (φ k)) y)) N
          (h (p' (φ k)) (hp' (φ k)) '' U))
    {p p' : ℕ → Param F.crit C.nodes n} {v : ℕ → V} {hp : ∀ k, ‖p k‖ < 1 / 8}
    {hp' : ∀ k, ‖p' k‖ < 1 / 8}
    (hp0 : Tendsto p atTop (𝓝 0)) (hp'0 : Tendsto p' atTop (𝓝 0)) (hv0 : Tendsto v atTop (𝓝 0))
    (e : ∀ k, RiemannSurface.Biholomorph (F.curve (p k) ⟨f, P, r, hF⟩ (hp k)).carrier
      (F.curve (p' k) ⟨f, P, r, hF⟩ (hp' k)).carrier)
    (he : ∀ k, IsNodalIso _ _ (e k))
    (hiso : ∀ x ∉ C.branchSet ∪ range C.mark, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop,
      MapsTo (fun y => (e k).toEquiv (h (p k) (hp k) y)) N (h (p' k) (hp' k) '' U))
    (hmem : ∀ᶠ k in atTop, ∀ x, G (p k, v k) (hp k) x =
      F.coverFun f r (p' k) (hp' k) ((e k).toEquiv x)) :
    ∀ᶠ k in atTop, F.contourParam f r (F.coreValue G) (p k, v k) = p' k ∧
      (v k = 0 → p k = p' k → ∀ x, HEq ((e k).toEquiv x) x) := by
  refine Eventually.and ?_ ?_
  · -- the inverses tend to the identity along subsequences
    by_contra hbad
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
    have hφp := hp0.comp hφ.tendsto_atTop
    have hφp' := hp'0.comp hφ.tendsto_atTop
    have hseed : ∀ x : C.carrier, ∃ z, x ∈ connectedComponent z ∧
        ∀ᶠ y in 𝓝 z, y ∈ F.testSet (3 / 2) ∧ F.TendsToCore atTop (fun k => hp' (φ k))
          (fun k => hp (φ k)) (fun k => (biholSymm (e (φ k))).toEquiv) y := by
      intro x
      obtain ⟨z, hz, hzT, -⟩ := exists_testPoint_mem_component hF x
      have hTo := F.isOpen_testSet (ρ := 3 / 2) (by norm_num)
      refine ⟨z, connectedComponent_eq hz ▸ mem_connectedComponent,
        eventually_of_mem (hTo.mem_nhds hzT) fun y hy => ⟨hy, fun U hU => ?_⟩⟩
      obtain ⟨N, hN, hev⟩ := eventually_exists_preimage (l := atTop)
        (e := fun k => (e (φ k)).toEquiv) (hw := fun k => hp (φ k)) (hw' := fun k => hp' (φ k))
        (Eventually.of_forall fun k => ⟨(biholHomeomorph (e (φ k))).isOpenMap,
          (biholHomeomorph (e (φ k))).continuous⟩)
        (fun u hu => tendsToCore_of_mem_testSet (h := h) hh hφp hφp'
          (fun a ha W hW => (hiso a ha W hW).imp fun _ ⟨hN, hev⟩ =>
            ⟨hN, hφ.tendsto_atTop.eventually hev⟩) hu)
        ⟨y, F.testSet_subset_core (ρ := 3 / 2) (by norm_num) hy⟩ (hTo.mem_nhds hy) hU
      refine ⟨N, hN, hev.mono fun k hk u hu => ?_⟩
      obtain ⟨u', hu', hue⟩ := hk u hu
      exact ⟨u', hu', (e (φ k)).toEquiv.symm_apply_eq.2 hue.symm⟩
    obtain ⟨ψ, hψ, hl⟩ := exists_subseq_tendsTo_id hF hh hinj hlim
      (fun k => biholSymm (e (φ k))) hφp' hφp (fun k => (he _).symm) hseed
    have hφψ : Tendsto (fun k => φ (ψ k)) atTop atTop :=
      hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hpar := hG.eventually_contourParam_eq hF hh
      (q := fun k => (p (φ (ψ k)), v (φ (ψ k)))) (w := fun k => p' (φ (ψ k)))
      (hq := fun k => hp _) (hw := fun k => hp' _)
      ((hp0.comp hφψ).prodMk_nhds (hv0.comp hφψ)) (hp'0.comp hφψ)
      (fun k => biholSymm (e (φ (ψ k)))) (Eventually.of_forall fun k => (he _).symm)
      ((hφψ.eventually hmem).mono fun k hk x => (hk _).trans
        (congrArg _ ((e (φ (ψ k))).toEquiv.apply_symm_apply x))) hl
    obtain ⟨k, hk⟩ := hpar.exists
    exact hbad (ψ k) hk
  · -- where the member is the cover, the maps fix the outer core
    have hpO : ∀ᶠ k in atTop, (p k, (0 : V)) ∈ O ∧ (p' k, (0 : V)) ∈ O :=
      ((hp0.prodMk_nhds tendsto_const_nhds).eventually_mem (hG.isOpen.mem_nhds hG.zero_mem)).and
        ((hp'0.prodMk_nhds tendsto_const_nhds).eventually_mem (hG.isOpen.mem_nhds hG.zero_mem))
    obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {k | ∀ x, F.coverFun f r (p' k) (hp' k)
        ((e k).toEquiv x) = F.coverFun f r (p k) (hp k) x} := ⟨_, rfl⟩
    have hl : Tendsto (Subtype.val : S → ℕ) (comap Subtype.val atTop) atTop := tendsto_comap
    have hnear : ∀ x : F.core, F.TendsToCore (comap Subtype.val atTop) (fun a : S => hp a)
        (fun a : S => hp' a) (fun a => (e a).toEquiv) x :=
      hG.tendsToCore_of_tendsTo hF (q := fun a : S => (p' a, (0 : V))) (w := fun a : S => p a)
        (hq := fun a => hp' _) (hw := fun a => hp _) (d := fun a => (e a).toEquiv) hh
        ((hp'0.comp hl).prodMk_nhds tendsto_const_nhds) (hp0.comp hl)
        (Eventually.of_forall fun a => (biholHomeomorph (e a)).continuous)
        ((hl.eventually hpO).mono fun a ha y =>
          (congrFun (hG.apply_zero _ ha.2 _) _).trans (hS.le a.2 y))
        fun x hx U hU => (hiso x hx U hU).imp fun _ ⟨hN, hev⟩ => ⟨hN, hl.eventually hev⟩
    have hfix := F.eventually_fix_outerCore hF (e := fun a : S => (e a).toEquiv)
      (fun a => hS.le a.2) hnear
    filter_upwards [eventually_comap.1 hfix, hpO, hmem] with k hk hkO hkmem hv hpp x
    obtain ⟨U, hU, hsub, hUfix⟩ := hk ⟨k, hS.ge fun y => by
      rw [← hkmem y, hv, hG.apply_zero _ hkO.1]⟩ rfl
    have key : ∀ (w w' : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (hw' : ‖w'‖ < 1 / 8)
        (E : F.Carrier w hw → F.Carrier w' hw'), w = w' → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E →
        (∀ y : F.core, (y : C.carrier) ∈ U → E (F.ofCore w hw y) = F.ofCore w' hw' y) →
        ∀ y, HEq (E y) y := by
      rintro w _ hw hw' E rfl hd hEfix y
      exact heq_of_eq (F.eq_self_of_fix hd hU hsub hEfix y)
    exact key _ _ _ _ _ hpp (e k).mdifferentiable_toFun hUfix x

end StableMappingClass.Moduli.CoverDiscs
