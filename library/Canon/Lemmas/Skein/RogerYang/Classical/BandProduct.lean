/-
Values of generalized framed links from values of their bands.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.Classical.Reparam
import Canon.Lemmas.Skein.RogerYang.Stack.Isotopy

/-!
# Values of links as products over their bands

A value of single annuli and a value of single rectangles that do not change under changes of
parameters and in smooth families give a value of generalized framed links: the product over the
bands.  It is invariant under isotopy, multiplicative on stacks and one on the empty link.

## Main statements

* `Skein.RogerYang.IsLinkParam.single_annulus`, `IsLinkParam.single_rect`: one band of a link is
  a link.
* `Skein.RogerYang.exists_linkValue_of_bandValue`: the product over the bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- An annulus of a parametrised link is a link. -/
theorem IsLinkParam.single_annulus (h : IsLinkParam V c a) (i : Fin n) :
    IsLinkParam V (fun _ : Fin 1 => c i) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) := by
  obtain ⟨⟨hs, hper, himm, heq, hint⟩, hV, -⟩ := h
  refine ⟨⟨fun _ => hs i, fun _ => hper i, fun _ => himm i, fun i₁ i₂ s t s' t' ht ht' e =>
    ⟨Subsingleton.elim i₁ i₂, (heq i i s t s' t' ht ht' e).2⟩, fun _ => hint i⟩, ?_,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, ?_⟩
  · rintro p ⟨_, s, t, ht, rfl⟩
    exact hV _ ⟨i, s, t, ht, rfl⟩
  · refine disjoint_left.2 fun p _ hp => ?_
    obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- A rectangle of a parametrised link is a link. -/
theorem IsLinkParam.single_rect (h : IsLinkParam V c a) (j : Fin m) :
    IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) (fun _ : Fin 1 => a j) := by
  obtain ⟨-, -, hs, himm, heq, hiff, hvert, hmono, -⟩ := h
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, ?_, fun _ => hs j, fun _ => himm j,
    fun j₁ j₂ p hp p' hp' e => ⟨Subsingleton.elim j₁ j₂, (heq j j p hp p' hp' e).2⟩,
    fun _ => hiff j, fun _ => hvert j, fun _ => hmono j, ?_⟩
  · rintro p ⟨i, -⟩
    exact i.elim0
  · refine disjoint_left.2 ?_
    rintro p ⟨i, -⟩
    exact i.elim0

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The product over the bands.**  Values `kv` of annuli and `av` of rectangles that are
unchanged by changes of parameters and along smooth families of bands of links give a value of
links: the product over the bands of any parametrisation, invariant under isotopy, multiplicative
on stacks and `1` on the empty link. -/
theorem exists_linkValue_of_bandValue {F : Type*} [CommMonoid F]
    (kv av : (ℝ × ℝ → Sbar × ℝ) → F)
    (hkre : ∀ β β' Φ, IsLinkParam V (fun _ : Fin 1 => β) Fin.elim0 →
      IsLinkParam V (fun _ : Fin 1 => β') Fin.elim0 → IsAnnulusReparam Φ →
      (∀ s t, |t| ≤ 1 → β' (Φ (s, t)) = β (s, t)) → kv β = kv β')
    (hare : ∀ β β' Ψ, IsLinkParam V Fin.elim0 (fun _ : Fin 1 => β) →
      IsLinkParam V Fin.elim0 (fun _ : Fin 1 => β') → IsRectReparam Ψ →
      (∀ p ∈ bandRect, β' (Ψ p) = β p) → av β = av β')
    (hkiso : ∀ B : ℝ → ℝ × ℝ → Sbar × ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ => B p.1 p.2) →
      (∀ r ∈ Icc (0 : ℝ) 1, IsLinkParam V (fun _ : Fin 1 => B r) Fin.elim0) →
      kv (B 0) = kv (B 1))
    (haiso : ∀ B : ℝ → ℝ × ℝ → Sbar × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ => B p.1 p.2)
        (univ ×ˢ bandRect) →
      (∀ r ∈ Icc (0 : ℝ) 1, IsLinkParam V Fin.elim0 (fun _ : Fin 1 => B r)) →
      av (B 0) = av (B 1)) :
    ∃ W : Link V → F,
      (∀ (L : Link V) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
        (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a → L.1 = bandSystemSet c a →
          W L = (∏ i, kv (c i)) * ∏ j, av (a j)) ∧
      (∀ L L' : Link V, L.IsotopicB L' → W L = W L') ∧
      (∀ α β : Link V, W (α.stack β) = W α * W β) ∧ W (Link.empty V) = 1 := by
  -- the product does not depend on the parametrisation
  have hwd : ∀ {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
      {c' : Fin n' → ℝ × ℝ → Sbar × ℝ} {a' : Fin m' → ℝ × ℝ → Sbar × ℝ},
      IsLinkParam V c a → IsLinkParam V c' a' → bandSystemSet c a = bandSystemSet c' a' →
      (∏ i, kv (c i)) * ∏ j, av (a j) = (∏ i, kv (c' i)) * ∏ j, av (a' j) := by
    intro n m n' m' c a c' a' h h' hset
    obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩ := h.exists_reparam h' hset
    congr 1
    · exact Fintype.prod_bijective π hπ _ _ fun i =>
        hkre _ _ _ (h.single_annulus i) (h'.single_annulus (π i)) (hΦ i) (hΦc i)
    · exact Fintype.prod_bijective ρ hρ _ _ fun j =>
        hare _ _ _ (h.single_rect j) (h'.single_rect (ρ j)) (hΨ j) (hΨa j)
  have hL : ∀ L : Link V, ∃ z : F, ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a → L.1 = bandSystemSet c a →
        z = (∏ i, kv (c i)) * ∏ j, av (a j) := by
    intro L
    obtain ⟨n, m, c, a, h, e⟩ := L.2
    exact ⟨_, fun _ _ _ _ h' e' => hwd h h' (e.symm.trans e')⟩
  choose W hW using hL
  -- a change of heights does not change a value
  have hpush : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ t, 0 < deriv g t) →
      ∃ H : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => H q.1 q.2) ∧
        (∀ r ∈ Icc (0 : ℝ) 1, ∀ t, 0 < deriv (H r) t) ∧ H 0 = id ∧ H 1 = g := by
    intro g hg hd
    have hder : ∀ r t, HasDerivAt (fun t => (1 - r) * t + r * g t)
        ((1 - r) * 1 + r * deriv g t) t := fun r t =>
      ((hasDerivAt_id t).const_mul (1 - r)).add
        (((hg.differentiable (by simp)) t).hasDerivAt.const_mul r)
    have hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, 0 < deriv (fun t => (1 - r) * t + r * g t) t := by
      intro r hr t
      rw [(hder r t).deriv]
      rcases eq_or_lt_of_le hr.1 with rfl | h0
      · norm_num
      · nlinarith [mul_pos h0 (hd t), hr.2]
    refine ⟨fun r t => (1 - r) * t + r * g t, ?_, hpos, by funext t; simp, by funext t; simp⟩
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hg.comp contDiff_snd))
  have hprod : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ t, 0 < deriv g t) →
      ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ},
      IsLinkParam V c a → (∀ i, kv (Prod.map id g ∘ c i) = kv (c i)) ∧
        ∀ j, av (Prod.map id g ∘ a j) = av (a j) := by
    intro g hg hd n m c a h
    obtain ⟨H, hH, hHd, hH0, hH1⟩ := hpush hg hd
    have hsm : ∀ r, ContDiff ℝ ∞ (H r) := fun r => hH.comp (contDiff_const.prodMk contDiff_id)
    have hdef := TangleStack.isSmoothBandDeformation_push h.isSmoothBandDeformation_const hH
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := hkiso (fun r => Prod.map id (H r) ∘ c i) (hdef.1 i) fun r hr =>
        (h.prodMap_id (hsm r) (hHd r hr)).single_annulus i
      simp only [hH0, hH1, Prod.map_id, Function.id_comp] at this
      exact this.symm
    · have := haiso (fun r => Prod.map id (H r) ∘ a j) (hdef.2 j) fun r hr =>
        (h.prodMap_id (hsm r) (hHd r hr)).single_rect j
      simp only [hH0, hH1, Prod.map_id, Function.id_comp] at this
      exact this.symm
  refine ⟨W, hW, fun L L' hiso => ?_, fun α β => ?_, ?_⟩
  · obtain ⟨n, m, c, a, hs, ht, e, e'⟩ := hiso
    rw [hW L n m _ _ (ht 0 (by simp)) e, hW L' n m _ _ (ht 1 (by simp)) e']
    congr 1
    · exact Finset.prod_congr rfl fun i _ =>
        hkiso (fun r => c r i) (hs.1 i) fun r hr => (ht r hr).single_annulus i
    · exact Finset.prod_congr rfl fun j _ =>
        haiso (fun r => a r j) (hs.2 j) fun r hr => (ht r hr).single_rect j
  · obtain ⟨n, m, c, a, h, e⟩ := α.2
    obtain ⟨n', m', c', a', h', e'⟩ := β.2
    have hset : (α.stack β).1 = bandSystemSet
        (Fin.append (fun i => Prod.map id Height.up ∘ c i) (fun i => Prod.map id Height.down ∘ c' i))
        (Fin.append (fun j => Prod.map id Height.up ∘ a j)
          (fun j => Prod.map id Height.down ∘ a' j)) := by
      rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
        TangleStack.bandSystemSet_comp, ← e, ← e']
      rfl
    obtain ⟨hku, hau⟩ := hprod Height.contDiff_up Height.deriv_up_pos h
    obtain ⟨hkd, had⟩ := hprod Height.contDiff_down Height.deriv_down_pos h'
    rw [hW _ _ _ _ _ (h.stack h') hset, hW α n m c a h e, hW β n' m' c' a' h' e',
      Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, hku, hau, hkd, had]
    exact mul_mul_mul_comm _ _ _ _
  · rw [hW (Link.empty V) 0 0 Fin.elim0 Fin.elim0 isLinkParam_empty (by
      simp [Link.empty, bandSystemSet, bandSet, arcBandSet])]
    simp

end Skein.RogerYang
