/-
A diffeomorphism supported in a set that can be deformed off a given set is isotopic, on that
set, to the identity.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Conjugation by a family of embeddings

Let `g` be a diffeomorphism of a manifold `M` which is the identity outside a compact subset `C`
of an open set `N`, and let `S t`, `t ∈ ℝ`, be a smooth family of embeddings of `N` into `M` with
`S 0` the inclusion and with `S 1 '' C` disjoint from a set `Γ`.  The conjugates of `g` by the
`S t`, extended by the identity, are diffeomorphisms `G t` of `M` with `G 0 = g`, and `G 1` fixes
`Γ` pointwise.  So `ψ t = G (1 - t) ∘ (G 1)⁻¹` is an isotopy from the identity to a
diffeomorphism which agrees with `g` on `Γ`.  No isotopy from `g` to the identity is needed, and
the family `S` does not have to be an isotopy of `M`.

## Main results

* `Manifold.exists_conjugate_family`: the family of conjugates.
* `Manifold.exists_isotopy_eqOn_of_conjugate`: the isotopy that agrees with `g` on `Γ`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

omit [ChartedSpace H M] in
/-- The track `{(t, S t z) | z ∈ C}` of a compact set under a continuous family of maps is
closed. -/
theorem isClosed_track {S : ℝ → M → M} {C : Set M} (hC : IsCompact C)
    (hS : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (univ ×ˢ C)) :
    IsClosed ((fun p : ℝ × M => (p.1, S p.1 p.2)) '' (univ ×ˢ C)) := by
  set Φ : ℝ × M → ℝ × M := fun p => (p.1, S p.1 p.2)
  refine isClosed_iff_clusterPt.2 fun y hy => ?_
  set J : Set ℝ := Icc (y.1 - 1) (y.1 + 1)
  have hK : IsCompact (Φ '' (J ×ˢ C)) :=
    (isCompact_Icc.prod hC).image_of_continuousOn
      ((continuous_fst.continuousOn.prodMk hS).mono (prod_mono_left (subset_univ _)))
  have hU : Ioo (y.1 - 1) (y.1 + 1) ×ˢ (univ : Set M) ∈ 𝓝 y :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hmem : y ∈ closure (Φ '' (J ×ˢ C)) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨z, ⟨hzV, hzU⟩, ⟨⟨t, m⟩, hm, rfl⟩⟩ :=
      (mem_closure_iff_nhds.1 (mem_closure_iff_clusterPt.2 hy)) _ (Filter.inter_mem hV hU)
    exact ⟨_, hzV, (t, m), ⟨Ioo_subset_Icc_self hzU.1, hm.2⟩, rfl⟩
  obtain ⟨p, hp, hpy⟩ := hK.isClosed.closure_eq ▸ hmem
  exact ⟨p, ⟨mem_univ _, hp.2⟩, hpy⟩

variable [Nonempty M]

/-- **The conjugates of a diffeomorphism by a family of embeddings.**  Let `S t` be maps of `M`
which on the open set `N` are injective local diffeomorphisms, such that
`(t, z) ↦ (t, S t z)` is a local diffeomorphism on `ℝ × N`, and let the diffeomorphism `g` be the
identity outside the compact subset `C` of `N`.  There is a smooth family of diffeomorphisms `G t`
of `M` which carry `S t z` to `S t (g z)` for `z ∈ N` and are the identity outside `S t '' C`. -/
theorem exists_conjugate_family (g : M ≃ₘ⟮I, I⟯ M) {C N : Set M} (hC : IsCompact C)
    (hN : IsOpen N) (hCN : C ⊆ N) (hg : ∀ x, x ∉ C → g x = x) {S : ℝ → M → M}
    (hS : ∀ t, ∀ z ∈ N,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1, S p.1 p.2)) (t, z))
    (hSt : ∀ t, ∀ z ∈ N, IsLocalDiffeomorphAt I I ∞ (S t) z) (hinj : ∀ t, InjOn (S t) N) :
    ∃ G : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => G p.1 p.2) ∧
      (∀ t, ∀ z ∈ N, G t (S t z) = S t (g z)) ∧ ∀ t x, x ∉ S t '' C → G t x = x := by
  have hmaps : MapsTo g N N := by
    intro z hz
    by_contra h
    have h1 : g (g z) = g z := hg _ fun hc => h (hCN hc)
    exact h (by rwa [g.injective h1])
  have hgN : g '' N = N := by
    refine subset_antisymm hmaps.image_subset fun z hz => ?_
    obtain ⟨w, hw'⟩ : ∃ w, g w = z := g.surjective z
    subst hw'
    by_cases hw : w ∈ N
    · exact mem_image_of_mem g hw
    · rw [hg w fun hc => hw (hCN hc)] at hz
      exact absurd hz hw
  -- the single members
  set G₀ : ℝ → M → M := fun t => implantFamily (fun _ : Unit => S t) N g
  have hdisj : ∀ (N' : Set M) (q : Unit → M → M),
      Pairwise fun i j => Disjoint (q i '' N') (q j '' N') :=
    fun _ _ i j h => absurd (Subsingleton.elim i j) h
  have happ : ∀ t, ∀ z ∈ N, G₀ t (S t z) = S t (g z) := fun t z hz =>
    implantFamily_apply (q := fun _ : Unit => S t) (fun _ => hinj t) (hdisj N _) g () hz
  have hout : ∀ t x, x ∉ S t '' C → G₀ t x = x := fun t x hx =>
    implantFamily_of_notMem_image (q := fun _ : Unit => S t) (fun _ => hinj t) (hdisj N _)
      (fun z hz => hg z hz) fun _ => hx
  have hclosed : ∀ t, IsClosed (S t '' C) := fun t =>
    (hC.image_of_continuousOn fun z hz =>
      (hSt t z (hCN hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hloc : ∀ t, IsLocalDiffeomorph I I ∞ (G₀ t) := fun t x =>
    isLocalDiffeomorphAt_implantFamily hN (fun _ => hSt t) (fun _ => hinj t) (hdisj N _) hCN
      (by rw [iUnion_const]; exact hclosed t) (fun z _ => g.isLocalDiffeomorph z)
      (fun z hz => hg z hz) hmaps x
  have hbij : ∀ t, Bijective (G₀ t) := fun t => by
    refine ⟨injective_implantFamily (fun _ => hinj t) (hdisj N _) g.injective.injOn hmaps, ?_⟩
    rw [← range_eq_univ]
    show range (implantFamily (fun _ : Unit => S t) N g) = univ
    rw [range_implantFamily (fun _ => hinj t) (hdisj N _) g, hgN, compl_union_self]
  -- joint smoothness, by implanting `id × g` along `(t, z) ↦ (t, S t z)`
  set Φ : ℝ × M → ℝ × M := fun p => (p.1, S p.1 p.2) with hΦ
  set k : ℝ × M → ℝ × M := fun p => (p.1, g p.2) with hk
  have hinjΦ : InjOn Φ (univ ×ˢ N) := fun p hp p' hp' h => by
    obtain ⟨h1, h2⟩ : p.1 = p'.1 ∧ S p.1 p.2 = S p'.1 p'.2 := Prod.ext_iff.1 h
    rw [← h1] at h2
    exact Prod.ext h1 (hinj p.1 hp.2 hp'.2 h2)
  have hcont : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (univ ×ˢ C) := fun p hp =>
    ((continuous_snd.continuousAt).comp
      (hS p.1 p.2 (hCN hp.2)).contMDiffAt.continuousAt).continuousWithinAt
  have hjoint := contMDiff_implantFamily (q := fun _ : Unit => Φ) (k := k)
    (J := 𝓘(ℝ, ℝ).prod I) (I := 𝓘(ℝ, ℝ).prod I) (n := ∞)
    ((isOpen_univ (X := ℝ)).prod hN) (fun _ p hp => hS p.1 p.2 hp.2) (fun _ => hinjΦ)
    (fun i j h => absurd (Subsingleton.elim i j) h) (prod_mono_right hCN)
    (by rw [iUnion_const]; exact isClosed_track hC hcont)
    (fun p _ => (contMDiffAt_fst.prodMk (g.contMDiff.contMDiffAt.comp p contMDiffAt_snd)))
    (fun p hp => by
      have h : p.2 ∉ C := fun h => hp ⟨mem_univ _, h⟩
      exact Prod.ext rfl (hg _ h))
    (fun p hp => ⟨mem_univ _, hmaps hp.2⟩)
  refine ⟨fun t => (hloc t).diffeomorphOfBijective (hbij t), ?_, happ, hout⟩
  have heq : (fun p : ℝ × M => G₀ p.1 p.2) =
      fun p => (implantFamily (fun _ : Unit => Φ) (univ ×ˢ N) k p).2 := by
    funext p
    obtain ⟨t, x⟩ := p
    by_cases hx : x ∈ S t '' N
    · obtain ⟨z, hz, rfl⟩ := hx
      have h : implantFamily (fun _ : Unit => Φ) (univ ×ˢ N) k (Φ (t, z)) = Φ (k (t, z)) :=
        implantFamily_apply (q := fun _ : Unit => Φ) (fun _ => hinjΦ)
          (fun i j h => absurd (Subsingleton.elim i j) h) k () ⟨mem_univ _, hz⟩
      exact (happ t z hz).trans (congrArg Prod.snd h).symm
    · have h : implantFamily (fun _ : Unit => Φ) (univ ×ˢ N) k (t, x) = (t, x) :=
        implantFamily_of_notMem k fun _ hmem => by
          obtain ⟨⟨t', z⟩, hz, he⟩ := hmem
          obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 he
          exact hx ⟨z, hz.2, h2⟩
      show G₀ t x = _
      rw [h]
      exact hout t x fun hc => hx (image_mono hCN hc)
  show ContMDiff _ _ _ fun p : ℝ × M => G₀ p.1 p.2
  rw [heq]
  exact contMDiff_snd.comp hjoint

/-- **A diffeomorphism that can be deformed off a set is isotopic to the identity on it.**  Let
the diffeomorphism `g` be the identity outside a compact subset `C` of the open set `N`, and let
`S t` be a smooth family of embeddings of `N` into `M` such that `S 0` is the inclusion and
`S 1 '' C` does not meet `Γ`.  Then an isotopy from the identity, which fixes every point outside
all the sets `S t '' C`, ends with a diffeomorphism that agrees with `g` on `Γ`. -/
theorem exists_isotopy_eqOn_of_conjugate (g : M ≃ₘ⟮I, I⟯ M) {C N Γ : Set M} (hC : IsCompact C)
    (hN : IsOpen N) (hCN : C ⊆ N) (hg : ∀ x, x ∉ C → g x = x) {S : ℝ → M → M}
    (hS : ∀ t, ∀ z ∈ N,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1, S p.1 p.2)) (t, z))
    (hSt : ∀ t, ∀ z ∈ N, IsLocalDiffeomorphAt I I ∞ (S t) z) (hinj : ∀ t, InjOn (S t) N)
    (hS₀ : ∀ z ∈ N, S 0 z = z) (hS₁ : ∀ z ∈ C, S 1 z ∉ Γ) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ (∀ x, (∀ t, x ∉ S t '' C) → ∀ t, ψ t x = x) ∧
      ∀ x ∈ Γ, ψ 1 x = g x := by
  obtain ⟨G, hG, hGapp, hGout⟩ := exists_conjugate_family g hC hN hCN hg hS hSt hinj
  have hsymm : ∀ x, x ∉ S 1 '' C → (G 1).symm x = x := fun x hx => by
    conv_lhs => rw [← hGout 1 x hx]
    exact (G 1).symm_apply_apply x
  refine ⟨fun t => (G 1).symm.trans (G (1 - t)), ?_, ?_, fun x hx t => ?_, fun x hx => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => 1 - p.1) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    exact hG.comp (h1.prodMk ((G 1).symm.contMDiff.comp contMDiff_snd))
  · show (G 1).symm.trans (G (1 - 0)) = _
    rw [sub_zero]
    exact Diffeomorph.symm_trans_self _
  · show G (1 - t) ((G 1).symm x) = x
    rw [hsymm x (hx 1), hGout _ x (hx _)]
  · show G (1 - 1) ((G 1).symm x) = g x
    rw [hsymm x fun ⟨z, hz, h⟩ => hS₁ z hz (h ▸ hx), sub_self]
    by_cases hxN : x ∈ N
    · have h := hGapp 0 x hxN
      rw [hS₀ x hxN, hS₀ (g x)] at h
      · exact h
      · by_contra h'
        have h1 : g (g x) = g x := hg _ fun hc => h' (hCN hc)
        exact h' (by rwa [g.injective h1])
    · rw [hg x fun hc => hxN (hCN hc)]
      refine hGout 0 x fun ⟨z, hz, h⟩ => hxN ?_
      rw [← h, hS₀ z (hCN hz)]
      exact hCN hz

end Manifold
