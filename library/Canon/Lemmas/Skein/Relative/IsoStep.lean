/-
Isotopic relative framed links which miss cocores are joined by isotopies missing one cocore.
-/
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.IsoChain

/-!
# Isotopies of relative framed links and a family of cocores

Let `κ w`, for `w` in an index type, be closed subsets of `W` which miss the framed points `ξ`
(the cocores of a handle, for instance).  A *step* (`Skein.RelCocoreStep`) is an isotopy of
bands of the region `N` all of whose links miss one of the sets `κ w`.  This file shows that two
relative framed links of `N`, each of which misses some `κ w`, and which are isotopic in `N`, are
joined by a finite chain of steps, in one direction or the other
(`Skein.Directed.RelIsotopic.eqvGen_relCocoreStep`), provided that

* the sets `κ w` are in general position with respect to every isotopy of bands
  (`Skein.HasGenericPairs`): there are `w₁`, `w₂` such that at every time the cores of the bands
  miss `κ w₁` or `κ w₂`, and miss both at the two ends;
* narrowings of two parametrisations of one relative framed link are joined through a subset
  `Y`, by an isotopy of bands of `N` on one side and, on the other side, by an isotopy of bands
  which misses any given closed set missed by the narrowing on that side (`Skein.HasJunctions`).

An isotopy of relative framed links is a chain of isotopies of bands, each with its own
parametrisations of its two end links.  One isotopy of bands is cut along two cocores
(`Skein.reflTransGen_narrowSet_of_core_disjoint`); at a link where two isotopies of the chain
meet, the narrowings of the link in its two parametrisations are compared through the junction.
At a link which misses a cocore no comparison is needed: all its narrowings in all its
parametrisations are joined to it by steps.

## Main definitions

* `Skein.RelCocoreStep I N ξ κ X Y`: an isotopy of bands of `N \ κ w` for some `w`.
* `Skein.HasGenericPairs I N ξ κ`, `Skein.HasJunctions I N ξ`: the two hypotheses.

## Main results

* `Skein.IsRelLinkParam.exists_isTaper_disjoint`: a narrowing which misses a cocore.
* `Skein.Directed.RelBandIsotopic.exists_eqvGen_relCocoreStep`: one isotopy of bands.
* `Skein.eqvGen_relCocoreStep_of_set_eq`: two parametrisations of one link.
* `Skein.Directed.RelIsotopic.eqvGen_relCocoreStep`: isotopic links which miss cocores.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) {ι : Type*}
  (κ : ι → Set W)

/-- A *step*: the subsets `X` and `Y` are joined by an isotopy of bands of the region `N` all of
whose links miss one of the sets `κ w`. -/
def RelCocoreStep (X Y : Set W) : Prop :=
  ∃ w, Directed.RelBandIsotopic I (N \ κ w) ξ X Y

/-- The sets `κ w` are in general position with respect to the isotopies of bands of `N`: for
every such isotopy there are `w₁`, `w₂` such that at every time of `[0, 1]` the cores of the
bands miss `κ w₁` or miss `κ w₂`, and at the times `0` and `1` they miss both. -/
def HasGenericPairs : Prop :=
  ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2) →
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) →
    (∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (a u)) →
    ∃ w₁ w₂, (∀ u ∈ Icc (0 : ℝ) 1, Disjoint (relCoreSet (b u) (a u)) (κ w₁) ∨
        Disjoint (relCoreSet (b u) (a u)) (κ w₂)) ∧
      Disjoint (relCoreSet (b 0) (a 0)) (κ w₁ ∪ κ w₂) ∧
      Disjoint (relCoreSet (b 1) (a 1)) (κ w₁ ∪ κ w₂)

/-- Junctions: for two parametrisations `(b, a)`, `(b', a')` of one relative framed link of `N`,
two tapers, and a closed set `K` which misses the narrowing of `(b, a)`, there is a subset `Y`
which is joined to the narrowing of `(b, a)` by an isotopy of bands of `N \ K`, and to the
narrowing of `(b', a')` by an isotopy of bands of `N`. -/
def HasJunctions : Prop :=
  ∀ (n m n' m' : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (b' : Fin n' → ℝ × ℝ → W)
    (a' : Fin m' → ℝ × ℝ → W) (c c' : ℝ) (w w' : ℝ → ℝ) (K : Set W), IsRelLinkParam I N ξ b a →
    IsRelLinkParam I N ξ b' a' → bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a' → IsTaper c w →
    IsTaper c' w' → IsClosed K → Disjoint (narrowSet c w b a) K →
    ∃ Y : Set W, Directed.RelBandIsotopic I (N \ K) ξ (narrowSet c w b a) Y ∧
      Directed.RelBandIsotopic I N ξ (narrowSet c' w' b' a') Y

variable {I N ξ κ}

/-- Two narrowings of one parametrisation which miss the same closed set `κ v` are joined by a
step. -/
theorem IsRelLinkParam.relCocoreStep_narrowSet (hκ : ∀ w, IsClosed (κ w)) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) {c c' : ℝ}
    {w w' : ℝ → ℝ} (ht : IsTaper c w) (ht' : IsTaper c' w') {v : ι}
    (hd : Disjoint (narrowSet c w b a) (κ v)) (hd' : Disjoint (narrowSet c' w' b a) (κ v)) :
    RelCocoreStep I N ξ κ (narrowSet c w b a) (narrowSet c' w' b a) :=
  ⟨v, h.relBandIsotopic_narrowSet ht ht' (hκ v) hd hd'⟩

/-- A parametrised relative framed link which misses `κ v` is joined by a step to each of its
narrowings. -/
theorem IsRelLinkParam.relCocoreStep_narrowSet_of_disjoint (hκ : ∀ w, IsClosed (κ w)) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) {c : ℝ}
    {w : ℝ → ℝ} (ht : IsTaper c w) {v : ι} (hd : Disjoint (bandSet b ∪ arcSet a) (κ v)) :
    RelCocoreStep I N ξ κ (bandSet b ∪ arcSet a) (narrowSet c w b a) := by
  have h1 := h.relCocoreStep_narrowSet hκ isTaper_one ht (v := v)
    (by rwa [narrowSet_one]) (hd.mono_left (narrowSet_subset ht))
  rwa [narrowSet_one] at h1

/-- **A narrowing which misses a cocore.**  If the sets `κ w` are closed, miss the framed points
and are in general position, every parametrised relative framed link has a narrowing which
misses one of them. -/
theorem IsRelLinkParam.exists_isTaper_disjoint (hκ : ∀ w, IsClosed (κ w))
    (hκξ : ∀ w i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ κ w) (hgen : HasGenericPairs I N ξ κ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) :
    ∃ (c : ℝ) (w : ℝ → ℝ), IsTaper c w ∧ ∃ v, Disjoint (narrowSet c w b a) (κ v) := by
  obtain ⟨w₁, w₂, -, h0, -⟩ := hgen n m (fun _ => b) (fun _ => a)
    (fun i => (h.1.1 i).comp contDiff_snd.contMDiff)
    (fun j => (h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    fun _ _ => h
  obtain ⟨c, w, ht, hd⟩ := exists_isTaper_forall_disjoint (b := fun _ => b) (a := fun _ => a)
    (fun i => (h.1.1 i).continuous.comp continuous_snd)
    (fun j => (h.2.2.1 j).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)
    (J := {0}) isCompact_singleton (fun _ _ => h.1.2.1) (hκ w₁)
    (fun _ _ j t ht => by
      obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
      rw [(hi t ht).1, (hi t ht).2]
      exact ⟨hκξ w₁ i _ ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, hκξ w₁ i' t ht⟩)
    fun _ _ => h0.mono_right subset_union_left
  exact ⟨c, w, ht, w₁, hd 0 rfl⟩

/-- **One isotopy of bands.**  If the sets `κ w` are closed, miss the framed points and are in
general position, the two ends of an isotopy of bands of `N` have parametrisations with
narrowings which miss cocores and are joined by a chain of steps. -/
theorem Directed.RelBandIsotopic.exists_eqvGen_relCocoreStep (hκ : ∀ w, IsClosed (κ w))
    (hκξ : ∀ w i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ κ w) (hgen : HasGenericPairs I N ξ κ)
    {A B : Set W} (h : Directed.RelBandIsotopic I N ξ A B) :
    ∃ (n m : ℕ) (b₀ : Fin n → ℝ × ℝ → W) (a₀ : Fin m → ℝ × ℝ → W) (b₁ : Fin n → ℝ × ℝ → W)
      (a₁ : Fin m → ℝ × ℝ → W) (e₀ e₁ : ℝ) (w₀ w₁ : ℝ → ℝ),
      IsRelLinkParam I N ξ b₀ a₀ ∧ A = bandSet b₀ ∪ arcSet a₀ ∧ IsRelLinkParam I N ξ b₁ a₁ ∧
      B = bandSet b₁ ∪ arcSet a₁ ∧ IsTaper e₀ w₀ ∧ IsTaper e₁ w₁ ∧
      (∃ v, Disjoint (narrowSet e₀ w₀ b₀ a₀) (κ v)) ∧
      (∃ v, Disjoint (narrowSet e₁ w₁ b₁ a₁) (κ v)) ∧
      Relation.EqvGen (RelCocoreStep I N ξ κ) (narrowSet e₀ w₀ b₀ a₀)
        (narrowSet e₁ w₁ b₁ a₁) := by
  obtain ⟨n, m, b, a, hb, ha, hp, hA, hB⟩ := h
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨v₁, v₂, hdisj, h0, h1⟩ := hgen n m b a hb ha hp
  have hbc : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2 := fun i => (hb i).continuous
  have hac : ∀ j, ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := fun j => (ha j).continuousOn
  have hξ₁₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ κ v₁ ∪ κ v₂ := fun i t ht h =>
    h.elim (hκξ v₁ i t ht) (hκξ v₂ i t ht)
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      a u j (0, t) ∉ κ v₁ ∪ κ v₂ ∧ a u j (1, t) ∉ κ v₁ ∪ κ v₂ := by
    intro u hu j t ht
    obtain ⟨i, i', hi⟩ := (hp u hu).2.2.2.2.2.2.2.1 j
    rw [(hi t ht).1, (hi t ht).2]
    exact ⟨hξ₁₂ i _ ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, hξ₁₂ i' t ht⟩
  obtain ⟨e₀, w₀, ht₀, hd₀⟩ := exists_isTaper_forall_disjoint hbc hac (J := {0})
    isCompact_singleton (fun u hu => (hp u (by rw [mem_singleton_iff.1 hu]; exact hu0)).1.2.1)
    ((hκ v₁).union (hκ v₂))
    (fun u hu => hend u (by rw [mem_singleton_iff.1 hu]; exact hu0))
    (fun u hu => by rw [mem_singleton_iff.1 hu]; exact h0)
  obtain ⟨e₁, w₁, ht₁, hd₁⟩ := exists_isTaper_forall_disjoint hbc hac (J := {1})
    isCompact_singleton (fun u hu => (hp u (by rw [mem_singleton_iff.1 hu]; exact hu1)).1.2.1)
    ((hκ v₁).union (hκ v₂))
    (fun u hu => hend u (by rw [mem_singleton_iff.1 hu]; exact hu1))
    (fun u hu => by rw [mem_singleton_iff.1 hu]; exact h1)
  have hchain := reflTransGen_narrowSet_of_core_disjoint hb ha hp (hκ v₁) (hκ v₂) (hκξ v₁)
    (hκξ v₂) hdisj ht₀ ht₁ (hd₀ 0 rfl) (hd₁ 1 rfl)
  refine ⟨n, m, b 0, a 0, b 1, a 1, e₀, e₁, w₀, w₁, hp 0 hu0, hA, hp 1 hu1, hB, ht₀, ht₁,
    ⟨v₁, (hd₀ 0 rfl).mono_right subset_union_left⟩,
    ⟨v₁, (hd₁ 1 rfl).mono_right subset_union_left⟩, ?_⟩
  have h2 := Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hchain
  exact Relation.EqvGen.mono (fun _ _ hs => hs.elim (fun h => ⟨v₁, h⟩) fun h => ⟨v₂, h⟩) _ _ h2

/-- **Two parametrisations of one link.**  Under the hypotheses of general position and of
junctions, narrowings of two parametrisations of one relative framed link which miss cocores
are joined by a chain of steps. -/
theorem eqvGen_relCocoreStep_of_set_eq (hκ : ∀ w, IsClosed (κ w))
    (hκξ : ∀ w i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ κ w) (hgen : HasGenericPairs I N ξ κ)
    (hjun : HasJunctions I N ξ) {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') {c c' : ℝ} {w w' : ℝ → ℝ}
    (ht : IsTaper c w) (ht' : IsTaper c' w') (hd : ∃ v, Disjoint (narrowSet c w b a) (κ v))
    (hd' : ∃ v, Disjoint (narrowSet c' w' b' a') (κ v)) :
    Relation.EqvGen (RelCocoreStep I N ξ κ) (narrowSet c w b a) (narrowSet c' w' b' a') := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨v', hv'⟩ := hd'
  obtain ⟨Y, hXY, hiso⟩ :=
    hjun n m n' m' b a b' a' c c' w w' (κ v) h h' hL ht ht' (hκ v) hv
  have hYv : Disjoint Y (κ v) := ((isRelLink_diff_iff (hκ v)).1 hXY.isRelLink_snd).2
  obtain ⟨n₂, m₂, β₀, α₀, β₁, α₁, e₀, e₁, x₀, x₁, hβ₀, hX', hβ₁, hY, hT₀, hT₁, -, -, hchain⟩ :=
    hiso.exists_eqvGen_relCocoreStep hκ hκξ hgen
  -- steps inside the links which miss a cocore
  have s2 : RelCocoreStep I N ξ κ Y (narrowSet e₁ x₁ β₁ α₁) := by
    have := hβ₁.relCocoreStep_narrowSet_of_disjoint hκ hT₁ (v := v) (by rwa [← hY])
    rwa [← hY] at this
  have s3 : RelCocoreStep I N ξ κ (narrowSet c' w' b' a') (narrowSet e₀ x₀ β₀ α₀) := by
    have := hβ₀.relCocoreStep_narrowSet_of_disjoint hκ hT₀ (v := v') (by rwa [← hX'])
    rwa [← hX'] at this
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨v, hXY⟩)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ s2)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hchain)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ s3))))

/-- **Isotopic links which miss cocores.**  Let the sets `κ w` be closed, miss the framed
points and be in general position, and suppose that junctions exist.  If two relative framed
links of `N`, each of which misses one of the sets `κ w`, are isotopic in `N`, they are joined by
a finite chain of isotopies of bands, run in one direction or the other, each of which misses
one of the sets `κ w`. -/
theorem Directed.RelIsotopic.eqvGen_relCocoreStep (hκ : ∀ w, IsClosed (κ w))
    (hκξ : ∀ w i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ κ w) (hgen : HasGenericPairs I N ξ κ)
    (hjun : HasJunctions I N ξ) {X Y : Directed.RelLink I N ξ} (h : Directed.RelIsotopic I N ξ X Y)
    (hX : ∃ v, Disjoint X.1 (κ v)) (hY : ∃ v, Disjoint Y.1 (κ v)) :
    Relation.EqvGen (RelCocoreStep I N ξ κ) X.1 Y.1 := by
  -- the statement for all narrowings, of all parametrisations, which miss cocores
  have key : ∀ X Y : Directed.RelLink I N ξ, Directed.RelIsotopic I N ξ X Y →
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (c : ℝ) (w : ℝ → ℝ),
      IsRelLinkParam I N ξ b a → X.1 = bandSet b ∪ arcSet a → IsTaper c w →
      (∃ v, Disjoint (narrowSet c w b a) (κ v)) →
      ∀ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W) (c' : ℝ)
        (w' : ℝ → ℝ), IsRelLinkParam I N ξ b' a' → Y.1 = bandSet b' ∪ arcSet a' →
        IsTaper c' w' → (∃ v, Disjoint (narrowSet c' w' b' a') (κ v)) →
        Relation.EqvGen (RelCocoreStep I N ξ κ) (narrowSet c w b a)
          (narrowSet c' w' b' a') := by
    intro X Y h
    induction h with
    | rel X Y h =>
      intro n m b a c w hp hA ht hd n' m' b' a' c' w' hp' hB ht' hd'
      obtain ⟨n₂, m₂, β₀, α₀, β₁, α₁, e₀, e₁, x₀, x₁, hβ₀, hX', hβ₁, hY', hT₀, hT₁, hn₀, hn₁,
        hchain⟩ := h.exists_eqvGen_relCocoreStep hκ hκξ hgen
      exact Relation.EqvGen.trans _ _ _
        (eqvGen_relCocoreStep_of_set_eq hκ hκξ hgen hjun hp hβ₀ (hA.symm.trans hX') ht hT₀ hd hn₀)
        (Relation.EqvGen.trans _ _ _ hchain
          (eqvGen_relCocoreStep_of_set_eq hκ hκξ hgen hjun hβ₁ hp' (hY'.symm.trans hB) hT₁ ht'
            hn₁ hd'))
    | refl X =>
      intro n m b a c w hp hA ht hd n' m' b' a' c' w' hp' hB ht' hd'
      exact eqvGen_relCocoreStep_of_set_eq hκ hκξ hgen hjun hp hp' (hA.symm.trans hB) ht ht' hd
        hd'
    | symm X Y _ ih =>
      intro n m b a c w hp hA ht hd n' m' b' a' c' w' hp' hB ht' hd'
      exact Relation.EqvGen.symm _ _ (ih n' m' b' a' c' w' hp' hB ht' hd' n m b a c w hp hA ht hd)
    | trans X Y Z _ _ ih₁ ih₂ =>
      intro n m b a c w hp hA ht hd n' m' b' a' c' w' hp' hB ht' hd'
      obtain ⟨ny, my, β, α, hβ, hYeq⟩ := Y.2
      obtain ⟨e, x, hT, hn⟩ := hβ.exists_isTaper_disjoint hκ hκξ hgen
      exact Relation.EqvGen.trans _ _ _
        (ih₁ n m b a c w hp hA ht hd ny my β α e x hβ hYeq hT hn)
        (ih₂ ny my β α e x hβ hYeq hT hn n' m' b' a' c' w' hp' hB ht' hd')
  obtain ⟨n, m, b, a, hp, hXeq⟩ := X.2
  obtain ⟨n', m', b', a', hp', hYeq⟩ := Y.2
  have h1 := key X Y h n m b a 1 (fun _ => 1) hp hXeq isTaper_one
    (by rw [narrowSet_one, ← hXeq]; exact hX) n' m' b' a' 1 (fun _ => 1) hp' hYeq isTaper_one
    (by rw [narrowSet_one, ← hYeq]; exact hY)
  rwa [narrowSet_one, narrowSet_one, ← hXeq, ← hYeq] at h1

/-- **Isotopic links of cocore complements.**  The statement of
`Skein.Directed.RelIsotopic.eqvGen_relCocoreStep` for two relative framed links of `N`, each of
which is a relative framed link of the complement `N \ κ w` of one of the sets `κ w`. -/
theorem Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink (hκ : ∀ w, IsClosed (κ w))
    (hκξ : ∀ w i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ κ w) (hgen : HasGenericPairs I N ξ κ)
    (hjun : HasJunctions I N ξ) {X Y : Directed.RelLink I N ξ} (h : Directed.RelIsotopic I N ξ X Y)
    (hX : ∃ v, Directed.IsRelLink I (N \ κ v) ξ X.1)
    (hY : ∃ v, Directed.IsRelLink I (N \ κ v) ξ Y.1) :
    Relation.EqvGen (fun A B => ∃ w, Directed.RelBandIsotopic I (N \ κ w) ξ A B) X.1 Y.1 :=
  h.eqvGen_relCocoreStep hκ hκξ hgen hjun
    (hX.imp fun v hv => ((isRelLink_diff_iff (hκ v)).1 hv).2)
    (hY.imp fun v hv => ((isRelLink_diff_iff (hκ v)).1 hv).2)

end Skein
