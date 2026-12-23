/-
Helper lemmas for the infinite image of the quantum representations: the link with both pairs
of turn-backs across the bridge is, up to a unit, the round annulus about the hole `1`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFingerBand
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFingerChart
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFingerOff
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFingerUnwrap
import Canon.Lemmas.Skein.Fibred.CoreCover
import Canon.Lemmas.Skein.Fibred.FingerChart
import Canon.Lemmas.Skein.Fibred.FingerCoresFar
import Canon.Lemmas.Skein.Fibred.FingerGraph
import Canon.Lemmas.Skein.Fibred.FingerRetract

/-!
# The finger across the bridge

The fourth link of the full twist of three strands across the bridge of the standard handlebody
has the turn-backs both of the strands `out`, `inn` and of the strands `far`, `inn`
(`Skein.TripleTwist.picAB`).  It has one component: the band about the hole `1` with a thin
finger which runs along the two bands round the hole `0`.  In the chart of the unwrapped
region (`Surface.StandardModel.exists_unwrappedChart`) the core of the link is an arc which is
a graph over one coordinate (`Skein.Fibred.fingerCores_injOn_and_deriv`), so the finger
retracts through cores of framed links (`Skein.Fibred.exists_isCoreFamily_retract`) onto the
core of the band about the hole `1`, and framed links with the same core differ by a power of
`-A³` in the skein module.

## Main statements

* `Skein.Fibred.isCompact_fingerZone`: the zone of the finger in unwrapped coordinates is
  compact.
* `Surface.StandardModel.exists_mk_picAB_eq_smul`: the class of the link with both pairs of
  turn-backs is a multiple of the class of the round annulus about the hole `1`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

/-- The zone of the finger in unwrapped coordinates — the heights `y₀ ≤ p 0 ≤ y₂`, the
positions `-3 s ≤ p 1 ≤ 3 s` across and the depths `0 ≤ p 2 ≤ 4 s`, without the part above
the height `b` at positive positions across — is compact. -/
theorem isCompact_fingerZone (y₀ y₂ s b : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | y₀ ≤ p 0 ∧ p 0 ≤ y₂ ∧ -(3 * s) ≤ p 1 ∧
      p 1 ≤ 3 * s ∧ 0 ≤ p 2 ∧ p 2 ≤ 4 * s ∧ (p 0 ≤ b ∨ p 1 ≤ 0)} := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hbox : IsCompact ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
      Set.pi univ fun i => Icc (![y₀, -(3 * s), 0] i) (![y₂, 3 * s, 4 * s] i)) :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage).2
      (isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const (hc 0)).inter ((isClosed_le (hc 0) continuous_const).inter
      ((isClosed_le continuous_const (hc 1)).inter ((isClosed_le (hc 1) continuous_const).inter
        ((isClosed_le continuous_const (hc 2)).inter ((isClosed_le (hc 2) continuous_const).inter
          ((isClosed_le (hc 0) continuous_const).union
            (isClosed_le (hc 1) continuous_const)))))))
  · rintro p ⟨h1, h2, h3, h4, h5, h6, -⟩ i -
    fin_cases i
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
    · exact ⟨h5, h6⟩

end Skein.Fibred

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ}

/-- **The link with both pairs of turn-backs across the bridge.**  In the setting of the full
twist of three strands across the bridge of the standard handlebody, the framed link which is
the outside part of the three bands together with the picture with the turn-backs both of the
pair `out`, `inn` and of the pair `far`, `inn` is, in the skein module of the neighbourhood of
the handlebody, a multiple of the class of the round annulus about the hole `1`: its one
component is the third band with a thin finger round the hole `0`, and retracting the finger
moves the core of the link, through cores of framed links, to the core of the third band. -/
theorem exists_mk_picAB_eq_smul (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ : ℝ} (hws : 32 * w ≤ 1 / (20 * g)) (hwa : 560 * w ≤ 3 * (1 / (12 * g)))
    (hδ : 1 / (12 * g) < δ) (hδ' : δ ≤ 1 / (10 * g))
    {c : EuclideanSpace ℝ (Fin 3) → handleNbhd hg ε}
    {c' : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)} {O : Set (handleNbhd hg ε)}
    {β : Fin 3 → ℝ × ℝ → handleNbhd hg ε}
    (hS : IsTripleSetting c c' (twistBall (1 / (9 * g)) (4 + ε)) O β (1 / (20 * g)) w δ)
    (hc : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε),
      (c p : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p)
    (hplane : ∀ i, Subtype.val '' Skein.band β i =
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
        starAnnulus (tripleCentre g i)
          (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)))
    (hcore : ∀ (i : Fin 3) (x : ℝ), ∃ σ : ℝ, (β i (x, 0) : EuclideanSpace ℝ (Fin 3)) =
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g i)
          (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)) (σ, 0),
          tripleLevel g i))))
    {K₄ N₂ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hK₄ : (K₄ : Set (handleNbhd hg ε)) = O ∪ c '' picAB (1 / (20 * g)) w (1 / (12 * g)) δ)
    (hN₂ : Subtype.val '' (N₂ : Set (handleNbhd hg ε)) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5))
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ x : R,
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A K₄ =
        x • SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N₂ := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  -- the constants
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (20 * (g : ℝ)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (12 * (g : ℝ)) := ⟨_, rfl⟩
  have hS₀ := hS
  rw [← hs] at hws hS hK₄
  rw [← ha] at hwa hδ hK₄
  have hs0 : 0 < s := hS.s_pos
  have hw0 : 0 < w := hS.w_pos
  have has : a = 5 * s / 3 := by rw [ha, hs]; field_simp; norm_num
  have e2 : (1 : ℝ) / (10 * g) = 2 * s := by rw [hs]; field_simp; norm_num
  have hδ2 : δ ≤ 2 * s := by rw [← e2]; exact hδ'
  have ha0 : 0 < a := by rw [has]; positivity
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hs]; field_simp; norm_num
    have := hS.w_le
    rw [e]
    linarith
  have hplane' : ∀ i, Subtype.val '' Skein.band β i = tripleBand g w i := hplane
  -- the bands of the picture, with their cores
  obtain ⟨n₄, β₄, hpic, hcores⟩ := hS.exists_bands_picAB ha0 hδ hws hwa
  have hb₄ := hpic.isBandFamily
  have hne : Nonempty (Fin n₄) :=
    nonempty_fin_of_cores_picAB hg hε hε' hs ha0 hδ hδ' hS hc hplane' hcores
  -- the third band alone
  obtain ⟨hbF, F, hF, hFN⟩ := exists_framedLink_far_band hg hε hw0 hw100
    hS.isPicture.isBandFamily (hplane' 2) hN₂ R A
  -- the tube chart, the planar chart and the chart of the unwrapped region
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10⟩ := exists_bridgeTubeChart hg
  obtain ⟨Λ, m, Rg, ψ, hΛ, hm, hRo, hIm, hψ, hψl, hfib, hRsup, hRsub, hsign⟩ :=
    Fibred.exists_fingerChart (s := s) (μ := 2 * w) (yB := a / 2) (y₀ := -(a / 2) + 4 * (2 * w))
      (y₁ := 11 * a / 12) (y₁' := a) (y₂ := 8 * s - a / 2 - 4 * (2 * w)) hs0 (by positivity)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨χP, ψP, hZo, hχP, hDo, hψP, hleft, hagree⟩ :=
    exists_unwrappedChart hg hε hε' hs hT1 hT3 hT4 hT5 hT6 hT7 hRo (a := a)
      (y₀ := -(a / 2) + 4 * (2 * w)) (y₂ := 8 * s - a / 2 - 4 * (2 * w)) (by linarith)
      (by linarith) (by linarith) hRsub
  set Z : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (p 0, p 1) ∈ Rg ∧ -s < p 2 ∧ p 2 < 5 * s ∧ χP p ∈ handleNbhd hg ε} with hZdef
  set Zc : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | -(a / 2) + 16 * w ≤ p 0 ∧ p 0 ≤ 8 * s - a / 2 - 16 * w ∧ -(3 * s) ≤ p 1 ∧
      p 1 ≤ 3 * s ∧ 0 ≤ p 2 ∧ p 2 ≤ 4 * s ∧ (p 0 ≤ 11 * a / 12 ∨ p 1 ≤ 0)} with hZcdef
  have hZsub : ∀ p ∈ Z, -(a / 2) + 4 * (2 * w) < p 0 ∧ p 0 < 8 * s - a / 2 - 4 * (2 * w) :=
    fun p hp => ⟨(hRsub _ hp.1).1, (hRsub _ hp.1).2.1⟩
  have hleft' : ∀ p ∈ Z, ψP (χP p) = p := fun p hp => hleft p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hZcR : ∀ p ∈ Zc, (p 0, p 1) ∈ Rg := fun p hp =>
    hRsup (p 0) (p 1) (by linarith [hp.1]) (by linarith [hp.2.1]) hp.2.2.1
      (hp.2.2.2.2.2.2.imp (fun h => ⟨h, hp.2.2.2.1⟩) id)
  have hZcZ : Zc ⊆ Z := fun p hp =>
    ⟨hZcR p hp, by linarith [hp.2.2.2.2.1], by linarith [hp.2.2.2.2.2.1],
      (hagree p (hZcR p hp)).2.2 hp.2.2.2.2.1 hp.2.2.2.2.2.1⟩
  have hZd : ∀ r ∈ Rg, ∀ x : ℝ, 0 ≤ x → x ≤ 4 * s →
      (!₂[r.1, r.2, x] : EuclideanSpace ℝ (Fin 3)) ∈ Z := by
    intro r hr x hx0 hx4
    have hr' : (((!₂[r.1, r.2, x] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[r.1, r.2, x] : EuclideanSpace ℝ (Fin 3)) 1) : ℝ × ℝ) ∈ Rg := hr
    have e2 : (!₂[r.1, r.2, x] : EuclideanSpace ℝ (Fin 3)) 2 = x := rfl
    exact ⟨hr', by rw [e2]; linarith, by rw [e2]; linarith,
      (hagree _ hr').2.2 (by rw [e2]; exact hx0) (by rw [e2]; exact hx4)⟩
  -- the calculus of the cores of the finger
  obtain ⟨hFinj, hFrange, hFbd, hFder⟩ := Fibred.fingerCores_injOn_and_deriv (μ := 2 * w)
    (P := 8 * s) (by positivity) (by linarith) has rfl hΛ hsign
  have hfar : ∀ y ∈ Ioo (-(a / 2) + 4 * (2 * w)) (8 * s - a / 2 - 4 * (2 * w)),
      0 < fderiv ℝ Λ (y, 3 * s) (1, 0) := fun y hy =>
    (hsign y (3 * s) hy.1 hy.2 (by linarith) le_rfl).1
      (by rw [abs_of_pos (by positivity)]; linarith)
  have hc₄ : Fibred.IsCoreSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      fun i t => (β₄ i (t, 0) : EuclideanSpace ℝ (Fin 3)) :=
    (Fibred.isCoreSystem_of_isBandFamily hb₄).subtype_val
  have hcoreZ : ∀ i t, (β₄ i (t, 0) : EuclideanSpace ℝ (Fin 3)) ∈ χP '' Z →
      ψP (β₄ i (t, 0) : EuclideanSpace ℝ (Fin 3)) ∈ Fibred.fingerCores s (2 * w) a (8 * s) := by
    rintro i t ⟨p, hp, hpx⟩
    rw [← hpx, hleft' p hp]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hRsub _ hp.1
    have h1' : -(a / 2) + 4 * (2 * w) < p 0 := h1
    have h2' : p 0 < 8 * s - a / 2 - 4 * (2 * w) := h2
    have hag := hagree p hp.1
    refine mem_fingerCores_of_core hg hs ha hws hwa hδ hδ' hS hc hcore hT2 hT3 hT6 hT7
      hT8 (hT9 w) (hT10 w) hcores (by linarith) (by linarith) h3 h4 hp.2.1 hp.2.2.1
      (x := β₄ i (t, 0)) ?_ ⟨i, t, rfl⟩
    rcases lt_or_ge (p 0) a with h | h
    · exact Or.inl ⟨h, by rw [← hpx]; exact hag.1 h⟩
    · exact Or.inr ⟨h5 h, by rw [← hpx]; exact hag.2.1 (h5 h)⟩
  have hout : ∀ p ∈ Fibred.fingerCores s (2 * w) a (8 * s), p ∈ Z → p ∉ Zc →
      p 1 = 3 * s ∧ p 2 = 0 := by
    intro p hpF hpZ hpc
    obtain ⟨b1, b2, b3, b4⟩ := hFbd p hpF
    refine Fibred.eq_far_of_mem_fingerCores hs0 (by positivity) (by linarith) (by linarith)
      (by linarith) hpF ?_
    by_contra hcon
    rw [not_or, not_or, not_lt, not_lt] at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    refine hpc ⟨by linarith, by linarith, b1, b2, b3, b4, ?_⟩
    by_cases h : p 0 ≤ 11 * a / 12
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra h'
      exact c3 ⟨not_le.1 h, not_le.1 h'⟩
  -- the retraction of the finger
  obtain ⟨C, hC, hC0, hCmove, hC1⟩ := Fibred.exists_isCoreFamily_retract hc₄ hΛ hm hIm hψ hψl
    hfib hZo (fun p hp => hp.1) hχP hDo hψP hleft' hZd hfar hcoreZ
    (fun p hpF hpZ => ⟨(hZsub p hpZ).1, (hZsub p hpZ).2, (hFbd p hpF).2.2.1, (hFbd p hpF).2.2.2⟩)
    (fun p hp q hq hpZ hqZ h => hFinj ⟨hp, hZsub p hpZ⟩ ⟨hq, hZsub q hqZ⟩ h)
    (fun p hp hpZ => (hFrange p hp (hZsub p hpZ).1 (hZsub p hpZ).2).imp id fun ⟨y, hy, hyΛ⟩ =>
      ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        hRsup y (3 * s) (by linarith [hy.1]) (by linarith [hy.2]) (by linarith)
          (Or.inl ⟨by linarith [hy.2], le_rfl⟩), hyΛ⟩)
    (fun γ t hγ hγ' hev => hFder γ t hγ hγ' (hev.mono fun r hr => ⟨hr.1, hZsub _ hr.2⟩))
    (Fibred.isCompact_fingerZone _ _ _ _) hZcZ hout
  -- the family stays in the neighbourhood of the handlebody
  have hCU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, C u i t ∈ handleNbhd hg ε := by
    intro u _ i t
    rcases hCmove u i t with ⟨p, hp, hpe⟩ | h
    · rw [← hpe]
      exact hp.2.2.2
    · rw [h]
      exact (β₄ i (t, 0)).2
  have h0 : (⋃ i, range fun t => (β₄ i (t, 0) : EuclideanSpace ℝ (Fin 3))) =
      ⋃ j, range (C 0 j) := by rw [hC0]
  -- the retracted cores lie on the core of the third band
  have hfarcore : ∀ i t, ∃ x, C 1 i t = (β 2 (x, 0) : EuclideanSpace ℝ (Fin 3)) := by
    intro i t
    rcases hC1 i t with ⟨h1, h2⟩ | ⟨y, hy, hyR, h1⟩
    · obtain ⟨x, hx⟩ := exists_far_core_of_core hg hs ha hws hwa hδ hδ' hS hc hcore hT2
        hT3 (hT9 w) (hT10 w) hcores (x := β₄ i (t, 0)) ⟨i, t, rfl⟩ (by
          intro p q1 q2 q3 q4 q5 q6
          have hpZc : (p 0 ≤ 11 * a / 12 ∨ p 1 ≤ 0) → p ∈ Zc := fun h =>
            ⟨q1, q2, q3, q4, q5, q6, h⟩
          refine ⟨fun h hxp => h2 ⟨p, hpZc (Or.inl h), ?_⟩,
            fun h hxp => h2 ⟨p, hpZc (Or.inr h), ?_⟩⟩
          · rw [(hagree p (hZcR p (hpZc (Or.inl h)))).1 (by linarith), hxp]
          · rw [(hagree p (hZcR p (hpZc (Or.inr h)))).2.1 (by linarith), hxp])
      exact ⟨x, by rw [h1, hx]⟩
    · obtain ⟨h3, h4, h5, h6, h7⟩ := hRsub _ hyR
      have hya : y < a := by
        by_contra hcon
        have h8 : 3 * s < 2 * s / 3 := h7 (not_lt.1 hcon)
        linarith
      have hyδ : |y| ≤ δ := abs_le.2 ⟨by linarith [hy.1], by linarith⟩
      obtain ⟨x, hx⟩ := exists_core_eq_chart_farPos hg hε hε' hδ' hS₀ hc hplane' hyδ
      rw [← hs] at hx
      have hmem : pt y (farPos s) ∈ cyl (Icc (-δ) δ) (16 * s) := by
        refine ⟨abs_le.1 hyδ, ?_⟩
        rw [cx_pt, norm_farPos hs0.le]
        linarith
      have hpt : pt y (farPos s) = (!₂[y, 3 * s, 0] : EuclideanSpace ℝ (Fin 3)) := by
        ext j
        fin_cases j <;> simp [pt, farPos]
      have hyR' : (((!₂[y, 3 * s, 0] : EuclideanSpace ℝ (Fin 3)) 0,
          (!₂[y, 3 * s, 0] : EuclideanSpace ℝ (Fin 3)) 1) : ℝ × ℝ) ∈ Rg := hyR
      refine ⟨x, ?_⟩
      rw [h1, (hagree _ hyR').1 hya, hx, hc _ (hS.subset hmem), hpt]
  have hcF : Fibred.IsCoreSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      fun (_ : Fin 1) t => (β 2 (t, 0) : EuclideanSpace ℝ (Fin 3)) :=
    (Fibred.isCoreSystem_of_isBandFamily hbF).subtype_val
  have h1 : (⋃ _ : Fin 1, range fun t => (β 2 (t, 0) : EuclideanSpace ℝ (Fin 3))) =
      ⋃ j, range (C 1 j) := by
    refine (Fibred.IsCoreSystem.iUnion_range_eq_of_subset hcF (hC.2 1 ⟨zero_le_one, le_rfl⟩)
      ?_ ?_).symm
    · intro x hx
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨x', hx'⟩ := hfarcore j t
      exact mem_iUnion.2 ⟨0, x', hx'.symm⟩
    · intro _
      obtain ⟨j⟩ := hne
      obtain ⟨x', hx'⟩ := hfarcore j 0
      exact ⟨j, 0, x', hx'.symm⟩
  -- the classes
  obtain ⟨k, hk⟩ := Fibred.exists_zpow_smul_mk_eq_of_isCoreFamily_opens
    ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) (by simp) R A hb₄ hbF hC
    hCU h0 h1 (hK₄.trans hpic.bandSet_eq.symm) hF
  refine ⟨(((-(A ^ 3)) ^ (-k) : Rˣ) : R), ?_⟩
  rw [← hFN, hk, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul]

end Surface.StandardModel
