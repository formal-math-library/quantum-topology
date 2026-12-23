/-
The relative Kauffman skein module of the cylinder: the shells of a family of coned links.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Shell

/-!
# Shells of families of coned links

The shells of the members of a family of coned relative links of the cylinder, along one motion
of the framed points, form a family of relative links for the framed points at the end of the
motion; so do the shells of one coned link for a family of time functions.  In both cases the
parameter of the family is first clamped into the unit interval by a smooth step, so that the
shell rectangles are defined and smooth for every real value of the parameter.

## Main statements

* `Skein.RelKauffmanCylinder.exists_ends_of_isRelFamily`: the rectangles of a family of relative
  links begin and end at the same framed points throughout the family.
* `Skein.RelKauffmanCylinder.relIsotopic_shellSet`: the shells of the two ends of a family of
  coned links are isotopic.
* `Skein.RelKauffmanCylinder.relIsotopic_shellSet_time`: the shells of one coned link for the
  two ends of a family of time functions are isotopic.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The ends of the rectangles of a family -/

/-- The corner `a u j (s, 0)` of a rectangle of a family of relative links is the centre of the
same framed point for all parameters `u` in `[0, 1]`: it depends continuously on `u` and the
centres of the framed points are finite in number. -/
theorem centre_eq_of_isRelFamily {k m : ℕ} {ξ : Fin k → ℝ → E3} {a : ℝ → Fin m → ℝ × ℝ → E3}
    {j : Fin m}
    (ha : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : ∀ u ∈ Icc (0 : ℝ) 1, ∃ i, a u j (s, 0) = ξ i 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a u j (s, 0) = a 0 j (s, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcont : ContinuousOn (fun v : ℝ => a v j (s, 0)) (Icc 0 1) :=
    ha.continuousOn.comp (f := fun v : ℝ => ((v, s, 0) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun v _ => ⟨mem_univ _, hs, h0⟩
  have hmaps : MapsTo (fun v : ℝ => a v j (s, 0)) (Icc 0 1) (range fun i => ξ i 0) :=
    fun v hv => by
      obtain ⟨i, hi⟩ := hc v hv
      exact ⟨i, hi.symm⟩
  exact isPreconnected_Icc.constant_of_mapsTo (finite_range fun i => ξ i 0).isDiscrete hcont hmaps
    hu ⟨le_rfl, zero_le_one⟩

/-- **The rectangles of a family of relative links begin and end at the same framed points
throughout the family.** -/
theorem exists_ends_of_isRelFamily {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {b : ℝ → Fin n → ℝ × ℝ → E3}
    {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) :
    ∃ i₀ i₁ : Fin m → Fin k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      a u j (0, t) = ξ (i₀ j) (-t) ∧ a u j (1, t) = ξ (i₁ j) t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hends := fun u hu => (h.2.2 u hu).2.2.2.2.2.2.2.1
  choose i₀ i₁ hi using hends 0 hu0
  refine ⟨i₀, i₁, fun u hu j t ht => ?_⟩
  obtain ⟨i, i', hii⟩ := hends u hu j
  have e0 : a u j (0, 0) = a 0 j (0, 0) :=
    centre_eq_of_isRelFamily (h.2.1 j) hu0 (fun v hv => by
      obtain ⟨l, l', hl⟩ := hends v hv j
      exact ⟨l, by simpa using (hl 0 h0).1⟩) hu
  have e1 : a u j (1, 0) = a 0 j (1, 0) :=
    centre_eq_of_isRelFamily (h.2.1 j) ⟨zero_le_one, le_rfl⟩ (fun v hv => by
      obtain ⟨l', l, hl⟩ := hends v hv j
      exact ⟨l, (hl 0 h0).2⟩) hu
  rw [(hii 0 h0).1, (hi j 0 h0).1, neg_zero] at e0
  rw [(hii 0 h0).2, (hi j 0 h0).2] at e1
  rw [(hii t ht).1, (hii t ht).2, (hξ.2.2.1 _ _ 0 h0 0 h0 e0).1, (hξ.2.2.1 _ _ 0 h0 0 h0 e1).1]
  exact ⟨rfl, rfl⟩

/-! ## The shells of a family -/

/-- The smooth step clamping the parameter of a family takes its values in `[0, 1]`. -/
theorem smoothTransition_mem (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

/-- **The shells of a coned family form a family.** -/
theorem relIsotopic_shellSet {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ}
    {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {L L' : Set E3}
    (h : ConedStep (P g₀) ε L L') :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (P g₁) (shellSet P ρ g L) (shellSet P ρ g L') := by
  obtain ⟨n, m, b, a, hfam, hc, rfl, rfl⟩ := h
  have hκ := hg.radius
  have hg₀ : g₀ ∈ Icc (0 : ℝ) 1 := hg.inner ρ (by linarith) ▸ hg.mem ρ
  obtain ⟨i₀, i₁, hi⟩ := exists_ends_of_isRelFamily (hP.framed g₀ hg₀) hfam
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, IsShellData P ρ κ g g₀ g₁ ε (b u) (a u) i₀ i₁ := fun u hu =>
    ⟨hP, hg, hε, hfam.2.2 u hu, hc u hu, fun j t ht => (hi u hu j t ht).1,
      fun j t ht => (hi u hu j t ht).2⟩
  have hθs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (Real.smoothTransition q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨n, m, fun u i p => homothety ρ (b (Real.smoothTransition u) i p),
    fun u j => shellRect P ρ g (i₀ j) (i₁ j) (a (Real.smoothTransition u) j),
    fun i => ((contDiff_homothety ρ).comp ((hfam.1 i).comp hθs)).contMDiff, fun j => ?_,
    fun u _ => (hd _ (smoothTransition_mem u)).isRelLinkParam_shell, ?_, ?_⟩
  · refine ContDiffOn.contMDiffOn ?_
    refine (contDiffOn_shellRect hP hκ.1 hε (g := fun _ : ℝ => g)
      (hg.contDiff.comp contDiff_snd) (fun _ r hr => hg.inner r (by linarith))
      (a := fun q => a (Real.smoothTransition q) j)
      ((hfam.2.1 j).comp hθs.contDiffOn fun q hq => ⟨mem_univ _, hq.2⟩)
      (fun q => (hd _ (smoothTransition_mem q)).coned_zero j)
      (fun q => (hd _ (smoothTransition_mem q)).coned_one j)).mono ?_
    exact fun q hq => ⟨mem_univ _, mem_univ _, hq.2.2⟩
  · have e := (hd 0 ⟨le_rfl, zero_le_one⟩).bandSet_union_arcSet_shell
    simp only [Real.smoothTransition.zero]
    exact e.symm
  · have e := (hd 1 ⟨zero_le_one, le_rfl⟩).bandSet_union_arcSet_shell
    simp only [Real.smoothTransition.one]
    exact e.symm

/-- **The shells of one coned link for a family of time functions form a family.** -/
theorem relIsotopic_shellSet_time {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P)
    {ρ κ g₀ g₁ : ℝ} {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2)
    (hg : ∀ v ∈ Icc (0 : ℝ) 1, IsShellTime ρ κ (G v) g₀ g₁) {ε : ℝ} (hε : 0 < ε) {L : Set E3}
    (hL : IsConedLink (P g₀) ε L) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (P g₁) (shellSet P ρ (G 0) L) (shellSet P ρ (G 1) L) := by
  obtain ⟨n, m, b, a, hp, hc, rfl⟩ := hL
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hκ := (hg 0 hu0).radius
  obtain ⟨i₀, i₁, hd0⟩ := exists_isShellData hP (hg 0 hu0) hε hp hc
  have hd : ∀ v ∈ Icc (0 : ℝ) 1, IsShellData P ρ κ (G v) g₀ g₁ ε b a i₀ i₁ := fun v hv =>
    ⟨hP, hg v hv, hε, hp, hc, hd0.start, hd0.finish⟩
  have hθs : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Real.smoothTransition q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨n, m, fun _ i p => homothety ρ (b i p),
    fun v j => shellRect P ρ (G (Real.smoothTransition v)) (i₀ j) (i₁ j) (a j),
    fun i => ((contDiff_homothety ρ).comp ((hp.1.1 i).contDiff.comp contDiff_snd)).contMDiff,
    fun j => ?_, fun v _ => (hd _ (smoothTransition_mem v)).isRelLinkParam_shell, ?_, ?_⟩
  · refine ContDiffOn.contMDiffOn ?_
    refine (contDiffOn_shellRect hP hκ.1 hε (g := fun q : ℝ => G (Real.smoothTransition q))
      (hG.comp hθs) (fun q r hr => (hg _ (smoothTransition_mem q)).inner r (by linarith))
      (a := fun _ => a j)
      ((hp.2.2.1 j).contDiffOn.comp contDiff_snd.contDiffOn fun _ hq => hq.2)
      (fun _ => hd0.coned_zero j) (fun _ => hd0.coned_one j)).mono ?_
    exact fun q hq => ⟨mem_univ _, mem_univ _, hq.2.2⟩
  · have e := (hd 0 hu0).bandSet_union_arcSet_shell
    simp only [Real.smoothTransition.zero]
    exact e.symm
  · have e := (hd 1 ⟨zero_le_one, le_rfl⟩).bandSet_union_arcSet_shell
    simp only [Real.smoothTransition.one]
    exact e.symm

end RelKauffmanCylinder

end Skein
