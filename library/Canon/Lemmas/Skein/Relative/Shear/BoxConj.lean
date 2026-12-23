/-
Diffeomorphisms of a manifold with corners from maps of `ℝ³` read in a corner box chart.
-/
import Canon.Lemmas.Skein.Relative.Rails.Defs
import Canon.Lemmas.Manifold.ConjOn

/-!
# Maps of `ℝ³` read in a corner box chart

A corner box chart (`Skein.IsCornerBoxChart`) identifies an open subset `N` of a manifold with
corners `W` with the part of the corner region of `ℝ³` inside an open box.  A map `T` of `ℝ³`
which is the identity outside a compact subset of the box and preserves the corner region acts on
`W`: on `N` it is `T` read in the chart, elsewhere the identity (`Function.conjOn`).

## Main results

* `Skein.IsCornerBoxChart.contMDiff_conjOn`: a smooth family of such maps acts smoothly.
* `Skein.IsBoxFamily K T`: the maps `T u` form a smooth family of diffeomorphisms of `ℝ³`
  starting at the identity, supported in `K` and preserving the corner region.
* `Skein.IsCornerBoxChart.exists_diffeomorph_family`: a box family supported in a compact
  subset of the box gives a family of diffeomorphisms of `W`, smooth together with the family
  of the inverses.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein.IsCornerBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Ψ : ℝ × ℝ × ℝ → W} {Φ : W → ℝ × ℝ × ℝ} {a b : ℝ × ℝ × ℝ} {N : Set W}

/-- The corner region is closed. -/
theorem _root_.Skein.isClosed_cornerRegion : IsClosed cornerRegion :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const (continuous_fst.comp continuous_snd))

/-- A map of `ℝ³` which is the identity outside a subset `K` of the box, is injective and
preserves the corner region maps the model region of a corner box chart into itself. -/
theorem _root_.Skein.mapsTo_openBox_inter_cornerRegion {K : Set (ℝ × ℝ × ℝ)}
    (hKb : K ⊆ openBox a b) {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hinj : Injective T)
    (hsupp : ∀ q, q ∉ K → T q = q) (hcorner : ∀ q, q ∈ cornerRegion → T q ∈ cornerRegion) :
    MapsTo T (openBox a b ∩ cornerRegion) (openBox a b ∩ cornerRegion) := by
  intro q hq
  refine ⟨?_, hcorner q hq.2⟩
  by_cases hqK : q ∈ K
  · by_contra hT
    have h1 : T (T q) = T q := hsupp _ fun h => hT (hKb h)
    rw [hinj h1] at hT
    exact hT hq.1
  · rw [hsupp q hqK]
    exact hq.1

variable [T2Space W]

/-- **Smooth families of maps read in a corner box chart.**  A smooth family of maps of `ℝ³`,
each the identity outside a compact subset `K` of the box and mapping the model region into
itself, acts on `W` smoothly in the parameter and the point together. -/
theorem contMDiff_conjOn (h : IsCornerBoxChart I Ψ Φ a b N) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hKb : K ⊆ openBox a b) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {G : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiff ℝ ∞ fun z : P × ℝ × ℝ × ℝ => G z.1 z.2)
    (hGV : ∀ u, MapsTo (G u) (openBox a b ∩ cornerRegion) (openBox a b ∩ cornerRegion))
    (hsupp : ∀ u q, q ∉ K → G u q = q) :
    ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun z : P × W => conjOn N Φ Ψ (G z.1) z.2 := by
  have hC : IsClosed (Ψ '' (K ∩ cornerRegion)) :=
    ((hK.inter_right isClosed_cornerRegion).image_of_continuousOn
      (h.contMDiffOn_symm.continuousOn.mono fun q hq => ⟨hKb hq.1, hq.2⟩)).isClosed
  have hCN : Ψ '' (K ∩ cornerRegion) ⊆ N := by
    rintro _ ⟨q, hq, rfl⟩
    exact h.mapsTo_symm ⟨hKb hq.1, hq.2⟩
  intro z
  by_cases hz : z.2 ∈ N
  · have hopen : IsOpen ((univ : Set P) ×ˢ N) := isOpen_univ.prod h.isOpen
    have h1 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × ℝ × ℝ × ℝ) ∞
        (fun w : P × W => (w.1, Φ w.2)) (univ ×ˢ N) :=
      contMDiffOn_fst.prodMk_space (h.contMDiffOn.comp contMDiffOn_snd fun w hw => hw.2)
    have h2 : ContMDiffOn (𝓘(ℝ, P).prod I) I ∞ (fun w : P × W => Ψ (G w.1 (Φ w.2)))
        (univ ×ˢ N) :=
      h.contMDiffOn_symm.comp (hG.contMDiff.comp_contMDiffOn h1)
        fun w hw => hGV w.1 (h.mapsTo hw.2)
    refine (h2.contMDiffAt (hopen.mem_nhds ⟨mem_univ _, hz⟩)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨mem_univ _, hz⟩] with w hw
    exact conjOn_of_mem hw.2
  · have hopen : IsOpen ((univ : Set P) ×ˢ (Ψ '' (K ∩ cornerRegion))ᶜ) :=
      isOpen_univ.prod hC.isOpen_compl
    have hmem : z ∈ (univ : Set P) ×ˢ (Ψ '' (K ∩ cornerRegion))ᶜ :=
      ⟨mem_univ _, fun hzC => hz (hCN hzC)⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with w hw
    refine conjOn_eq_self (fun q hq => h.left_inv q hq) fun hwN => hsupp _ _ fun hK' => hw.2 ?_
    exact ⟨Φ w.2, ⟨hK', (h.mapsTo hwN).2⟩, h.left_inv _ hwN⟩

/-- The maps `T u` of `ℝ³`, `u` real, form a *box family* supported in `K`: together they are
a diffeomorphism `(u, q) ↦ (u, T u q)` of `ℝ × ℝ³`, so that each `T u` is a diffeomorphism of
`ℝ³` which depends smoothly on `u` jointly with the point, and so does its inverse; each `T u`
is the identity outside `K` and preserves the corner region and its complement, and `T 0` is the
identity. -/
structure _root_.Skein.IsBoxFamily (K : Set (ℝ × ℝ × ℝ)) (T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    Prop where
  /-- The maps of a box family form a diffeomorphism of `ℝ × ℝ³` over the parameter. -/
  exists_diffeomorph :
    ∃ φ : (ℝ × ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ × ℝ),
      ∀ z, φ z = (z.1, T z.1 z.2)
  /-- The maps of a box family fix the points outside the support. -/
  eq_self_of_notMem : ∀ u q, q ∉ K → T u q = q
  /-- The maps of a box family preserve the corner region and its complement. -/
  mem_cornerRegion_iff : ∀ u q, T u q ∈ cornerRegion ↔ q ∈ cornerRegion
  /-- A box family starts at the identity. -/
  apply_zero : ∀ q, T 0 q = q

/-- A box family is smooth in the parameter and the point together. -/
theorem _root_.Skein.IsBoxFamily.contDiff {K : Set (ℝ × ℝ × ℝ)}
    {T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : IsBoxFamily K T) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => T z.1 z.2 := by
  obtain ⟨φ, hφ⟩ := hT.exists_diffeomorph
  have h : (fun z : ℝ × ℝ × ℝ × ℝ => T z.1 z.2) = fun z => (φ z).2 := by
    funext z
    rw [hφ z]
  rw [h]
  exact contDiff_snd.comp φ.contMDiff.contDiff

/-- The inverses of the maps of a box family are smooth in the parameter and the point
together. -/
theorem _root_.Skein.IsBoxFamily.exists_inverse {K : Set (ℝ × ℝ × ℝ)}
    {T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : IsBoxFamily K T) :
    ∃ S : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => S z.1 z.2) ∧
      (∀ u q, S u (T u q) = q) ∧ ∀ u q, T u (S u q) = q := by
  obtain ⟨φ, hφ⟩ := hT.exists_diffeomorph
  have hfst : ∀ z, (φ.symm z).1 = z.1 := by
    intro z
    have h := congrArg Prod.fst (hφ (φ.symm z))
    rw [φ.apply_symm_apply] at h
    exact h.symm
  refine ⟨fun u q => (φ.symm (u, q)).2, contDiff_snd.comp φ.symm.contMDiff.contDiff,
    fun u q => ?_, fun u q => ?_⟩
  · have h : φ.symm (u, T u q) = (u, q) := by
      rw [← φ.symm_apply_apply (u, q), hφ]
    exact congrArg Prod.snd h
  · have h := congrArg Prod.snd (hφ (φ.symm (u, q)))
    rw [φ.apply_symm_apply, hfst] at h
    exact h.symm

/-- A box family supported in `K` is supported in every larger set. -/
theorem _root_.Skein.IsBoxFamily.mono {K K' : Set (ℝ × ℝ × ℝ)}
    {T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : IsBoxFamily K T) (hK : K ⊆ K') : IsBoxFamily K' T :=
  ⟨hT.exists_diffeomorph, fun u q hq => hT.eq_self_of_notMem u q fun h => hq (hK h),
    hT.mem_cornerRegion_iff, hT.apply_zero⟩

/-- The composition of two box families supported in `K` is a box family supported in `K`. -/
theorem _root_.Skein.IsBoxFamily.comp {K : Set (ℝ × ℝ × ℝ)}
    {T T' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : IsBoxFamily K T) (hT' : IsBoxFamily K T') :
    IsBoxFamily K fun u q => T' u (T u q) where
  exists_diffeomorph := by
    obtain ⟨φ, hφ⟩ := hT.exists_diffeomorph
    obtain ⟨φ', hφ'⟩ := hT'.exists_diffeomorph
    exact ⟨φ.trans φ', fun z => by rw [Diffeomorph.coe_trans, comp_apply, hφ, hφ']⟩
  eq_self_of_notMem u q hq := by
    rw [hT.eq_self_of_notMem u q hq, hT'.eq_self_of_notMem u q hq]
  mem_cornerRegion_iff u q :=
    (hT'.mem_cornerRegion_iff u _).trans (hT.mem_cornerRegion_iff u q)
  apply_zero q := by rw [hT.apply_zero, hT'.apply_zero]

/-- The maps of a box family are injective. -/
theorem _root_.Skein.IsBoxFamily.injective {K : Set (ℝ × ℝ × ℝ)}
    {T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : IsBoxFamily K T) (u : ℝ) : Injective (T u) := by
  obtain ⟨S, -, hST, -⟩ := hT.exists_inverse
  exact LeftInverse.injective (hST u)

/-- The maps of a box family supported in a subset of the box map the model region of a corner
box chart into itself. -/
theorem _root_.Skein.IsBoxFamily.mapsTo {K : Set (ℝ × ℝ × ℝ)}
    {T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : IsBoxFamily K T) (hKb : K ⊆ openBox a b) (u : ℝ) :
    MapsTo (T u) (openBox a b ∩ cornerRegion) (openBox a b ∩ cornerRegion) :=
  mapsTo_openBox_inter_cornerRegion hKb (hT.injective u) (hT.eq_self_of_notMem u)
    fun q hq => (hT.mem_cornerRegion_iff u q).2 hq

/-- **Diffeomorphisms read in a corner box chart.**  A box family of maps of `ℝ³` supported in
a compact subset `K` of the box, read in the chart, is a family of diffeomorphisms of `W` which
starts at the identity and is smooth in the parameter and the point together, as is the family
of the inverses; the diffeomorphisms are the identity outside the domain of the chart. -/
theorem exists_diffeomorph_family (h : IsCornerBoxChart I Ψ Φ a b N) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hKb : K ⊆ openBox a b) {T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT : IsBoxFamily K T) :
    ∃ Θ : ℝ → W ≃ₘ⟮I, I⟯ W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Θ z.1 z.2) ∧
      (∀ u, ∀ w ∈ N, Θ u w = Ψ (T u (Φ w))) ∧ (∀ u w, w ∉ N → Θ u w = w) ∧ (∀ w, Θ 0 w = w) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => (Θ z.1).symm z.2) := by
  obtain ⟨S, hS, hST, hTS⟩ := hT.exists_inverse
  have hsupp := hT.eq_self_of_notMem
  have hsupp' : ∀ u q, q ∉ K → S u q = q := fun u q hq => by
    have h1 := hST u q
    rwa [hsupp u q hq] at h1
  have hTV := hT.mapsTo hKb
  have hSV : ∀ u, MapsTo (S u) (openBox a b ∩ cornerRegion) (openBox a b ∩ cornerRegion) :=
    fun u => mapsTo_openBox_inter_cornerRegion hKb (LeftInverse.injective (hTS u)) (hsupp' u)
      fun q hq => (hT.mem_cornerRegion_iff u _).1 (by rwa [hTS])
  have hfwd := h.contMDiff_conjOn hK hKb hT.contDiff hTV hsupp
  have hbwd := h.contMDiff_conjOn hK hKb hS hSV hsupp'
  refine ⟨fun u =>
    { toFun := conjOn N Φ Ψ (T u)
      invFun := conjOn N Φ Ψ (S u)
      left_inv := conjOn_conjOn h.mapsTo h.mapsTo_symm (hTV u) (fun w hw => h.left_inv w hw)
        (fun q hq => h.right_inv q hq) fun q _ => hST u q
      right_inv := conjOn_conjOn h.mapsTo h.mapsTo_symm (hSV u) (fun w hw => h.left_inv w hw)
        (fun q hq => h.right_inv q hq) fun q _ => hTS u q
      contMDiff_toFun := hfwd.comp (contMDiff_const.prodMk contMDiff_id :
        ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun w : W => (u, w))
      contMDiff_invFun := hbwd.comp (contMDiff_const.prodMk contMDiff_id :
        ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun w : W => (u, w)) }, hfwd,
    fun u w hw => conjOn_of_mem hw, fun u w hw => conjOn_of_notMem hw, fun w => ?_, hbwd⟩
  exact conjOn_eq_self (fun q hq => h.left_inv q hq) fun _ => hT.apply_zero _

end Skein.IsCornerBoxChart
