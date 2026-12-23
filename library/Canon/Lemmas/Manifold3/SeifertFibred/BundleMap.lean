import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.Manifold3.SeifertFibred.RoundTubes
import Canon.Lemmas.Manifold3.SeifertFibred.Section

/-!
# The map of circle bundles over a map of spaces of fibres

In round tubes through a section the unit of the circle coordinate is on the section, so two
such tubes differ on a common fibre only by the direction of the circle, and the direction is
fixed by an orientation. Over a homeomorphism of the spaces of fibres and two sections this gives
one map of the regular parts that carries positive tubes to positive tubes.

* `Manifold3.SeifertFibration.IsNormalDisc`: a disc of round fibres through a section.
* `Manifold3.SeifertFibration.exists_bundleMap`: the map.
-/

open Set Filter Topology
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- A disc of regular fibres over `R` in a round tube, with the section `s` at the unit of the
circle. -/
structure SeifertFibration.IsNormalDisc (S : SeifertFibration M) (T : Set (ℂ × Circle → M))
    (R : Set (Quotient S.fibres)) (s : Quotient S.fibres → M) (ψ : ℂ × Circle → M)
    (j : ℂ → Quotient S.fibres) : Prop extends S.IsRegularDisc ψ j where
  /-- The disc lies in `R`. -/
  subset : range j ⊆ R
  /-- The unit of the circle is on the section. -/
  apply_one : ∀ v, ψ (v, 1) = s (j v)
  /-- The fibres are read in round tubes. -/
  round : ∀ v, ∃ φ ∈ T, ∃ (a : ℂ × Circle) (ε : ℤ),
    (ε = 1 ∨ ε = -1) ∧ ∀ u, φ (a.1, a.2 * u ^ ε) = ψ (v, u)

variable {T : Set (ℂ × Circle → M)} {R : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}
  {ψ χ : ℂ × Circle → M} {i j : ℂ → Quotient S.fibres}

/-- A disc of regular fibres with a moved base and shifted circles. -/
theorem SeifertFibration.IsRegularDisc.reparam (h : S.IsRegularDisc ψ j) {d : ℂ → ℂ}
    (hd : IsOpenEmbedding d) {g : ℂ → Circle} (hg : Continuous g) :
    S.IsRegularDisc (fun a => ψ (d a.1, g a.1 * a.2)) (j ∘ d) := by
  let e : ℂ × Circle ≃ₜ ℂ × Circle :=
    { toFun := fun a => (a.1, g a.1 * a.2)
      invFun := fun a => (a.1, (g a.1)⁻¹ * a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      continuous_toFun := continuous_fst.prodMk ((hg.comp continuous_fst).mul continuous_snd)
      continuous_invFun :=
        continuous_fst.prodMk ((hg.comp continuous_fst).inv.mul continuous_snd) }
  refine ⟨⟨h.isTube.isOpenEmbedding.comp ((hd.prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding),
    h.isTube.isCoprime, h.isTube.ne_zero, fun a x => ?_⟩, h.isOpenEmbedding.comp hd,
    fun a => h.fibreMk_eq _⟩
  simp [h.isTube.rel_iff, tubeAct, mul_left_comm]

/-- A normal disc with the direction of the circle reversed. -/
theorem SeifertFibration.IsNormalDisc.flip (h : S.IsNormalDisc T R s ψ j) :
    S.IsNormalDisc T R s (ψ ∘ invTorus) j := by
  refine ⟨⟨⟨h.isTube.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
    (Homeomorph.inv Circle).isOpenEmbedding), h.isTube.isCoprime, h.isTube.ne_zero,
    fun a x => ?_⟩, h.isOpenEmbedding, fun a => h.fibreMk_eq _⟩, h.subset,
    fun v => by simp [invTorus, h.apply_one], fun v => ?_⟩
  · simp only [Function.comp_apply, invTorus, h.isTube.rel_iff]
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨θ⁻¹, by simp [tubeAct, mul_comm]⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨θ⁻¹, by simp [tubeAct, mul_comm]⟩
  · obtain ⟨φ, hφ, a, ε, hε, ha⟩ := h.round v
    exact ⟨φ, hφ, a, -ε, by omega, fun u => by simp [invTorus, ← ha, zpow_neg]⟩

/-- Over a disc under a round tube there is a normal disc. -/
theorem SeifertFibration.exists_isNormalDisc {φ : ℂ × Circle → M} (hφT : φ ∈ T)
    (hφ : S.IsTube 0 1 φ) (hs : ContinuousOn s R) (hsmk : ∀ b ∈ R, S.fibreMk (s b) = b)
    (hj : IsOpenEmbedding j) (hjR : range j ⊆ R) (hjφ : range j ⊆ S.fibreMk '' range φ) :
    ∃ ψ, S.IsNormalDisc T R s ψ j := by
  obtain ⟨c, hc, hcφ, -⟩ := hφ.exists_chart
  have hcφ' : ∀ a, S.fibreMk (φ a) = c a.1 := fun a => by simp [← hcφ, tubeProj]
  choose G hG using fun v => (show ∃ w, c w = j v by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hjφ (mem_range_self v)
    exact ⟨a.1, (hcφ' a).symm.trans ha⟩)
  have hGj : c ∘ G = j := funext hG
  have hGe : IsOpenEmbedding G := .of_comp _ hc (hGj ▸ hj)
  have hD : S.IsRegularDisc φ c := ⟨hφ, hc, hcφ'⟩
  have hmem : ∀ v, ∃ u, φ (G v, u) = s (j v) := fun v => by
    obtain ⟨θ, hθ⟩ := (hφ.rel_iff (G v, 1) (s (j v))).1 (S.fibreMk_eq_iff.1
      (by rw [hcφ', hG, hsmk _ (hjR (mem_range_self v))]))
    exact ⟨θ, by simpa [tubeAct] using hθ.symm⟩
  choose g hg using hmem
  have hgc : Continuous g := by
    refine continuous_snd.comp (?_ : Continuous fun v => (G v, g v))
    refine hφ.isOpenEmbedding.isEmbedding.continuous_iff.2 ?_
    exact (hs.comp_continuous hj.continuous fun v => hjR (mem_range_self v)).congr
      fun v => (hg v).symm
  refine ⟨fun a => φ (G a.1, g a.1 * a.2), hGj ▸ hD.reparam hGe hgc, hjR,
    fun v => by simp [hg], fun v => ⟨φ, hφT, (G v, g v), 1, Or.inl rfl, fun u => by simp⟩⟩

/-- On a common fibre two normal discs differ by the direction of the circle. -/
theorem SeifertFibration.IsNormalDisc.exists_sign (hψ : S.IsNormalDisc T R s ψ j)
    (hχ : S.IsNormalDisc T R s χ i)
    (hT : ∀ φ ∈ T, ∀ φ' ∈ T, ∀ a a', φ' a' = φ a →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, φ' (a'.1, a'.2 * u ^ ε) = φ (a.1, a.2 * u))
    {v w : ℂ} (hvw : j v = i w) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, χ (w, u ^ ε) = ψ (v, u) := by
  obtain ⟨φ, hφ, a, ε, hε, ha⟩ := hψ.round v
  obtain ⟨φ', hφ', a', ε', hε', ha'⟩ := hχ.round w
  have h1 : φ' a' = φ a := by
    have h2 := ha 1
    have h3 := ha' 1
    simp only [one_zpow, mul_one, hψ.apply_one, hχ.apply_one] at h2 h3
    exact h3.trans ((congrArg s hvw).symm.trans h2.symm)
  obtain ⟨η, hη, hu⟩ := hT φ hφ φ' hφ' a a' h1
  refine ⟨ε * η * ε', ?_, fun u => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
  · rw [← ha u, ← hu, ← ha', ← zpow_mul, ← zpow_mul]
    congr 3
    rcases hε' with rfl | rfl <;> congr 1 <;> ring

/-- Near a point of a fibre met by a second normal disc the direction is constant. -/
theorem SeifertFibration.IsNormalDisc.exists_eventually_sign (hψ : S.IsNormalDisc T R s ψ j)
    (hχ : S.IsNormalDisc T R s χ i)
    (hT : ∀ φ ∈ T, ∀ φ' ∈ T, ∀ a a', φ' a' = φ a →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, φ' (a'.1, a'.2 * u ^ ε) = φ (a.1, a.2 * u))
    {G : ℂ → ℂ} {v₀ : ℂ} (hG : ∀ᶠ v in 𝓝 v₀, i (G v) = j v) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ v in 𝓝 v₀, ∀ u : Circle, χ (G v, u ^ ε) = ψ (v, u) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Circle, I⁻¹ ≠ I := by
    refine ⟨Circle.exp (Real.pi / 2), fun h => ?_⟩
    have := congrArg (fun z : Circle => (z : ℂ).im) h
    simp [Circle.coe_exp] at this
    norm_num at this
  have h₀ := hG.self_of_nhds
  obtain ⟨ε, hε, hεu⟩ := hψ.exists_sign hχ hT h₀.symm
  refine ⟨ε, hε, ?_⟩
  let e := hχ.isTube.isOpenEmbedding.toOpenPartialHomeomorph χ
  have hnear : ∀ᶠ v in 𝓝 v₀, ψ (v, I) ∈ range χ := by
    filter_upwards [hG] with v hv
    obtain ⟨δ, -, hδ⟩ := hψ.exists_sign hχ hT hv.symm
    exact ⟨_, hδ I⟩
  have hc : ContinuousAt (fun v => (e.symm (ψ (v, I))).2) v₀ := by
    refine continuousAt_snd.comp ((e.symm.continuousAt ?_).comp
      (hψ.isTube.isOpenEmbedding.continuous.comp (continuous_id.prodMk
        continuous_const)).continuousAt)
    simpa [e] using hnear.self_of_nhds
  have he : ∀ w u, e.symm (χ (w, u)) = (w, u) := fun w u =>
    hχ.isTube.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hne : ({I ^ (-ε)} : Set Circle)ᶜ ∈ 𝓝 ((e.symm (ψ (v₀, I))).2) := by
    rw [← hεu I, he]
    refine isOpen_compl_singleton.mem_nhds ?_
    rcases hε with rfl | rfl <;> simp [hI, Ne.symm hI]
  filter_upwards [hG, hc.preimage_mem_nhds hne] with v hv hv'
  obtain ⟨δ, hδ, hδu⟩ := hψ.exists_sign hχ hT hv.symm
  rcases eq_or_ne δ ε with rfl | hδε
  · exact hδu
  · refine absurd ?_ hv'
    show (e.symm (ψ (v, I))).2 ∈ ({I ^ (-ε)} : Set Circle)
    rw [← hδu I, he]
    rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp_all

/-- A map that carries one open parametrisation to a continuous one is continuous on its
range. -/
theorem continuousAt_of_parametrisation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    {x : X} {φ : ℂ × Circle → X} {φ' : ℂ × Circle → Y} (hφ : IsOpenEmbedding φ)
    (hφ' : IsOpenEmbedding φ') (hg : ∀ b, g (φ b) = φ' b) (hx : x ∈ range φ) :
    ContinuousAt g x := by
  obtain ⟨b, rfl⟩ := hx
  rw [← hφ.continuousAt_iff, show g ∘ φ = φ' from funext hg]
  exact hφ'.continuous.continuousAt

section Orientation

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {S' : SeifertFibration M'}

/-- An open parametrisation is positive everywhere, or is so after the direction of the circle
is reversed. -/
theorem forall_isPositiveAt_or_invTorus (o : Manifold.Orientation (𝓡 3) M) {ψ : ℂ × Circle → M}
    (hψ : IsOpenEmbedding ψ) :
    (∀ a, IsPositiveAt o ψ a) ∨ ∀ a, IsPositiveAt o (ψ ∘ invTorus) a := by
  have hconst : ∀ (o : Manifold.Orientation (𝓡 3) M) (a b : ℂ × Circle),
      IsPositiveAt o ψ a ↔ IsPositiveAt o ψ b := fun o a b =>
    isPositiveAt_iff_of_isPreconnected isOpen_univ hψ.continuous.continuousOn
      hψ.injective.injOn isPreconnected_univ Subset.rfl (mem_univ a) (mem_univ b)
  rcases em (IsPositiveAt o ψ (0, 1)) with h | h
  · exact Or.inl fun a => (hconst o _ _).1 h
  · refine Or.inr fun a => ?_
    have h' := isPositiveAt_neg_iff_inv.1 ((hconst (-o) _ (invTorus a)).1
      ((isPositiveAt_neg_iff_not isOpen_univ hψ.continuous.continuousOn hψ.injective.injOn
        (mem_univ _)).2 h))
    simpa [invTorus] using h'

/-- An open parametrisation cannot be positive both before and after the direction of the circle
is reversed. -/
theorem IsPositiveAt.not_comp_invTorus {o : Manifold.Orientation (𝓡 3) M} {ψ : ℂ × Circle → M}
    {a : ℂ × Circle} (h : IsPositiveAt o ψ a) (hψ : IsOpenEmbedding ψ) :
    ¬ IsPositiveAt o (ψ ∘ invTorus) (invTorus a) := fun h' =>
  (isPositiveAt_neg_iff_not isOpen_univ hψ.continuous.continuousOn hψ.injective.injOn
    (mem_univ a)).1 (isPositiveAt_neg_iff_inv.2 h') h

/-- Whether a map of the solid torus over the discs keeps positivity does not depend on the
parametrisation it is composed with. -/
theorem isPositiveAt_of_fibre_map {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} {χ : ℂ × Circle → M} {χ' : ℂ × Circle → M'}
    (hχ : IsOpenEmbedding χ) {G : ℂ → ℂ} {ε : ℤ} {a : ℂ × Circle} (hG : ContinuousAt G a.1)
    (h1 : IsPositiveAt o χ (G a.1, a.2 ^ ε))
    (h2 : IsPositiveAt o (fun b => χ (G b.1, b.2 ^ ε)) a)
    (h3 : IsPositiveAt o' χ' (G a.1, a.2 ^ ε)) :
    IsPositiveAt o' (fun b => χ' (G b.1, b.2 ^ ε)) a := by
  let Z : ℂ × Circle → ℂ × Circle := fun b => (G b.1, b.2 ^ ε)
  let f : ℂ × ℝ → ℂ × ℝ := fun v => (G (a.1 + v.1) - G a.1, ε * v.2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf : ∀ᶠ v in 𝓝 0, Z (coverMap a v) = coverMap (Z a) (f v) :=
    Eventually.of_forall fun v => by simp [Z, f, coverMap, mul_zpow, Circle.exp_intCast_mul]
  have hfc : ContinuousAt f 0 := by
    refine ContinuousAt.prodMk (ContinuousAt.sub ?_ continuousAt_const) (by fun_prop)
    exact ContinuousAt.comp (by simpa using hG) (by fun_prop)
  exact h3.comp_cover (Z := Z) hf0 hf (h1.of_comp_cover (Z := Z) h2 isOpen_univ
    hχ.continuous.continuousOn hχ.injective.injOn (mem_univ _) hf0 hfc hf)

/-- Two normal positive discs, one over the image of the other. -/
structure SeifertFibration.IsDiscPair (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M') (f : Quotient S.fibres ≃ₜ Quotient S'.fibres)
    (T : Set (ℂ × Circle → M)) (T' : Set (ℂ × Circle → M')) (R : Set (Quotient S.fibres))
    (s : Quotient S.fibres → M) (s' : Quotient S'.fibres → M')
    (ψ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres) (ψ' : ℂ × Circle → M') : Prop where
  /-- The first disc. -/
  disc : S.IsNormalDisc T R s ψ j
  /-- The disc over its image. -/
  disc' : S'.IsNormalDisc T' (f '' R) s' ψ' (f ∘ j)
  /-- The first disc is positive. -/
  positive : ∀ a, IsPositiveAt o ψ a
  /-- The disc over the image is positive. -/
  positive' : ∀ a, IsPositiveAt o' ψ' a

variable {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {f : Quotient S.fibres ≃ₜ Quotient S'.fibres} {T' : Set (ℂ × Circle → M')}
  {s' : Quotient S'.fibres → M'} {ψ' χ' : ℂ × Circle → M'}

/-- A pair read from the image. -/
theorem SeifertFibration.IsDiscPair.symm (h : S.IsDiscPair o o' f T T' R s s' ψ j ψ') :
    S'.IsDiscPair o' o f.symm T' T (f '' R) s' s ψ' (f ∘ j) ψ := by
  refine ⟨h.disc', ?_, h.positive', h.positive⟩
  have h1 : f.symm '' (f '' R) = R := f.toEquiv.symm_image_image R
  have h2 : f.symm ∘ f ∘ j = j := funext fun v => f.symm_apply_apply _
  rw [h1, h2]
  exact h.disc

/-- **Two pairs agree on their overlap**: the directions of the circles are fixed by the
orientations. -/
theorem SeifertFibration.IsDiscPair.eq_of_eq (hψ : S.IsDiscPair o o' f T T' R s s' ψ j ψ')
    (hχ : S.IsDiscPair o o' f T T' R s s' χ i χ')
    (hT : ∀ φ ∈ T, ∀ φ' ∈ T, ∀ a a', φ' a' = φ a →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, φ' (a'.1, a'.2 * u ^ ε) = φ (a.1, a.2 * u))
    (hT' : ∀ φ ∈ T', ∀ φ' ∈ T', ∀ a a', φ' a' = φ a →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, φ' (a'.1, a'.2 * u ^ ε) = φ (a.1, a.2 * u))
    {a a' : ℂ × Circle} (h : χ a' = ψ a) : χ' a' = ψ' a := by
  have hbase : i a'.1 = j a.1 := by rw [← hχ.disc.fibreMk_eq, h, hψ.disc.fibreMk_eq]
  let e := hχ.disc.isOpenEmbedding.toOpenPartialHomeomorph i
  obtain ⟨G, hGdef⟩ : ∃ G, G = fun v => e.symm (j v) := ⟨_, rfl⟩
  have hi : ∀ w, e.symm (i w) = w := fun w =>
    hχ.disc.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hV : IsOpen (j ⁻¹' range i) :=
    hχ.disc.isOpenEmbedding.isOpen_range.preimage hψ.disc.isOpenEmbedding.continuous
  have hiG : ∀ v ∈ j ⁻¹' range i, i (G v) = j v := by
    rintro v ⟨w, hw⟩
    rw [hGdef]
    simp only [← hw, hi]
  have hG : ∀ᶠ v in 𝓝 a.1, i (G v) = j v :=
    mem_of_superset (hV.mem_nhds ⟨a'.1, hbase⟩) hiG
  have hG' : ∀ᶠ v in 𝓝 a.1, (f ∘ i) (G v) = (f ∘ j) v := hG.mono fun v hv => congrArg f hv
  have hGc : ContinuousOn G (j ⁻¹' range i) := by
    rw [hGdef]
    exact e.continuousOn_symm.comp hψ.disc.isOpenEmbedding.continuous.continuousOn
      fun v hv => by simpa [e] using hv
  obtain ⟨ε, hε, hu⟩ := hψ.disc.exists_eventually_sign hχ.disc hT hG
  obtain ⟨ε', hε', hu'⟩ := hψ.disc'.exists_eventually_sign hχ.disc' hT' hG'
  have hfst : Tendsto Prod.fst (𝓝 a) (𝓝 a.1) := continuous_fst.tendsto a
  have hG0 : G a.1 = a'.1 := by rw [hGdef]; simp only [← hbase, hi]
  have hu2 : a'.2 = a.2 ^ ε := congrArg Prod.snd (hχ.disc.isTube.isOpenEmbedding.injective
    ((h.trans (hu.self_of_nhds a.2).symm).trans (by rw [hG0])) : a' = (a'.1, a.2 ^ ε))
  have hεε : ε' = ε := by
    by_contra hne
    have hneg : ε' = -ε := by omega
    refine (hψ.positive' (invTorus a)).not_comp_invTorus hψ.disc'.isTube.isOpenEmbedding ?_
    have h2 := (hψ.positive a).congr (hfst.eventually hu |>.mono fun b hb => (hb b.2).symm)
    have h3 := isPositiveAt_of_fibre_map hχ.disc.isTube.isOpenEmbedding
      (hGc.continuousAt (hV.mem_nhds ⟨a'.1, hbase⟩)) (hχ.positive _) h2 (hχ.positive' _)
    -- the two sides differ by the direction
    have key : (fun b => χ' (G b.1, b.2 ^ ε)) =ᶠ[𝓝 a] ψ' ∘ invTorus :=
      (hfst.eventually hu').mono fun b hb => by
        show χ' (G b.1, b.2 ^ ε) = ψ' (b.1, b.2⁻¹)
        rw [← hb, hneg, inv_zpow', neg_neg]
    rw [show invTorus (invTorus a) = a by simp [invTorus]]
    exact h3.congr key
  rw [show a' = (G a.1, a.2 ^ ε') from Prod.ext hG0.symm (hεε ▸ hu2)]
  exact hu'.self_of_nhds a.2

/-- Around every point of `R` there is a pair. -/
theorem SeifertFibration.exists_isDiscPair (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M') (f : Quotient S.fibres ≃ₜ Quotient S'.fibres)
    (hTtube : ∀ φ ∈ T, S.IsTube 0 1 φ) (hTtube' : ∀ φ ∈ T', S'.IsTube 0 1 φ)
    (hTcov : ∀ x, S.fibreMk x ∈ S.regularPart → ∃ φ ∈ T, x ∈ range φ)
    (hTcov' : ∀ x, S'.fibreMk x ∈ S'.regularPart → ∃ φ ∈ T', x ∈ range φ)
    (hR : IsOpen R) (hRreg : R ⊆ S.regularPart) (hRreg' : f '' R ⊆ S'.regularPart)
    (hs : ContinuousOn s R) (hsmk : ∀ b ∈ R, S.fibreMk (s b) = b)
    (hs' : ContinuousOn s' (f '' R)) (hsmk' : ∀ b ∈ f '' R, S'.fibreMk (s' b) = b)
    {b : Quotient S.fibres} (hb : b ∈ R) :
    ∃ ψ j ψ', S.IsDiscPair o o' f T T' R s s' ψ j ψ' ∧ j 0 = b := by
  obtain ⟨φ, hφT, hφb⟩ := hTcov (s b) (by rw [hsmk b hb]; exact hRreg hb)
  obtain ⟨φ', hφT', hφb'⟩ := hTcov' (s' (f b))
    (by rw [hsmk' _ (mem_image_of_mem f hb)]; exact hRreg' (mem_image_of_mem f hb))
  have hO : IsOpen (S.fibreMk '' range φ ∩ f ⁻¹' (S'.fibreMk '' range φ') ∩ R) :=
    (((S.isOpenMap_fibreMk _ (hTtube φ hφT).isOpenEmbedding.isOpen_range).inter
      ((S'.isOpenMap_fibreMk _ (hTtube' φ' hφT').isOpenEmbedding.isOpen_range).preimage
        f.continuous))).inter hR
  obtain ⟨ψ₀, j, hD, hj0, hjO⟩ := S.exists_isRegularDisc (hRreg hb) (hO.mem_nhds
    ⟨⟨⟨_, hφb, hsmk b hb⟩, _, hφb', hsmk' _ (mem_image_of_mem f hb)⟩, hb⟩)
  have hj := hD.isOpenEmbedding
  obtain ⟨ψ, hψ⟩ := S.exists_isNormalDisc hφT (hTtube φ hφT) hs hsmk hj
    (hjO.trans inter_subset_right) fun x hx => (hjO hx).1.1
  obtain ⟨ψ', hψ'⟩ := S'.exists_isNormalDisc hφT' (hTtube' φ' hφT') hs' hsmk'
    (f.isOpenEmbedding.comp hj)
    (by rw [range_comp]; exact image_mono (hjO.trans inter_subset_right))
    (by rw [range_comp]; exact image_subset_iff.2 fun x hx => (hjO hx).1.2)
  have hpos : ∃ ψ, S.IsNormalDisc T R s ψ j ∧ ∀ a, IsPositiveAt o ψ a :=
    (forall_isPositiveAt_or_invTorus o hψ.isTube.isOpenEmbedding).elim (fun h => ⟨ψ, hψ, h⟩)
      fun h => ⟨_, hψ.flip, h⟩
  obtain ⟨χ, hχ, hχp⟩ := hpos
  rcases forall_isPositiveAt_or_invTorus o' hψ'.isTube.isOpenEmbedding with h | h
  · exact ⟨χ, j, ψ', ⟨hχ, hψ', hχp, h⟩, hj0⟩
  · exact ⟨χ, j, _, ⟨hχ, hψ'.flip, hχp, h⟩, hj0⟩

/-- **The map over a homeomorphism of spaces of fibres.** Given sections over an open set `R` of
regular fibres and over its image there is a homeomorphism of the parts over them that lies over
the homeomorphism, carries one section to the other and positive tubes to positive ones. -/
theorem SeifertFibration.exists_bundleMap
    (hM : TopManifold.boundary 3 M = ∅) (hM' : TopManifold.boundary 3 M' = ∅)
    (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (f : Quotient S.fibres ≃ₜ Quotient S'.fibres) (hR : IsOpen R) (hRreg : R ⊆ S.regularPart)
    (hRreg' : f '' R ⊆ S'.regularPart)
    (hs : ContinuousOn s R) (hsmk : ∀ b ∈ R, S.fibreMk (s b) = b)
    (hs' : ContinuousOn s' (f '' R)) (hsmk' : ∀ b ∈ f '' R, S'.fibreMk (s' b) = b) :
    ∃ (h : M → M') (k : M' → M), ContinuousOn h (S.fibreMk ⁻¹' R) ∧
      ContinuousOn k (S'.fibreMk ⁻¹' (f '' R)) ∧
      (∀ x, S.fibreMk x ∈ R → S'.fibreMk (h x) = f (S.fibreMk x) ∧ k (h x) = x) ∧
      (∀ y, S'.fibreMk y ∈ f '' R → S.fibreMk (k y) = f.symm (S'.fibreMk y) ∧ h (k y) = y) ∧
      (∀ b ∈ R, h (s b) = s' (f b)) ∧
      ∀ x, S.fibreMk x ∈ R → ∃ ψ a, S.IsTube 0 1 ψ ∧ ψ a = x ∧
        range ψ ⊆ S.fibreMk ⁻¹' R ∧ S'.IsTube 0 1 (h ∘ ψ) ∧
        ∀ a, IsPositiveAt o ψ a ∧ IsPositiveAt o' (h ∘ ψ) a := by
  classical
  obtain ⟨T, hTtube, hTcov, hT⟩ := S.exists_round_tubes hM
  obtain ⟨T', hTtube', hTcov', hT'⟩ := S'.exists_round_tubes hM'
  have hpair : ∀ x, S.fibreMk x ∈ R →
      ∃ ψ j ψ' a, S.IsDiscPair o o' f T T' R s s' ψ j ψ' ∧ ψ a = x := fun x hx => by
    obtain ⟨ψ, j, ψ', h, hj0⟩ := S.exists_isDiscPair o o' f hTtube hTtube' hTcov hTcov' hR hRreg
      hRreg' hs hsmk hs' hsmk' hx
    obtain ⟨θ, hθ⟩ := (h.disc.isTube.rel_iff (0, 1) x).1 (S.fibreMk_eq_iff.1
      (by rw [h.disc.fibreMk_eq, hj0]))
    exact ⟨ψ, j, ψ', _, h, hθ.symm⟩
  have hpair' : ∀ y, S'.fibreMk y ∈ f '' R →
      ∃ ψ j ψ' a, S.IsDiscPair o o' f T T' R s s' ψ j ψ' ∧ ψ' a = y := fun y hy => by
    obtain ⟨b, hb, hby⟩ := hy
    obtain ⟨ψ, j, ψ', h, hj0⟩ := S.exists_isDiscPair o o' f hTtube hTtube' hTcov hTcov' hR hRreg
      hRreg' hs hsmk hs' hsmk' hb
    obtain ⟨θ, hθ⟩ := (h.disc'.isTube.rel_iff (0, 1) y).1 (S'.fibreMk_eq_iff.1
      (by rw [h.disc'.fibreMk_eq, Function.comp_apply, hj0, hby]))
    exact ⟨ψ, j, ψ', _, h, hθ.symm⟩
  choose ψ j ψ' a hp ha using hpair
  choose χ i χ' c hq hc using hpair'
  obtain ⟨h, hh⟩ : ∃ h : M → M', h = fun x =>
      if hx : S.fibreMk x ∈ R then ψ' x hx (a x hx) else (f (S.fibreMk x)).out := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : M' → M, k = fun y =>
      if hy : S'.fibreMk y ∈ f '' R then χ y hy (c y hy) else (f.symm (S'.fibreMk y)).out :=
    ⟨_, rfl⟩
  -- the maps on every pair
  have hpair_h : ∀ {φ j φ'}, S.IsDiscPair o o' f T T' R s s' φ j φ' → ∀ b, h (φ b) = φ' b := by
    intro φ j φ' hφ b
    have hx : S.fibreMk (φ b) ∈ R := by
      rw [hφ.disc.fibreMk_eq]
      exact hφ.disc.subset (mem_range_self _)
    rw [hh]
    simp only [dif_pos hx]
    exact hφ.eq_of_eq (hp _ hx) hT hT' (ha _ hx)
  have hpair_k : ∀ {φ j φ'}, S.IsDiscPair o o' f T T' R s s' φ j φ' → ∀ b, k (φ' b) = φ b := by
    intro φ j φ' hφ b
    have hy : S'.fibreMk (φ' b) ∈ f '' R := by
      rw [hφ.disc'.fibreMk_eq]
      exact hφ.disc'.subset (mem_range_self _)
    rw [hk]
    simp only [dif_pos hy]
    exact hφ.symm.eq_of_eq (hq _ hy).symm hT' hT (hc _ hy)
  refine ⟨h, k, fun x hx => (continuousAt_of_parametrisation (hp x hx).disc.isTube.isOpenEmbedding
      (hp x hx).disc'.isTube.isOpenEmbedding (hpair_h (hp x hx)) ⟨_, ha x hx⟩).continuousWithinAt,
    fun y hy => (continuousAt_of_parametrisation (hq y hy).disc'.isTube.isOpenEmbedding
      (hq y hy).disc.isTube.isOpenEmbedding (hpair_k (hq y hy))
      ⟨_, hc y hy⟩).continuousWithinAt, fun x hx => ?_, fun y hy => ?_, fun b hb => ?_,
    fun x hx => ?_⟩
  · rw [← ha x hx, hpair_h (hp x hx), hpair_k (hp x hx), (hp x hx).disc'.fibreMk_eq,
      (hp x hx).disc.fibreMk_eq]
    exact ⟨rfl, rfl⟩
  · rw [← hc y hy, hpair_k (hq y hy), hpair_h (hq y hy), (hq y hy).disc'.fibreMk_eq,
      (hq y hy).disc.fibreMk_eq, Function.comp_apply, f.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  · obtain ⟨φ, j, φ', hφ, hj0⟩ := S.exists_isDiscPair o o' f hTtube hTtube' hTcov hTcov' hR hRreg
      hRreg' hs hsmk hs' hsmk' hb
    rw [← hj0, ← hφ.disc.apply_one, hpair_h hφ, hφ.disc'.apply_one]
    rfl
  · have he : h ∘ ψ x hx = ψ' x hx := funext (hpair_h (hp x hx))
    refine ⟨ψ x hx, a x hx, (hp x hx).disc.isTube, ha x hx, ?_, ?_, fun b =>
      ⟨(hp x hx).positive b, ?_⟩⟩
    · rintro _ ⟨b, rfl⟩
      rw [mem_preimage, (hp x hx).disc.fibreMk_eq]
      exact (hp x hx).disc.subset (mem_range_self _)
    · rw [he]
      exact (hp x hx).disc'.isTube
    · rw [he]
      exact (hp x hx).positive' b

end Orientation

end Manifold3
