import Canon.Lemmas.Manifold3.CircleMapBoundary
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Circles
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Slide
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Tori
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops

/-!
# No returning arc

In a position with the fewest circles the spanning arc of a segment between the tori is not
homotopic into the ends of a vertical collar: otherwise the segment prolonged along the collar
would return to its torus and give a filled pinch.

* `NormalSurfaces.TorusUniqueness.homotopic_of_map_interior`: paths of the interior homotopic in
  the manifold are homotopic in the interior.
* `NormalSurfaces.TorusUniqueness.IsLeastPosition.not_homotopic_ends`: no returning arc.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Topology.Homotopy unitInterval
open Manifold3 (IsTorusDecomposition)

namespace NormalSurfaces.TorusUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {N : Type} [TopologicalSpace N] {ι : N → M}

/-- Paths that are homotopic after an embedding onto the interior are homotopic. -/
theorem homotopic_of_map_interior (hι : IsEmbedding ι)
    (hr : range ι = Canon.manifoldInterior 3 M) {z z' : N} {θ ζ : Path z z'}
    (h : (θ.map hι.continuous).Homotopic (ζ.map hι.continuous)) : θ.Homotopic ζ := by
  let e : N ≃ₜ Canon.manifoldInterior 3 M := hι.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hinj : Manifold3.IsPi1Injective (Canon.manifoldInterior 3 M) := fun x =>
    (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
      (M := M)).interior_map_injective x
  obtain ⟨K⟩ :=
    hinj.homotopic_of_map_homotopic (p := θ.map e.continuous) (q := ζ.map e.continuous) h
  exact ⟨{
    toFun := fun w => e.symm (K w)
    continuous_toFun := e.symm.continuous.comp K.continuous
    map_zero_left := fun t => (congrArg e.symm (K.apply_zero t)).trans (e.symm_apply_apply _)
    map_one_left := fun t => (congrArg e.symm (K.apply_one t)).trans (e.symm_apply_apply _)
    prop' := fun s t ht => (congrArg e.symm (K.prop' s t ht)).trans (e.symm_apply_apply _) }⟩

variable {S : Set M} {𝒯 𝒮 : Set (Set M)}

/-- The segment prolonged to the middle: the annulus with the stretches of collar lines from it to
the middle. -/
private abbrev prolonged (c : ↥S × ℝ → M) (a : C(Circle × I, M)) (s : ℝ) : Set M :=
  range a ∪ c '' {p | c (p.1, s) ∈ range a ∧ 0 ≤ s * p.2 ∧ s * p.2 ≤ 1}

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- In the middle the prolonged segment consists of feet of its lines. -/
private theorem exists_of_mem_prolonged_inter {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) {a : C(Circle × I, M)} (hK : range a ⊆ cutSet c) {s : ℝ} {y : M}
    (hy : y ∈ prolonged c a s) (hyS : y ∈ S) :
    ∃ q : ↥S, (q : M) = y ∧ c (q, s) ∈ range a := by
  rcases hy with hy | ⟨p, hp, hpy⟩
  · have := (mem_cutSet_iff_one_le_abs hc (⟨y, hyS⟩, 0)).1 (by rw [h0]; exact hK hy)
    norm_num at this
  · obtain rfl : p = (⟨y, hyS⟩, 0) := hc.injective (hpy.trans (h0 ⟨y, hyS⟩).symm)
    exact ⟨_, rfl, hp.1⟩

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- An annulus with its ends at the two ends of a collar has both at one when a path joins them
there. -/
private theorem mem_end_of_rim {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c) {a : C(Circle × I, M)}
    (hae : ∀ p, a p ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1) {q : ↥S} {s : ℝ}
    (hq : c (q, s) = a (1, 0)) (h1 : a (1, 1) ∈ c '' {p | p.2 = s}) (p : Circle × I)
    (hp : p.2 = 0 ∨ p.2 = 1) : a p ∈ c '' {p | p.2 = s} := by
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨w, i⟩ := p
  have hlev : ∀ i : I, i = 0 ∨ i = 1 → a (1, i) ∈ c '' {p | p.2 = s} → ∀ w,
      a (w, i) ∈ c '' {p | p.2 = s} := fun i hi ⟨⟨q, t⟩, ht, hqt⟩ w => by
    obtain rfl : t = s := ht
    exact level_of_mem_ends hc (f := fun w => a (w, i)) (by fun_prop)
      (fun w => (hae (w, i)).2 hi) (z₀ := 1) hqt w
  rcases hp with rfl | rfl
  · exact hlev 0 (.inl rfl) ⟨(q, s), rfl, hq⟩ w
  · exact hlev 1 (.inr rfl) h1 w

/-- Off the middle the prolonged segment is open in the surface. -/
private theorem exists_isOpen_inter_subset_prolonged [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (h𝒮 : IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (ht : IsTransverse S (⋃₀ 𝒮)) {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) (hv : IsVertical c (⋃₀ 𝒮)) {x : M} {a : C(Circle × I, M)}
    (har : range a = connectedComponentIn (⋃₀ 𝒮 ∩ cutSet c) x)
    (hae : ∀ p, a p ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hrim : ∀ p : Circle × I, p.2 = 0 ∨ p.2 = 1 → a p ∈ c '' {p | p.2 = s})
    {y : M} (hy : y ∈ prolonged c a s) (hyBS : y ∈ ⋃₀ 𝒮 \ S) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ∩ (⋃₀ 𝒮 \ S) ⊆ prolonged c a s := by
  have hK : range a ⊆ ⋃₀ 𝒮 ∩ cutSet c := har ▸ connectedComponentIn_subset _ _
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hline : ∀ q : ↥S, c (q, s) ∈ range a → ∃ U, IsOpen U ∧
      (∀ t, 0 < s * t → c (q, t) ∈ U) ∧ U ∩ (⋃₀ 𝒮 \ S) ⊆ prolonged c a s := by
    intro q hq
    obtain ⟨V, hV, hqV, hVK⟩ := exists_isOpen_subset_segment h𝒮 ht hc hv (hK hq)
    have hcomp : connectedComponentIn (⋃₀ 𝒮 ∩ cutSet c) (c (q, s)) = range a := by
      rw [har] at hq ⊢
      exact (connectedComponentIn_eq hq).symm
    refine ⟨c '' {p | c (p.1, s) ∈ V ∧ 0 < s * p.2}, hc.isOpenMap _ ((hV.preimage
      (hc.continuous.comp (continuous_fst.prodMk continuous_const))).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_snd))),
      fun t ht => ⟨(q, t), ⟨hqV, ht⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨⟨q', t⟩, ⟨hq'V, ht⟩, rfl⟩, hB, -⟩
    have hq's : c (q', s) ∈ range a := hcomp ▸ hVK ⟨hq'V, (hv q' s).2 ((hv q' t).1 hB),
      (mem_cutSet_iff_one_le_abs hc _).2 (by rcases hs with rfl | rfl <;> norm_num)⟩
    rcases le_or_gt (s * t) 1 with h1 | h1
    · exact .inr ⟨(q', t), ⟨hq's, le_of_lt ht, h1⟩, rfl⟩
    rw [har] at hq's
    refine .inl (har ▸ ?_)
    rw [connectedComponentIn_eq hq's]
    exact mem_segment_of_outerLine hc hv ((hv q' t).1 hB) hs h1.le
  rcases hy with hy | ⟨⟨q, t⟩, ⟨hq, h1, -⟩, rfl⟩
  · by_cases hband : y ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
    · obtain ⟨⟨q, t⟩, ht, rfl⟩ := hband
      have hend : c (q, t) ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} := ⟨_, (abs_eq zero_le_one).1
        (le_antisymm (abs_le.2 ht) ((mem_cutSet_iff_one_le_abs hc (q, t)).1 (hK hy).2)), rfl⟩
      obtain ⟨p, hp⟩ := id hy
      obtain ⟨r, hr', hr''⟩ := hrim p ((hae p).1 (hp.symm ▸ hend))
      obtain rfl : t = s := by rw [← hr'.out, hc.injective (hr''.trans hp)]
      obtain ⟨U, hU, hUq, hUA⟩ := hline q hy
      exact ⟨U, hU, hUq _ (by rw [hss]; exact one_pos), hUA⟩
    · obtain ⟨V, hV, hyV, hVK⟩ := exists_isOpen_subset_segment h𝒮 ht hc hv (hK hy)
      refine ⟨V ∩ (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ,
        hV.inter (isClosed_band ht.isCompact_left hc).isOpen_compl, ⟨hyV, hband⟩, ?_⟩
      rintro z ⟨⟨hzV, hzb⟩, hzB, -⟩
      rw [har] at hy
      exact .inl (har ▸ (connectedComponentIn_eq hy).symm ▸ hVK ⟨hzV, hzB,
        fun ⟨p, hp, hpz⟩ => hzb ⟨p, Ioo_subset_Icc_self hp, hpz⟩⟩)
  · obtain ⟨U, hU, hUq, hUA⟩ := hline q hq
    refine ⟨U, hU, hUq t (lt_of_le_of_ne h1 fun e => hyBS.2 ?_), hUA⟩
    obtain rfl : t = 0 := (mul_eq_zero.1 e.symm).resolve_left (by
      rcases hs with rfl | rfl <;> norm_num)
    exact (h0 q).symm ▸ q.2

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A path component in the preimage of a set stays in a closed set that is open in that set. -/
private theorem pathComponentIn_subset_of_relOpen (hι : Continuous ι) {A W : Set M}
    (hA : IsClosed A) (hopen : ∀ y ∈ A, y ∈ W → ∃ U, IsOpen U ∧ y ∈ U ∧ U ∩ W ⊆ A) {n : N}
    (hn : n ∈ ι ⁻¹' W) (hnA : ι n ∈ A) : pathComponentIn (ι ⁻¹' W) n ⊆ ι ⁻¹' A := by
  intro y hy
  by_contra hyA
  have hsub : ι '' pathComponentIn (ι ⁻¹' W) n ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    show w ∈ ι ⁻¹' W
    exact pathComponentIn_subset hw
  obtain ⟨_, hw, hwu, hwv⟩ :=
    ((isPathConnected_pathComponentIn hn).isConnected.isPreconnected.image ι hι.continuousOn)
    (⋃₀ {U | IsOpen U ∧ U ∩ W ⊆ A}) Aᶜ (isOpen_sUnion fun U hU => hU.1)
    hA.isOpen_compl (fun w hw => (em (w ∈ A)).imp
      (fun hwA => let ⟨U, hU, hwU, hUA⟩ := hopen w hwA (hsub hw); ⟨U, ⟨hU, hUA⟩, hwU⟩) id)
    ⟨ι n, mem_image_of_mem ι (mem_pathComponentIn_self hn), by
      obtain ⟨U, hU, hwU, hUA⟩ := hopen (ι n) hnA hn
      exact ⟨U, ⟨hU, hUA⟩, hwU⟩⟩
    ⟨ι y, mem_image_of_mem ι hy, hyA⟩
  obtain ⟨U, ⟨-, hUA⟩, hwU⟩ := hwu
  exact hwv (hUA ⟨hwU, hsub hw⟩)

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The path component of a point on a collar line reaches the middle in its closure. -/
private theorem closure_pathComponentIn_inter_nonempty (hι : IsOpenEmbedding ι)
    {c : ↥S × ℝ → M} (hc : Continuous c) (h0 : ∀ x, c (x, 0) = x) (hcι : ∀ p, c p ∈ range ι)
    {W : Set M} {q : ↥S} {s : ℝ} {n : N} (hn : ι n = c (q, s))
    (hmem : ∀ t ∈ Ioc (0 : ℝ) 1, c (q, t * s) ∈ W) :
    (closure (pathComponentIn (ι ⁻¹' W) n) ∩ ι ⁻¹' S).Nonempty := by
  have : Nonempty N := ⟨n⟩
  let k := hι.toOpenPartialHomeomorph ι
  have hkι : ∀ {y}, y ∈ range ι → ι (k.symm y) = y := fun hy =>
    k.right_inv (by rwa [hι.toOpenPartialHomeomorph_target])
  let φ : ℝ → N := fun t => k.symm (c (q, t * s))
  have hφ : Continuous φ := k.continuousOn_symm.comp_continuous (hc.comp (by fun_prop))
    fun t => by rw [hι.toOpenPartialHomeomorph_target]; exact hcι _
  have hφP : φ '' Ioc 0 1 ⊆ pathComponentIn (ι ⁻¹' W) n :=
    ((convex_Ioc 0 1).isPathConnected ⟨1, one_pos, le_rfl⟩ |>.image hφ).subset_pathComponentIn
      ⟨1, ⟨one_pos, le_rfl⟩, hι.injective (by simp [φ, hkι (hcι _), hn])⟩ (by
        rintro _ ⟨t, ht, rfl⟩
        show ι (k.symm _) ∈ W
        rw [hkι (hcι _)]
        exact hmem t ht)
  refine ⟨φ 0, closure_mono hφP (image_closure_subset_closure_image hφ
    ⟨0, by rw [closure_Ioc zero_ne_one]; simp, rfl⟩), ?_⟩
  show ι (k.symm (c (q, 0 * s))) ∈ S
  rw [hkι (hcι _), zero_mul, h0]
  exact q.2

/-- A homotopy into a set of the interior comes back along the embedding. -/
private theorem exists_homotopic_in_preimage (hι : IsOpenEmbedding ι)
    (hr : range ι = Canon.manifoldInterior 3 M) (hS : S ⊆ range ι) {z z' : N} {θ : Path z z'}
    (ζ : Path (ι z) (ι z')) (hζ : ∀ t, ζ t ∈ S) (h : (θ.map hι.continuous).Homotopic ζ) :
    ∃ η : Path z z', (∀ t, η t ∈ ι ⁻¹' S) ∧ θ.Homotopic η := by
  have : Nonempty N := ⟨z⟩
  let k := hι.toOpenPartialHomeomorph ι
  have hkι : ∀ {y}, y ∈ range ι → ι (k.symm y) = y := fun hy =>
    k.right_inv (by rwa [hι.toOpenPartialHomeomorph_target])
  let η : Path z z' :=
    { toFun := fun t => k.symm (ζ t)
      continuous_toFun := k.continuousOn_symm.comp_continuous ζ.continuous fun t => by
        rw [hι.toOpenPartialHomeomorph_target]; exact hS (hζ t)
      source' := hι.injective (by rw [hkι (hS (hζ 0)), ζ.source])
      target' := hι.injective (by rw [hkι (hS (hζ 1)), ζ.target]) }
  refine ⟨η, fun t => ?_, homotopic_of_map_interior hι.isEmbedding hr ?_⟩
  · show ι (k.symm (ζ t)) ∈ S
    rw [hkι (hS (hζ t))]
    exact hζ t
  · rwa [show η.map hι.continuous = ζ from Path.ext (funext fun t => hkι (hS (hζ t)))]

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space N] [SecondCountableTopology N]
  [ConnectedSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- **No returning arc** in a position with the fewest circles. -/
theorem IsLeastPosition.not_homotopic_ends (hι : IsOpenEmbedding ι)
    (hr : range ι = Canon.manifoldInterior 3 M) (o : Canon.ManifoldOrientation (𝓡 3) N)
    (hb : Canon.Chartwise.SpheresBoundBalls (univ : Set N))
    (hπ₂ : ∀ x, Subsingleton (π_ 2 N x))
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (h𝒮 : IsTorusDecomposition (𝓡∂ 3) 𝒮) {B₀ : Set M}
    (hl : IsLeastPosition (⋃₀ 𝒯) B₀ (⋃₀ 𝒮))
    (hback : ∀ s ∈ ι ⁻¹' ⋃₀ 𝒯, ∀ (y : N) (θ : Path s y),
      (∀ t : I, t ≠ 0 → θ t ∉ ι ⁻¹' ⋃₀ 𝒯) →
      ∃ s' ∈ ι ⁻¹' ⋃₀ 𝒯, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ ι ⁻¹' ⋃₀ 𝒯) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ ι ⁻¹' ⋃₀ 𝒯) ∧ (θ.trans θ'.symm).Homotopic η)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hcr : range c ⊆ Canon.manifoldInterior 3 M) (hv : IsVertical c (⋃₀ 𝒮))
    {x : M} {a : C(Circle × I, M)} (hai : Injective a)
    (har : range a = connectedComponentIn (⋃₀ 𝒮 ∩ cutSet c) x)
    (hae : ∀ p, a p ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1)
    (η : Path (a (1, 0)) (a (1, 1))) (hη : ∀ t, η t ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}) :
    ¬ η.Homotopic
      { toFun := fun t => a (1, t)
        continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl } := by
  intro hhom
  have hK : range a ⊆ ⋃₀ 𝒮 ∩ cutSet c := har ▸ connectedComponentIn_subset _ _
  -- one end
  obtain ⟨⟨q₀, s⟩, hs, hq₀⟩ := (hae (1, 0)).2 (.inl rfl)
  replace hs : s = 1 ∨ s = -1 := hs
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hηs : ∀ t, η t ∈ c '' {p | p.2 = s} :=
    level_of_mem_ends hc η.continuous hη (z₀ := 0) (hq₀.trans η.source.symm)
  have hrim : ∀ p : Circle × I, p.2 = 0 ∨ p.2 = 1 → a p ∈ c '' {p | p.2 = s} :=
    mem_end_of_rim hc hae hq₀ (η.target ▸ hηs 1)
  have hends : ∀ p, a p ∈ c '' {p | p.2 = s} → p.2 = 0 ∨ p.2 = 1 :=
    fun p ⟨r, hr', hrp⟩ => (hae p).1 ⟨r, by rcases hs with rfl | rfl <;> simp [hr'.out], hrp⟩
  -- the segment prolonged to the middle
  set A := prolonged c a s
  have hAc : IsClosed A := (isCompact_range a.continuous).isClosed.union
    (isClosed_strip hl.2.1.isCompact_left hc hs (isCompact_range a.continuous).isClosed)
  have hAS : ∀ y ∈ A, y ∈ ⋃₀ 𝒯 → ∃ q : ↥(⋃₀ 𝒯), (q : M) = y ∧ c (q, s) ∈ range a :=
    fun y hy hyS => exists_of_mem_prolonged_inter hc h0 (fun y hy => (hK hy).2) hy hyS
  have hopen : ∀ y ∈ A, y ∈ ⋃₀ 𝒮 \ ⋃₀ 𝒯 →
      ∃ U, IsOpen U ∧ y ∈ U ∧ U ∩ (⋃₀ 𝒮 \ ⋃₀ 𝒯) ⊆ A := fun y hy hyBS =>
    exists_isOpen_inter_subset_prolonged h𝒮 hl.2.1 hc h0 hv har hae hs hrim hy hyBS
  -- its piece in the interior
  have hSint : ∀ {y}, y ∈ ⋃₀ 𝒯 → y ∈ range ι := fun hy => sUnion_tori_subset_range hr h hy
  let k := hι.toOpenPartialHomeomorph ι
  have hkι : ∀ {y}, y ∈ range ι → ι (k.symm y) = y := fun hy =>
    k.right_inv (by rwa [hι.toOpenPartialHomeomorph_target])
  have hcι : ∀ p, c p ∈ range ι := fun p => hr ▸ hcr (mem_range_self p)
  let n₀ : N := k.symm (c (q₀, s))
  have hn₀ : ι n₀ = c (q₀, s) := hkι (hcι _)
  have hq₀K : c (q₀, s) ∈ range a := ⟨_, hq₀.symm⟩
  have hφmem : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 → c (q₀, t * s) ∈ ⋃₀ 𝒮 \ ⋃₀ 𝒯 := fun t ht =>
    ⟨(hv q₀ _).2 ((hv q₀ s).1 (hK hq₀K).1), fun hS => by
      have := congrArg Prod.snd (hc.injective (h0 ⟨_, hS⟩))
      exact mul_ne_zero ht.1.ne' (by rcases hs with rfl | rfl <;> norm_num) this.symm⟩
  have hn₀' : n₀ ∈ ι ⁻¹' ⋃₀ 𝒮 \ ι ⁻¹' ⋃₀ 𝒯 := by
    have := hφmem 1 ⟨one_pos, le_rfl⟩
    rwa [one_mul, ← hn₀] at this
  set P := pathComponentIn (ι ⁻¹' ⋃₀ 𝒮 \ ι ⁻¹' ⋃₀ 𝒯) n₀
  have hPA : P ⊆ ι ⁻¹' A :=
    pathComponentIn_subset_of_relOpen hι.continuous hAc hopen hn₀' (.inl (hn₀.symm ▸ hq₀K))
  have hclA : closure P ⊆ ι ⁻¹' A := closure_minimal hPA (hAc.preimage hι.continuous)
  -- the rim in the middle
  have hne : (closure P ∩ ι ⁻¹' ⋃₀ 𝒯).Nonempty :=
    closure_pathComponentIn_inter_nonempty hι hc.continuous h0 hcι hn₀ hφmem
  -- its paths are homotopic into the tori
  have hpaths : ∀ z ∈ closure P ∩ ι ⁻¹' ⋃₀ 𝒯, ∀ z' ∈ closure P ∩ ι ⁻¹' ⋃₀ 𝒯, ∀ θ : Path z z',
      (∀ t, θ t ∈ closure P) →
      ∃ η : Path z z', (∀ t, η t ∈ ι ⁻¹' ⋃₀ 𝒯) ∧ θ.Homotopic η := by
    intro z hz z' hz' θ hθ
    obtain ⟨q, hq, hqK⟩ := hAS _ (hclA hz.1) hz.2
    obtain ⟨q', hq', hqK'⟩ := hAS _ (hclA hz'.1) hz'.2
    obtain ⟨ζ, hζ, hθζ⟩ := exists_homotopic_into_middle hl.2.1.isCompact_left hc h0 hai
      (fun y hy => (hK hy).2) hs hrim hends hηs hhom hqK hqK'
      ((θ.map hι.continuous).cast hq hq') fun t => hclA (hθ t)
    exact exists_homotopic_in_preimage hι hr (fun _ hy => hSint hy) (ζ.cast hq.symm hq'.symm) hζ
      (hθζ.pathCast hq.symm hq'.symm)
  -- the filling
  obtain ⟨⟨C⟩, hcirc⟩ := hl.2.1.exists_crossing
  have hint : Canon.IsPi1Injective (ι ⁻¹' ⋃₀ 𝒯 ∩ ι ⁻¹' ⋃₀ 𝒮) :=
    isPi1Injective_preimage hι.isEmbedding (fun _ hy => hSint hy.1)
      (hl.isPi1Injective_inter hι hr o hb h h𝒮)
  have hpre : ∀ {𝒰 : Set (Set M)}, IsTorusDecomposition (𝓡∂ 3) 𝒰 →
      Canon.IsPi1Injective (ι ⁻¹' ⋃₀ 𝒰) := fun h => isPi1Injective_preimage hι.isEmbedding
    (sUnion_tori_subset_range hr h) (isPi1Injective_sUnion_tori h)
  have := ChartedSpace.locallyCompactSpace E3 N
  obtain ⟨C', P', f, hf, hrimP, hconn, hmeet⟩ := TorusPosition.exists_innermost_filling_tori hι hr o
    hb hπ₂ (isTwoSided_preimage_tori hι hr h) (isCompact_preimage_tori hι hr h)
    (manifoldInterior_preimage_tori hι hr h) (hpre h)
    (nonempty_homeomorph_pathComponentIn_tori hι hr h)
    (isTwoSided_preimage_tori hι hr h𝒮) (isCompact_preimage_tori hι hr h𝒮)
    (manifoldInterior_preimage_tori hι hr h𝒮) (hpre h𝒮)
    (nonempty_homeomorph_pathComponentIn_tori hι hr h𝒮) hback C
    (fun p hp => (hcirc p hp.1).imp fun γ hγ => ⟨hγ.1, hγ.2.1, hγ.2.2.trans fun y hy =>
      ⟨hy, mem_manifoldInterior (hl.2.1.subset_left hy.1)⟩⟩)
    hint hn₀' hne hpaths
  exact hl.false_of_filling h𝒮 hf hrimP hconn hmeet

end NormalSurfaces.TorusUniqueness
