/-
Essential pieces of the top circle at a dividing circle in least position.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.FrameSides
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartPieces
import Canon.Lemmas.Manifold3.Sweep.CircleLift
import Canon.Lemmas.Surface.BigonRungs
import Canon.Lemmas.Surface.NullArcBigon
import Canon.Lemmas.Surface.RelativeGeneralPosition
import Canon.Lemmas.Surface.SeparatingPair
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Position of the dividing circle

Let a bottom circle cross a circle of the level finitely often without a bigon. With it in its
place take the dividing circle with fewest crossings with that circle. A piece of the circle with a
null lift in the torus of its part bounds a bigon with the dividing circle there, which the
bottom circle crosses in rungs, so it could be pushed across them.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.HasEssentialPieces`: no piece of a circle has a null lift.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.position_of_least`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_bigon_of_null_piece`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_framed_essential_pieces_of`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_framed_essential_pieces`
-/

open Set Function Filter Topology Metric MarkedSurface
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L : Set M}

/-- Crossing everywhere is symmetric. -/
theorem transverse_symm {S : Type*} [TopologicalSpace S] {A B : Set S} (h : Transverse ∅ A B) :
    Transverse ∅ B A :=
  ⟨fun p hp hpM => CrossesAt.symm (h.1 p ⟨hp.2, hp.1⟩ hpM),
    fun p _ h' => absurd h' (notMem_empty p)⟩

/-- The circle of a disc on the level, with a parameter of period one. -/
theorem exists_level_circle [T2Space M] {D : Set M} (hD : IsProperDiscRel L D) :
    ∃ (c : Circle → L) (y : ℝ → L), Continuous c ∧ Injective c ∧ range c = Subtype.val ⁻¹' D ∧
      (∀ t, y t = c (Circle.exp (2 * π * t))) ∧ Continuous y ∧ Periodic y 1 ∧ InjOn y (Ico 0 1) ∧
      range y = Subtype.val ⁻¹' D ∧ IsClosed D := by
  obtain ⟨c, hc, hrange⟩ := hD.isSimpleClosedCurve_preimage
  obtain ⟨f, hf, hfD, -⟩ := hD
  refine ⟨c, fun t => c (Circle.exp (2 * π * t)), hc.continuous, hc.injective, hrange, fun t => rfl,
    hc.continuous.comp (by fun_prop), fun t => ?_, fun s hs t ht h => ?_, ?_,
    hfD ▸ (isCompact_range hf.continuous).isClosed⟩
  · show c (Circle.exp (2 * π * (t + 1))) = c (Circle.exp (2 * π * t))
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective h)
    have hst : s = t + m := by
      have := Real.two_pi_pos
      nlinarith
    have hm1 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    rw [hst, Int.abs_lt_one_iff.1 (by exact_mod_cast hm1 : |m| < 1), Int.cast_zero, add_zero]
  · refine (range_comp c _).trans ?_
    rw [show range (fun t : ℝ => Circle.exp (2 * π * t)) = univ from eq_univ_of_forall fun z => ?_,
      image_univ, hrange]
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ / (2 * π), by show Circle.exp _ = _; congr 1; field_simp⟩

omit [TopologicalSpace M] in
/-- The common points of two discs on the level, counted on the level. -/
theorem encard_inter_level (A B : Set M) :
    (A ∩ B ∩ L).encard = ((Subtype.val ⁻¹' A : Set L) ∩ Subtype.val ⁻¹' B).encard := by
  rw [← preimage_inter, ← Subtype.val_injective.injOn.encard_image,
    Subtype.image_preimage_coe, inter_comm L]

/-- The trace of a moved set on the level. -/
theorem preimage_image_of_move {k : M ≃ₜ M} {h : L ≃ₜ L} (hk : ∀ x : L, k x = h x)
    (hkL : k '' L = L) (D : Set M) :
    (Subtype.val ⁻¹' (k '' D) : Set L) = h '' (Subtype.val ⁻¹' D) := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨z, hz, hzx⟩ := hkL.ge x.2
    obtain rfl : y = z := k.injective (hyx.trans hzx.symm)
    exact ⟨⟨y, hz⟩, hy, Subtype.ext ((hk _).symm.trans hyx)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, hk y⟩

/-- Connectedness off a disc, read on the level. -/
theorem isPreconnected_level_compl {D : Set M} :
    IsPreconnected ((Subtype.val ⁻¹' D : Set L)ᶜ) ↔ IsPreconnected (L \ D) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, ← preimage_compl,
    Subtype.image_preimage_coe, Set.sdiff_eq]

/-- A part off a disc, read on the level. -/
theorem image_connectedComponentIn_level {D : Set M} {x : L} (hx : (x : M) ∉ D) :
    Subtype.val '' connectedComponentIn ((Subtype.val ⁻¹' D : Set L)ᶜ) x =
      connectedComponentIn (L \ D) x := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · refine (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, connectedComponentIn_subset _ _ hy⟩
  · have hsub := connectedComponentIn_subset (L \ D) (x : M)
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn (L \ D) (x : M) : Set L) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hsub.trans sdiff_subset)]
      exact isPreconnected_connectedComponentIn
    exact ⟨⟨y, (hsub hy).1⟩, hpre.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨x.2, hx⟩) (fun z hz => (hsub hz).2) hy, rfl⟩

/-- **A vertical pair crosses twice and has no bigon.** -/
theorem pair_on_level [T2Space M] {m D : Set M} (hS : Port.HasPlaneCharts L)
    (hm : IsProperDiscRel L m) (hD : IsProperDiscRel L D) (htwo : (m ∩ D ∩ L).ncard = 2)
    (hv : IsVerticalPair L m D) :
    Transverse ∅ (Subtype.val ⁻¹' D : Set L) (Subtype.val ⁻¹' m) ∧
      ¬Surface.HasBigon univ (Subtype.val ⁻¹' m : Set L) (Subtype.val ⁻¹' D) := by
  obtain ⟨cm, y, hcm, hcmi, hcmr, -, hy, hper, hinj, hyr, -⟩ := exists_level_circle hm
  obtain ⟨cD, -, hcD, hcDi, hcDr, -, -, -, -, -, hDc⟩ := exists_level_circle hD
  have hDf : ∀ x ∈ (Subtype.val ⁻¹' D : Set L), PlanarAt _ x {w | w.im = 0} := fun x hx => by
    obtain ⟨z, rfl⟩ := hcDr.ge hx
    exact hcDr ▸ Surface.planarAt_range_circle hS hcD hcDi z
  have hmf : ∀ x ∈ (Subtype.val ⁻¹' m : Set L), PlanarAt _ x {w | w.im = 0} := fun x hx => by
    obtain ⟨z, rfl⟩ := hcmr.ge hx
    exact hcmr ▸ Surface.planarAt_range_circle hS hcm hcmi z
  obtain ⟨-, hsep, hcomp⟩ := hv
  refine ⟨hyr ▸ Surface.transverse_of_separating hDf hy hper hinj (hyr.symm ▸ hmf)
    (fun h => hsep (isPreconnected_level_compl.1 h)) (fun x hx => ?_) ?_,
    Surface.not_hasBigon_of_separating hS (hDc.preimage continuous_subtype_val) hmf fun x hx => ?_⟩
  · obtain ⟨z, hz, hzm⟩ := (hcomp _ ⟨x.2, hx⟩).1
    obtain ⟨w, hw, rfl⟩ := (image_connectedComponentIn_level hx).ge hz
    exact ⟨w, hw, hyr ▸ hzm⟩
  · rw [hyr, ← preimage_inter, ← htwo, ← ncard_image_of_injective _ Subtype.val_injective,
      Subtype.image_preimage_coe, inter_comm L]
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_sdiff Subtype.val_injective,
      image_connectedComponentIn_level (D := D) hx, Subtype.image_preimage_coe]
    convert (hcomp _ ⟨x.2, hx⟩).2 using 1
    ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨(connectedComponentIn_subset _ _ h.1).1, h'⟩⟩,
      fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩

/-- The circle of a disc on the level is flat at each of its points. -/
theorem planarAt_level_circle [T2Space M] (hS : Port.HasPlaneCharts L) {D : Set M}
    (hD : IsProperDiscRel L D) :
    ∀ x ∈ (Subtype.val ⁻¹' D : Set L),
      PlanarAt (Subtype.val ⁻¹' D : Set L) x {w | w.im = 0} := fun x hx => by
  obtain ⟨c, -, hc, hci, hcr, -⟩ := exists_level_circle hD
  obtain ⟨z, rfl⟩ := hcr.ge hx
  exact hcr ▸ Surface.planarAt_range_circle hS hc hci z

namespace LevelFrame

/-- No piece of the circle of `K` at the dividing circle has a null lift in the torus of its
part. -/
def HasEssentialPieces {A A' D F : Set M} {α β : Fin 3 → ℤ} (Φ : LevelFrame L A A' D F α β)
    (K : Set M) : Prop :=
  ∀ i, i ≠ 0 → ∀ G : M → Circle × Circle, ContinuousOn G (Φ.part i ∩ L) →
    (∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ F) → InjOn G ((Φ.part i ∩ L) \ F) →
    G '' (Φ.part i ∩ L) = univ → (∀ x ∈ Φ.part i ∩ D ∩ L, (G x).1 = 1) →
    ∀ (e : ℝ → M) (a b : ℝ), Φ.IsPiece e i a b → ContinuousOn e (Icc a b) → InjOn e (Ioo a b) →
      MapsTo e (Icc a b) K → ∀ θ : ℝ → ℂ, ContinuousOn θ (Icc a b) →
        (∀ t ∈ Icc a b,
          G (e t) = (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) → θ a ≠ θ b

end LevelFrame

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {A A' : Set M}

namespace LevelBlocks

omit [T2Space M] in
/-- The level is compact. -/
theorem isCompact_level (X : LevelBlocks o L A A') : IsCompact L :=
  X.image_level ▸
    ((isClosed_singleton.preimage (X.blocks.contMDiff_height X.ε).continuous).isCompact.image
      X.map.continuous)

/-- **The bigon of a null piece.** A piece of a transverse circle with a null lift in the torus of
its part gives a bigon with the dividing circle in that part, and the bottom circle has none with
the dividing circle inside it. -/
theorem exists_bigon_of_null_piece (X : LevelBlocks o L A A') {D F K : Set M}
    (hF : IsProperDiscRel L F) (hK : IsProperDiscRel L K)
    (Φ : LevelFrame L A A' D F X.α X.β)
    (hfe' : ((Subtype.val ⁻¹' F : Set L) ∩ Subtype.val ⁻¹' K).Finite)
    (htrf : Transverse ∅ (Subtype.val ⁻¹' K : Set L) (Subtype.val ⁻¹' F)) {i : Fin 3} (hi : i ≠ 0)
    {G : M → Circle × Circle} (hG : ContinuousOn G (Φ.part i ∩ L))
    (hG1 : ∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ F) (hGi : InjOn G ((Φ.part i ∩ L) \ F))
    (hGu : G '' (Φ.part i ∩ L) = univ) (hGD : ∀ x ∈ Φ.part i ∩ D ∩ L, (G x).1 = 1)
    {e : ℝ → M} {a b : ℝ} (hp : Φ.IsPiece e i a b) (hec : ContinuousOn e (Icc a b))
    (hei : InjOn e (Ioo a b)) (hee : MapsTo e (Icc a b) K) {θ : ℝ → ℂ}
    (hθ : ContinuousOn θ (Icc a b))
    (hlift : ∀ t ∈ Icc a b,
      G (e t) = (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im)))
    (hnull : θ a = θ b) :
    ∃ W ⊆ (Subtype.val ⁻¹' Φ.part i : Set L),
      Surface.HasBigon W (Subtype.val ⁻¹' F) (Subtype.val ⁻¹' K) ∧
      ¬Surface.HasBigon W (Subtype.val ⁻¹' F : Set L) (Subtype.val ⁻¹' D) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hS := X.hasPlaneCharts
  obtain ⟨cE', yE', hcE', hcE'i, hcE'r, hyE'c, hyE', hperE', hinjE', hyE'r, -⟩ :=
    exists_level_circle hK
  obtain ⟨cf, -, hcf, hcfi, hcfr, -, -, -, -, -, hFc⟩ := exists_level_circle hF
  set e' : Set L := Subtype.val ⁻¹' K
  set f : Set L := Subtype.val ⁻¹' F
  obtain ⟨hU, hcl, hfr, hout⟩ := Φ.part_sides hS hFc hi
  set U : Set L := Subtype.val ⁻¹' (Φ.part i \ F)
  replace hfr : frontier U = f := hfr
  -- the piece on the level
  have hmem : ∀ t ∈ Icc a b, e t ∈ L ∧ e t ∈ Φ.part i := fun t ht =>
    ⟨(hp.mapsTo ht).2, (hp.mapsTo ht).1⟩
  classical
  set γ : ℝ → L := fun t =>
    if h : t ∈ Icc a b then ⟨e t, (hmem t h).1⟩ else ⟨e a, (hp.mapsTo (left_mem_Icc.2 hp.lt.le)).2⟩
  have hγv : ∀ t ∈ Icc a b, (γ t : M) = e t := fun t ht => by simp only [γ, dif_pos ht]
  have hγc : ContinuousOn γ (Icc a b) :=
    IsInducing.subtypeVal.continuousOn_iff.2 (hec.congr hγv)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hp.lt.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hp.lt.le
  have hγf : γ a ∈ f ∧ γ b ∈ f :=
    ⟨show (γ a : M) ∈ F by rw [hγv a ha]; exact hp.start_mem,
      show (γ b : M) ∈ F by rw [hγv b hb]; exact hp.end_mem⟩
  have hγU : ∀ t ∈ Ioo a b, γ t ∈ U := fun t ht => by
    show (γ t : M) ∈ Φ.part i \ F
    rw [hγv t (Ioo_subset_Icc_self ht)]
    exact ⟨(hmem t (Ioo_subset_Icc_self ht)).2, hp.notMem t ht⟩
  have hγe : ∀ t ∈ Icc a b, γ t ∈ e' := fun t ht => by
    show (γ t : M) ∈ K
    rw [hγv t ht]; exact hee ht
  have hγi : InjOn γ (Ioo a b) := fun s hs t ht h => hei hs ht (by
    rw [← hγv s (Ioo_subset_Icc_self hs), ← hγv t (Ioo_subset_Icc_self ht), h])
  -- its times on the circle
  obtain ⟨τ, hτ, hτγ⟩ : ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc a b) ∧
      ∀ t ∈ Icc a b, yE' (τ t) = γ t := by
    have hemb : IsEmbedding cE' := (hcE'.isClosedEmbedding hcE'i).isEmbedding
    choose! φ hφ using fun t (ht : t ∈ Icc a b) => hcE'r.ge (hγe t ht)
    have hφc : ContinuousOn φ (Icc a b) :=
      hemb.toIsInducing.continuousOn_iff.2 (hγc.congr hφ)
    obtain ⟨ψ, hψ, hψφ⟩ : ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc a b) ∧
        ∀ t ∈ Icc a b, Circle.exp (ψ t) = φ t := by
      simpa [Sweep.HasLift, image_id] using Sweep.hasLift_image_convex (f := φ) (D := id)
        isCompact_Icc (convex_Icc a b) continuousOn_id (injOn_id _) (by simpa using hφc)
    refine ⟨fun t => ψ t / (2 * π), hψ.div_const _, fun t ht => ?_⟩
    rw [hyE'c, show 2 * π * (ψ t / (2 * π)) = ψ t by field_simp, hψφ t ht, hφ t ht]
  have hT : {u ∈ Ico (0 : ℝ) 1 | yE' u ∈ f}.Finite := Finite.of_finite_image
    (hfe'.subset (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hu.2, hyE'r ▸ mem_range_self u⟩))
    (hinjE'.mono fun u hu => hu.1)
  obtain ⟨n, ν, hn, hνm, hνn, -, -, -, hνf, hνoff⟩ :=
    exists_cut_times hperE' hT ⟨τ a, by rw [hτγ a ha]; exact hγf.1⟩
  set c₀ := (a + b) / 2
  have hc₀ : c₀ ∈ Ioo a b := by
    constructor <;> simp only [c₀] <;> linarith [hp.lt]
  obtain ⟨k, j, -, hkj⟩ := Surface.exists_interval_of_cuts hn hνn (τ c₀)
  set s := ν j + k
  set t := ν (j + 1) + k
  have hshift : ∀ u, yE' (u + k) = yE' u := fun u => by simpa using hperE'.int_mul k u
  have hsf : yE' s ∈ f ∧ yE' t ∈ f := ⟨(hshift _).symm ▸ hνf j, (hshift _).symm ▸ hνf (j + 1)⟩
  have hoff : ∀ u ∈ Ioo s t, yE' u ∉ f := fun u hu => by
    rw [show u = u - k + k by ring, hshift]
    exact hνoff j _
      ⟨by simp only [s] at hu; linarith [hu.1], by simp only [t] at hu; linarith [hu.2]⟩
  have hτoff : ∀ u ∈ Ioo a b, yE' (τ u) ∉ f := fun u hu h => by
    rw [hτγ u (Ioo_subset_Icc_self hu)] at h
    exact (hγU u hu).2 h
  have hinside : ∀ u ∈ Ioo a b, τ u ∈ Ioo s t := by
    have h0 : τ c₀ ∈ Ioo s t := by
      refine ⟨lt_of_le_of_ne (by simp only [s]; linarith [hkj.1]) fun h => hτoff c₀ hc₀ (h ▸ hsf.1),
        by simp only [t]; linarith [hkj.2]⟩
    intro u hu
    have hsub := (isPreconnected_Ioo.image τ (hτ.mono Ioo_subset_Icc_self)).Icc_subset
      (mem_image_of_mem τ hc₀) (mem_image_of_mem τ hu)
    have hsub' := (isPreconnected_Ioo.image τ (hτ.mono Ioo_subset_Icc_self)).Icc_subset
      (mem_image_of_mem τ hu) (mem_image_of_mem τ hc₀)
    by_contra h
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · obtain ⟨v, hv, hvs⟩ := hsub' ⟨h, h0.1.le⟩
      exact hτoff v hv (hvs ▸ hsf.1)
    · obtain ⟨v, hv, hvt⟩ := hsub ⟨h0.2.le, h⟩
      exact hτoff v hv (hvt ▸ hsf.2)
  have hτI : ∀ u ∈ Icc a b, τ u ∈ Icc s t := fun u hu => by
    rw [← closure_Ioo hp.lt.ne] at hu hτ
    refine closure_minimal ?_ isClosed_Icc (hτ.image_closure (mem_image_of_mem τ hu))
    exact image_subset_iff.2 fun v hv => Ioo_subset_Icc_self (hinside v hv)
  have hτinj : InjOn τ (Ioo a b) := fun u hu v hv h => hγi hu hv (by
    rw [← hτγ u (Ioo_subset_Icc_self hu), ← hτγ v (Ioo_subset_Icc_self hv), h])
  have hτend : ∀ u, u = a ∨ u = b → τ u = s ∨ τ u = t := fun u hu => by
    have hu' : u ∈ Icc a b := by rcases hu with rfl | rfl <;> assumption
    have hmemf : yE' (τ u) ∈ f := by
      rw [hτγ u hu']
      rcases hu with rfl | rfl
      exacts [hγf.1, hγf.2]
    by_contra! h
    exact hoff _
      ⟨lt_of_le_of_ne (hτI u hu').1 (Ne.symm h.1), lt_of_le_of_ne (hτI u hu').2 h.2⟩ hmemf
  have hτne : τ a ≠ τ b := by
    intro h
    have hne' : τ c₀ ≠ τ a := fun hh => by
      rcases hτend a (Or.inl rfl) with h' | h'
      · exact (hinside c₀ hc₀).1.ne' (hh.trans h')
      · exact (hinside c₀ hc₀).2.ne (hh.trans h')
    rcases lt_or_gt_of_ne hne' with h' | h'
    · obtain ⟨u, hu, huv⟩ := intermediate_value_Ioo' hc₀.1.le
          (hτ.mono (Icc_subset_Icc_right hc₀.2.le))
        (show (τ c₀ + τ a) / 2 ∈ Ioo (τ c₀) (τ a) by constructor <;> linarith)
      obtain ⟨v, hv, hvv⟩ := intermediate_value_Ioo hc₀.2.le
          (hτ.mono (Icc_subset_Icc_left hc₀.1.le))
        (show (τ c₀ + τ a) / 2 ∈ Ioo (τ c₀) (τ b) by constructor <;> linarith)
      have := hτinj ⟨hu.1, hu.2.trans hc₀.2⟩ ⟨hc₀.1.trans hv.1, hv.2⟩ (huv.trans hvv.symm)
      linarith [hu.2, hv.1]
    · obtain ⟨u, hu, huv⟩ := intermediate_value_Ioo hc₀.1.le
          (hτ.mono (Icc_subset_Icc_right hc₀.2.le))
        (show (τ c₀ + τ a) / 2 ∈ Ioo (τ a) (τ c₀) by constructor <;> linarith)
      obtain ⟨v, hv, hvv⟩ := intermediate_value_Ioo' hc₀.2.le
          (hτ.mono (Icc_subset_Icc_left hc₀.1.le))
        (show (τ c₀ + τ a) / 2 ∈ Ioo (τ b) (τ c₀) by constructor <;> linarith)
      have := hτinj ⟨hu.1, hu.2.trans hc₀.2⟩ ⟨hc₀.1.trans hv.1, hv.2⟩ (huv.trans hvv.symm)
      linarith [hu.2, hv.1]
  have hst : s < t := (hinside c₀ hc₀).1.trans (hinside c₀ hc₀).2
  have hcover : ∀ v ∈ Icc s t, yE' v ∈ γ '' Icc a b := fun v hv => by
    have hsub := (isPreconnected_Icc.image τ hτ).Icc_subset (a := s) (b := t) ?_ ?_ hv
    · obtain ⟨u, hu, rfl⟩ := hsub
      exact ⟨u, hu, (hτγ u hu).symm⟩
    all_goals
      rcases hτend a (Or.inl rfl) with h1 | h1 <;> rcases hτend b (Or.inr rfl) with h2 | h2 <;>
        first
          | exact absurd (h1.trans h2.symm) hτne
          | exact ⟨a, ha, h1⟩
          | exact ⟨b, hb, h2⟩
  have hends : yE' s ∈ ({γ a, γ b} : Set L) ∧ yE' t ∈ ({γ a, γ b} : Set L) := by
    rw [← hτγ a ha, ← hτγ b hb]
    rcases hτend a (Or.inl rfl) with h1 | h1 <;> rcases hτend b (Or.inr rfl) with h2 | h2 <;>
      first
        | exact absurd (h1.trans h2.symm) hτne
        | (rw [h1, h2]; exact ⟨Or.inl rfl, Or.inr rfl⟩)
        | (rw [h1, h2]; exact ⟨Or.inr rfl, Or.inl rfl⟩)
  have hγcl : ∀ u ∈ Icc a b, γ u ∈ closure U := fun u hu => by
    rw [hcl]
    show (γ u : M) ∈ Φ.part i
    rw [hγv u hu]
    exact (hmem u hu).2
  have hne : γ a ≠ γ b := by
    intro h
    obtain ⟨q, hq⟩ := Surface.exists_eq_add_intCast_of_eq hperE' hinjE'
      (show yE' s = yE' t by
        rw [← h, pair_eq_singleton] at hends
        exact hends.1.trans hends.2.symm)
    have hle1 : t ≤ s + 1 := by
      simp only [s, t]
      linarith [hνn j ▸ hνm.monotone (show j + 1 ≤ j + n by omega)]
    have hq1 : q = 1 := by
      have h1 : (0 : ℝ) < q := by linarith
      have h2 : (q : ℝ) ≤ 1 := by linarith
      have h1' : (0 : ℤ) < q := by exact_mod_cast h1
      have h2' : q ≤ 1 := by exact_mod_cast h2
      omega
    rw [hq1, Int.cast_one] at hq
    -- the whole circle would stay on one side
    have hall : ∀ v, yE' v ∈ closure U := fun v => by
      have hv := Int.floor_le (v - s)
      have hv' := Int.lt_floor_add_one (v - s)
      obtain ⟨u, hu, huv⟩ := hcover (v - ⌊v - s⌋) ⟨by linarith, by linarith⟩
      rw [show yE' v = yE' (v - ⌊v - s⌋) by
        simpa using (hperE'.sub_int_mul_eq ⌊v - s⌋ (x := v)).symm,
        ← huv]
      exact hγcl u hu
    have hmem' : γ a ∈ e' := hγe a ha
    obtain ⟨v₀, hv₀⟩ := hyE'r.ge hmem'
    rcases Surface.eventually_mem_or_of_crossing (X := f) (O := univ) (p := γ a) hU (hγcl a ha)
        (fun hh => ((mem_compl_iff _ _).1 (closure_compl (s := closure U) ▸ hout hγf.1)) hh)
        isOpen_univ (mem_univ _) (by rw [inter_univ, hfr]) hyE' hperE' hinjE' hv₀
        (hyE'r.symm ▸ (transverse_symm htrf).1 (γ a) ⟨hγf.1, hmem'⟩ (notMem_empty _)) with
      ⟨-, hh⟩ | ⟨-, hh⟩ <;>
    · obtain ⟨v, hv⟩ := hh.exists
      exact hv (hall v)
  -- the chart of the null piece
  have hGv : ∀ x ∈ closure U, (x : M) ∈ Φ.part i ∩ L := fun x hx => ⟨hcl.le hx, x.2⟩
  have hLc : IsCompact L := X.isCompact_level
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have hfS : Surface.IsSimpleClosedCurve (frontier U) :=
    hfr ▸ hF.isSimpleClosedCurve_preimage
  obtain ⟨ch, Γ₁, Γ₂, Lp, u, v, hcut, hcell, hsph, hin, hLp, hu, hv, hmer⟩ :=
    Surface.exists_bigonChart_of_null_arc
      (fun x => hS x) hU hfS (hfr ▸ hout) (G := G ∘ Subtype.val)
      (hG.comp continuous_subtype_val.continuousOn hGv)
      (fun x hx => (hG1 _ (hGv x hx)).trans (by rw [hfr]; rfl))
      (fun x hx y hy h => Subtype.ext (hGi ⟨⟨hx.1, x.2⟩, hx.2⟩ ⟨⟨hy.1, y.2⟩, hy.2⟩ h))
      (by
        rw [image_comp, hcl, Subtype.image_preimage_coe, inter_comm L]
        exact hGu)
      hp.lt hγc hγi hγU (hfr.ge hγf.1) (hfr.ge hγf.2) hne hθ
      (fun t ht => by rw [comp_apply, hγv t ht]; exact hlift t ht) hnull
  obtain ⟨hm, hm1, hm2, -, hmb, hmc, hmA, -⟩ :=
    Surface.exists_map_halves hcut.left hcut.arc hcut.left_inter_arc
  have hmm : MapsTo hm (closedBall 0 1) ch.target := fun z hz =>
    hcell (hmc.le (mem_image_of_mem hm hz))
  have hd' : Port.IsDiscMap (ch.symm ∘ hm) :=
    ⟨ch.symm.continuousOn.comp hm.continuous.continuousOn hmm,
      ch.symm.injOn.comp hm.injective.injOn hmm⟩
  have hcellU : ∀ w ∈ Jordan.cell (Γ₁ ∪ Lp), ch.symm w ∈ closure U := by
    rintro w (hw | hw | hw)
    · exact subset_closure (hin hw)
    · exact frontier_subset_closure ((hsph _ (ch.map_target (hcell (Or.inr (Or.inl hw))))).2
        (by rw [ch.right_inv (hcell (Or.inr (Or.inl hw)))]; exact hcut.union_eq ▸ Or.inl hw))
    · obtain ⟨u', hu', huw⟩ := hLp.le (mem_image_of_mem ch.symm hw)
      exact huw ▸ hγcl u' hu'
  have hup : ∀ z, ‖z‖ = 1 → 0 ≤ z.im → (ch.symm ∘ hm) z ∈ f := fun z hz hz' => by
    have hw := hmA z hz hz'
    rw [← hfr, comp_apply, hsph _ (ch.map_target (hcell (Or.inr (Or.inl hw)))),
      ch.right_inv (hcell (Or.inr (Or.inl hw)))]
    exact hcut.union_eq ▸ Or.inl hw
  have hbig := Surface.hasBigon_of_arc hS hd' hyE' hperE' hinjE'
    (by rw [hyE'r]; exact transverse_symm htrf) (by rw [hyE'r, inter_comm]; exact hfe') hup
    (fun z hz hzf => (hin (hmb.le (mem_image_of_mem hm hz)) : (_ : L) ∈ U).2 hzf) hst
    (fun w hw => by
      obtain ⟨u', hu', huw⟩ := hcover w hw
      obtain ⟨z, hz, hzu⟩ := hLp.ge (mem_image_of_mem γ hu')
      obtain ⟨z', hz', rfl⟩ := hmc.ge (Or.inr (Or.inr hz))
      exact ⟨z', hz', hzu.trans huw⟩)
    hoff
    (by
      rcases hends.1 with h' | h'
      · exact ⟨1, by simp, by simp, by rw [comp_apply, hm1, hu, h']⟩
      · exact ⟨-1, by simp, by simp, by rw [comp_apply, hm2, hv, mem_singleton_iff.1 h']⟩)
    (by
      rcases hends.2 with h' | h'
      · exact ⟨1, by simp, by simp, by rw [comp_apply, hm1, hu, h']⟩
      · exact ⟨-1, by simp, by simp, by rw [comp_apply, hm2, hv, mem_singleton_iff.1 h']⟩)
    (fun h => by
      rcases hτend a (Or.inl rfl) with h1 | h1 <;> rcases hτend b (Or.inr rfl) with h2 | h2 <;>
        first
          | exact hτne (h1.trans h2.symm)
          | (exact hne (by rw [← hτγ a ha, ← hτγ b hb, h1, h2, h])))
  rw [hyE'r] at hbig
  refine ⟨_, ?_, hbig, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hcl.le (hcellU _ (hmc.le (mem_image_of_mem hm hz)))
  rintro ⟨d', hd'c, hd'i, hd'F, hd'u, hd'l, -, hd'r⟩
  have hwm : ∀ x, ((Circle.exp (-x) : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun x =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have him : ∀ x : ℝ, ((Circle.exp (-x) : Circle) : ℂ).im = -Real.sin x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hcellx : ∀ z ∈ closedBall (0 : ℂ) 1, d' z ∈ ch.source ∧
      ch (d' z) ∈ Jordan.cell (Γ₁ ∪ Lp) ∧ d' z ∈ closure U := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hd'F hz
    have hwc := hmc.le (mem_image_of_mem hm hw)
    rw [← hwz, comp_apply]
    exact ⟨ch.map_target (hcell hwc), by rwa [ch.right_inv (hcell hwc)], hcellU _ hwc⟩
  set δ : ℝ → ℂ := fun x => ch (d' (Circle.exp (-x) : Circle))
  have hexpc : Continuous fun x : ℝ => ((Circle.exp (-x) : Circle) : ℂ) := by fun_prop
  obtain ⟨x, hx, hxne⟩ := hmer δ 0 π Real.pi_pos
    (ch.continuousOn.comp (hd'c.comp hexpc.continuousOn fun x _ => hwm x)
      fun x _ => (hcellx _ (hwm x)).1)
    (fun p hp q hq h => by
      have h1 : (Circle.exp (-p) : Circle) = Circle.exp (-q) := Subtype.ext (hd'i (hwm p) (hwm q)
        (ch.injOn (hcellx _ (hwm p)).1 (hcellx _ (hwm q)).1 h))
      obtain ⟨j', hj'⟩ := Circle.exp_eq_exp.1 h1
      have hlt : |(j' : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2, Real.pi_pos]
      rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hlt : |j'| < 1), Int.cast_zero] at hj'
      linarith)
    (fun x _ => (hcellx _ (hwm x)).2.1)
    ((hsph _ (hcellx _ (hwm 0)).1).1 (hfr.ge (hd'u _ (Circle.norm_coe _) (by simp))))
    ((hsph _ (hcellx _ (hwm π)).1).1 (hfr.ge (hd'u _ (Circle.norm_coe _) (by simp))))
    (fun x hx h => by
      have hs' : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      exact hd'r _ (Circle.norm_coe _) (by rw [him]; linarith)
        ⟨hfr.le ((hsph _ (hcellx _ (hwm x)).1).2 h),
          hd'l _ (Circle.norm_coe _) (by rw [him]; linarith)⟩)
  refine hxne ?_
  rw [comp_apply, ch.left_inv (hcellx _ (hwm x)).1]
  have hs' : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hxd : d' (Circle.exp (-x) : Circle) ∈ (Subtype.val ⁻¹' D : Set L) :=
    hd'l _ (Circle.norm_coe _) (by rw [him]; linarith)
  exact hGD _ ⟨⟨hcl.le (hcellx _ (hwm x)).2.2, hxd⟩, Subtype.coe_prop _⟩

/-- **Essential pieces at the dividing circle.** If the bottom circle of framed discs crosses a
circle finitely often without a bigon, some dividing circle for it crosses that circle finitely
often, and no piece of that between two points of the dividing circle has a null lift in the
torus of a part. It may be sought among the circles with a property that the given one has and
that isotopies of the level keeping the bottom circle preserve. -/
theorem exists_framed_essential_pieces_of (X : LevelBlocks o L A A') {D₁ F₀ K : Set M}
    (Q : Set L → Prop) (hQ₀ : Q (Subtype.val ⁻¹' F₀))
    (hQ : ∀ (f : Set L) (H : I → L ≃ₜ L), Continuous (fun q : I × L => H q.1 q.2) →
      H 0 = Homeomorph.refl L → H 1 '' (Subtype.val ⁻¹' D₁) = Subtype.val ⁻¹' D₁ → Q f →
      Q (H 1 '' f))
    (hK : IsProperDiscRel L K) (h₀ : X.IsFramed D₁ F₀)
    (hde' : ((Subtype.val ⁻¹' D₁ : Set L) ∩ Subtype.val ⁻¹' K).Finite)
    (htrd : Transverse ∅ (Subtype.val ⁻¹' K : Set L) (Subtype.val ⁻¹' D₁))
    (hnob : ¬Surface.HasBigon univ (Subtype.val ⁻¹' D₁ : Set L) (Subtype.val ⁻¹' K)) :
    ∃ D₂ F₂, X.IsFramed D₂ F₂ ∧ (Subtype.val ⁻¹' D₂ : Set L) = Subtype.val ⁻¹' D₁ ∧
      (F₂ ∩ K ∩ L).Finite ∧
      Transverse ∅ (Subtype.val ⁻¹' K : Set L) (Subtype.val ⁻¹' F₂) ∧
      Q (Subtype.val ⁻¹' F₂) ∧
      (∀ D₃ F₃, X.IsFramed D₃ F₃ → Q (Subtype.val ⁻¹' F₃) →
        (Subtype.val ⁻¹' D₃ : Set L) = Subtype.val ⁻¹' D₁ →
        (∀ x : L, (x : M) ∈ F₃ → (x : M) ∈ D₁ → (x : M) ∉ K) →
        (F₂ ∩ K ∩ L).encard ≤ (F₃ ∩ K ∩ L).encard) ∧
      (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D₂ → (x : M) ∉ K) ∧
      ∀ D₃ F₃, X.IsFramed D₃ F₃ → (Subtype.val ⁻¹' D₃ : Set L) = Subtype.val ⁻¹' D₁ →
        (Subtype.val ⁻¹' F₃ : Set L) = Subtype.val ⁻¹' F₂ →
        ∀ Φ : LevelFrame L A A' D₃ F₃ X.α X.β, Φ.HasEssentialPieces K := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hS := X.hasPlaneCharts
  obtain ⟨cE', yE', hcE', hcE'i, hcE'r, hyE'c, hyE', hperE', hinjE', hyE'r, -⟩ :=
    exists_level_circle hK
  obtain ⟨cd, yd, hcd, hcdi, hcdr, -, hyd, hperd, hinjd, hydr, hDc⟩ :=
    exists_level_circle h₀.1.1.1.1
  set e' : Set L := Subtype.val ⁻¹' K with he'def
  set d : Set L := Subtype.val ⁻¹' D₁ with hddef
  have hdf : ∀ x ∈ d, PlanarAt d x {w | w.im = 0} := fun x hx => by
    obtain ⟨z, rfl⟩ := hcdr.ge hx
    exact hcdr ▸ Surface.planarAt_range_circle hS hcd hcdi z
  have he'f : ∀ x ∈ e', PlanarAt e' x {w | w.im = 0} := fun x hx => by
    obtain ⟨z, rfl⟩ := hcE'r.ge hx
    exact hcE'r ▸ Surface.planarAt_range_circle hS hcE' hcE'i z
  -- the two circles of a frame on that bottom circle
  have hfd : ∀ {D₂ F₂}, X.IsFramed D₂ F₂ → (Subtype.val ⁻¹' D₂ : Set L) = d →
      Transverse ∅ (Subtype.val ⁻¹' F₂ : Set L) d ∧
      ((Subtype.val ⁻¹' F₂ : Set L) ∩ d).Finite := by
    intro D₂ F₂ h hD₂
    obtain ⟨Φ⟩ := h.2.2.1
    have ht : Transverse ∅ (Subtype.val ⁻¹' F₂ : Set L) d :=
      ⟨fun p hp _ => hD₂ ▸ Φ.crossesAt_bottom_dividing hS
        (show p ∈ (Subtype.val ⁻¹' D₂ : Set L) from hD₂.ge hp.2) hp.1,
        fun p _ h' => absurd h' (notMem_empty p)⟩
    refine ⟨ht, ?_⟩
    obtain ⟨cf, -, hcf, hcfi, hcfr, -⟩ := exists_level_circle h.2.1.1.1.1
    refine Surface.finite_inter_of_transverse ht (Surface.isCurveDiagram_union_of_transverse
      (hcfr ▸ isCompact_range hcf) (hcdr ▸ isCompact_range hcd) (fun x hx => ?_) hdf ht)
    obtain ⟨z, rfl⟩ := hcfr.ge hx
    exact hcfr ▸ Surface.planarAt_range_circle hS hcf hcfi z
  set P : Set M × Set M → Prop := fun p => X.IsFramed p.1 p.2 ∧
    (Subtype.val ⁻¹' p.1 : Set L) = d ∧ (∀ x : L, (x : M) ∈ p.2 → x ∈ d → (x : M) ∉ K) ∧
      Q (Subtype.val ⁻¹' p.2)
  have hmove : ∀ {D₂ F₂}, X.IsFramed D₂ F₂ → (Subtype.val ⁻¹' D₂ : Set L) = d →
      ∀ H : I → L ≃ₜ L, Continuous (fun q : I × L => H q.1 q.2) → H 0 = Homeomorph.refl L →
        H 1 '' d = d →
        ∃ D₃ F₃, X.IsFramed D₃ F₃ ∧ (Subtype.val ⁻¹' D₃ : Set L) = d ∧
          (Subtype.val ⁻¹' F₃ : Set L) = H 1 '' (Subtype.val ⁻¹' F₂) := by
    intro D₂ F₂ h hD₂ H hc h0 hHd
    obtain ⟨k, -, hk, hkL, -, -, hkF⟩ := X.exists_move H hc h0
    exact ⟨k '' D₂, k '' F₂, hkF _ _ h, by rw [preimage_image_of_move hk hkL, hD₂, hHd],
      preimage_image_of_move hk hkL F₂⟩
  obtain ⟨p₀, hp₀, hp₀f⟩ : ∃ p, P p ∧ ((Subtype.val ⁻¹' p.2 : Set L) ∩ e').Finite := by
    obtain ⟨H, hc, h0, hHd, hdis⟩ := Surface.exists_slide_off hdf (inter_comm d e' ▸ hde')
      (hfd h₀ rfl).2 inter_subset_right
    obtain ⟨D₂, F₂, h₂, hD₂, hF₂⟩ := hmove h₀ rfl H hc h0 hHd
    have htri : ∀ x : L, (x : M) ∈ F₂ → x ∈ d → (x : M) ∉ K := fun x hxF hxd => by
      intro hxE'
      refine disjoint_left.1 hdis ?_ (show x ∈ e' from hxE')
      rw [image_inter (H 1).injective, hHd, ← hF₂]
      exact ⟨hxF, hxd⟩
    obtain ⟨cf, -, hcf, hcfi, hcfr, -⟩ := exists_level_circle h₂.2.1.1.1.1
    obtain ⟨K, hKc, hK0, hKfix, hKfin⟩ := Surface.exists_finite_crossings_fixing
      (hDc.preimage continuous_subtype_val) (hcE'r ▸ isCompact_range hcE') he'f
      (L := (Subtype.val ⁻¹' F₂ : Set L))
      (Surface.isCurveDiagram_of_planarAt (hcfr ▸ isCompact_range hcf) (fun x hx => by
        obtain ⟨z, rfl⟩ := hcfr.ge hx
        exact hcfr ▸ Surface.planarAt_range_circle hS hcf hcfi z) (hfd h₂ hD₂).2)
      fun x hx' hx h => htri x h hx hx'
    obtain ⟨D₃, F₃, h₃, hD₃, hF₃⟩ :=
      hmove h₂ hD₂ K hKc hK0 ((EqOn.image_eq hKfix).trans (image_id _))
    refine ⟨(D₃, F₃), ⟨h₃, hD₃, fun x hxF hxd => ?_, ?_⟩, ?_⟩
    · obtain ⟨z, hz, hzx⟩ := hF₃.le hxF
      rw [(K 1).injective (hzx.trans (hKfix x hxd).symm)] at hz
      exact htri x hz hxd
    · rw [hF₃]
      refine hQ _ K hKc hK0 ((EqOn.image_eq hKfix).trans (image_id _)) ?_
      rw [hF₂]
      exact hQ _ H hc h0 hHd hQ₀
    · rw [hF₃, inter_comm]
      exact hKfin
  obtain ⟨⟨D₂, F₂⟩, ⟨h₂, hD₂, htri⟩, hleast⟩ := exists_minimalFor_of_wellFoundedLT P
    (fun p => ((Subtype.val ⁻¹' p.2 : Set L) ∩ e').encard) ⟨p₀, hp₀⟩
  obtain ⟨htri, hQf⟩ : (∀ x : L, (x : M) ∈ F₂ → x ∈ d → (x : M) ∉ K) ∧
      Q (Subtype.val ⁻¹' F₂) := htri
  dsimp only at h₂ hD₂
  set f : Set L := Subtype.val ⁻¹' F₂ with hfdef
  have hle : ∀ q, P q → (f ∩ e').encard ≤ ((Subtype.val ⁻¹' q.2 : Set L) ∩ e').encard := fun q hq =>
    (le_total _ _).elim id fun h => hleast hq h
  have hfe' : (f ∩ e').Finite := encard_lt_top_iff.1
    ((hle p₀ hp₀).trans_lt hp₀f.encard_lt_top)
  obtain ⟨cf, -, hcf, hcfi, hcfr, -, -, -, -, -, hFc⟩ := exists_level_circle h₂.2.1.1.1.1
  replace hcfr : range cf = f := hcfr
  have hff : ∀ x ∈ f, PlanarAt f x {w | w.im = 0} := fun x hx => by
    obtain ⟨z, rfl⟩ := hcfr.ge hx
    exact hcfr ▸ Surface.planarAt_range_circle hS hcf hcfi z
  have hcompete : ∀ H : I → L ≃ₜ L, Continuous (fun q : I × L => H q.1 q.2) →
      H 0 = Homeomorph.refl L → H 1 '' d = d → (∀ x ∈ H 1 '' f, x ∈ d → x ∉ e') →
      (f ∩ e').encard ≤ (H 1 '' f ∩ e').encard := by
    intro H hc h0 hHd htri'
    obtain ⟨D₃, F₃, h₃, hD₃, hF₃⟩ := hmove h₂ hD₂ H hc h0 hHd
    exact (hle (D₃, F₃) ⟨h₃, hD₃, fun x hxF => htri' x (hF₃.le hxF),
      hF₃.symm ▸ hQ _ H hc h0 hHd hQf⟩).trans_eq (by rw [hF₃])
  have htrf : Transverse ∅ e' f := by
    refine Surface.transverse_of_least_fixing he'f hff (inter_comm f e' ▸ hfe')
      (hDc.preimage continuous_subtype_val) (disjoint_left.2 fun x hx hxd => htri x hx.2 hxd hx.1)
      fun H hc h0 hfix => ?_
    rw [inter_comm e', inter_comm e']
    refine hcompete H hc h0 ((EqOn.image_eq hfix).trans (image_id _)) ?_
    rintro _ ⟨z, hz, rfl⟩ hxd
    have hzz : H 1 z = z := (H 1).injective (hfix _ hxd)
    rw [hzz] at hxd ⊢
    exact htri z hz hxd
  refine ⟨D₂, F₂, h₂, hD₂, ?_, htrf, hQf, fun D₃ F₃ h₃ hQ₃ hD₃ hne => ?_,
    fun x hxF hxD => htri x hxF ((Set.ext_iff.1 hD₂ x).1 hxD), ?_⟩
  · rw [inter_comm _ L, ← Subtype.image_preimage_coe, preimage_inter]
    exact hfe'.image _
  · rw [encard_inter_level, encard_inter_level]
    exact hle (D₃, F₃) ⟨h₃, hD₃, hne, hQ₃⟩
  intro D₃ F₃ h₃ hD₃ hF₃ Φ i hi G hG hG1 hGi hGu hGD e a b hp hec hei hee θ hθ hlift hnull
  obtain ⟨W, -, hbig, hbd⟩ := X.exists_bigon_of_null_piece h₃.2.1.1.1.1 hK Φ
    (by rw [hF₃]; exact hfe') (by rw [hF₃]; exact htrf) hi hG hG1
    hGi hGu hGD hp hec hei hee hθ hlift hnull
  rw [hF₃, hD₃] at hbd
  rw [hF₃] at hbig
  obtain ⟨htfd, hffd⟩ := hfd h₂ hD₂
  rcases Surface.exists_push_or_hasBigon hS hcf hcfi hcE' hcE'i
      (by rw [hcfr, hcE'r]; exact htrf) hyd hperd hinjd (by rw [hcfr, hydr]; exact htfd)
      (by rw [hcE'r, hydr]; exact htrd) (by rw [hcfr, hydr, inter_comm]; exact hffd)
      (by rw [hcE'r, hydr]; exact hde')
      (by rw [hcfr, hcE'r, hydr]; exact fun z hz hz' hzd => htri z hz hzd hz')
      (by
        rw [hcfr, hydr]
        have hsp : (0 : ℂ) ∈ spots := ⟨0, 0, by simp, by simp⟩
        set u₀ : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
        obtain ⟨hxD, hxL⟩ := (Φ.range_bank 0 hsp).le (mem_range_self u₀)
        exact ⟨⟨_, hxL⟩, hD₃.le (show (⟨_, hxL⟩ : L) ∈ (Subtype.val ⁻¹' D₃ : Set L) from hxD),
          Or.inl (hF₃.le (show (⟨_, hxL⟩ : L) ∈ (Subtype.val ⁻¹' F₃ : Set L) from
            (Φ.bank_mem_dividing 0 hsp u₀).2 (by simp [u₀])))⟩)
      (F := W) (by rw [hcfr, hcE'r]; exact hbig) with
    ⟨H, hc, h0, hHd, z, hz, hsub⟩ | hb' | hb'
  · rw [hydr] at hHd
    rw [hcfr, hcE'r] at hz hsub
    refine (hcompete H hc h0 hHd fun x hxf hxd hxe' => ?_).not_gt
      ((encard_mono hsub).trans_lt (hfe'.sdiff.encard_lt_encard (sdiff_singleton_ssubset.2 hz)))
    exact htri x (hsub ⟨hxf, hxe'⟩).1.1 hxd hxe'
  · rw [hcfr, hydr] at hb'
    exact hbd hb'
  · rw [hcE'r, hydr] at hb'
    exact hnob (hb'.mono (subset_univ _)).symm

/-- Essential pieces at some dividing circle, with no property asked of it. -/
theorem exists_framed_essential_pieces (X : LevelBlocks o L A A') {D₁ F₀ K : Set M}
    (hK : IsProperDiscRel L K) (h₀ : X.IsFramed D₁ F₀)
    (hde' : ((Subtype.val ⁻¹' D₁ : Set L) ∩ Subtype.val ⁻¹' K).Finite)
    (htrd : Transverse ∅ (Subtype.val ⁻¹' K : Set L) (Subtype.val ⁻¹' D₁))
    (hnob : ¬Surface.HasBigon univ (Subtype.val ⁻¹' D₁ : Set L) (Subtype.val ⁻¹' K)) :
    ∃ D₂ F₂, X.IsFramed D₂ F₂ ∧ (Subtype.val ⁻¹' D₂ : Set L) = Subtype.val ⁻¹' D₁ ∧
      (F₂ ∩ K ∩ L).Finite ∧
      Transverse ∅ (Subtype.val ⁻¹' K : Set L) (Subtype.val ⁻¹' F₂) ∧
      (∀ D₃ F₃, X.IsFramed D₃ F₃ →
        (Subtype.val ⁻¹' D₃ : Set L) = Subtype.val ⁻¹' D₁ →
        (∀ x : L, (x : M) ∈ F₃ → (x : M) ∈ D₁ → (x : M) ∉ K) →
        (F₂ ∩ K ∩ L).encard ≤ (F₃ ∩ K ∩ L).encard) ∧
      (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D₂ → (x : M) ∉ K) ∧
      ∀ Φ : LevelFrame L A A' D₂ F₂ X.α X.β, Φ.HasEssentialPieces K := by
  obtain ⟨D₂, F₂, h₂, hD₂, hfin, htr, -, hle, htri, hess⟩ :=
    X.exists_framed_essential_pieces_of (fun _ => True) trivial (fun _ _ _ _ _ _ => trivial)
      hK h₀ hde' htrd hnob
  exact ⟨D₂, F₂, h₂, hD₂, hfin, htr, fun D₃ F₃ h => hle D₃ F₃ h trivial, htri,
    hess D₂ F₂ h₂ hD₂ rfl⟩

/-- **A least bottom circle has no bigon.** It crosses the circle of a disc finitely often and
bounds no bigon with it. -/
theorem position_of_least (X : LevelBlocks o L A A') {D F E : Set M}
    (hE : IsEssentialDiscRel L E) (hDF : X.IsFramed D F)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard) :
    ((Subtype.val ⁻¹' D : Set L) ∩ Subtype.val ⁻¹' E).Finite ∧
      Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' D) ∧
      ¬Surface.HasBigon univ (Subtype.val ⁻¹' D : Set L) (Subtype.val ⁻¹' E) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨hde, htde⟩ := X.transverse_of_least hDF.1.1.1 hE
    fun k _ hk => hleast _ _ (hk (D, F) hDF)
  have hde' : ((Subtype.val ⁻¹' D : Set L) ∩ Subtype.val ⁻¹' E).Finite := by
    rw [← preimage_inter]
    refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
    rw [Subtype.image_preimage_coe, inter_comm L]
    exact hde
  refine ⟨hde', htde, fun hb => ?_⟩
  obtain ⟨cd, -, hcd, hcdi, hcdr, -⟩ := exists_level_circle hDF.1.1.1.1
  obtain ⟨cE, -, hcE, hcEi, hcEr, -⟩ := exists_level_circle hE.1
  rw [← hcdr, ← hcEr] at hb htde hde'
  obtain ⟨H, hc, h0, z, hz, hsub⟩ :=
    Surface.exists_fewer_of_hasBigon X.hasPlaneCharts hcd hcdi hcE hcEi htde hb
  obtain ⟨k, -, hk, hkL, -, -, hkF⟩ := X.exists_move H hc h0
  rw [hcdr, hcEr] at hz hsub hde'
  refine (hleast _ _ (hkF _ _ hDF)).not_gt ?_
  rw [encard_inter_level, encard_inter_level, preimage_image_of_move hk hkL]
  exact (encard_mono hsub).trans_lt (hde'.sdiff.encard_lt_encard
    (sdiff_singleton_ssubset.2 hz))

end LevelBlocks

end Manifold3.SeifertIsotopy

end
