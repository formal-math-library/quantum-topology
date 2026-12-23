/-
Half-cylinders attached to compact manifolds with boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar

/-!
# Half-cylinders on the boundary

The interior of a compact oriented manifold with boundary is the manifold with a half-cylinder
attached to its boundary: the collar is stretched, and the manifold is squeezed along it into its
interior.

## Main results

* `Manifold.Orientation.IsBoundary.exists_cylindricalEnd`: the half-cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace Manifold

section Interior

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- The interior of an oriented manifold with boundary, as a manifold over `ℝ × ℝ^m`. -/
theorem exists_interior_overProd (oW : Orientation (𝓡∂ (m + 1)) W) :
    ∃ (V : Type) (_ : TopologicalSpace V)
      (_ : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) V)
      (_ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ V) (oV : Orientation (𝓘(ℝ, ℝ).prod (𝓡 m)) V)
      (κ : V → W), IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ κ ∧ Injective κ ∧
        oV.Preserves oW κ ∧ range κ = ((𝓡∂ (m + 1)).boundary W)ᶜ := by
  have hbc : IsClosed ((𝓡∂ (m + 1)).boundary W) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := W) (n := ∞) (by simp)
  let X : Opens W := ⟨((𝓡∂ (m + 1)).boundary W)ᶜ, hbc.isOpen_compl⟩
  have : BoundarylessManifold (𝓡∂ (m + 1)) X := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)⟩
  have hs := contMDiffOn_realProdHalfSpace_symm m ∞
  have hs' := contMDiffOn_realProdHalfSpace m ∞
  have hX : ∀ x : X, chartAt (EuclideanHalfSpace (m + 1)) x x ∈ (realProdHalfSpace m).symm.source :=
    fun x => chartAt_mem_source_halfSpaceInterior (m + 1) X x
  have := ModelChange.isManifold (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) hs hs' X hX
  let Φ := ModelChange.diffeomorph (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) hs hs' X hX
  let κ : ModelChange (realProdHalfSpace m).symm X hX → W := fun v => (Φ.symm v).1
  have hκ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ κ := fun a =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W (Φ.symm.isLocalDiffeomorph a)
      (isLocalDiffeomorph_subtype_val X _)
  obtain ⟨oV, hoV, -⟩ := Orientation.existsUnique_preserves oW (hκ.contMDiff.of_le (by simp))
    fun a => ((hκ a).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine ⟨_, _, _, this, oV, κ, hκ, Subtype.val_injective.comp Φ.symm.injective, hoV, ?_⟩
  exact (Φ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe

end Interior

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  [IsManifold I 1 A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {V : Type*} [TopologicalSpace V] [ChartedSpace H' V]
  [IsManifold J 1 V]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {W : Type*} [TopologicalSpace W] [ChartedSpace H'' W]
  [IsManifold K 1 W]

/-- Maps lift to an open part. -/
theorem exists_lift_of_isLocalDiffeomorph {oV : Orientation J V} {oW : Orientation K W} {κ : V → W}
    (hκ : IsLocalDiffeomorph J K ∞ κ) (hi : Injective κ) (ho : oV.Preserves oW κ) {f : A → W}
    (hf : ContMDiff I K ∞ f) (hr : ∀ a, f a ∈ range κ) (oA : Orientation I A)
    (hfo : oA.Preserves oW f) :
    ∃ g : A → V, (∀ a, κ (g a) = f a) ∧ ContMDiff I J ∞ g ∧ oA.Preserves oV g := by
  choose g hg using hr
  have hgs : ContMDiff I J ∞ g := fun a => by
    have : Nonempty V := ⟨g a⟩
    have h := contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hκ (leftInverse_invFun hi) (g a)
    rw [hg] at h
    refine (h.comp a (hf a)).congr_of_eventuallyEq (.of_forall fun b => ?_)
    rw [comp_apply, ← hg, leftInverse_invFun hi]
  exact ⟨g, hg, hgs, fun a => (ho _).of_comp_left ((hfo a).congr_of_eventuallyEq
    (.of_forall fun b => (hg b).symm)) ((hκ _).mdifferentiableAt (by simp))
    (hgs.mdifferentiable (by simp) a)⟩

end Lift

section Attach

variable {m : ℕ} {N W : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] [CompactSpace N] [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  {oN : Orientation (𝓡 m) N} {oW : Orientation (𝓡∂ (m + 1)) W} {j : N → W}

/-- **A compact oriented manifold with a half-cylinder attached to its boundary**: `e` is the
half-cylinder with a collar, `f` embeds the manifold, and `r` projects the half-cylinder and a part
of the collar onto the boundary.  The composite of `f` and `r` is homotopic to the identity. -/
theorem Orientation.IsBoundary.exists_cylindricalEnd (h : oN.IsBoundary j oW)
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V)
      (_ : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) V)
      (_ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ V) (oV : Orientation (𝓘(ℝ, ℝ).prod (𝓡 m)) V)
      (e : ℝ × N → V) (f : W → V) (r : V → W),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ e ∧ Injective e ∧
      (lineOrientation.prod oN).Preserves oV e ∧
      (∀ (a : ℝ) (Z : Set N), IsClosed Z → IsClosed (e '' {p | a ≤ p.1 ∧ p.2 ∈ Z})) ∧
      (∀ a : ℝ, IsCompact (e '' {p | a < p.1})ᶜ) ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ f ∧ Injective f ∧ oW.Preserves oV f ∧
      (∀ y, f (j y) = e (0, y)) ∧ range f = (e '' {p | 0 < p.1})ᶜ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ r ∧
      (∀ t y, -2 ≤ t → r (e (t, y)) = j y) ∧
      ∃ G : unitInterval × W → W, Continuous G ∧
        (∀ t, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun w => G (t, w)) ∧
        (∀ w, G (0, w) = w) ∧ ∀ w, G (1, w) = r (f w) := by
  obtain ⟨c, hc, hci, hc0, hrev⟩ := h.exists_collar_reverses hj
  obtain ⟨V, _, _, _, oV, κ, hκ, hκi, hκo, hκr⟩ := exists_interior_overProd oW
  have hV : T2Space V := .of_injective_continuous hκi hκ.contMDiff.continuous
  obtain ⟨Φ, hmono, hd, hlow, hhigh, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 3) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos
    (by norm_num)
  have hΦ0 : Φ 0 = 1 := by rw [hlow 0 zero_le_one, mul_zero, zero_add]
  have hR : ∀ t, 3 ≤ t → Φ t = t := fun t ht => by rw [hhigh t ht, one_mul, add_zero]
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ0.ge.trans' zero_le_one
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  have hcκ : ∀ q, c q ∈ range κ ↔ 0 < halfLineCoord q.1 := fun q => by
    rw [hκr, ← h.2.2.1, mem_compl_iff, mem_range, ← not_le, not_iff_not]
    constructor
    · rintro ⟨z, hz⟩
      rw [← hc0] at hz
      rw [← hci hz, halfLineCoord_mk_of_nonneg le_rfl]
    · intro hq
      refine ⟨q.2, (hc0 _).symm.trans (congrArg c (Prod.ext ?_ rfl))⟩
      rw [(halfLineCoord_nonneg q.1).antisymm hq, halfLineMk_coord]
  have hrange := range_collarTwist_of_strictMono hci Φ hmono h0
  rw [hΦ0] at hrange
  have hlt : ∀ {a : ℝ}, 0 < a → (c '' {q | halfLineCoord q.1 < a})ᶜ ⊆ range κ := fun ha w hw => by
    rw [hκr, ← h.2.2.1]
    rintro ⟨z, rfl⟩
    exact hw ⟨(halfLineMk 0, z), by simpa using ha, hc0 z⟩
  obtain ⟨f, hfκ, hfs, hfo⟩ := exists_lift_of_isLocalDiffeomorph hκ hκi hκo
    (contMDiff_collarTwist hc hci Φ.contMDiff.contDiff hnn hR)
    (fun w => hlt one_pos (hrange.le (mem_range_self w))) oW
    (oW.preserves_collarTwist hc hci Φ.contMDiff.contDiff hnn hR fun t => (hd t).ne')
  let u : ℝ × N → EuclideanHalfSpace 1 × N := fun p => (halfLineMk (Real.exp (-p.1)), p.2)
  have hu : ∀ p, halfLineCoord (u p).1 = Real.exp (-p.1) := fun p =>
    halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
  have hus : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ u :=
    BordismPresentation.Signature.isLocalDiffeomorph_prod_halfLineMk_exp_neg.contMDiff
  have huo : (lineOrientation.prod oN).Preserves (-(BordismB.halfLine.prod oN)) u := by
    rw [← Orientation.neg_prod]
    exact Orientation.Preserves.prodMap
      BordismPresentation.Signature.reverses_halfLineMk_exp_neg (fun x => oN.preservesAt_id x)
      (fun t => MDifferentiableAt.comp (g := halfLineMk) (f := fun s : ℝ => Real.exp (-s)) t
        (hasMFDerivAt_halfLineMk (Real.exp_pos _)).mdifferentiableAt
        (Real.differentiable_exp.comp differentiable_neg).differentiableAt.mdifferentiableAt)
      mdifferentiable_id
  obtain ⟨e, heκ, hes, heo⟩ := exists_lift_of_isLocalDiffeomorph hκ hκi hκo (hc.contMDiff.comp hus)
    (fun p => (hcκ _).2 (by rw [hu]; exact Real.exp_pos _)) (lineOrientation.prod oN) fun p => by
      have := ((Orientation.preserves_neg_neg_iff.2 hrev) (u p)).comp (huo p)
        (hc.contMDiff.mdifferentiable (by simp) _) (hus.mdifferentiable (by simp) _)
      rwa [Orientation.neg_neg] at this
  have hei : Injective e := fun p q hpq => by
    have h' : u p = u q := hci ((heκ p).symm.trans ((congrArg κ hpq).trans (heκ q)))
    refine Prod.ext (neg_injective (Real.exp_injective ?_)) (congrArg (fun q => q.2) h')
    rw [← hu, ← hu, h']
  have he : ∀ v q, κ v = c q → 0 < halfLineCoord q.1 ∧ v = e (-Real.log (halfLineCoord q.1), q.2) :=
    fun v q hvq => by
      have hq := (hcκ q).1 ⟨v, hvq⟩
      refine ⟨hq, hκi (hvq.trans (.trans (congrArg c ?_) (heκ _).symm))⟩
      refine Prod.ext ?_ rfl
      show q.1 = halfLineMk (Real.exp (- -Real.log (halfLineCoord q.1)))
      rw [_root_.neg_neg, Real.exp_log hq, halfLineMk_coord]
  have hend : ∀ a : ℝ, e '' {p | a < p.1} =
      κ ⁻¹' (c '' {q | halfLineCoord q.1 < Real.exp (-a)}) := fun a => by
    refine subset_antisymm ?_ fun v ⟨q, hq, hqv⟩ => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨u p, (hu p).trans_lt (Real.exp_lt_exp.2 (neg_lt_neg hp)), (heκ p).symm⟩
    · obtain ⟨hpos, hv⟩ := he v q hqv.symm
      exact ⟨_, lt_neg.2 ((Real.log_lt_iff_lt_exp hpos).2 hq), hv.symm⟩
  -- the projection of the collar onto the boundary
  let φ : ℝ → ℝ := fun t => t * Real.smoothTransition (t - Real.exp 2)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hφ0 : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => mul_nonneg ht (Real.smoothTransition.nonneg _)
  have hφ1 : ∀ t, Real.exp 2 + 1 ≤ t → φ t = t := fun t ht => by
    simp only [φ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  -- the homotopy
  let θ : unitInterval → ℝ → ℝ := fun t s => (1 - t) * s + t * φ (Φ s)
  have hθ : ∀ t, ContDiff ℝ ∞ (θ t) := fun t =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ.comp Φ.contMDiff.contDiff))
  have hθR : ∀ t s, 1 + 2 + (Real.exp 2 + 1) ≤ s → θ t s = s := fun t s hs => by
    have h1 := Real.exp_pos 2
    simp only [θ]
    rw [hR s (by linarith), hφ1 s (by linarith)]
    ring
  refine ⟨V, _, hV, _, ‹_›, oV, e, f, fun v => collarTwist c φ (κ v), hes, hei, heo,
    fun a Z hZ => ?_, fun a => ?_, hfs, ?_, hfo, fun y => ?_, ?_,
    (contMDiff_collarTwist hc hci hφ hφ0 hφ1).comp hκ.contMDiff, fun t y ht => ?_,
    fun q => collarTwist c (θ q.1) q.2, ?_, fun t => contMDiff_collarTwist hc hci (hθ t)
      (fun s hs => ?_) (hθR t), fun w => ?_, fun w => ?_⟩
  · rw [show e '' {p | a ≤ p.1 ∧ p.2 ∈ Z} =
      κ ⁻¹' (c '' ({p | halfLineCoord p ≤ Real.exp (-a)} ×ˢ Z)) from ?_]
    · exact (((isCompact_halfLineCoord_le _).prod hZ.isCompact).image
        hc.contMDiff.continuous).isClosed.preimage hκ.contMDiff.continuous
    · refine subset_antisymm ?_ fun v ⟨q, hq, hqv⟩ => ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨u p, ⟨(hu p).trans_le (Real.exp_le_exp.2 (neg_le_neg hp.1)), hp.2⟩, (heκ p).symm⟩
      · obtain ⟨hpos, hv⟩ := he v q hqv.symm
        exact ⟨_, ⟨le_neg.2 ((Real.log_le_iff_le_exp hpos).2 hq.1), hq.2⟩, hv.symm⟩
  · rw [hend, ← preimage_compl]
    have hopen : IsOpen {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 < Real.exp (-a)} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hκ.contMDiff.continuous hκi
      hκ.isLocalHomeomorph.isOpenMap).isInducing.isCompact_preimage'
      (hc.isLocalHomeomorph.isOpenMap _ hopen).isClosed_compl.isCompact (hlt (Real.exp_pos _))
  · exact fun w w' hw => injective_collarTwist hci hnn hmono.injective.injOn (by
      rw [← hfκ, ← hfκ, hw])
  · refine hκi ?_
    rw [hfκ, heκ, ← hc0, collarTwist_apply hci]
    refine congrArg c (Prod.ext (halfLine_ext ?_) rfl)
    rw [hu]
    simp [halfLineCoord_map, hΦ0]
  · rw [hend, ← preimage_compl, neg_zero, Real.exp_zero, ← hrange]
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, (hfκ w).symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, hκi ((hfκ w).trans hw)⟩
  · show collarTwist c φ (κ (e (t, y))) = j y
    rw [heκ, comp_apply, collarTwist_apply hci, ← hc0]
    refine congrArg c (Prod.ext ?_ rfl)
    show halfLineMk (φ (halfLineCoord (u (t, y)).1)) = _
    rw [hu]
    simp only [φ]
    rw [Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos]; exact Real.exp_le_exp.2 (by linarith)), mul_zero]
  · have hemb : Topology.IsOpenEmbedding c := .of_continuous_injective_isOpenMap
      hc.contMDiff.continuous hci hc.isLocalHomeomorph.isOpenMap
    refine continuous_collarTwist_family hemb ?_ hθR
    have h1 := hφ.continuous
    have h2 := Φ.continuous
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_snd).add ((continuous_subtype_val.comp continuous_fst).mul
        (h1.comp (h2.comp continuous_snd)))
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) hs) (mul_nonneg t.2.1 (hφ0 _ (hnn s hs)))
  · refine (congrFun (collarTwist_congr hci (ψ := id) fun s _ => ?_) w).trans
      (congrFun (collarTwist_id hci) w)
    simp [θ]
  · show collarTwist c (θ 1) w = collarTwist c φ (κ (f w))
    rw [hfκ, collarTwist_collarTwist hci hnn]
    exact congrFun (collarTwist_congr hci fun s _ => by simp [θ]) w

end Attach

end Manifold
