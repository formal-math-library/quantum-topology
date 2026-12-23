/-
Pictures of embedded ribbon graphs with chosen normals.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumCollar
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pictures with chosen normals

The ribbon graphs of the other part of the library have their bands in the tangent bundle, and those of
`RibbonGraphB.InManifold` have normals to the bands. A picture of a graph may use any smooth field
of vectors which is normal to its ribbons, on the positive side. Such fields exist, they can be
prescribed near a closed set, and fields of several pieces which fit together make one field.

## Main definitions

* `Links5.SphereSum.IsNormalAt o T x w`: the vector `w` is normal to the ribbon of `T` at the point
  `x`.
* `Links5.SphereSum.normalStrands T N`: the strands of `T` with the normals `N`.

## Main results

* `Links5.SphereSum.exists_isNormalAt`: **a field of normals**, with given values in a closed set.
* `Links5.SphereSum.exists_pushed`: vector fields of the pieces of a manifold make one vector field.
* `Links5.SphereSum.exists_isPictureOf`: **a picture with given normals**.
-/

open CategoryTheory Set RibbonSkein.OtherBridge
open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Canon.Skein (RibbonPoint RibbonPicture)
open RibbonGraphB (InManifold det3 outward)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.SphereSum

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-- A smooth vector field, moved by a smooth map with a smooth inverse, is smooth. -/
theorem contMDiffOn_push {f : M → M'} {g : M' → M} {U : Set M} {W : Set M'} (hU : IsOpen U)
    (hf : ContMDiffOn I I' ∞ f U) (hg : ContMDiffOn I' I ∞ g W) (hgW : MapsTo g W U)
    (hfg : ∀ y ∈ W, f (g y) = y) {N : M → E}
    (hN : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, N x⟩ : TangentBundle I M)) U) :
    ContMDiffOn I' I'.tangent ∞
      (fun y => (⟨y, mfderiv I I' f (g y) (N (g y))⟩ : TangentBundle I' M')) W := by
  have h1 := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  refine (h1.comp (hN.comp hg hgW) fun y hy => hgW hy).congr fun y hy => ?_
  refine Bundle.TotalSpace.ext (hfg y hy).symm (heq_of_eq ?_)
  show mfderiv I I' f (g y) (N (g y)) = mfderivWithin I I' f U (g y) (N (g y))
  rw [mfderivWithin_of_isOpen hU (hgW hy)]

/-- **Vector fields moved together.** On a closed set that is the union of images of pieces `D i`
under local diffeomorphisms, vector fields of the pieces that agree there are one smooth vector
field. -/
theorem exists_pushed [FiniteDimensional ℝ E'] [T2Space M'] [SigmaCompactSpace M'] {ι : Type*}
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace H (Y i)]
    [∀ i, IsManifold I ∞ (Y i)] {e : ∀ i, Y i → M'} {D : ∀ i, Set (Y i)} {N : ∀ i, Y i → E}
    (hN : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, N i x⟩ : TangentBundle I (Y i))))
    (he : ∀ i, ∀ p ∈ D i, IsLocalDiffeomorphAt I I' ∞ (e i) p)
    (hcl : IsClosed (⋃ i, e i '' D i))
    (hD : ∀ i, ∀ p ∈ D i, ∀ᶠ q in 𝓝 p, e i q ∈ ⋃ j, e j '' D j → q ∈ D i)
    (hc : ∀ i, ∀ p ∈ D i, ∀ j, ∀ q ∈ D j, e i p = e j q →
      (mfderiv I I' (e i) p (N i p) : E') = mfderiv I I' (e j) q (N j q)) :
    ∃ N' : M' → E', ContMDiff I' I'.tangent ∞ (fun x => (⟨x, N' x⟩ : TangentBundle I' M')) ∧
      ∀ i, ∀ p ∈ D i, N' (e i p) = mfderiv I I' (e i) p (N i p) := by
  have hconv : ∀ x, Convex ℝ {w : TangentSpace I' x | ∀ i, ∀ p ∈ D i, e i p = x →
      (w : E') = mfderiv I I' (e i) p (N i p)} := fun x w hw w' hw' a b _ _ hab i p hp h => by
    rw [hw i p hp h, hw' i p hp h]
    exact (add_smul a b _).symm.trans (hab ▸ one_smul ℝ _)
  have hloc : ∀ x₀ : M', ∃ W ∈ 𝓝 x₀, ∃ s : ∀ x : M', TangentSpace I' x,
      ContMDiffOn I' I'.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I' M')) W ∧
        ∀ y ∈ W, s y ∈ {w : TangentSpace I' y | ∀ i, ∀ p ∈ D i, e i p = y →
          (w : E') = mfderiv I I' (e i) p (N i p)} := fun x₀ => by
    by_cases hx₀ : x₀ ∈ ⋃ i, e i '' D i
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx₀
      obtain ⟨Φ, hpΦ, hΦ⟩ := he i p hp
      obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1
        ((hD i p hp).and (Φ.open_source.mem_nhds hpΦ))
      have hW : IsOpen (Φ.target ∩ Φ.symm ⁻¹' O) :=
        Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hOo
      refine ⟨Φ.target ∩ Φ.symm ⁻¹' O, hW.mem_nhds ?_, fun y =>
        mfderiv I I' (e i) (Φ.symm y) (N i (Φ.symm y)), ?_, ?_⟩
      · rw [hΦ hpΦ]
        refine ⟨Φ.map_source hpΦ, ?_⟩
        show Φ.invFun (Φ.toFun p) ∈ O
        rwa [Φ.left_inv' hpΦ]
      · exact contMDiffOn_push Φ.open_source (Φ.contMDiffOn_toFun.congr hΦ)
          (Φ.contMDiffOn_invFun.mono inter_subset_left) (fun y hy => Φ.map_target hy.1)
          (fun y hy => (hΦ (Φ.map_target hy.1)).trans (Φ.right_inv hy.1)) (hN i).contMDiffOn
      · rintro y ⟨hy, hyO⟩ j q hq rfl
        have h1 : e i (Φ.symm (e j q)) = e j q :=
          (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
        exact hc i _ ((hO _ hyO).1 (h1.symm ▸ mem_iUnion.2 ⟨j, q, hq, rfl⟩)) j q hq h1
    · refine ⟨_, hcl.isOpen_compl.mem_nhds hx₀, fun y => (0 : E'),
        (Bundle.contMDiff_zeroSection (F := E') ℝ (TangentSpace I' (M := M'))).contMDiffOn,
        fun y hy i p hp h => (hy (mem_iUnion.2 ⟨i, p, hp, h⟩)).elim⟩
  obtain ⟨N', hN'⟩ := exists_contMDiffSection_forall_mem_convex_of_local I' (n := ⊤)
    (F_fiber := E') (TangentSpace I' (M := M')) _ hconv hloc
  exact ⟨N', N'.contMDiff, fun i p hp => hN' _ i p hp rfl⟩

end Push

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- The vector in the direction of the ribbon. -/
abbrev directionVec (d : RibbonPoint V (𝓡 3) M) : E3 := d.direction.2

/-- The vector in the band. -/
abbrev bandVec (d : RibbonPoint V (𝓡 3) M) : E3 := d.framed.2

/-- The points of the strands of a graph. -/
def strandSet (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) : Set M :=
  ⋃ e, T.1.curve e '' T.1.domain e

/-- The vector `w` at the point `x` completes the direction and the band of the strand there to a
positive frame. -/
def IsNormalAt (o : Manifold.Orientation (𝓡 3) M)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) (x : M) (w : E3) : Prop :=
  ∀ d ∈ (RibbonPicture.ofGraph T.1).ribbons, d.framed.proj = x →
    IsPositiveFrame (o.toFun x) (frame3 (x := x) (directionVec d) (bandVec d) w)

theorem curve_mem_strandSet (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) :
    T.1.curve e t ∈ strandSet T :=
  mem_iUnion.2 ⟨e, t, ht, rfl⟩

theorem strandSet_eq_iUnion_Icc (hT : IsUprightIn φ T) :
    strandSet T = ⋃ e, T.1.curve e '' Icc (0 : ℝ) 1 := by
  obtain ⟨L⟩ := exists_lift hT.subset_image
  refine subset_antisymm (iUnion_subset fun e => ?_)
    (iUnion_mono fun e => image_mono (Icc_subset_domain e))
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, h, -⟩ := L.exists_mem_Icc e ht
  exact mem_iUnion.2 ⟨e, s, hs, congrArg Bundle.TotalSpace.proj h.symm⟩

theorem isCompact_strandSet (hT : IsUprightIn φ T) : IsCompact (strandSet T) := by
  rw [strandSet_eq_iUnion_Icc hT]
  exact isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn
    ((contMDiffOn_curve e).continuousOn.mono (Icc_subset_domain e))

theorem mem_strandSet_iff {x : M} :
    x ∈ strandSet T ↔ ∃ d ∈ (RibbonPicture.ofGraph T.1).ribbons, d.framed.proj = x := by
  constructor
  · intro hx
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, t, ht, r, -, rfl⟩, rfl⟩
    exact curve_mem_strandSet e ht

theorem isNormalAt_iff (hT : IsUprightIn φ T) {x : M} {w : E3} :
    IsNormalAt o T x w ↔ ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t = x →
      0 < det3 (φ.pull x (T.1.velocity e t)) (φ.pull x (T.1.band e t).2) (φ.pull x w) := by
  have key : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t = x → x ∈ φ.image := fun e t ht h =>
    h ▸ hT.subset_image (Or.inl (curve_mem_strandSet e ht))
  constructor
  · intro h e t ht hx
    have h1 := (φ.isPositiveFrame_iff (key e t ht hx) _ _ _).1
      (h _ ⟨e, t, ht, 1, one_pos, rfl⟩ hx)
    have h2 : φ.pull x ((1 : ℝ) • T.1.velocity e t) = φ.pull x (T.1.velocity e t) :=
      congrArg _ (one_smul ℝ (T.1.velocity e t))
    rw [← h2]
    exact h1
  · rintro h _ ⟨e, t, ht, r, hr, rfl⟩ hx
    refine (φ.isPositiveFrame_iff (key e t ht hx) _ _ _).2 ?_
    have h1 := mul_pos hr (h e t ht hx)
    have h2 : φ.pull x (r • T.1.velocity e t) = r • φ.pull x (T.1.velocity e t) := map_smul _ _ _
    rw [h2]
    refine lt_of_lt_of_eq h1 ?_
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- A positive multiple of a normal is a normal. -/
theorem IsNormalAt.smul (hT : IsUprightIn φ T) {x : M} {w : E3} (h : IsNormalAt o T x w) {c : ℝ}
    (hc : 0 < c) : IsNormalAt o T x (c • w) := by
  refine (isNormalAt_iff hT).2 fun e t ht hx => ?_
  have h1 := mul_pos hc ((isNormalAt_iff hT).1 h e t ht hx)
  rw [map_smul]
  refine lt_of_lt_of_eq h1 ?_
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Strands through one point have there one colour, one band and one direction. -/
theorem strand_eq_of_curve_eq {e e' : T.1.Strand} {t t' : ℝ} (ht : t ∈ T.1.domain e)
    (ht' : t' ∈ T.1.domain e') (h : T.1.curve e t = T.1.curve e' t') :
    T.1.strandColour e = T.1.strandColour e' ∧ ((T.1.band e t).2 : E3) = (T.1.band e' t').2 ∧
      ∃ c > (0 : ℝ), (T.1.velocity e t : E3) = c • (T.1.velocity e' t' : E3) := by
  obtain ⟨c, hc, hd⟩ := Canon.Skein.RibbonPicture.exists_smul_of_proj_eq T.1
    (d := (T.1.band e t, ⟨T.1.curve e t, (1 : ℝ) • T.1.velocity e t⟩, T.1.strandColour e))
    (d' := (T.1.band e' t', ⟨T.1.curve e' t', (1 : ℝ) • T.1.velocity e' t'⟩, T.1.strandColour e'))
    ⟨e, t, ht, 1, one_pos, rfl⟩ ⟨e', t', ht', 1, one_pos, rfl⟩ h
  refine ⟨congrArg (fun d => d.2.2) hd,
    congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => (d.1.2 : E3)) hd, c, hc, ?_⟩
  have := congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => (d.2.1.2 : E3)) hd
  exact (one_smul ℝ (T.1.velocity e t)).symm.trans
    (this.trans (congrArg (c • ·) (one_smul ℝ (T.1.velocity e' t'))))

/-- A vector of space that is normal at a point is so nearby. -/
theorem exists_eventually_isNormalAt (hT : IsUprightIn φ T) [T2Space M] {x₀ : M}
    (hx₀ : x₀ ∈ strandSet T) : ∃ w : ℝ × ℝ × ℝ, ∀ᶠ x in 𝓝 x₀, ∀ e, ∀ t ∈ T.1.domain e,
      T.1.curve e t = x →
        0 < det3 (φ.pull x (T.1.velocity e t)) (φ.pull x (T.1.band e t).2) w := by
  obtain ⟨L⟩ := exists_lift hT.subset_image
  choose γ β hγ hβ hper heq using fun e => exists_read_extension (φ := φ) hT.subset_image e
  obtain ⟨e₀, t₀, ht₀, rfl⟩ := mem_iUnion.1 hx₀
  set w := L.framing e₀ t₀
  have hpull : ∀ e, ∀ t ∈ T.1.domain e, φ.pull (T.1.curve e t) (T.1.velocity e t) =
      deriv (L.strand e) t := fun e t ht => (L.deriv_strand hT.subset_image e ht).symm
  let K : T.1.Strand → Set ℝ := fun e =>
    Icc 0 1 ∩ {s | det3 (deriv (L.strand e) s) (β e s) w ≤ 0}
  have hK : ∀ e, IsCompact (K e) := fun e => by
    have h1 : Continuous (deriv (L.strand e)) := (L.strand_contDiff e).continuous_deriv (by simp)
    have h2 := (hβ e).continuous
    have h3 : IsClosed {s | det3 (deriv (L.strand e) s) (β e s) w ≤ 0} := by
      refine isClosed_le ?_ continuous_const
      unfold det3
      fun_prop
    exact isCompact_Icc.inter_right h3
  have hC : IsClosed (⋃ e, T.1.curve e '' K e) := isClosed_iUnion_of_finite fun e =>
    ((hK e).image_of_continuousOn ((contMDiffOn_curve e).continuousOn.mono
      fun s hs => Icc_subset_domain e hs.1)).isClosed
  -- positivity at a parameter depends on the point only
  have hpos : ∀ e, ∀ t ∈ T.1.domain e, ∀ e', ∀ t' ∈ T.1.domain e',
      T.1.curve e t = T.1.curve e' t' →
      0 < det3 (φ.pull (T.1.curve e' t') (T.1.velocity e' t'))
        (φ.pull (T.1.curve e' t') (T.1.band e' t').2) w →
      0 < det3 (φ.pull (T.1.curve e t) (T.1.velocity e t))
        (φ.pull (T.1.curve e t) (T.1.band e t).2) w := fun e t ht e' t' ht' h hp => by
    obtain ⟨-, hb, c, hc, hv⟩ := strand_eq_of_curve_eq ht ht' h
    have e1 : φ.pull (T.1.curve e t) (T.1.velocity e t) =
        c • φ.pull (T.1.curve e' t') (T.1.velocity e' t') := by
      rw [h, ← map_smul]
      exact congrArg _ hv
    have e2 : φ.pull (T.1.curve e t) (T.1.band e t).2 =
        φ.pull (T.1.curve e' t') (T.1.band e' t').2 := by
      rw [h]
      exact congrArg _ hb
    rw [e1, e2]
    have := mul_pos hc hp
    unfold det3 at this ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have hx : T.1.curve e₀ t₀ ∉ ⋃ e, T.1.curve e '' K e := fun hm => by
    obtain ⟨e, s, hs, h⟩ := mem_iUnion.1 hm
    have hs' := Icc_subset_domain e hs.1
    have := hpos e s hs' e₀ t₀ ht₀ h (by
      rw [hpull e₀ t₀ ht₀]
      exact L.positive e₀ t₀ ht₀)
    rw [hpull e s hs', ← (heq e s hs').2] at this
    exact this.not_ge hs.2
  refine ⟨w, ?_⟩
  filter_upwards [hC.isOpen_compl.mem_nhds hx] with x hx e t ht h
  subst h
  obtain ⟨s, hs, h1, -⟩ := L.exists_mem_Icc e ht
  have h2 : T.1.curve e t = T.1.curve e s := congrArg Bundle.TotalSpace.proj h1
  refine hpos e t ht e s (Icc_subset_domain e hs) h2 (not_le.1 fun hle => hx ?_)
  rw [hpull e s (Icc_subset_domain e hs), ← (heq e s (Icc_subset_domain e hs)).2] at hle
  exact mem_iUnion.2 ⟨e, s, ⟨hs, hle⟩, h2.symm⟩

/-- **A field of normals** which is in given convex sets at the points of a closed set. -/
theorem exists_isNormalAt [T2Space M] [SigmaCompactSpace M] (hT : IsUprightIn φ T) {K : Set M}
    (hK : IsClosed K) {C : M → Set E3} (hC : ∀ x, Convex ℝ (C x))
    (hCK : ∀ x₀ ∈ K, ∃ W ∈ 𝓝 x₀, ∃ N : M → E3,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) M)) W ∧
        ∀ x ∈ W, IsNormalAt o T x (N x) ∧ N x ∈ C x) :
    ∃ N : M → E3, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, IsNormalAt o T x (N x)) ∧ ∀ x ∈ K, N x ∈ C x := by
  have hconv : ∀ x, Convex ℝ {w : TangentSpace (𝓡 3) x | IsNormalAt o T x w ∧
      (x ∈ K → w ∈ C x)} := fun x => by
    rintro w ⟨hw, hwK⟩ w' ⟨hw', hwK'⟩ a b ha hb hab
    refine ⟨?_, fun hx => hC x (hwK hx) (hwK' hx) ha hb hab⟩
    refine (isNormalAt_iff hT).2 fun e t ht h => ?_
    have h1 := (isNormalAt_iff hT).1 hw e t ht h
    have h2 := (isNormalAt_iff hT).1 hw' e t ht h
    have h3 := convex_Ioi (0 : ℝ) h1 h2 ha hb hab
    have h4 : φ.pull x (a • w + b • w') = a • φ.pull x w + b • φ.pull x w' :=
      (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
    rw [h4]
    refine lt_of_lt_of_eq (mem_Ioi.1 h3) ?_
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hloc : ∀ x₀ : M, ∃ W ∈ 𝓝 x₀, ∃ s : ∀ x : M, TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M)) W ∧
        ∀ y ∈ W, s y ∈ {w : TangentSpace (𝓡 3) y | IsNormalAt o T y w ∧ (y ∈ K → w ∈ C y)} :=
    fun x₀ => by
    by_cases hx₀ : x₀ ∈ K
    · obtain ⟨W, hW, N, hN, h⟩ := hCK x₀ hx₀
      exact ⟨W, hW, N, hN, fun y hy => ⟨(h y hy).1, fun _ => (h y hy).2⟩⟩
    have hK₀ : Kᶜ ∈ 𝓝 x₀ := hK.isOpen_compl.mem_nhds hx₀
    by_cases hS : x₀ ∈ strandSet T
    · obtain ⟨w, hw⟩ := exists_eventually_isNormalAt hT hS
      have hφ : φ.image ∈ 𝓝 x₀ := φ.isOpen_image.mem_nhds (hT.subset_image (Or.inl hS))
      refine ⟨_, Filter.inter_mem (Filter.inter_mem hw hK₀) hφ, fun y => φ.push (φ.inv y) w, ?_,
        fun y hy => ⟨(isNormalAt_iff hT).2 fun e t ht h => ?_, fun h => absurd h hy.1.2⟩⟩
      · refine (contMDiffOn_push φ.isOpen_nhd φ.contMDiffOn φ.contMDiffOn_inv
          (fun y hy => φ.inv_mem hy) (fun y hy => φ.chart_inv hy) (N := fun _ => w)
          ?_).mono fun y hy => hy.2
        exact (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn
      · have h1 := hy.1.1 e t ht h
        have h2 := φ.pull_push (φ.inv_mem hy.2) w
        rw [φ.chart_inv hy.2] at h2
        rwa [h2]
    · refine ⟨_, Filter.inter_mem ((isCompact_strandSet hT).isClosed.isOpen_compl.mem_nhds hS) hK₀,
        fun y => (0 : E3), ?_, fun y hy => ⟨fun d hd h =>
          absurd (mem_strandSet_iff.2 ⟨d, hd, h⟩) hy.1, fun h => absurd h hy.2⟩⟩
      exact (Bundle.contMDiff_zeroSection (F := E3) ℝ
        (TangentSpace (𝓡 3) (M := M))).contMDiffOn
  obtain ⟨N, hN⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (F_fiber := E3) (TangentSpace (𝓡 3) (M := M)) _ hconv hloc
  exact ⟨N, N.contMDiff, fun x => (hN x).1, fun x => (hN x).2⟩

/-- The strands of a graph with the normals of a vector field. -/
def normalStrands (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) (N : M → E3) :
    Set (Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) :=
  {z | ∃ d ∈ (RibbonPicture.ofGraph T.1).ribbons, ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨d.framed.proj, directionVec d, b • N d.framed.proj + c • directionVec d, d.colour⟩}

/-- **A picture with given normals.** -/
theorem exists_isPictureOf (hT : IsUprightIn φ T) {N : M → E3}
    (hN : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) M)))
    (hpos : ∀ x, IsNormalAt o T x (N x)) :
    ∃ T' : InManifold V o, IsPictureOf T T' ∧ T'.strands = normalStrands T N := by
  obtain ⟨L₀⟩ := exists_lift hT.subset_image
  have hread : ∀ e, ContDiffOn ℝ ∞
      (fun t => φ.pull (T.1.curve e t) (N (T.1.curve e t))) (T.1.domain e) := fun e => by
    have h1 : ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞
        (fun t => (⟨T.1.curve e t, N (T.1.curve e t)⟩ : TangentBundle (𝓡 3) M)) (T.1.domain e) :=
      hN.comp_contMDiffOn (contMDiffOn_curve e)
    have h2 := φ.contMDiffOn_read.comp h1 fun t ht => hT.subset_image (curve_mem_image e ht)
    exact contDiff_snd.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h2)
  have hext : ∀ e, ∃ ν : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ ν ∧
      (e.isLeft = true → Function.Periodic ν 1) ∧
      ∀ t ∈ T.1.domain e, ν t = φ.pull (T.1.curve e t) (N (T.1.curve e t)) := by
    rintro (i | i)
    · refine ⟨_, contDiffOn_univ.1 (hread (Sum.inl i)), fun _ t => ?_, fun _ _ => rfl⟩
      have : T.1.curve (Sum.inl i) (t + 1) = T.1.curve (Sum.inl i) t :=
        congrArg Bundle.TotalSpace.proj (T.1.isFramedLinkBand.periodic i t)
      simp only [this]
    · obtain ⟨g, hg, hge⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one (hread (Sum.inr i))
      exact ⟨g, hg, fun h => by simp at h, hge⟩
  choose ν hν hper hνeq using hext
  let L : Lift φ T :=
    { L₀ with
      framing := ν
      framing_contDiff := hν
      periodic := fun i => ⟨(L₀.periodic i).1, hper _ rfl⟩
      positive := fun e t ht => by
        rw [L₀.deriv_strand hT.subset_image e ht, hνeq e t ht]
        exact (isNormalAt_iff hT).1 (hpos _) e t ht rfl }
  refine ⟨(L.drawing hT).graph, L.isPictureOf hT, ?_⟩
  have hmem : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ φ.image := fun e t ht =>
    hT.subset_image (curve_mem_image e ht)
  -- a point of the drawing is a point of the graph with its vectors
  have key : ∀ (e : T.1.Strand) (s t : ℝ), t ∈ T.1.domain e → L.strand e t = L.strand e s →
      deriv (L.strand e) t = deriv (L.strand e) s → L.framing e t = L.framing e s →
      ∀ a b c : ℝ, (⟨φ.chart (L.strand e s), φ.push (L.strand e s)
          ((a * outward true) • deriv (L.strand e) s), φ.push (L.strand e s)
          (b • L.framing e s + c • deriv (L.strand e) s), T.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) =
      ⟨T.1.curve e t, a • T.1.velocity e t,
        b • N (T.1.curve e t) + c • T.1.velocity e t, T.1.strandColour e⟩ := by
    intro e s t ht h1 h2 h3 a b c
    rw [← h1, ← h2, ← h3]
    refine RibbonGraphB.sigma_tangent_ext (L.curve_eq_chart hT.subset_image e ht) ?_
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show φ.push (L.strand e t) ((a * outward true) • deriv (L.strand e) t) =
        a • T.1.velocity e t
      rw [L.deriv_strand hT.subset_image e ht, L.strand_eq e t ht, outward, if_pos rfl, mul_one,
        map_smul, φ.push_pull (hmem e t ht)]
    · show φ.push (L.strand e t) (b • ν e t + c • deriv (L.strand e) t) =
        b • N (T.1.curve e t) + c • T.1.velocity e t
      rw [L.deriv_strand hT.subset_image e ht, L.strand_eq e t ht, hνeq e t ht, map_add, map_smul,
        map_smul, φ.push_pull (hmem e t ht), φ.push_pull (hmem e t ht)]
  ext z
  rw [(L.drawing hT).mem_strands_graph_iff]
  constructor
  · rintro ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
    have hs' := Icc_subset_domain ((ribbonIndex T).symm ρ) hs
    refine ⟨_, ⟨_, s, hs', a, ha, rfl⟩, b, hb, c / a, (key _ s s hs' rfl rfl rfl a b c).trans ?_⟩
    have h : (c / a) • a • (T.1.velocity ((ribbonIndex T).symm ρ) s : E3) =
        c • (T.1.velocity ((ribbonIndex T).symm ρ) s : E3) := by
      rw [smul_smul, div_mul_cancel₀ c ha.ne']
    refine RibbonGraphB.sigma_tangent_ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    exact congrArg (b • N (T.1.curve _ s) + ·) h.symm
  · rintro ⟨_, ⟨e, t, ht, a, ha, rfl⟩, b, hb, c, rfl⟩
    obtain ⟨s, hs, -, h1, h2, h3⟩ := L.exists_mem_Icc e ht
    obtain ⟨ρ, rfl⟩ := (ribbonIndex T).symm.surjective e
    refine ⟨ρ, s, hs, a, ha, b, hb, c * a, ((key _ s t ht h1 h2 h3 a b (c * a)).trans ?_).symm⟩
    refine RibbonGraphB.sigma_tangent_ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    exact congrArg (b • N (T.1.curve _ t) + ·)
      (mul_smul c a (T.1.velocity ((ribbonIndex T).symm ρ) t : E3))

end Links5.SphereSum
