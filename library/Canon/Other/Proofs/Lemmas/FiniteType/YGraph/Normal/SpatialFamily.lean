import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.StraightLines
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.Topology.ConnectedCompactCover
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Slabs

/-!
# Disjoint Y-graphs in a surgered manifold are read in space

In coordinates that make the three lines vertical a compact part of the handlebody lies in
finitely many slabs, products of planar sets with intervals. So an isotopy of a surgered manifold
takes the cores of the surgery off a compact part of each of finitely many disjoint Y-graphs,
which are then read in space, off the link.

## Main results

* `Canon.YGraphModel.exists_spatial_family`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.YGraphModel

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The translation that puts a neighbourhood of height `R` on the `i`-th storey. -/
def storey (R : ℝ) {d : ℕ} (i : Fin d) : V := !₂[0, 0, 3 * R * (i : ℕ)]

private theorem storey_inj {R : ℝ} (hR : 0 < R) {d : ℕ} {i j : Fin d} {x y : V}
    (hx : |x 2| < R) (hy : |y 2| < R) (h : x + storey R i = y + storey R j) : i = j := by
  have h2 := congrArg (fun v : V => v 2) h
  simp [storey] at h2
  rw [abs_lt] at hx hy
  rcases lt_trichotomy i j with hij | hij | hij
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    nlinarith
  · exact hij
  · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hij
    nlinarith

/-- Embeddings of an open part `W` of the handlebody into space, with disjoint images off the
link `K`. -/
structure IsSpatialFamily (K : Link) {d : ℕ} (W : Set V) (E : Fin d → V → V) : Prop where
  isOpen : IsOpen W
  subset_domain : W ⊆ yGraphDomain
  injOn : ∀ i, InjOn (E i) W
  disjoint : Pairwise fun i j => Disjoint (E i '' W) (E j '' W)
  isLocalDiffeomorphAt : ∀ i, ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (E i) x
  orientation : ∀ i, ∀ x ∈ W,
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (E i) x
  notMem : ∀ i, ∀ x ∈ W, E i x ∉ K.image

/-- After an isotopy of the surgered manifold, neighbourhoods of a given compact part of finitely
many disjoint Y-graphs come from space, off the link of the surgery. -/
theorem exists_spatial_family {M : ClosedOrientedManifold 3} {K : Link}
    {T : Fin K.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M.carrier}
    {σ : Fin K.numComponents → ℝ × ℂ → M.carrier}
    (g : K.IsSurgeryGluing M.orientation T ψ σ) {d : ℕ} {e : Fin d → V → M.carrier}
    (he : IsYGraphFamily M.orientation e) {C : Set V} (hC : IsCompact C)
    (hCd : C ⊆ yGraphDomain) :
    ∃ (ψ' : SphereThree → M.carrier) (σ' : Fin K.numComponents → ℝ × ℂ → M.carrier)
      (W : Set V) (E : Fin d → V → V),
      K.IsSurgeryGluing M.orientation T ψ' σ' ∧ C ⊆ W ∧ IsSpatialFamily K W E ∧
      ∀ i, ∀ x ∈ W, ψ' (toSphereThree (E i x)) = e i x := by
  classical
  -- a bound for the heights, and planar pieces that cover the part
  have hSC : IsCompact (straightenMap '' C) := hC.image contDiff_straightenMap.continuous
  obtain ⟨R, hR, hCR⟩ := hSC.isBounded.subset_closedBall_lt 0 (0 : V)
  set L := planeHeightCLE
  let Q₂ : Set E2 := {u | ¬(u 0 = 1 ∧ u 1 = 0) ∧ ¬(u 0 = 2 ∧ u 1 = 0) ∧ ¬(u 0 = 3 ∧ u 1 = 0)}
  have hQ₂o : IsOpen Q₂ := by
    have hc : ∀ k : Fin 2, Continuous fun u : E2 => u k := fun k => (EuclideanSpace.proj k).continuous
    have hpt : ∀ a b : ℝ, IsOpen {u : E2 | ¬(u 0 = a ∧ u 1 = b)} := fun a b =>
      ((isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const)).isOpen_compl
    exact (hpt 1 0).inter ((hpt 2 0).inter (hpt 3 0))
  have hQ₂ : ∀ q : V, (L q).1 ∈ Q₂ ↔ straightenInv q ∈ yGraphDomain := fun q => by
    rw [straightenInv_mem_iff]; simp [Q₂, L, planeHeightCLE_apply]
  obtain ⟨n, P, hP, hPd, hcov⟩ := exists_connected_compact_cover
    (hSC.image (continuous_fst.comp L.continuous)) hQ₂o (by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact (hQ₂ _).2 (by rw [straightenInv_straightenMap]; exact hCd hp))
  -- the storeys, with the Y-graphs on them
  let U : Set V := {q | ∃ i : Fin d, |(q - storey (R + 1) i) 2| < R + 1 ∧
    (L (q - storey (R + 1) i)).1 ∈ Q₂}
  let f : V → M.carrier := fun q => if h : q ∈ U then
    e h.choose (straightenInv (q - storey (R + 1) h.choose)) else ψ SphereThree.northPole
  have hR1 : 0 < R + 1 := by linarith
  have hidx : ∀ {q : V} {i j : Fin d}, |(q - storey (R + 1) i) 2| < R + 1 →
      |(q - storey (R + 1) j) 2| < R + 1 → i = j := fun hi hj =>
    storey_inj hR1 hi hj (by rw [sub_add_cancel, sub_add_cancel])
  have hfv : ∀ {q : V} {i : Fin d}, |(q - storey (R + 1) i) 2| < R + 1 →
      (L (q - storey (R + 1) i)).1 ∈ Q₂ → f q = e i (straightenInv (q - storey (R + 1) i)) :=
    fun {q i} h₁ h₂ => by
      have h : q ∈ U := ⟨i, h₁, h₂⟩
      simp only [f, dif_pos h]
      rw [hidx h.choose_spec.1 h₁]
  have hc2 : Continuous fun q : V => q 2 := (EuclideanSpace.proj 2).continuous
  have hUi : ∀ i : Fin d,
      IsOpen {q | |(q - storey (R + 1) i) 2| < R + 1 ∧ (L (q - storey (R + 1) i)).1 ∈ Q₂} :=
    fun i => (isOpen_lt ((hc2.comp (continuous_id.sub continuous_const)).abs) continuous_const).inter
      (hQ₂o.preimage ((continuous_fst.comp L.continuous).comp (continuous_id.sub continuous_const)))
  have hUo : IsOpen U := by
    rw [show U = ⋃ i, {q | |(q - storey (R + 1) i) 2| < R + 1 ∧
      (L (q - storey (R + 1) i)).1 ∈ Q₂} from
        Set.ext fun q => by simp only [U, mem_ofPred_eq, mem_iUnion]; exact Iff.rfl]
    exact isOpen_iUnion hUi
  -- one chart of the translated storey
  have hT : ∀ (c q : V), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => straightenInv (x - c)) q ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun x => straightenInv (x - c)) q := by
    intro c q
    have hd : HasFDerivAt (fun x => straightenInv (x - c)) (fderiv ℝ straightenInv (q - c)) q :=
      ((contDiff_straightenInv.differentiable (by simp) _).hasFDerivAt.comp q
        ((hasFDerivAt_id q).sub_const c)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have ho : ∀ y, 0 < (fderiv ℝ (fun x => straightenInv (x - c)) y).det := fun y => by
      rw [fderiv_comp_sub]
      exact det_fderiv_straightenInv_pos _
    refine ⟨isLocalDiffeomorphAt_of_injOn isOpen_univ
      ((contDiff_straightenInv.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn)
      (injective_straightenInv.comp (sub_left_injective)).injOn (fun y _ => ?_) (mem_univ q), ?_⟩
    · rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero _ (ho y).ne').bijective
    · show PreservesOrientation (differential (𝓡 3) (𝓡 3) _ q).toLinearMap
        (euclideanOrientation 3) (euclideanOrientation 3)
      rw [show differential (𝓡 3) (𝓡 3) (fun x => straightenInv (x - c)) q =
        fderiv ℝ (fun x => straightenInv (x - c)) q from mfderiv_eq_fderiv]
      exact (preservesOrientation_self_iff_det_pos _ _).2 (ho q)
  have hfl : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f q ∧
      PreservesOrientationAt (standardOrientation 3) M.orientation f q := by
    rintro q ⟨i, h₁, h₂⟩
    have hev : f =ᶠ[nhds q] fun x => e i (straightenInv (x - storey (R + 1) i)) :=
      Filter.eventually_of_mem ((hUi i).mem_nhds ⟨h₁, h₂⟩) fun x hx => hfv hx.1 hx.2
    have hm := (hQ₂ _).1 h₂
    refine ⟨((hT _ q).1.comp _ _ ((he.yGraph i).isLocalDiffeomorphAt _ hm)).congr_of_eventuallyEq
      hev, ?_⟩
    refine PreservesOrientationAt.congr ?_ hev
    exact PreservesOrientationAt.comp (f := fun x => straightenInv (x - storey (R + 1) i))
      ((he.yGraph i).orientation _ hm) (hT _ q).2
      (((he.yGraph i).isLocalDiffeomorphAt _ hm).mdifferentiableAt (by simp))
      ((hT _ q).1.mdifferentiableAt (by simp))
  have hinje : ∀ i, InjOn (e i) yGraphDomain := fun i p hp q hq h =>
    congrArg Subtype.val ((he.yGraph i).isOpenEmbedding.injective
      (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)
  have hfinj : InjOn f U := by
    rintro q ⟨i, h₁, h₂⟩ q' ⟨j, h₁', h₂'⟩ h
    rw [hfv h₁ h₂, hfv h₁' h₂'] at h
    obtain rfl : i = j := by
      by_contra hne
      exact (he.disjoint hne).le_bot ⟨⟨_, (hQ₂ _).1 h₂, rfl⟩, h ▸ ⟨_, (hQ₂ _).1 h₂', rfl⟩⟩
    exact sub_left_injective (injective_straightenInv (hinje i ((hQ₂ _).1 h₂) ((hQ₂ _).1 h₂') h))
  -- the slabs
  let S : Fin d × Fin n → Set V := fun k =>
    L ⁻¹' P k.2 ×ˢ Icc (3 * (R + 1) * (k.1 : ℕ) - R) (3 * (R + 1) * (k.1 : ℕ) + R)
  have hS : ∀ k q, q ∈ S k →
      (L (q - storey (R + 1) k.1)).1 ∈ P k.2 ∧ |(q - storey (R + 1) k.1) 2| ≤ R := by
    rintro ⟨i, m⟩ q ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · rw [map_sub]
      convert h₁ using 1
      ext l; fin_cases l <;> simp [L, planeHeightCLE_apply, storey]
    · simp [L, planeHeightCLE_apply] at h₂
      rw [abs_le]; simp [storey]; constructor <;> linarith
  have hSU : ∀ k, S k ⊆ U := fun k q hq =>
    ⟨k.1, (hS k q hq).2.trans_lt (by linarith), (hP k.2).2.2.2 (hS k q hq).1⟩
  have hSd : Pairwise (Disjoint on S) := fun k l hkl => disjoint_left.2 fun q hk hl => by
    obtain ⟨a, b⟩ := hS k q hk
    obtain ⟨a', b'⟩ := hS l q hl
    have h1 : k.1 = l.1 := hidx (b.trans_lt (by linarith)) (b'.trans_lt (by linarith))
    have h2 : k.2 ≠ l.2 := fun h => hkl (Prod.ext h1 h)
    rw [h1] at a
    exact (hPd h2).le_bot ⟨a, a'⟩
  obtain ⟨ψ', σ', W₀, E₀, g', hW₀, hW₀U, hSW, hE₀i, hE₀⟩ := g.exists_slabs_avoiding L hUo
    (fun q hq => (hfl q hq).1) (fun q hq => (hfl q hq).2) hfinj
    (fun k : Fin d × Fin n => (hP k.2).1) (fun k => (hP k.2).2.1) (fun k => (hP k.2).2.2.1)
    (fun k => by linarith) hSU hSd
  let F : Fin d → V → V := fun i p => straightenMap p + storey (R + 1) i
  have hF : ∀ i, Continuous (F i) := fun i =>
    contDiff_straightenMap.continuous.add continuous_const
  have hdom : IsOpen yGraphDomain := by
    rw [show yGraphDomain = straightenMap ⁻¹' ((fun q => (L q).1) ⁻¹' Q₂) by
      ext p; simp [hQ₂, straightenInv_straightenMap]]
    exact (hQ₂o.preimage (continuous_fst.comp L.continuous)).preimage contDiff_straightenMap.continuous
  have hstraight : ∀ i, ∀ p, F i p - storey (R + 1) i = straightenMap p := fun i p => by simp [F]
  have hfF : ∀ i p, |straightenMap p 2| < R + 1 → p ∈ yGraphDomain → f (F i p) = e i p := by
    intro i p h₁ h₂
    rw [hfv (i := i) (by rw [hstraight]; exact h₁)
      (by rw [hstraight, hQ₂, straightenInv_straightenMap]; exact h₂), hstraight,
      straightenInv_straightenMap]
  have hFT : ∀ i p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (F i) p ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (F i) p := by
    intro i p
    have hs : ContDiff ℝ ∞ (F i) := contDiff_straightenMap.add contDiff_const
    have hb : ∀ y, 0 < (fderiv ℝ (F i) y).det := fun y => by
      have h := ((contDiff_straightenInv.differentiable (by simp) (straightenMap y)).hasFDerivAt.comp y
        (contDiff_straightenMap.differentiable (by simp) y).hasFDerivAt)
      rw [show straightenInv ∘ straightenMap = id from funext straightenInv_straightenMap] at h
      have e' := congrArg ContinuousLinearMap.det (h.unique (hasFDerivAt_id y))
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ContinuousLinearMap.det] at e'
      simp at e'
      rw [show fderiv ℝ (F i) y = fderiv ℝ straightenMap y from fderiv_add_const _]
      exact pos_of_mul_pos_right (e'.symm ▸ one_pos) (det_fderiv_straightenInv_pos _).le
    refine ⟨isLocalDiffeomorphAt_of_injOn isOpen_univ hs.contMDiff.contMDiffOn
      (fun a _ b _ h => LeftInverse.injective straightenInv_straightenMap (add_right_cancel h))
      (fun y _ => ?_) (mem_univ p), ?_⟩
    · rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero _ (hb y).ne').bijective
    · show PreservesOrientation (differential (𝓡 3) (𝓡 3) _ p).toLinearMap
        (euclideanOrientation 3) (euclideanOrientation 3)
      rw [show differential (𝓡 3) (𝓡 3) (F i) p = fderiv ℝ (F i) p from mfderiv_eq_fderiv]
      exact (preservesOrientation_self_iff_det_pos _ _).2 (hb p)
  refine ⟨ψ', σ', (⋂ i, F i ⁻¹' W₀) ∩ {p | |straightenMap p 2| < R + 1} ∩ yGraphDomain,
    fun i p => E₀ (F i p), g', ?_,
    ⟨((isOpen_iInter_of_finite fun i => hW₀.preimage (hF i)).inter
      (isOpen_lt (hc2.comp contDiff_straightenMap.continuous).abs continuous_const)).inter hdom,
      inter_subset_right, ?_, ?_, fun i x hx =>
        (hFT i x).1.comp _ _ (hE₀ _ (mem_iInter.1 hx.1.1 i)).1, fun i x hx => ?_,
      fun i x hx => (hE₀ _ (mem_iInter.1 hx.1.1 i)).2.2.1⟩, fun i x hx => ?_⟩
  · intro p hp
    have h2 : |straightenMap p 2| ≤ R := ((Real.norm_eq_abs _).ge.trans
      (PiLp.norm_apply_le (straightenMap p) 2)).trans
      (mem_closedBall_zero_iff.1 (hCR (mem_image_of_mem _ hp)))
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hcov ⟨_, mem_image_of_mem _ hp, rfl⟩)
    refine ⟨⟨mem_iInter.2 fun i => hSW (i, m) ⟨?_, ?_⟩, h2.trans_lt (by linarith)⟩, hCd hp⟩
    · show (L (F i p)).1 ∈ P m
      convert hm using 1
      ext l; fin_cases l <;> simp [F, L, planeHeightCLE_apply, storey]
    · rw [abs_le] at h2
      simp [F, L, planeHeightCLE_apply, storey]
      constructor <;> linarith
  · intro i a ha b hb h
    exact LeftInverse.injective straightenInv_straightenMap
      (add_right_cancel (hE₀i (mem_iInter.1 ha.1.1 i) (mem_iInter.1 hb.1.1 i) h))
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hij (storey_inj hR1 ha.1.2 hb.1.2
      (hE₀i (mem_iInter.1 hb.1.1 j) (mem_iInter.1 ha.1.1 i) hab).symm)
  · obtain ⟨h₁, h₂, -⟩ := hE₀ _ (mem_iInter.1 hx.1.1 i)
    exact PreservesOrientationAt.comp (f := F i) h₂ (hFT i x).2
      (h₁.mdifferentiableAt (by simp)) ((hFT i x).1.mdifferentiableAt (by simp))
  · rw [(hE₀ _ (mem_iInter.1 hx.1.1 i)).2.2.2, hfF i x hx.1.2 hx.2]

end Canon.YGraphModel

end
