import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Side
import Canon.Other.Proofs.Lemmas.Manifold.StdTriangle
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Counting edges, faces and marked points

A triangulated simply connected surface has fewer edges than it has faces and marked points
together. Otherwise some integral function on the edges would sum to zero around each face without
being a difference of values at the end points; it would give a map to the circle which has no
lift to the real line.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

/-- The barycentric coordinates of the standard triangle. -/
def stdTriangleCoord (k : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ![1 - z 0 - z 1, z 0, z 1] k

lemma continuous_stdTriangleCoord (k : Fin 3) : Continuous (stdTriangleCoord k) := by
  fin_cases k <;> unfold stdTriangleCoord <;> simp <;> fun_prop

lemma stdTriangleCoord_sidePath (j k : Fin 3) (s : ℝ) :
    stdTriangleCoord j (sidePath k s) = if j = k then 1 - s else if j = k + 1 then s else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [stdTriangleCoord, sidePath, stdTriangleVertex, Fin.add_def, Fin.ext_iff]

/-- Scaling a bounded continuous function of a ratio by the denominator is continuous. -/
lemma continuous_mul_apply_div {r : ℝ → ℝ} (hr : Continuous r) {M : ℝ} (hM : ∀ x, |r x| ≤ M) :
    Continuous fun p : ℝ × ℝ => p.1 * r (p.2 / p.1) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p.1 0 with h | h
  · have h0 : Tendsto (fun q : ℝ × ℝ => |q.1| * M) (𝓝 p) (𝓝 0) := by
      have hc : Continuous fun q : ℝ × ℝ => |q.1| * M := by fun_prop
      simpa [h] using hc.tendsto p
    simp only [ContinuousAt, h, zero_mul]
    exact squeeze_zero_norm
      (fun q => by rw [Real.norm_eq_abs, abs_mul]; gcongr; exact hM _) h0
  · exact continuousAt_fst.mul
      (hr.continuousAt.comp (continuousAt_snd.div continuousAt_fst h))

/-- Continuous functions on the three sides of the standard triangle which agree at the corners
extend to a continuous function of the plane. -/
lemma exists_continuous_triangle_extension {B : Fin 3 → ℝ → ℝ}
    (hB : ∀ k, ContinuousOn (B k) (Icc 0 1)) (hcor : ∀ k, B k 1 = B (k + 1) 0) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous H ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, H (sidePath k s) = B k s := by
  let e : Fin 3 → ℝ → ℝ := fun k s => B k s - (1 - s) * B k 0 - s * B k 1
  let r : Fin 3 → ℝ → ℝ := fun k => IccExtend (zero_le_one' ℝ) fun s => e k s
  have hec : ∀ k, ContinuousOn (e k) (Icc 0 1) := fun k =>
    ((hB k).sub (by fun_prop)).sub (by fun_prop)
  have hrc : ∀ k, Continuous (r k) := fun k =>
    ((hec k).comp_continuous continuous_subtype_val fun s => s.2).Icc_extend'
  have hre : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, r k s = e k s := fun k s hs =>
    IccExtend_of_mem _ _ hs
  have hr₀ : ∀ k, r k 0 = 0 := fun k => by
    rw [hre k 0 (left_mem_Icc.2 zero_le_one)]
    simp [e]
  have hr₁ : ∀ k, r k 1 = 0 := fun k => by
    rw [hre k 1 (right_mem_Icc.2 zero_le_one)]
    simp [e]
  choose M hM using fun k => isCompact_Icc.exists_bound_of_continuousOn (hec k)
  have hrM : ∀ k x, |r k x| ≤ M k := fun k x => hM k _ (projIcc 0 1 zero_le_one x).2
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k z =>
    stdTriangleCoord k z + stdTriangleCoord (k + 1) z
  refine ⟨fun z => ∑ k, (B k 0 * stdTriangleCoord k z +
      w k z * r k (stdTriangleCoord (k + 1) z / w k z)),
    continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_stdTriangleCoord k)).add
      ((continuous_mul_apply_div (hrc k) (hrM k)).comp
        (((continuous_stdTriangleCoord k).add (continuous_stdTriangleCoord (k + 1))).prodMk
          (continuous_stdTriangleCoord (k + 1)))), fun k s hs => ?_⟩
  have hs' : ∀ x : ℝ, x * r k (x / x) = x * r k 1 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [div_self hx]
  have hsum : ∀ F : Fin 3 → ℝ, ∑ j, F j = F k + F (k + 1) + F (k + 2) := fun F => by
    fin_cases k <;> simp [Fin.sum_univ_three, Fin.add_def] <;> ring
  have hk : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 ∧ j + 1 + 1 = j + 2 ∧
      j + 2 + 1 = j := by decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hk k
  beta_reduce
  rw [hsum]
  simp only [w, stdTriangleCoord_sidePath, h₄, h₅, if_pos, if_neg h₁, if_neg h₂, if_neg h₃,
    add_zero, zero_add, zero_div, hr₀, mul_zero, sub_add_cancel, div_one, one_mul,
    hre k s hs]
  have hs₁ : ∀ x : ℝ, ∀ j, x * r j (x / x) = 0 := fun x j => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [div_self hx, hr₁, mul_zero]
  simp only [hs₁, ← hcor k, e]
  ring

/-- If the values are more than the equations and the parameters together, some solution of the
equations is not given by parameters. -/
lemma exists_mem_ker_notMem_range {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (L : (ι → ℤ) →ₗ[ℤ] κ → ℤ) (D : (μ → ℤ) →ₗ[ℤ] ι → ℤ)
    (h : Fintype.card κ + Fintype.card μ < Fintype.card ι) :
    ∃ z, L z = 0 ∧ z ∉ LinearMap.range D := by
  by_contra hc
  push Not at hc
  have hle : LinearMap.ker L ≤ LinearMap.range D := fun z hz => hc z hz
  have h₁ := Submodule.finrank_mono hle
  have h₂ := D.finrank_range_le
  have h₃ : Module.finrank ℤ (LinearMap.range L) ≤ Fintype.card κ :=
    (Submodule.finrank_le _).trans (Module.finrank_pi ℤ).le
  have h₄ := Submodule.finrank_quotient_add_finrank (LinearMap.ker L)
  rw [L.quotKerEquivRange.finrank_eq, Module.finrank_pi] at h₄
  rw [Module.finrank_pi] at h₂
  omega

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- A continuous map on a finite union of compact parametrised pieces. -/
private lemma continuousOn_image_of_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {p : X → S.carrier} (hp : ContinuousOn p K)
    {g : S.carrier → Y} (hg : ContinuousOn (g ∘ p) K) : ContinuousOn g (p '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hg C hC
  refine ⟨p '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
    (hp.mono inter_subset_right)).isClosed, ?_⟩
  rw [inter_eq_left.2 (image_mono inter_subset_right), ← hu', preimage_comp, image_preimage_inter]

/-- A triangulated simply connected surface has fewer edges than faces and marked points
together. -/
theorem numEdges_lt [SimplyConnectedSpace S.carrier] (T : IdealTriangulation S) :
    T.numEdges < T.numFaces + S.marked.card := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S.carrier
  obtain ⟨p₀, hp₀⟩ : S.marked.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty S.carrier)
    rcases T.cover x with h | ⟨i, -⟩ | ⟨f, -⟩
    exacts [⟨x, h⟩, ⟨_, (T.edge i).zero_mem⟩, ⟨_, (T.edge (T.side f 0)).zero_mem⟩]
  by_contra hlt
  choose φ hφc hφm hφ₀ hφ₁ hφ using T.exists_side_parameter
  -- The equations of the faces and the differences of values at the end points.
  have hint₀ : ∀ f k, ∃ a b : ℤ, φ f k 0 = a ∧ φ f k 1 = b := fun f k => by
    rcases hφ₀ f k with e | e <;> rcases hφ₁ f k with e' | e'
    exacts [⟨0, 0, by simp [e], by simp [e']⟩, ⟨0, 1, by simp [e], by simp [e']⟩,
      ⟨1, 0, by simp [e], by simp [e']⟩, ⟨1, 1, by simp [e], by simp [e']⟩]
  choose a b ha hb using hint₀
  let cf : Fin T.numFaces → Fin 3 → ℤ := fun f k => b f k - a f k
  let L : (Fin T.numEdges → ℤ) →ₗ[ℤ] Fin T.numFaces → ℤ :=
    LinearMap.pi fun f => ∑ k, cf f k • LinearMap.proj (T.side f k)
  let W := ↥(S.marked.erase p₀)
  let ext : (W → ℤ) →ₗ[ℤ] S.carrier → ℤ := LinearMap.pi fun x =>
    if hx : x ∈ S.marked.erase p₀ then LinearMap.proj ⟨x, hx⟩ else 0
  let D : (W → ℤ) →ₗ[ℤ] Fin T.numEdges → ℤ := LinearMap.pi fun i =>
    (LinearMap.proj (R := ℤ) (φ := fun _ : S.carrier => ℤ) (T.edge i 1) -
      LinearMap.proj (T.edge i 0)) ∘ₗ ext
  obtain ⟨z, hz, hzD⟩ := exists_mem_ker_notMem_range L D (by
    simp only [Fintype.card_fin, Fintype.card_coe, W, Finset.card_erase_of_mem hp₀]
    have := Finset.card_pos.2 ⟨p₀, hp₀⟩
    omega)
  have hzf : ∀ f, cf f 0 * z (T.side f 0) + cf f 1 * z (T.side f 1) +
      cf f 2 * z (T.side f 2) = 0 := fun f => by
    simpa [L, Fin.sum_univ_three] using congrFun hz f
  -- The lifts on the faces.
  let P : Fin T.numFaces → Fin 3 → ℤ := fun f =>
    ![0, cf f 0 * z (T.side f 0), cf f 0 * z (T.side f 0) + cf f 1 * z (T.side f 1)]
  let B : Fin T.numFaces → Fin 3 → ℝ → ℝ := fun f k s =>
    P f k + z (T.side f k) * (φ f k s - φ f k 0)
  have hB : ∀ f k, B f k 1 = B f (k + 1) 0 := fun f k => by
    have e := hzf f
    simp only [B, ha, hb, sub_self, mul_zero, add_zero]
    norm_cast
    fin_cases k <;> simp [P, cf, Fin.add_def] at e ⊢ <;> linarith
  choose H hHc hH using fun f => exists_continuous_triangle_extension (B := B f)
    (fun k => continuousOn_const.add (continuousOn_const.mul
      ((hφc f k).sub continuousOn_const))) (hB f)
  -- The map to the circle.
  let onEdge : S.carrier → Prop := fun x => ∃ i t, t ∈ Ioo (0 : ℝ) 1 ∧ T.edge i t = x
  let onFace : S.carrier → Prop := fun x => ∃ f w, w ∈ stdTriangleInterior ∧ T.face f w = x
  let g : S.carrier → AddCircle (1 : ℝ) := fun x =>
    if he : onEdge x then ((z he.choose * he.choose_spec.choose : ℝ) : AddCircle (1 : ℝ))
    else if hf : onFace x then (H hf.choose hf.choose_spec.choose : AddCircle (1 : ℝ)) else 0
  have hint : ∀ n : ℤ, ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := fun n =>
    AddCircle.coe_eq_zero_iff (1 : ℝ) |>.2 ⟨n, by simp⟩
  have hgm : ∀ x ∈ S.marked, g x = 0 := fun x hx => by
    have h₁ : ¬onEdge x := fun ⟨i, t, ht, e⟩ => (T.edge i).notMem_marked t ht (e ▸ hx)
    have h₂ : ¬onFace x := fun ⟨f, w, hw, e⟩ => T.notMem_marked f w hw (e ▸ hx)
    simp [g, h₁, h₂]
  have hge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g (T.edge i t) = ((z i * t : ℝ) : AddCircle (1 : ℝ)) := by
    intro i t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rw [hgm _ (T.edge i).zero_mem, mul_zero, AddCircle.coe_zero]
    · rw [hgm _ (T.edge i).one_mem, mul_one, hint]
    have he : onEdge (T.edge i t) := ⟨i, t, ht', rfl⟩
    obtain ⟨hj, hjt⟩ := he.choose_spec.choose_spec
    suffices key : ∀ j u, u ∈ Ioo (0 : ℝ) 1 → T.edge j u = T.edge i t →
        (z j * u : ℝ) = z i * t by
      simp only [g, dif_pos he]
      rw [key _ _ hj hjt]
    intro j u hu e
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (T.edge_disjoint hne) ⟨u, hu, e⟩ ⟨t, ht', rfl⟩
    rw [(T.edge j).injOn hu ht' e]
  have hgf : ∀ f, ∀ w ∈ stdTriangle, g (T.face f w) = (H f w : AddCircle (1 : ℝ)) := by
    intro f w hw
    have hside : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
        g (T.face f (sidePath k s)) = (H f (sidePath k s) : AddCircle (1 : ℝ)) := fun k s hs => by
      rw [← hφ f k s hs, hge _ _ (hφm f k hs), hH f k s hs]
      simp only [B, mul_sub, AddCircle.coe_add, AddCircle.coe_sub, hint, zero_add]
      rw [ha, ← Int.cast_mul, hint, sub_zero]
    rcases mem_stdTriangle_cases hw with hi | ⟨k, hk⟩ | ⟨k, rfl⟩
    · have hne : ¬onEdge (T.face f w) := fun ⟨i, t, ht, e⟩ =>
        disjoint_left.1 (T.edge_face_disjoint i f) ⟨t, ht, e⟩ ⟨w, hi, rfl⟩
      have hf : onFace (T.face f w) := ⟨f, w, hi, rfl⟩
      obtain ⟨hv, hve⟩ := hf.choose_spec.choose_spec
      suffices key : ∀ j v, v ∈ stdTriangleInterior → T.face j v = T.face f w → H j v = H f w by
        simp only [g, dif_neg hne, dif_pos hf]
        rw [key _ _ hv hve]
      intro j v hv' e
      obtain rfl : j = f := by
        by_contra h
        exact disjoint_left.1 (T.face_disjoint h) ⟨v, hv', e⟩ ⟨w, hi, rfl⟩
      rw [T.face_injOn j hv' hi e]
    · obtain ⟨s, hs, rfl⟩ := (sidePath_image k).symm.subset hk
      exact hside k s (Ioo_subset_Icc_self hs)
    · simpa [sidePath] using hside k 0 (left_mem_Icc.2 zero_le_one)
  have hgc : Continuous g := by
    let piece : Option (Fin T.numEdges ⊕ Fin T.numFaces) → Set S.carrier := fun o =>
      match o with
      | none => S.marked
      | some (.inl i) => (T.edge i).toFun '' Icc 0 1
      | some (.inr f) => T.face f '' stdTriangle
    have hedge : ∀ i, ContinuousOn (g ∘ (T.edge i).toFun) (Icc 0 1) := fun i =>
      (((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_const.mul continuous_id')).continuousOn).congr fun t ht => hge i t ht
    have hface : ∀ f, ContinuousOn (g ∘ T.face f) stdTriangle := fun f =>
      (((AddCircle.continuous_mk' (1 : ℝ)).comp (hHc f)).continuousOn).congr fun w hw => hgf f w hw
    refine (locallyFinite_of_finite piece).continuous (eq_univ_of_forall fun x => mem_iUnion.2 ?_)
      ?_ ?_
    · rcases T.cover x with h | ⟨i, t, ht, e⟩ | ⟨f, w, hw, e⟩
      exacts [⟨none, h⟩, ⟨some (.inl i), t, Ioo_subset_Icc_self ht, e⟩,
        ⟨some (.inr f), w, ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩, e⟩]
    · rintro (_ | i | f)
      exacts [S.marked.finite_toSet.isClosed,
        (isCompact_Icc.image_of_continuousOn (T.edge i).continuousOn).isClosed,
        (isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn f)).isClosed]
    · rintro (_ | i | f)
      exacts [continuousOn_const.congr fun x hx => hgm x hx,
        continuousOn_image_of_comp isCompact_Icc (T.edge i).continuousOn (hedge i),
        continuousOn_image_of_comp isCompact_stdTriangle (T.face_continuousOn f) (hface f)]
  -- The lift to the line shows that the solution is a difference of values at the end points.
  obtain ⟨h, ⟨-, hh⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨g, hgc⟩ p₀ 0 (by simpa using (hgm p₀ hp₀).symm)
  have hhg : ∀ x, (h x : AddCircle (1 : ℝ)) = g x := congrFun hh
  have hend : ∀ i, h (T.edge i 1) - h (T.edge i 0) = z i := fun i => by
    let u : ℝ → ℝ := fun t => h (T.edge i t) - z i * t
    have hu : ContinuousOn u (Icc 0 1) :=
      (h.continuous.comp_continuousOn (T.edge i).continuousOn).sub (by fun_prop)
    have huz : MapsTo u (Icc 0 1) (range ((↑) : ℤ → ℝ)) := fun t ht => by
      have : ((u t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, hhg, hge i t ht, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 this
      exact ⟨n, by simpa using hn⟩
    have := isPreconnected_Icc.constant_of_mapsTo 
      Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range hu huz
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    simp [u] at this
    linarith
  refine hzD ⟨fun x => ⌊h x⌋ - ⌊h p₀⌋, funext fun i => ?_⟩
  have hext : ∀ x ∈ S.marked, ext (fun x : W => ⌊h x⌋ - ⌊h p₀⌋) x = ⌊h x⌋ - ⌊h p₀⌋ := fun x hx => by
    by_cases hxp : x = p₀
    · simp [ext, hxp]
    · simp [ext, hx, hxp]
  simp only [D, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply]
  rw [hext _ (T.edge i).one_mem, hext _ (T.edge i).zero_mem,
    show h (T.edge i 1) = h (T.edge i 0) + z i by linarith [hend i], Int.floor_add_intCast]
  ring

end IdealTriangulation

end Canon

end
