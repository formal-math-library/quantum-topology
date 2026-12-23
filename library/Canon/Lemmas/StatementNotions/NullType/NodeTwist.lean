/-
Changing a homomorphism of the group of the framed link of a Y-graph inside its node.
-/
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.StatementNotions.NullType.NodeFunction
import Canon.Lemmas.StatementNotions.NullType.Twist
import Mathlib.Analysis.Convex.Contractible

/-!
# Twisting a homomorphism at the node of a Y-graph

Let `φ` be a homomorphism from the group of the framed link of a Y-graph that kills the meridians
modulo a commutative normal subgroup `B`.  It is the holonomy of a path transport which takes values
in `B` on the paths in the chart of the node.  Multiplying it there by powers of elements `a k` of
`B`, with the winding numbers round the three cores at the node as exponents, gives homomorphisms
with prescribed values on the meridians at the node, or on the parallels at the leaves.

## Main results

* `StatementNotions.NullType.exists_transport`: the path transport.
* `StatementNotions.NullType.exists_nodeTwist`: the twisted transports.
-/

open Set Clasper FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v : Fin nn} {l : Fin 3 → Fin nl}
  (hl : IsLeafSlots ends v l) {c : ℕ} {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L)

include h hl in
/-- The chart of the node, seen in the complement of no component, has a simply connected image. -/
theorem simplyConnectedSpace_node (L : Knot.Link (𝓡 3) M c) :
    SimplyConnectedSpace
      {x : L.complementOf ∅ | (x : M) ∈ χ (Sum.inr (Sum.inr v)) '' nodeDomain} := by
  have hmem : ∀ p : M, p ∈ L.complementOf ∅ := fun p =>
    (L.mem_complementOf ∅ p).2 fun i hi => absurd hi (Finset.notMem_empty i)
  have hemb := isOpenEmbedding_domRestrict_of_injOn
    (isOpen_chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn))
    (h.1 (Sum.inr (Sum.inr v))).continuousOn (injOn_node h hl)
  let f : nodeDomain → L.complementOf ∅ := fun p => ⟨χ (Sum.inr (Sum.inr v)) p, hmem _⟩
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp (hemb.continuous.subtype_mk _) continuous_subtype_val
      hemb.isEmbedding
  have hr : range f = {x : L.complementOf ∅ | (x : M) ∈ χ (Sum.inr (Sum.inr v)) '' nodeDomain} := by
    ext x
    exact ⟨fun ⟨p, hp⟩ => ⟨p, p.2, congrArg Subtype.val hp⟩,
      fun ⟨p, hp, e⟩ => ⟨⟨p, hp⟩, Subtype.ext e⟩⟩
  have hz : (0 : ℝ × ℂ) ∈ nodeDomain := Or.inl ⟨by simp, by simp⟩
  have : ContractibleSpace nodeDomain := StarConvex.contractibleSpace (x := (0 : ℝ × ℂ))
    (starConvex_zero_iff.2 fun p hp a h0 h1 => smul_mem_nodeDomain hp h0 h1) ⟨0, hz⟩
  have : ContractibleSpace (range f) := hf.toHomeomorph.symm.contractibleSpace
  rw [← hr]
  infer_instance

variable [PathConnectedSpace M] {G : Type*} [Group G] {B : Subgroup G}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A transport adapted to a simply connected set.**  A homomorphism from the group of the link
that kills the meridians modulo the normal subgroup `B` is the holonomy of a path transport with
values in `B` on the paths in a simply connected set `W` of the manifold. -/
theorem exists_transport [B.Normal] (W : Set M)
    [SimplyConnectedSpace {x : L.complementOf ∅ | (x : M) ∈ W}] {b : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G)
    (hφ : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j)) :
    ∃ τ : PathTransport (L.complementOf Finset.univ) G, τ.holonomyHom b = φ ∧
      ∀ {x y : L.complementOf Finset.univ} (p : Path x y),
        (∀ t, (p t : M) ∈ W) → τ.toFun p ∈ B := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  have : PathConnectedSpace (L.complementOf ∅) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf ∅)
  set i := L.inclusionOf (Finset.empty_subset Finset.univ) with hi
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset Finset.univ) _
    fun j _ _ => hφ j
  obtain ⟨ρ, rfl⟩ := PathTransport.exists_holonomyHom_eq (i b) ψ
  obtain ⟨u, hu⟩ := ρ.exists_isPotentialOn {x : L.complementOf ∅ | (x : M) ∈ W}
  obtain ⟨τ, rfl⟩ := PathTransport.exists_holonomyHom_eq b φ
  obtain ⟨k, hk⟩ := FiniteGauge.exists_eq_gauge_of_holonomyHom_eq (ρ.comap i)
    (τ.map (QuotientGroup.mk' B)) b (by
      refine MonoidHom.ext fun g => ?_
      have h1 := DFunLike.congr_fun hψ g
      induction g using Quotient.inductionOn with
      | _ p =>
        exact (map_inv (QuotientGroup.mk' B) (τ.toFun p)).symm.trans
          (show QuotientGroup.mk' B (τ.toFun p)⁻¹ = (ρ.toFun (p.map i.continuous))⁻¹ from
            h1.symm))
  -- a function with the values of the potential modulo `B`
  choose w hw using fun x => QuotientGroup.mk'_surjective B (u (i x) * k x)
  refine ⟨τ.gauge fun x => (w x)⁻¹ * w b, ?_, fun {x y} p hp => ?_⟩
  · refine MonoidHom.ext fun g => ?_
    rw [PathTransport.holonomyHom_gauge]
    group
  · rw [PathTransport.gauge_toFun]
    have e : ((w x)⁻¹ * w b)⁻¹ * τ.toFun p * ((w y)⁻¹ * w b) =
        (w b)⁻¹ * (w x * τ.toFun p * (w y)⁻¹) * (w b)⁻¹⁻¹ := by group
    rw [e]
    refine Subgroup.Normal.conj_mem inferInstance _ ?_ _
    rw [← QuotientGroup.eq_one_iff]
    have h1 := congrArg (fun θ => θ.toFun p) hk
    have h2 : (ρ.comap i).toFun p = (u (i x))⁻¹ * u (i y) := hu (p.map i.continuous) hp
    have h3 : QuotientGroup.mk' B (τ.toFun p) = (u (i x) * k x)⁻¹ * (u (i y) * k y) := by
      refine h1.trans ?_
      rw [PathTransport.gauge_toFun, h2]
      group
    show QuotientGroup.mk' B (w x * τ.toFun p * (w y)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, h3, hw, hw]
    group

/-! ### The parallel at a leaf -/

/-- The real part of the points of the unit circle on the three arcs of the parallel at a leaf. -/
theorem re_exp_two_pi_mul {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (r ≤ 1 / 6 ∨ 5 / 6 ≤ r → 1 / 2 ≤ (Circle.exp (2 * Real.pi * r) : ℂ).re) ∧
      (1 / 6 ≤ r → r ≤ 5 / 6 → (Circle.exp (2 * Real.pi * r) : ℂ).re ≤ 1 / 2) := by
  have hπ := Real.pi_pos
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
      (s ≤ 1 / 6 → 1 / 2 ≤ Real.cos (2 * Real.pi * s)) ∧
        (1 / 6 ≤ s → Real.cos (2 * Real.pi * s) ≤ 1 / 2) := by
    intro s hs0 hs1
    rw [← Real.cos_pi_div_three]
    exact ⟨fun h => Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
        (by nlinarith),
      fun h => Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)⟩
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rcases le_total r (1 / 2) with hr | hr
  · exact ⟨fun h => (key r h0 hr).1 (h.elim id fun h => by linarith),
      fun h _ => (key r h0 hr).2 h⟩
  · have e : Real.cos (2 * Real.pi * r) = Real.cos (2 * Real.pi * (1 - r)) := by
      rw [← Real.cos_neg, ← Real.cos_add_two_pi]
      congr 1
      ring
    rw [e]
    exact ⟨fun h => (key (1 - r) (by linarith) (by linarith)).1 (by
        rcases h with h | h <;> linarith),
      fun _ h => (key (1 - r) (by linarith) (by linarith)).2 (by linarith)⟩

/-- The outer parallel of the standard solid torus in the box round the band. -/
theorem stdTube_arg_one_mem_stdOverlap {z : Circle} (hz : 1 / 2 ≤ (z : ℂ).re) :
    stdTube ((z : ℂ).arg, 1) ∈ stdOverlap := by
  have h1 := Complex.abs_re_le_norm (z : ℂ)
  have h2 := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h1 h2
  rw [abs_le] at h1
  refine ⟨(stdTube_bounds _ (by simp)).1.trans_lt (by norm_num), ?_⟩
  rw [stdTube_arg]
  norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

omit [T2Space M] [PathConnectedSpace M] in
include h hl in
/-- The outer parallel at a leaf avoids the supports of the winding functions away from the band. -/
theorem leaf_stdTube_arg_one_notMem {z : Circle} (hz : (z : ℂ).re ≤ 1 / 2) (i k : Fin 3) :
    χ (Sum.inl (l i)) (stdTube ((z : ℂ).arg, 1)) ∉
      χ (Sum.inr (Sum.inr v)) '' (slotRot k '' windingSupport) := by
  rintro ⟨_, ⟨q, hq, rfl⟩, e⟩
  have hq' := windingSupport_subset_windingBox hq
  obtain ⟨hov, e'⟩ := exists_of_node_eq_leaf h hl (slotRot_mem_nodeDomain_of_mem_windingBox k hq')
    (stdTube_mem_leafDomain_of_norm_le_two _ (by simp)).1 e
  obtain rfl := eq_of_slotRot_eq hq' (stdOverlap_stdFlip_mem _ hov) e'
  have h1 := hq.2
  rw [slotRot_injective _ e', norm_stdFlip_snd_sub_one, stdTube_arg] at h1
  have h2 := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
  norm_num at h3
  nlinarith

/-! ### The twisted transports -/

variable (e : Fin c ≃ Fin ne × Bool)
  (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
    ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))

omit [PathConnectedSpace M] in
include h hl hT in
/-- **Twisting at the node.**  Let `τ` be a path transport on the complement of the link with values
in the commutative subgroup `B` on the paths in the chart of the node.  For elements `a k` of `B`
there is a transport which differs from `τ` by the factor `a k` on the meridian of the component at
the slot `k`, by `a k` or its inverse on the parallel of the component at the other end of the edge,
if `τ` lies in `B` there, and does not differ on the parallels at the node. -/
theorem exists_nodeTwist (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (τ : PathTransport (L.complementOf Finset.univ) G)
    (hτ : ∀ {x y : L.complementOf Finset.univ} (p : Path x y),
      (∀ t, (p t : M) ∈ χ (Sum.inr (Sum.inr v)) '' nodeDomain) → τ.toFun p ∈ B)
    {a : Fin 3 → G} (ha : ∀ k, a k ∈ B) :
    ∃ ρ : PathTransport (L.complementOf Finset.univ) G,
      (∀ j i, e j = ends (Sum.inr (Sum.inr (v, i))) →
        ρ.toFun (circleLoop (T.meridianOf Finset.univ j)) =
          τ.toFun (circleLoop (T.meridianOf Finset.univ j)) * a i) ∧
      (∀ j i, e j = ends (Sum.inr (Sum.inr (v, i))) →
        ∀ ℓ : C(Circle, L.complementOf Finset.univ),
          (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) →
            ρ.toFun (circleLoop ℓ) = τ.toFun (circleLoop ℓ)) ∧
      ∀ j i, e j = ends (Sum.inl (l i)) → ∀ ℓ : C(Circle, L.complementOf Finset.univ),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → τ.toFun (circleLoop ℓ) ∈ B →
          ρ.toFun (circleLoop ℓ) = τ.toFun (circleLoop ℓ) *
            a i ^ (if twist (ends (Sum.inr (Sum.inr (v, i)))).1 then (1 : ℤ) else -1) := by
  classical
  let _ : CommGroup B :=
    { (inferInstance : Group B) with mul_comm := fun x y => Subtype.ext (hB x x.2 y y.2) }
  choose Φ hΦc hΦn hΦl hΦ1 using exists_nodeFunction h hl
  have hcore : ∀ k (x : L.complementOf Finset.univ), (x : M) ∈
      (range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ := by
    rintro k x ⟨t, ht⟩
    refine (L.mem_complementOf Finset.univ x).1 x.2 (e.symm (ends (Sum.inr (Sum.inr (v, k)))))
      (Finset.mem_univ _) t ?_
    rw [← T.core, hT _ _ t 0 (e.apply_symm_apply _) (by simp)]
    exact ht
  let Ψ : Fin 3 → C(L.complementOf Finset.univ, Circle) := fun k =>
    ⟨fun x => Φ k x, (hΦc k).comp_continuous continuous_subtype_val (hcore k)⟩
  let w := windingTransport (fun k => (⟨a k, ha k⟩ : B)) Ψ
  have hemb := isOpenEmbedding_domRestrict_of_injOn
    (isOpen_chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn))
    (h.1 (Sum.inr (Sum.inr v))).continuousOn (injOn_node h hl)
  -- the chart of the node and the points off the supports
  let U : Set (L.complementOf Finset.univ) :=
    {x | (x : M) ∈ χ (Sum.inr (Sum.inr v)) '' nodeDomain}
  let S : Set M := ⋃ k, χ (Sum.inr (Sum.inr v)) '' (slotRot k '' windingSupport)
  let V : Set (L.complementOf Finset.univ) := {x | (x : M) ∈ Sᶜ}
  have hsub : ∀ k, slotRot k '' windingSupport ⊆ nodeDomain := by
    rintro k _ ⟨q, hq, rfl⟩
    exact slotRot_mem_nodeDomain_of_mem_windingBox k (windingSupport_subset_windingBox hq)
  have hU : IsOpen U := by
    have h1 := hemb.isOpen_range
    rw [Set.range_domRestrict] at h1
    exact h1.preimage continuous_subtype_val
  have hV : IsOpen V :=
    (isClosed_iUnion_of_finite fun k => ((isCompact_windingSupport.image
      (contDiff_slotRot k).continuous).image_of_continuousOn
        ((h.1 (Sum.inr (Sum.inr v))).continuousOn.mono (hsub k))).isClosed).isOpen_compl.preimage
          continuous_subtype_val
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : (x : M) ∈ S
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact Or.inl (image_mono (hsub k) hk)
    · exact Or.inr hx
  have hcB : ∀ {x y : L.complementOf Finset.univ} (p : Path x y),
      (w.map B.subtype).toFun p ∈ B := fun p => (w.toFun p).2
  have hcV : ∀ {x y : L.complementOf Finset.univ} (p : Path x y), (∀ t, p t ∈ V) →
      (w.map B.subtype).toFun p = 1 := fun p hp => congrArg Subtype.val
    (windingTransport_eq_one _ _ p fun k t => hΦ1 k _ fun hk => hp t (mem_iUnion.2 ⟨k, hk⟩))
  obtain ⟨ρ, hρU, hρV⟩ := exists_twist hB hU hV hUV τ (w.map B.subtype) hτ hcB hcV
  have hval : ∀ (ℓ : C(Circle, L.complementOf Finset.univ)) (i : Fin 3) (n : ℤ),
      (∀ k, Circle.degree ((Ψ k).comp ℓ) = if k = i then n else 0) →
        (w.map B.subtype).toFun (circleLoop ℓ) = a i ^ n := by
    intro ℓ i n hd
    show ((w.toFun (circleLoop ℓ) : B) : G) = _
    rw [windingTransport_circleLoop, Finset.prod_eq_single i]
    · rw [hd, if_pos rfl]
      rfl
    · intro k _ hk
      rw [hd, if_neg hk, zpow_zero]
    · simp
  have hnode : ∀ {j i}, e j = ends (Sum.inr (Sum.inr (v, i))) → ∀ t w, ‖w‖ ≤ 1 →
      T j (t, w) = χ (Sum.inr (Sum.inr v)) (slotRot i (stdTube (t, w))) := fun hj t w hw =>
    hT _ _ t w hj hw
  have hnodeU : ∀ (i : Fin 3) (t : ℝ) {w : ℂ}, ‖w‖ ≤ 1 → slotRot i (stdTube (t, w)) ∈ nodeDomain :=
    fun i t w hw => slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
      (Sum.inr (Sum.inr (v, i))) t (hw.trans one_le_two)
  refine ⟨ρ, fun j i hj => ?_, fun j i hj ℓ hℓ => ?_, fun j i hj ℓ hℓ hτℓ => ?_⟩
  · have hd : ∀ k, Circle.degree ((Ψ k).comp (T.meridianOf Finset.univ j)) =
        if k = i then 1 else 0 := fun k => by
      rw [degree_eq_of_meridian_model (i - k) false True False _ fun z => ?_]
      · simp [sub_eq_zero, eq_comm]
      · show Φ k (T j (0, z)) = _
        rw [hnode hj 0 _ (Circle.norm_coe _).le, hΦn k i 0 _ (Circle.norm_coe _).le]
        simp
    rw [hρU, hval _ i 1 hd, zpow_one]
    exact fun t => ⟨_, hnodeU i 0 (Circle.norm_coe _).le,
      (hnode hj 0 _ (Circle.norm_coe _).le).symm⟩
  · have hd : ∀ k, Circle.degree ((Ψ k).comp ℓ) = if k = i then 0 else 0 := fun k => by
      rw [degree_eq_of_parallel_model (i - k) false True False _ fun z => ?_]
      · simp
      · show Φ k (ℓ z) = _
        rw [hℓ, hnode hj _ 1 (by simp), hΦn k i _ 1 (by simp)]
        simp
    rw [hρU, hval _ i 0 hd, zpow_zero, mul_one]
    exact fun t => ⟨_, hnodeU i _ (w := 1) (by simp),
      ((hℓ _).trans (hnode hj _ 1 (by simp))).symm⟩
  · have hleaf : ∀ z : Circle,
        (ℓ z : M) = χ (Sum.inl (l i)) (stdTube ((z : ℂ).arg, 1)) := fun z => by
      rw [hℓ, hT j (Sum.inl (l i)) _ 1 hj (by simp)]
      exact congrArg _ (slotRot_zero_apply _)
    have hd : ∀ k, Circle.degree ((Ψ k).comp ℓ) = if k = i then
        (if twist (ends (Sum.inr (Sum.inr (v, i)))).1 then (1 : ℤ) else -1) else 0 := fun k => by
      rw [degree_eq_of_parallel_model 0 (twist (ends (Sum.inr (Sum.inr (v, k)))).1) False (k = i) _
        fun z => ?_]
      · by_cases hk : k = i
        · subst hk
          simp
        · simp [hk]
      · show Φ k (ℓ z) = _
        rw [hleaf, hΦl k i _ 1 (by simp)]
        simp [eq_comm]
    have hU' : ∀ r : unitInterval, ((r : ℝ) ≤ 1 / 6 ∨ 5 / 6 ≤ (r : ℝ)) →
        circleLoop ℓ r ∈ U := fun r hr => by
      have hz := stdTube_arg_one_mem_stdOverlap ((re_exp_two_pi_mul r.2.1 r.2.2).1 hr)
      have hz' := stdOverlap_stdFlip_mem (twist (ends (Sum.inr (Sum.inr (v, i)))).1) hz
      refine ⟨_, Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _
        ⟨hz'.1, by linarith [hz'.2.1], hz'.2.2.1, hz'.2.2.2⟩⟩), ?_⟩
      exact ((hleaf _).trans (leaf_eq_node h hl hz)).symm
    have hV' : ∀ r : unitInterval, 1 / 6 ≤ (r : ℝ) → (r : ℝ) ≤ 5 / 6 → circleLoop ℓ r ∈ V :=
      fun r hr hr' hS => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hS
        refine leaf_stdTube_arg_one_notMem h hl ((re_exp_two_pi_mul r.2.1 r.2.2).2 hr hr') i k ?_
        rw [← hleaf]
        exact hk
    rw [toFun_eq_mul_of_parts (U := U) (V := V) hB hτ hcB hcV hρU hρV (circleLoop ℓ) hτℓ
      (s := ⟨1 / 6, by norm_num, by norm_num⟩) (t := ⟨5 / 6, by norm_num, by norm_num⟩)
      (Subtype.mk_le_mk.2 (by norm_num)) (fun r hr => hU' r (Or.inl hr))
      (fun r hr hr' => hV' r hr hr') fun r hr => hU' r (Or.inr hr), hval _ i _ hd]

end StatementNotions.NullType

end
