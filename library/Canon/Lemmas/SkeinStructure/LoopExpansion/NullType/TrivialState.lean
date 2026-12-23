/-
Surgery along the trivial state of a Y-clasper moves only the charts of the clasper.
-/
import Canon.Lemmas.Clasper.ExchangeFamily
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.SurgeryPush
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperFrame
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperSystems
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.EdgeExchange

/-!
# Surgery along the trivial state of a Y-clasper

In the trivial state the three components at the node lie in layers, so they can be squeezed into
the slots without crossing the leaves.  Then each of them bounds a disc met only by the leaf at
its slot, and the surgery along the six solid tori is realised by a map which moves only a
compact part of the charts of the clasper.

## Main definitions

* `SkeinStructure.NullType.squeezedChart`: the chart of a node squeezed into a slot.

## Main results

* `SkeinStructure.NullType.exists_isSupportedExchange_family`: surgeries apart from one another,
  taken together.
* `SkeinStructure.NullType.IsYFrame.exists_isSupportedExchange`: the trivial state.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The standard orientation of the model. -/
private abbrev stdO : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- Finitely many surgeries, each realised away from the solid tori of the others, are realised
together within the union of their sets. -/
theorem exists_isSupportedExchange_family {ι β : Type*} [Finite ι]
    {κ ν : ι → β → ℝ × ℂ → M} {f : ι → M → M} {S : ι → Set M}
    (h : ∀ i, IsSupportedExchange o (κ i) (ν i) (f i) (S i))
    (hd : ∀ i j, i ≠ j → ∀ b (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ j b (t, w) ∉ S i) :
    ∃ (ν' : ι × β → ℝ × ℂ → M) (f' : M → M),
      IsSupportedExchange o (fun x : ι × β => κ x.1 x.2) ν' f' (⋃ i, S i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  cases n with
  | zero =>
    have : IsEmpty ι := e.isEmpty
    have hc : GraphClasper.tubeCores (fun x : ι × β => κ x.1 x.2) = ∅ := by
      simp [GraphClasper.tubeCores]
    have hS : (⋃ i, S i) = ∅ := iUnion_of_empty S
    rw [hS]
    refine ⟨fun x => κ x.1 x.2, id, ⟨?_, isCompact_empty, hc ▸ isClosed_empty, fun p _ => rfl,
      isEmptyElim, isEmptyElim⟩⟩
    refine ⟨contMDiff_id.contMDiffOn, injective_id.injOn,
      fun p _ => Manifold.Orientation.preservesAt_id o p, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim, ?_, isEmptyElim⟩
    rw [hc]
    simp
  | succ n =>
    obtain ⟨ν', f', h', -⟩ := IsSupportedExchange.exists_of_fin (K := fun j => S (e.symm j))
      (fun j => h (e.symm j)) (fun j => (h (e.symm j)).apply_of_notMem)
      fun a b hab => hd _ _ fun he => hab.ne (e.symm.injective he)
    have hr := h'.reindex (Equiv.prodCongr e (Equiv.refl β))
    have hU : (⋃ j, S (e.symm j)) = ⋃ i, S i := e.symm.surjective.iUnion_comp S
    have hκ : (fun x : ι × β => κ (e.symm ((Equiv.prodCongr e (Equiv.refl β)) x).1)
        ((Equiv.prodCongr e (Equiv.refl β)) x).2) = fun x => κ x.1 x.2 := by
      funext x
      simp
    rw [hU, hκ] at hr
    exact ⟨_, _, hr⟩

/-- Framed solid tori depend only on the closed solid tori. -/
theorem isFramedTubes_congr {ι : Type*} {κ κ' : ι → ℝ × ℂ → M} (h : IsFramedTubes o κ)
    (hκ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → κ' x (t, w) = κ x (t, w)) : IsFramedTubes o κ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have he : ∀ x, EqOn (κ' x) (κ x) (univ ×ˢ Metric.closedBall (0 : ℂ) 1) := fun x q hq =>
    hκ x q.1 q.2 (mem_closedBall_zero_iff.1 hq.2)
  refine ⟨h1, fun x => (h2 x).congr (he x), fun x q hq => (h3 x q hq).congr_of_eventuallyEq ?_,
    fun x x' q hq q' hq' => ?_⟩
  · filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq] with p hp
    exact (he x ⟨mem_univ _, Metric.ball_subset_closedBall hp.2⟩).symm
  · rw [he x hq, he x' hq']
    exact h4 x x' q hq q' hq'

/-- Framed solid tori go to framed solid tori under an orientation preserving diffeomorphism. -/
theorem isFramedTubes_comp_diffeomorph {ι : Type*} {κ : ι → ℝ × ℂ → M}
    (h : IsFramedTubes o κ) (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) :
    IsFramedTubes o fun x => Φ ∘ κ x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun x => Φ.contMDiff.comp_contMDiffOn (h2 x), fun x q hq => ?_,
    fun x x' q hq q' hq' => Φ.injective.eq_iff.trans (h4 x x' q hq q' hq')⟩
  exact (hor _).comp (h3 x q hq) (Φ.contMDiff.mdifferentiableAt (by simp))
    ((((h2 x).mono (prod_mono subset_rfl Metric.ball_subset_closedBall)).contMDiffAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq)).mdifferentiableAt (by simp))

/-- The domain of a node is invariant under the rotations to the slots. -/
theorem slotRot_mem_nodeDomain (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    slotRot k p ∈ nodeDomain := by
  rcases hp with ⟨h1, h2⟩ | hp
  · exact Or.inl ⟨h1, by
      show ‖slotDir k * p.2‖ < 3
      rwa [norm_mul, norm_slotDir, one_mul]⟩
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    rw [slotRot_slotRot]
    exact Or.inr (mem_iUnion.2 ⟨_, q, hq, rfl⟩)

/-- The squeezed domains of disk-leaves at different slots are disjoint. -/
theorem eq_of_slotRot_slotSqueeze_eq {k k' : Fin 3} {p p' : ℝ × ℂ} (hp : p ∈ diskLeafDomain)
    (hp' : p' ∈ diskLeafDomain)
    (h : slotRot k (slotSqueeze 1 p) = slotRot k' (slotSqueeze 1 p')) : k = k' ∧ p = p' := by
  by_cases hk : k = k'
  · subst hk
    exact ⟨rfl, injective_slotSqueeze ⟨zero_le_one, le_rfl⟩ (slotRot_injective k h)⟩
  exfalso
  obtain ⟨b, hb, hdir⟩ : ∃ b : ℝ, (b = Real.sqrt 3 / 2 ∨ b = -(Real.sqrt 3 / 2)) ∧
      slotDir k' = slotDir k * ⟨-1 / 2, b⟩ := by
    rcases slotDir_eq_mul_of_ne hk with hdir | hdir
    exacts [⟨_, Or.inl rfl, hdir⟩, ⟨_, Or.inr rfl, hdir⟩]
  have h2 : slotDir k * (slotSqueeze 1 p).2 = slotDir k' * (slotSqueeze 1 p').2 :=
    (congrArg Prod.snd h :)
  rw [hdir, mul_assoc] at h2
  have hz := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
  have s1 := abs_im_slotSqueeze_one_lt hp
  have s2 := abs_im_slotSqueeze_one_lt hp'
  rw [hz, Complex.mul_re, Complex.mul_im] at s1
  rw [abs_lt] at s1 s2
  have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rcases hb with rfl | rfl <;> simp only at s1 <;> nlinarith

/-- A point of the box round the band is not moved by the squeeze. -/
theorem slotSqueeze_eq_self_of_mem_stdOverlap {p : ℝ × ℂ} (hp : p ∈ stdOverlap) :
    slotSqueeze 1 p = p :=
  slotSqueeze_of_le 1 hp.2.1.le

/-- The box round the band lies in the chart domain of a disk-leaf. -/
theorem mem_diskLeafDomain_of_mem_stdOverlap {p : ℝ × ℂ} (hp : p ∈ stdOverlap) :
    p ∈ diskLeafDomain :=
  Or.inr (stdOverlap_subset_stdStrip hp)

variable {γ : Set M} {node : ℝ × ℂ → M} {leaf : Fin 3 → ℝ × ℂ → M} {twist : Fin 3 → Bool}

/-- The solid tori at a node lie in its chart domain, in both states. -/
theorem layeredTube_mem_nodeDomain (k : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    layeredTube k (t, w) ∈ nodeDomain ∧ slotRot k (stdTube (t, w)) ∈ nodeDomain := by
  have hd := (stdTube_mem_leafDomain_of_norm_le_two t (show ‖w‖ ≤ 2 by linarith)).1.1
  refine ⟨?_, slotRot_mem_nodeDomain k (hd.imp id fun h =>
    mem_iUnion.2 ⟨0, _, h, slotRot_zero _⟩)⟩
  obtain ⟨ψ, -, -, hψid, -, hψ1⟩ := exists_squeeze fun _ => false
  by_cases hb : layeredTube k (t, w) ∈ moveBox
  · exact moveBox_subset_nodeDomain hb
  · rw [← hψid 1 _ hb, hψ1 k t w hw]
    exact slotRot_mem_nodeDomain k (slotSqueeze_one_mem_nodeDomain hd)

/-- The chart of a node squeezed into the slot `k`, the chart of a disk-leaf there. -/
def squeezedChart (node : ℝ × ℂ → M) (k : Fin 3) (p : ℝ × ℂ) : M :=
  node (slotRot k (slotSqueeze 1 p))

namespace IsYFrame

/-- The squeezed chart at a slot and the leaf there are joined by an edge. -/
theorem isEdgeFrame (hF : IsYFrame o γ node leaf twist) (k : Fin 3) :
    IsEdgeFrame o (leaf k) (squeezedChart node k) (twist k) := by
  have hsq : ContDiff ℝ ∞ (slotSqueeze 1) :=
    contDiff_slotSqueeze.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ∀ p ∈ diskLeafDomain, slotRot k (slotSqueeze 1 p) ∈ nodeDomain := fun p hp =>
    slotRot_mem_nodeDomain k (slotSqueeze_one_mem_nodeDomain hp)
  refine ⟨hF.smooth_leaf k, hF.smooth_node.comp
    ((contDiff_slotRot k).comp hsq).contMDiff.contMDiffOn hmap, hF.preserves_leaf k,
    fun p hp => ⟨(hF.preserves_node _ (hmap p hp)).1, ?_⟩, fun p hp p' hp' e =>
    (hF.eq_of_leaf k k p hp p' hp' e).2, fun p hp p' hp' e => ?_, fun p hp q hq => ?_⟩
  · have d1 := hsq.contMDiff.mdifferentiableAt (x := p) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have d2 := (contDiff_slotRot k).contMDiff.mdifferentiableAt
      (x := slotSqueeze 1 p) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have d3 := (hF.smooth_node.contMDiffAt
      (isOpen_nodeDomain.mem_nhds (hmap p hp))).mdifferentiableAt (by simp)
    have p2 : stdO.PreservesAt stdO (slotRot k ∘ slotSqueeze 1) p :=
      (preservesAt_slotRot k _).comp (preservesAt_slotSqueeze ⟨zero_le_one, le_rfl⟩ p) d2 d1
    exact Manifold.Orientation.PreservesAt.comp (f := slotRot k ∘ slotSqueeze 1) (g := node)
      (hF.preserves_node _ (hmap p hp)).2 p2 d3 (d2.comp p d1)
  · exact (eq_of_slotRot_slotSqueeze_eq hp hp'
      (hF.injOn_node (hmap p hp) (hmap p' hp') e)).2
  · rw [squeezedChart, hF.meet k _ (hmap p hp) q hq]
    constructor
    · rintro ⟨r, hr, e, rfl⟩
      have : p = r := (eq_of_slotRot_slotSqueeze_eq hp (mem_diskLeafDomain_of_mem_stdOverlap hr)
        (e.trans (by rw [slotSqueeze_eq_self_of_mem_stdOverlap hr]))).2
      exact ⟨this ▸ hr, by rw [this]⟩
    · rintro ⟨hr, rfl⟩
      exact ⟨p, hr, by rw [slotSqueeze_eq_self_of_mem_stdOverlap hr], rfl⟩

/-- The supports at different slots are apart. -/
theorem disjoint_slots (hF : IsYFrame o γ node leaf twist) :
    Pairwise fun k k' => Disjoint (leaf k '' leafDomain ∪ squeezedChart node k '' diskLeafDomain)
      (leaf k' '' leafDomain ∪ squeezedChart node k' '' diskLeafDomain) := by
  have hmap : ∀ k, ∀ p ∈ diskLeafDomain, slotRot k (slotSqueeze 1 p) ∈ nodeDomain := fun k p hp =>
    slotRot_mem_nodeDomain k (slotSqueeze_one_mem_nodeDomain hp)
  have key : ∀ k k', ∀ p ∈ diskLeafDomain, ∀ q ∈ leafDomain,
      squeezedChart node k p = leaf k' q → k = k' := fun k k' p hp q hq e => by
    obtain ⟨r, hr, e, -⟩ := (hF.meet k' _ (hmap k p hp) q hq).1 e
    exact (eq_of_slotRot_slotSqueeze_eq hp (mem_diskLeafDomain_of_mem_stdOverlap hr)
      (e.trans (by rw [slotSqueeze_eq_self_of_mem_stdOverlap hr]))).1
  intro k k' hne
  refine disjoint_left.2 ?_
  rintro y (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
  · exact hne (hF.eq_of_leaf k' k q hq p hp e).1.symm
  · exact hne (key k' k q hq p hp e).symm
  · exact hne (key k k' p hp q hq e.symm)
  · exact hne (eq_of_slotRot_slotSqueeze_eq hq hp
      (hF.injOn_node (hmap k' q hq) (hmap k p hp) e)).1.symm

/-- **The trivial state.**  The surgery along the six solid tori of the trivial state is realised
within a compact part of the charts of the clasper. -/
theorem exists_isSupportedExchange [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]
    (hF : IsYFrame o γ node leaf twist) :
    ∃ (ν : Fin 3 × Bool → ℝ × ℂ → M) (f : M → M) (S : Set M),
      S ⊆ node '' nodeDomain ∪ ⋃ k, leaf k '' leafDomain ∧
      IsFramedTubes o (stateTube node leaf false) ∧
      IsSupportedExchange o (stateTube node leaf false) ν f S := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose ν f S hS hT hE using fun k => (hF.isEdgeFrame k).exists_isSupportedExchange
  have hmem : ∀ k (b : Bool) t (w : ℂ), ‖w‖ ≤ 1 →
      (bif b then leaf k ∘ stdTube else squeezedChart node k ∘ stdTube) (t, w) ∈
        leaf k '' leafDomain ∪ squeezedChart node k '' diskLeafDomain := fun k b t w hw => by
    have h2 := stdTube_mem_leafDomain_of_norm_le_two (w := w) t (by linarith)
    cases b
    · exact Or.inr ⟨_, h2.1.1, rfl⟩
    · exact Or.inl ⟨_, h2.1, rfl⟩
  have hdis := hF.disjoint_slots
  -- the squeezed state
  obtain ⟨ν₁, f₁, hE₁⟩ := exists_isSupportedExchange_family hE fun i j hij b t w hw hS' =>
    disjoint_left.1 (hdis hij) (hS i hS') (hmem j b t w hw.le)
  have hT₀ : IsFramedTubes o fun x : Fin 3 × Bool =>
      bif x.2 then leaf x.1 ∘ stdTube else squeezedChart node x.1 ∘ stdTube := by
    obtain ⟨-, a, b, c⟩ := isFramedTubes_sigma hT hmem hdis
    refine ⟨inferInstance, fun x => a ⟨x.1, x.2⟩, fun x => b ⟨x.1, x.2⟩, fun x x' q hq q' hq' =>
      (c ⟨x.1, x.2⟩ ⟨x'.1, x'.2⟩ q hq q' hq').trans (and_congr_left' ?_)⟩
    exact (Equiv.sigmaEquivProd (Fin 3) Bool).symm.injective.eq_iff
  -- the push to the layers
  obtain ⟨ψ, hψ, hψ0, hψid, hψfix, hψ1⟩ := exists_squeeze twist
  have hfam : Manifold.IsSupportedFamily nodeDomain fun t p => ψ t p :=
    ⟨hψ, fun p => show ψ 0 p = p by rw [hψ0]; rfl, ⟨fun t p => (ψ t).symm p,
      Knot.contDiff_symm_family ψ hψ, fun t p => ⟨(ψ t).symm_apply_apply p,
        (ψ t).apply_symm_apply p⟩⟩, moveBox, isCompact_moveBox, moveBox_subset_nodeDomain,
      fun t p hp => hψid t p hp⟩
  obtain ⟨Φ, hΦ, hΦval⟩ := hfam.exists_isPush (o := o) Manifold3.stdOrientationRealComplex
    isOpen_nodeDomain hF.smooth_node (fun z hz => (hF.preserves_node z hz).2) hF.injOn_node
  have hval : ∀ (x : Fin 3 × Bool) t (w : ℂ), ‖w‖ ≤ 1 → stateTube node leaf false x (t, w) =
      Φ.symm ((bif x.2 then leaf x.1 ∘ stdTube else squeezedChart node x.1 ∘ stdTube) (t, w)) := by
    rintro ⟨k, b⟩ t w hw
    refine Φ.injective (Eq.trans ?_ (Φ.apply_symm_apply _).symm)
    cases b
    · show Φ (node (layeredTube k (t, w))) = node (slotRot k (slotSqueeze 1 (stdTube (t, w))))
      rw [hΦval _ (layeredTube_mem_nodeDomain k t hw).1, hψ1 k t w hw]
    · show Φ (leaf k (stdTube (t, w))) = leaf k (stdTube (t, w))
      by_cases hn : leaf k (stdTube (t, w)) ∈ node '' nodeDomain
      · obtain ⟨z, hz, e⟩ := hn
        obtain ⟨r, hr, rfl, e2⟩ := (hF.meet k z hz _
          (stdTube_mem_leafDomain_of_norm_le_two t (by linarith)).1).1 e
        rw [← e, hΦval _ hz, show r = stdFlip (twist k) (stdTube (t, w)) by
          rw [e2, stdFlip_stdFlip], hψfix 1 k t w hw]
      · exact hΦ.eq_of_notMem hn
  have hor := hΦ.symm.preserves
  have hT₁ : IsFramedTubes o (stateTube node leaf false) :=
    isFramedTubes_congr (isFramedTubes_comp_diffeomorph hT₀ Φ.symm hor) hval
  refine ⟨fun x => Φ.symm ∘ ν₁ x, Φ.symm ∘ f₁ ∘ Φ.symm.symm, Φ.symm '' ⋃ k, S k, ?_, hT₁,
    ⟨IsTubeExchange.congr_tube (hE₁.exchange.conj hE₁.isClosed_cores Φ.symm hor)
      fun x t w hw => hval x t w hw.le, hE₁.isCompact.image Φ.symm.continuous,
      hT₁.isCompact_tubeCores.isClosed, fun p hp => ?_, fun x t w hw => ?_,
      fun x t w hw h0 => hT₁.notMem_tubeCores x t h0 hw.le⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    by_cases hn : y ∈ node '' nodeDomain
    · exact Or.inl ((hΦ.symm.mem_iff y).2 hn)
    · rw [hΦ.symm.eq_of_notMem hn]
      rcases hS k hk with h | ⟨p, hp, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨k, h⟩)
      · exact absurd ⟨_, slotRot_mem_nodeDomain k (slotSqueeze_one_mem_nodeDomain hp), rfl⟩ hn
  · show Φ.symm (f₁ (Φ p)) = p
    rw [hE₁.apply_of_notMem _ fun h => hp ⟨Φ p, h, Φ.symm_apply_apply p⟩, Φ.symm_apply_apply]
  · rw [hval x t w hw.le]
    exact mem_image_of_mem _ (hE₁.tube_mem x t w hw)

end IsYFrame

end SkeinStructure.NullType

end
