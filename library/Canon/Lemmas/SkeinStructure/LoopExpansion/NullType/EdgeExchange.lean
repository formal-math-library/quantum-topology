/-
Surgery on an edge between a leaf and a trivial disk-leaf, realised near the two.
-/
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.ExchangeCompose
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.SurgeryUnique
import Canon.Lemmas.Clasper.TreeWinding

/-!
# A leaf clasped with a trivial disc

An edge joins a leaf, which may be knotted and linked, to a disk-leaf with nothing through it.
The surgery along the two solid tori is realised by a map which moves only a compact part of the
two charts: in the standard edge between two disk-leaves the realisation fixes the middle of one
of them, so it lives in the complement of this middle, where the disk-leaf is a leaf.

## Main definitions

* `SkeinStructure.NullType.IsEdgeFrame`: the charts of a leaf and a disk-leaf joined by an edge.

## Main results

* `SkeinStructure.NullType.IsEdgeFrame.exists_isSupportedExchange`: the exchange.
-/

open Set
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

/-- The charts `lam` of a leaf and `dis` of a disk-leaf of the manifold are joined by an edge with
the twist `b`: each is a smooth embedding which preserves orientation, and they meet exactly in
the box round the band. -/
structure IsEdgeFrame (o : Manifold.Orientation I M) (lam dis : ℝ × ℂ → M) (b : Bool) : Prop where
  /-- The chart of the leaf is smooth. -/
  smooth_leaf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ lam leafDomain
  /-- The chart of the disk-leaf is smooth. -/
  smooth_disc : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ dis diskLeafDomain
  /-- The chart of the leaf goes into the interior and preserves orientation. -/
  preserves_leaf : ∀ p ∈ leafDomain, lam p ∈ I.interior M ∧ stdO.PreservesAt o lam p
  /-- The chart of the disk-leaf goes into the interior and preserves orientation. -/
  preserves_disc : ∀ p ∈ diskLeafDomain, dis p ∈ I.interior M ∧ stdO.PreservesAt o dis p
  /-- The chart of the leaf is injective. -/
  injOn_leaf : InjOn lam leafDomain
  /-- The chart of the disk-leaf is injective. -/
  injOn_disc : InjOn dis diskLeafDomain
  /-- The two charts meet in the box round the band. -/
  meet : ∀ p ∈ diskLeafDomain, ∀ q ∈ leafDomain,
    (dis p = lam q ↔ p ∈ stdOverlap ∧ q = stdFlip b p)

/-- The places of the two ends of the edge: the leaf first. -/
def leafDiscEnds : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool where
  toFun := Sum.elim (fun _ => (0, false)) (Sum.elim (fun _ => (0, true)) fun x => x.1.elim0)
  invFun z := if z.2 then Sum.inr (Sum.inl 0) else Sum.inl 0
  left_inv := by
    rintro (l | d | ⟨v, -⟩)
    · simp [Subsingleton.elim l 0]
    · simp [Subsingleton.elim d 0]
    · exact v.elim0
  right_inv := by
    rintro ⟨e, b⟩
    fin_cases e
    cases b <;> rfl

/-- The chart of the disk-leaf `0` read as a leaf. -/
def asLeaf : Fin 1 ⊕ Fin 1 ⊕ Fin 0 → Fin 0 ⊕ Fin 2 ⊕ Fin 0 :=
  Sum.elim (fun _ => Sum.inr (Sum.inl 0)) (Sum.elim (fun _ => Sum.inr (Sum.inl 1)) Fin.elim0)

/-- The places of the edge between two disk-leaves read as those of a leaf and a disk-leaf. -/
def discPlaces : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 ≃ Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3 where
  toFun := Sum.elim Fin.elim0
    (Sum.elim ![Sum.inl 0, Sum.inr (Sum.inl 0)] fun x => x.1.elim0)
  invFun := Sum.elim (fun _ => Sum.inr (Sum.inl 0))
    (Sum.elim (fun _ => Sum.inr (Sum.inl 1)) fun x => x.1.elim0)
  left_inv := by
    rintro (l | d | ⟨v, -⟩)
    · exact l.elim0
    · fin_cases d <;> rfl
    · exact v.elim0
  right_inv := by
    rintro (l | d | ⟨v, -⟩)
    · simp [Subsingleton.elim l 0]
    · simp [Subsingleton.elim d 0]
    · exact v.elim0

/-- An atlas of two disk-leaves with nothing through them, the first of them read as a leaf. -/
theorem isAtlas_asLeaf {leaf₀ : Fin 0 → Set (ℝ × ℂ)} {diskLeaf₀ : Fin 2 → Set (ℝ × ℂ)}
    {node₀ : Fin 0 → Set (ℝ × ℂ)} {edge₀ : Fin 1 → Set (ℝ × ℂ)} {b : Bool}
    {χ₀ : Fin 0 ⊕ Fin 2 ⊕ Fin 0 → ℝ × ℂ → ℝ × ℂ}
    (h : IsAtlas stdO (∅ : Set (ℝ × ℂ)) leaf₀ diskLeaf₀ node₀ edge₀
      (discPlaces.trans leafDiscEnds) (fun _ => b) χ₀) :
    IsAtlas stdO (∅ : Set (ℝ × ℂ)) (fun _ : Fin 1 => χ₀ (Sum.inr (Sum.inl 0)) '' stdAnnulus)
      (fun _ : Fin 1 => χ₀ (Sum.inr (Sum.inl 1)) '' stdDisc) (fun v : Fin 0 => v.elim0)
      edge₀ leafDiscEnds (fun _ => b) (fun c => χ₀ (asLeaf c)) := by
  obtain ⟨hs, ho, -, -, -, he, hm, -, -, -⟩ := h
  have hsub : ∀ c : Fin 1 ⊕ Fin 1 ⊕ Fin 0, chartDomain c ⊆ chartDomain (asLeaf c) := by
    rintro (l | d | v)
    · exact fun p hp => hp.1
    · exact subset_rfl
    · exact v.elim0
  have hcon : ∀ x, asLeaf (endConstituent x) = endConstituent (discPlaces.symm x) := by
    rintro (l | d | ⟨v, -⟩)
    · rfl
    · rfl
    · exact v.elim0
  have hslot : ∀ x : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3,
      endSlot (discPlaces.symm x) = endSlot x := by
    rintro (l | d | ⟨v, -⟩)
    · rfl
    · rfl
    · exact v.elim0
  have hinj : Function.Injective asLeaf := by
    rintro (l | d | v) (l' | d' | v') e <;> simp [asLeaf] at e ⊢
    all_goals first | exact Subsingleton.elim _ _ | exact v.elim0 | exact v'.elim0
  refine ⟨fun c => (hs _).mono (hsub c), fun c p hp => ho _ p (hsub c hp), fun l => rfl,
    fun d => rfl, fun v => v.elim0, fun x => ?_, fun c c' p p' hp hp' => ?_, fun l p _ => id,
    fun v => v.elim0, fun d => ⟨∅, by simp, fun p _ => by simp⟩⟩
  · have := he (discPlaces.symm x)
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, ← hcon, hslot] at this
    exact this
  · rw [hm _ _ p p' (hsub c hp) (hsub c' hp'), hinj.eq_iff]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨x, y, hxy, hxy', hx, hy, q, hq, e, e'⟩
      refine ⟨discPlaces x, discPlaces y, discPlaces.injective.ne hxy, hxy',
        hinj ?_, hinj ?_, q, hq, ?_, ?_⟩
      · rw [hcon, Equiv.symm_apply_apply, hx]
      · rw [hcon, Equiv.symm_apply_apply, hy]
      · rw [← hslot, Equiv.symm_apply_apply, e]
      · rw [← hslot, Equiv.symm_apply_apply, e']
    · rintro ⟨x, y, hxy, hxy', hx, hy, q, hq, e, e'⟩
      refine ⟨discPlaces.symm x, discPlaces.symm y, discPlaces.symm.injective.ne hxy, ?_,
        by rw [← hcon, hx], by rw [← hcon, hy], q, hq, ?_, ?_⟩
      · simpa using hxy'
      · rw [hslot, e]
      · rw [hslot, e']

namespace IsEdgeFrame

variable {lam dis : ℝ × ℂ → M} {b : Bool}

/-- The two charts form an atlas. -/
theorem isAtlas (h : IsEdgeFrame o lam dis b) :
    IsAtlas o (∅ : Set M) (fun _ : Fin 1 => lam '' stdAnnulus)
      (fun _ : Fin 1 => dis '' stdDisc) (fun v : Fin 0 => v.elim0)
      (fun _ : Fin 1 => dis '' stdBand) leafDiscEnds (fun _ => b)
      (Sum.elim (fun _ => lam) (Sum.elim (fun _ => dis) Fin.elim0)) := by
  have hband : stdBand ⊆ stdOverlap := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨by rw [h1]; norm_num, by linarith, by linarith, by linarith⟩
  have hflip : ∀ p ∈ stdBand, stdFlip b p ∈ stdBand := fun p => stdFlip_mem_stdBand b
  have hleaf : ∀ p ∈ stdOverlap, p ∈ leafDomain := fun p hp =>
    ⟨Or.inr (stdOverlap_subset_stdStrip hp),
      lt_of_lt_of_le (by linarith [hp.2.1]) (Complex.re_le_norm p.2)⟩
  have hdisc : ∀ p ∈ stdOverlap, p ∈ diskLeafDomain := fun p hp => (hleaf p hp).1
  refine ⟨?_, ?_, fun l => rfl, fun d => rfl, fun v => v.elim0, ?_, ?_, fun l p _ => id,
    fun v => v.elim0, fun d => ⟨∅, by simp, fun p _ => by simp⟩⟩
  · rintro (l | d | v)
    exacts [h.smooth_leaf, h.smooth_disc, v.elim0]
  · rintro (l | d | v) p hp
    exacts [h.preserves_leaf p hp, h.preserves_disc p hp, v.elim0]
  · rintro (l | d | ⟨v, -⟩)
    · show dis '' stdBand = lam '' (slotRot 0 '' stdBand)
      rw [show slotRot 0 = id from funext slotRot_zero, image_id]
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨stdFlip b p, hflip p hp, ((h.meet p (hdisc p (hband hp)) _
          (hleaf _ (stdOverlap_stdFlip_mem b (hband hp)))).2 ⟨hband hp, rfl⟩).symm⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨stdFlip b q, hflip q hq, (h.meet _ (hdisc _ (hband (hflip q hq))) q
          (hleaf q (hband hq))).2 ⟨hband (hflip q hq), (stdFlip_stdFlip b q).symm⟩⟩
    · show dis '' stdBand = dis '' (slotRot 0 '' stdBand)
      rw [show slotRot 0 = id from funext slotRot_zero, image_id]
    · exact v.elim0
  · have hends : ∀ x y : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3, (leafDiscEnds x).1 = (leafDiscEnds y).1 :=
      fun x y => Subsingleton.elim _ _
    rintro (l | d | v) (l' | d' | v') p p' hp hp'
    any_goals (rename Fin 0 => e; exact e.elim0)
    · obtain rfl := Subsingleton.elim l l'
      refine ⟨fun e => Or.inl ⟨rfl, h.injOn_leaf hp hp' e⟩, ?_⟩
      rintro (⟨-, rfl⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
      · rfl
      · rw [endConstituent_eq_inl_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy
    · refine ⟨fun e => Or.inr ⟨Sum.inl 0, Sum.inr (Sum.inl 0), by simp, hends _ _,
        by simp [endConstituent, Subsingleton.elim l 0],
        by simp [endConstituent, Subsingleton.elim d' 0], ?_⟩, ?_⟩
      · obtain ⟨h1, h2⟩ := (h.meet p' hp' p hp).1 e.symm
        refine ⟨stdFlip b p', stdOverlap_stdFlip_mem b h1, ?_, ?_⟩
        · rw [h2]; exact (slotRot_zero _).symm
        · show p' = slotRot 0 (stdFlip b (stdFlip b p'))
          rw [stdFlip_stdFlip, slotRot_zero]
      · rintro (⟨e, -⟩ | ⟨x, y, -, -, hx, hy, q, hq, e, e'⟩)
        · exact absurd e (by simp)
        · obtain rfl : x = Sum.inl l := endConstituent_eq_inl_iff.1 hx
          obtain rfl : y = Sum.inr (Sum.inl d') := by
            rcases y with l'' | d'' | ⟨v, -⟩
            · simp [endConstituent] at hy
            · simpa [endConstituent] using hy
            · exact v.elim0
          simp only [endSlot, Sum.elim_inl, Sum.elim_inr, slotRot_zero] at e e'
          subst e e'
          exact ((h.meet _ hp' _ hp).2
            ⟨stdOverlap_stdFlip_mem b hq, (stdFlip_stdFlip b _).symm⟩).symm
    · refine ⟨fun e => Or.inr ⟨Sum.inr (Sum.inl 0), Sum.inl 0, by simp, hends _ _,
        by simp [endConstituent, Subsingleton.elim d 0],
        by simp [endConstituent, Subsingleton.elim l' 0], ?_⟩, ?_⟩
      · obtain ⟨h1, h2⟩ := (h.meet p hp p' hp').1 e
        refine ⟨p, h1, (slotRot_zero p).symm, ?_⟩
        show p' = slotRot 0 (stdFlip b p)
        rw [slotRot_zero, h2]
      · rintro (⟨e, -⟩ | ⟨x, y, -, -, hx, hy, q, hq, e, e'⟩)
        · exact absurd e (by simp)
        · obtain rfl : y = Sum.inl l' := endConstituent_eq_inl_iff.1 hy
          obtain rfl : x = Sum.inr (Sum.inl d) := by
            rcases x with l'' | d'' | ⟨v, -⟩
            · simp [endConstituent] at hx
            · simpa [endConstituent] using hx
            · exact v.elim0
          simp only [endSlot, Sum.elim_inl, Sum.elim_inr, slotRot_zero] at e e'
          subst e e'
          exact (h.meet _ hp _ hp').2 ⟨hq, rfl⟩
    · obtain rfl := Subsingleton.elim d d'
      refine ⟨fun e => Or.inl ⟨rfl, h.injOn_disc hp hp' e⟩, ?_⟩
      rintro (⟨-, rfl⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
      · rfl
      · exfalso
        rcases x with l | a | ⟨v, -⟩
        · simp [endConstituent] at hx
        · rcases y with l | a' | ⟨v, -⟩
          · simp [endConstituent] at hy
          · exact hxy (by rw [Subsingleton.elim a a'])
          · exact v.elim0
        · exact v.elim0

/-- **The exchange.** The surgery along the solid tori of the disk-leaf (`false`) and of the leaf
(`true`) is realised within a compact part of the two charts, and the solid tori are framed solid
tori. -/
theorem exists_isSupportedExchange [CompleteSpace E] [T2Space M] (h : IsEdgeFrame o lam dis b) :
    ∃ (ν : Bool → ℝ × ℂ → M) (f : M → M) (S : Set M),
      S ⊆ lam '' leafDomain ∪ dis '' diskLeafDomain ∧
      IsFramedTubes o (fun z : Bool => bif z then lam ∘ stdTube else dis ∘ stdTube) ∧
      IsSupportedExchange o (fun z : Bool => bif z then lam ∘ stdTube else dis ∘ stdTube)
        ν f S := by
  obtain ⟨leaf₀, diskLeaf₀, node₀, edge₀, χ₀, κ₀, ν₀, f₀, K, hA₀, hκ₀, hex, hK, hKN, hfK, h0⟩ :=
    exists_isAtlas_isTubeExchange_edge b (discPlaces.trans leafDiscEnds)
  -- the model realisation away from the middle of the first disk-leaf
  set O : Set (ℝ × ℂ) :=
    χ₀ (Sum.inr (Sum.inl 0)) '' (diskLeafDomain ∩ {p | ‖p.2‖ < 9 / 20}) with hO
  have hdom : ∀ d : Fin 2,
      chartDomain (Sum.inr (Sum.inl d) : Fin 0 ⊕ Fin 2 ⊕ Fin 0) = diskLeafDomain := fun d => rfl
  have hOo : IsOpen O := hA₀.isOpen_image (Sum.inr (Sum.inl 0))
    ((isOpen_chartDomain (Sum.inr (Sum.inl 0) : Fin 0 ⊕ Fin 2 ⊕ Fin 0)).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)) inter_subset_left
  have hfK' : ∀ p, p ∉ K \ O → f₀ p = p := fun p hp => by
    by_cases hpK : p ∈ K
    · obtain ⟨q, hq, rfl⟩ : p ∈ O := not_not.1 fun h' => hp ⟨hpK, h'⟩
      exact h0 q (lt_trans hq.2 (by norm_num))
    · exact hfK p hpK
  have hKN' : K \ O ⊆ ⋃ c : Fin 1 ⊕ Fin 1 ⊕ Fin 0, χ₀ (asLeaf c) '' chartDomain c := by
    rintro p ⟨hp, hpO⟩
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 (hKN hp)
    rcases c with l | d | v
    · exact l.elim0
    · fin_cases d
      · refine mem_iUnion.2 ⟨Sum.inl 0, q, ⟨hq, ?_⟩, rfl⟩
        by_contra hn
        exact hpO ⟨q, ⟨hq, by simp only [mem_ofPred_eq]; linarith⟩, rfl⟩
      · exact mem_iUnion.2 ⟨Sum.inr (Sum.inl 0), q, hq, rfl⟩
    · exact v.elim0
  have hκ₁ : ∀ x t w, ‖w‖ ≤ 1 → κ₀ (leafDiscEnds x) (t, w) =
      χ₀ (asLeaf (endConstituent x)) (slotRot (endSlot x) (stdTube (t, w))) := by
    intro x t w hw
    have := hκ₀ (discPlaces.symm x) t w hw
    rw [Equiv.trans_apply, Equiv.apply_symm_apply] at this
    rcases x with l | d | ⟨v, -⟩
    · exact this
    · exact this
    · exact v.elim0
  let χ : Fin 1 ⊕ Fin 1 ⊕ Fin 0 → ℝ × ℂ → M :=
    Sum.elim (fun _ => lam) (Sum.elim (fun _ => dis) Fin.elim0)
  let κ : Fin 1 × Bool → ℝ × ℂ → M := fun z =>
    χ (endConstituent (leafDiscEnds.symm z)) ∘ slotRot (endSlot (leafDiscEnds.symm z)) ∘ stdTube
  have hκ : ∀ x t w, ‖w‖ ≤ 1 → κ (leafDiscEnds x) (t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := fun x t w _ => by
    simp [κ]
  obtain ⟨f, ν, ⟨K', hK', hK'N, hfK''⟩, hexM, -⟩ :=
    (isAtlas_asLeaf hA₀).exists_isTubeExchange_of_isAtlas
    h.isAtlas (Sum.inl 0) hκ₁ hex (hK.diff hOo) hKN' hfK' hκ
  let G : GraphClasper o (∅ : Set M) :=
    { numLeaves := 1, numDiskLeaves := 1, numNodes := 0, numEdges := 1
      leaf := _, diskLeaf := _, node := _, edge := _
      exists_atlas' := ⟨_, _, _, h.isAtlas⟩ }
  have hG : G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) κ := ⟨_, _, _, h.isAtlas, rfl, hκ⟩
  let σ : Bool ≃ Fin 1 × Bool :=
    { toFun := fun z => (0, !z), invFun := fun x => !x.2, left_inv := fun z => Bool.not_not z,
      right_inv := fun x => Prod.ext (Subsingleton.elim _ _) (Bool.not_not x.2) }
  have hσ : (fun z : Bool => κ (σ z)) =
      fun z : Bool => bif z then lam ∘ stdTube else dis ∘ stdTube := by
    funext z
    cases z <;> · show _ ∘ slotRot 0 ∘ stdTube = _
                  rw [show slotRot 0 = id from funext slotRot_zero]
                  rfl
  set S : Set M := K' ∪ ⋃ z, κ z '' (Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hmemS : ∀ z t (w : ℂ), ‖w‖ ≤ 1 → κ z (t, w) ∈ S := by
    intro z t w hw
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (-Real.pi)
    rw [zsmul_eq_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hm
    refine Or.inr (mem_iUnion.2 ⟨z, (t + m * (2 * Real.pi), w),
      ⟨⟨hm.1, hm.2.le⟩, mem_closedBall_zero_iff.2 hw⟩, ?_⟩)
    exact congrArg (fun q => χ (endConstituent (leafDiscEnds.symm z))
      (slotRot (endSlot (leafDiscEnds.symm z)) q))
      ((show Function.Periodic (fun τ : ℝ => stdTube (τ, w)) (2 * Real.pi) from
        fun τ => stdTube_add_two_pi τ w).int_mul m t)
  have hSE : IsSupportedExchange o κ ν f S :=
    { exchange := hexM
      isCompact := hK'.union (isCompact_iUnion fun z =>
        (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
          ((hG.isFramedTubes.2.1 z).continuousOn.mono fun q hq => ⟨mem_univ _, hq.2⟩))
      isClosed_cores := hG.isCompact_tubeCores.isClosed
      apply_of_notMem := fun p hp => hfK'' p fun hpK => hp (Or.inl hpK)
      tube_mem := fun z t w hw => hmemS z t w hw.le
      tube_notMem_cores := fun z t w hw h0 => hG.apply_notMem_tubeCores z t h0 hw.le }
  have hSN : S ⊆ lam '' leafDomain ∪ dis '' diskLeafDomain := by
    have hN : ∀ y ∈ ⋃ c, χ c '' chartDomain c, y ∈ lam '' leafDomain ∪ dis '' diskLeafDomain := by
      intro y hy
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
      rcases c with l | d | v
      exacts [Or.inl ⟨q, hq, rfl⟩, Or.inr ⟨q, hq, rfl⟩, v.elim0]
    rintro y (hy | hy)
    · exact hN y (hK'N hy)
    · obtain ⟨z, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      exact hN _ (hG.apply_mem z t (mem_closedBall_zero_iff.1 hw))
  refine ⟨fun z => ν (σ z), f, S, hSN, ?_, ?_⟩
  · rw [← hσ]
    obtain ⟨-, h1, h2, h3⟩ := hG.isFramedTubes
    exact ⟨inferInstance, fun z => h1 _, fun z => h2 _, fun z z' q hq q' hq' =>
      (h3 _ _ q hq q' hq').trans (and_congr_left' σ.injective.eq_iff)⟩
  · rw [← hσ]
    exact hSE.reindex σ

end IsEdgeFrame

end SkeinStructure.NullType

end
