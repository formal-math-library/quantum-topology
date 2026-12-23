/-
Null surgery results along given systems of solid tori.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Clasper.SurgeryPush
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Topology.Separation.Hausdorff
import Canon.Lemmas.SkeinStructure.Interface.NullClasper

/-!
# Systems of solid tori for a family of claspers off a knot

Disjoint graph claspers in the complement of a knot of the 3-sphere have systems of solid tori in
disjoint neighbourhoods off the knot, and every result of simultaneous surgery on some of them is
obtained along these systems: the systems of a result are carried to them by pushes with disjoint
supports off the knot.

## Main statements

* `SkeinStructure.NullType.exists_systems`: the systems.
* `SkeinStructure.NullType.exists_isFramedSurgery_systems`: the results along given systems.
-/

open Set Function
open scoped Manifold ContDiff
open Metric (sphere)
open Clasper (GraphClasper IsFramedTubes IsTubeRegluing IsTubeExchange IsFramedSurgery turn)

noncomputable section

namespace SkeinStructure.NullType

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A diffeomorphism, a renumbering and changes of direction carry a regluing along one family of
solid tori to one along another. -/
theorem exists_isTubeRegluing_transfer {ι ι' : Type*}
    {κ ν : ι → ℝ × ℂ → M} {κ' : ι' → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeRegluing o κ o f ν) (hC : IsClosed (GraphClasper.tubeCores κ))
    (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) (e : ι' ≃ ι) (s : ι' → Bool)
    (hκ : ∀ x t (w : ℂ), ‖w‖ < 1 → κ' x (t, w) = Φ (κ (e x) (turn (s x) (t, w)))) :
    ∃ ν', IsTubeRegluing o κ' o (Φ ∘ f ∘ Φ.symm) ν' :=
  ⟨_, (((IsTubeExchange.reindex e (h.conj hC Φ hor)).turn s).congr_tube hκ :)⟩

/-- Systems of solid tori in disjoint neighbourhoods are framed solid tori together. -/
theorem isFramedTubes_sigma {ι : Type*} [Finite ι] {β : ι → Type*} [∀ i, Finite (β i)]
    {U : ι → Set M} {κ : ∀ i, β i → ℝ × ℂ → M} (hκ : ∀ i, IsFramedTubes o (κ i))
    (hmem : ∀ i z t (w : ℂ), ‖w‖ ≤ 1 → κ i z (t, w) ∈ U i)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    IsFramedTubes o fun x : Σ i, β i => κ x.1 x.2 := by
  refine ⟨inferInstance, fun x => (hκ x.1).2.1 x.2, fun x => (hκ x.1).2.2.1 x.2, ?_⟩
  rintro ⟨i, z⟩ ⟨i', z'⟩ q hq q' hq'
  by_cases hi : i = i'
  · subst hi
    rw [(hκ i).2.2.2 z z' q hq q' hq']
    simp
  · refine iff_of_false (fun heq => ?_) fun h => hi (congrArg Sigma.fst h.1)
    have hq₂ := hmem i' z' q'.1 q'.2 (mem_closedBall_zero_iff.1 hq'.2)
    exact disjoint_left.1 (hd hi) (hmem i z q.1 q.2 (mem_closedBall_zero_iff.1 hq.2))
      ((show κ i z q = κ i' z' q' from heq) ▸ hq₂)

/-- A push carries every link to an isotopic link. -/
theorem isotopicB_mapDiffeo_of_isPush [IsManifold I ∞ M] [T2Space M] {U : Set M}
    {Φ : M ≃ₘ⟮I, I⟯ M} (hΦ : Manifold.IsPush o U Φ) {n : ℕ} (L : Knot.Link I M n) :
    L.IsotopicB (L.mapDiffeo Φ) := by
  obtain ⟨ψ, h1, -, -, h4, h5, -⟩ := hΦ
  refine ⟨fun u => L.mapDiffeo (ψ u), fun i => ?_, ?_, ?_⟩
  · exact h1.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))
  · exact Knot.Link.ext fun i t => h4 _
  · exact Knot.Link.ext fun i t => h5 _

/-- Disjoint compact sets in an open set of a Hausdorff space lie in disjoint open sets inside
it. -/
theorem exists_disjoint_opens {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*}
    [Finite ι] {C : ι → Set X} (hC : ∀ i, IsCompact (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) {V : Set X} (hV : IsOpen V)
    (hCV : ∀ i, C i ⊆ V) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i) ∧ C i ⊆ O i ∧ O i ⊆ V) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  have := Fintype.ofFinite ι
  choose A B hA hB hCA hCB hAB using fun i j : ι =>
    fun hij : i ≠ j => SeparatedNhds.of_isCompact_isCompact (hC i) (hC j) (hd hij)
  refine ⟨fun i => V ∩ ⋂ (j : ι) (h : i ≠ j), A i j h ∩ B j i (Ne.symm h), fun i =>
    ⟨hV.inter (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h =>
      (hA i j h).inter (hB j i (Ne.symm h))),
      subset_inter (hCV i) (subset_iInter₂ fun j h =>
        subset_inter (hCA i j h) (hCB j i (Ne.symm h))),
      inter_subset_left⟩, fun i j hij => ?_⟩
  exact (hAB i j hij).mono
    (inter_subset_right.trans ((iInter₂_subset j hij).trans inter_subset_left))
    (inter_subset_right.trans ((iInter₂_subset i (Ne.symm hij)).trans inter_subset_right))

end General

/-- The standard disc is compact. -/
private theorem isCompact_stdDisc : IsCompact Clasper.stdDisc := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 3)).subset ?_)
  · have h : Clasper.stdDisc = {p : ℝ × ℂ | p.1 = 0} ∩ ({p : ℝ × ℂ | ‖p.2‖ ≤ 29 / 10} ∩
        ⋂ k : Fin 3, {p : ℝ × ℂ | (starRingEnd ℂ (Clasper.slotDir k) * p.2).re ≤ 2}) := by
      ext p
      simp only [Clasper.stdDisc, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [h]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_iInter fun k => ?_))
    · exact isClosed_eq continuous_fst continuous_const
    · exact isClosed_le continuous_snd.norm continuous_const
    · exact isClosed_le (Complex.continuous_re.comp (continuous_const.mul continuous_snd))
        continuous_const
  · intro p hp
    have h1 : p.1 = 0 := hp.1
    have h2 : ‖p.2‖ ≤ 29 / 10 := hp.2.1
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by rw [h1]; simp) (by linarith)

/-- The standard annulus is compact. -/
private theorem isCompact_stdAnnulus : IsCompact Clasper.stdAnnulus := by
  show IsCompact (Clasper.stdDisc ∩ {p : ℝ × ℂ | 1 / 2 ≤ ‖p.2‖})
  refine isCompact_stdDisc.inter_right ?_
  exact isClosed_le continuous_const continuous_snd.norm

/-- The standard band is compact. -/
private theorem isCompact_stdBand : IsCompact Clasper.stdBand := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 6)).subset ?_)
  · have h : Clasper.stdBand = {p : ℝ × ℂ | p.1 = 0} ∩ ({p : ℝ × ℂ | 2 ≤ p.2.re} ∩
        ({p : ℝ × ℂ | p.2.re ≤ 16 / 5} ∩ {p : ℝ × ℂ | |p.2.im| ≤ 21 / 10})) := rfl
    rw [h]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_eq continuous_fst continuous_const
    · exact isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)
    · exact isClosed_le (Complex.continuous_re.comp continuous_snd) continuous_const
    · exact isClosed_le (Complex.continuous_im.comp continuous_snd).abs continuous_const
  · intro p hp
    have h1 : p.1 = 0 := hp.1
    have h2 : 2 ≤ p.2.re := hp.2.1
    have h3 : p.2.re ≤ 16 / 5 := hp.2.2.1
    have h4 : |p.2.im| ≤ 21 / 10 := hp.2.2.2
    have h5 := Complex.norm_le_abs_re_add_abs_im p.2
    rw [abs_of_nonneg (by linarith : 0 ≤ p.2.re)] at h5
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by rw [h1]; simp) (by linarith)

/-- The standard disc lies in the chart domain of a disk-leaf. -/
private theorem stdDisc_subset_diskLeafDomain : Clasper.stdDisc ⊆ Clasper.diskLeafDomain := by
  intro p hp
  have h1 : p.1 = 0 := hp.1
  have h2 : ‖p.2‖ ≤ 29 / 10 := hp.2.1
  have a : |p.1| < 1 := by rw [h1]; simp
  have b : ‖p.2‖ < 3 := by linarith
  exact Or.inl ⟨a, b⟩

/-- The standard disc lies in the chart domain of a node. -/
private theorem stdDisc_subset_nodeDomain : Clasper.stdDisc ⊆ Clasper.nodeDomain := by
  intro p hp
  have h1 : p.1 = 0 := hp.1
  have h2 : ‖p.2‖ ≤ 29 / 10 := hp.2.1
  have a : |p.1| < 1 := by rw [h1]; simp
  have b : ‖p.2‖ < 3 := by linarith
  exact Or.inl ⟨a, b⟩

/-- The rotation to the slot `0` is the identity. -/
private theorem slotRot_zero (q : ℝ × ℂ) : Clasper.slotRot 0 q = q := by
  simp [Clasper.slotRot, Clasper.slotDir]

/-- The standard band lies in the chart domain of a disk-leaf. -/
private theorem stdBand_subset_diskLeafDomain : Clasper.stdBand ⊆ Clasper.diskLeafDomain := by
  intro q hq
  have h1 : |q.1| = 0 := by rw [show q.1 = 0 from hq.1, abs_zero]
  have h2 : 2 ≤ q.2.re := hq.2.1
  have h3 : q.2.re ≤ 16 / 5 := hq.2.2.1
  have h4 : |q.2.im| ≤ 21 / 10 := hq.2.2.2
  refine Or.inr ?_
  skip
  repeat' refine And.intro ?_ ?_
  all_goals try linarith

/-- The rotated standard bands lie in the chart domain of a node. -/
private theorem slotRot_mem_nodeDomain (s : Fin 3) {q : ℝ × ℂ} (hq : q ∈ Clasper.stdBand) :
    Clasper.slotRot s q ∈ Clasper.nodeDomain := by
  have h1 : |q.1| = 0 := by rw [show q.1 = 0 from hq.1, abs_zero]
  have h2 : 2 ≤ q.2.re := hq.2.1
  have h3 : q.2.re ≤ 16 / 5 := hq.2.2.1
  have h4 : |q.2.im| ≤ 21 / 10 := hq.2.2.2
  refine Or.inr (mem_iUnion.2 ⟨s, q, ?_, rfl⟩)
  repeat' refine And.intro ?_ ?_
  all_goals try linarith

variable {m : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : Fin m → GraphClasper (Manifold.sphereOrientation 3) K.carrier}

/-- A graph clasper is compact. -/
private theorem isCompact_clasper
    (g : GraphClasper (Manifold.sphereOrientation 3) K.carrier) : IsCompact g.carrier := by
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, ends, twist, χ, hA⟩ := g
  unfold Clasper.IsAtlas at hA
  simp only [GraphClasper.carrier]
  have hrot : ∀ s, Continuous (Clasper.slotRot s) := by
    intro s
    unfold Clasper.slotRot
    fun_prop
  have hs1 : ∀ l : Fin nl, Clasper.stdAnnulus ⊆
      Clasper.chartDomain (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn) := by
    intro l p hp
    have h2 : 1 / 2 ≤ ‖p.2‖ := hp.2
    have h3 : 2 / 5 < ‖p.2‖ := by linarith
    exact ⟨stdDisc_subset_diskLeafDomain hp.1, h3⟩
  have hs4 : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      Clasper.slotRot (Clasper.endSlot x) '' Clasper.stdBand ⊆
        Clasper.chartDomain (Clasper.endConstituent x) := by
    rintro x _ ⟨q, hq, rfl⟩
    rcases x with l | d | ⟨v, s⟩
    · show Clasper.slotRot 0 q ∈ Clasper.leafDomain
      rw [slotRot_zero]
      have h2 : 2 ≤ q.2.re := hq.2.1
      have h3 : 2 / 5 < ‖q.2‖ := by
        linarith [le_abs_self q.2.re, Complex.abs_re_le_norm q.2]
      exact ⟨stdBand_subset_diskLeafDomain hq, h3⟩
    · show Clasper.slotRot 0 q ∈ Clasper.diskLeafDomain
      rw [slotRot_zero]
      exact stdBand_subset_diskLeafDomain hq
    · exact slotRot_mem_nodeDomain s hq
  have key : ∀ (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (S : Set (ℝ × ℂ)), IsCompact S →
      S ⊆ Clasper.chartDomain c → IsCompact (χ c '' S) := fun c S hS h =>
    hS.image_of_continuousOn ((hA.1 c).continuousOn.mono h)
  refine (((isCompact_iUnion fun l => ?_).union (isCompact_iUnion fun d => ?_)).union
    (isCompact_iUnion fun v => ?_)).union (isCompact_iUnion fun e => ?_)
  · rw [hA.2.2.1 l]
    exact key _ _ isCompact_stdAnnulus (hs1 l)
  · rw [hA.2.2.2.1 d]
    exact key _ _ isCompact_stdDisc stdDisc_subset_diskLeafDomain
  · rw [hA.2.2.2.2.1 v]
    exact key _ _ isCompact_stdDisc stdDisc_subset_nodeDomain
  · have he := hA.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at he
    rw [show edge e = _ from he]
    exact key _ _ (isCompact_stdBand.image (hrot _)) (hs4 _)

/-- **Systems of solid tori for disjoint claspers off a knot.** -/
theorem exists_systems (hdisk : ∀ i, (G i).numDiskLeaves = 0)
    (hd : Pairwise fun i i' => Disjoint (G i).carrier (G i').carrier) :
    ∃ (U : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (κ : (i : Fin m) → Fin (G i).numEdges × Bool → ℝ × ℂ →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i, (G i).IsSurgeryTube (U i) (κ i)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
        ∀ i t, K 0 t ∉ U i := by
  have hcarrier : ∀ i, Disjoint (G i).carrier K.carrier := fun i => by
    refine disjoint_left.2 fun y hy hyK => ?_
    obtain ⟨U', κ', h', -⟩ := (G i).exists_isSurgeryTube_tube
    have hyU := h'.carrier_subset_tube hy
    obtain ⟨ends, twist, χ, hA, rfl, -⟩ := h'
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hyU
    rcases c with l | d | v
    · exact hA.2.2.2.2.2.2.2.1 l p hp hyK
    · exact (Fin.cast (hdisk i) d).elim0
    · exact hA.2.2.2.2.2.2.2.2.1 v p hp hyK
  obtain ⟨O, hO, hOd⟩ := exists_disjoint_opens (fun i => isCompact_clasper (G i)) hd
    K.isClosed_carrier.isOpen_compl fun i => (hcarrier i).subset_compl_right
  choose U₀ κ₀ h₀ _ using fun i => (G i).exists_isSurgeryTube_tube
  choose U κ hκ hU using fun i =>
    (h₀ i).exists_isSurgeryTube_subset (hO i).1 (hO i).2.1
  exact ⟨U, κ, hκ, fun i j hij => (hOd hij).mono ((hU i).trans inter_subset_left)
    ((hU j).trans inter_subset_left),
    fun i t ht => (hO i).2.2 ((hU i) ht).1 (mem_iUnion.2 ⟨0, t, rfl⟩)⟩

/-- **A result of simultaneous null surgery along given systems.** -/
theorem exists_isFramedSurgery_systems
    {U : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {κ : (i : Fin m) → Fin (G i).numEdges × Bool → ℝ × ℂ →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i)) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hK : ∀ i t, K 0 t ∉ U i) {I : Finset (Fin m)}
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Clasper.IsNullSurgeryResult K G I
      (Manifold.sphereOrientation 3) K') :
    ∃ (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν : (Σ i : I, Fin (G i).numEdges × Bool) → ℝ × ℂ →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsFramedSurgery (Manifold.sphereOrientation 3)
          (fun x : Σ i : I, Fin (G i).numEdges × Bool => κ x.1 x.2)
          (Manifold.sphereOrientation 3) f ν ∧
        (∀ t, K₁ 0 t = f (K 0 t)) ∧ K₁.IsotopicB K' := by
  obtain ⟨U₀, κ₀, f₀, ν₀, K₁, hκ₀, hU₀, hS, hK₁, hiso⟩ := exists_of_isNullSurgeryResult h
  have hd₀ : Pairwise fun i j : I => Disjoint (U₀ i) (U₀ j) := fun i j hij =>
    hU₀ i.2 j.2 (fun e => hij (Subtype.ext e))
  have hd : Pairwise fun i j : I => Disjoint (U i) (U j) := fun i j hij =>
    hU (fun e => hij (Subtype.ext e))
  choose V μ hμ hV using fun i : I => (hκ i).exists_isSurgeryTube_subset (O := U₀ i)
    (hκ₀ i i.2).1.isOpen (hκ₀ i i.2).1.carrier_subset_tube
  choose Φ e s hΦ hval using fun i : I => (hκ₀ i i.2).1.exists_push (hμ i)
  choose Φ' e' s' hΦ' hval' using fun i : I => (hκ i).exists_push (hμ i)
  obtain ⟨Ψ, hΨ, hΨU, hΨid⟩ := Manifold.exists_isPush_pieces (S := fun i : I => U₀ i)
    (fun i => (hΦ i).mono (union_subset subset_rfl ((hV i).trans inter_subset_left))) hd₀
  obtain ⟨Ψ', hΨ', hΨU', hΨid'⟩ := Manifold.exists_isPush_pieces (S := fun i : I => U i)
    (fun i => (hΦ' i).mono (union_subset subset_rfl ((hV i).trans inter_subset_right))) hd
  -- to the common systems
  obtain ⟨ν₁, h1⟩ := exists_isTubeRegluing_transfer
    (κ' := fun x : Σ i : I, Fin (G i).numEdges × Bool => μ x.1 x.2) hS.2
    hS.1.isCompact_tubeCores.isClosed Ψ hΨ.preserves
    (Equiv.sigmaCongrRight fun i => (e i).symm) (fun x => s x.1 ((e x.1).symm x.2))
    (by
      rintro ⟨i, z⟩ t w hw
      show μ i z (t, w) = Ψ (κ₀ i ((e i).symm z) (turn (s i ((e i).symm z)) (t, w)))
      have hw' : ‖(turn (s i ((e i).symm z)) (t, w)).2‖ ≤ 1 := by
        rw [Clasper.norm_turn_snd]; exact hw.le
      rw [hΨU i _ ((hκ₀ i i.2).1.apply_mem _ _ hw'), hval i _ _ _ hw', Prod.mk.eta,
        Clasper.turn_turn, Equiv.apply_symm_apply])
  -- and from there to the given ones
  have hμF : IsFramedTubes (Manifold.sphereOrientation 3)
      fun x : Σ i : I, Fin (G i).numEdges × Bool => μ x.1 x.2 :=
    isFramedTubes_sigma (fun i => (hμ i).isFramedTubes)
      (fun i z t w hw => (hV i) ((hμ i).apply_mem z t hw))
      (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
  obtain ⟨ν₂, h2⟩ := exists_isTubeRegluing_transfer
    (κ' := fun x : Σ i : I, Fin (G i).numEdges × Bool => κ x.1 x.2) h1
    hμF.isCompact_tubeCores.isClosed Ψ'.symm hΨ'.symm.preserves
    (Equiv.sigmaCongrRight e') (fun x => s' x.1 x.2)
    (by
      rintro ⟨i, z⟩ t w hw
      refine Ψ'.injective ?_
      show Ψ' (κ i z (t, w)) = Ψ' (Ψ'.symm (μ i (e' i z) (turn (s' i z) (t, w))))
      rw [Ψ'.apply_symm_apply, hΨU' i _ ((hκ i).apply_mem z t hw.le), hval' i z t w hw.le])
  have hfix : ∀ t, Ψ (K 0 t) = K 0 t ∧ Ψ' (K 0 t) = K 0 t := fun t =>
    ⟨hΨid _ fun i => (hκ₀ i i.2).2 t, hΨid' _ fun i => hK i t⟩
  refine ⟨_, ν₂, K₁.mapDiffeo (Ψ.trans Ψ'.symm),
    ⟨isFramedTubes_sigma (κ := fun i : I => κ i) (fun i => (hκ i).isFramedTubes)
      (fun i z t w hw => (hκ i).apply_mem z t hw) hd, h2⟩, fun t => ?_, ?_⟩
  · show Ψ'.symm (Ψ (K₁ 0 t)) = Ψ'.symm (Ψ (f₀ (Ψ.symm (Ψ'.symm.symm (K 0 t)))))
    have e1 : Ψ.symm (K 0 t) = K 0 t := by
      conv_lhs => rw [← (hfix t).1]
      exact Ψ.symm_apply_apply _
    rw [show Ψ'.symm.symm (K 0 t) = K 0 t from (hfix t).2, e1, hK₁]
  · exact ((isotopicB_mapDiffeo_of_isPush
      ((hΨ.mono (subset_univ _)).trans (hΨ'.symm.mono (subset_univ _))) K₁).symm).trans hiso

end SkeinStructure.NullType
