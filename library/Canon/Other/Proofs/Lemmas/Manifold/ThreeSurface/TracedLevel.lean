import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InitialLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular

/-!
# A level surface with prescribed trace on the boundary

Let the boundary of a compact 3-manifold be labelled by the vertices of a tree off a family of
curves, the labels changing by an edge across the curves. A level of the band of this edge is a
surface meeting the boundary in a family parallel to the curves, whose labels on the boundary are
the given ones.

## Main results

* `Canon.exists_tracedLevel`: the surface, its two labellings and their values on the boundary.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

open Path TreePotential

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]

/-- Let `σ` be a function with values in `(-1, 1)` on an open set `U` with two labellings by the
ends of positive edges, and let the boundary be labelled off the zeros of `σ` in `U`, by the first
labelling where `σ < 0` and by the second where `σ > 0`. Then some smooth two-sided surface meets
the boundary in a level `σ = s` near zero, its complement is labelled by vertices and itself by
edges, and on the boundary these labels are the given ones. -/
theorem exists_tracedLevel [CompactSpace M] [T2Space M] [PathConnectedSpace M] {T : SimpleGraph V}
    (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T) {pos : V → V → Prop}
    (hpos : ∀ (g : FundamentalGroup M x₀) u v, pos (g • u) (g • v) ↔ pos u v)
    (hposiff : ∀ u v, T.Adj u v → (pos u v ↔ ¬ pos v u))
    {U : Set M} (hU : IsOpen U) {σ : M → ℝ} (hσ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ U)
    (hσI : ∀ x ∈ U, σ x ∈ Ioo (-1) 1) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x ∈ U ∩ manifoldBoundary 3 M | |σ x| ≤ δ})
    (La Lb : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) U)
    (hab : ∀ x hx p, T.Adj (La.toFun x hx p) (Lb.toFun x hx p) ∧
      pos (La.toFun x hx p) (Lb.toFun x hx p))
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
      (manifoldBoundary 3 M \ {x ∈ U | σ x = 0}))
    (hLa : ∀ x hx₀ (hx : x ∈ U), σ x < 0 → ∀ p, L₀.toFun x hx₀ p = La.toFun x hx p)
    (hLb : ∀ x hx₀ (hx : x ∈ U), 0 < σ x → ∀ p, L₀.toFun x hx₀ p = Lb.toFun x hx p) :
    ∃ s : ℝ, |s| < δ ∧ ∃ S : Set M, IsSmoothTwoSidedSurface S ∧
      S ∩ manifoldBoundary 3 M = {x ∈ U ∩ manifoldBoundary 3 M | σ x = s} ∧
      ∃ (Lc : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ)
        (Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S),
        (∀ x hx p, T.Adj (Ls.toFun x hx p).1 (Ls.toFun x hx p).2) ∧
        (∀ x (hx : x ∈ S), x ∈ manifoldBoundary 3 M → ∀ (hU : x ∈ U) p,
          Ls.toFun x hx p = (La.toFun x hU p, Lb.toFun x hU p)) ∧
        (∀ x (hx : x ∈ Sᶜ), x ∈ manifoldBoundary 3 M → ∀ (hU : x ∈ U) p,
          (σ x < s → Lc.toFun x hx p = La.toFun x hU p) ∧
            (s < σ x → Lc.toFun x hx p = Lb.toFun x hU p)) ∧
        ∀ x (hx : x ∈ Sᶜ) (hx₀ : x ∈ manifoldBoundary 3 M \ {x ∈ U | σ x = 0}),
          (x ∈ U → δ < |σ x|) → ∀ p, Lc.toFun x hx p = L₀.toFun x hx₀ p := by
  classical
  have hbd : manifoldBoundary 3 M = (𝓡∂ 3).boundary M :=
    manifoldBoundary_eq_boundary (n := 3) (M := M)
  obtain ⟨root⟩ := hT.1.nonempty
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  set K : Set M := {x ∈ U ∩ manifoldBoundary 3 M | |σ x| ≤ δ}
  have hKU : ∀ x ∈ K, x ∈ U := fun x hx => hx.1.1
  have hzK : {x ∈ U | σ x = 0} ∩ manifoldBoundary 3 M ⊆ K := fun x hx =>
    ⟨⟨hx.1.1, hx.2⟩, by simp [hx.1.2, hδ.le]⟩
  -- balls off the strip
  choose B hBo hxB hBK hBpc hBhom hBbd using fun x : ↥Kᶜ =>
    exists_goodBall_subset hK.isClosed.isOpen_compl x.2
  have hBW : ∀ i, B i ∩ manifoldBoundary 3 M ⊆ manifoldBoundary 3 M \ {x ∈ U | σ x = 0} :=
    fun i x hx => ⟨hx.2, fun h => hBK i hx.1 (hzK ⟨h, hx.2⟩)⟩
  choose L hL using fun i : ↥Kᶜ => exists_labelling_of_simple L₀ root (hBpc i) (hBhom i)
    (fun a ha b hb => ((hBbd i) a ⟨ha.1, hbd ▸ ha.2.1⟩ b ⟨hb.1, hbd ▸ hb.2.1⟩).mono
      fun x hx => ⟨hx.1, hBW i ⟨hx.1, hbd.symm ▸ hx.2⟩⟩)
  let W : Option ↥Kᶜ → Set M := fun i => i.elim U B
  have hWo : ∀ i, IsOpen (W i) := fun i => by cases i <;> simp [W, hU, hBo]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo fun x _ => by
    by_cases hx : x ∈ K
    · exact mem_iUnion.2 ⟨none, hKU x hx⟩
    · exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hxB ⟨x, hx⟩⟩
  set t' : Finset (Option ↥Kᶜ) := insert none t
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) isClosed_univ
    (fun i : t' => W i) (fun i => hWo i) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, Finset.mem_insert_of_mem hi⟩, hxi⟩
  let i₀ : t' := ⟨none, Finset.mem_insert_self _ _⟩
  -- the strip counts twice, for the two ends
  let dom : t' ⊕ Unit → Set M := Sum.elim (fun i => W i) fun _ => U
  let g : t' → M → ℝ := fun i x => if i.1 = none then (1 - σ x) / 2 else 1
  let weight : t' ⊕ Unit → M → ℝ := Sum.elim (fun i x => f i x * g i x)
    fun _ x => f i₀ x * ((1 + σ x) / 2)
  have hfU : ∀ x, f i₀ x ≠ 0 → x ∈ U := fun x hx => hf i₀ (subset_tsupport _ hx)
  have hnone : ∀ {i : t'}, i.1 = none → i = i₀ := fun h => Subtype.ext h
  have hsmooth : ∀ j, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (weight j) := by
    have hσ' : ∀ x ∈ tsupport (f i₀), ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ x := fun x hx =>
      hσ.contMDiffAt (hU.mem_nhds (hf i₀ hx))
    rintro (i | u)
    · refine f.contMDiff_smul (g := g i) fun x hx => ?_
      by_cases h : i.1 = none
      · simp only [g, if_pos h]
        exact (contMDiffAt_const.sub (hσ' x (hnone h ▸ hx))).div_const _
      · simp only [g, if_neg h]
        exact contMDiffAt_const
    · exact f.contMDiff_smul (g := fun x => (1 + σ x) / 2) fun x hx =>
        (contMDiffAt_const.add (hσ' x hx)).div_const _
  have hnonneg : ∀ j x, 0 ≤ weight j x := by
    have key : ∀ x, 0 ≤ f i₀ x * ((1 - σ x) / 2) ∧ 0 ≤ f i₀ x * ((1 + σ x) / 2) := fun x => by
      by_cases hx : f i₀ x = 0
      · simp [hx]
      · have := hσI x (hfU x hx)
        exact ⟨mul_nonneg (f.nonneg _ _) (by linarith [this.2]),
          mul_nonneg (f.nonneg _ _) (by linarith [this.1])⟩
    rintro (i | u) x
    · by_cases h : i.1 = none
      · simp only [weight, Sum.elim_inl, g, hnone h]
        exact (key x).1
      · simpa [weight, g, h] using f.nonneg i x
    · exact (key x).2
  have hone : ∀ x, ∑ i : t', f i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ x)
  have hsum : ∀ x, ∑ j, weight j x = 1 := fun x => by
    rw [Fintype.sum_sum_type]
    simp only [weight, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    rw [show f i₀ x * ((1 + σ x) / 2) = ∑ i : t', if i = i₀ then f i₀ x * ((1 + σ x) / 2) else 0
      by simp, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hone x)
    by_cases h : i = i₀
    · subst h
      simp [g, i₀]
      ring
    · have : i.1 ≠ none := fun h' => h (hnone h')
      simp [g, this, h]
  let lab : ∀ j, Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (dom j) := fun j =>
    match j with
    | Sum.inl ⟨none, _⟩ => La
    | Sum.inl ⟨some i, _⟩ => L i
    | Sum.inr _ => Lb
  let D : BandData T x₀ (t' ⊕ Unit) :=
    { dom := dom
      isOpen_dom := fun j => by cases j <;> simp [dom, hU, hWo]
      label := lab
      weight := weight
      continuous_weight := fun j => (hsmooth j).continuous
      weight_nonneg := hnonneg
      sum_weight := hsum
      tsupport_subset := by
        rintro (i | u)
        · exact tsupport_mul_subset_left.trans (hf i)
        · exact tsupport_mul_subset_left.trans (hf i₀)
      root := root
      isTree := hT
      preservesAdj := hadj
      pos := pos
      pos_smul := hpos
      pos_iff := hposiff }
  have hh : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D.height D.band := by
    intro x hx
    obtain ⟨p, e, he⟩ := id hx
    refine ContMDiffAt.contMDiffWithinAt
      (ContMDiffAt.congr_of_eventuallyEq ?_ (D.eventuallyEq_height he))
    exact (contMDiff_finsetSum fun j _ => (hsmooth j).mul contMDiff_const).contMDiffAt
  obtain ⟨lo, hlo, hlo1, hlo2⟩ : ∃ lo : ℝ, 0 < lo ∧ 1 / 2 - δ / 2 < lo ∧ lo < 1 / 2 :=
    ⟨max (1 / 4) (1 / 2 - δ / 4), by positivity,
      lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by norm_num) (by linarith)⟩
  have hIcc : Icc lo (1 - lo) ⊆ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨c, hc, hS⟩ := exists_isSmoothTwoSidedSurface_level D.isOpen_band hh
    (show lo < 1 - lo by linarith)
    (D.isClosed_band_preimage isClosed_Icc hIcc).isCompact
  have hc01 : c ∈ Ioo (0 : ℝ) 1 := hIcc (Ioo_subset_Icc_self hc)
  set s : ℝ := 2 * c - 1 with hs
  have hsδ : |s| < δ := abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  -- the labels of non-zero weight on the boundary
  have hactive : ∀ x ∈ manifoldBoundary 3 M, ∀ p j, weight j x ≠ 0 →
      (∃ hxU : x ∈ U, (j = Sum.inl i₀ ∧ D.labels x p j = La.toFun x hxU p) ∨
        (j = Sum.inr () ∧ D.labels x p j = Lb.toFun x hxU p)) ∨
      ∃ hx₀ : x ∈ manifoldBoundary 3 M \ {x ∈ U | σ x = 0},
        D.labels x p j = L₀.toFun x hx₀ p ∧ x ∉ K := by
    intro x hx p j hj
    have hxd : x ∈ dom j := D.mem_dom_of_weight_ne hj
    rcases j with ⟨i, hi⟩ | u
    · cases i with
      | none => exact Or.inl ⟨hxd, Or.inl ⟨rfl, by simp [BandData.labels, D, dif_pos hxd, lab]⟩⟩
      | some i =>
        have hxi : x ∈ B i := hxd
        refine Or.inr ⟨hBW i ⟨hxi, hx⟩, ?_, hBK i hxi⟩
        rw [BandData.labels, dif_pos hxd]
        exact hL i x hxi _ p
    · exact Or.inl ⟨hxd, Or.inr ⟨rfl, by simp only [BandData.labels]; rw [dif_pos hxd]⟩⟩
  have hends : ∀ x ∈ manifoldBoundary 3 M, ∀ (hxU : x ∈ U) p j, weight j x ≠ 0 →
      D.labels x p j = La.toFun x hxU p ∨ D.labels x p j = Lb.toFun x hxU p := by
    intro x hx hxU p j hj
    rcases hactive x hx p j hj with ⟨_, h | h⟩ | ⟨hx₀, h, -⟩
    · exact Or.inl h.2
    · exact Or.inr h.2
    · rcases lt_trichotomy (σ x) 0 with hlt | heq | hlt
      · exact Or.inl (h.trans (hLa x hx₀ hxU hlt p))
      · exact absurd ⟨hxU, heq⟩ hx₀.2
      · exact Or.inr (h.trans (hLb x hx₀ hxU hlt p))
  -- the potential of the edge on the boundary
  have hpot : ∀ x ∈ manifoldBoundary 3 M, ∀ (hxU : x ∈ U) p,
      (|σ x| ≤ δ → D.pot x p x (La.toFun x hxU p, Lb.toFun x hxU p) = (1 + σ x) / 2) ∧
      (δ < σ x → (1 + δ) / 2 ≤ D.pot x p x (La.toFun x hxU p, Lb.toFun x hxU p)) ∧
      (σ x < -δ → D.pot x p x (La.toFun x hxU p, Lb.toFun x hxU p) ≤ (1 - δ) / 2) := by
    intro x hx hxU p
    set a := La.toFun x hxU p
    set b := Lb.toFun x hxU p
    have hadj' : T.Adj a b := (hab x hxU p).1
    have ha : signedDist T a b a = 0 := by simp [signedDist_of_onSide (onSide_self hadj')]
    have hb : signedDist T a b b = 1 := by
      simp [signedDist_of_onSide_right (onSide_self hadj'.symm)]
    have hla : D.labels x p (Sum.inl i₀) = a := by
      simp only [BandData.labels]
      rw [dif_pos (show x ∈ D.dom (Sum.inl i₀) from hxU)]
    have hlb : D.labels x p (Sum.inr ()) = b := by
      simp only [BandData.labels]
      rw [dif_pos (show x ∈ D.dom (Sum.inr ()) from hxU)]
    -- the potential is a sum over the balls and the share of the second end
    have hval : D.pot x p x (a, b) = f i₀ x * ((1 + σ x) / 2) +
        ∑ i ∈ Finset.univ.erase i₀, f i x * signedDist T a b (D.labels x p (Sum.inl i)) := by
      show ∑ j, weight j x * signedDist T a b (D.labels x p j) = _
      rw [Fintype.sum_sum_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hla, ha]
      simp only [weight, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
        mul_zero, zero_add, show D.labels x p (Sum.inr default) = b from hlb, hb, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i.1 ≠ none := fun h => (Finset.ne_of_mem_erase hi) (hnone h)
      simp [g, this]
    have hrest : ∀ r : ℝ, (∀ i ≠ i₀, f i x ≠ 0 →
        signedDist T a b (D.labels x p (Sum.inl i)) = r) →
        D.pot x p x (a, b) = f i₀ x * ((1 + σ x) / 2) + (1 - f i₀ x) * r := by
      intro r hr
      rw [hval, ← hone x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hi0 : f i x = 0
      · simp [hi0]
      · rw [hr i (Finset.ne_of_mem_erase hi) hi0]
    have hball : ∀ i ≠ i₀, f i x ≠ 0 → ∃ hx₀, x ∉ K ∧
        D.labels x p (Sum.inl i) = L₀.toFun x hx₀ p := by
      intro i hi hfi
      have hi' : i.1 ≠ none := fun h => hi (hnone h)
      rcases hactive x hx p (Sum.inl i) (by simp [weight, g, hi', hfi]) with
        ⟨_, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨hx₀, h, hxK⟩
      · exact absurd (Sum.inl.inj h) hi
      · exact absurd h Sum.inl_ne_inr
      · exact ⟨hx₀, hxK, h⟩
    have hf01 := f.nonneg i₀ x
    have hf1 := f.le_one i₀ x
    refine ⟨fun hle => ?_, fun hlt => ?_, fun hlt => ?_⟩
    · rw [hrest ((1 + σ x) / 2) fun i hi hfi => absurd
        (show x ∈ K from ⟨⟨hxU, hx⟩, hle⟩) (hball i hi hfi).choose_spec.1]
      ring
    · rw [hrest 1 fun i hi hfi => by
        obtain ⟨hx₀, -, h⟩ := hball i hi hfi
        rw [h, hLb x hx₀ hxU (by linarith), hb]]
      have := (hσI x hxU).2
      nlinarith
    · rw [hrest 0 fun i hi hfi => by
        obtain ⟨hx₀, -, h⟩ := hball i hi hfi
        rw [h, hLa x hx₀ hxU (by linarith), ha]]
      have := (hσI x hxU).1
      nlinarith
  -- the band edge on the boundary
  have hband : ∀ x ∈ manifoldBoundary 3 M, ∀ p e, D.IsBand x p e →
      ∃ hxU : x ∈ U, e = (La.toFun x hxU p, Lb.toFun x hxU p) := by
    intro x hx p e he
    by_cases hxU : x ∈ U
    · refine ⟨hxU, ?_⟩
      rcases Sym2.eq_iff.1 (edge_eq_of_ends hT (fun j => hnonneg j x) (hsum x) he.1
        (hab x hxU p).1 (hends x hx hxU p) he.2.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (hab x hxU p).2 ((hposiff _ _ (hab x hxU p).1.symm).1 (h1 ▸ h2 ▸ he.2.1))
    · refine absurd ⟨p, e, he⟩ (D.notMem_band_of_labels_eq fun q => ?_)
      refine ⟨L₀.toFun x ⟨hx, fun h => hxU h.1⟩ q, fun j hj => ?_⟩
      rcases hactive x hx q j hj with ⟨h, -⟩ | ⟨_, h, -⟩
      exacts [absurd h hxU, h]
  -- a point of the level on the boundary lies on the parallel curves
  have hlevel : ∀ x ∈ manifoldBoundary 3 M, ∀ (hxU : x ∈ U) p,
      (σ x < s → D.pot x p x (La.toFun x hxU p, Lb.toFun x hxU p) < c) ∧
      (s < σ x → c < D.pot x p x (La.toFun x hxU p, Lb.toFun x hxU p)) := by
    intro x hx hxU p
    obtain ⟨h1, h2, h3⟩ := hpot x hx hxU p
    have hs' := abs_lt.1 hsδ
    rcases lt_or_ge (σ x) (-δ) with hlt | hge
    · exact ⟨fun _ => lt_of_le_of_lt (h3 hlt) (by linarith), fun h => by linarith⟩
    rcases lt_or_ge δ (σ x) with hlt | hle
    · exact ⟨fun h => by linarith, fun _ => lt_of_lt_of_le (by linarith) (h2 hlt)⟩
    rw [h1 (abs_le.2 ⟨hge, hle⟩)]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  obtain ⟨Le, hLe⟩ := D.exists_edgeLabelling
  obtain ⟨Lv, hLv⟩ := D.exists_vertexLabelling hc01
  refine ⟨s, hsδ, _, hS, ?_, Lv, Le.restrict fun x hx => hx.1,
    fun x hx p => (hLe x hx.1 p).1, fun x hx hxb hxU p => ?_,
    fun x hx hxb hxU p => ⟨fun hlt => ?_, fun hlt => ?_⟩, fun x hx hx₀ hout p => ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨hxband, hxc⟩, hxb⟩
      obtain ⟨p, e, he⟩ := id hxband
      obtain ⟨hxU, rfl⟩ := hband x hxb p e he
      refine ⟨⟨hxU, hxb⟩, ?_⟩
      obtain ⟨h1, h2⟩ := hlevel x hxb hxU p
      rw [← D.height_eq he, hxc] at h1 h2
      rcases lt_trichotomy (σ x) s with h | h | h
      exacts [absurd (h1 h) (lt_irrefl _), h, absurd (h2 h) (lt_irrefl _)]
    · rintro ⟨⟨hxU, hxb⟩, hσx⟩
      obtain ⟨η⟩ := PathConnectedSpace.joined x₀ x
      let p : Homotopic.Quotient x₀ x := .mk η
      have h := (hpot x hxb hxU p).1 (by rw [hσx]; exact hsδ.le)
      have hpc : D.pot x p x (La.toFun x hxU p, Lb.toFun x hxU p) = c := by rw [h, hσx]; ring
      have he : D.IsBand x p (La.toFun x hxU p, Lb.toFun x hxU p) :=
        ⟨(hab x hxU p).1, (hab x hxU p).2, hpc.symm ▸ hc01⟩
      exact ⟨⟨⟨p, _, he⟩, (D.height_eq he).trans hpc⟩, hxb⟩
  · obtain ⟨hxU', h⟩ := hband x hxb p _ (hLe x hx.1 p)
    exact h
  · refine isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01) (hLv x hx p) ?_
    refine isSink_of_ends hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01)
      (hab x hxU p).1.symm (fun j hj => (hends x hxb hxU p j hj).symm) ?_
    have h := (hlevel x hxb hxU p).1 hlt
    show D.thr c _ _ < D.pot x p x (Lb.toFun x hxU p, La.toFun x hxU p)
    rw [D.pot_symm x p x (hab x hxU p).1, BandData.thr,
      if_neg ((hposiff _ _ (hab x hxU p).1).1 (hab x hxU p).2)]
    linarith
  · refine isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01) (hLv x hx p) ?_
    refine isSink_of_ends hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01)
      (hab x hxU p).1 (hends x hxb hxU p) ?_
    show D.thr c _ _ < _
    rw [BandData.thr, if_pos (hab x hxU p).2]
    exact (hlevel x hxb hxU p).2 hlt
  · by_cases hxU : x ∈ U
    · have hs' := abs_lt.1 hsδ
      rcases lt_abs.1 (hout hxU) with h | h
      · rw [hLb x hx₀ hxU (by linarith)]
        refine isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01) (hLv x hx p) ?_
        refine isSink_of_ends hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01)
          (hab x hxU p).1 (hends x hx₀.1 hxU p) ?_
        show D.thr c _ _ < _
        rw [BandData.thr, if_pos (hab x hxU p).2]
        exact (hlevel x hx₀.1 hxU p).2 (by linarith)
      · rw [hLa x hx₀ hxU (by linarith)]
        refine isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01) (hLv x hx p) ?_
        refine isSink_of_ends hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01)
          (hab x hxU p).1.symm (fun j hj => (hends x hx₀.1 hxU p j hj).symm) ?_
        have hlt := (hlevel x hx₀.1 hxU p).1 (by linarith)
        show D.thr c _ _ < D.pot x p x (Lb.toFun x hxU p, La.toFun x hxU p)
        rw [D.pot_symm x p x (hab x hxU p).1, BandData.thr,
          if_neg ((hposiff _ _ (hab x hxU p).1).1 (hab x hxU p).2)]
        linarith
    · refine isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01) (hLv x hx p) ?_
      refine isSink_of_forall_eq (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01) fun j hj => ?_
      rcases hactive x hx₀.1 p j hj with ⟨h, -⟩ | ⟨_, h, -⟩
      exacts [absurd h hxU, h]

end Canon

end
