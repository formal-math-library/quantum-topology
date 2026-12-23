import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TracedLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TracedSides
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TracedSurface

/-!
# Surfaces dual to an action with the trace prescribed on part of the boundary

An action of the fundamental group of a compact 3-manifold on a tree, with labels on a closed
part of the boundary and a neighbourhood of it in the boundary, gives a surface whose trace on
this part is a given family of curves and is free off it.

## Main results

* `Canon.exists_tracedLevel_part`
* `Canon.exists_dualSurface_part`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon

open Path TreePotential

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]

/-- An end of an edge with potential below one that passes its threshold is the sink. -/
theorem TreePotential.isSink_of_potential_lt_one {W ι : Type*} {T : SimpleGraph W} [Fintype ι]
    {w : ι → ℝ} {z : ι → W} {thr : W → W → ℝ} (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v)
    {a b : W} (hab : T.Adj a b) (hlt : thr a b < potential T w z a b)
    (hlt1 : potential T w z a b < 1) : IsSink T w z thr b := fun x hx => by
  rcases eq_or_ne x a with rfl | hne
  · exact hlt
  have hxb : s(x, b) ≠ s(a, b) := fun he => by
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hne h, hx.ne h.symm]
  have haw : Away T a b b x := ⟨onSide_self hab.symm,
    onSide_of_adj hT hab.symm hx (fun he => hxb (by
      rw [Sym2.eq_swap (a := x), Sym2.eq_swap (a := a)]; exact he)) (onSide_self hab.symm),
    onSide_of_adj hT hx hab.symm (fun he => hxb (by
      rw [Sym2.eq_swap (a := x), Sym2.eq_swap (a := a)]; exact he.symm)) (onSide_self hx)⟩
  have h := potential_away_lt (z := z) hT h0 h1 hab hx haw
  rw [potential_symm hT h1 hx]
  linarith [(hthr b x hx).1, (hthr b x hx).2]

/-- A labelling near a closed part of the boundary off a family of curves, changing by an edge
across them, extends to a smooth two-sided surface with that trace on this part. -/
theorem exists_tracedLevel_part [CompactSpace M] [T2Space M] [PathConnectedSpace M] {T : SimpleGraph V}
    (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T) {pos : V → V → Prop}
    (hpos : ∀ (g : FundamentalGroup M x₀) u v, pos (g • u) (g • v) ↔ pos u v)
    (hposiff : ∀ u v, T.Adj u v → (pos u v ↔ ¬ pos v u))
    {Bd W₀ : Set M} (hBd : Bd ⊆ manifoldBoundary 3 M) (hBc : IsClosed Bd) (hBW₀ : Bd ⊆ W₀)
    (hrest : IsClosed (manifoldBoundary 3 M \ W₀))
    {U : Set M} (hU : IsOpen U) {σ : M → ℝ} (hσ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ U)
    (hσI : ∀ x ∈ U, σ x ∈ Ioo (-1) 1) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x ∈ U ∩ Bd | |σ x| ≤ δ})
    (hz : closure {x ∈ U ∩ W₀ | σ x = 0} ∩ Bd ⊆ U)
    (La Lb : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) U)
    (hab : ∀ x hx p, T.Adj (La.toFun x hx p) (Lb.toFun x hx p) ∧
      pos (La.toFun x hx p) (Lb.toFun x hx p))
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
      (W₀ \ {x ∈ U | σ x = 0}))
    (hLa : ∀ x hx₀ (hx : x ∈ U), σ x < 0 → ∀ p, L₀.toFun x hx₀ p = La.toFun x hx p)
    (hLb : ∀ x hx₀ (hx : x ∈ U), 0 < σ x → ∀ p, L₀.toFun x hx₀ p = Lb.toFun x hx p) :
    ∃ s : ℝ, |s| < δ ∧ ∃ S : Set M, IsSmoothTwoSidedSurface S ∧
      S ∩ Bd = {x ∈ U ∩ Bd | σ x = s} ∧
      ∃ (Lc : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ)
        (Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S),
        (∀ x hx p, T.Adj (Ls.toFun x hx p).1 (Ls.toFun x hx p).2) ∧
        (∀ x (hx : x ∈ S), x ∈ Bd → ∀ (hU : x ∈ U) p,
          Ls.toFun x hx p = (La.toFun x hU p, Lb.toFun x hU p)) ∧
        (∀ x (hx : x ∈ Sᶜ), x ∈ Bd → ∀ (hU : x ∈ U) p,
          (σ x < s → Lc.toFun x hx p = La.toFun x hU p) ∧
            (s < σ x → Lc.toFun x hx p = Lb.toFun x hU p)) ∧
        (∀ x (hx : x ∈ Sᶜ) (hx₀ : x ∈ Bd \ {x ∈ U | σ x = 0}),
          (x ∈ U → δ < |σ x|) →
            ∀ p, Lc.toFun x hx p = L₀.toFun x ⟨hBW₀ hx₀.1, hx₀.2⟩ p) ∧
        ∀ y (hy : y ∈ S), ∃ N : Set M, IsOpen N ∧ y ∈ N ∧
          ∀ x (hx : x ∈ Sᶜ) p (η : Path y x), (∀ t, η t ∈ N) →
            Lc.toFun x hx (p.trans (.mk η)) = (Ls.toFun y hy p).1 ∨
              Lc.toFun x hx (p.trans (.mk η)) = (Ls.toFun y hy p).2 := by
  classical
  have hbd : manifoldBoundary 3 M = (𝓡∂ 3).boundary M :=
    manifoldBoundary_eq_boundary (n := 3) (M := M)
  obtain ⟨root⟩ := hT.1.nonempty
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  set K : Set M := {x ∈ U ∩ Bd | |σ x| ≤ δ}
  have hKU : ∀ x ∈ K, x ∈ U := fun x hx => hx.1.1
  have hzK : {x ∈ U | σ x = 0} ∩ Bd ⊆ K := fun x hx =>
    ⟨⟨hx.1.1, hx.2⟩, by simp [hx.1.2, hδ.le]⟩
  have hσ0 : ∀ x ∈ Bd, x ∈ closure {x ∈ U ∩ W₀ | σ x = 0} → x ∈ K := fun x hx hxc => by
    have hxU : x ∈ U := hz ⟨hxc, hx⟩
    refine hzK ⟨⟨hxU, ?_⟩, hx⟩
    by_contra hne
    obtain ⟨y, hy, hy0⟩ := mem_closure_iff.1 hxc _
      (hσ.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton) ⟨hxU, hne⟩
    exact hy.2 hy0.2
  -- balls off the strip, each missing the given part or lying where the labels are given
  let Z : ↥Kᶜ → Set M := fun x =>
    if (x : M) ∈ Bd then manifoldBoundary 3 M \ W₀ ∪ closure {x ∈ U ∩ W₀ | σ x = 0} else Bd
  have hZ : ∀ x : ↥Kᶜ, IsClosed (Z x) ∧ (x : M) ∉ Z x := fun x => by
    by_cases hx : (x : M) ∈ Bd
    · simp only [Z, if_pos hx]
      exact ⟨hrest.union isClosed_closure,
        fun h => h.elim (fun h => h.2 (hBW₀ hx)) fun h => x.2 (hσ0 x hx h)⟩
    · simp only [Z, if_neg hx]
      exact ⟨hBc, hx⟩
  choose B hBo hxB hBsub hBpc hBhom hBbd using fun x : ↥Kᶜ =>
    exists_goodBall_subset (hK.isClosed.isOpen_compl.inter (hZ x).1.isOpen_compl)
      ⟨x.2, (hZ x).2⟩
  have hBK : ∀ i, B i ⊆ Kᶜ := fun i => (hBsub i).trans inter_subset_left
  have hBW : ∀ i, B i ∩ Bd ⊆ W₀ \ {x ∈ U | σ x = 0} :=
    fun i x hx => ⟨hBW₀ hx.2, fun h => hBK i hx.1 (hzK ⟨h, hx.2⟩)⟩
  have hBL : ∀ i : ↥Kᶜ, ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (B i),
      ∀ x (hxi : x ∈ B i) (hxb : x ∈ Bd) p,
        L.toFun x hxi p = L₀.toFun x (hBW i ⟨hxi, hxb⟩) p := by
    intro i
    by_cases hi : (i : M) ∈ Bd
    · have hsub : B i ∩ (𝓡∂ 3).boundary M ⊆ W₀ \ {x ∈ U | σ x = 0} := fun x hx => by
        have h := (hBsub i hx.1).2
        simp only [Z, if_pos hi, mem_compl_iff, mem_union, not_or, Set.mem_sdiff, not_and, not_not]
          at h
        have hxW : x ∈ W₀ := h.1 (hbd.symm ▸ hx.2)
        exact ⟨hxW, fun hx0 => h.2 (subset_closure ⟨⟨hx0.1, hxW⟩, hx0.2⟩)⟩
      obtain ⟨L, hL⟩ := exists_labelling_of_simple
        (L₀.restrict fun x (hx : x ∈ (W₀ ∩ manifoldBoundary 3 M) \ {x ∈ U | σ x = 0}) =>
          ⟨hx.1.1, hx.2⟩) root (hBpc i) (hBhom i)
        fun a ha b hb => ((hBbd i) a ⟨ha.1, hbd ▸ ha.2.1.2⟩ b ⟨hb.1, hbd ▸ hb.2.1.2⟩).mono
          fun x hx => ⟨hx.1, ⟨(hsub hx).1, hbd.symm ▸ hx.2⟩, (hsub hx).2⟩
      exact ⟨L, fun x hxi hxb p => hL x hxi ⟨⟨hBW₀ hxb, hBd hxb⟩, (hBW i ⟨hxi, hxb⟩).2⟩ p⟩
    · have hmiss : ∀ x ∈ B i, x ∉ Bd := fun x hx hxb =>
        (hBsub i hx).2 (by simpa only [Z, if_neg hi] using hxb)
      obtain ⟨L, -⟩ := exists_labelling_of_simple
        (L₀.restrict fun x (hx : x ∈ Bd ∩ (W₀ \ {x ∈ U | σ x = 0})) => hx.2)
        root (hBpc i) (hBhom i) fun a ha => (hmiss a ha.1 ha.2.1).elim
      exact ⟨L, fun x hxi hxb => (hmiss x hxi hxb).elim⟩
  choose L hL using hBL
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
  have hactive : ∀ x ∈ Bd, ∀ p j, weight j x ≠ 0 →
      (∃ hxU : x ∈ U, (j = Sum.inl i₀ ∧ D.labels x p j = La.toFun x hxU p) ∨
        (j = Sum.inr () ∧ D.labels x p j = Lb.toFun x hxU p)) ∨
      ∃ hx₀ : x ∈ W₀ \ {x ∈ U | σ x = 0},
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
        exact hL i x hxi hx p
    · exact Or.inl ⟨hxd, Or.inr ⟨rfl, by simp only [BandData.labels]; rw [dif_pos hxd]⟩⟩
  have hends : ∀ x ∈ Bd, ∀ (hxU : x ∈ U) p j, weight j x ≠ 0 →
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
  have hpot : ∀ x ∈ Bd, ∀ (hxU : x ∈ U) p,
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
  have hband : ∀ x ∈ Bd, ∀ p e, D.IsBand x p e →
      ∃ hxU : x ∈ U, e = (La.toFun x hxU p, Lb.toFun x hxU p) := by
    intro x hx p e he
    by_cases hxU : x ∈ U
    · refine ⟨hxU, ?_⟩
      rcases Sym2.eq_iff.1 (edge_eq_of_ends hT (fun j => hnonneg j x) (hsum x) he.1
        (hab x hxU p).1 (hends x hx hxU p) he.2.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (hab x hxU p).2 ((hposiff _ _ (hab x hxU p).1.symm).1 (h1 ▸ h2 ▸ he.2.1))
    · refine absurd ⟨p, e, he⟩ (D.notMem_band_of_labels_eq fun q => ?_)
      refine ⟨L₀.toFun x ⟨hBW₀ hx, fun h => hxU h.1⟩ q, fun j hj => ?_⟩
      rcases hactive x hx q j hj with ⟨h, -⟩ | ⟨_, h, -⟩
      exacts [absurd h hxU, h]
  -- a point of the level on the boundary lies on the parallel curves
  have hlevel : ∀ x ∈ Bd, ∀ (hxU : x ∈ U) p,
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
    fun x hx hxb hxU p => ⟨fun hlt => ?_, fun hlt => ?_⟩, fun x hx hx₀ hout p => ?_,
    fun y hy => ⟨D.band, D.isOpen_band, hy.1, fun x hx p η hη => ?_⟩⟩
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
      · rw [hLb x ⟨hBW₀ hx₀.1, hx₀.2⟩ hxU (by linarith)]
        refine isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01) (hLv x hx p) ?_
        refine isSink_of_ends hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01)
          (hab x hxU p).1 (hends x hx₀.1 hxU p) ?_
        show D.thr c _ _ < _
        rw [BandData.thr, if_pos (hab x hxU p).2]
        exact (hlevel x hx₀.1 hxU p).2 (by linarith)
      · rw [hLa x ⟨hBW₀ hx₀.1, hx₀.2⟩ hxU (by linarith)]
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
  · have hxband : x ∈ D.band := η.target ▸ hη 1
    show Lv.toFun x hx _ = (Le.toFun y hy.1 p).1 ∨ Lv.toFun x hx _ = (Le.toFun y hy.1 p).2
    rw [← Le.map_path y x hy.1 hxband p η hη]
    set q := p.trans (Homotopic.Quotient.mk η)
    obtain ⟨hadj', hpos', hpot'⟩ := hLe x hxband q
    set a := (Le.toFun x hxband q).1
    set b := (Le.toFun x hxband q).2
    rcases lt_trichotomy (D.pot x q x (a, b)) c with hlt | heq | hlt
    · refine Or.inl (isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01)
        (hLv x hx q) (isSink_of_potential_lt_one hT (fun j => hnonneg j x) (hsum x)
          (D.thr_spec hc01) hadj'.symm ?_ ?_))
      · show D.thr c b a < D.pot x q x (b, a)
        rw [D.pot_symm x q x hadj', BandData.thr, if_neg ((hposiff _ _ hadj').1 hpos')]
        linarith
      · show D.pot x q x (b, a) < 1
        rw [D.pot_symm x q x hadj']
        linarith [hpot'.1]
    · exact absurd ⟨hxband, (D.height_eq ⟨hadj', hpos', hpot'⟩).trans heq⟩ hx
    · refine Or.inr (isSink_unique hT (fun j => hnonneg j x) (hsum x) (D.thr_spec hc01)
        (hLv x hx q) (isSink_of_potential_lt_one hT (fun j => hnonneg j x) (hsum x)
          (D.thr_spec hc01) hadj' ?_ hpot'.2))
      show D.thr c a b < _
      rw [BandData.thr, if_pos hpos']
      exact hlt

/-- A π₁-injective surface without spheres dual to an action on a tree, whose trace is prescribed
on a closed part of the boundary and free off it. -/
theorem exists_dualSurface_part [CompactSpace M] [T2Space M] [PathConnectedSpace M]
    (hirr : ∀ S : Set M, IsSmoothTwoSidedSurface S → ∀ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        BoundsBall (connectedComponentIn S x))
    {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T) {pos : V → V → Prop}
    (hpos : ∀ (g : FundamentalGroup M x₀) u v, pos (g • u) (g • v) ↔ pos u v)
    (hposiff : ∀ u v, T.Adj u v → (pos u v ↔ ¬ pos v u))
    {Bd W₀ : Set M} (hBd : Bd ⊆ manifoldBoundary 3 M) (hBc : IsClosed Bd) (hBW₀ : Bd ⊆ W₀)
    (hrest : IsClosed (manifoldBoundary 3 M \ W₀))
    {U : Set M} (hU : IsOpen U) {σ : M → ℝ} (hσ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ U)
    (hσI : ∀ x ∈ U, σ x ∈ Ioo (-1) 1) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x ∈ U ∩ Bd | |σ x| ≤ δ})
    (hz : closure {x ∈ U ∩ W₀ | σ x = 0} ∩ Bd ⊆ U)
    (La Lb : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) U)
    (hab : ∀ x hx p, T.Adj (La.toFun x hx p) (Lb.toFun x hx p) ∧
      pos (La.toFun x hx p) (Lb.toFun x hx p))
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
      (W₀ \ {x ∈ U | σ x = 0}))
    (hLa : ∀ x hx₀ (hx : x ∈ U), σ x < 0 → ∀ p, L₀.toFun x hx₀ p = La.toFun x hx p)
    (hLb : ∀ x hx₀ (hx : x ∈ U), 0 < σ x → ∀ p, L₀.toFun x hx₀ p = Lb.toFun x hx p) :
    ∃ s : ℝ, |s| < δ ∧ ∃ S : Set M, IsSmoothTwoSidedSurface S ∧
      S ∩ Bd = {x ∈ U ∩ Bd | σ x = s} ∧
      IsPi1Injective S ∧
      (∀ x ∈ S, IsEmpty
        (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∃ (Lc : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ)
        (Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S),
        (∀ x hx p, T.Adj (Ls.toFun x hx p).1 (Ls.toFun x hx p).2) ∧
        (∀ x (hx : x ∈ S), x ∈ Bd → ∀ (hU : x ∈ U) p,
          Ls.toFun x hx p = (La.toFun x hU p, Lb.toFun x hU p)) ∧
        (∀ x (hx : x ∈ Sᶜ), x ∈ Bd → ∀ (hU : x ∈ U) p,
          (σ x < s → Lc.toFun x hx p = La.toFun x hU p) ∧
            (s < σ x → Lc.toFun x hx p = Lb.toFun x hU p)) ∧
        (∀ x (hx : x ∈ Sᶜ) (hx₀ : x ∈ Bd \ {x ∈ U | σ x = 0}),
          (x ∈ U → δ < |σ x|) → ∀ p, Lc.toFun x hx p = L₀.toFun x ⟨hBW₀ hx₀.1, hx₀.2⟩ p) ∧
        (∀ x (hx : x ∈ S), ∀ y ∈ connectedComponentIn S x ∩ Bd,
          (∀ O : Set M, IsOpen O → y ∈ O →
            ∃ a ∈ O ∩ Bd, ∃ b ∈ O ∩ Bd, σ a < σ y ∧ σ y < σ b) →
          ∀ O A B, IsSurfaceHalves S O A B → x ∈ O → HalvesMatch Lc Ls O A B x hx) ∧
        ∀ y (hy : y ∈ S), y ∈ manifoldBoundary 3 M → ∃ N : Set M, IsOpen N ∧ y ∈ N ∧
          ∀ x (hx : x ∈ Sᶜ), x ∈ manifoldBoundary 3 M → ∀ p (η : Path y x), (∀ t, η t ∈ N) →
            Lc.toFun x hx (p.trans (.mk η)) = (Ls.toFun y hy p).1 ∨
              Lc.toFun x hx (p.trans (.mk η)) = (Ls.toFun y hy p).2 := by
  obtain ⟨s, hs, S₁, hS₁, htr₁, Lc₁, Ls₁, hadj₁, he₁, hv₁, hout₁, hnear₁⟩ :=
    exists_tracedLevel_part hT hadj hpos hposiff hBd hBc hBW₀ hrest hU hσ hσI hδ hK hz La Lb hab L₀
      hLa hLb
  -- the edges as a type of their own
  let Le₁ : Labelling (smulEdge hadj) S₁ :=
    { toFun := fun x hx p => ⟨Ls₁.toFun x hx p, hadj₁ x hx p⟩
      map_loop := fun x hx g p => Subtype.ext (Ls₁.map_loop x hx g p)
      map_path := fun x y hx hy p η hη => Subtype.ext (Ls₁.map_path x y hx hy p η hη) }
  obtain ⟨S, hS, htr, hinj, hns, Lc, Le, hc, hs'⟩ :=
    hS₁.exists_reduced_keeping_boundary hirr Lc₁ Le₁
  let Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S :=
    { toFun := fun x hx p => (Le.toFun x hx p).1
      map_loop := fun x hx g p => congrArg Subtype.val (Le.map_loop x hx g p)
      map_path := fun x y hx hy p η hη => congrArg Subtype.val (Le.map_path x y hx hy p η hη) }
  have hmem : ∀ x ∈ Bd, (x ∈ S ↔ x ∈ S₁) := fun x hx =>
    ⟨fun h => (htr.le ⟨h, hBd hx⟩).1, fun h => (htr.ge ⟨h, hBd hx⟩).1⟩
  have hmem' : ∀ x ∈ manifoldBoundary 3 M, (x ∈ S ↔ x ∈ S₁) := fun x hx =>
    ⟨fun h => (htr.le ⟨h, hx⟩).1, fun h => (htr.ge ⟨h, hx⟩).1⟩
  have htr : S ∩ Bd = S₁ ∩ Bd := by
    ext x
    exact ⟨fun h => ⟨(hmem x h.2).1 h.1, h.2⟩, fun h => ⟨(hmem x h.2).2 h.1, h.2⟩⟩
  have hedge : ∀ x (hx : x ∈ S), x ∈ Bd → ∀ (hxU : x ∈ U) p,
      Ls.toFun x hx p = (La.toFun x hxU p, Lb.toFun x hxU p) := fun x hx hxb hxU p =>
    (congrArg Subtype.val (hs' x hx ((hmem x hxb).1 hx) (hBd hxb) p)).trans
      (he₁ x ((hmem x hxb).1 hx) hxb hxU p)
  have hvert : ∀ x (hx : x ∈ Sᶜ), x ∈ Bd → ∀ (hxU : x ∈ U) p,
      (σ x < s → Lc.toFun x hx p = La.toFun x hxU p) ∧
        (s < σ x → Lc.toFun x hx p = Lb.toFun x hxU p) := fun x hx hxb hxU p => by
    have hx₁ : x ∈ S₁ᶜ := fun h => hx ((hmem x hxb).2 h)
    rw [hc x hx hx₁ (hBd hxb) p]
    exact hv₁ x hx₁ hxb hxU p
  refine ⟨s, hs, S, hS, htr.trans htr₁, hinj, hns, Lc, Ls,
    fun x hx p => (Le.toFun x hx p).2, hedge, hvert,
    fun x hx hx₀ hout p => ?_, fun x hx y hy hcross O A B hO hxO => ?_, fun y hy hyM => ?_⟩
  · have hx₁ : x ∈ S₁ᶜ := fun h => hx ((hmem x hx₀.1).2 h)
    rw [hc x hx hx₁ (hBd hx₀.1) p]
    exact hout₁ x hx₁ hx₀ hout p
  rotate_left
  · obtain ⟨N, hNo, hyN, hN⟩ := hnear₁ y ((hmem' y hyM).1 hy)
    refine ⟨N, hNo, hyN, fun x hx hxM p η hη => ?_⟩
    have hx₁ : x ∈ S₁ᶜ := fun h => hx ((hmem' x hxM).2 h)
    rw [hc x hx hx₁ hxM,
      show Ls.toFun y hy p = Ls₁.toFun y ((hmem' y hyM).1 hy) p from
        congrArg Subtype.val (hs' y hy ((hmem' y hyM).1 hy) hyM p)]
    exact hN x hx₁ p η hη
  -- a point of the trace has both ends next to it
  set C := connectedComponentIn S x
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  obtain ⟨hyC, hyb⟩ := hy
  obtain ⟨⟨hyU, -⟩, hys⟩ := (htr.trans htr₁).le ⟨hCS hyC, hyb⟩
  have hne : ∀ (hy : y ∈ S) p, (Ls.toFun y hy p).1 ≠ (Ls.toFun y hy p).2 := fun hy p =>
    ((Le.toFun y hy p).2).ne
  refine hS.halvesMatch_of_seed (Lc := Lc) (Ls := Ls) hx hO hxO hyC fun hy p =>
    ⟨hne hy p, fun N hN hyN => ?_⟩
  obtain ⟨O', A', B', hyO', hsub, h'⟩ :=
    hS.exists_isSurfaceHalves hy (hN.inter hU) ⟨hyN, hyU⟩
  obtain ⟨a, ⟨haO, hab'⟩, b, ⟨hbO, hbb⟩, hlt, hgt⟩ :=
    hcross O' h'.isOpen hyO'
  rw [hys] at hlt hgt
  have haS : a ∈ Sᶜ := fun h => hlt.ne ((htr.trans htr₁).le ⟨h, hab'⟩).2
  have hbS : b ∈ Sᶜ := fun h => hgt.ne' ((htr.trans htr₁).le ⟨h, hbb⟩).2
  obtain ⟨η, hη⟩ := h'.isPathConnected.joinedIn y hyO' a haO
  obtain ⟨η', hη'⟩ := h'.isPathConnected.joinedIn y hyO' b hbO
  refine ⟨a, b, haS, hbS, η, η', fun t => (hsub (hη t)).1, fun t => (hsub (hη' t)).1, ?_, ?_⟩
  · rw [(hvert a haS hab' (hsub haO).2 _).1 hlt, hedge y hy hyb hyU p,
      La.map_path y a hyU _ p η fun t => (hsub (hη t)).2]
  · rw [(hvert b hbS hbb (hsub hbO).2 _).2 hgt, hedge y hy hyb hyU p,
      Lb.map_path y b hyU _ p η' fun t => (hsub (hη' t)).2]

end Canon
