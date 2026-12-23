import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Product

/-!
# A level that bounds no disc on either side is injective on fundamental groups

Let a continuous function on an open set have a slab round its zeros there on which it has the
sign of the height. A loop of the slab which is null-homotopic in the slab with one side gives a
disc on that side bounded by a loop of the zeros. So if every such loop is null in the zeros, the
zeros are injective on fundamental groups into the open set, by the theorem of van Kampen.

## Main results

* `Canon.exists_disc_of_null_in_upper`: the disc.
* `Canon.injective_of_level_slab`: injectivity.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold unitInterval

namespace Canon

/-- Slabs round two names of one set of zeros. -/
theorem isOpenEmbedding_comp_flip {S S' X : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace X] (φ : S' ≃ₜ S) {c : S × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c) :
    ∃ c' : S' × Ioo (-1 : ℝ) 1 → X, IsOpenEmbedding c' ∧ range c' = range c ∧
      ∀ s t, c' (s, t) = c (φ s, ⟨-t, neg_lt_neg t.2.2, neg_lt.1 t.2.1⟩) := by
  let flip : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
    { toFun := fun t => ⟨-t, neg_lt_neg t.2.2, neg_lt.1 t.2.1⟩
      invFun := fun t => ⟨-t, neg_lt_neg t.2.2, neg_lt.1 t.2.1⟩
      left_inv := fun t => Subtype.ext (neg_neg _)
      right_inv := fun t => Subtype.ext (neg_neg _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨c ∘ φ.prodCongr flip, hc.comp (φ.prodCongr flip).isOpenEmbedding,
    (φ.prodCongr flip).surjective.range_comp c, fun _ _ => rfl⟩

variable {N : Type*} [TopologicalSpace N]

/-- A 3-manifold has small simply connected open neighbourhoods. -/
theorem exists_simplyConnected_nhds [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (x : N) (O : Set N)
    (hO : O ∈ 𝓝 x) :
    ∃ V : Set N, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ SimplyConnectedSpace V := by
  obtain ⟨V, hVO, hV, hxV, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) x O hO
  exact ⟨V, hV, hxV, hVO, hs.simplyConnectedSpace⟩

variable {W : Set N} {H : N → ℝ}
  {c : {x | x ∈ W ∧ H x = 0} × Ioo (-1 : ℝ) 1 → N}

/-- A loop of the slab which is null-homotopic in the slab with the upper side but not in the slab
gives a disc of the upper side bounded by a loop which is not null in the zeros. -/
theorem exists_disc_of_null_in_upper (hH : ContinuousOn H W)
    (hc : IsOpenEmbedding c) (hcW : range c ⊆ W)
    (hsign : ∀ s (t : Ioo (-1 : ℝ) 1), ((t : ℝ) < 0 → H (c (s, t)) < 0) ∧
      (0 < (t : ℝ) → 0 < H (c (s, t))))
    (hc0 : ∀ s, c (s, ⟨0, by simp⟩) = s) {B : Set N}
    (hB : B = {x ∈ W | 0 < H x} ∪ range c) (hcB : range c ⊆ B) {y : range c} (γ : Path y y)
    (hnull : (γ.map (continuous_inclusion hcB)).Homotopic (Path.refl (inclusion hcB y)))
    (hess : ¬ γ.Homotopic (Path.refl y)) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → N)
      (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x | x ∈ W ∧ H x = 0})),
      ContinuousOn F (closedBall 0 1) ∧ (∀ p ∈ closedBall 0 1, F p ∈ W ∧ 0 ≤ H (F p)) ∧
      (∀ z, (R z : N) = F z) ∧ ¬ R.Nullhomotopic := by
  classical
  subst hB
  set B : Set N := {x ∈ W | 0 < H x} ∪ range c
  obtain ⟨K⟩ := hnull
  let φ : {x | x ∈ W ∧ H x = 0} × Ioo (-1 : ℝ) 1 ≃ₜ range c := hc.isEmbedding.toHomeomorph
  have hφ : ∀ p, (φ p : N) = c p := fun p => rfl
  have hBW : ∀ x : B, (x : N) ∈ W := fun x => x.2.elim And.left (hcW ·)
  -- the retraction of the lower half of the slab
  let rc : N → N := Function.extend c (fun p => (p.1 : N)) id
  have hrc : ∀ p, rc (c p) = p.1 := fun p => hc.injective.extend_apply _ _ p
  have hrcc : ∀ x ∈ range c, ContinuousAt rc x := by
    rintro _ ⟨p, rfl⟩
    rw [← hc.continuousAt_iff]
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.congr
      (Eventually.of_forall fun q => (hrc q).symm)
  have hlow : ∀ x : B, H x ≤ 0 → (x : N) ∈ range c := fun x hx =>
    x.2.resolve_left fun hu => hu.2.not_ge hx
  let ρ : B → N := fun x => if H x ≤ 0 then rc x else x
  have hρc : Continuous ρ := by
    refine continuous_if_le
      (hH.comp_continuous continuous_subtype_val hBW) continuous_const
      (fun x hx => ((hrcc _ (hlow x hx)).comp continuous_subtype_val.continuousAt
        ).continuousWithinAt) continuous_subtype_val.continuousOn fun x hx => ?_
    have hxS : (x : N) ∈ {x | x ∈ W ∧ H x = 0} := ⟨hBW x, hx⟩
    conv_lhs => rw [← hc0 ⟨x, hxS⟩]
    exact hrc _
  have hρ : ∀ x, ρ x ∈ W ∧ 0 ≤ H (ρ x) := fun x => by
    simp only [ρ]
    split_ifs with hx
    · obtain ⟨p, hp⟩ := hlow x hx
      rw [show rc x = p.1 by rw [← hp, hrc]]
      exact ⟨p.1.2.1, le_of_eq p.1.2.2.symm⟩
    · exact ⟨hBW x, (not_le.1 hx).le⟩
  have hρφ : ∀ (p : {x | x ∈ W ∧ H x = 0} × Ioo (-1 : ℝ) 1) (hp : c p ∈ B),
      ρ ⟨c p, hp⟩ = c (p.1, ⟨max (p.2 : ℝ) 0, lt_max_of_lt_left p.2.2.1,
        max_lt p.2.2.2 one_pos⟩) := fun p hp => by
    change (if H (c p) ≤ 0 then rc (c p) else c p) = _
    rw [hrc]
    split_ifs with ht
    · have ht' : (p.2 : ℝ) ≤ 0 := not_lt.1 fun h' => ht.not_gt ((hsign p.1 p.2).2 h')
      conv_lhs => rw [← hc0 p.1]
      exact congrArg (fun u => c (p.1, u)) (Subtype.ext (max_eq_right ht').symm)
    · have ht' : 0 < (p.2 : ℝ) := by
        rcases lt_trichotomy (p.2 : ℝ) 0 with h' | h' | h'
        · exact absurd ((hsign p.1 p.2).1 h').le ht
        · refine absurd ?_ ht
          rw [show c p = c (p.1, ⟨0, by simp⟩) from congrArg (fun u => c (p.1, u)) (Subtype.ext h'),
            hc0, p.1.2.2]
        · exact h'
      exact congrArg (fun u => c (p.1, u)) (Subtype.ext (max_eq_left ht'.le).symm)
  let sγ : I → {x | x ∈ W ∧ H x = 0} := fun θ => (φ.symm (γ θ)).1
  let tγ : I → ℝ := fun θ => ((φ.symm (γ θ)).2 : ℝ)
  let lev : I × I → Ioo (-1 : ℝ) 1 := fun q =>
    ⟨max (tγ q.2) 0 * min 1 (max 0 (2 - 2 * (q.1 : ℝ))), by
      have h1 : max (tγ q.2) 0 < 1 := max_lt (φ.symm (γ q.2)).2.2.2 one_pos
      have h2 : (0 : ℝ) ≤ min 1 (max 0 (2 - 2 * (q.1 : ℝ))) := le_min zero_le_one (le_max_left _ _)
      have h3 : min 1 (max 0 (2 - 2 * (q.1 : ℝ))) ≤ 1 := min_le_left _ _
      constructor <;> nlinarith [le_max_right (tγ q.2) 0]⟩
  have hlev : Continuous lev := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtype_val.comp (continuous_snd.comp (φ.symm.continuous.comp
      (γ.continuous.comp continuous_snd)))).max continuous_const).mul (by fun_prop)
  have hsγ : Continuous sγ := continuous_fst.comp (φ.symm.continuous.comp γ.continuous)
  let Gd : C(I × I, N) :=
    ⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then ρ (K (projIcc 0 1 zero_le_one (1 - 2 * (q.1 : ℝ)), q.2))
      else c (sγ q.2, lev q), by
      refine Continuous.if_le (hρc.comp (K.continuous.comp (by fun_prop)))
        (hc.continuous.comp ((hsγ.comp continuous_snd).prodMk hlev)) (by fun_prop)
        continuous_const fun q hq => ?_
      rw [show projIcc 0 1 zero_le_one (1 - 2 * (q.1 : ℝ)) = 0 from Subtype.ext (by simp [hq]),
        K.apply_zero]
      have hmem : c (φ.symm (γ q.2)) ∈ B := Or.inr (mem_range_self _)
      refine Eq.trans (congrArg ρ (Subtype.ext ?_ : _ = (⟨_, hmem⟩ : B)))
        ((hρφ _ hmem).trans ?_)
      · exact (congrArg Subtype.val (φ.apply_symm_apply (γ q.2))).symm
      · refine congrArg (fun u => c (sγ q.2, u)) (Subtype.ext ?_)
        change max (tγ q.2) 0 = max (tγ q.2) 0 * _
        norm_num [hq]⟩
  have hGd0 : ∀ θ, Gd (0, θ) = Gd (0, 0) := fun θ => by simp [Gd]
  have hGd1 : ∀ ρ', Gd (ρ', 1) = Gd (ρ', 0) := fun ρ' => by
    simp only [Gd, ContinuousMap.coe_mk, lev, sγ, tγ, γ.source, γ.target]
    split_ifs
    · simp
    · rfl
  obtain ⟨F, hF⟩ := exists_disc_lift Gd hGd0 hGd1
  have hFW : ∀ z, F z ∈ W ∧ 0 ≤ H (F z) := fun z => by
    obtain ⟨⟨r, θ⟩, rfl⟩ := surjective_discPolar z
    rw [hF]
    change (if (r : ℝ) ≤ 1 / 2 then _ else _) ∈ W ∧ _
    by_cases hr : (r : ℝ) ≤ 1 / 2
    · simp only [Gd, ContinuousMap.coe_mk, if_pos hr]
      exact hρ _
    · simp only [Gd, ContinuousMap.coe_mk, if_neg hr]
      refine ⟨hcW (mem_range_self _), ?_⟩
      have h0 : (0 : ℝ) ≤ (lev (r, θ) : ℝ) :=
        mul_nonneg (le_max_right _ _) (le_min zero_le_one (le_max_left _ _))
      rcases h0.lt_or_eq with h' | h'
      · exact ((hsign _ _).2 h').le
      · rw [show lev (r, θ) = ⟨0, by simp⟩ from Subtype.ext h'.symm, hc0]
        exact (sγ θ).2.2.ge
  have hrim : ∀ θ, F (discPolar (1, θ)) = sγ θ := fun θ => by
    rw [hF]
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else c (sγ θ, lev (1, θ))) = _
    rw [if_neg (by norm_num), show lev (1, θ) = ⟨0, by norm_num⟩ from
      Subtype.ext (by simp [lev])]
    exact hc0 _
  have hrimS : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F ⟨z, sphere_subset_closedBall z.2⟩ ∈ {x | x ∈ W ∧ H x = 0} := fun z => by
    obtain ⟨⟨r, θ⟩, hr⟩ := surjective_discPolar ⟨z, sphere_subset_closedBall z.2⟩
    have h1 : (r : ℝ) = 1 := by
      have := congrArg (fun w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => ‖w.1‖) hr
      simpa [coe_discPolar, norm_turnPolar, abs_of_nonneg r.2.1] using this
    obtain rfl : r = 1 := Subtype.ext h1
    rw [← hr, hrim]
    exact (sγ θ).2
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x | x ∈ W ∧ H x = 0}) :=
    ⟨fun z => ⟨F ⟨z, sphere_subset_closedBall z.2⟩, hrimS z⟩, by fun_prop⟩
  let F' : EuclideanSpace ℝ (Fin 2) → N := fun p =>
    if hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F ⟨p, hp⟩ else F ⟨0, by simp⟩
  refine ⟨F', R, ?_, fun p hp => by simp only [F', dif_pos hp]; exact hFW _,
    fun z => by simp only [F', dif_pos (sphere_subset_closedBall z.2)]; rfl, fun hR => hess ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine F.continuous.congr fun p => ?_
    rw [domRestrict_apply]
    simp only [F', dif_pos p.2]
  -- a null rim makes the loop null in the slab
  let g : Path (φ.symm y) (φ.symm y) := γ.map φ.symm.continuous
  let s₀ : Path (φ.symm y).1 (φ.symm y).1 := g.map continuous_fst
  have hs₀ : s₀.Homotopic (Path.refl _) :=
    homotopic_refl_of_rim_nullhomotopic hR fun θ => Subtype.ext (hrim θ)
  have : SimplyConnectedSpace (Ioo (-1 : ℝ) 1) := by
    have := (convex_Ioo (-1 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 (by norm_num))
    infer_instance
  have hg : g.Homotopic (Path.refl (φ.symm y)) := by
    obtain ⟨P⟩ := hs₀
    obtain ⟨Q⟩ := SimplyConnectedSpace.paths_homotopic (g.map continuous_snd)
      (Path.refl (φ.symm y).2)
    exact ⟨((Path.Homotopic.prodHomotopy P Q).cast rfl rfl)⟩
  obtain ⟨P⟩ := hg
  exact ⟨{
    toFun := fun q => φ (P q)
    continuous_toFun := φ.continuous.comp P.continuous
    map_zero_left := fun t => by simp [g]
    map_one_left := fun t => by simp
    prop' := fun t x hx => (congrArg φ (P.prop' t x hx)).trans (φ.apply_symm_apply (γ x)) }⟩

/-- If every loop of the zeros that bounds a disc in the open set on one of the sides is null in
the zeros, the zeros are injective on fundamental groups into the open set. -/
theorem injective_of_level_slab [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (hH : ContinuousOn H W) (hW : IsOpen W)
    (hc : IsOpenEmbedding c) (hcW : range c ⊆ W)
    (hsign : ∀ s (t : Ioo (-1 : ℝ) 1), ((t : ℝ) < 0 → H (c (s, t)) < 0) ∧
      (0 < (t : ℝ) → 0 < H (c (s, t))))
    (hc0 : ∀ s, c (s, ⟨0, by simp⟩) = s)
    (hdisc : ∀ (F : EuclideanSpace ℝ (Fin 2) → N)
      (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x | x ∈ W ∧ H x = 0})),
      ContinuousOn F (closedBall 0 1) → (∀ p ∈ closedBall 0 1, F p ∈ W) →
      (∀ p ∈ closedBall 0 1, 0 ≤ H (F p)) ∨ (∀ p ∈ closedBall 0 1, H (F p) ≤ 0) →
      (∀ z, (R z : N) = F z) → R.Nullhomotopic)
    (s : {x | x ∈ W ∧ H x = 0}) :
    Function.Injective (FundamentalGroup.map
      (⟨inclusion (fun _ hx => hx.1), continuous_inclusion _⟩ :
        C({x | x ∈ W ∧ H x = 0}, W)) s) := by
  have hnull : ∀ U, U = {x ∈ W | H x < 0} ∪ range c ∨ U = {x ∈ W | 0 < H x} ∪ range c →
      ∀ (hcU : range c ⊆ U) {y : range c} (γ : Path y y),
        (γ.map (continuous_inclusion hcU)).Homotopic (Path.refl (inclusion hcU y)) →
          γ.Homotopic (Path.refl y) := by
    intro U hU hcU y γ hn
    by_contra hess
    rcases hU with rfl | rfl
    swap
    · obtain ⟨F, R, hF, hFW, hR, hRn⟩ :=
        exists_disc_of_null_in_upper hH hc hcW hsign hc0 rfl hcU γ hn hess
      exact hRn (hdisc F R hF (fun p hp => (hFW p hp).1) (.inl fun p hp => (hFW p hp).2) hR)
    -- the lower side is the upper one of the negative
    let φ : {x | x ∈ W ∧ (-H) x = 0} ≃ₜ {x | x ∈ W ∧ H x = 0} :=
      Homeomorph.setCongr (Set.ext fun x => by simp)
    obtain ⟨c', hc', hrange, hcc⟩ := isOpenEmbedding_comp_flip φ hc
    let ι : C(range c, range c') := ⟨inclusion hrange.ge, continuous_inclusion _⟩
    let ι' : C(range c', range c) := ⟨inclusion hrange.le, continuous_inclusion _⟩
    let κ : C(({x ∈ W | H x < 0} ∪ range c : Set N), ({x ∈ W | 0 < (-H) x} ∪ range c' : Set N)) :=
      ⟨inclusion (union_subset_union (fun x hx => ⟨hx.1, show 0 < -(H x) from neg_pos.2 hx.2⟩)
        hrange.ge), continuous_inclusion _⟩
    obtain ⟨K⟩ := hn
    obtain ⟨F, R, hF, hFW, hR, hRn⟩ := exists_disc_of_null_in_upper (H := -H) hH.neg hc'
      (hrange ▸ hcW) (fun r t => by
        rw [hcc, Pi.neg_apply, neg_neg_iff_pos, neg_pos]
        exact ⟨fun ht => (hsign _ _).2 (neg_pos.2 ht), fun ht => (hsign _ _).1 (neg_lt_zero.2 ht)⟩)
      (fun r => by
        rw [hcc]
        exact (congrArg (fun u => c (φ r, u)) (Subtype.ext neg_zero)).trans (hc0 (φ r)))
      rfl subset_union_right (γ.map ι.continuous)
      ⟨{ toFun := fun q => κ (K q)
         continuous_toFun := κ.continuous.comp K.continuous
         map_zero_left := fun t => by rw [K.apply_zero]; rfl
         map_one_left := fun t => by rw [K.apply_one]; rfl
         prop' := fun t x hx => (congrArg κ (K.prop' t x hx)).trans rfl }⟩
      fun hn' => hess (by
        obtain ⟨L⟩ := hn'
        exact ⟨{ toFun := fun q => ι' (L q)
                 continuous_toFun := ι'.continuous.comp L.continuous
                 map_zero_left := fun t => by rw [L.apply_zero]; rfl
                 map_one_left := fun t => by rw [L.apply_one]; rfl
                 prop' := fun t x hx => (congrArg ι' (L.prop' t x hx)).trans rfl }⟩)
    let φ₁ : C({x | x ∈ W ∧ (-H) x = 0}, {x | x ∈ W ∧ H x = 0}) := φ
    let φ₂ : C({x | x ∈ W ∧ H x = 0}, {x | x ∈ W ∧ (-H) x = 0}) := φ.symm
    refine hRn ?_
    have := (hdisc F (φ₁.comp R) hF (fun p hp => (hFW p hp).1)
      (.inr fun p hp => neg_nonneg.1 (hFW p hp).2) fun z => hR z).comp_right φ₂
    rwa [show φ₂.comp (φ₁.comp R) = R from
      ContinuousMap.ext fun z => φ.symm_apply_apply (R z)] at this
  set Lo := {x ∈ W | H x < 0} ∪ range c
  set Hi := {x ∈ W | 0 < H x} ∪ range c
  have hHW : ∀ {U : Set ℝ}, IsOpen U → IsOpen {x ∈ W | H x ∈ U} := fun hU =>
    hH.isOpen_inter_preimage hW hU
  have hLo : IsOpen Lo := (hHW isOpen_Iio).union hc.isOpen_range
  have hHi : IsOpen Hi := (hHW isOpen_Ioi).union hc.isOpen_range
  have hW : W ⊆ Lo ∪ Hi := fun x hx => by
    rcases lt_trichotomy (H x) 0 with h0 | h0 | h0
    · exact .inl (.inl ⟨hx, h0⟩)
    · exact .inl (.inr ⟨(⟨x, hx, h0⟩, ⟨0, by norm_num⟩), hc0 _⟩)
    · exact .inr (.inl ⟨hx, h0⟩)
  have hmid : ∀ x, x ∈ Lo ∩ Hi → x ∈ range c := fun x hx =>
    hx.1.elim (fun hn => hx.2.elim (fun hp => absurd hn.2 hp.2.le.not_gt) id) id
  let g : C((Lo ∩ Hi : Set N), range c) := ⟨inclusion hmid, continuous_inclusion _⟩
  let g' : C(range c, (Lo ∩ Hi : Set N)) :=
    ⟨inclusion (fun _ hx => ⟨.inr hx, .inr hx⟩), continuous_inclusion _⟩
  have hside : ∀ {U : Set N} (hU : U = Lo ∨ U = Hi) (hI : Lo ∩ Hi ⊆ U) (p : (Lo ∩ Hi : Set N)),
      Function.Injective (FundamentalGroup.map
        (⟨inclusion hI, continuous_inclusion _⟩ : C((Lo ∩ Hi : Set N), U)) p) := by
    intro U hU hI p
    refine (fundamentalGroup_map_injective_iff _ p).2 fun q hq => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    obtain ⟨K⟩ := Path.Homotopic.Quotient.exact hq
    have hcU : range c ⊆ U := by rcases hU with rfl | rfl <;> exact subset_union_right
    obtain ⟨L⟩ : (γ.map g.continuous).Homotopic (Path.refl (g p)) := by
      refine hnull U hU hcU (γ.map g.continuous) ⟨{
        toFun := fun z => K z
        continuous_toFun := K.continuous
        map_zero_left := fun t => K.apply_zero t
        map_one_left := fun t => K.apply_one t
        prop' := fun t x hx => K.prop' t x hx }⟩
    exact Path.Homotopic.Quotient.eq.2
      ⟨{ toFun := fun z => g' (L z)
         continuous_toFun := g'.continuous.comp L.continuous
         map_zero_left := fun t => by rw [L.apply_zero]; rfl
         map_one_left := fun t => by rw [L.apply_one]; rfl
         prop' := fun t x hx => (congrArg g' (L.prop' t x hx)).trans rfl }⟩
  let a : C({x | x ∈ W ∧ H x = 0}, Lo) :=
    ⟨fun x => ⟨x, .inr ⟨(x, ⟨0, by norm_num⟩), hc0 x⟩⟩, by fun_prop⟩
  have hAX := fundamentalGroup_map_injective_of_union_subset hLo hHi
    (union_subset (fun _ hx => hx.1) hcW) (union_subset (fun _ hx => hx.1) hcW) hW
    (fun x _ O hO => exists_simplyConnected_nhds x O hO)
    (fun p => hside (.inl rfl) inter_subset_left p)
    (fun p => hside (.inr rfl) inter_subset_right p) (a s)
  -- the zeros are a retract of the slab
  let φ : {x | x ∈ W ∧ H x = 0} × Ioo (-1 : ℝ) 1 ≃ₜ range c := hc.isEmbedding.toHomeomorph
  let i : C({x | x ∈ W ∧ H x = 0}, (Lo ∩ Hi : Set N)) :=
    ⟨fun x => ⟨x, .inr ⟨(x, ⟨0, by norm_num⟩), hc0 x⟩, .inr ⟨(x, ⟨0, by norm_num⟩), hc0 x⟩⟩,
      by fun_prop⟩
  let r : C((Lo ∩ Hi : Set N), {x | x ∈ W ∧ H x = 0}) :=
    ⟨fun x => (φ.symm (g x)).1, continuous_fst.comp (φ.symm.continuous.comp g.continuous)⟩
  have hri : ∀ x, r (i x) = x := fun x => by
    have : g (i x) = φ (x, ⟨0, by norm_num⟩) := Subtype.ext (hc0 x).symm
    change (φ.symm (g (i x))).1 = x
    rw [this, φ.symm_apply_apply]
  refine (fundamentalGroup_map_injective_iff _ s).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨K⟩ := Path.Homotopic.Quotient.exact hq
  have h1 := (fundamentalGroup_map_injective_iff _ _).1 hAX
    (Path.Homotopic.Quotient.mk (γ.map a.continuous)) (Path.Homotopic.Quotient.eq.2
      ⟨{ toFun := fun z => K z
         continuous_toFun := K.continuous
         map_zero_left := fun t => K.apply_zero t
         map_one_left := fun t => K.apply_one t
         prop' := fun t x hx => K.prop' t x hx }⟩)
  have h2 := (fundamentalGroup_map_injective_iff _ _).1
    (hside (.inl rfl) inter_subset_left (i s))
    (Path.Homotopic.Quotient.mk (γ.map i.continuous)) h1
  obtain ⟨L⟩ := Path.Homotopic.Quotient.exact h2
  exact Path.Homotopic.Quotient.eq.2
    ⟨{ toFun := fun z => r (L z)
       continuous_toFun := r.continuous.comp L.continuous
       map_zero_left := fun t => by rw [L.apply_zero]; exact hri _
       map_one_left := fun t => by rw [L.apply_one]; exact hri _
       prop' := fun t x hx => (congrArg r (L.prop' t x hx)).trans (hri _) }⟩


end Canon
