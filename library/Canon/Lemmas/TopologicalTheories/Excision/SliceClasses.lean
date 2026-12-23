/-
Restriction of the classes of the standard cobordism to its two ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The classes of the standard cobordism restrict to the groups of its ends

A loop off a pair of tori is freely homotopic, off the tori, to one that also avoids their
push-offs.  So a class of the standard cobordism that vanishes off the hypersurfaces restricts at
each end to a class that vanishes off the tori of that end.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.exists_restriction_left`: the early end.
* `FarTopology.Excision.TorusExcision.StandardCobordism.exists_restriction_right`: the late end.
* `FarTopology.Excision.TorusExcision.StandardCobordism.right_mem_slices_iff`: the hypersurfaces
  at the late end.
* `FarTopology.Excision.TorusExcision.nonempty_standardCobordism`: a standard cobordism exists.
-/

noncomputable section

namespace FarTopology.Excision

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function

/-- A class takes the same value on freely homotopic loops. -/
theorem apply_eq_of_homotopy {W : Type*} [TopologicalSpace W] (s : signClasses W)
    (F : I × I → W) (hF : Continuous F) {x y : W} (γ : Path x x) (δ : Path y y)
    (h0 : ∀ u, F (u, 0) = γ u) (h1 : ∀ u, F (u, 1) = δ u) (hloop : ∀ r, F (0, r) = F (1, r)) :
    s.1 x γ = s.1 y δ := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hx : x = F (0, 0) := γ.source.symm.trans (h0 0).symm
  have hy : y = F (0, 1) := δ.source.symm.trans (h1 0).symm
  subst hx hy
  let b : Path ((0, 0) : I × I) (1, 0) :=
    { toFun := fun u => (u, 0), source' := rfl, target' := rfl }
  let t : Path ((0, 1) : I × I) (1, 1) :=
    { toFun := fun u => (u, 1), source' := rfl, target' := rfl }
  let p : Path ((0, 0) : I × I) (0, 1) :=
    { toFun := fun u => (0, u), source' := rfl, target' := rfl }
  let q : Path ((1, 0) : I × I) (1, 1) :=
    { toFun := fun u => (1, u), source' := rfl, target' := rfl }
  have key := (((SimplyConnectedSpace.paths_homotopic b ((p.trans t).trans q.symm)).map
    ⟨F, hF⟩).pathCast rfl (hloop 0))
  have e : ((((p.trans t).trans q.symm).map hF).cast rfl (hloop 0) : Path (F (0, 0)) (F (0, 0))) =
      ((p.map hF).trans δ).trans (p.map hF).symm := by
    rw [Path.map_trans, Path.map_trans, Path.cast_trans _ _ rfl (hloop 1) (hloop 0),
      Path.cast_trans _ _ rfl rfl (hloop 1), Path.cast_rfl_rfl]
    congr 1
    · congr 1
      ext u
      exact h1 u
    · ext u
      exact (hloop _).symm
  have eb : (b.map hF).cast rfl (hloop 0) = γ := Path.ext (funext h0)
  rw [show Path.map ((p.trans t).trans q.symm) (⟨F, hF⟩ : C(I × I, W)).continuous =
    ((p.trans t).trans q.symm).map hF from rfl] at key
  rw [show Path.map b (⟨F, hF⟩ : C(I × I, W)).continuous = b.map hF from rfl, eb, e] at key
  exact (s.2.1 _ _ _ key).trans (s.2.2.2 _ _ _ _)

/-- The height pushed out of `(-2 r, 2 r)`. -/
def pushHeight (r s : ℝ) : ℝ := if 0 < s then max s (2 * r) else min s (-(2 * r))

/-- The pushed height agrees with the height from `2` on. -/
theorem pushHeight_of_two_le {r s : ℝ} (hr : r ≤ 1) (hs : 2 ≤ |s|) : pushHeight r s = s := by
  unfold pushHeight
  split_ifs with h
  · rw [abs_of_pos h] at hs
    exact max_eq_left (by linarith)
  · rw [abs_of_nonpos (not_lt.1 h)] at hs
    exact min_eq_left (by linarith)

/-- At the parameter `0` nothing is pushed. -/
theorem pushHeight_zero (s : ℝ) : pushHeight 0 s = s := by
  unfold pushHeight
  split_ifs with h
  · simp [h.le]
  · simp [not_lt.1 h]

/-- A nonzero height stays nonzero. -/
theorem pushHeight_ne_zero {r s : ℝ} (hs : s ≠ 0) : pushHeight r s ≠ 0 := by
  unfold pushHeight
  rcases lt_or_gt_of_ne hs with h | h
  · rw [if_neg h.not_gt]
    exact ((min_le_left _ _).trans_lt h).ne
  · rw [if_pos h]
    exact (h.trans_le (le_max_left _ _)).ne'

/-- At the parameter `1` all heights are at least `2` away from zero. -/
theorem two_le_abs_pushHeight (s : ℝ) : 2 ≤ |pushHeight 1 s| := by
  unfold pushHeight
  split_ifs with h
  · exact le_trans (by simp) (le_abs_self _)
  · linarith [min_le_right s (-(2 * (1 : ℝ))), neg_le_abs (min s (-(2 * (1 : ℝ))))]

/-- The pushed height is continuous away from height zero. -/
theorem continuousAt_pushHeight {r s : ℝ} (hs : s ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => pushHeight q.1 q.2) (r, s) := by
  rcases lt_or_gt_of_ne hs with h | h
  · refine ((by fun_prop : Continuous fun q : ℝ × ℝ => min q.2 (-(2 * q.1))).continuousAt).congr ?_
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds (x := (r, s)) h] with q hq
    exact (if_neg (not_lt.2 (le_of_lt hq))).symm
  · refine ((by fun_prop : Continuous fun q : ℝ × ℝ => max q.2 (2 * q.1)).continuousAt).congr ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds (x := (r, s)) h] with q hq
    exact (if_pos hq).symm

/-- A loop off the tori of a pair of collars is freely homotopic off them to one that avoids the
collars up to the height `2`. -/
theorem exists_avoiding_homotopy {Y : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → Y.Y} (hc : IsCollarPair Y F c) {x : Y.Y} (γ : Path x x)
    (hγ : range γ ⊆ (coreTori c)ᶜ) :
    ∃ H : I × I → Y.Y, Continuous H ∧ (∀ u, H (u, 0) = γ u) ∧ (∀ r, H (0, r) = H (1, r)) ∧
      (∀ q, H q ∉ coreTori c) ∧ ∀ u k θ (s : ℝ), |s| < 2 → H (u, 1) ≠ c k (θ, s) := by
  classical
  have hinj : Injective fun p : Fin 2 × TorusLine => c p.1 p.2 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ (e : c i a = c j b)
    by_cases hij : i = j
    · subst hij
      exact Prod.ext rfl ((hc.1 i).1.injective e)
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact (disjoint_left.1 hc.2 ⟨_, rfl⟩ ⟨_, e.symm⟩).elim
      · exact (disjoint_left.1 hc.2 ⟨_, rfl⟩ ⟨_, e⟩).elim
      · exact absurd rfl hij
  let push : ℝ → Y.Y → Y.Y := fun r y =>
    extend (fun p : Fin 2 × TorusLine => c p.1 p.2)
      (fun p => c p.1 (p.2.1, pushHeight r p.2.2)) id y
  have hon : ∀ r k θ (s : ℝ), push r (c k (θ, s)) = c k (θ, pushHeight r s) := fun r k θ s =>
    hinj.extend_apply _ _ (k, (θ, s))
  have hoff : ∀ r, r ≤ 1 → ∀ y ∉ ⋃ k, c k '' (univ ×ˢ Ioo (-2 : ℝ) 2), push r y = y := by
    intro r hr y hy
    by_cases h : ∃ p : Fin 2 × TorusLine, c p.1 p.2 = y
    · obtain ⟨⟨k, θ, s⟩, rfl⟩ := h
      rw [hon, pushHeight_of_two_le hr]
      by_contra hs
      exact hy (mem_iUnion.2 ⟨k, (θ, s), ⟨trivial, abs_lt.1 (not_le.1 hs)⟩, rfl⟩)
    · exact extend_apply' _ _ _ h
  have hmem : ∀ r, ∀ y ∉ coreTori c, push r y ∉ coreTori c := by
    intro r y hy
    by_cases h : ∃ p : Fin 2 × TorusLine, c p.1 p.2 = y
    · obtain ⟨⟨k, θ, s⟩, rfl⟩ := h
      rw [hon]
      exact hc.notMem_coreTori k θ (pushHeight_ne_zero fun hs =>
        hy (mem_iUnion.2 ⟨k, θ, by simp [hs]⟩))
    · rw [show push r y = y from extend_apply' _ _ _ h]
      exact hy
  have hclosed : IsClosed (⋃ k, c k '' ((univ : Set (Circle × Circle)) ×ˢ Icc (-2 : ℝ) 2)) :=
    isClosed_iUnion_of_finite fun k =>
      ((isCompact_univ.prod isCompact_Icc).image (hc.1 k).1.continuous).isClosed
  refine ⟨fun q => push (q.2 : ℝ) (γ q.1), continuous_iff_continuousAt.2 fun ⟨u, r⟩ => ?_,
    fun u => ?_, fun r => by simp, fun q => hmem _ _ (hγ ⟨q.1, rfl⟩),
    fun u k θ s hs e => ?_⟩
  · by_cases h : ∃ p : Fin 2 × TorusLine, c p.1 p.2 = γ u
    · obtain ⟨⟨k, θ, s⟩, hp⟩ := h
      have hs : s ≠ 0 := fun hs => hγ ⟨u, rfl⟩ (mem_iUnion.2 ⟨k, θ, by rw [← hp, hs]⟩)
      let e := (hc.1 k).1.toOpenPartialHomeomorph (c k)
      have he : ∀ᶠ q : I × I in 𝓝 (u, r), γ q.1 ∈ range (c k) :=
        (((hc.1 k).1.isOpen_range.preimage γ.continuous).preimage continuous_fst).mem_nhds
          (x := (u, r)) ⟨(θ, s), hp⟩
      have hat : e.symm (γ u) = (θ, s) := by
        rw [← hp]
        exact e.left_inv (mem_univ _)
      have hsym : ContinuousAt (fun q : I × I => e.symm (γ q.1)) (u, r) :=
        ContinuousAt.comp (g := e.symm) (f := fun q : I × I => γ q.1)
          (e.continuousAt_symm (by simp [e, ← hp]))
          (γ.continuous.comp continuous_fst).continuousAt
      refine ((hc.1 k).1.continuous.continuousAt.comp (hsym.fst.prodMk
        (ContinuousAt.comp' (x := (u, r))
          (g := fun q : ℝ × ℝ => pushHeight q.1 q.2)
          (f := fun q : I × I => ((q.2 : ℝ), (e.symm (γ q.1)).2))
          (by simpa [hat] using continuousAt_pushHeight (r := (r : ℝ)) hs)
          (continuous_subtype_val.continuousAt.comp continuousAt_snd |>.prodMk hsym.snd)))).congr ?_
      filter_upwards [he] with q hq
      obtain ⟨⟨θ', s'⟩, hq'⟩ := hq
      show c k ((e.symm (γ q.1)).1, pushHeight q.2 (e.symm (γ q.1)).2) = push q.2 (γ q.1)
      rw [← hq', hon, show e.symm (c k (θ', s')) = (θ', s') from e.left_inv (mem_univ _)]
    · refine (γ.continuous.comp continuous_fst).continuousAt.congr ?_
      have hu : γ u ∈ (⋃ k, c k '' ((univ : Set (Circle × Circle)) ×ˢ Icc (-2 : ℝ) 2))ᶜ := by
        intro hm
        obtain ⟨k, p, -, hp⟩ := mem_iUnion.1 hm
        exact h ⟨(k, p), hp⟩
      filter_upwards [((hclosed.isOpen_compl.preimage γ.continuous).preimage
        continuous_fst).mem_nhds (x := (u, r)) hu] with q hq
      exact (hoff _ q.2.2.2 _ fun hm => hq (iUnion_mono (fun k => image_mono
        (prod_mono subset_rfl Ioo_subset_Icc_self)) hm)).symm
  · show push 0 (γ u) = γ u
    by_cases h : ∃ p : Fin 2 × TorusLine, c p.1 p.2 = γ u
    · obtain ⟨⟨k, θ, s⟩, hp⟩ := h
      rw [← hp, hon, pushHeight_zero]
    · exact extend_apply' _ _ _ h
  · have hy : γ u ∉ coreTori c := hγ ⟨u, rfl⟩
    by_cases h : ∃ p : Fin 2 × TorusLine, c p.1 p.2 = γ u
    · obtain ⟨⟨j, η, a⟩, hp⟩ := h
      have e' : c j (η, pushHeight 1 a) = c k (θ, s) := by
        rw [← e, ← hon, hp]
        rfl
      obtain ⟨-, hpq⟩ := Prod.ext_iff.1 (hinj (a₁ := (j, (η, pushHeight 1 a))) (a₂ := (k, (θ, s))) e')
      have h2 : pushHeight 1 a = s := congrArg Prod.snd hpq
      linarith [h2 ▸ two_le_abs_pushHeight a]
    · exact h ⟨(k, (θ, s)), e.symm.trans (extend_apply' _ _ _ h)⟩

/-- A class of a space restricts along a map to a group of classes dual to tori, if it vanishes on
the images of the loops that avoid the collars up to the height `2`. -/
theorem exists_restriction {W : Type} [TopologicalSpace W] {Y : TwistedLink}
    {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → Y.Y} (hc : IsCollarPair Y F c)
    (f : Y.Y → W) (hf : Continuous f) (s : signClasses W)
    (hs : ∀ (x : Y.Y) (γ : Path x x), range γ ⊆ (coreTori c)ᶜ →
      (∀ u k θ (h : ℝ), |h| < 2 → γ u ≠ c k (θ, h)) → s.1 (f x) (γ.map hf) = 0) :
    ∃ s₀ ∈ dualClasses (coreTori c), CobordismData.IsRestriction f s s₀ := by
  refine ⟨⟨fun x γ => s.1 (f x) (γ.map hf), ?_, ?_, ?_⟩, fun x γ hγ => ?_, ?_⟩
  · exact fun x γ δ h => s.2.1 _ _ _ (h.map ⟨f, hf⟩)
  · exact fun x γ δ => by
      show s.1 (f x) ((γ.trans δ).map hf) = _
      rw [Path.map_trans, s.2.2.1]
  · exact fun x y p γ => by
      show s.1 (f x) (((p.trans γ).trans p.symm).map hf) = _
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm, s.2.2.2]
  · obtain ⟨H, hH, h0, hloop, hT, hP⟩ := exists_avoiding_homotopy hc γ hγ
    let δ : Path (H (0, 1)) (H (0, 1)) :=
      { toFun := fun u => H (u, 1), source' := rfl, target' := (hloop 1).symm }
    refine (apply_eq_of_homotopy s (f ∘ H) (hf.comp hH) (γ.map hf) (δ.map hf)
      (fun u => congrArg f (h0 u)) (fun _ => rfl) fun r => congrArg f (hloop r)).trans ?_
    exact hs _ δ (range_subset_iff.2 fun u => hT _) hP
  · intro x γ δ hδ
    exact congrArg (s.1 (f x)) (Path.ext (funext hδ))

namespace TorusExcision.StandardCobordism

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)

/-- The hypersurfaces meet the late end in the push-offs of the new tori at the heights `-1` and
`1`. -/
theorem right_mem_slices_iff (t : ℝ) {y : X'.Y} (hy : y ∉ D.symm.tori) :
    S.right (t, y) ∈ S.slices ↔ ∃ k θ, ∃ s ∈ ({-1, 1} : Set ℝ), y = D.collar' k (θ, s) := by
  have hne : ∀ s ∈ ({-1, 1} : Set ℝ), s ≠ 0 := by rintro s (rfl | rfl) <;> norm_num
  rw [show S.right (t, y) = _ from extend_apply' _ _ _ fun ⟨p, hp⟩ =>
    hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)]
  constructor
  · intro h
    obtain ⟨k, p, ⟨-, q, ⟨-, hs⟩, hq⟩, e⟩ := mem_iUnion.1 h
    have hT : p.2 ∉ D.tori := hq ▸ D.isCollarPair.notMem_coreTori k q.1 (hne _ hs)
    have hy' : p.2 = D.uncut y :=
      congrArg Prod.snd (S.injOn_body (mk_mem_prod trivial hT)
        (mk_mem_prod trivial (D.mapsTo_uncut hy)) e)
    have hc : y = D.cut (D.collar k q) := by rw [hq, hy', D.cut_uncut y hy]
    rcases hs with hs | hs
    · exact ⟨k, q.1, q.2, Or.inl hs, hc.trans (D.cut_neg k q.1 q.2 (by linarith))⟩
    · exact ⟨k.rev, q.1, q.2, Or.inr hs, hc.trans (D.cut_pos k q.1 q.2 (by
        linarith [Set.mem_singleton_iff.1 hs]))⟩
  · rintro ⟨k, θ, s, hs, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, D.uncut (D.collar' k (θ, s)) = D.collar j (θ, s) := by
      rcases hs with rfl | rfl
      · exact ⟨k, D.symm.cut_neg k θ _ (by norm_num)⟩
      · exact ⟨k.rev, D.symm.cut_pos k θ _ one_pos⟩
    exact mem_iUnion.2 ⟨j, (t, _), mk_mem_prod trivial
      (mem_image_of_mem _ (mk_mem_prod trivial hs : (θ, s) ∈ (univ : Set (Circle × Circle)) ×ˢ _)),
      by rw [hj]⟩

/-- **The classes of the cobordism restrict at the early end into the group of the tori.** -/
theorem exists_restriction_left {t : ℝ} (ht : t < 0) {s : signClasses S.W}
    (hs : s ∈ dualClasses S.slices) :
    ∃ s₀ ∈ dualClasses D.tori, CobordismData.IsRestriction (fun y => S.left (t, y)) s s₀ := by
  have hf : Continuous fun y => S.left (t, y) :=
    continuous_iff_continuousAt.2 fun y =>
      ((isLocalDiffeomorphAt_left S ht y).contMDiffAt.continuousAt).comp (by fun_prop)
  refine exists_restriction D.isCollarPair _ hf s fun x γ hT hP => hs _ _ ?_
  rintro _ ⟨u, rfl⟩ hm
  have hy : γ u ∉ D.tori := hT ⟨u, rfl⟩
  change S.left (t, γ u) ∈ S.slices at hm
  rw [show S.left (t, γ u) = S.body (t, γ u) from extend_apply' _ _ _ fun ⟨p, hp⟩ =>
    hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)] at hm
  obtain ⟨k, p, ⟨-, q, ⟨-, hq⟩, hpq⟩, e⟩ := mem_iUnion.1 hm
  have h2 : |q.2| < 2 := by rcases hq with hq | hq <;> rw [hq] <;> norm_num
  have hp : p.2 ∉ D.tori := hpq ▸ D.isCollarPair.notMem_coreTori k q.1 (by
    rcases hq with hq | hq <;> rw [hq] <;> norm_num)
  have h3 : p.2 = γ u :=
    congrArg Prod.snd (S.injOn_body (mk_mem_prod trivial hp) (mk_mem_prod trivial hy) e)
  exact hP u k q.1 q.2 h2 (h3.symm.trans hpq.symm)

/-- **They restrict at the late end into the group of the new tori.** -/
theorem exists_restriction_right {t : ℝ} (ht : 0 < t) {s : signClasses S.W}
    (hs : s ∈ dualClasses S.slices) :
    ∃ s₀ ∈ dualClasses D.symm.tori, CobordismData.IsRestriction (fun y => S.right (t, y)) s s₀ := by
  have hf : Continuous fun y => S.right (t, y) :=
    continuous_iff_continuousAt.2 fun y =>
      ((isLocalDiffeomorphAt_right S ht y).contMDiffAt.continuousAt).comp (by fun_prop)
  refine exists_restriction D.isCollarPair' _ hf s fun x γ hT hP => hs _ _ ?_
  rintro _ ⟨u, rfl⟩ hm
  obtain ⟨k, θ, h, hh, e⟩ := (S.right_mem_slices_iff t (hT ⟨u, rfl⟩)).1 hm
  exact hP u k θ h (by rcases hh with hh | hh <;> rw [hh] <;> norm_num) e

end TorusExcision.StandardCobordism

/-- Every excision has a standard cobordism. -/
theorem TorusExcision.nonempty_standardCobordism {X X' : TwistedLink} (D : TorusExcision X X') :
    Nonempty D.StandardCobordism := by
  obtain ⟨W, _, _, _, _, body, neck, h1, h2, h3, h4, h5, h6, h7⟩ := exists_standardPieces D
  exact ⟨⟨W, body, neck, h1, h2, h3, h4, h5, h6, h7⟩⟩

end FarTopology.Excision

end
