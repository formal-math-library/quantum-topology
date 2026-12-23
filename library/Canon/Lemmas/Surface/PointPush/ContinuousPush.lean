/-
Point pushing by continuous isotopies through a group of homeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Surface.PointPush.Unique
import Canon.Topology.IsotopyClasses

/-!
# Point pushing by continuous isotopies

Let `S` be a finite-dimensional Hausdorff smooth manifold, possibly with boundary, and `G` a group
of homeomorphisms of `S` that contains the orientation-preserving diffeomorphisms fixing the
boundary and preserves the interior.  An isotopy through `G` from the identity is a jointly
continuous family `F : I → S ≃ₜ S` of members of `G` with `F 0 = 1`.

* `Surface.exists_tracking`: every path through interior points is the track of its starting point
  under such an isotopy, with a continuous family of inverses.
* `Surface.isotopicThrough_fixing_of_homotopic_tracks`: isotopies with homotopic tracks at an
  interior point `x` have ends isotopic through the members of `G` that fix `x`.
* `Surface.exists_fixing_isotopicThrough`: every member of `G` is isotopic through `G` to one
  fixing a given interior point.
* `Surface.exists_track_of_isotopicThrough_one`: a member fixing `x` that is isotopic to the
  identity through `G` is the end of an isotopy that moves `x` around a loop.
* `Surface.fromPath_mem_center_of_isotopicThrough_one`: if the end of an isotopy is isotopic to the
  identity fixing `x`, the class of the track of `x` is central.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function

noncomputable section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)} {x : X}

/-- Membership in the members of `G` that fix the point `x`. -/
theorem mem_inf_fixing_singleton {f : X ≃ₜ X} : f ∈ G ⊓ fixing {x} ↔ f ∈ G ∧ f x = x :=
  ⟨fun h => ⟨h.1, h.2 x rfl⟩, fun h => ⟨h.1, fun _ hy => (mem_singleton_iff.1 hy) ▸ h.2⟩⟩

/-- A jointly continuous family of members of `G` is an isotopy through `G`. -/
theorem isotopicThrough_of_family {F : I → X ≃ₜ X} (hF : Continuous fun p : I × X => F p.1 p.2)
    (hG : ∀ t, F t ∈ G) : IsotopicThrough G (F 0) (F 1) :=
  isotopicThrough_iff.2 ⟨⟨_, hF⟩, fun _ => rfl, fun _ => rfl, fun t => ⟨F t, hG t, fun _ => rfl⟩⟩

/-- Two isotopies through `G` from the identity along which `x` has the same track, the second
with a continuous family of inverses, end in members isotopic through those fixing `x`. -/
theorem isotopicThrough_fixing_of_eq_track {F L : I → X ≃ₜ X}
    (hF : Continuous fun p : I × X => F p.1 p.2) (hFG : ∀ t, F t ∈ G) (hF0 : F 0 = 1)
    (hL' : Continuous fun p : I × X => (L p.1).symm p.2) (hLG : ∀ t, L t ∈ G) (hL0 : L 0 = 1)
    (h : ∀ t, F t x = L t x) (h1 : F 1 x = x) :
    IsotopicThrough (G ⊓ fixing {x}) (F 1) (L 1) := by
  have hM : Continuous fun p : I × X => ((L p.1)⁻¹ * F p.1) p.2 :=
    hL'.comp (continuous_fst.prodMk hF)
  have hMG : ∀ t, (L t)⁻¹ * F t ∈ G ⊓ fixing {x} := fun t =>
    mem_inf_fixing_singleton.2 ⟨mul_mem (inv_mem (hLG t)) (hFG t),
      show (L t).symm (F t x) = x by rw [h t, Homeomorph.symm_apply_apply]⟩
  have h2 := isotopicThrough_of_family (F := fun t => (L t)⁻¹ * F t) hM hMG
  have h3 : IsotopicThrough (G ⊓ fixing {x}) (L 1) (L 1) :=
    IsotopicThrough.refl (mem_inf_fixing_singleton.2 ⟨hLG 1, by rw [← h 1, h1]⟩)
  have h4 := (h3.mul h2).symm
  rw [hF0, hL0] at h4
  simpa using h4

end Homeomorph

namespace Surface

open Homeomorph (fixing IsotopicThrough)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J ∞ S]
  (o : Manifold.Orientation J S)

/-- A slide and its inverse depend continuously on their target. -/
theorem continuous_slide {P : Type*} [TopologicalSpace P] {a : S} (ha : J.IsInteriorPoint a)
    {b : P → S} (hb : Continuous b) (hmem : ∀ p, b p ∈ pushNhd o a) :
    Continuous (fun q : P × S => (slide o a (b q.1) : S ≃ₜ S) q.2) ∧
      Continuous (fun q : P × S => (slide o a (b q.1) : S ≃ₜ S).symm q.2) := by
  have hv : Continuous fun q : P × S => (extChartAt J a (b q.1) - extChartAt J a a, q.2) :=
    ((((continuousOn_extChartAt a).comp_continuous hb fun p => (hmem p).1).comp
      continuous_fst).sub continuous_const).prodMk continuous_snd
  exact ⟨(pushFamily_spec o ha).2.1.continuous.comp hv,
    (pushFamily_spec o ha).2.2.1.continuous.comp hv⟩

/-- A family of paths through interior points that is fine for a subdivision is tracked by a
continuous family of isotopies with continuous inverses. -/
theorem exists_tracking_of_subdivision {U : Type*} [TopologicalSpace U] {b : U × I → S}
    (hb : Continuous b) {t : ℕ → I} (ht0 : t 0 = 0) (ht : Monotone t) {a : ℕ → S}
    (ha : ∀ i, J.IsInteriorPoint (a i))
    (hsub : ∀ i u, ∀ s ∈ Icc (t i) (t (i + 1)), b (u, s) ∈ pushNhd o (a i)) (k : ℕ) :
    ∃ L : U × I → S ≃ₜ S, Continuous (fun q : (U × I) × S => L q.1 q.2) ∧
      Continuous (fun q : (U × I) × S => (L q.1).symm q.2) ∧
      (∀ p, L p ∈ diffeoGroup o ∅) ∧ (∀ u, L (u, 0) = 1) ∧
      ∀ u s, s ≤ t k → L (u, s) (b (u, 0)) = b (u, s) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, continuous_snd, continuous_snd, fun _ => one_mem _, fun _ => rfl,
      fun u s hs => ?_⟩
    rw [ht0] at hs
    rw [le_antisymm hs (bot_le : (0 : I) ≤ s)]
    rfl
  | succ k ih =>
    obtain ⟨L, hc, hc', hG, h0, hL⟩ := ih
    have htk : t k ≤ t (k + 1) := ht (Nat.le_succ k)
    let c : I → I := fun s => max (t k) (min (t (k + 1)) s)
    have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
    have hcm : ∀ s, c s ∈ Icc (t k) (t (k + 1)) := fun s =>
      ⟨le_max_left _ _, max_le htk (min_le_left _ _)⟩
    have hk : t k ∈ Icc (t k) (t (k + 1)) := left_mem_Icc.2 htk
    obtain ⟨hσ, hσ'⟩ := continuous_slide o (ha k) (b := fun p : U × I => b (p.1, c p.2))
      (hb.comp (continuous_fst.prodMk (hcc.comp continuous_snd)))
      fun p => hsub k p.1 _ (hcm p.2)
    obtain ⟨hρ, hρ'⟩ := continuous_slide o (ha k) (b := fun p : U × I => b (p.1, t k))
      (hb.comp (continuous_fst.prodMk continuous_const)) fun p => hsub k p.1 _ hk
    have hm : Continuous fun q : (U × I) × S => ((q.1.1, min q.1.2 (t k)), q.2) :=
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).min continuous_const)).prodMk continuous_snd
    refine ⟨fun p => (slide o (a k) (b (p.1, c p.2)) : S ≃ₜ S) *
      ((slide o (a k) (b (p.1, t k)) : S ≃ₜ S)⁻¹ * L (p.1, min p.2 (t k))), ?_, ?_,
      fun p => mul_mem (slide o _ _).2 (mul_mem (inv_mem (slide o _ _).2) (hG _)),
      fun u => ?_, fun u s hs => ?_⟩
    · exact hσ.comp (continuous_fst.prodMk (hρ'.comp (continuous_fst.prodMk (hc.comp hm))))
    · exact hc'.comp ((continuous_fst.comp hm).prodMk
        (hρ.comp (continuous_fst.prodMk hσ')))
    · have e : c 0 = t k := max_eq_left (le_trans (min_le_right _ _) bot_le)
      have e' : min (0 : I) (t k) = 0 := min_eq_left unitInterval.nonneg'
      simp only [e, e', h0, mul_one, mul_inv_cancel]
    · change (slide o (a k) (b (u, c s)) : S ≃ₜ S)
        ((slide o (a k) (b (u, t k)) : S ≃ₜ S).symm (L (u, min s (t k)) (b (u, 0)))) = b (u, s)
      rw [hL u _ (min_le_right _ _)]
      rcases le_total s (t k) with h | h
      · have e : c s = t k := max_eq_left (le_trans (min_le_right _ _) h)
        rw [e, min_eq_left h, Homeomorph.apply_symm_apply]
      · have e : c s = s := by simp only [c, min_eq_right hs, max_eq_right h]
        rw [e, min_eq_right h, slide_symm_apply o (ha k) (hsub k u _ hk),
          slide_apply_self o (ha k) (hsub k u _ ⟨h, hs⟩)]

/-- Every path through interior points is the track of its starting point under an isotopy through
diffeomorphisms fixing the boundary, continuous with continuous inverses. -/
theorem exists_tracking {α : I → S} (hα : Continuous α) (hi : ∀ s, J.IsInteriorPoint (α s)) :
    ∃ L : I → S ≃ₜ S, Continuous (fun q : I × S => L q.1 q.2) ∧
      Continuous (fun q : I × S => (L q.1).symm q.2) ∧
      (∀ s, L s ∈ diffeoGroup o ∅) ∧ L 0 = 1 ∧ ∀ s, L s (α 0) = α s := by
  obtain ⟨t, ht0, ht, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a : J.interior S => α ⁻¹' pushNhd o a)
    (fun a => (isOpen_pushNhd o _).preimage hα)
    fun s _ => mem_iUnion.2 ⟨⟨α s, hi s⟩, self_mem_pushNhd o _⟩
  choose a ha using hsub
  obtain ⟨L, hc, hc', hG, h0, hL⟩ := exists_tracking_of_subdivision o (U := Unit)
    (b := fun p => α p.2) (hα.comp continuous_snd) ht0 ht (a := fun i => (a i : S))
    (fun i => (a i).2) (fun i _ s hs => ha i hs) n
  have he : Continuous fun q : I × S => (((), q.1), q.2) := by fun_prop
  refine ⟨fun s => L ((), s), hc.comp he, hc'.comp he, fun s => hG _, h0 (), fun s => ?_⟩
  exact hL () s (by rw [hn n le_rfl]; exact unitInterval.le_one')

variable {o} {G : Subgroup (S ≃ₜ S)} {x : S}

/-- **Point pushing is well defined.** Two isotopies through `G` from the identity along which the
interior point `x` runs through homotopic loops end in members that are isotopic through the
members of `G` fixing `x`. -/
theorem isotopicThrough_fixing_of_homotopic_tracks (hle : diffeoGroup o ∅ ≤ G)
    (hint : ∀ f ∈ G, ∀ y, J.IsInteriorPoint y → J.IsInteriorPoint (f y))
    (hx : J.IsInteriorPoint x) {F F' : I → S ≃ₜ S}
    (hF : Continuous fun p : I × S => F p.1 p.2) (hFG : ∀ t, F t ∈ G) (hF0 : F 0 = 1)
    (hF' : Continuous fun p : I × S => F' p.1 p.2) (hFG' : ∀ t, F' t ∈ G) (hF0' : F' 0 = 1)
    {p p' : Path x x} (hp : ∀ t, p t = F t x) (hp' : ∀ t, p' t = F' t x) (h : p.Homotopic p') :
    IsotopicThrough (G ⊓ fixing {x}) (F 1) (F' 1) := by
  obtain ⟨P, P', hP, hP', ⟨K⟩⟩ := Manifold.exists_path_interior_homotopic hx
    (fun t => by rw [hp t]; exact hint _ (hFG t) x hx)
    (fun t => by rw [hp' t]; exact hint _ (hFG' t) x hx) h
  let b : I × I → S := fun q => (K q : S)
  have hb : Continuous b := continuous_subtype_val.comp K.continuous
  have hb0 : ∀ u, b (u, 0) = x := fun u => congrArg Subtype.val (K.source u)
  have hb1 : ∀ u, b (u, 1) = x := fun u => congrArg Subtype.val (K.target u)
  obtain ⟨t, ht0, ht, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun a : J.interior S => b ⁻¹' pushNhd o a)
    (fun a => (isOpen_pushNhd o _).preimage hb)
    fun q _ => mem_iUnion.2 ⟨⟨b q, (K q).2⟩, self_mem_pushNhd o _⟩
  choose a ha using hsub
  -- isotopies with tracks `b (0, ·)` and `b (t j, ·)` have isotopic ends
  have key : ∀ j, ∀ A B : I → S ≃ₜ S,
      (Continuous fun p : I × S => A p.1 p.2) → (∀ s, A s ∈ G) → A 0 = 1 →
      (∀ s, A s x = b (0, s)) →
      (Continuous fun p : I × S => B p.1 p.2) → (∀ s, B s ∈ G) → B 0 = 1 →
      (∀ s, B s x = b (t j, s)) → IsotopicThrough (G ⊓ fixing {x}) (A 1) (B 1) := by
    intro j
    induction j with
    | zero =>
      intro A B hA hAG hA0 hAx hB hBG hB0 hBx
      rw [ht0] at hBx
      obtain ⟨L, hL, hL', hLG, hL0, hLx⟩ := exists_tracking o
        (α := fun s => b (0, s)) (hb.comp (continuous_const.prodMk continuous_id))
        fun s => (K (0, s)).2
      simp only [hb0] at hLx
      exact (Homeomorph.isotopicThrough_fixing_of_eq_track hA hAG hA0 hL'
          (fun s => hle (hLG s)) hL0 (fun s => by rw [hAx, hLx]) (by rw [hAx, hb1])).trans
        (Homeomorph.isotopicThrough_fixing_of_eq_track hB hBG hB0 hL'
          (fun s => hle (hLG s)) hL0 (fun s => by rw [hBx, hLx]) (by rw [hBx, hb1])).symm
    | succ j ih =>
      intro A B hA hAG hA0 hAx hB hBG hB0 hBx
      let w : I → I := fun u => max (t j) (min (t (j + 1)) u)
      have htj : t j ≤ t (j + 1) := ht (Nat.le_succ j)
      have hhwm : ∀ u, w u ∈ Icc (t j) (t (j + 1)) := fun u =>
        ⟨le_max_left _ _, max_le htj (min_le_left _ _)⟩
      obtain ⟨L, hc, hc', hLG, hL0, hLx⟩ := exists_tracking_of_subdivision o (U := I)
        (b := fun q => b (w q.1, q.2)) (hb.comp
          (((continuous_const.max (continuous_const.min continuous_id)).comp
            continuous_fst).prodMk continuous_snd))
        ht0 ht (a := fun i => (a j i : S)) (fun i => (a j i).2)
        (fun i u s hs => ha j i ⟨hhwm u, hs⟩) n
      have hLx' : ∀ u s, L (u, s) x = b (w u, s) := fun u s => by
        have := hLx u s (by rw [hn n le_rfl]; exact unitInterval.le_one')
        rwa [hb0] at this
      have hw0 : w 0 = t j := max_eq_left (le_trans (min_le_right _ _) bot_le)
      have hw1 : w 1 = t (j + 1) := by
        simp only [w, min_eq_left (unitInterval.le_one' : t (j + 1) ≤ 1), max_eq_right htj]
      have hrow : ∀ u : I, Continuous fun q : I × S => ((u, q.1), q.2) := fun u => by fun_prop
      have hcol : Continuous fun q : I × S => (((q.1, 1) : I × I), q.2) := by fun_prop
      have hend := Homeomorph.isotopicThrough_of_family (G := G ⊓ fixing {x})
        (F := fun u => L (u, 1)) (hc.comp hcol)
        fun u => Homeomorph.mem_inf_fixing_singleton.2 ⟨hle (hLG _), by rw [hLx', hb1]⟩
      refine ((ih A (fun s => L (0, s)) hA hAG hA0 hAx (hc.comp (hrow 0))
        (fun s => hle (hLG _)) (hL0 0) fun s => by rw [hLx', hw0]).trans hend).trans ?_
      exact (Homeomorph.isotopicThrough_fixing_of_eq_track (L := fun s => L (1, s)) hB hBG hB0
        (hc'.comp (hrow 1))
        (fun s => hle (hLG _)) (hL0 1) (fun s => by rw [hBx, hLx', hw1])
        (by rw [hBx, hb1])).symm
  refine key n F F' hF hFG hF0 (fun s => ?_) hF' hFG' hF0' fun s => ?_
  · rw [← hp, ← hP]
    exact (congrArg Subtype.val (K.apply_zero s)).symm
  · rw [hn n le_rfl, ← hp', ← hP']
    exact (congrArg Subtype.val (K.apply_one s)).symm

/-- Every loop class at an interior point is the class of a loop through interior points. -/
theorem exists_interior_loop (hx : J.IsInteriorPoint x) (γ : FundamentalGroup S x) :
    ∃ q : Path x x, (∀ t, J.IsInteriorPoint (q t)) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = γ := by
  obtain ⟨p, rfl⟩ := FundamentalGroup.exists_fromPath_mk γ
  obtain ⟨q, hq, hqi⟩ := Manifold.exists_path_homotopic_isInteriorPoint hx p
  exact ⟨q, hqi, FundamentalGroup.fromPath_mk_eq_iff.2 hq⟩

/-- Every member of `G` is isotopic through `G` to one that fixes the interior point `x`. -/
theorem exists_fixing_isotopicThrough [PathConnectedSpace S] (hle : diffeoGroup o ∅ ≤ G)
    (hint : ∀ f ∈ G, ∀ y, J.IsInteriorPoint y → J.IsInteriorPoint (f y))
    (hx : J.IsInteriorPoint x) {f : S ≃ₜ S} (hf : f ∈ G) :
    ∃ g ∈ G ⊓ fixing {x}, IsotopicThrough G f g := by
  let c := PathConnectedSpace.somePath (f x) x
  obtain ⟨h, hh, hh0, hhx, hhi, hhK⟩ :=
    Manifold.exists_interiorPush hx (isCompact_range c.continuous)
  -- push the path into the interior, after moving `f x` along its own track
  let p₁ : Path (f x) (h (1, f x)) :=
    { toFun := fun s => h (s, f x)
      continuous_toFun := hh.comp (continuous_id.prodMk continuous_const)
      source' := hh0 _
      target' := rfl }
  let p₂ : Path (h (1, f x)) x :=
    { toFun := fun s => h (1, c s)
      continuous_toFun := hh.comp (continuous_const.prodMk c.continuous)
      source' := by rw [c.source]
      target' := by rw [c.target, hhx] }
  obtain ⟨L, hL, -, hLG, hL0, hLs⟩ := exists_tracking o (p₁.trans p₂).continuous fun s => by
    rw [Path.trans_apply]
    split_ifs
    · exact hhi _ _ (hint f hf x hx)
    · exact hhK _ (mem_range_self _)
  refine ⟨L 1 * f, Homeomorph.mem_inf_fixing_singleton.2 ⟨mul_mem (hle (hLG 1)) hf, ?_⟩, ?_⟩
  · have := hLs 1
    rw [(p₁.trans p₂).source, (p₁.trans p₂).target] at this
    exact this
  · have := (Homeomorph.isotopicThrough_of_family hL fun s => hle (hLG s)).mul
      (IsotopicThrough.refl hf)
    rwa [hL0, one_mul] at this

omit [FiniteDimensional ℝ E] [T2Space S] [IsManifold J ∞ S] [ChartedSpace H S] in
/-- A member fixing `x` that is isotopic to the identity through `G` is the end of an isotopy from
the identity along which `x` runs through a loop. -/
theorem exists_track_of_isotopicThrough_one {f : S ≃ₜ S} (h : IsotopicThrough G f 1)
    (hfx : f x = x) :
    ∃ F : I → S ≃ₜ S, Continuous (fun p : I × S => F p.1 p.2) ∧ (∀ t, F t ∈ G) ∧ F 0 = 1 ∧
      F 1 = f ∧ ∃ q : Path x x, ∀ t, q t = F t x := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
  choose F hFG hF using hK
  have hc : Continuous fun p : I × S => F p.1 p.2 := by
    simpa only [hF] using K.continuous
  have h0 : F 0 = 1 := Homeomorph.ext fun y => (hF 0 y).trans (hK0 y)
  have h1 : F 1 = f := Homeomorph.ext fun y => (hF 1 y).trans (hK1 y)
  exact ⟨F, hc, hFG, h0, h1,
    { toFun := fun t => F t x
      continuous_toFun := hc.comp (continuous_id.prodMk continuous_const)
      source' := by rw [h0]; rfl
      target' := by rw [h1, hfx] }, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [T2Space S] [IsManifold J ∞ S] [ChartedSpace H S] in
/-- If the end of an isotopy from the identity is isotopic to the identity through members fixing
`x`, then the class of the track of `x` lies in the centre of the fundamental group. -/
theorem fromPath_mem_center_of_isotopicThrough_one {F : I → S ≃ₜ S}
    (hF : Continuous fun p : I × S => F p.1 p.2) (hF0 : F 0 = 1) {q : Path x x}
    (hq : ∀ t, q t = F t x) (h : IsotopicThrough (G ⊓ fixing {x}) (F 1) 1) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈
      Subgroup.center (FundamentalGroup S x) := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h
  have hKx : ∀ t, K (t, x) = x := fun t => by
    obtain ⟨k, hk, hkK⟩ := hK t
    rw [← hkK, (Homeomorph.mem_inf_fixing_singleton.1 hk).2]
  let H₁ : (ContinuousMap.id S).Homotopy (F 1 : C(S, S)) :=
    { toFun := fun p => F p.1 p.2
      continuous_toFun := hF
      map_zero_left := fun y => by rw [hF0]; rfl
      map_one_left := fun _ => rfl }
  let H₂ : (F 1 : C(S, S)).Homotopy (ContinuousMap.id S) :=
    { toFun := K
      continuous_toFun := K.continuous
      map_zero_left := hK0
      map_one_left := hK1 }
  rw [Subgroup.mem_center_iff]
  intro γ
  obtain ⟨c, rfl⟩ := FundamentalGroup.exists_fromPath_mk γ
  let gc : Path x x :=
    (c.map (F 1).continuous).cast (by rw [← hq, q.target]) (by rw [← hq, q.target])
  have h1 : (c.trans q).Homotopic (q.trans gc) :=
    PointPush.homotopic_trans_track H₁ hq c fun _ => rfl
  have h2 : gc.Homotopic c :=
    PointPush.homotopic_map_of_homotopy_fixing H₂ hKx c (fun _ => rfl) (fun _ => rfl)
  rw [← FundamentalGroup.fromPath_mk_trans, ← FundamentalGroup.fromPath_mk_trans,
    FundamentalGroup.fromPath_mk_eq_iff]
  exact ((h1.trans ((Path.Homotopic.refl q).hcomp h2))).symm

end Surface

end
