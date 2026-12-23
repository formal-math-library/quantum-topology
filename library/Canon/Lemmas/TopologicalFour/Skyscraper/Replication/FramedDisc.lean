/-
A flat framed disc from local models at all but countably many singular values.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.BallToBall.Replication
import Canon.Lemmas.TopologicalFour.Skyscraper.Replication.Box

/-!
# The flat framed disc

A map of a compact space onto the bidisc with countably many singular values inside, nowhere
dense, each outside a closed set modelled on a map of a ball, gives an embedded box
around a horizontal disc with the values of the map on its boundary: the replication theorem
applies to the restriction over the box.

* `TopologicalFour.Skyscraper.isModel_restrict`: models pass to the restriction over a box.
* `TopologicalFour.Skyscraper.exists_framedDisc_of_models`: the disc.
-/

open Metric Set Function
open scoped Topology

namespace TopologicalFour.Skyscraper

open BallToBall (IsBallMap IsModel over)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {W : Type*}
  [NormedAddCommGroup W] {X : Type*} [MetricSpace X]

/-- A model at a value inside the box gives one for the restriction over the box, read in the
coordinates of the box. -/
theorem isModel_restrict [FiniteDimensional ℝ E'] {f : X → W} (L : W ≃ₜ W)
    {g : {x : X // ‖L.symm (f x)‖ ≤ 1} → closedBall (0 : W) 1}
    (hg : ∀ x, (g x : W) = L.symm (f x.1)) {y : closedBall (0 : W) 1} (hy : ‖(y : W)‖ < 1)
    {φ : E' → E'} {z : E'} {r : ℝ} {a : E' → X} {c : E' → W} (hφ : IsBallMap φ)
    (h : IsModel φ {p : X × W | f p.1 = p.2} (L y) z r a c) :
    ∃ (r' : ℝ) (a' : E' → {x : X // ‖L.symm (f x)‖ ≤ 1}) (c' : E' → closedBall (0 : W) 1),
      IsModel φ {p | g p.1 = p.2} y z r' a' c' := by
  have hV : L '' ball 0 1 ∈ 𝓝 (L y) :=
    (L.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem L (mem_ball_zero_iff.2 hy))
  obtain ⟨r', hr, hcV⟩ := h.exists_mono hφ hV
  have hc1 : ∀ q ∈ closedBall z r', ‖L.symm (c q)‖ < 1 := fun q hq => by
    obtain ⟨v, hv, e⟩ := hcV (mem_image_of_mem c hq)
    rw [← e, L.symm_apply_apply]
    exact mem_ball_zero_iff.1 hv
  have ha1 : ∀ m ∈ over φ (closedBall z r'), ‖L.symm (f (a m))‖ ≤ 1 := fun m hm => by
    rw [show f (a m) = c (φ m) from hr.mem m hm]
    exact (hc1 _ hm.2).le
  have : Nonempty (closedBall (0 : W) 1) := ⟨y⟩
  have : Nonempty {x : X // ‖L.symm (f x)‖ ≤ 1} := by
    have hz := hr.mem_singular
    by_contra hne
    refine hz fun m hm n hn => absurd ⟨⟨a m, ha1 m ⟨hm.1, ?_⟩⟩⟩ hne
    rw [mem_preimage, show φ m = z from hm.2]
    exact mem_closedBall_self hr.pos.le
  let ρX : X → {x : X // ‖L.symm (f x)‖ ≤ 1} := invFun Subtype.val
  let ρW : W → closedBall (0 : W) 1 := invFun Subtype.val
  have hρX : ∀ {x}, ‖L.symm (f x)‖ ≤ 1 → (ρX x : X) = x := fun {x} hx =>
    invFun_eq ⟨(⟨x, hx⟩ : {x : X // ‖L.symm (f x)‖ ≤ 1}), rfl⟩
  have hρW : ∀ {w}, ‖w‖ ≤ 1 → (ρW w : W) = w := fun {w} hw =>
    invFun_eq ⟨(⟨w, mem_closedBall_zero_iff.2 hw⟩ : closedBall (0 : W) 1), rfl⟩
  set a' := ρX ∘ a with ha'
  set c' := ρW ∘ L.symm ∘ c with hc'
  have hav : ∀ m ∈ over φ (closedBall z r'), (a' m : X) = a m := fun m hm => hρX (ha1 m hm)
  have hcv : ∀ q ∈ closedBall z r', (c' q : W) = L.symm (c q) := fun q hq => hρW (hc1 q hq).le
  have hover : over φ (ball z r') ⊆ over φ (closedBall z r') := fun m hm =>
    ⟨hm.1, ball_subset_closedBall hm.2⟩
  refine ⟨r', a', c', ⟨hr.pos, hr.mem_singular, hr.subset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hr.continuousOn_a.congr hav)
  · exact fun m hm n hn e => hr.injOn_a hm hn (by rw [← hav m hm, ← hav n hn, e])
  · have : a' '' over φ (ball z r') = Subtype.val ⁻¹' (a '' over φ (ball z r')) := by
      ext x
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨m, hm, (hav m (hover hm)).symm⟩
      · rintro ⟨m, hm, e⟩
        exact ⟨m, hm, Subtype.ext ((hav m (hover hm)).trans e)⟩
    rw [this]
    exact hr.isOpen_a.preimage continuous_subtype_val
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((L.symm.continuous.comp_continuousOn hr.continuousOn_c).congr hcv)
  · exact fun q hq q' hq' e =>
      hr.injOn_c hq hq' (L.symm.injective (by rw [← hcv q hq, ← hcv q' hq', e]))
  · have : c' '' ball z r' = Subtype.val ⁻¹' (L.symm '' (c '' ball z r')) := by
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨c q, mem_image_of_mem c hq, (hcv q (ball_subset_closedBall hq)).symm⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, e⟩
        exact ⟨q, hq, Subtype.ext ((hcv q (ball_subset_closedBall hq)).trans e)⟩
    rw [this]
    exact (L.symm.isOpenMap _ hr.isOpen_c).preimage continuous_subtype_val
  · exact Subtype.ext (by rw [hcv z (mem_closedBall_self hr.pos.le), hr.center,
      L.symm_apply_apply])
  · intro m hm
    refine Subtype.ext ?_
    rw [hg, hcv _ hm.2, hav m hm, show f (a m) = c (φ m) from hr.mem m hm]
  · rintro ⟨x, v⟩ (hxv : g x = v) hside
    obtain ⟨m, hm, e⟩ := hr.eq_of_mem ((x : X), f x) rfl (by
      refine hside.imp ?_ ?_
      · rintro ⟨m, hm, rfl⟩
        exact ⟨m, hm, (hav m hm).symm⟩
      · rintro ⟨q, hq, e : c' q = v⟩
        refine ⟨q, hq, L.symm.injective ?_⟩
        rw [← hcv q hq, e, ← hxv, hg])
    rw [Prod.mk.injEq] at e
    refine ⟨m, hm, Prod.ext (Subtype.ext (e.1.trans (hav m hm).symm)) (Subtype.ext ?_)⟩
    rw [← hxv, hg, hcv _ hm.2, e.2]

variable {E₁ : Type*} [NormedAddCommGroup E₁] [ProperSpace E₁] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

variable (E') in
/-- A map of a compact space onto the bidisc whose singular values are countable, inside and
nowhere dense, and modelled on maps of a ball off a closed set, gives around each horizontal disc
missing that set a box that embeds with the values of the map on its
boundary and with open interior. -/
theorem exists_framedDisc_of_models [FiniteDimensional ℝ E'] [CompactSpace X] {f : X → E₁ × E}
    (hf : Continuous f) {F S : Set (E₁ × E)} (hsurj : ∀ z : E₁ × E, ‖z‖ ≤ 1 → ∃ x, f x = z)
    {p : E} (hp : ‖p‖ < 1) (hpF : p ∉ Prod.snd '' F) (hF : IsCompact F) (hSc : S.Countable)
    (hSd : IsNowhereDense S)
    (hSb : ∀ z ∈ S, ‖z‖ < 1) (hinj : ∀ x y, f x = f y → f x ∉ S → x = y)
    (hmodel : ∀ v ∉ F, ¬ (f ⁻¹' {v}).Subsingleton →
      ∃ (φ : E' → E') (z : E') (r : ℝ) (a : E' → X) (c : E' → E₁ × E),
        IsBallMap φ ∧ IsModel φ {p : X × (E₁ × E) | f p.1 = p.2} v z r a c) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ‖p‖ + ρ < 1 ∧
      ∃ Φ : closedBall (0 : E₁ × E) 1 → X, Topology.IsEmbedding Φ ∧
        range Φ = f ⁻¹' (closedBall (0 : E₁) 1 ×ˢ closedBall p ρ) ∧
        (∀ z : closedBall (0 : E₁ × E) 1, ‖(z : E₁ × E)‖ = 1 →
          f (Φ z) = boxChart p hρ.ne' z) ∧
        IsOpen (Φ '' {z : closedBall (0 : E₁ × E) 1 | ‖(z : E₁ × E)‖ < 1}) := by
  refine exists_framedDisc_of_replication hf hsurj hp hpF hF hSc hSd hSb hinj
    fun ρ hρ hpF g hg hgc hgs S' hS'c _ hS'b _ hgi => ?_
  have : CompactSpace {x : X // ‖(boxChart (E₁ := E₁) p hρ.ne').symm (f x)‖ ≤ 1} :=
    isCompact_iff_compactSpace.1 (isClosed_le
      ((boxChart (E₁ := E₁) p hρ.ne').symm.continuous.comp hf).norm continuous_const).isCompact
  have : CompactSpace (closedBall (0 : E₁ × E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hsing : ∀ v : closedBall (0 : E₁ × E) 1, ¬ (g ⁻¹' {v}).Subsingleton →
      (v : E₁ × E) ∈ S' := fun v hv => by
    by_contra hvS
    refine hv fun x (hx : g x = v) y (hy : g y = v) => hgi x y (hx.trans hy.symm) ?_
    rwa [hx]
  obtain ⟨e, -, he⟩ := BallToBall.exists_homeomorph_dist_lt E' hgc hgs
    (F := Subtype.val ⁻¹' sphere (0 : E₁ × E) 1) (isClosed_sphere.preimage continuous_subtype_val)
    (fun v hv => not_not.1 fun hns =>
      (hS'b _ (hsing v hns)).ne (mem_sphere_zero_iff_norm.1 hv))
    ((hS'c.preimage Subtype.val_injective).mono fun v hv => hsing v hv)
    (fun v hv => by
      have hfib : ¬ (f ⁻¹' {boxChart p hρ.ne' v}).Subsingleton := fun hs => hv
        fun x (hx : g x = v) y (hy : g y = v) => Subtype.ext (hs
          (show f x.1 = boxChart p hρ.ne' v by rw [← hx, hg, Homeomorph.apply_symm_apply])
          (show f y.1 = boxChart p hρ.ne' v by rw [← hy, hg, Homeomorph.apply_symm_apply]))
      obtain ⟨φ, z, r, a, c, hφ, hm⟩ :=
        hmodel _ (hpF _ (mem_closedBall_zero_iff.1 v.2)) hfib
      obtain ⟨r', a', c', h'⟩ := isModel_restrict _ hg (hS'b _ (hsing v hv)) hφ hm
      exact ⟨φ, z, r', a', c', hφ, h'⟩) one_pos
  exact ⟨e, fun x hx => he x (mem_sphere_zero_iff_norm.2 hx)⟩

end TopologicalFour.Skyscraper
