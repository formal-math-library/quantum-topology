/-
Null families of recursively starlike sets can be shrunk.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.Squeeze
import Canon.Lemmas.TopologicalFour.Shrinking

/-!
# Shrinking null families of recursively starlike sets

Let `E' ⊆ E` be compact, `E'` squeezable, and let `ψ` be a map of an open neighbourhood of `E`
to a normed space which amounts to an open embedding of the neighbourhood with `E'` collapsed,
with `ψ '' E` star-convex.  Then `E` is squeezable, so every set with a finite filtration of this
kind starting from at most one point is squeezable.  A map whose nondegenerate fibres form a null
family of squeezable sets meets Bing's condition, also relative to a closed set that these fibres
miss, and therefore is near homeomorphisms which agree with it on that set.

* `TopologicalFour.IsSqueezable.of_collapse_chart`: one step of the filtration.
* `TopologicalFour.isSqueezable_of_filtration`: finite filtrations.
* `TopologicalFour.exists_homeomorph_shrink_of_null_squeezable`: Bing's condition, relative form.
* `TopologicalFour.exists_homeomorph_near_of_null_squeezable`: near homeomorphisms, relative form.
-/

open Metric Set Filter Topology

namespace TopologicalFour

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Composed with a collapse of `E'`, a map which embeds a neighbourhood with `E'` collapsed as an
open set becomes a chart. -/
theorem exists_chart_of_collapse [Nonempty X] {E' N : Set X} (hN : IsOpen N) (hE'N : E' ⊆ N) {ψ : X → F}
    (hψc : ContinuousOn ψ N) (hψE : ∀ x ∈ E', ∀ y ∈ E', ψ x = ψ y)
    (hψi : ∀ x ∈ N, ∀ y ∈ N, ψ x = ψ y → x = y ∨ x ∈ E' ∧ y ∈ E')
    (hψo : ∀ W ⊆ N, IsOpen W → (E' ⊆ W ∨ Disjoint E' W) → IsOpen (ψ '' W))
    {κ : X → X} (hκc : Continuous κ) (hκs : Function.Surjective κ)
    (hκE : ∀ x ∈ E', ∀ y ∈ E', κ x = κ y) (hκi : ∀ x y, κ x = κ y → x = y ∨ x ∈ E' ∧ y ∈ E') :
    ∃ e : OpenPartialHomeomorph X F, e.source = κ '' N ∧ ∀ x ∈ N, e (κ x) = ψ x := by
  classical
  have hκo : ∀ W, IsOpen W → (E' ⊆ W ∨ Disjoint E' W) → IsOpen (κ '' W) := by
    intro W hW hE'W
    have hcompl : κ '' W = (κ '' Wᶜ)ᶜ := by
      refine subset_antisymm ?_ ?_
      · rintro - ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        rcases hκi y x hyx with rfl | ⟨hy', hx'⟩
        · exact hy hx
        · rcases hE'W with h | h
          · exact hy (h hy')
          · exact disjoint_left.1 h hx' hx
      · intro z hz
        obtain ⟨x, rfl⟩ := hκs z
        exact ⟨x, by_contra fun hx => hz ⟨x, hx, rfl⟩, rfl⟩
    rw [hcompl]
    exact (hW.isClosed_compl.isCompact.image hκc).isClosed.isOpen_compl
  -- the two maps identify the same points
  have hiff : ∀ x ∈ N, ∀ y ∈ N, κ x = κ y ↔ ψ x = ψ y := fun x hx y hy => by
    constructor <;> intro h
    · rcases hκi x y h with rfl | ⟨h1, h2⟩
      · rfl
      · exact hψE x h1 y h2
    · rcases hψi x hx y hy h with rfl | ⟨h1, h2⟩
      · rfl
      · exact hκE x h1 y h2
  have key : ∀ x ∈ N, ψ (Function.invFunOn κ N (κ x)) = ψ x := fun x hx =>
    (hiff _ (Function.invFunOn_mem ⟨x, hx, rfl⟩) x hx).1 (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have key' : ∀ x ∈ N, κ (Function.invFunOn ψ N (ψ x)) = κ x := fun x hx =>
    (hiff _ (Function.invFunOn_mem ⟨x, hx, rfl⟩) x hx).2 (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  -- open saturated sets
  have hsat : ∀ W : Set X, (∀ x ∈ E', ∀ y ∈ E', x ∈ W → y ∈ W) →
      E' ⊆ N ∩ W ∨ Disjoint E' (N ∩ W) := by
    intro W hW
    by_cases h : ∃ x ∈ E', x ∈ W
    · obtain ⟨x, hx, hxW⟩ := h
      exact Or.inl fun y hy => ⟨hE'N hy, hW x hx y hy hxW⟩
    · exact Or.inr (disjoint_left.2 fun x hx hx' => h ⟨x, hx, hx'.2⟩)
  have hsrc : IsOpen (κ '' N) := hκo N hN (Or.inl hE'N)
  have htgt : IsOpen (ψ '' N) := hψo N subset_rfl hN (Or.inl hE'N)
  refine ⟨{
    toFun := fun z => ψ (Function.invFunOn κ N z)
    invFun := fun w => κ (Function.invFunOn ψ N w)
    source := κ '' N
    target := ψ '' N
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    open_source := hsrc
    open_target := htgt }, rfl, key⟩
  · rintro - ⟨x, hx, rfl⟩
    exact ⟨x, hx, (key x hx).symm⟩
  · rintro - ⟨x, hx, rfl⟩
    exact ⟨x, hx, (key' x hx).symm⟩
  · rintro - ⟨x, hx, rfl⟩
    simp only [key x hx, key' x hx]
  · rintro - ⟨x, hx, rfl⟩
    simp only [key' x hx, key x hx]
  · refine (continuousOn_open_iff hsrc).2 fun O hO => ?_
    have : κ '' N ∩ (fun z => ψ (Function.invFunOn κ N z)) ⁻¹' O = κ '' (N ∩ ψ ⁻¹' O) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        rw [mem_preimage, key x hx] at hz
        exact ⟨x, ⟨hx, hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxO⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hx, by rw [mem_preimage, key x hx]; exact hxO⟩
    exact this ▸ hκo _ (hψc.isOpen_inter_preimage hN hO) (hsat (ψ ⁻¹' O) fun x hx y hy h => by
      rwa [mem_preimage, hψE y hy x hx])
  · refine (continuousOn_open_iff htgt).2 fun O hO => ?_
    have : ψ '' N ∩ (fun w => κ (Function.invFunOn ψ N w)) ⁻¹' O = ψ '' (N ∩ κ ⁻¹' O) := by
      ext w
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        rw [mem_preimage, key' x hx] at hz
        exact ⟨x, ⟨hx, hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxO⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hx, by rw [mem_preimage, key' x hx]; exact hxO⟩
    exact this ▸ hψo _ inter_subset_left (hN.inter (hO.preimage hκc)) (hsat (κ ⁻¹' O) fun x hx y hy h => by
      rwa [mem_preimage, hκE y hy x hx])

/-- One step of a filtration: a set that becomes star-convex in a chart once a squeezable subset
is collapsed is squeezable. -/
theorem IsSqueezable.of_collapse_chart [ProperSpace F] {E E' : Set X} (hE' : IsSqueezable E')
    (hE'c : IsCompact E') (hEc : IsCompact E) (hsub : E' ⊆ E) {N : Set X} (hN : IsOpen N)
    (hEN : E ⊆ N) {ψ : X → F} (hψc : ContinuousOn ψ N)
    (hψE : ∀ x ∈ E', ∀ y ∈ E', ψ x = ψ y)
    (hψi : ∀ x ∈ N, ∀ y ∈ N, ψ x = ψ y → x = y ∨ x ∈ E' ∧ y ∈ E')
    (hψo : ∀ W ⊆ N, IsOpen W → (E' ⊆ W ∨ Disjoint E' W) → IsOpen (ψ '' W))
    {c : F} (hstar : StarConvex ℝ c (ψ '' E)) : IsSqueezable E := by
  rcases isEmpty_or_nonempty X with h | h
  · exact isSqueezable_of_subsingleton fun x _ => h.elim' x
  intro V hV hEV ε hε D hDc hDd hDn
  obtain ⟨κ, S₁, hS₁, hS₁V, hκc, hκs, hκfix, hκS, hκE, hκi, hκB, hκlim⟩ :=
    hE'.exists_collapse hE'c hV (hsub.trans hEV) (half_pos hε) hDc
      (fun B hB => (hDd B hB).mono_right hsub) hDn
  obtain ⟨e, hesrc, he⟩ := exists_chart_of_collapse hN (hsub.trans hEN) hψc hψE hψi hψo hκc hκs
    hκE hκi
  have hκV : κ '' E ⊆ V := by
    rintro - ⟨x, hx, rfl⟩
    by_cases hxS : x ∈ S₁
    · exact hS₁V (hκS x hxS)
    · exact (hκfix x hxS).symm ▸ hEV hx
  have himg : e '' (κ '' E) = ψ '' E := by
    rw [image_image]; exact image_congr fun x hx => he x (hEN hx)
  obtain ⟨H, S₂, hS₂, hS₂V, hHfix, hHE, hHB⟩ := isSqueezable_of_starConvex
    (hEc.image hκc) e (hesrc ▸ image_mono hEN) (himg ▸ hstar) V hV hκV (ε / 4) (by positivity)
    (Set.image κ '' D) (forall_mem_image.2 fun B hB => (hDc B hB).image hκc)
    (forall_mem_image.2 fun B hB => by
      rw [disjoint_left]
      rintro - ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      rcases hκi y x hyx with rfl | ⟨-, hx'⟩
      · exact disjoint_left.1 (hDd B hB) hx hy
      · exact disjoint_left.1 (hDd B hB) hx (hsub hx'))
    (fun δ hδ => finite_setOf_image_lt_diam hκc hDn hδ)
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous H.continuous) (ε / 8) (by positivity)
  obtain ⟨h, hfix, hclose⟩ := hκlim η hη
  have hd : ∀ x, dist (H (h x)) (H (κ x)) ≤ ε / 8 := fun x => (hmod (hclose x)).le
  have hpert : ∀ A : Set X, diam (H '' (κ '' A)) ≤ ε / 2 → diam ((h.trans H) '' A) ≤ ε := by
    intro A hA
    refine diam_le_of_forall_dist_le hε.le ?_
    rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
    have h1 := (dist_le_diam_of_mem (Bornology.IsBounded.all _)
      (mem_image_of_mem H (mem_image_of_mem κ hx))
      (mem_image_of_mem H (mem_image_of_mem κ hy))).trans hA
    have h2 := dist_triangle4 (H (h x)) (H (κ x)) (H (κ y)) (H (h y))
    rw [dist_comm (H (κ y)) (H (h y))] at h2
    simp only [Homeomorph.trans_apply]
    linarith [hd x, hd y]
  refine ⟨h.trans H, S₁ ∪ S₂, hS₁.union hS₂, union_subset hS₁V hS₂V, fun x hx => ?_,
    hpert E (hHE.trans (by linarith)), fun B hB hBS => hpert B ?_⟩
  · simp only [mem_union, not_or] at hx
    simp [hfix x hx.1, hHfix x hx.2]
  by_cases h2 : (κ '' B ∩ S₂).Nonempty
  · exact (hHB _ (mem_image_of_mem _ hB) h2).trans (by linarith)
  rw [(EqOn.image_eq (f₂ := id) fun z hz => hHfix z fun hs => h2 ⟨z, hz, hs⟩).trans (image_id _)]
  refine hκB B hB (by_contra fun h1 => ?_)
  obtain ⟨x, hxB, hx | hx⟩ := hBS
  · exact h1 ⟨x, hxB, hx⟩
  · exact h2 ⟨x, ⟨x, hxB, hκfix x fun hs => h1 ⟨x, hxB, hs⟩⟩, hx⟩

/-- A compact set with a finite filtration starting from at most one point, each step becoming
star-convex in a chart once the previous one is collapsed, is squeezable. -/
theorem isSqueezable_of_filtration [ProperSpace F] (n : ℕ) (E : ℕ → Set X)
    (hE0 : (E 0).Subsingleton) (hc : ∀ i ≤ n, IsCompact (E i))
    (hstep : ∀ i < n, E i ⊆ E (i + 1) ∧ ∃ (N : Set X) (ψ : X → F) (c : F), IsOpen N ∧
      E (i + 1) ⊆ N ∧ ContinuousOn ψ N ∧ (∀ x ∈ E i, ∀ y ∈ E i, ψ x = ψ y) ∧
      (∀ x ∈ N, ∀ y ∈ N, ψ x = ψ y → x = y ∨ x ∈ E i ∧ y ∈ E i) ∧
      (∀ W ⊆ N, IsOpen W → (E i ⊆ W ∨ Disjoint (E i) W) → IsOpen (ψ '' W)) ∧
      StarConvex ℝ c (ψ '' E (i + 1))) :
    IsSqueezable (E n) := by
  induction n with
  | zero => exact isSqueezable_of_subsingleton hE0
  | succ n ih =>
    obtain ⟨hsub, N, ψ, c, hN, hEN, hψc, hψE, hψi, hψo, hstar⟩ := hstep n n.lt_succ_self
    exact (ih (fun i hi => hc i (hi.trans n.le_succ))
      fun i hi => hstep i (hi.trans n.lt_succ_self)).of_collapse_chart (hc n n.le_succ)
      (hc (n + 1) le_rfl) hsub hN hEN hψc hψE hψi hψo hstar

variable {Y : Type*} [MetricSpace Y]

/-- A map whose nondegenerate fibres form a null family of squeezable sets missing a closed set
`A` meets Bing's condition by homeomorphisms that fix `A` pointwise. -/
theorem exists_homeomorph_shrink_of_null_squeezable {f : X → Y} (hf : Continuous f)
    (hnull : ∀ δ > (0 : ℝ), {y : Y | δ < diam (f ⁻¹' {y})}.Finite)
    (hsq : ∀ y, (f ⁻¹' {y}).Nontrivial → IsSqueezable (f ⁻¹' {y}))
    {A : Set X} (hA : IsClosed A) (hAd : ∀ y, (f ⁻¹' {y}).Nontrivial → Disjoint A (f ⁻¹' {y}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x ∈ A, h x = x) ∧ (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε := by
  classical
  set P : Y → Set X := fun y => f ⁻¹' {y} with hP
  set ε' := ε / 2 with hε'
  have hε'0 : 0 < ε' := half_pos hε
  set big := (hnull ε' hε'0).toFinset
  have hbig : ∀ {y}, y ∈ big ↔ ε' < diam (P y) := by simp [big, hP]
  obtain ⟨ρ, hρ, hρε, hsep⟩ : ∃ ρ > 0, ρ ≤ ε' ∧
      ∀ y ∈ big, ∀ z ∈ big, y ≠ z → Disjoint (ball y ρ) (ball z ρ) := by
    obtain ⟨d, hd0, hd⟩ : ∃ d > (0 : ℝ), ∀ p ∈ big.offDiag, d ≤ dist p.1 p.2 := by
      rcases big.offDiag.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p => dist p.1 p.2) h
        exact ⟨_, dist_pos.2 (Finset.mem_offDiag.1 hp).2.2, hmin⟩
    exact ⟨min ε' (d / 2), by positivity, min_le_left _ _, fun y hy z hz hyz => ball_disjoint_ball
      (by linarith [hd (y, z) (Finset.mem_offDiag.2 ⟨hy, hz, hyz⟩), min_le_right ε' (d / 2)])⟩
  have step : ∀ y, y ∈ big → ∃ (H : X ≃ₜ X) (S : Set X), S ⊆ f ⁻¹' ball y ρ ∩ Aᶜ ∧
      (∀ x, x ∉ S → H x = x) ∧ diam (H '' P y) ≤ ε' ∧
      ∀ z, z ≠ y → (P z ∩ S).Nonempty → diam (H '' P z) ≤ ε' := by
    intro y hy
    have hnt : (P y).Nontrivial := not_subsingleton_iff.1 fun h =>
      hε'0.not_gt ((hbig.1 hy).trans_eq (diam_subsingleton h))
    obtain ⟨H, S, -, hS, hfix, hE, hB⟩ := hsq y hnt _
      ((isOpen_ball.preimage hf).inter hA.isOpen_compl)
      (fun x hx => ⟨by rw [mem_preimage, mem_singleton_iff.1 hx]; exact mem_ball_self hρ,
        fun hxA => disjoint_left.1 (hAd y hnt) hxA hx⟩)
      ε' hε'0 (P '' {z | z ≠ y})
      (forall_mem_image.2 fun z _ => (isClosed_singleton.preimage hf).isCompact)
      (forall_mem_image.2 fun z hz => (disjoint_singleton.2 hz).preimage f)
      (fun δ hδ => ((hnull δ hδ).image P).subset <| by
        rintro - ⟨⟨z, -, rfl⟩, hz⟩
        exact ⟨z, hz, rfl⟩)
    exact ⟨H, S, hS, hfix, hE, fun z hz => hB _ (mem_image_of_mem P hz)⟩
  choose! H S hSV hfix hHy hHz using step
  have hkeep : ∀ y ∈ big, ∀ x, x ∈ S y → H y x ∈ S y := fun y hy x hx =>
    apply_mem_of_fixed_outside _ (hfix y hy) hx
  -- the disjointly supported composite
  obtain ⟨h, hon, hoff⟩ : ∃ h : X ≃ₜ X, (∀ y ∈ big, ∀ x, f x ∈ ball y ρ → h x = H y x) ∧
      ∀ x, (∀ y ∈ big, x ∉ S y) → h x = x := by
    suffices ∀ T : Finset Y, T ⊆ big → ∃ h : X ≃ₜ X,
        (∀ y ∈ T, ∀ x, f x ∈ ball y ρ → h x = H y x) ∧ ∀ x, (∀ y ∈ T, x ∉ S y) → h x = x from
      this big subset_rfl
    intro T
    induction T using Finset.induction with
    | empty => exact fun _ => ⟨Homeomorph.refl X, by simp, fun _ _ => rfl⟩
    | @insert y T hyT ih =>
      intro hT
      rw [Finset.insert_subset_iff] at hT
      obtain ⟨g, hgon, hgoff⟩ := ih hT.2
      have hout : ∀ z ∈ big, ∀ w ∈ big, z ≠ w → ∀ x, f x ∈ ball z ρ → x ∉ S w :=
        fun z hz w hw hzw x hx hxS =>
          disjoint_left.1 (hsep z hz w hw hzw) hx (hSV w hw hxS).1
      refine ⟨(H y).trans g, fun z hz x hx => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hz with rfl | hzT
        · have hx' : f (H z x) ∈ ball z ρ := by
            by_cases hxS : x ∈ S z
            · exact (hSV z hT.1 (hkeep z hT.1 x hxS)).1
            · rwa [hfix z hT.1 x hxS]
          exact hgoff _ fun w hw => hout z hT.1 w (hT.2 hw) (fun e => hyT (e ▸ hw)) _ hx'
        · simp [hfix y hT.1 x (hout z (hT.2 hzT) y hT.1 (fun e => hyT (e ▸ hzT)) x hx),
            hgon z hzT x hx]
      · simp [hfix y hT.1 x (hx y (Finset.mem_insert_self y T)),
          hgoff x fun z hz => hx z (Finset.mem_insert_of_mem hz)]
  refine ⟨h, fun x hx => hoff x fun y hy hxS => (hSV y hy hxS).2 hx, fun x => ?_, fun z => ?_⟩
  · by_cases hxS : ∀ y ∈ big, x ∉ S y
    · rw [hoff x hxS, dist_self]; exact hε
    push Not at hxS
    obtain ⟨y, hy, hx⟩ := hxS
    have h1 := mem_ball.1 (hSV y hy hx).1
    have h2 := mem_ball.1 (hSV y hy (hkeep y hy x hx)).1
    rw [hon y hy x (hSV y hy hx).1]
    linarith [dist_triangle_right (f (H y x)) (f x) y]
  refine lt_of_le_of_lt (?_ : _ ≤ ε') (half_lt_self hε)
  by_cases hz : ∃ y ∈ big, z ∈ ball y ρ
  · obtain ⟨y, hy, hzy⟩ := hz
    rw [show h '' (f ⁻¹' {z}) = H y '' P z from
      image_congr fun x hx => hon y hy x (by rwa [mem_singleton_iff.1 hx])]
    rcases eq_or_ne z y with rfl | hne
    · exact hHy z hy
    by_cases hS : (P z ∩ S y).Nonempty
    · exact hHz y hy z hne hS
    rw [(EqOn.image_eq (f₂ := id) fun x hx => hfix y hy x fun hs => hS ⟨x, hx, hs⟩).trans
      (image_id _)]
    exact not_lt.1 fun hlt => disjoint_left.1 (hsep z (hbig.2 hlt) y hy hne) (mem_ball_self hρ) hzy
  · rw [(EqOn.image_eq (f₁ := ⇑h) (f₂ := id) (s := f ⁻¹' {z}) fun x hx => hoff x fun y hy hs =>
      hz ⟨y, hy, (mem_singleton_iff.1 hx : f x = z) ▸ (hSV y hy hs).1⟩).trans (image_id _)]
    exact not_lt.1 fun hlt => hz ⟨z, hbig.2 hlt, mem_ball_self hρ⟩

/-- A surjection whose nondegenerate fibres form a null family of squeezable sets missing a closed
set is as near as one likes to homeomorphisms that agree with it on the closed set. -/
theorem exists_homeomorph_near_of_null_squeezable {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) (hnull : ∀ δ > (0 : ℝ), {y : Y | δ < diam (f ⁻¹' {y})}.Finite)
    (hsq : ∀ y, (f ⁻¹' {y}).Nontrivial → IsSqueezable (f ⁻¹' {y}))
    {A : Set X} (hA : IsClosed A) (hAd : ∀ y, (f ⁻¹' {y}).Nontrivial → Disjoint A (f ⁻¹' {y}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, EqOn g f A ∧ ∀ x, dist (g x) (f x) < ε := by
  have : CompactSpace Y := ⟨by simpa [hs.range_eq] using isCompact_range hf⟩
  exact exists_homeomorph_eqOn_of_forall_exists_shrinking hf hs
    (fun δ hδ => exists_homeomorph_shrink_of_null_squeezable hf hnull hsq hA hAd hδ) hε

end TopologicalFour
