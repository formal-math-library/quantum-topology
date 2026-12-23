/-
The word of a tangle diagram read in a window is carried along by maps of the diagram that
preserve its levels, and it depends only on the oriented image of the tangle in the window.
-/
import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.GraphDiagram
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Transport of the word of a diagram, level by level

The word `TangleB.IsWordIn` that a tangle diagram reads in a window records the nodes of the
diagram level by level. A map of points with velocities that carries every level of the window
of one diagram to a level of another, in the same order, with the same directions and the same
order of the slopes at the crossings, carries the word along if it carries turning points to
turning points.

* `TangleB.IsLevelMap T T' Φ X z z'`: the map `Φ` of points with velocities carries the level `z`
  of the diagram of `T` to the level `z'` of the diagram of `T'`.
* `TangleB.IsWordIn.of_isLevelMap`: a family of level maps transports the word of a window.
* `TangleB.IsTurn.of_orientedCarrier`: a turning point is seen on the oriented image near it.
* `TangleB.IsWordIn.of_orientedCarrier`: if the oriented image of `S` at the heights of a window
  is that of `T`, moved up by `d`, then `S` reads the word of `T` in the moved window.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Maps of a level of a diagram -/

/-- `T.IsLevelMap T' Φ X z z'`: the map `Φ` of points with velocities carries the level `z` of
the diagram of `T` to the level `z'` of the diagram of `T'`. It maps the points of `T` at the
height `z`, with their velocities, onto those of `T'` at the height `z'`, moves the point
`(x, y, z)` to `(X x, y, z')`, where `X` is strictly increasing, multiplies the vertical velocity
by a positive number, and changes the slopes `dx / dz` of the branches over one point of the
plane by one increasing affine map. -/
structure IsLevelMap {a' c' : ℕ} (T : TangleB a c) (T' : TangleB a' c')
    (Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (X : ℝ → ℝ) (z z' : ℝ) :
    Prop where
  strictMono : StrictMono X
  mem_jets_iff : ∀ j', j' ∈ T'.jets ∧ j'.1.2.2 = z' ↔ ∃ j ∈ T.jets, j.1.2.2 = z ∧ Φ j = j'
  fst_eq : ∀ j ∈ T.jets, j.1.2.2 = z → (Φ j).1 = (X j.1.1, j.1.2.1, z')
  vert : ∀ j ∈ T.jets, j.1.2.2 = z → ∃ k : ℝ, 0 < k ∧ (Φ j).2.2.2 = k * j.2.2.2
  slope : ∀ x : ℝ, ∃ A B : ℝ, 0 < A ∧ ∀ j ∈ T.jets, proj j.1 = (x, z) → j.2.2.2 ≠ 0 →
    (Φ j).2.1 / (Φ j).2.2.2 = A * (j.2.1 / j.2.2.2) + B

section LevelMap

variable {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
  {Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {X : ℝ → ℝ} {z z' : ℝ}

/-- The image of a point of the level of `T`, with its velocity, is a point of `T'` with its
velocity. -/
theorem IsLevelMap.mem_jets (h : T.IsLevelMap T' Φ X z z') {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (hz : j.1.2.2 = z) : Φ j ∈ T'.jets :=
  ((h.mem_jets_iff _).2 ⟨j, hj, hz, rfl⟩).1

/-- The image of a point of `T` over `(x, z)` lies over `(X x, z')`. -/
theorem IsLevelMap.proj_eq (h : T.IsLevelMap T' Φ X z z') {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) {x : ℝ} (hq : proj j.1 = (x, z)) : proj (Φ j).1 = (X x, z') := by
  have h1 : j.1.1 = x := congrArg Prod.fst hq
  have h2 : j.1.2.2 = z := congrArg Prod.snd hq
  rw [h.fst_eq j hj h2, ← h1]
  rfl

/-- A point of `T'` over `(X x, z')` is the image of a point of `T` over `(x, z)`. -/
theorem IsLevelMap.exists_of_proj_eq (h : T.IsLevelMap T' Φ X z z')
    {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj' : j' ∈ T'.jets) {x : ℝ}
    (hq : proj j'.1 = (X x, z')) : ∃ j ∈ T.jets, proj j.1 = (x, z) ∧ Φ j = j' := by
  obtain ⟨j, hj, hz, rfl⟩ := (h.mem_jets_iff j').1 ⟨hj', congrArg Prod.snd hq⟩
  refine ⟨j, hj, ?_, rfl⟩
  rw [h.fst_eq j hj hz] at hq
  exact Prod.ext (h.strictMono.injective (congrArg Prod.fst hq)) hz

/-- The sign of the vertical velocity of a point of the level is that of its image. -/
theorem IsLevelMap.vert_neg_iff (h : T.IsLevelMap T' Φ X z z')
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hz : j.1.2.2 = z) :
    (Φ j).2.2.2 < 0 ↔ j.2.2.2 < 0 := by
  obtain ⟨k, hk, e⟩ := h.vert j hj hz
  rw [e, ← not_le, ← not_le, mul_nonneg_iff_of_pos_left hk]

/-- The image of a regular point of the height is a regular point of the height. -/
theorem IsLevelMap.vert_ne_zero (h : T.IsLevelMap T' Φ X z z')
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hz : j.1.2.2 = z)
    (hv : j.2.2.2 ≠ 0) : (Φ j).2.2.2 ≠ 0 := by
  obtain ⟨k, hk, e⟩ := h.vert j hj hz
  rw [e]
  exact mul_ne_zero hk.ne' hv

/-- The sign word of the level in a window is that of the image of the level in the image of
the window. -/
theorem IsLevelMap.isStrandWord (h : T.IsLevelMap T' Φ X z z') {x₀ x₁ : ℝ} {l : List Bool}
    (hl : T.IsStrandWord x₀ x₁ z l) : T'.IsStrandWord (X x₀) (X x₁) z' l := by
  obtain ⟨js, hmem, hpw, hne, rfl⟩ := hl
  have hlev : ∀ j ∈ js, j ∈ T.jets ∧ j.1.2.2 = z := fun j hj =>
    ⟨((hmem j).1 hj).1, ((hmem j).1 hj).2.1⟩
  have hx : ∀ j ∈ js, (Φ j).1.1 = X j.1.1 := by
    intro j hj
    rw [h.fst_eq j (hlev j hj).1 (hlev j hj).2]
  refine ⟨js.map Φ, fun j' => ⟨fun hj' => ?_, fun hj' => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    obtain ⟨hjT, hz, h0, h1⟩ := (hmem j).1 hj
    refine ⟨h.mem_jets hjT hz, ?_, ?_, ?_⟩
    · rw [h.fst_eq j hjT hz]
    · rw [hx j hj]
      exact h.strictMono h0
    · rw [hx j hj]
      exact h.strictMono h1
  · obtain ⟨hjT', hz, h0, h1⟩ := hj'
    obtain ⟨j, hjT, hzj, rfl⟩ := (h.mem_jets_iff j').1 ⟨hjT', hz⟩
    rw [h.fst_eq j hjT hzj] at h0 h1
    exact List.mem_map_of_mem ((hmem j).2 ⟨hjT, hzj, h.strictMono.lt_iff_lt.1 h0,
      h.strictMono.lt_iff_lt.1 h1⟩)
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {j j'} hj hj' hlt => ?_
    rw [hx j hj, hx j' hj']
    exact h.strictMono hlt
  · intro j' hj'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    exact h.vert_ne_zero (hlev j hj).1 (hlev j hj).2 (hne j hj)
  · unfold jetSigns
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    exact decide_eq_decide.2 (h.vert_neg_iff (hlev j hj).1 (hlev j hj).2).symm

/-- If the level has no point over the ends of a window, then its image has no point over the
ends of the image of the window. -/
theorem IsLevelMap.isClearLevel (h : T.IsLevelMap T' Φ X z z') {x₀ x₁ : ℝ}
    (hl : T.IsClearLevel x₀ x₁ z) : T'.IsClearLevel (X x₀) (X x₁) z' := by
  intro j' hj' hz
  obtain ⟨j, hjT, hzj, rfl⟩ := (h.mem_jets_iff j').1 ⟨hj', hz⟩
  obtain ⟨h0, h1⟩ := hl j hjT hzj
  rw [h.fst_eq j hjT hzj]
  exact ⟨fun e => h0 (h.strictMono.injective e), fun e => h1 (h.strictMono.injective e)⟩

/-- A regular level of a window goes to a regular level with the same sign word. -/
theorem IsLevelMap.isLevelWord (h : T.IsLevelMap T' Φ X z z') {x₀ x₁ : ℝ} {l : List Bool}
    (hl : T.IsLevelWord x₀ x₁ z l) : T'.IsLevelWord (X x₀) (X x₁) z' l :=
  ⟨h.isClearLevel hl.1, h.isStrandWord hl.2⟩

/-- A crossing goes to a crossing of the same kind. -/
theorem IsLevelMap.isCross (h : T.IsLevelMap T' Φ X z z') {x : ℝ} {p s t : Bool}
    (hc : T.IsCross (x, z) p s t) : T'.IsCross (X x, z') p s t := by
  obtain ⟨j, hj, j', hj', hq, hq', hy, huniq, hv, hv', hslope, hp, hs, ht⟩ := hc
  obtain ⟨A, B, hA, hAB⟩ := h.slope x
  have hz : j.1.2.2 = z := congrArg Prod.snd hq
  have hz' : j'.1.2.2 = z := congrArg Prod.snd hq'
  have hy1 : (Φ j).1.2.1 = j.1.2.1 := by rw [h.fst_eq j hj hz]
  have hy2 : (Φ j').1.2.1 = j'.1.2.1 := by rw [h.fst_eq j' hj' hz']
  refine ⟨Φ j, h.mem_jets hj hz, Φ j', h.mem_jets hj' hz', h.proj_eq hj hq, h.proj_eq hj' hq',
    ?_, ?_, h.vert_ne_zero hj hz hv, h.vert_ne_zero hj' hz' hv', ?_, ?_,
    hs.trans (h.vert_neg_iff hj hz).symm, ht.trans (h.vert_neg_iff hj' hz').symm⟩
  · rw [hy1, hy2]
    exact hy
  · intro j'' hj'' hq''
    obtain ⟨j₀, hj₀, hq₀, rfl⟩ := h.exists_of_proj_eq hj'' hq''
    have hz₀ : j₀.1.2.2 = z := congrArg Prod.snd hq₀
    rcases huniq j₀ hj₀ hq₀ with e₀ | e₀
    · left
      rw [h.fst_eq j₀ hj₀ hz₀, h.fst_eq j hj hz, e₀]
    · right
      rw [h.fst_eq j₀ hj₀ hz₀, h.fst_eq j' hj' hz', e₀]
  · rw [hAB j hj hq hv, hAB j' hj' hq' hv']
    have := mul_lt_mul_of_pos_left hslope hA
    exact add_lt_add_of_lt_of_le this le_rfl
  · rw [hy1, hy2]
    exact hp

/-- A node goes to a node of the same kind, if the turning points do. -/
theorem IsLevelMap.isNode (h : T.IsLevelMap T' Φ X z z') {x : ℝ}
    (hturn : ∀ top s, T.IsTurn (x, z) top s → T'.IsTurn (X x, z') top s)
    {G : Gen RibbonCat.sig} (hn : T.IsNode (x, z) G) : T'.IsNode (X x, z') G := by
  cases G with
  | box b => exact h.isCross hn
  | cup s => exact hturn false s hn
  | cap s => exact hturn true s hn

/-- A level with one node goes to a level with one node that reads as the same slab, if the
turning points of the level go to turning points. -/
theorem IsLevelMap.isLayerAt (h : T.IsLevelMap T' Φ X z z') {x₀ x₁ : ℝ}
    (hturn : ∀ x top s, T.IsTurn (x, z) top s → T'.IsTurn (X x, z') top s)
    {s : Slab RibbonCat.sig} (hs : T.IsLayerAt x₀ x₁ z s) :
    T'.IsLayerAt (X x₀) (X x₁) z' s := by
  obtain ⟨hcl, x, h0, h1, hn, hL, hR⟩ := hs
  exact ⟨h.isClearLevel hcl, X x, h.strictMono h0, h.strictMono h1, h.isNode (hturn x) hn,
    h.isStrandWord hL, h.isStrandWord hR⟩

end LevelMap

/-- Level maps from the diagram of `T` to that of `T'`, one for every level `z` of a window, to
the level `g z` for an increasing bijection `g`, that match the sides of the window with those
of a window of `T'` and carry the turning points inside the window to turning points of the
same kind, carry the word of the window of `T` to the window of `T'`. -/
theorem IsWordIn.of_isLevelMap {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    {Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {X : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {x₀ x₁ y₀ y₁ z₀ z₁ : ℝ} {w : List (Slab RibbonCat.sig)} (hw : T.IsWordIn x₀ x₁ z₀ z₁ [] w)
    (hg : StrictMono g) (hsurj : Function.Surjective g)
    (hΦ : ∀ z ∈ Icc z₀ z₁, T.IsLevelMap T' Φ (X z) z (g z))
    (hX0 : ∀ z ∈ Icc z₀ z₁, X z x₀ = y₀) (hX1 : ∀ z ∈ Icc z₀ z₁, X z x₁ = y₁)
    (hturn : ∀ x z top s, z₀ < z → z < z₁ → T.IsTurn (x, z) top s →
      T'.IsTurn (X z x, g z) top s) :
    T'.IsWordIn y₀ y₁ (g z₀) (g z₁) [] w := by
  obtain ⟨zs, ws, hpw, hmem, hitems, rfl, hreg⟩ := hw
  have hitems' : List.Forall₂ (fun z ws => T'.IsItemAt y₀ y₁ [] (g z) ws) zs ws := by
    clear hreg hpw
    induction hitems with
    | nil => exact List.Forall₂.nil
    | @cons z ws zs wss hi _ ih =>
      refine List.Forall₂.cons ?_ (ih fun z' hz' => hmem z' (List.mem_cons_of_mem _ hz'))
      rcases hi with ⟨-, s, hs, rfl⟩ | ⟨m, hm, -⟩
      · obtain ⟨hz0, hz1⟩ := hmem z List.mem_cons_self
        have hz : z ∈ Icc z₀ z₁ := ⟨hz0.le, hz1.le⟩
        have hlay := (hΦ z hz).isLayerAt (fun x top s => hturn x z top s hz0 hz1) hs
        rw [hX0 z hz, hX1 z hz] at hlay
        exact Or.inl ⟨fun m hm => absurd hm List.not_mem_nil, s, hlay, rfl⟩
      · exact absurd hm List.not_mem_nil
  refine ⟨zs.map g, ws, ?_, ?_, List.forall₂_map_left_iff.2 hitems', rfl, ?_⟩
  · exact List.pairwise_map.2 (hpw.imp fun hab => hg hab)
  · intro z' hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz'
    exact ⟨hg (hmem z hz).1, hg (hmem z hz).2⟩
  · intro z' hz' hnot
    obtain ⟨z, rfl⟩ := hsurj z'
    have hz : z ∈ Icc z₀ z₁ := ⟨hg.le_iff_le.1 hz'.1, hg.le_iff_le.1 hz'.2⟩
    obtain ⟨⟨l, hl⟩, -⟩ := hreg z hz fun hzs => hnot (List.mem_map_of_mem hzs)
    have hlev := (hΦ z hz).isLevelWord hl
    rw [hX0 z hz, hX1 z hz] at hlev
    exact ⟨⟨l, hlev⟩, fun m hm => absurd hm List.not_mem_nil⟩

/-! ### The height along a component -/

/-- The second derivative of a composition of functions of one variable. -/
theorem iteratedDeriv_two_comp {g h : ℝ → ℝ} {t : ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiffAt ℝ 2 h t) : iteratedDeriv 2 (fun τ => g (h τ)) t =
      iteratedDeriv 2 g (h t) * deriv h t ^ 2 + deriv g (h t) * iteratedDeriv 2 h t := by
  have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hdg := contDiff_infty_iff_deriv.1 hg
  have hev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ h τ :=
    (hh.eventually (by simp)).mono fun τ hτ => hτ.differentiableAt (by simp)
  have h1 : deriv (fun τ => g (h τ)) =ᶠ[𝓝 t] fun τ => deriv g (h τ) * deriv h τ :=
    hev.mono fun τ hτ => ((hdg.1 (h τ)).hasDerivAt.comp τ hτ.hasDerivAt).deriv
  have h3 : HasDerivAt (fun τ => deriv g (h τ)) (deriv (deriv g) (h t) * deriv h t) t :=
    ((hdg.2.differentiable (by simp)) (h t)).hasDerivAt.comp t
      (hh.differentiableAt (by simp)).hasDerivAt
  have h4 : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
    ((hh.derivWithin (m := 1) le_rfl).differentiableAt (by simp)).hasDerivAt
  have h5 : HasDerivAt (fun τ => deriv g (h τ) * deriv h τ)
      (deriv (deriv g) (h t) * deriv h t * deriv h t + deriv g (h t) * deriv (deriv h) t) t :=
    h3.mul h4
  rw [h2, h2, h2, h1.deriv_eq, h5.deriv]
  ring

/-- The height along a component of a tangle is a smooth function. -/
theorem contDiff_comp_height (T : TangleB a c) (κ : Fin a ⊕ Fin c) :
    ContDiff ℝ ∞ fun τ => (T.comp κ τ).2.2 :=
  (T.comp_contDiff κ).snd.snd

/-- The derivative of the height along a component of a tangle is the vertical velocity. -/
theorem deriv_comp_height (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    deriv (fun τ => (T.comp κ τ).2.2) t = (deriv (T.comp κ) t).2.2 :=
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    |>.comp_hasDerivAt t (((T.comp_contDiff κ).differentiable (by simp)) t).hasDerivAt).deriv

/-- The derivative of the `x`-coordinate along a component of a tangle is the horizontal
velocity. -/
theorem hasDerivAt_comp_fst (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    HasDerivAt (fun τ => (T.comp κ τ).1) (deriv (T.comp κ) t).1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
    (((T.comp_contDiff κ).differentiable (by simp)) t).hasDerivAt

/-! ### The oriented image near a point -/

/-- The points of a tangle with their velocities lie in its oriented image. -/
theorem jets_subset_orientedCarrier (T : TangleB a c) : T.jets ⊆ T.orientedCarrier := by
  rintro _ (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
  · exact Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩
  · exact Or.inr ⟨k, t, 1, one_pos, by rw [one_smul]⟩

/-- Over a point of the oriented image of a tangle lies a point of the tangle whose velocity is
a positive multiple of the given direction. -/
theorem exists_mem_jets_of_mem_orientedCarrier (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) : ∃ u, (p, u) ∈ T.jets ∧ ∃ k : ℝ, 0 < k ∧ u = k • v := by
  have key : ∀ (u : ℝ × ℝ × ℝ) (k : ℝ), 0 < k → u = k⁻¹ • k • u := fun u k hk => by
    rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  rcases h with ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, k⁻¹, inv_pos.2 hk, key _ k hk⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨_, Or.inr ⟨j, t, rfl⟩, k⁻¹, inv_pos.2 hk, key _ k hk⟩

/-- The points of the components of a tangle at the parameters of their domains, with their
velocities, lie in the oriented image. -/
theorem comp_mem_orientedCarrier (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) :
    (T.comp κ t, deriv (T.comp κ) t) ∈ T.orientedCarrier := by
  rcases κ with i | j
  · exact T.jets_subset_orientedCarrier (Or.inl ⟨i, t, ht, rfl⟩)
  · exact T.jets_subset_orientedCarrier (Or.inr ⟨j, t, rfl⟩)

/-- The curves of a tangle are separated: the points of the tangle near a point of a component
are points of this component at nearby parameters. -/
theorem comp_separated (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t₀ : ℝ}
    (ht₀ : t₀ ∈ familyDomain (a := a) (c := c) κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (T.comp κ t₀), q ∈ T.carrier → ∃ t, |t - t₀| < ε ∧ T.comp κ t = q := by
  rcases κ with i | j
  · obtain ⟨U, hU, h1, h2⟩ := T.arc_separated i ht₀ hε
    filter_upwards [hU] with q hqU hq
    rcases hq with hq | hq
    · obtain ⟨i', t', ht', rfl⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, hlt⟩ := h1 i' t' ht' hqU
      exact ⟨t', hlt, rfl⟩
    · obtain ⟨j', t', rfl⟩ := mem_iUnion.1 hq
      exact absurd hqU (h2 j' t')
  · obtain ⟨U, hU, h1, h2⟩ := T.circle_separated j t₀ hε
    filter_upwards [hU] with q hqU hq
    rcases hq with hq | hq
    · obtain ⟨i', t', ht', rfl⟩ := mem_iUnion.1 hq
      exact absurd hqU (h1 i' t' ht')
    · obtain ⟨j', t', rfl⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, m, hm⟩ := h2 j' t' hqU
      refine ⟨t' - m, hm, ?_⟩
      have e := T.circle_add_int j' (t' - m) m
      rw [sub_add_cancel] at e
      exact e.symm

section Local

variable {a' c' : ℕ} {T : TangleB a c} {S : TangleB a' c'}

/-- If the points of a component of `T` near the parameter `t`, moved up by `d`, are points of
`S`, and the point at `t` goes to a point of a component of `S` where this component is not
vertical in the diagram, then near `t` the component of `T`, moved up by `d`, is the component
of `S` in another parametrisation. -/
theorem exists_contDiffAt_comp_eq {κ : Fin a ⊕ Fin c} {κ' : Fin a' ⊕ Fin c'} {t s₀ d : ℝ}
    (hs₀ : s₀ ∈ familyDomain (a := a') (c := c') κ')
    (hpt : S.comp κ' s₀ = T.comp κ t + (0, 0, d)) (hx : (deriv (S.comp κ') s₀).1 ≠ 0)
    (hloc : ∀ᶠ τ in 𝓝 t, T.comp κ τ + (0, 0, d) ∈ S.carrier) :
    ∃ θ : ℝ → ℝ, ContDiffAt ℝ 2 θ t ∧ θ t = s₀ ∧
      ∀ᶠ τ in 𝓝 t, S.comp κ' (θ τ) = T.comp κ τ + (0, 0, d) := by
  have hfst : ∀ τ, (T.comp κ τ + (0, 0, d)).1 = (T.comp κ τ).1 := fun τ => add_zero _
  -- the `x`-coordinate is a parameter of the component of `S` near `s₀`
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hx)
  have he : (e : ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (S.comp κ') s₀).1 := by
    ext
    simp [e]
  have hf' : HasFDerivAt (fun σ => (S.comp κ' σ).1) (e : ℝ →L[ℝ] ℝ) s₀ := by
    rw [he]
    exact (S.hasDerivAt_comp_fst κ' s₀).hasFDerivAt
  have hcd : ContDiffAt ℝ ∞ (fun σ => (S.comp κ' σ).1) s₀ := (S.comp_contDiff κ').fst.contDiffAt
  have hφ := hcd.to_localInverse hf' (by simp)
  have hφ0 := hcd.localInverse_apply_image hf' (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hcd.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  have hcont : Tendsto (fun τ => T.comp κ τ + (0, 0, d)) (𝓝 t) (𝓝 (S.comp κ' s₀)) := by
    rw [hpt]
    exact ((T.comp_contDiff κ).continuous.add continuous_const).continuousAt
  have hx₀ : (T.comp κ t).1 = (S.comp κ' s₀).1 := by rw [hpt, hfst]
  refine ⟨fun τ => hcd.localInverse hf' (by simp) (T.comp κ τ).1, ?_, ?_, ?_⟩
  · rw [← hx₀] at hφ
    exact (ContDiffAt.comp t hφ (T.comp_contDiff κ).fst.contDiffAt).of_le ENat.LEInfty.out
  · show hcd.localInverse hf' (by simp) (T.comp κ t).1 = s₀
    rw [hx₀]
    exact hφ0
  · filter_upwards [hloc, hcont.eventually (S.comp_separated κ' hs₀ hε)] with τ h1 h2
    obtain ⟨s, hs, e'⟩ := h2 h1
    have hinv : hcd.localInverse hf' (by simp) (S.comp κ' s).1 = s :=
      hball (by rwa [Real.dist_eq])
    show S.comp κ' (hcd.localInverse hf' (by simp) (T.comp κ τ).1) = _
    rw [← hfst τ, ← e', hinv]

/-- A turning point is seen on the oriented image near it: if at the heights from `z₀` to `z₁`
the oriented image of `S` is that of `T`, moved up by `d`, then a turning point of `T` at a
height strictly between `z₀` and `z₁`, inside the box, gives a turning point of `S` of the same
kind. -/
theorem IsTurn.of_orientedCarrier {x z z₀ z₁ d : ℝ} {top s : Bool} (h : T.IsTurn (x, z) top s)
    (hz0 : 0 ≤ z₀) (hz1 : z₁ ≤ T.height) (hzz0 : z₀ < z) (hzz1 : z < z₁)
    (hc : ∀ p v, z₀ ≤ p.2.2 → p.2.2 ≤ z₁ →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (0, 0, d), v) ∈ S.orientedCarrier)) :
    S.IsTurn (x, z + d) top s := by
  obtain ⟨κ, t, ht, hq, hv, hsec, hne, hs, huniq⟩ := h
  have hx : (T.comp κ t).1 = x := congrArg Prod.fst hq
  have hz : (T.comp κ t).2.2 = z := congrArg Prod.snd hq
  -- the point of `S` over the turning point
  have hS := (hc _ _ (hz ▸ hzz0.le) (hz ▸ hzz1.le)).1 (T.comp_mem_orientedCarrier κ ht)
  obtain ⟨u, hu, k, hk, e⟩ := S.exists_mem_jets_of_mem_orientedCarrier hS
  obtain ⟨κ', s₀, hs₀, e'⟩ := S.mem_jets_iff_comp.1 hu
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
  have hdom : s₀ ∈ familyDomain (a := a') (c := c') κ' := by
    rcases κ' with i | j
    · exact hs₀
    · exact mem_univ _
  have hd1 : (deriv (S.comp κ') s₀).1 = k * (deriv (T.comp κ) t).1 := by
    rw [e]
    rfl
  have hv' : (deriv (S.comp κ') s₀).2.2 = 0 := by
    rw [e]
    show k * (deriv (T.comp κ) t).2.2 = 0
    rw [hv, mul_zero]
  have hne' : (deriv (S.comp κ') s₀).1 ≠ 0 := by
    rw [hd1]
    exact mul_ne_zero hk.ne' hne
  -- the points of the component of `T` near `t` go to points of `S`
  have hnhds : ∀ᶠ τ in 𝓝 t, τ ∈ familyDomain (a := a) (c := c) κ := by
    rcases κ with i | j
    · have hend : ∀ p ∈ endLines T.width T.height, p.2.2 ≠ z := by
        rintro p ⟨-, -, -, h0 | h1⟩ e
        · exact (lt_of_le_of_lt hz0 hzz0).ne' (e ▸ h0)
        · exact (lt_of_lt_of_le hzz1 hz1).ne (e ▸ h1)
      have ht0 : t ≠ 0 := fun e => hend _ (T.arc_zero_mem i) (e ▸ hz)
      have ht1 : t ≠ 1 := fun e => hend _ (T.arc_one_mem i) (e ▸ hz)
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        (lt_of_le_of_ne ht.2 ht1)] with τ hτ
      exact Ioo_subset_Icc_self hτ
    · exact Eventually.of_forall fun _ => mem_univ _
  have hheight : ∀ᶠ τ in 𝓝 t, (T.comp κ τ).2.2 ∈ Ioo z₀ z₁ :=
    (T.contDiff_comp_height κ).continuous.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (hz ▸ hzz0) (hz ▸ hzz1))
  have hloc : ∀ᶠ τ in 𝓝 t, T.comp κ τ + (0, 0, d) ∈ S.carrier := by
    filter_upwards [hnhds, hheight] with τ h1 h2
    rw [← image_fst_orientedCarrier]
    exact ⟨_, (hc _ _ h2.1.le h2.2.le).1 (T.comp_mem_orientedCarrier κ h1), rfl⟩
  obtain ⟨θ, hθ, hθt, hev⟩ := exists_contDiffAt_comp_eq hdom e1.symm hne' hloc
  -- the heights of the two components near the turning point
  have hθ' : deriv θ t ≠ 0 := by
    have hevx : (fun τ => (T.comp κ τ).1) =ᶠ[𝓝 t] fun τ => (S.comp κ' (θ τ)).1 :=
      hev.mono fun τ e => by
        show (T.comp κ τ).1 = (S.comp κ' (θ τ)).1
        rw [e]
        exact (add_zero _).symm
    have h2 : HasDerivAt (fun τ => (S.comp κ' (θ τ)).1)
        ((deriv (S.comp κ') (θ t)).1 * deriv θ t) t :=
      (S.hasDerivAt_comp_fst κ' (θ t)).comp t (hθ.differentiableAt (by simp)).hasDerivAt
    intro e0
    apply hne
    rw [← (T.hasDerivAt_comp_fst κ t).deriv, hevx.deriv_eq, h2.deriv, e0, mul_zero]
  have hsec' : iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t =
      iteratedDeriv 2 (fun σ => (S.comp κ' σ).2.2) s₀ * deriv θ t ^ 2 := by
    have hev' : (fun τ => d + (T.comp κ τ).2.2) =ᶠ[𝓝 t]
        fun τ => (fun σ => (S.comp κ' σ).2.2) (θ τ) :=
      hev.mono fun τ e => by
        show d + (T.comp κ τ).2.2 = (S.comp κ' (θ τ)).2.2
        rw [e]
        exact add_comm _ _
    rw [← iteratedDeriv_const_add (n := 2) (by norm_num) d, hev'.iteratedDeriv_eq 2,
      iteratedDeriv_two_comp (S.contDiff_comp_height κ') hθ, hθt, S.deriv_comp_height, hv']
    ring
  have hsq : 0 < deriv θ t ^ 2 := by positivity
  refine ⟨κ', s₀, hdom, ?_, hv', ?_, hne', ?_, ?_⟩
  · rw [← e1]
    show ((T.comp κ t).1 + 0, (T.comp κ t).2.2 + d) = _
    rw [hx, hz, add_zero]
  · rw [hsec'] at hsec
    cases top
    · exact (mul_pos_iff_of_pos_right hsq).1 hsec
    · by_contra hcon
      exact absurd hsec (not_lt.2 (mul_nonneg (not_lt.1 hcon) hsq.le))
  · rw [hs, hd1]
    exact (mul_pos_iff_of_pos_left hk).symm
  · intro j' hj' hq'
    have hz' : j'.1.2.2 = z + d := congrArg Prod.snd hq'
    have hx' : j'.1.1 = x := congrArg Prod.fst hq'
    have hlev : (j'.1 - (0, 0, d)).2.2 = z := by
      show j'.1.2.2 - d = z
      rw [hz', add_sub_cancel_right]
    have hmem : (j'.1 - (0, 0, d) + (0, 0, d), j'.2) ∈ S.orientedCarrier := by
      rw [sub_add_cancel]
      exact S.jets_subset_orientedCarrier hj'
    obtain ⟨w, hw, -⟩ := T.exists_mem_jets_of_mem_orientedCarrier
      ((hc _ _ (hlev ▸ hzz0.le) (hlev ▸ hzz1.le)).2 hmem)
    have hp : proj (j'.1 - (0, 0, d)) = (x, z) := by
      show (j'.1.1 - 0, j'.1.2.2 - d) = (x, z)
      rw [sub_zero, hx', hz', add_sub_cancel_right]
    rw [← e1, ← huniq _ hw hp, sub_add_cancel]

end Local

/-! ### The word of a window and the oriented image -/

section Carrier

variable {a' c' : ℕ} {T : TangleB a c} {S : TangleB a' c'}

/-- If at the heights from `z₀` to `z₁` the oriented image of `S` is that of `T`, moved up by
`d`, then the levels of the diagram of `T` at these heights are carried to levels of the diagram
of `S`: the points are moved up by `d`, and the velocities change by positive factors. -/
theorem exists_isLevelMap_of_orientedCarrier {z₀ z₁ d : ℝ}
    (hc : ∀ p v, z₀ ≤ p.2.2 → p.2.2 ≤ z₁ →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (0, 0, d), v) ∈ S.orientedCarrier)) :
    ∃ Φ, ∀ z ∈ Icc z₀ z₁, T.IsLevelMap S Φ (fun x => x) z (z + d) := by
  have K : ∀ j, ∃ u, j ∈ T.jets → z₀ ≤ j.1.2.2 → j.1.2.2 ≤ z₁ →
      (j.1 + (0, 0, d), u) ∈ S.jets ∧ ∃ k : ℝ, 0 < k ∧ u = k • j.2 := by
    intro j
    by_cases hj : j ∈ T.jets ∧ z₀ ≤ j.1.2.2 ∧ j.1.2.2 ≤ z₁
    · obtain ⟨u, hu⟩ := S.exists_mem_jets_of_mem_orientedCarrier
        ((hc _ _ hj.2.1 hj.2.2).1 (T.jets_subset_orientedCarrier hj.1))
      exact ⟨u, fun _ _ _ => hu⟩
    · exact ⟨0, fun h h0 h1 => absurd ⟨h, h0, h1⟩ hj⟩
  choose vel hvel using K
  refine ⟨fun j => (j.1 + (0, 0, d), vel j), fun z hz => ⟨strictMono_id, fun j' => ⟨?_, ?_⟩,
    fun j _ hzj => ?_, fun j hj hzj => ?_, fun x => ⟨1, 0, one_pos, fun j hj hq hv => ?_⟩⟩⟩
  · rintro ⟨hj', hz'⟩
    have hlev : (j'.1 - (0, 0, d)).2.2 = z := by
      show j'.1.2.2 - d = z
      rw [hz', add_sub_cancel_right]
    have hmem : (j'.1 - (0, 0, d) + (0, 0, d), j'.2) ∈ S.orientedCarrier := by
      rw [sub_add_cancel]
      exact S.jets_subset_orientedCarrier hj'
    obtain ⟨w, hw, -⟩ := T.exists_mem_jets_of_mem_orientedCarrier
      ((hc _ _ (hlev ▸ hz.1) (hlev ▸ hz.2)).2 hmem)
    have h1 := (hvel _ hw (hlev ▸ hz.1) (hlev ▸ hz.2)).1
    refine ⟨(j'.1 - (0, 0, d), w), hw, hlev, ?_⟩
    exact Prod.ext (sub_add_cancel _ _) (snd_eq_of_mem_jets h1 hj' (sub_add_cancel _ _))
  · rintro ⟨j, hj, hzj, rfl⟩
    refine ⟨(hvel j hj (hzj ▸ hz.1) (hzj ▸ hz.2)).1, ?_⟩
    show j.1.2.2 + d = z + d
    rw [hzj]
  · refine Prod.ext (add_zero _) (Prod.ext (add_zero _) ?_)
    show j.1.2.2 + d = z + d
    rw [hzj]
  · obtain ⟨k, hk, e⟩ := (hvel j hj (hzj ▸ hz.1) (hzj ▸ hz.2)).2
    exact ⟨k, hk, by rw [e]; rfl⟩
  · have hzj : j.1.2.2 = z := congrArg Prod.snd hq
    obtain ⟨k, hk, e⟩ := (hvel j hj (hzj ▸ hz.1) (hzj ▸ hz.2)).2
    show (vel j).1 / (vel j).2.2 = 1 * (j.2.1 / j.2.2.2) + 0
    rw [e, one_mul, add_zero]
    exact mul_div_mul_left _ _ hk.ne'

/-- The word of a window depends only on the oriented image at the heights of the window: if
at the heights from `z₀` to `z₁`, inside the box of `T`, the oriented image of `S` is that of
`T`, moved up by `d`, then `S` reads in the window moved up by `d` the word that `T` reads in
the window. -/
theorem IsWordIn.of_orientedCarrier {x₀ x₁ z₀ z₁ d : ℝ} {w : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn x₀ x₁ z₀ z₁ [] w) (hz0 : 0 ≤ z₀) (hz1 : z₁ ≤ T.height)
    (hc : ∀ p v, z₀ ≤ p.2.2 → p.2.2 ≤ z₁ →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (0, 0, d), v) ∈ S.orientedCarrier)) :
    S.IsWordIn x₀ x₁ (z₀ + d) (z₁ + d) [] w := by
  obtain ⟨Φ, hΦ⟩ := exists_isLevelMap_of_orientedCarrier hc
  exact h.of_isLevelMap (X := fun _ x => x) (g := fun z => z + d)
    (fun _ _ hlt => (add_lt_add_iff_right d).2 hlt) (fun z => ⟨z - d, sub_add_cancel z d⟩) hΦ
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ h0 h1 ht => ht.of_orientedCarrier hz0 hz1 h0 h1 hc)

end Carrier

end TangleB
