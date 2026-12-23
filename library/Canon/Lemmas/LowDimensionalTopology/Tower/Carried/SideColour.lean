/-
The colour of the product side of a lifted flat surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LiftedSheets

/-!
# The colour of a product side

Let a flat surface lie in a set with a transport and have a product side there that holds, at each
point of an edge, one of the two neighbours on the edge.  Over one lift of the surface the side
colours the corners of the lifted tetrahedra, read at the middle of the first gap of an edge there:
glued corners have one colour, along an edge the colour changes at the points of that lift, it
vanishes just before every other point, and the translations that keep the lift keep it.

## Main results

* `LowDimensionalTopology.Tower.exists_sideColour`.
-/

open Set Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A path that stays off the surface until its end stays in the side. -/
theorem IsProductSide.mem_of_forall_ne_one {U : Type*} [TopologicalSpace U] {W S : Set U}
    (hW : IsProductSide W S) {p q : U} (hp : p ∈ W) (γ : Path p q)
    (hγ : ∀ r, r ≠ 1 → γ r ∉ S) (r : I) : γ r ∈ W := by
  have hlt : Iio (1 : I) ⊆ γ ⁻¹' W := fun r hr => by
    have hne : ∀ r' : I, r * r' ≠ 1 := fun r' e =>
      absurd (e ▸ unitInterval.mul_le_left (x := r) (y := r')) (not_le.2 hr)
    let γ' : Path p (γ r) :=
      { toFun := fun r' => γ (r * r')
        continuous_toFun := γ.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    have h := hW.path_mem hp γ' (fun r' => hγ _ (hne r')) 1
    simpa [γ'] using h
  have h := (hW.isClosed.preimage γ.continuous).closure_subset_iff.2 hlt
  rw [closure_Iio' ⟨0, zero_lt_one⟩] at h
  exact h r.2.2

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {V : Set g.space} {T : PathTransport V G}
  {place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G}

/-- A lifted point of a tetrahedron is in the lifted side. -/
def SideHolds (T : PathTransport V G) (place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G) (W : Set V)
    (s : V) (k : G) (t : τ) (h : G) (y : stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ hy : toSpace g t y ∈ V, LiftedIn T W s k ⟨_, hy⟩ (h * place ⟨t, y⟩)

/-- A point of an edge is told by its level. -/
theorem eq_edgeLevel {t : τ} {a b : Fin 4} (hab : a ≠ b) {z : stdSimplex ℝ (Fin 4)}
    (hz : ∀ c, c ≠ a → c ≠ b → (z : Fin 4 → ℝ) c = 0) :
    z = edgeLevel x t a b (cornerLevel x t a z) ∧
      cornerLevel x t a z ∈ Icc (0 : ℝ) (edgeGaps x t a b) := by
  have hsum : (z : Fin 4 → ℝ) a + (z : Fin 4 → ℝ) b = 1 := by
    rw [← coord_sum z, Finset.sum_eq_add a b hab (fun c _ hc => hz c hc.1 hc.2)
      (by simp) (by simp)]
  have hl : cornerLevel x t a z = (z : Fin 4 → ℝ) b * edgeGaps x t a b := by
    rw [cornerLevel, Finset.sum_eq_add a b hab
      (fun c _ hc => by rw [hz c hc.1 hc.2, zero_mul]) (by simp) (by simp), edgeGaps_self]
    simp
  have hr : cornerLevel x t a z ∈ Icc (0 : ℝ) (edgeGaps x t a b) := by
    rw [hl]
    exact ⟨mul_nonneg (coord_nonneg z b) (Nat.cast_nonneg _),
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [coord_nonneg z a])⟩
  refine ⟨stdSimplex.ext (funext fun c => ?_), hr⟩
  have hne : (edgeGaps x t a b : ℝ) ≠ 0 := by
    simp only [edgeGaps, dif_neg hab]
    positivity
  rw [edgeLevel, edgeParam_apply a b c (edgeLevel_share hab hr), hl, mul_div_cancel_right₀ _ hne]
  rcases eq_or_ne c a with rfl | hca
  · simp [hab]
    linarith
  rcases eq_or_ne c b with rfl | hcb
  · simp [hab.symm]
  · simp [hca, hcb, hz c hca hcb]

/-- Between two points of an edge are the points of levels between theirs. -/
theorem exists_eq_edgeLevel_of_segment {t : τ} {a b : Fin 4} (hab : a ≠ b) {r r' : ℝ}
    (hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b)) (hr' : r' ∈ Icc (0 : ℝ) (edgeGaps x t a b))
    {z : stdSimplex ℝ (Fin 4)} (hz : (z : Fin 4 → ℝ) ∈
      segment ℝ (edgeLevel x t a b r : Fin 4 → ℝ) (edgeLevel x t a b r')) :
    ∃ l ∈ uIcc r r', z = edgeLevel x t a b l := by
  have h0 : ∀ c, c ≠ a → c ≠ b → (z : Fin 4 → ℝ) c = 0 := fun c hca hcb => by
    obtain ⟨u, v, -, -, -, e⟩ := hz
    rw [← e]
    simp [edgeLevel_apply_of_ne hab hr hca hcb, edgeLevel_apply_of_ne hab hr' hca hcb]
  refine ⟨_, ?_, (eq_edgeLevel (x := x) (t := t) hab h0).1⟩
  have := sum_mem_uIcc hz fun c => (edgeGaps x t a c : ℝ)
  simp only [← cornerLevel.eq_def] at this
  rwa [(cornerLevel_edgeLevel hab hr).1, (cornerLevel_edgeLevel hab hr').1] at this

/-- Every corner level is a half or more between the middles of the outer gaps of an edge. -/
theorem half_le_cornerLevel_edgeLevel {t : τ} {a b : Fin 4} (hab : a ≠ b) {r : ℝ}
    (h0 : 1 / 2 ≤ r) (h1 : r ≤ edgeGaps x t a b - 1 / 2) (c : Fin 4) :
    1 / 2 ≤ cornerLevel x t c (edgeLevel x t a b r) := by
  have hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b) := ⟨by linarith, by linarith⟩
  rcases eq_or_ne c a with rfl | hca
  · rwa [(cornerLevel_edgeLevel hab hr).1]
  rcases eq_or_ne c b with rfl | hcb
  · rw [(cornerLevel_edgeLevel hab hr).2]
    linarith
  have key : ∀ e, c ≠ e → (1 : ℝ) ≤ edgeGaps x t c e := fun e he => by
    simp only [edgeGaps, dif_neg he]
    simp
  obtain ⟨hs0, hs1⟩ := edgeLevel_share hab hr
  rw [cornerLevel, sum_edgeLevel hab hr]
  nlinarith [key a hca, key b hcb]

variable {W : Set V} {s : V} {k : G} (hx : IsFlatCoordinates g x)
  (hV : ∀ t (y : stdSimplex ℝ (Fin 4)), (∀ a, 1 / 2 ≤ cornerLevel x t a y) → toSpace g t y ∈ V)

include hV hx in
/-- The surface is in the set. -/
theorem flatSurface_subset : flatSurface x g ⊆ V := fun q hq => by
  induction q using Quot.ind with
  | mk q => exact hV q.1 q.2 fun a => le_trans (by norm_num) (one_le_cornerLevel_of_mem hx hq a)

variable (hT : FollowsInTetrahedra V T place)
  (hW : IsProductSide W (Subtype.val ⁻¹' flatSurface x g))

include hV hT hW in
/-- Along a segment off the surface the side does not change. -/
theorem sideHolds_iff_of_segment (t : τ) (h : G) {y y' : stdSimplex ℝ (Fin 4)}
    (hseg : ∀ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) ∈ segment ℝ (y : Fin 4 → ℝ) y' →
      (∀ a, 1 / 2 ≤ cornerLevel x t a z) ∧ toSpace g t z ∉ flatSurface x g) :
    SideHolds T place W s k t h y ↔ SideHolds T place W s k t h y' := by
  have hy := hV t y (hseg y (left_mem_segment ℝ _ _)).1
  have hy' := hV t y' (hseg y' (right_mem_segment ℝ _ _)).1
  obtain ⟨ρ, hρ, hρs⟩ := exists_segmentPath hT t y y' (p := ⟨_, hy⟩) (q := ⟨_, hy'⟩) rfl rfl
    fun z hz => hV t z (hseg z hz).1
  have key := hW.liftedIn_iff_of_path (T := T) (s := s) (k := k) ρ (fun r hr => by
    obtain ⟨z, hz, e, -⟩ := hρs r
    rw [mem_preimage, e] at hr
    exact (hseg z hz).2 hr) (c := h * place ⟨t, y⟩)
  rw [mul_assoc, hρ] at key
  exact ⟨fun ⟨_, hl⟩ => ⟨hy', key.1 hl⟩, fun ⟨_, hl⟩ => ⟨hy, key.2 hl⟩⟩

variable (hκ : ∀ f, κ f * κ (g.partner f) = 1) (hκ' : DiffersByTranslations V place κ)
  (ψ₀ : CellFlag (liftCoordinates G x))

include hx hT hW hκ hκ' in
/-- **At a point of an edge the side holds a neighbour just when that neighbour is in the side and
the point is on the lift.** -/
theorem sideHolds_iff_beside [Finite τ] (φ : CellFlag x) (h : G) (o : OrientedEdge τ)
    (hφt : φ.tetrahedron = o.1.1) {i : ℕ} (hi : i < edgeCount x o)
    (hφp : flagEnd φ = edgeLevel x o.1.1 o.1.2.1 o.1.2.2 (i + 1)) {l : ℝ}
    (hl : |l - (i + 1)| = 1 / 2) (p : V)
    (hp : (p : g.space) = toSpace g o.1.1 (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 l)) :
    SideHolds T place W (liftedEnd hx (flatSurface_subset hx hV) ψ₀) (liftedValue place ψ₀)
        o.1.1 h (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 l) ↔
      p ∈ W ∧ Carried.wallSetoid hx.matching hκ ψ₀ (liftFlag φ h) := by
  obtain ⟨⟨t, a, b⟩, hab⟩ := o
  simp only at hφt hi hφp hp ⊢
  have hg : (edgeGaps x t a b : ℝ) = edgeCount x ⟨(t, a, b), hab⟩ + 1 := by
    exact_mod_cast edgeGaps_eq_succ ⟨(t, a, b), hab⟩
  have hin : (i : ℝ) + 1 ≤ edgeCount x ⟨(t, a, b), hab⟩ := by exact_mod_cast Nat.succ_le_of_lt hi
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl.le
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hsV := flatSurface_subset hx hV
  set q := liftedEnd hx hsV (liftFlag φ h) with hq
  have hqe : (q : g.space) = toSpace g t (edgeLevel x t a b (i + 1)) :=
    congrArg₂ (toSpace g) hφt hφp
  have hcore : ∀ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) ∈
      segment ℝ (edgeLevel x t a b l : Fin 4 → ℝ) (edgeLevel x t a b (i + 1)) →
      ∀ c, 1 / 2 ≤ cornerLevel x t c z := fun z hz c => by
    obtain ⟨m, hm, rfl⟩ :=
      exists_eq_edgeLevel_of_segment (x := x) hab ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hz
    rw [mem_uIcc] at hm
    exact half_le_cornerLevel_edgeLevel hab (by rcases hm with hm | hm <;> linarith)
      (by rcases hm with hm | hm <;> linarith) c
  obtain ⟨ρ, hρ, hρs⟩ := exists_segmentPath hT t (edgeLevel x t a b l) (edgeLevel x t a b (i + 1))
    (p := p) (q := q) hp hqe fun z hz => hV t z (hcore z hz)
  have hoff : ∀ r, r ≠ 1 → ρ r ∉ Subtype.val ⁻¹' flatSurface x g := by
    intro r hr hmem
    obtain ⟨z, hz, e, hzr⟩ := hρs r
    rw [mem_preimage, e] at hmem
    obtain ⟨m, hm, rfl⟩ :=
      exists_eq_edgeLevel_of_segment (x := x) hab ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hz
    rw [mem_uIcc] at hm
    obtain ⟨i', hi', rfl⟩ := edgeLevel_mem_surface hx ⟨(t, a, b), hab⟩
      ⟨by rcases hm with hm | hm <;> linarith, by rcases hm with hm | hm <;> linarith⟩ hmem
    have hii : i' = i := by
      rcases lt_trichotomy i' i with hlt | heq | hgt
      · have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        rcases hm with hm | hm <;> linarith
      · exact heq
      · have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hgt
        rcases hm with hm | hm <;> linarith
    subst hii
    refine hr (Subtype.ext (show (r : ℝ) = 1 from ?_))
    have hlv := congrArg (fun w : Fin 4 → ℝ => cornerLevel x t a w) hzr
    simp only [cornerLevel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hlv
    simp only [← cornerLevel.eq_def] at hlv
    rw [(cornerLevel_edgeLevel hab ⟨by linarith, by linarith⟩).1,
      (cornerLevel_edgeLevel hab ⟨by linarith, by linarith⟩).1] at hlv
    have h2 : (1 - (r : ℝ)) * (l - (↑i' + 1)) = 0 := by linear_combination -hlv
    have hne : l - ((i' : ℝ) + 1) ≠ 0 := fun e0 => by rw [e0] at hl; norm_num at hl
    linarith [(mul_eq_zero.1 h2).resolve_right hne]
  have hval : h * place ⟨t, edgeLevel x t a b l⟩ * T.toFun ρ =
      liftedValue place (liftFlag φ h) := by
    rw [mul_assoc, hρ]
    exact congrArg₂ (fun t y => h * place ⟨t, y⟩) hφt.symm hφp.symm
  constructor
  · rintro ⟨hy, hside⟩
    have hpe : (⟨_, hy⟩ : V) = p := Subtype.ext hp.symm
    rw [hpe] at hside
    have hρW := hW.mem_of_forall_ne_one hside.mem ρ hoff
    refine ⟨hside.mem, wallSetoid_of_liftedIn hx hsV hT hκ' hκ ?_⟩
    refine (hW.liftedIn_iff (liftedEnd_mem hx hsV ψ₀) (liftedEnd_mem hx hsV _)).1 ?_
    exact hval ▸ hside.trans ρ hρW
  · rintro ⟨hpW, hcls⟩
    have hρW := hW.mem_of_forall_ne_one hpW ρ hoff
    have hqW := (hW.liftedIn_iff (T := T) (liftedEnd_mem hx hsV ψ₀)
      (liftedEnd_mem hx hsV (liftFlag φ h))).2
      (liftedIn_surface_of_wallSetoid hx hsV hT hκ' hκ hcls)
    have hy : toSpace g t (edgeLevel x t a b l) ∈ V := by
      rw [← hp]
      exact p.2
    refine ⟨hy, ?_⟩
    have h2 := hqW.trans ρ.symm fun r => hρW _
    rw [T.toFun_symm, ← hval, mul_inv_cancel_right] at h2
    exact (show p = ⟨_, hy⟩ from Subtype.ext hp) ▸ h2

include hx hV hT hW in
/-- Half a level from a corner the side is one on all the edges there. -/
theorem sideHolds_corner_congr (t : τ) (h : G) {a b b' : Fin 4} (hb : a ≠ b) (hb' : a ≠ b') :
    SideHolds T place W s k t h (edgeLevel x t a b (1 / 2)) ↔
      SideHolds T place W s k t h (edgeLevel x t a b' (1 / 2)) := by
  refine sideHolds_iff_of_segment hV hT hW t h fun z hz => ?_
  have hr : ∀ e, a ≠ e → (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (edgeGaps x t a e) := fun e he => by
    simp only [edgeGaps, dif_neg he]
    push_cast
    exact ⟨by norm_num, by linarith [(Nat.cast_nonneg (edgeCount x ⟨(t, a, e), he⟩) : (0:ℝ) ≤ _)]⟩
  have h0 := sum_mem_uIcc hz fun c => (edgeGaps x t a c : ℝ)
  simp only [← cornerLevel.eq_def] at h0
  rw [(cornerLevel_edgeLevel hb (hr b hb)).1, (cornerLevel_edgeLevel hb' (hr b' hb')).1, uIcc_self,
    mem_singleton_iff] at h0
  refine ⟨fun c => ?_, notMem_surface_of_cornerLevel_lt hx (by rw [h0]; norm_num)⟩
  rcases eq_or_ne c a with rfl | hca
  · exact h0.ge
  · have := hx.cornerLevel_add_cornerLevel_ge (t := t) hca.symm z
    linarith [(Nat.cast_nonneg (triangles x t a) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (triangles x t c) : (0 : ℝ) ≤ _)]

include hx hV hT hW hκ hκ' in
open Classical in
/-- **The colour of the product side over one lift of a flat surface.** -/
theorem exists_sideColour [Finite τ]
    (hhalf : ∀ (o : OrientedEdge τ) (i : ℕ), i < edgeCount x o → ∀ p q : V,
      (p : g.space) = toSpace g o.1.1 (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 (i + 1 / 2)) →
      (q : g.space) = toSpace g o.1.1 (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 (i + 3 / 2)) →
      (p ∈ W ↔ q ∉ W)) :
    ∃ u : τ × G → Fin 4 → ZMod 2,
      (∀ F i, i ≠ F.2 →
        u ((liftGluing g κ hκ).partner F).1 ((liftGluing g κ hκ).vertexMap F i) = u F.1 i) ∧
      (∀ (o : OrientedEdge (τ × G)) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2),
        u o.1.1 o.1.2.1 + u o.1.1 o.1.2.2 = (Nat.count (fun i => ∃ hi,
          Carried.wallSetoid hx.matching hκ ψ₀ (flagAt (liftCoordinates G x) o c hca hcb i hi))
            (edgeCount (liftCoordinates G x) o) : ZMod 2)) ∧
      (∀ (o : OrientedEdge (τ × G)) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) (i : ℕ)
        (hi : i < edgeCount (liftCoordinates G x) o),
        ¬ Carried.wallSetoid hx.matching hκ ψ₀ (flagAt (liftCoordinates G x) o c hca hcb i hi) →
        u o.1.1 o.1.2.1 + (Nat.count (fun i => ∃ hi,
          Carried.wallSetoid hx.matching hκ ψ₀ (flagAt (liftCoordinates G x) o c hca hcb i hi))
            i : ZMod 2) = 0) ∧
      ∀ a, Carried.wallSetoid hx.matching hκ ψ₀ (translate a ψ₀) →
        ∀ t h j, u (t, a * h) j = u (t, h) j := by
  have hsV := flatSurface_subset hx hV
  let D : τ → G → stdSimplex ℝ (Fin 4) → Prop := SideHolds T place W
    (liftedEnd hx hsV ψ₀) (liftedValue place ψ₀)
  let u : τ × G → Fin 4 → ZMod 2 := fun T' j =>
    if D T'.1 T'.2 (edgeLevel x T'.1 j (j + 1) (1 / 2)) then 1 else 0
  have hone : ∀ j : Fin 4, j ≠ j + 1 := by decide
  have hu : ∀ (t : τ) (h : G) (a b : Fin 4), a ≠ b →
      u (t, h) a = if D t h (edgeLevel x t a b (1 / 2)) then 1 else 0 := fun t h a b hab =>
    if_congr (sideHolds_corner_congr hx hV hT hW t h (hone a) hab) rfl rfl
  -- the colour just after `m` points
  have hwalk : ∀ (o : OrientedEdge (τ × G)) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
      (m : ℕ), m ≤ edgeCount (liftCoordinates G x) o →
      u o.1.1 o.1.2.1 + (Nat.count (fun i => ∃ hi,
          Carried.wallSetoid hx.matching hκ ψ₀ (flagAt (liftCoordinates G x) o c hca hcb i hi))
            m : ZMod 2) =
        (if D o.1.1.1 o.1.1.2 (edgeLevel x o.1.1.1 o.1.2.1 o.1.2.2 (m + 1 / 2)) then 1 else 0) ∧
      ∀ hm : m < edgeCount (liftCoordinates G x) o,
        ¬ Carried.wallSetoid hx.matching hκ ψ₀ (flagAt (liftCoordinates G x) o c hca hcb m hm) →
        ¬ D o.1.1.1 o.1.1.2 (edgeLevel x o.1.1.1 o.1.2.1 o.1.2.2 (m + 1 / 2)) := by
    rintro ⟨⟨⟨t, h⟩, a, b⟩, hab⟩ c hca hcb m hm
    simp only at hca hcb ⊢
    let o' : OrientedEdge τ := ⟨(t, a, b), hab⟩
    have hbeside : ∀ (i : ℕ) (hi : i < edgeCount x o') (l : ℝ), |l - (i + 1)| = 1 / 2 →
        ∀ p : V, (p : g.space) = toSpace g t (edgeLevel x t a b l) →
        (D t h (edgeLevel x t a b l) ↔ p ∈ W ∧ Carried.wallSetoid hx.matching hκ ψ₀
          (flagAt (liftCoordinates G x) ⟨((t, h), a, b), hab⟩ c hca hcb i hi)) := by
      intro i hi l hl p hp
      rw [flagAt_liftCoordinates (G := G) (x := x) t h a b hab c hca hcb i hi]
      exact sideHolds_iff_beside hx hV hT hW hκ hκ' ψ₀ _ h o'
        (tetrahedron_flagAt o' c hca hcb i hi) hi (flagEnd_flagAt o' c hca hcb i hi) hl p hp
    have hpt : ∀ (i : ℕ), i ≤ edgeCount x o' →
        toSpace g t (edgeLevel x t a b (i + 1 / 2)) ∈ V := fun i hi => hV t _ fun e => by
      have hg : (edgeGaps x t a b : ℝ) = edgeCount x o' + 1 := by
        exact_mod_cast edgeGaps_eq_succ o'
      have hi' : (i : ℝ) ≤ edgeCount x o' := Nat.cast_le.2 hi
      exact half_le_cornerLevel_edgeLevel hab (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        (by linarith) e
    refine ⟨?_, fun hm' hnot hD => hnot ((hbeside m hm' _ (by norm_num) ⟨_, hpt m hm⟩ rfl).1 hD).2⟩
    induction m with
    | zero => simpa using hu t h a b hab
    | succ i ih =>
      have hi : i < edgeCount x o' := hm
      rw [Nat.count_succ, Nat.cast_add, ← add_assoc, ih (Nat.le_of_succ_le hm)]
      have hcast : ((i + 1 : ℕ) : ℝ) + 1 / 2 = i + 3 / 2 := by push_cast; ring
      have hP := hpt i hi.le
      have hQ := hpt (i + 1) hi
      rw [hcast] at hQ ⊢
      have hb1 := hbeside i hi (i + 1 / 2) (by norm_num) ⟨_, hP⟩ rfl
      have hb2 := hbeside i hi (i + 3 / 2) (by norm_num) ⟨_, hQ⟩ rfl
      have hh := hhalf o' i hi ⟨_, hP⟩ ⟨_, hQ⟩ rfl rfl
      by_cases hz : Carried.wallSetoid hx.matching hκ ψ₀
          (flagAt (liftCoordinates G x) ⟨((t, h), a, b), hab⟩ c hca hcb i hi)
      · rw [if_pos (c := ∃ hi, Carried.wallSetoid hx.matching hκ ψ₀
          (flagAt (liftCoordinates G x) ⟨((t, h), a, b), hab⟩ c hca hcb i hi)) ⟨hi, hz⟩,
          Nat.cast_one]
        by_cases hq : (⟨_, hQ⟩ : V) ∈ W
        · rw [if_neg fun hD => hh.1 (hb1.1 hD).1 hq, if_pos (hb2.2 ⟨hq, hz⟩), zero_add]
        · rw [if_pos (hb1.2 ⟨hh.2 hq, hz⟩), if_neg fun hD => hq (hb2.1 hD).1]
          rfl
      · rw [if_neg (c := ∃ hi, Carried.wallSetoid hx.matching hκ ψ₀
          (flagAt (liftCoordinates G x) ⟨((t, h), a, b), hab⟩ c hca hcb i hi))
            fun ⟨_, h'⟩ => hz h', if_neg fun hD => hz (hb1.1 hD).2,
          if_neg fun hD => hz (hb2.1 hD).2, Nat.cast_zero, add_zero]
  refine ⟨u, fun F i hi => ?_, fun o c hca hcb => ?_, fun o c hca hcb i hi hnot => ?_,
    fun a ha t h j => ?_⟩
  · obtain ⟨⟨t, h⟩, c⟩ := F
    obtain ⟨b, hbi, hbc⟩ : ∃ b : Fin 4, b ≠ i ∧ b ≠ c :=
      (by decide : ∀ i c : Fin 4, ∃ b, b ≠ i ∧ b ≠ c) i c
    simp only at hi
    show u ((g.partner (t, c)).1, h * κ (t, c)) (g.vertexMap (t, c) i) = u (t, h) i
    rw [hu t h i b hbi.symm, hu _ _ _ (g.vertexMap (t, c) b)
      ((g.vertexMap (t, c)).injective.ne hbi.symm)]
    refine if_congr ?_ rfl rfl
    have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (edgeGaps x t i b) := by
      simp only [edgeGaps, dif_neg hbi.symm]
      push_cast
      exact ⟨by norm_num,
        by linarith [(Nat.cast_nonneg (edgeCount x ⟨(t, i, b), hbi.symm⟩) : (0:ℝ) ≤ _)]⟩
    have hface := edgeLevel_apply_of_ne hbi.symm hr hi.symm hbc.symm
    have hgl := gluedPoint_edgeLevel hx hi hbc hbi.symm hr
    have hsp : toSpace g (g.partner (t, c)).1 (edgeLevel x (g.partner (t, c)).1
        (g.vertexMap (t, c) i) (g.vertexMap (t, c) b) (1 / 2)) =
        toSpace g t (edgeLevel x t i b (1 / 2)) :=
      ((mk_gluedPoint (f := (t, c)) hface).trans (congrArg (Quot.mk g.Glued) hgl)).symm
    have hval : ∀ hin : toSpace g t (edgeLevel x t i b (1 / 2)) ∈ V,
        h * κ (t, c) * place ⟨(g.partner (t, c)).1, edgeLevel x (g.partner (t, c)).1
          (g.vertexMap (t, c) i) (g.vertexMap (t, c) b) (1 / 2)⟩ =
        h * place ⟨t, edgeLevel x t i b (1 / 2)⟩ := fun hin => by
      rw [← hκ' (t, c) _ hface hin, hgl]
      group
    constructor
    · rintro ⟨hy, hl⟩
      have hy' : toSpace g t (edgeLevel x t i b (1 / 2)) ∈ V := hsp ▸ hy
      refine ⟨hy', ?_⟩
      rw [← hval hy']
      exact (show (⟨_, hy⟩ : V) = ⟨_, hy'⟩ from Subtype.ext hsp) ▸ hl
    · rintro ⟨hy, hl⟩
      have hy' : toSpace g (g.partner (t, c)).1 (edgeLevel x (g.partner (t, c)).1
          (g.vertexMap (t, c) i) (g.vertexMap (t, c) b) (1 / 2)) ∈ V := hsp.symm ▸ hy
      refine ⟨hy', ?_⟩
      rw [hval hy]
      exact (show (⟨_, hy⟩ : V) = ⟨_, hy'⟩ from Subtype.ext hsp.symm) ▸ hl
  · have hend := (hwalk o c hca hcb _ le_rfl).1
    refine (?_ : ∀ p q n : ZMod 2, q = p + n → p + q = n) _ _ _ ?_
    · decide
    rw [hend]
    obtain ⟨⟨⟨t, h⟩, a, b⟩, hab⟩ := o
    simp only at hca hcb ⊢
    rw [hu t h b a hab.symm]
    refine if_congr (Iff.of_eq (congrArg (D t h) ?_)) rfl rfl
    have hg : (edgeGaps x t a b : ℝ) = edgeCount x ⟨(t, a, b), hab⟩ + 1 := by
      exact_mod_cast edgeGaps_eq_succ ⟨(t, a, b), hab⟩
    rw [← edgeLevel_swap (x := x) (t := t) hab
      (r := (edgeCount (liftCoordinates G x) ⟨((t, h), a, b), hab⟩ : ℝ) + 1 / 2)
      ⟨by positivity, by rw [edgeCount_liftCoordinates (G := G) (x := x) t h a b hab]; linarith⟩]
    rw [edgeCount_liftCoordinates (G := G) (x := x) t h a b hab, hg]
    congr 1
    ring
  · rw [(hwalk o c hca hcb i hi.le).1, if_neg ((hwalk o c hca hcb i hi.le).2 hi hnot)]
  · refine if_congr ?_ rfl rfl
    have hcls := liftedIn_surface_of_wallSetoid hx hsV hT hκ' hκ ha
    have hmove : LiftedIn T (Subtype.val ⁻¹' flatSurface x g) (liftedEnd hx hsV ψ₀)
        (liftedValue place ψ₀) (liftedEnd hx hsV ψ₀) (a * liftedValue place ψ₀) := by
      have e : liftedValue place (translate a ψ₀) = a * liftedValue place ψ₀ := mul_assoc a _ _
      rw [← e]
      exact hcls
    refine exists_congr fun hy => ?_
    rw [mul_assoc]
    exact hW.liftedIn_iff_of_mem hmove

end LowDimensionalTopology.Tower

end
