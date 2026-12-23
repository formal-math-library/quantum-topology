/-
The lifts of a flat surface and the classes of lifted flags.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.EdgePoints
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ProductSide
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.WallLines
import Canon.Lemmas.LowDimensionalTopology.Tower.TransportInjective
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface

/-!
# Lifts of a flat surface

In a set with a transport that holds a flat surface, the point of a lifted flag has a value, the
place of its point moved by the copy.  Two lifted flags are in one class exactly when a path in the
surface carries the one point with its value to the other.

## Main results

* `LowDimensionalTopology.Tower.exists_segmentPath`: the transport along a segment.
* `LowDimensionalTopology.Tower.liftedIn_surface_of_wallSetoid`: one class gives one lift.
* `LowDimensionalTopology.Tower.wallSetoid_of_liftedIn`: **one lift gives one class**.
-/

open Set Metric Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces
open NormalSurfaces.Haken Surface StateCircles
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {V : Set g.space} {T : PathTransport V G}
  {place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G}

/-- **The transport along a segment of a tetrahedron.** -/
theorem exists_segmentPath (hT : FollowsInTetrahedra V T place) (t : τ)
    (y y' : stdSimplex ℝ (Fin 4)) {p q : V} (hp : (p : g.space) = toSpace g t y)
    (hq : (q : g.space) = toSpace g t y')
    (hmem : ∀ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) ∈ segment ℝ (y : Fin 4 → ℝ) y' →
      toSpace g t z ∈ V) :
    ∃ ρ : Path p q, place ⟨t, y⟩ * T.toFun ρ = place ⟨t, y'⟩ ∧
      ∀ r, ∃ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) ∈ segment ℝ (y : Fin 4 → ℝ) y' ∧
        (ρ r : g.space) = toSpace g t z ∧
          (z : Fin 4 → ℝ) = (1 - (r : ℝ)) • (y : Fin 4 → ℝ) + (r : ℝ) • (y' : Fin 4 → ℝ) := by
  let f : Path (y : Fin 4 → ℝ) y' :=
    { toFun := fun r => AffineMap.lineMap (y : Fin 4 → ℝ) (y' : Fin 4 → ℝ) (r : ℝ)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hf : ∀ r, f r ∈ segment ℝ (y : Fin 4 → ℝ) y' := fun r => by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ r.2
  have hfs : ∀ r, f r ∈ stdSimplex ℝ (Fin 4) := fun r =>
    (convex_stdSimplex ℝ (Fin 4)).segment_subset y.2 y'.2 (hf r)
  let δ : Path y y' :=
    { toFun := fun r => ⟨f r, hfs r⟩
      continuous_toFun := f.continuous.subtype_mk _
      source' := Subtype.ext f.source
      target' := Subtype.ext f.target }
  let ρ : Path p q :=
    { toFun := fun r => ⟨toSpace g t (δ r), hmem _ (hf r)⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_quot_mk.comp ((continuous_sigmaMk :
          Continuous (Sigma.mk (β := fun _ : τ => stdSimplex ℝ (Fin 4)) t)).comp δ.continuous)) _
      source' := Subtype.ext ((congrArg (toSpace g t) δ.source).trans hp.symm)
      target' := Subtype.ext ((congrArg (toSpace g t) δ.target).trans hq.symm) }
  exact ⟨ρ, hT t δ ρ fun r => rfl, fun r => ⟨δ r, hf r, rfl,
    AffineMap.lineMap_apply_module _ _ _⟩⟩

/-- A weighted sum on a segment is between those at the ends. -/
theorem sum_mem_uIcc {y y' z : Fin 4 → ℝ} (hz : z ∈ segment ℝ y y') (w : Fin 4 → ℝ) :
    ∑ b, z b * w b ∈ uIcc (∑ b, y b * w b) (∑ b, y' b * w b) := by
  rw [← segment_eq_uIcc]
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  refine ⟨u, v, hu, hv, huv, ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- A disc holds its segments. -/
theorem discLevel_eq_of_segment {t : τ} {k : Fin 7} {c : ℝ} {y y' z : stdSimplex ℝ (Fin 4)}
    (hy : discLevel x t k y = c) (hy' : discLevel x t k y' = c)
    (hz : (z : Fin 4 → ℝ) ∈ segment ℝ (y : Fin 4 → ℝ) y') : discLevel x t k z = c := by
  have h := sum_mem_uIcc hz (discWeight x t k)
  simp only [← discLevel_eq_sum, hy, hy', uIcc_self, mem_singleton_iff] at h
  exact h

variable (hx : IsFlatCoordinates g x) (hV : flatSurface x g ⊆ V)

/-- The point of a lifted flag. -/
def liftedEnd (ψ : CellFlag (liftCoordinates G x)) : V :=
  ⟨toSpace g ψ.tetrahedron.1 (flagEnd (flagBelow ψ)), hV <| by
    obtain ⟨k, j, hj, -, hl⟩ := discLevel_flagPoint hx (flagBelow ψ)
    exact (toSpace_mem_flatSurface_iff hx).2 ⟨k, j, hj, hl⟩⟩

variable (place) in
/-- The value at the point of a lifted flag. -/
def liftedValue (ψ : CellFlag (liftCoordinates G x)) : G :=
  ψ.tetrahedron.2 * place ⟨ψ.tetrahedron.1, flagEnd (flagBelow ψ)⟩

omit [Group G] in
/-- The point of a lifted flag is on the surface. -/
theorem liftedEnd_mem (ψ : CellFlag (liftCoordinates G x)) :
    (liftedEnd hx hV ψ : g.space) ∈ flatSurface x g := by
  obtain ⟨k, j, hj, -, hl⟩ := discLevel_flagPoint hx (flagBelow ψ)
  exact (toSpace_mem_flatSurface_iff hx).2 ⟨k, j, hj, hl⟩

variable (hT : FollowsInTetrahedra V T place) (hκ' : DiffersByTranslations V place κ)
  (hκ : ∀ f, κ f * κ (g.partner f) = 1)

include hT hκ' in
/-- **Flags of one class are in one lift of the surface.** -/
theorem liftedIn_surface_of_wallSetoid {ψ₀ ψ : CellFlag (liftCoordinates G x)}
    (h : Carried.wallSetoid hx.matching hκ ψ₀ ψ) :
    LiftedIn T (Subtype.val ⁻¹' flatSurface x g) (liftedEnd hx hV ψ₀) (liftedValue place ψ₀)
      (liftedEnd hx hV ψ) (liftedValue place ψ) := by
  let J : CellFlag (liftCoordinates G x) → CellFlag (liftCoordinates G x) → Prop := fun a b =>
    LiftedIn T (Subtype.val ⁻¹' flatSurface x g) (liftedEnd hx hV a) (liftedValue place a)
      (liftedEnd hx hV b) (liftedValue place b)
  have hrefl : ∀ a, J a a := fun a =>
    ⟨Path.refl _, fun _ => liftedEnd_mem hx hV a, by rw [T.map_refl, mul_one]⟩
  have hsymm : ∀ {a b}, J a b → J b a := fun {a b} ⟨ρ, hρ, e⟩ =>
    ⟨ρ.symm, fun r => hρ _, by rw [T.toFun_symm, ← e, mul_inv_cancel_right]⟩
  have htrans : ∀ {a b c}, J a b → J b c → J a c := fun {a b c} hab ⟨ρ, hρ, e⟩ => by
    have h' := LiftedIn.trans hab ρ hρ
    rwa [e] at h'
  have hsame : ∀ a b, liftedEnd hx hV a = liftedEnd hx hV b →
      liftedValue place a = liftedValue place b → J a b := fun a b hp hv => by
    show LiftedIn _ _ _ _ _ _
    rw [← hp, ← hv]
    exact hrefl a
  refine flagSetoid_le (r := ⟨J, hrefl, hsymm, htrans⟩) (fun a => ?_) (fun a => ?_)
    (fun a => ?_) h
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag a
    obtain ⟨k, j, hj, hp, hl⟩ := discLevel_flagPoint hx φ
    obtain ⟨k', j', hj', hp', hl'⟩ := discLevel_flagPoint hx φ.endFlip
    have he : φ.endFlip.pieceOf hx.compatible = φ.pieceOf hx.compatible :=
      (φ.endPerm_pieceOf hx.compatible).1
    rw [hp, hp', Prod.mk.injEq, Prod.mk.injEq, Fin.castLE_inj] at he
    obtain ⟨-, rfl, rfl⟩ := he
    have hseg : ∀ z : stdSimplex ℝ (Fin 4),
        (z : Fin 4 → ℝ) ∈ segment ℝ (flagEnd φ : Fin 4 → ℝ) (flagEnd φ.endFlip) →
        toSpace g φ.tetrahedron z ∈ flatSurface x g := fun z hz =>
      (toSpace_mem_flatSurface_iff hx).2 ⟨_, _, hj, discLevel_eq_of_segment hl hl' hz⟩
    obtain ⟨ρ, hρ, hρs⟩ := exists_segmentPath hT φ.tetrahedron (flagEnd φ)
      (flagEnd φ.endFlip) (p := liftedEnd hx hV (liftFlag φ h))
      (q := liftedEnd hx hV (endPerm (liftCoordinates G x) (liftFlag φ h))) rfl rfl
      fun z hz => hV (hseg z hz)
    refine ⟨ρ, fun r => ?_, ?_⟩
    · obtain ⟨z, hz, e, -⟩ := hρs r
      rw [mem_preimage, e]
      exact hseg z hz
    · show h * place _ * _ = h * place _
      rw [mul_assoc]
      exact congrArg (h * ·) hρ
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag a
    rw [sidePerm_liftFlag]
    have e := flagEnd_sideFlip φ
    have key : ∀ φ' : CellFlag x, φ'.tetrahedron = φ.tetrahedron → flagEnd φ' = flagEnd φ →
        J (liftFlag φ h) (liftFlag φ' h) := fun φ' ht e' =>
      hsame _ _ (Subtype.ext (congrArg₂ (toSpace g) ht e').symm)
        (congrArg₂ (fun t y => h * place ⟨t, y⟩) ht e').symm
    refine key φ.sideFlip ?_ e
    unfold CellFlag.sideFlip flagAt
    split_ifs <;> rfl
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag a
    rw [sheetPerm_liftFlag hκ hx.matching]
    have e := flagEnd_sheetFlip hx φ
    have hin : toSpace g φ.tetrahedron (flagEnd φ) ∈ V := (liftedEnd hx hV (liftFlag φ h)).2
    refine hsame _ _ (Subtype.ext ((mk_gluedPoint (f := (φ.tetrahedron, φ.face))
      (flagEnd_face φ)).trans (congrArg (Quot.mk g.Glued) e))) ?_
    have hd := hκ' (φ.tetrahedron, φ.face) _ (flagEnd_face φ) hin
    show h * place ⟨φ.tetrahedron, flagEnd φ⟩ = h * κ (φ.tetrahedron, φ.face) *
      place ⟨(g.sheetFlip hx.matching φ).tetrahedron, flagEnd (g.sheetFlip hx.matching φ)⟩
    rw [← hd, e]
    group

/-- A lifted point of the surface lies on a piece of the class of a lifted flag. -/
def OnClass (hx : IsFlatCoordinates g x) (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    (place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G) (ψ₀ : CellFlag (liftCoordinates G x)) (c : G)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ (φ : CellFlag x) (k : Fin 7) (j : ℕ), φ.pieceOf hx.compatible =
      (p.1, k.castLE (by norm_num), j) ∧ discLevel x p.1 k p.2 = j + 1 ∧
    Carried.wallSetoid hx.matching hκ ψ₀ (liftFlag φ (c * (place p)⁻¹))

/-- Lifted flags of one piece are in one class. -/
theorem wallSetoid_liftFlag_of_pieceOf {φ φ' : CellFlag x}
    (e : φ.pieceOf hx.compatible = φ'.pieceOf hx.compatible) (h : G) :
    Carried.wallSetoid hx.matching hκ (liftFlag φ h) (liftFlag φ' h) := by
  have hc : IsCompatible (liftCoordinates G x) := fun t => hx.compatible t.1
  have key : ∀ χ : CellFlag x, (liftFlag χ h).pieceOf hc =
      ((χ.tetrahedron, h), (χ.pieceOf hx.compatible).2) := fun χ =>
    ((liftFlag χ h).eq_pieceOf hc rfl (by
      obtain ⟨ht, h1, h2, h3⟩ := χ.pieceOf_spec hx.compatible
      rw [ht] at h1 h3
      exact ⟨h1, h2, h3⟩)).symm
  have hoct : ∀ (t : τ × G) (k : Fin 10), 7 ≤ k.val → liftCoordinates G x (t, k) ≤ 1 :=
    fun t k hk => (hx.octagon t.1 k hk).le.trans zero_le_one
  refine (le_sup_left : circleSetoid _ _ ≤ flagSetoid _ _ _)
    (CellFlag.circle_of_pieceOf_eq hc hoct ?_)
  rw [key, key, e, ← (φ.pieceOf_spec hx.compatible).1, ← (φ'.pieceOf_spec hx.compatible).1, e]

include hκ' in
/-- Glued points lie on one class. -/
theorem onClass_of_glued {ψ₀ : CellFlag (liftCoordinates G x)} {c : G}
    {p p' : Σ _ : τ, stdSimplex ℝ (Fin 4)} (hp : OnClass hx hκ place ψ₀ c p)
    (hpV : Quot.mk g.Glued p ∈ V) (h : g.Glued p p') : OnClass hx hκ place ψ₀ c p' := by
  obtain ⟨t, y⟩ := p
  obtain ⟨t', y'⟩ := p'
  obtain ⟨a, ha, ht, hy'⟩ := (g.glued_iff _ _).1 h
  simp only at ha ht hy'
  subst ht
  obtain ⟨φ, k, j, hpiece, hlev, hcls⟩ := hp
  simp only at hpiece hlev
  have hj : j < x (t, k.castLE (by norm_num)) := by
    have := (φ.pieceOf_spec hx.compatible).2.1
    rw [hpiece] at this
    exact this
  obtain ⟨b, i, hba, harc⟩ := hx.exists_isPieceArc_of_near hj ha (by rw [hlev]; norm_num)
  obtain ⟨e, hae, hbe⟩ : ∃ e : Fin 4, a ≠ e ∧ b ≠ e :=
    (by decide : ∀ a b : Fin 4, ∃ e, a ≠ e ∧ b ≠ e) a b
  let φ' : CellFlag x := ⟨t, a, b, e, i, hba.symm, hae, hbe, harc.lt_arcSum⟩
  have hφ' : φ'.pieceOf hx.compatible = (t, k.castLE (by norm_num), j) :=
    (φ'.eq_pieceOf hx.compatible rfl harc).symm
  let h₀ := c * (place ⟨t, y⟩)⁻¹
  have hcls' : Carried.wallSetoid hx.matching hκ ψ₀ (liftFlag φ' h₀) :=
    Setoid.trans' _ hcls (wallSetoid_liftFlag_of_pieceOf hx hκ (hpiece.trans hφ'.symm) h₀)
  set φ'' := g.sheetPerm hx.matching φ' with hφ''
  have hstep : Carried.wallSetoid hx.matching hκ ψ₀ (liftFlag φ'' (h₀ * κ (t, a))) := by
    refine Setoid.trans' _ hcls' ?_
    rw [hφ'', ← sheetPerm_liftFlag hκ hx.matching φ' h₀]
    exact (le_sup_right : circleSetoid _ _ ≤ flagSetoid _ _ _) (circleSetoid_right _ _ _)
  obtain ⟨k', j', -, hp', -⟩ := discLevel_flagPoint hx φ''
  have harc' : IsPieceArc x ((g.partner (t, a)).1, k'.castLE (by norm_num), j') (g.partner (t, a)).2
      (g.vertexMap (t, a) b) i := by
    have := (φ''.pieceOf_spec hx.compatible).2
    rw [hp'] at this
    exact this
  refine ⟨φ'', k', j', hp', ?_, ?_⟩
  · have := hx.discLevel_partner hba harc harc' ha
    rw [hlev, sub_self] at this
    rw [hy']
    refine sub_eq_zero.1 (this.trans ?_)
    simp [signedBy]
  · convert hstep using 2
    have hd := hκ' (t, a) y ha hpV
    have hy'' : gluedPoint g (t, a) y = ⟨(g.partner (t, a)).1, y'⟩ := by
      rw [hy']
      exact Sigma.ext rfl (heq_of_eq (stdSimplex.ext (funext fun d => rfl)))
    rw [← hd, hy'']
    simp only [h₀]
    group

include hT hκ' in
/-- **Flags in one lift of the surface are in one class.** -/
theorem wallSetoid_of_liftedIn [Finite τ] {ψ₀ ψ : CellFlag (liftCoordinates G x)}
    (h : LiftedIn T (Subtype.val ⁻¹' flatSurface x g) (liftedEnd hx hV ψ₀) (liftedValue place ψ₀)
      (liftedEnd hx hV ψ) (liftedValue place ψ)) :
    Carried.wallSetoid hx.matching hκ ψ₀ ψ := by
  classical
  have := g.t2Space_space
  let Disc := Σ t : τ, Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))
  have hpoly : ∀ i : Disc, ∃ p : ℂ → stdSimplex ℝ (Fin 4), ContinuousOn p (closedBall 0 1) ∧
      p '' closedBall 0 1 =
        {y : stdSimplex ℝ (Fin 4) | discLevel x i.1 i.2.1 y = (i.2.2 : ℕ) + 1} := fun i => by
    obtain ⟨p, face, hp⟩ := exists_piece_polygon
      (hx.isPieceOfType_level (t := i.1) i.2.2.isLt (r := 0) (by norm_num))
    exact ⟨p, hp.continuousOn, by simpa only [add_zero] using hp.image_eq⟩
  choose p hpc hpi using hpoly
  have hlev : ∀ (i : Disc) (w : closedBall (0 : ℂ) 1),
      discLevel x i.1 i.2.1 (p i w) = (i.2.2 : ℕ) + 1 := fun i w =>
    (hpi i).subset (mem_image_of_mem _ w.2)
  have hmem : ∀ (i : Disc) (w : closedBall (0 : ℂ) 1),
      toSpace g i.1 (p i w) ∈ flatSurface x g := fun i w =>
    (toSpace_mem_flatSurface_iff hx).2 ⟨_, _, i.2.2.isLt, hlev i w⟩
  let f : Disc → C(closedBall (0 : ℂ) 1, (Subtype.val ⁻¹' flatSurface x g : Set V)) := fun i =>
    ⟨fun w => ⟨⟨toSpace g i.1 (p i w), hV (hmem i w)⟩, hmem i w⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_quot_mk.comp ((continuous_sigmaMk :
          Continuous (Sigma.mk (β := fun _ : τ => stdSimplex ℝ (Fin 4)) i.1)).comp
            (hpc i).domRestrict)) _) _⟩
  have hcov : ∀ y, ∃ i w, f i w = y := by
    rintro ⟨⟨q, hqV⟩, hq⟩
    induction q using Quot.ind with
    | mk q =>
      obtain ⟨k, j, hj, hl⟩ := (toSpace_mem_flatSurface_iff hx).1 hq
      obtain ⟨w, hw, hwq⟩ := (hpi ⟨q.1, k, ⟨j, hj⟩⟩).superset hl
      exact ⟨⟨q.1, k, ⟨j, hj⟩⟩, ⟨w, hw⟩, Subtype.ext (Subtype.ext (congrArg (toSpace g q.1) hwq))⟩
  choose e he using exists_planeChart_of_hasPieceCoordinates
    (S := flatSurface x g) (Retriangulate.hasPieceCoordinates_flatSurface hx)
  let ι : (Subtype.val ⁻¹' flatSurface x g : Set V) ≃ₜ flatSurface x g :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hV y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : ChartedSpace ℂ (Subtype.val ⁻¹' flatSurface x g : Set V) :=
    { atlas := univ
      chartAt := fun z => ι.toOpenPartialHomeomorph.trans (e (ι z)).symm
      mem_chart_source := fun z => ⟨mem_univ _, he (ι z)⟩
      chart_mem_atlas := fun _ => mem_univ _ }
  let one : PathTransport (Subtype.val ⁻¹' flatSurface x g : Set V) (Multiplicative (ZMod 2)) :=
    { toFun := fun _ => 1
      map_trans := fun _ _ => (one_mul 1).symm
      map_homotopic := fun _ => rfl }
  let P₀ : g.space → G → Prop := fun q c =>
    ∃ r, Quot.mk g.Glued r = q ∧ OnClass hx hκ place ψ₀ c r
  let Λ : (Subtype.val ⁻¹' flatSurface x g : Set V) → G → Multiplicative (ZMod 2) := fun y c =>
    if P₀ y.1.1 c then Multiplicative.ofAdd 1 else 1
  have hall : ∀ (q : Σ _ : τ, stdSimplex ℝ (Fin 4)) c, Quot.mk g.Glued q ∈ flatSurface x g →
      (P₀ (Quot.mk g.Glued q) c ↔ OnClass hx hκ place ψ₀ c q) := by
    refine fun q c hq => ⟨fun ⟨r, hr, hcl⟩ => ?_, fun hcl => ⟨q, rfl, hcl⟩⟩
    exact (mem_of_mk_eq (S := {r | OnClass hx hκ place ψ₀ c r ∧ Quot.mk g.Glued r ∈ V})
      (fun r hr r' hrr' => ⟨onClass_of_glued hx hκ' hκ hr.1 hr.2 hrr',
        (show Quot.mk g.Glued r = Quot.mk g.Glued r' from Quot.sound hrr') ▸ hr.2⟩)
      ⟨hcl, hr ▸ hV hq⟩ hr).1
  have hΛ : ∀ i (w z : closedBall (0 : ℂ) 1) (δ : Path w z) (k : G),
      Λ (f i z) (k * T.toFun ((δ.map (f i).continuous).map continuous_subtype_val)) =
        Λ (f i w) k * one.toFun (δ.map (f i).continuous) := by
    intro i w z δ k
    have hT' := hT i.1 (δ.map (hpc i).domRestrict)
      ((δ.map (f i).continuous).map continuous_subtype_val) fun r => rfl
    simp only [Set.domRestrict_apply] at hT'
    have key : ∀ (u v : closedBall (0 : ℂ) 1) (c c' : G),
        c' * (place ⟨i.1, p i v⟩)⁻¹ = c * (place ⟨i.1, p i u⟩)⁻¹ →
        OnClass hx hκ place ψ₀ c ⟨i.1, p i u⟩ → OnClass hx hκ place ψ₀ c' ⟨i.1, p i v⟩ := by
      rintro u v c c' hcc ⟨ξ, k₁, j, hξ, hl, hcls⟩
      refine ⟨ξ, k₁, j, hξ, ?_, hcc ▸ hcls⟩
      have hj : j < x (i.1, k₁.castLE (by norm_num)) := by
        have := (ξ.pieceOf_spec hx.compatible).2.1
        rw [hξ] at this
        exact this
      obtain ⟨rfl, rfl⟩ := hx.eq_of_near hj i.2.2.isLt (y := p i u)
        (by rw [hl]; norm_num) (by rw [hlev]; norm_num)
      exact hlev i v
    have e1 : k * (place ⟨i.1, p i w⟩)⁻¹ =
        k * T.toFun ((δ.map (f i).continuous).map continuous_subtype_val) *
          (place ⟨i.1, p i z⟩)⁻¹ := by
      rw [← hT']
      group
    show _ = _ * 1
    rw [mul_one]
    refine if_congr ?_ rfl rfl
    exact (hall ⟨i.1, p i z⟩ _ (hmem i z)).trans
      (⟨key z w _ _ e1, key w z _ _ e1.symm⟩ : _ ↔ OnClass hx hκ place ψ₀ k ⟨i.1, p i w⟩) |>.trans
        (hall ⟨i.1, p i w⟩ _ (hmem i w)).symm
  obtain ⟨ρ, hρ, hρe⟩ := h
  let γ : Path (⟨_, liftedEnd_mem hx hV ψ₀⟩ : (Subtype.val ⁻¹' flatSurface x g : Set V))
      ⟨_, liftedEnd_mem hx hV ψ⟩ :=
    { toFun := fun r => ⟨ρ r, hρ r⟩
      continuous_toFun := ρ.continuous.subtype_mk _
      source' := Subtype.ext ρ.source
      target' := Subtype.ext ρ.target }
  have hkey := follows_of_discMap T one (Λ := Λ) (ChartedSpace.semilocallySimplyConnected ℂ _)
    f hcov hΛ γ (liftedValue place ψ₀)
  have hγ : γ.map continuous_subtype_val = ρ := by ext; rfl
  rw [hγ, hρe] at hkey
  have hon : ∀ χ : CellFlag (liftCoordinates G x), Carried.wallSetoid hx.matching hκ ψ₀ χ ↔
      OnClass hx hκ place ψ₀ (liftedValue place χ)
        ⟨χ.tetrahedron.1, flagEnd (flagBelow χ)⟩ := by
    intro χ
    obtain ⟨ξ, h, rfl⟩ := exists_liftFlag χ
    have hv : liftedValue place (liftFlag ξ h) * (place ⟨ξ.tetrahedron, flagEnd ξ⟩)⁻¹ = h :=
      mul_inv_cancel_right _ _
    obtain ⟨k, j, hj, hp, hl⟩ := discLevel_flagPoint hx ξ
    refine ⟨fun hc => ⟨ξ, k, j, hp, hl, by
      show Carried.wallSetoid hx.matching hκ ψ₀ (liftFlag ξ
        (h * place ⟨ξ.tetrahedron, flagEnd ξ⟩ * (place ⟨ξ.tetrahedron, flagEnd ξ⟩)⁻¹))
      rwa [mul_inv_cancel_right]⟩, ?_⟩
    rintro ⟨ξ', k', j', hp', hl', hc⟩
    have hc' : Carried.wallSetoid hx.matching hκ ψ₀ (liftFlag ξ' h) := hv ▸ hc
    refine Setoid.trans' _ hc' (wallSetoid_liftFlag_of_pieceOf hx hκ (hp'.trans ?_) h)
    have hj' : j' < x (ξ.tetrahedron, k'.castLE (by norm_num)) := by
      have := (ξ'.pieceOf_spec hx.compatible).2.1
      rw [hp'] at this
      exact this
    obtain ⟨rfl, rfl⟩ := hx.eq_of_near hj' hj (y := flagEnd ξ)
      (by change discLevel x ξ.tetrahedron k' (flagEnd ξ) = _ at hl'; rw [hl']; norm_num)
      (by rw [hl]; norm_num)
    exact hp.symm
  have h0 : P₀ (liftedEnd hx hV ψ₀ : g.space) (liftedValue place ψ₀) :=
    (hall _ _ (liftedEnd_mem hx hV ψ₀)).2 ((hon ψ₀).1 (Setoid.refl' _ _))
  simp only [Λ, one, mul_one, if_pos h0] at hkey
  by_cases hψ : P₀ (liftedEnd hx hV ψ : g.space) (liftedValue place ψ)
  · exact (hon ψ).2 ((hall _ _ (liftedEnd_mem hx hV ψ)).1 hψ)
  · rw [if_neg hψ] at hkey
    exact absurd hkey (by decide)

end LowDimensionalTopology.Tower

end
