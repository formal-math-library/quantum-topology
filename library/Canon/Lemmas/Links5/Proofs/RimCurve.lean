/-
Null rims of discs are contractible curves on the surface.
-/
import Canon.Lemmas.Links5.Proofs.NullLoops
import Canon.Lemmas.Links5.Proofs.PatternSurface
import Canon.Lemmas.Port.Topology.CircleMapLoop
import Canon.Surface.Curve

/-!
# Rims of discs as curves on a surface

A disc in the complement of a surface has its rim on the surface. In the pattern of the disc the
rim consists of the arcs in the new lakes of the cut complex, the copies of the polygons. A curve
on the surface draws the rim when it runs through the same polygons and sides.

## Main definitions

* `Links5.Rim`, `Links5.RimArcs`: the rim, and its arcs kept apart.
* `Links5.IsRimCurve`: a map of the rim to the surface that draws it.

## Main results

* `Links5.isRimNull_iff_forall_loop`: null rims are those whose loops are null-homotopic.
* `Links5.isRimNull_iff_isContractibleCurve`: the rim of a disc is null exactly when it is a
  contractible curve on the surface.
-/

open Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} (D : (C.cut P).Pattern)

/-- A point on the rim: one on the side of an arc in a new lake. -/
def IsOnRim (q : Point D.count) : Prop :=
  ∃ p, q.1 = cutEquiv P (.beside p)

/-- A point seen from the other arc of the rim that ends there. -/
noncomputable def rimStep : Equiv.Perm (Point D.count) :=
  D.flipPoint * D.gluePoint * D.flipPoint

variable {D}

/-- The way round a new lake is the way round the polygon. -/
theorem iterate_next_beside (n : ℕ) (p : Point P.count) :
    (C.cut P).next^[n] (cutEquiv P (.beside p)) =
      cutEquiv P (.beside (((P.arc * P.flipPoint) ^ n) p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, cut_next, pow_succ' (P.arc * P.flipPoint),
      Equiv.Perm.mul_apply]
    rfl

/-- The other end of an arc that starts on the rim is on the rim. -/
theorem IsOnRim.arc {q : Point D.count} (h : IsOnRim D q) : IsOnRim D (D.arc q) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨n, hn⟩ := (D.sameRegion_arc q).exists_nat_pow_eq
  rw [hp, Equiv.Perm.coe_pow, iterate_next_beside] at hn
  exact ⟨_, hn.symm⟩

/-- The next arc of the rim lies beside the same arc of the surface, in the glued region. -/
theorem fst_rimStep {q : Point D.count} {p : Point P.count} (h : q.1 = cutEquiv P (.beside p)) :
    (rimStep D q).1 =
      cutEquiv P (.beside (if C.kind p.1 = .glued then P.gluePoint (P.arc p) else p)) := by
  simp only [rimStep, Equiv.Perm.mul_apply, fst_flipPoint, fst_gluePoint, h, cut_flip, cut_glue,
    cutFlip, cutGlue]
  split_ifs <;> rfl

/-- At a point in the boundary there is no other arc of the rim. -/
theorem rimStep_eq_self {q : Point D.count} {p : Point P.count} (h : q.1 = cutEquiv P (.beside p))
    (hk : C.kind p.1 ≠ .glued) : rimStep D q = q := by
  have e : D.gluePoint (D.flipPoint q) = D.flipPoint q := D.gluePoint_eq_self <| by
    rwa [fst_flipPoint, h, cut_flip, cut_kind]
  simp [rimStep, e]

/-- The next arc at a point of the rim is on the rim. -/
theorem IsOnRim.rimStep {q : Point D.count} (h : IsOnRim D q) : IsOnRim D (rimStep D q) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, fst_rimStep hp⟩

/-- Two steps at a point of the rim lead back. -/
theorem rimStep_rimStep (q : Point D.count) : rimStep D (rimStep D q) = q := by
  simp [rimStep, D.gluePoint_gluePoint]

variable (D)

/-- The changes of the point and the arc of a flag of the rim. -/
noncomputable def rimChanges : Fin 2 → Equiv.Perm {q // IsOnRim D q} :=
  ![D.arc.subtypePerm fun q => ⟨fun h => D.arc_arc q ▸ h.arc, IsOnRim.arc⟩,
    (rimStep D).subtypePerm fun q => ⟨fun h => rimStep_rimStep q ▸ h.rimStep, IsOnRim.rimStep⟩]

/-- The changes of the point inside an arc of the rim. -/
noncomputable def rimArcChanges : Fin 2 → Equiv.Perm {q // IsOnRim D q} :=
  ![rimChanges D 0, 1]

/-- The rim of a disc in the complement of a surface. -/
abbrev Rim : Type := FlagSpace (rimChanges D)

/-- The arcs of the rim, kept apart. -/
abbrev RimArcs : Type := FlagSpace (rimArcChanges D)

variable {D}

/-- The map `ρ` draws the rim: it carries the arcs of the rim into polygons, and the points between
them to points inside the sides on which they lie. -/
def IsRimCurve (ρ : C(Rim D, PatternSurface P)) : Prop :=
  ∃ α : C(RimArcs D, Polygons P),
    (∀ q z, ρ (.point _ q z) = gluePolygons P (α (.point _ q z))) ∧
      ∀ (q : {q // IsOnRim D q}) (p : Point P.count), q.1.1 = cutEquiv P (.beside p) →
        ∃ z, z.1 1 ≠ 0 ∧ z.1 2 = 0 ∧
          (α (.point _ q (stdSimplex.vertex 0)) = .point _ p z ∨
            α (.point _ q (stdSimplex.vertex 0)) = .point _ (P.arc p) z)

/-- Flags of the surface that share a point inside a side. -/
theorem eq_of_sharesCells_side {z : stdSimplex ℝ (Fin 3)} (hz : z.1 1 ≠ 0) {x y : Point P.count}
    (h : SharesCells (surfaceChanges P) z.1 x y) :
    y = x ∨ y = P.gluePoint x ∨ z.1 0 = 0 ∧ (y = P.arc x ∨ y = P.arc (P.gluePoint x)) := by
  induction h with
  | rel x y h =>
    obtain ⟨i, hi, rfl⟩ := h
    fin_cases i
    · exact .inr (.inr ⟨hi, .inl rfl⟩)
    · exact absurd hi hz
    · exact .inr (.inl rfl)
  | refl x => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | rfl | ⟨h0, rfl | rfl⟩ <;>
      simp [*, P.arc_arc, P.arc_gluePoint, P.gluePoint_gluePoint]
  | trans x y w _ _ ih ih' =>
    rcases ih with rfl | rfl | ⟨h0, rfl | rfl⟩ <;> rcases ih' with rfl | rfl | ⟨h0', rfl | rfl⟩ <;>
      simp [*, P.arc_arc, P.arc_gluePoint, P.gluePoint_gluePoint]

variable {G : Type} [Group G] {τ : PathTransport (PatternSurface P) G} {u : Polygons P → G}

/-- The potentials of glued polygons at one point inside a side differ as those at an end do. -/
theorem potential_eq_of_gluePolygons_eq (hu : (τ.comap (gluePolygons P)).IsPotentialOn univ u)
    {p x y : Point P.count} {z w : stdSimplex ℝ (Fin 3)} (hz : z.1 1 ≠ 0) (hz' : z.1 2 = 0)
    (hk : C.kind p.1 = .glued) (hx : x = p ∨ x = P.arc p)
    (hy : y = P.gluePoint (P.arc p) ∨ y = P.arc (P.gluePoint (P.arc p)))
    (h : gluePolygons P (.point _ x z) = gluePolygons P (.point _ y w)) :
    u (.point _ y w) = u (.point _ (P.gluePoint (P.arc p)) (stdSimplex.vertex 0)) *
      (u (.point _ (P.arc p) (stdSimplex.vertex 0)))⁻¹ * u (.point _ x z) := by
  obtain ⟨rfl, h⟩ := FlagSpace.point_eq_point_iff.1 h
  have hne : ∀ p : Point P.count, C.kind p.1 = .glued → P.gluePoint p ≠ p := fun p hk e =>
    (C.glue_ne_iff p.1).2 hk (by rw [← P.fst_gluePoint, e])
  have h₁ := gluePoint_arc_ne_self p
  have h₂ := gluePoint_arc_ne_self (P.arc p)
  have h₃ := hne p hk
  have h₄ := hne (P.arc p) ((P.kind_arc p).trans hk)
  rw [P.arc_gluePoint, P.arc_arc] at hy
  rw [P.arc_arc] at h₂
  -- the flags are glued, up to a change of the end of the side
  have hu' : u (.point _ y z) = u (.point _ (P.gluePoint x) z) := by
    rcases eq_of_sharesCells_side hz h with e | rfl | ⟨h0, e | rfl⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · rfl
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [P.arc_arc]
    · exact congrArg u (FlagSpace.point_step (i := 0) h0 _)
  rw [hu', potential_gluePoint hu x hz']
  rcases hx with rfl | rfl
  · have e := (isFlatLabelling_of_isPotentialOn hu).2 x
    dsimp only at e
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul, P.arc_gluePoint] at e
    rw [← P.arc_gluePoint, P.arc_gluePoint, e]
  · rfl

/-- **Null rims seen by path transports**: those on which all pull-backs have potentials. -/
theorem isRimNull_iff_forall_transport {ρ : C(Rim D, PatternSurface P)} (hρ : IsRimCurve ρ) :
    IsRimNull D ↔ ∀ (G : Type) [Group G] (τ : PathTransport (PatternSurface P) G),
      ∃ g, (τ.comap ρ).IsPotentialOn univ g := by
  obtain ⟨α, hα, hside⟩ := hρ
  -- the points where two arcs of the rim meet
  have hmeet : ∀ {G : Type} [Group G] {τ : PathTransport (PatternSurface P) G}
      {u : Polygons P → G}, (τ.comap (gluePolygons P)).IsPotentialOn univ u →
      ∀ (q : {q // IsOnRim D q}) (p : Point P.count), q.1.1 = cutEquiv P (.beside p) →
        C.kind p.1 = .glued → u (α (.point _ (rimChanges D 1 q) (stdSimplex.vertex 0))) =
          u (.point _ (P.gluePoint (P.arc p)) (stdSimplex.vertex 0)) *
            (u (.point _ (P.arc p) (stdSimplex.vertex 0)))⁻¹ *
              u (α (.point _ q (stdSimplex.vertex 0))) := by
    intro G _ τ u hu q p hq hk
    have hq' := fst_rimStep hq
    rw [if_pos hk] at hq'
    obtain ⟨z, hz₁, hz₂, hx⟩ := hside q p hq
    obtain ⟨w, -, -, hy⟩ := hside (rimChanges D 1 q) _ hq'
    have e : gluePolygons P (α (.point _ q (stdSimplex.vertex 0))) =
        gluePolygons P (α (.point _ (rimChanges D 1 q) (stdSimplex.vertex 0))) := by
      rw [← hα, ← hα, FlagSpace.point_step (i := 1) (by simp)]
    obtain ⟨x, hx, hx'⟩ : ∃ x, (x = p ∨ x = P.arc p) ∧
        α (.point _ q (stdSimplex.vertex 0)) = .point _ x z := by
      rcases hx with h | h
      exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
    obtain ⟨y, hy, hy'⟩ : ∃ y, (y = P.gluePoint (P.arc p) ∨ y = P.arc (P.gluePoint (P.arc p))) ∧
        α (.point _ (rimChanges D 1 q) (stdSimplex.vertex 0)) = .point _ y w := by
      rcases hy with h | h
      exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
    rw [hx', hy'] at e ⊢
    exact potential_eq_of_gluePolygons_eq hu hz₁ hz₂ hk hx hy e
  -- inside an arc the transport is read in its polygon
  have harc : ∀ {G : Type} [Group G] {τ : PathTransport (PatternSurface P) G}
      {u : Polygons P → G}, (τ.comap (gluePolygons P)).IsPotentialOn univ u →
      ∀ (q : {q // IsOnRim D q}) {z z' : stdSimplex ℝ (Fin 2)} (γ : Path z z'),
        (τ.comap ρ).toFun (γ.map (FlagSpace.continuous_point q)) =
          (u (α (.point _ q z)))⁻¹ * u (α (.point _ q z')) := by
    intro G _ τ u hu q z z' γ
    refine Eq.trans ?_ (hu ((γ.map (FlagSpace.continuous_point q)).map α.continuous)
      fun _ => mem_univ _)
    exact τ.toFun_congr _ _ fun t => hα q (γ t)
  constructor
  · intro h G _ τ
    obtain ⟨u, hu, -⟩ := FlagSpace.exists_isPotentialOn_univ (i := 2) rfl
      (τ.comap (gluePolygons P))
    obtain ⟨lam, hlam⟩ := h G _ (isFlatLabelling_of_isPotentialOn hu)
    refine ⟨FlagSpace.lift (F := fun q z => lam q.1 * u (α (.point _ q z))) ?_,
      FlagSpace.isPotentialOn_univ fun q z z' γ => ?_⟩
    · intro i q z hz
      obtain ⟨p, hp⟩ := q.2
      fin_cases i
      · exact congrArg₂ (· * ·) (hlam q p hp).1
          (congrArg (u ∘ α) (FlagSpace.point_step (s := rimArcChanges D) (i := 0) hz q))
      · obtain rfl : z = stdSimplex.vertex 0 := by
          have := stdSimplex.add_eq_one z
          have h1 : z 1 = 0 := hz
          ext i
          fin_cases i <;> simp_all
        by_cases hk : C.kind p.1 = .glued
        · have e := (hlam q p hp).2
          rw [← eq_mul_inv_iff_mul_eq] at e
          show lam (rimStep D q.1) * u (α (.point _ (rimChanges D 1 q) _)) = _
          rw [hmeet hu q p hp hk]
          have e' : lam (rimStep D q.1) = _ := e
          rw [e']
          group
        · have e : rimChanges D 1 q = q := Subtype.ext (rimStep_eq_self hp hk)
          simp only [Fin.mk_one, e]
    · rw [harc hu]
      simp only [FlagSpace.lift_point]
      group
  · intro h G _ ψ hψ
    obtain ⟨τ, u, hu, -, hψu⟩ := exists_transport_of_isFlatLabelling hψ
    obtain ⟨g, hg⟩ := h G τ
    classical
    let v : {q // IsOnRim D q} → stdSimplex ℝ (Fin 2) → G := fun q z =>
      g (.point _ q z) * (u (α (.point _ q z)))⁻¹
    have hv : ∀ q z z', v q z = v q z' := fun q z z' => by
      have e := (harc hu q (PathConnectedSpace.somePath z' z)).symm.trans (hg _ fun _ => mem_univ _)
      simp only [v]
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, e, mul_inv_cancel_left]
    refine ⟨fun q => if h : IsOnRim D q then v ⟨q, h⟩ (stdSimplex.vertex 1) else 1,
      fun q p hp => ?_⟩
    have hq : IsOnRim D q := ⟨p, hp⟩
    have hstep : D.flipPoint (D.gluePoint (D.flipPoint q)) = rimStep D q := rfl
    beta_reduce
    rw [hstep, dif_pos hq, dif_pos hq.arc, dif_pos hq.rimStep]
    constructor
    · exact congrArg₂ (fun a b => g a * (u (α b))⁻¹)
        (FlagSpace.point_step (s := rimChanges D) (i := 0) (by simp) ⟨q, hq⟩)
        (FlagSpace.point_step (s := rimArcChanges D) (i := 0) (by simp) ⟨q, hq⟩)
    · rw [hv _ _ (stdSimplex.vertex 0), hv ⟨q, hq⟩ _ (stdSimplex.vertex 0)]
      by_cases hk : C.kind p.1 = .glued
      · have e : g (.point _ (rimChanges D 1 ⟨q, hq⟩) (stdSimplex.vertex 0)) =
            g (.point _ ⟨q, hq⟩ (stdSimplex.vertex 0)) :=
          congrArg g (FlagSpace.point_step (i := 1) (by simp) _)
        have e' := hmeet hu ⟨q, hq⟩ p hp hk
        rw [hψu, hψu] at e'
        show g (.point _ (rimChanges D 1 ⟨q, hq⟩) (stdSimplex.vertex 0)) *
          (u (α (.point _ (rimChanges D 1 ⟨q, hq⟩) (stdSimplex.vertex 0))))⁻¹ * _ = _
        rw [e, e']
        simp only [v]
        group
      · simp only [rimStep_eq_self hp hk, P.gluePoint_eq_self ((P.kind_arc p).trans_ne hk)]

/-- **Null rims are those whose loops are null-homotopic in the surface.** -/
theorem isRimNull_iff_forall_loop {ρ : C(Rim D, PatternSurface P)} (hρ : IsRimCurve ρ) :
    IsRimNull D ↔ ∀ x (γ : Path x x), (γ.map ρ.continuous).Homotopic (Path.refl (ρ x)) :=
  (isRimNull_iff_forall_transport hρ).trans (forall_loop_map_homotopic_refl_iff ρ).symm

/-- **The rim of a disc is null exactly when it is a contractible curve.** The rim is drawn on the
surface as a simple closed curve. -/
theorem isRimNull_iff_isContractibleCurve {ρ : C(Rim D, PatternSurface P)} (hρ : IsRimCurve ρ)
    (hi : Function.Injective ρ) (hc : Surface.IsSimpleClosedCurve (range ρ)) :
    IsRimNull D ↔ Surface.IsContractibleCurve (range ρ) := by
  rw [isRimNull_iff_forall_loop hρ]
  have hemb : IsEmbedding ρ := (ρ.continuous.isClosedEmbedding hi).isEmbedding
  constructor
  · intro h
    obtain ⟨γ, hγ, hr⟩ := hc
    have hmem : ∀ z, γ z ∈ range ρ := fun z => hr ▸ mem_range_self z
    let β : C(Circle, Rim D) := ⟨fun z => hemb.toHomeomorph.symm ⟨γ z, hmem z⟩,
      hemb.toHomeomorph.symm.continuous.comp (hγ.continuous.subtype_mk _)⟩
    have hβ : ∀ z, ρ (β z) = γ z := fun z =>
      congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨γ z, hmem z⟩)
    refine ⟨⟨γ, hγ.continuous⟩, hγ, hr, γ 1, ?_⟩
    have e := Port.homotopic_circleCurve (h (β 1) (Port.turnLoop.map β.continuous))
    convert e using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
      obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi z <;>
      simp [Path.circleCurve_exp', Port.turnLoop, hβ]
  · rintro ⟨γ, hγ, hr, hn⟩ x δ
    have hmem : ∀ x, ρ x ∈ range γ := fun x => hr ▸ mem_range_self x
    let β : C(Rim D, Circle) := ⟨fun x => hγ.toHomeomorph.symm ⟨ρ x, hmem x⟩,
      hγ.toHomeomorph.symm.continuous.comp (ρ.continuous.subtype_mk _)⟩
    have hβ : ∀ x, γ (β x) = ρ x := fun x =>
      congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ⟨ρ x, hmem x⟩)
    have e := (hn.path_map_homotopic' (δ.map β.continuous) (Path.refl (β x))).pathCast
      (hβ x).symm (hβ x).symm
    convert e using 1 <;> exact Path.ext (funext fun t => (hβ _).symm)

end Links5
