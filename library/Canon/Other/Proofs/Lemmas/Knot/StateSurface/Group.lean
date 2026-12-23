import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Injective
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Runs
import Canon.Other.Proofs.Lemmas.GroupTheory.AmalgamPower

/-!
# The group of the state surface and its Dehn labelling

The free group on the faces and the sides, and the free group on the crossings and the sides, are
glued along the free group on the bands of the two-sheeted cover of the state graph. Both maps are
injective, as band paths inject. The regions of the `A`-state form a tree, along which the letters
of the faces are corrected to labels that satisfy Dehn's relation at every crossing, such that the
crossings read the free group on them and no power of a meridian reads as a loop.

## Main results

* `Canon.UnorientedDiagram.IsPlanar.exists_dehnLabels`
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- A joined run may start at any slot of the side where it starts. -/
theorem SidesJoin.congr_left {k k₁ y : Fin D.numCrossings × Fin 4}
    {L : List (Fin D.numCrossings × Fin 4)} (h : D.side k₁ = D.side k) (hj : D.SidesJoin k L y) :
    D.SidesJoin k₁ L y := by
  cases L with
  | nil => exact h.trans hj
  | cons x L => exact ⟨h.trans hj.1, hj.2⟩

variable (D)

/-- The letters of the two factors: the faces and the crossings. -/
abbrev SurfaceLetter : Bool → Type
  | false => D.GluedFace Finset.univ
  | true => Fin D.numCrossings

/-- The reading of a band in the faces: from the face on its left to the one at its far end. -/
def faceStep (x : Fin D.numCrossings × Fin 4) : FreeGroup (D.GluedFace Finset.univ) :=
  (FreeGroup.of (D.leftFace Finset.univ x))⁻¹ *
    FreeGroup.of (D.leftFace Finset.univ (D.arcPartner true x))

/-- The reading of a band in the crossings: its crossing with the sense of passing it. -/
def crossingStep (x : Fin D.numCrossings × Fin 4) : FreeGroup (Fin D.numCrossings) :=
  FreeGroup.mk [(x.1, decide (x.2 < 2))]

/-- The readings of a band in the two factors. -/
def surfaceStep : ∀ P, Fin D.numCrossings × Fin 4 → FreeGroup (D.SurfaceLetter P)
  | false => D.faceStep
  | true => D.crossingStep

/-- The slot by which a band of the cover is left, passed forwards or backwards. -/
def coverSlot (l : (Fin D.numCrossings × Bool) × Bool) : Fin D.numCrossings × Fin 4 :=
  if l.2 then (l.1.1, if l.1.2 then 2 else 0)
  else D.arcPartner true (l.1.1, if l.1.2 then 2 else 0)

/-- The free group on the bands of the cover in one factor. -/
def bandHom {α : Type*} (f : Fin D.numCrossings × Fin 4 → FreeGroup α) :
    FreeGroup (Fin D.numCrossings × Bool) →* FreeGroup (α ⊕ D.Side) :=
  FreeGroup.lift fun g => bandValue f (D.coverSlot (g, true))

/-- The inclusions of the free group on the bands of the cover. -/
def surfaceMaps (P : Bool) :
    FreeGroup (Fin D.numCrossings × Bool) →* FreeGroup (D.SurfaceLetter P ⊕ D.Side) :=
  D.bandHom (D.surfaceStep P)

variable {D}

/-- A band passed backwards reads the inverse. -/
theorem surfaceStep_bandPartner (P : Bool) (x : Fin D.numCrossings × Fin 4) :
    D.surfaceStep P (D.arcPartner true x) = (D.surfaceStep P x)⁻¹ := by
  cases P
  · simp [surfaceStep, faceStep, arcPartner_arcPartner]
  · obtain ⟨c, s⟩ := x
    fin_cases s <;>
      simp [surfaceStep, crossingStep, arcPartner_true_apply, FreeGroup.inv_mk, FreeGroup.invRev]

/-- Every slot is left by a band of the cover, passed forwards or backwards. -/
theorem exists_coverSlot (x : Fin D.numCrossings × Fin 4) : ∃ l, D.coverSlot l = x := by
  obtain ⟨c, s⟩ := x
  fin_cases s
  · exact ⟨((c, false), true), rfl⟩
  · exact ⟨((c, true), false), by simp [coverSlot, arcPartner_true_apply]⟩
  · exact ⟨((c, true), true), rfl⟩
  · exact ⟨((c, false), false), by simp [coverSlot, arcPartner_true_apply]⟩

/-- The inclusions send a word in the bands of the cover to the value of its slots. -/
theorem surfaceMaps_mk (P : Bool) (L : List ((Fin D.numCrossings × Bool) × Bool)) :
    D.surfaceMaps P (FreeGroup.mk L) = bandsValue (D.surfaceStep P) (L.map D.coverSlot) := by
  rw [surfaceMaps, bandHom, FreeGroup.lift_mk, bandsValue, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  obtain ⟨g, b⟩ := l
  cases b
  · simp [coverSlot, bandValue, betweenSides, surfaceStep_bandPartner, arcPartner_arcPartner,
      mul_assoc]
  · rfl

/-- A reduced word in the bands of the cover runs without backtracking. -/
theorem noBacktrack_map_coverSlot {L : List ((Fin D.numCrossings × Bool) × Bool)}
    (h : FreeGroup.IsReduced L) : D.NoBacktrack (L.map D.coverSlot) := by
  refine (List.isChain_map _).2 (h.imp ?_)
  rintro ⟨⟨c, e⟩, b⟩ ⟨⟨c', e'⟩, b'⟩ hab hc
  cases e <;> cases e' <;> cases b <;> cases b' <;>
    simp_all [coverSlot, arcPartner_true_apply]

/-- A side is not that of the arc partner. -/
theorem side_arcPartner_ne (x : Fin D.numCrossings × Fin 4) :
    D.side (D.arcPartner false x) ≠ D.side x := by
  rw [side_arcPartner]
  exact side_edge_ne x

/-- A run without backtracking reads a reduced word in the crossings. -/
theorem SidesJoin.runValue_crossingStep_ne_one {k y : Fin D.numCrossings × Fin 4}
    {L : List (Fin D.numCrossings × Fin 4)} (hj : D.SidesJoin k L y) (hn : D.NoBacktrack L)
    (hne : L ≠ []) : runValue D.crossingStep L ≠ 1 := by
  have hval : ∀ L, runValue D.crossingStep L =
      FreeGroup.mk (L.map fun x => (x.1, decide (x.2 < 2))) := fun L => by
    induction L with
    | nil => simp [runValue, ← FreeGroup.one_eq_mk]
    | cons x L ih =>
      rw [runValue, List.map_cons, List.prod_cons, ← runValue, ih, crossingStep, FreeGroup.mul_mk]
      rfl
  have hred : FreeGroup.IsReduced (L.map fun x => (x.1, decide (x.2 < 2))) := by
    clear hne
    induction L generalizing k with
    | nil => exact .nil
    | cons x L ih =>
      refine List.isChain_cons.2 ⟨fun l hl => ?_, ih hj.2 hn.tail⟩
      rcases L with _ | ⟨z, L⟩
      · simp at hl
      simp at hl
      subst hl
      have hs : D.side (D.arcPartner true x) = D.side z := hj.2.1
      have hz : z ≠ D.arcPartner true x := hn.rel
      have hP := side_arcPartner_ne (D.arcPartner true x)
      obtain ⟨c, s⟩ := x
      obtain ⟨c', s'⟩ := z
      rintro (rfl : c = c')
      have hP' : (c, s') ≠ D.arcPartner false (D.arcPartner true (c, s)) := fun h =>
        hP (by rw [← h]; exact hs.symm)
      revert hz hP'
      fin_cases s <;> fin_cases s' <;>
        simp [arcPartner_true_apply, arcPartner_false_apply]
  classical
  intro h
  rw [hval, ← FreeGroup.toWord_eq_nil_iff, FreeGroup.toWord_mk, hred.reduce_eq] at h
  simp [hne] at h

/-- The reading of a band path in all the faces is its run of face steps between the faces at its
ends. -/
theorem reading_eq_runValue :
    ∀ (L : List (Fin D.numCrossings × Fin 4)) (k k' : Fin D.numCrossings × Fin 4),
      D.reading Finset.univ k L k' = FreeGroup.of (D.leftFace Finset.univ k) *
        runValue D.faceStep L * (FreeGroup.of (D.leftFace Finset.univ k'))⁻¹ := by
  intro L
  induction L with
  | nil => simp [reading, transfer, runValue]
  | cons x L ih => intro k k'; simp [reading, transfer, ih, runValue, faceStep, mul_assoc]

/-- In an adequate planar code no closed run reads trivially, in either factor. -/
theorem IsPlanar.noTrivialRun (hD : D.IsPlanar) (hA : D.IsAAdequate) :
    ∀ P, NoTrivialRun (D.surfaceStep P)
  | false => fun x L y hj hn hxy h => by
    refine (hD.pathsInject hA Finset.univ x (x :: L) x (List.cons_ne_nil _ _)
      (hj.congr_right hxy.symm) hn (fun z _ => Finset.mem_univ _) rfl ?_).2 rfl
    rw [reading_eq_runValue, show runValue D.faceStep (x :: L) = 1 from h, mul_one,
      mul_inv_cancel]
  | true => fun x L y hj hn _ => hj.runValue_crossingStep_ne_one hn (List.cons_ne_nil _ _)

/-- In an adequate planar code the free group on the bands of the cover injects in both factors. -/
theorem IsPlanar.surfaceMaps_injective (hD : D.IsPlanar) (hA : D.IsAAdequate) (P : Bool) :
    Function.Injective (D.surfaceMaps P) := by
  classical
  refine (injective_iff_map_eq_one _).2 fun w h => by_contra fun hw => ?_
  rw [← FreeGroup.mk_toWord (x := w), surfaceMaps_mk] at h
  exact bandsValue_ne_one (hD.noTrivialRun hA P)
    (by simpa [FreeGroup.toWord_eq_nil_iff] using hw)
    (noBacktrack_map_coverSlot FreeGroup.isReduced_toWord) h

/-- A value between two sides from the bands of the cover is that of a run. -/
theorem IsPlanar.exists_run_of_mem_range (hD : D.IsPlanar) (hA : D.IsAAdequate) {P : Bool}
    {a b : D.Side} {g : FreeGroup (D.SurfaceLetter P)} (hab : a ≠ b)
    (h : betweenSides a g b ∈ (D.surfaceMaps P).range) :
    ∃ x L y, D.side x = a ∧ D.side y = b ∧ D.SidesJoin x (x :: L) y ∧
      D.NoBacktrack (x :: L) ∧ runValue (D.surfaceStep P) (x :: L) = g := by
  classical
  obtain ⟨w, hw⟩ := h
  rw [← FreeGroup.mk_toWord (x := w), surfaceMaps_mk] at hw
  have hne : w.toWord.map D.coverSlot ≠ [] := by
    intro he
    rw [he] at hw
    have := toWord_eq_sidesWord (fun _ => hab) (T := []) .nil (by simp)
      (show betweenSides a g b = betweenSides a g b * FreeGroup.mk [] by
        rw [← FreeGroup.one_eq_mk, mul_one])
    rw [← hw] at this
    simp [bandsValue, sidesWord] at this
  have hn := noBacktrack_map_coverSlot (D := D) (L := w.toWord) FreeGroup.isReduced_toWord
  obtain ⟨x, L, y, hL, hx, hy, hj, hg⟩ :=
    exists_run_of_bandsValue_eq (hD.noTrivialRun hA P) hne hn (fun _ => hab) hw
  exact ⟨x, L, y, hx, hy, hL ▸ hj, hL ▸ hn, hL ▸ hg⟩

/-- At a crossing the two faces beside a meridian, and the two sides alone, lie outside the bands
of the cover. -/
theorem IsPlanar.meridian_notMem_range (hD : D.IsPlanar) (hA : D.IsAAdequate)
    (c : Fin D.numCrossings) :
    betweenSides (D.side (c, 0))
        ((FreeGroup.of (Quotient.mk _ (c, 1) : D.GluedFace Finset.univ))⁻¹ *
          FreeGroup.of (Quotient.mk _ (c, 2))) (D.side (c, 1)) ∉ (D.surfaceMaps false).range ∧
      betweenSides (D.side (c, 1)) (1 : FreeGroup (D.SurfaceLetter true)) (D.side (c, 0)) ∉
        (D.surfaceMaps true).range := by
  have hne : D.side (c, 1) ≠ D.side (c, 0) := by
    simpa [arcPartner_false_apply] using side_arcPartner_ne (D := D) (c, 0)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, L, y, hx, hy, hjn, hn, hv⟩ := hD.exists_run_of_mem_range hA hne.symm h
    refine hne.symm (hD.pathsInject hA Finset.univ (c, 0) (x :: L) (c, 1) (List.cons_ne_nil _ _)
      ((hjn.congr_right hy).congr_left hx.symm) hn (fun z _ => Finset.mem_univ _)
      (circleAt_arcPartner (c, 0)).symm ?_).1
    rw [reading_eq_runValue, show runValue D.faceStep (x :: L) = _ from hv]
    show FreeGroup.of (Quotient.mk _ (c, 1) : D.GluedFace Finset.univ) * _ *
      (FreeGroup.of (Quotient.mk _ (c, 2) : D.GluedFace Finset.univ))⁻¹ = 1
    group
  · obtain ⟨x, L, y, -, -, hjn, hn, hv⟩ := hD.exists_run_of_mem_range hA hne h
    exact hjn.runValue_crossingStep_ne_one hn (List.cons_ne_nil _ _) hv

/-- Along edges each of which is separated by a function no other edge changes, all prescribed
quotients are attained. -/
theorem exists_potential_of_separated {V E G β : Type*} [Group G] (a b : E → V) (ψ : E → V → β)
    (hne : ∀ e, ψ e (b e) ≠ ψ e (a e)) (hsame : ∀ e e', e' ≠ e → ψ e (b e') = ψ e (a e'))
    (g : E → G) (s : Finset E) : ∃ u : V → G, ∀ e ∈ s, u (b e) = u (a e) * g e := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert e s he ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨fun v => if ψ e v = ψ e (b e) then u (a e) * g e * (u (b e))⁻¹ * u v else u v, ?_⟩
    intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · simp only [if_pos, if_neg (hne e').symm]
      group
    · have hne' : e' ≠ e := fun h => he (h ▸ he')
      simp only [hsame e e' hne', hu e' he']
      split_ifs <;> simp [mul_assoc]

/-- An adequate planar code has labels of its faces in a group that satisfy Dehn's relation, send
the crossings, between the frames `κ` of their circles, to free generators and no power of a
meridian to a word in them. -/
theorem IsPlanar.exists_dehnLabels (hD : D.IsPlanar) (hA : D.IsAAdequate) :
    ∃ (G : Type) (_ : Group G) (R κ : Fin D.numCrossings × Fin 4 → G)
      (ι : FreeGroup (Fin D.numCrossings) →* G), Function.Injective ι ∧
      (∀ x, R (D.turn (D.edge x)) = R x) ∧
      (∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹) ∧
      (∀ x y, D.circleAt x = D.circleAt y → κ x = κ y) ∧
      (∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹) ∧
      ∀ c (j : ℤ) w, j ≠ 0 →
        ((R (c, 1))⁻¹ * R (c, 2)) ^ j ≠ κ (c, 1) * ι w * (κ (c, 1))⁻¹ := by
  classical
  let φ := D.surfaceMaps
  have hφ := hD.surfaceMaps_injective hA
  let G := Monoid.PushoutI φ
  let Fa : D.GluedFace Finset.univ → G := fun p =>
    Monoid.PushoutI.of (φ := φ) false (FreeGroup.of (Sum.inl p))
  let σ : D.Side → G := fun O => Monoid.PushoutI.of (φ := φ) false (FreeGroup.of (Sum.inr O))
  let ρ : D.Side → G := fun O => Monoid.PushoutI.of (φ := φ) true (FreeGroup.of (Sum.inr O))
  let ι : FreeGroup (Fin D.numCrossings) →* G :=
    (Monoid.PushoutI.of (φ := φ) true).comp (FreeGroup.map Sum.inl)
  let τ : Fin D.numCrossings × Fin 4 → G := fun x => (ρ (D.side x))⁻¹ * σ (D.side x)
  -- the two readings of a band agree
  have hrel : ∀ x, τ x * (Fa (D.leftFace _ x))⁻¹ * Fa (D.leftFace _ (D.arcPartner true x)) *
      (τ (D.arcPartner true x))⁻¹ = ι (D.crossingStep x) := by
    intro x
    obtain ⟨l, hl⟩ := exists_coverSlot x
    have h : ∀ P, Monoid.PushoutI.base φ (FreeGroup.mk [l]) =
        Monoid.PushoutI.of (φ := φ) P (bandValue (D.surfaceStep P) x) := fun P => by
      rw [← Monoid.PushoutI.of_apply_eq_base φ P]
      exact congrArg _ (by rw [surfaceMaps_mk]; simp [bandsValue, hl])
    have h' := (h false).symm.trans (h true)
    simp only [bandValue, betweenSides, surfaceStep, faceStep, map_mul, map_inv,
      FreeGroup.map.of] at h'
    change σ (D.side x) * ((Fa (D.leftFace _ x))⁻¹ * Fa (D.leftFace _ (D.arcPartner true x))) *
      (σ (D.side (D.arcPartner true x)))⁻¹ =
      ρ (D.side x) * ι (D.crossingStep x) * (ρ (D.side (D.arcPartner true x)))⁻¹ at h'
    calc
      _ = (ρ (D.side x))⁻¹ * (σ (D.side x) * ((Fa (D.leftFace _ x))⁻¹ *
            Fa (D.leftFace _ (D.arcPartner true x))) * (σ (D.side (D.arcPartner true x)))⁻¹) *
            ρ (D.side (D.arcPartner true x)) := by
          simp only [τ]
          group
      _ = _ := by rw [h']; group
  -- a frame at each side, the same on both sides of a circle
  obtain ⟨ψ, hψ⟩ := Classical.axiomOfChoice fun O => hD.exists_sidePotential O
  let E := {v : Sym2 D.Side // ∃ x, D.circleAt x = v}
  choose r hr using fun e : E => e.2
  have : Fintype E := Fintype.ofFinite E
  obtain ⟨u, hu⟩ := exists_potential_of_separated (fun e => Quotient.mk _ (r e))
    (fun e => D.leftFace ∅ (r e)) (fun e => ψ (D.side (r e)))
    (fun e h => by
      have := hψ (D.side (r e)) (r e)
      rw [if_pos rfl, if_neg (side_edge_ne _)] at this
      linarith)
    (fun e e' hne => by
      have h : D.circleAt (r e') ≠ D.circleAt (r e) := fun h =>
        hne (Subtype.ext (by rw [← hr e', ← hr e, h]))
      have := hψ (D.side (r e)) (r e')
      rw [if_neg fun hs => h (circleAt_eq_of_side_eq hs),
        if_neg fun hs => h ((circleAt_edge _).symm.trans (circleAt_eq_of_side_eq hs)),
        sub_zero] at this
      linarith)
    (fun e => (τ (D.edge (r e)))⁻¹ * τ (r e)) Finset.univ
  let κ : Fin D.numCrossings × Fin 4 → G := fun x => u (D.leftFace ∅ x) * (τ x)⁻¹
  have hside : ∀ x y, D.side x = D.side y → κ x = κ y := fun x y h => by
    simp only [κ, τ, h, leftFace_eq_of_side_eq h fun z _ _ => Finset.notMem_empty _]
  have hedge : ∀ e : E, κ (D.edge (r e)) = κ (r e) := fun e => by
    simp only [κ]
    rw [hu e (Finset.mem_univ _), leftFace_eq_edge ∅ (D.edge (r e)), D.edge_edge]
    group
  have hκ : ∀ x y, D.circleAt x = D.circleAt y → κ x = κ y := by
    have key : ∀ x, κ x = κ (r ⟨D.circleAt x, x, rfl⟩) := fun x => by
      rcases circleAt_eq_iff.1 (hr ⟨D.circleAt x, x, rfl⟩) with h | h
      · exact hside _ _ h
      · rw [← hedge]
        exact hside _ _ h
    intro x y h
    rw [key x, key y]
    simp only [h]
  have h01 : ∀ c, κ (c, 1) = κ (c, 0) := fun c => hκ _ _ (circleAt_arcPartner (c, 0))
  have h23 : ∀ c, κ (c, 3) = κ (c, 2) := fun c => hκ _ _ (circleAt_arcPartner (c, 2))
  let R : Fin D.numCrossings × Fin 4 → G := fun x =>
    Fa (Quotient.mk _ x) * (u (Quotient.mk _ x))⁻¹
  have hglue : ∀ c, u (Quotient.mk _ (c, 2)) = u (Quotient.mk _ (c, 0)) := fun c =>
    congrArg u (leftFace_eq_of_notMem (Finset.notMem_empty c))
  have hc0 : ∀ c, (R (c, 0))⁻¹ * R (c, 1) =
      κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹ := fun c => by
    have h := hrel (c, 0)
    rw [show D.arcPartner true (c, 0) = (c, 3) by simp [arcPartner_true_apply]] at h
    change _ = ι (FreeGroup.of c) at h
    rw [← h]
    simp only [R, κ]
    change _ = u (Quotient.mk _ (c, 0)) * (τ (c, 3))⁻¹ *
      (τ (c, 0) * (Fa (Quotient.mk _ (c, 1)))⁻¹ * Fa (Quotient.mk _ (c, 0)) * (τ (c, 3))⁻¹)⁻¹ *
      (u (Quotient.mk _ (c, 1)) * (τ (c, 0))⁻¹)⁻¹
    group
  have hc1 : ∀ c, (R (c, 2))⁻¹ * R (c, 3) =
      κ (c, 1) * ι (FreeGroup.of c) * (κ (c, 2))⁻¹ := fun c => by
    have h := hrel (c, 1)
    rw [show D.arcPartner true (c, 1) = (c, 2) by simp [arcPartner_true_apply]] at h
    change _ = ι (FreeGroup.of c) at h
    rw [← h]
    simp only [R, κ]
    change _ = u (Quotient.mk _ (c, 2)) * (τ (c, 1))⁻¹ *
      (τ (c, 1) * (Fa (Quotient.mk _ (c, 2)))⁻¹ * Fa (Quotient.mk _ (c, 3)) * (τ (c, 2))⁻¹) *
      (u (Quotient.mk _ (c, 3)) * (τ (c, 2))⁻¹)⁻¹
    group
  refine ⟨G, inferInstance, R, κ, ι, ?_, fun x => ?_, fun c => ?_, hκ, hc0, ?_⟩
  · exact (Monoid.PushoutI.of_injective hφ true).comp (FreeGroup.map_injective Sum.inl_injective)
  · simp only [R, mk_turn_edge]
  · have h : (R (c, 0))⁻¹ * R (c, 1) * ((R (c, 2))⁻¹ * R (c, 3)) = 1 := by
      rw [hc0, hc1, h01, h23]
      group
    have h' : R (c, 1) * (R (c, 2))⁻¹ = R (c, 0) * (R (c, 3))⁻¹ := by
      calc R (c, 1) * (R (c, 2))⁻¹
          = R (c, 0) * ((R (c, 0))⁻¹ * R (c, 1) * ((R (c, 2))⁻¹ * R (c, 3))) * (R (c, 3))⁻¹ := by
            group
        _ = _ := by rw [h, mul_one]
    calc R (c, 2) * (R (c, 1))⁻¹ = (R (c, 1) * (R (c, 2))⁻¹)⁻¹ := by group
      _ = (R (c, 0) * (R (c, 3))⁻¹)⁻¹ := by rw [h']
      _ = _ := by group
  intro c j w hj hjw
  -- the meridian, conjugated, is a product of two elements outside the amalgamated group
  let a : FreeGroup (D.SurfaceLetter false ⊕ D.Side) := betweenSides (D.side (c, 0))
    ((FreeGroup.of (Quotient.mk _ (c, 1) : D.GluedFace Finset.univ))⁻¹ *
      FreeGroup.of (Quotient.mk _ (c, 2))) (D.side (c, 1))
  let b : FreeGroup (D.SurfaceLetter true ⊕ D.Side) :=
    betweenSides (D.side (c, 1)) 1 (D.side (c, 0))
  obtain ⟨ha, hb⟩ := hD.meridian_notMem_range hA c
  let g : G := Monoid.PushoutI.of (φ := φ) false a * Monoid.PushoutI.of (φ := φ) true b
  have hg : (R (c, 1))⁻¹ * R (c, 2) = κ (c, 1) * (ρ (D.side (c, 0)))⁻¹ * g *
      (κ (c, 1) * (ρ (D.side (c, 0)))⁻¹)⁻¹ := by
    have e1 : u (Quotient.mk _ (c, 1)) = κ (c, 1) * τ (c, 0) := by
      rw [h01]
      simp only [κ]
      rw [inv_mul_cancel_right]
      rfl
    have e2 : u (Quotient.mk _ (c, 2)) = κ (c, 1) * τ (c, 1) := by
      simp only [κ]
      rw [inv_mul_cancel_right]
      rfl
    simp only [R, e1, e2, τ, g, a, b, betweenSides, map_mul, map_inv, map_one, mul_one,
      FreeGroup.map.of]
    show _ = κ (c, 1) * (ρ (D.side (c, 0)))⁻¹ * (σ (D.side (c, 0)) *
      ((Fa (Quotient.mk _ (c, 1)))⁻¹ * Fa (Quotient.mk _ (c, 2))) * (σ (D.side (c, 1)))⁻¹ *
      (ρ (D.side (c, 1)) * (ρ (D.side (c, 0)))⁻¹)) * _
    group
  rw [hg, conj_zpow] at hjw
  have hgw : g ^ j = Monoid.PushoutI.of (φ := φ) true
      (FreeGroup.of (Sum.inr (D.side (c, 0))) * FreeGroup.map Sum.inl w *
        (FreeGroup.of (Sum.inr (D.side (c, 0))))⁻¹) := by
    rw [map_mul, map_mul, map_inv]
    show g ^ j = ρ (D.side (c, 0)) * ι w * (ρ (D.side (c, 0)))⁻¹
    calc g ^ j = (κ (c, 1) * (ρ (D.side (c, 0)))⁻¹)⁻¹ * (κ (c, 1) * (ρ (D.side (c, 0)))⁻¹ *
          g ^ j * (κ (c, 1) * (ρ (D.side (c, 0)))⁻¹)⁻¹) *
          (κ (c, 1) * (ρ (D.side (c, 0)))⁻¹) := by group
      _ = _ := by rw [hjw]; group
  obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
  all_goals
    rcases m with _ | m
    · simp at hj
  · rw [zpow_natCast] at hgw
    exact Monoid.PushoutI.pow_ne_of hφ (by decide) ha hb m _ hgw
  · rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, ← map_inv] at hgw
    exact Monoid.PushoutI.pow_ne_of hφ (by decide) ha hb m _ hgw

end Canon.UnorientedDiagram

end
