/-
Starring a face by a 1–4 move, a 2–3 move and an isotopy.
-/
import Canon.Lemmas.SpineCalculus.Moves.CarryingSides
import Canon.Lemmas.SpineCalculus.Moves.DerivedStages
import Canon.Lemmas.SpineCalculus.Moves.FaceShift
import Canon.Lemmas.SpineCalculus.Moves.Image
import Canon.Lemmas.SpineCalculus.Moves.StarTetrahedron
import Mathlib.Logic.Relation

/-!
# Starring a face

A 1–4 move at a tetrahedron and the 2–3 move through a face of it put six tetrahedra in the place
of the two at the face, with the pattern of the cones from the centre of the face. In the chart of
the two tetrahedra the shift along the axis of the face carries the ones exactly onto the others;
it fixes the boundary, so it is the end of an isotopy that fixes everything outside.

## Main definitions

* `SpineCalculus.LinkedTriangulation.axisSite`: the site of the 2–3 move after the 1–4 move.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_isStarring_facePoint`: the face is starred.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus

/-- The order of the vertices of a tetrahedron at the axis: the far apex takes the slot of the
apex, the centre that of the corner with the name of the tetrahedron. -/
def axisOrder (a : Fin 4) (q : ↥polesᶜ) : Perm (Fin 4) :=
  apexExchange 1 q * (Equiv.swap a 0 * Equiv.swap a (place 1 (Equiv.swap a 0) q))

/-- The name of the corner `i` of the face opposite `a`. -/
def axisName (a i : Fin 4) (h : i ≠ a) : ↥polesᶜ :=
  ⟨name 1 (Equiv.swap a 0) i, by
    revert a i
    decide +kernel⟩

/-- Every new name is that of a corner of the face. -/
theorem exists_axisName_eq (a : Fin 4) (q : ↥polesᶜ) : ∃ i h, axisName a i h = q := by
  revert a q
  decide +kernel

/-- The names at the axis. -/
theorem name_axisOrder {a i : Fin 4} (h : i ≠ a) (b : Fin 4) :
    name (axisName a i h) (axisOrder a (axisName a i h)) b =
      if b = a then 1 else if b = i then 0 else name 1 (Equiv.swap a 0) b := by
  revert a i b
  decide +kernel

/-- The names at the face. -/
theorem name_swap_apex : ∀ a : Fin 4, name 1 (Equiv.swap a 0) a = 0 := by
  decide +kernel

namespace LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M] (Z : LinkedTriangulation M)
  (s : Z.tri.Tet × Fin 4)

omit [T2Space M] in
/-- The tetrahedron across the side is kept by the 1–4 move. -/
theorem otherSide_notMem_range :
    (otherSide Z.tri s).1 ∉ Set.range (Z.centreSite s.1 1).tet :=
  fun ⟨_, h⟩ => otherSide_fst_ne Z.quasiRegular s h.symm

/-- Across the face the cone is glued as the tetrahedron was. -/
theorem glue_coneFlip :
    (Z.coneFlip s.1).tri.neighbourSide (.inr (coneName s.2)) s.2 =
        (.inl ⟨(otherSide Z.tri s).1, Z.otherSide_notMem_range s⟩, (otherSide Z.tri s).2) ∧
      (Z.coneFlip s.1).tri.gluingPerm (.inr (coneName s.2)) s.2 = sideGluing Z.tri s := by
  have h1 : place 0 ((Z.centreSite s.1 1).order centrePole) (coneName s.2) = s.2 :=
    name_injective 0 1 (name_place 1 (Fin.succ_ne_zero s.2))
  have h2 : place (coneName s.2) (coneOrders (coneName s.2)) 0 = s.2 := by
    refine name_injective _ (coneOrders (coneName s.2)) ((name_place _ ?_).trans ?_)
    · exact (Fin.succ_ne_zero s.2).symm
    · rw [coneOrders_coneName]
      exact ((name_coneOrder s.2 s.2).trans (if_pos rfl)).symm
  have h3 : corr 0 (coneName s.2) ((Z.centreSite s.1 1).order centrePole)
      (coneOrders (coneName s.2)) = 1 := by
    refine Equiv.ext fun b =>
      name_injective ((coneName s.2 : ↥centreNameᶜ) : Fin 5) (coneOrders (coneName s.2)) ?_
    rw [name_corr, coneOrders_coneName]
    show _ = name s.2.succ (coneOrder s.2) b
    refine Eq.trans ?_ (name_coneOrder s.2 b).symm
    show Equiv.swap 0 s.2.succ b.succ = _
    rcases eq_or_ne b s.2 with rfl | hb
    · simp
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b) fun e => hb (Fin.succ_injective _ e),
        if_neg hb]
  have hx := Patch.Corresp.flip (X := (Z.centreSite s.1 1).toPatch) (ord := coneOrders)
    centrePole (coneName s.2)
  rw [h1, h2, h3] at hx
  have hx' : (Z.centreSite s.1 1).toPatch.Corresp coneOrders (Z.tri.neighbourSide s.1 s.2)
      (.inl ⟨(otherSide Z.tri s).1, Z.otherSide_notMem_range s⟩, (otherSide Z.tri s).2) 1 :=
    Patch.Corresp.keep ⟨(otherSide Z.tri s).1, Z.otherSide_notMem_range s⟩ (otherSide Z.tri s).2
  have hg := (Z.centreSite s.1 1).toPatch.glue_flipped coneOrders Z.quasiRegular.1
    (Z.centreSite s.1 1).nonempty (Z.centreSite s.1 1).nonempty_compl (.outer hx hx')
  refine ⟨hg.1, hg.2.trans ?_⟩
  rw [one_mul, inv_one, mul_one]
  exact (sideGluing_eq_gluingPerm Z.tri s.1 s.2).symm

/-- The patch of the cone on the face and the tetrahedron across. -/
def axisPatch : Patch (Z.coneFlip s.1).tri poles :=
  patchOfSide (.inr (coneName s.2), s.2) (by
    rw [(Z.glue_coneFlip s).1]
    exact Sum.inl_ne_inr)

/-- Its near tetrahedron is the cone, in the order of the chart. -/
theorem axisPatch_near :
    (Z.axisPatch s).tet nearPole = .inr (coneName s.2) ∧
      (Z.axisPatch s).order nearPole = Equiv.swap s.2 0 :=
  ⟨tet_patchOfSide_nearPole _ _, by simp [axisPatch, patchOfSide, nearOrder]⟩

/-- Its far tetrahedron is the one across. -/
theorem axisPatch_far :
    (Z.axisPatch s).tet farPole = .inl ⟨(otherSide Z.tri s).1, Z.otherSide_notMem_range s⟩ ∧
      ∀ b, name 0 ((Z.axisPatch s).order farPole) (sideGluing Z.tri s b) =
        Equiv.swap 1 0 (name 1 (Equiv.swap s.2 0) b) := by
  refine ⟨(tet_patchOfSide_farPole _ _).trans (congrArg Prod.fst (Z.glue_coneFlip s).1),
    fun b => ?_⟩
  rw [← name_corr, ← (Z.glue_coneFlip s).2]
  refine congrArg (name 0 _) ?_
  have h := corr_nearOrder (T := (Z.coneFlip s.1).tri) (.inr (coneName s.2), s.2)
  simp only [axisPatch, patchOfSide, if_neg (show (farPole : ↥poles) ≠ nearPole by decide)]
  exact (DFunLike.congr_fun h b).symm

/-- The new centre is no vertex of a tetrahedron outside the 1–4 move. -/
theorem cornerPoint_coneFlip_ne (t : {t // t ∉ Set.range (Z.centreSite s.1 1).tet}) (b : Fin 4) :
    cornerPoint (Z.coneFlip s.1).quasiRegular (.inr (coneName s.2)) s.2 ≠
      cornerPoint (Z.coneFlip s.1).quasiRegular (.inl t) b := by
  intro h
  have h' : tetMap Z.quasiRegular s.1
      (centreSubst s.2 stdSimplex.barycenter ⟨_, single_mem_stdSimplex ℝ s.2⟩) =
      tetMap Z.quasiRegular t.1 ⟨_, single_mem_stdSimplex ℝ b⟩ :=
    (Z.tetMap_coneFlip s.1 s.2 _).symm.trans h
  have hc : ∀ c, (centreSubst s.2 stdSimplex.barycenter ⟨_, single_mem_stdSimplex ℝ s.2⟩ :
      Fin 4 → ℝ) c ≠ 0 := fun c => by
    rcases eq_or_ne c s.2 with rfl | hne <;>
      simp [centreSubst_apply, barycenter_four, *]
  exact t.2 ⟨centrePole, (eq_of_tetMap_eq_of_forall_ne_zero Z.quasiRegular hc h').1⟩

/-- The site of the 2–3 move through the face after the 1–4 move. -/
@[reducible]
def axisSite : (Z.coneFlip s.1).FlipSite poles where
  toPatch := Z.axisPatch s
  nonempty := by decide
  nonempty_compl := by decide
  apex_ne _ p q hpq := by
    have hnf : (farPole : ↥poles) ≠ nearPole := by decide
    have hne : cornerPoint (Z.coneFlip s.1).quasiRegular ((Z.axisPatch s).tet nearPole)
        (place 1 ((Z.axisPatch s).order nearPole) 0) ≠
          cornerPoint (Z.coneFlip s.1).quasiRegular ((Z.axisPatch s).tet farPole)
            (place 0 ((Z.axisPatch s).order farPole) 1) := by
      rw [(Z.axisPatch_near s).2, place_one_zero, (Z.axisPatch_near s).1, (Z.axisPatch_far s).1,
        Equiv.symm_swap, Equiv.swap_apply_right]
      exact Z.cornerPoint_coneFlip_ne s _ _
    obtain rfl | rfl := eq_nearPole_or_farPole p <;> obtain rfl | rfl := eq_nearPole_or_farPole q
    exacts [absurd rfl hpq, hne, hne.symm, absurd rfl hpq]
  notMem e _ := Patch.not_removed _ (by decide) e

/-- The linked triangulation after both moves. -/
abbrev axisFlip : LinkedTriangulation M :=
  (Z.axisSite s).flip (axisOrder s.2)

/-- The point of a new tetrahedron at the axis, on either side of the face. -/
theorem exists_tetMap_axisFlip {i : Fin 4} (hi : i ≠ s.2) (x : stdSimplex ℝ (Fin 4)) :
    (∃ y : stdSimplex ℝ (Fin 4),
        (y : Fin 4 → ℝ) s.2 = (x : Fin 4 → ℝ) i - (x : Fin 4 → ℝ) s.2 ∧
        (∀ c ≠ s.2, (y : Fin 4 → ℝ) c =
          (if c = i then 0 else (x : Fin 4 → ℝ) c) + 2 / 3 * (x : Fin 4 → ℝ) s.2) ∧
        tetMap (Z.axisFlip s).quasiRegular (.inr (axisName s.2 i hi)) x =
          sideChart Z.quasiRegular s (sideHalf s.2 (centreSubst s.2 stdSimplex.barycenter y))) ∨
      ∃ y : stdSimplex ℝ (Fin 4),
        (y : Fin 4 → ℝ) s.2 = (x : Fin 4 → ℝ) s.2 - (x : Fin 4 → ℝ) i ∧
        (∀ c ≠ s.2, (y : Fin 4 → ℝ) c =
          (if c = i then 0 else (x : Fin 4 → ℝ) c) + 2 / 3 * (x : Fin 4 → ℝ) i) ∧
        tetMap (Z.axisFlip s).quasiRegular (.inr (axisName s.2 i hi)) x =
          sideChart Z.quasiRegular s
            (renamePoint (Equiv.swap s.2 (pivot s.2)) (sideHalf s.2 y)) := by
  set a := s.2 with ha
  set u := Patch.backWeights (P := poles) (axisOrder a) (by decide) (axisName a i hi) x
  set w := weight ((axisName a i hi : ↥polesᶜ) : Fin 5) (axisOrder a (axisName a i hi)) x with hw
  have hw1 : w 1 = (x : Fin 4 → ℝ) a := by
    rw [hw, ← weight_name _ (axisOrder a (axisName a i hi)) x a, name_axisOrder, if_pos rfl]
  have hw0 : w 0 = (x : Fin 4 → ℝ) i := by
    rw [hw, ← weight_name _ (axisOrder a (axisName a i hi)) x i, name_axisOrder, if_neg hi,
      if_pos rfl]
  have hwc : ∀ c ≠ a, w (name 1 (Equiv.swap a 0) c) =
      if c = i then 0 else (x : Fin 4 → ℝ) c := by
    intro c hc
    split_ifs with h
    · rw [h]
      exact weight_self _ _ _
    · rw [hw, ← weight_name _ (axisOrder a (axisName a i hi)) x c, name_axisOrder, if_neg hc,
        if_neg h]
  have hP : polesᶜᶜ.Nonempty := by decide
  have hl : least hP w = min ((x : Fin 4 → ℝ) i) ((x : Fin 4 → ℝ) a) := by
    rw [← hw0, ← hw1]
    refine le_antisymm (le_min (Finset.inf'_le _ (by decide)) (Finset.inf'_le _ (by decide)))
      (Finset.le_inf' hP _ fun v hv => ?_)
    have hv' : v = 0 ∨ v = 1 := by revert v; decide +kernel
    rcases hv' with rfl | rfl
    exacts [min_le_left _ _, min_le_right _ _]
  have hus : ∀ v, u.1 v = shift hP w v := fun _ => rfl
  have hu0 : u.1 0 = (x : Fin 4 → ℝ) i - min ((x : Fin 4 → ℝ) i) ((x : Fin 4 → ℝ) a) := by
    rw [hus, shift, if_neg (by decide), hl, hw0]
  have hu1 : u.1 1 = (x : Fin 4 → ℝ) a - min ((x : Fin 4 → ℝ) i) ((x : Fin 4 → ℝ) a) := by
    rw [hus, shift, if_neg (by decide), hl, hw1]
  have huc : ∀ c ≠ a, u.1 (name 1 (Equiv.swap a 0) c) = (if c = i then 0 else (x : Fin 4 → ℝ) c) +
      2 / 3 * min ((x : Fin 4 → ℝ) i) ((x : Fin 4 → ℝ) a) := by
    intro c hc
    have hm : name 1 (Equiv.swap a 0) c ∈ polesᶜ := (axisName a c hc).2
    rw [hus, shift, if_pos hm, hl, hwc c hc]
    simp [card_compl]
  rcases le_total ((x : Fin 4 → ℝ) a) ((x : Fin 4 → ℝ) i) with hle | hle
  · rw [min_eq_right hle] at hu0 hu1 huc
    rw [sub_self] at hu1
    let y := piece (nearPole : ↥poles) (Equiv.swap a 0) u hu1
    refine Or.inl ⟨y, ?_, fun c hc => huc c hc, ?_⟩
    · show u.1 (name 1 (Equiv.swap a 0) a) = _
      rw [name_swap_apex]
      exact hu0
    · rw [sideChart_sideHalf]
      refine (landing_eq ((Z.axisSite s).agree_point (Z.coneFlip s.1).quasiRegular.1) u nearPole
        hu1).trans ?_
      have h := Z.axisPatch_near s
      show point _ _ ((Z.axisPatch s).tet nearPole) (piece _ ((Z.axisPatch s).order nearPole) u _) =
        _
      simp only [h.1, h.2]
      exact Z.tetMap_coneFlip s.1 a y
  · rw [min_eq_left hle] at hu0 hu1 huc
    rw [sub_self] at hu0
    obtain ⟨h1, h2⟩ := Z.axisPatch_far s
    set y' := piece (farPole : ↥poles) ((Z.axisPatch s).order farPole) u hu0 with hy'
    have hy : ∀ b, (renamePoint (sideGluing Z.tri s)⁻¹ y' : Fin 4 → ℝ) b =
        u.1 (Equiv.swap 1 0 (name 1 (Equiv.swap a 0) b)) := fun b => by
      rw [← h2 b]
      rfl
    refine Or.inr ⟨renamePoint (sideGluing Z.tri s)⁻¹ y', ?_, fun c hc => ?_, ?_⟩
    · rw [hy, name_swap_apex, Equiv.swap_apply_right]
      exact hu1
    · rw [hy, Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _) fun h =>
        hc (name_injective 1 (Equiv.swap a 0) (h.trans (name_swap_apex a).symm))]
      exact huc c hc
    · refine (landing_eq ((Z.axisSite s).agree_point (Z.coneFlip s.1).quasiRegular.1) u farPole
        hu0).trans (Eq.trans ?_ (sideChart_sideFarHalf Z.quasiRegular s y').symm)
      show point _ _ ((Z.axisPatch s).tet farPole) y' = _
      rw [h1]
      rfl

variable {r : LinkedTriangulation M → LinkedTriangulation M → Prop}

/-- **A face is starred** by a 1–4 move, a 2–3 move and an isotopy. -/
theorem exists_isStarring_facePoint (hiso : ∀ A B : LinkedTriangulation M, A.IsIsotopicTo B → r A B)
    (hadd : ∀ (A : LinkedTriangulation M) {P : Finset (Fin 5)} (t : A.FlipSite P) (ord),
      P.card = 1 → r A (t.flip ord))
    (hflip : ∀ (A : LinkedTriangulation M) (t : A.FlipSite poles) (ord), r A (t.flip ord)) :
    ∃ Y, Relation.EqvGen r Z Y ∧
      Z.IsStarring (tetMap Z.quasiRegular s.1 (facePoint s.2)) Y := by
  classical
  set a := s.2 with ha
  set φ := sideChart Z.quasiRegular s with hφ
  obtain ⟨Θ, hΘ, hΘi⟩ := exists_ball_sideChart
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_of_chart Θ
    (continuous_sideChart Z.quasiRegular s)
    (fun x y hx hxy => sideChart_inj Z.quasiRegular s
      ((Set.ext_iff.1 hΘi x).1 hx) hxy)
    (hΘi.symm ▸ isOpen_image_sideChart Z.quasiRegular s) (faceShift a)
    fun x hx => faceShift_eq_self a ((hΘ x).1 hx)
  rw [hΘi] at hHfix
  set W := Z.axisFlip s with hW
  refine ⟨W.image (H 1), ((Relation.EqvGen.rel _ _ (hadd Z (Z.centreSite s.1 1) _ rfl)).trans _ _ _
    (.rel _ _ (hflip _ (Z.axisSite s) (axisOrder a)))).trans _ _ _
    (.rel _ _ (hiso _ _ ⟨H, hH, hH0, ⟨W.carryingImage (H 1)⟩⟩)), ?_, ?_⟩
  · rw [← (W.carryingImage (H 1)).image_carrier]
    have hc : W.carrier = Z.carrier :=
      ((Z.axisSite s).carrier_flip _).trans ((Z.centreSite s.1 1).carrier_flip _)
    rw [hc]
    refine Set.EqOn.image_eq_self (fun q hq => hHfix 1 q ?_)
    obtain ⟨e, -, hqe⟩ := Set.mem_iUnion₂.1 hq
    exact notMem_image_sideChart Z.quasiRegular s hqe
  have hp : ∀ i, (sideHalf a (facePoint a) : Fin 4 → ℝ) i ≠ 0 := fun i hi => by
    obtain ⟨o, ho, h0⟩ := (exists_sideHalf_eq_zero_iff a (facePoint a)).1 ⟨i, hi⟩
    rw [facePoint_apply, if_neg ho] at h0
    norm_num at h0
  rintro (⟨t | q, ht⟩ | q)
  · have hts : t.1 ≠ s.1 := fun h => t.2 ⟨centrePole, h.symm⟩
    have hto : t.1 ≠ (otherSide Z.tri s).1 := fun h => ht ⟨farPole,
      (Z.axisPatch_far s).1.trans (congrArg Sum.inl (Subtype.ext h.symm))⟩
    have hout : ∀ (ζ y : stdSimplex ℝ (Fin 4)), (∀ i, (ζ : Fin 4 → ℝ) i ≠ 0) →
        φ ζ ≠ tetMap Z.quasiRegular t.1 y :=
      fun ζ y hζ h => (eq_of_sideChart_eq_tetMap Z.quasiRegular s hζ h).elim
        (fun h' => hts h'.1) fun h' => hto h'.1
    refine ⟨_, ⟨t.1, Or.inl ⟨rfl, fun y hy => hout _ y hp ?_⟩⟩, 1, fun x => ?_⟩
    · rw [hy, hφ, sideChart_sideHalf]
    · rw [renamePoint_one]
      refine hHfix 1 (tetMap Z.quasiRegular t.1 x) ?_
      rintro ⟨ζ, hζ, h⟩
      exact hout ζ x hζ h
  · obtain ⟨i, rfl⟩ := exists_coneName_eq q
    have hi : i ≠ a := fun h => ht ⟨nearPole, (Z.axisPatch_near s).1.trans (by rw [h])⟩
    refine ⟨_, ⟨s.1, Or.inr ⟨facePoint a, i, rfl, ?_, rfl⟩⟩, 1, fun x => ?_⟩
    · rw [facePoint_apply, if_neg hi]
      norm_num
    · rw [renamePoint_one, Function.comp_apply]
      refine Eq.trans (b := H 1 (φ (sideHalf a (centreSubst i stdSimplex.barycenter x)))) ?_ ?_
      · exact congrArg (H 1) ((Z.tetMap_coneFlip s.1 i x).trans (sideChart_sideHalf _ s _).symm)
      · rw [hH1, faceShift_sideHalf_cone hi]
        exact sideChart_sideHalf Z.quasiRegular s _
  · obtain ⟨i, hi, rfl⟩ := exists_axisName_eq a q
    set g := sideGluing Z.tri s with hg
    refine ⟨_, ⟨(otherSide Z.tri s).1, Or.inr ⟨renamePoint g (facePoint a), g i, ?_, ?_, rfl⟩⟩,
      g, fun x => ?_⟩
    · exact tetMap_otherSide Z.quasiRegular s ((facePoint_apply a a).trans (if_pos rfl))
    · show (facePoint a : Fin 4 → ℝ) (g.symm (g i)) ≠ 0
      rw [Equiv.symm_apply_apply, facePoint_apply, if_neg hi]
      norm_num
    · rw [Function.comp_apply, ← renamePoint_centreSubst]
      have hfar : φ (renamePoint (Equiv.swap a (pivot a))
          (sideHalf a (centreSubst i (facePoint a) x))) =
            tetMap Z.quasiRegular (otherSide Z.tri s).1
              (renamePoint g (centreSubst i (facePoint a) x)) := by
        rw [← sideChart_sideFarHalf Z.quasiRegular s, sideFarHalf, renamePoint_renamePoint,
          inv_mul_cancel, renamePoint_one]
      rw [← hfar]
      rcases Z.exists_tetMap_axisFlip s hi x with ⟨y, hya, hyc, hy⟩ | ⟨y, hya, hyc, hy⟩ <;>
        refine (congrArg (H 1) hy).trans ((hH1 _).trans (congrArg φ ?_))
      · exact faceShift_sideHalf_near hi x y hya hyc
      · exact faceShift_sideFarHalf hi x y hya hyc

end LinkedTriangulation

end SpineCalculus

end
