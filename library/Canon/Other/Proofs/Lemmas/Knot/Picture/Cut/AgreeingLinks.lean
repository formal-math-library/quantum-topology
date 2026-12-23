import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Slices
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Transport

/-!
# Links that agree over a part of the plane

Two links agree over a part of the plane if they have the same points there and run in the same
directions. They then have the same lists of ends, pieces and fillings over that part: everywhere,
for two slices of a surface at one time, and outside a disc, for slices of two surfaces that differ
only over the disc.

## Main definitions

* `Link.AgreesOn`: links that agree over a part of the plane.

## Main results

* `Link.AgreesOn.isPiece`, `Link.AgreesOn.isFilling`, `Link.AgreesOn.exists_range_eq`;
* `LinkCobordism.IsSliceAt.agreesOn`, `LinkCobordism.IsSliceAt.isPiece_congr`,
  `LinkCobordism.IsSliceAt.isFilling_congr`.
-/

noncomputable section

open Set Function

namespace Canon

namespace Link

/-- Over a part of the plane the links have the same points, at which they run in the same
directions. -/
structure AgreesOn (L L' : Link) (Ω : Set (ℝ × ℝ)) : Prop where
  mem_iff : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∈ Ω → (x ∈ L'.image ↔ x ∈ L.image)
  exists_pos_smul : ∀ i s, L.shadow i s ∈ Ω → ∀ j t, L'.curve j t = L.curve i s →
    ∃ a : ℝ, 0 < a ∧ deriv (L.curve i) s = a • deriv (L'.curve j) t

namespace AgreesOn

variable {L L' : Link} {Ω Ω' : Set (ℝ × ℝ)}

theorem mono (h : L.AgreesOn L' Ω) (hΩ : Ω' ⊆ Ω) : L.AgreesOn L' Ω' :=
  ⟨fun x hx => h.mem_iff x (hΩ hx), fun i s hs => h.exists_pos_smul i s (hΩ hs)⟩

theorem symm (h : L.AgreesOn L' Ω) : L'.AgreesOn L Ω where
  mem_iff x hx := (h.mem_iff x hx).symm
  exists_pos_smul j t ht i s hst := by
    have hs : L.shadow i s ∈ Ω := by
      show ((L.curve i s 0, L.curve i s 1) : ℝ × ℝ) ∈ Ω
      rw [hst]
      exact ht
    obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i s hs j t hst.symm
    exact ⟨a⁻¹, inv_pos.2 ha, by rw [hd, inv_smul_smul₀ ha.ne']⟩

/-- A point over the part is on both links, and the shadows run the same way through it. -/
theorem exists_deriv_shadow (h : L.AgreesOn L' Ω) {i : Fin L.numComponents} {s : ℝ}
    (hs : L.shadow i s ∈ Ω) : ∃ (j : Fin L'.numComponents) (t a : ℝ), 0 < a ∧
      L'.curve j t = L.curve i s ∧ deriv (L.shadow i) s = a • deriv (L'.shadow j) t := by
  obtain ⟨j, t, hjt⟩ := mem_iUnion.1 ((h.mem_iff _ hs).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
  obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i s hs j t hjt
  exact ⟨j, t, a, ha, hjt, by simp [L.deriv_shadow, L'.deriv_shadow, hd]⟩

theorem isRimList (h : L.AgreesOn L' Ω) {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {e : Fin k → PictureEnd}
    (he : L.IsRimList c r e) (hΩ : roundDisc c r \ openRoundDisc c r ⊆ Ω) :
    L'.IsRimList c r e := by
  refine ⟨fun j => ?_, fun i s hs => ?_, he.2.2⟩
  · have hj : ((e j).1 0, (e j).1 1) ∈ Ω := hΩ ⟨he.mem_roundDisc j, he.notMem_openRoundDisc j⟩
    obtain ⟨i, s, his, hne, hflag⟩ := he.1 j
    have hsh : L.shadow i s = ((e j).1 0, (e j).1 1) :=
      congrArg (fun x => (x 0, x 1)) his
    obtain ⟨i', s', a, ha, heq, hd⟩ := h.exists_deriv_shadow (hsh ▸ hj)
    have hsh' : L'.shadow i' s' = L.shadow i s := congrArg (fun x => (x 0, x 1)) heq
    have hspeed : L.radialSpeed c i s = a * L'.radialSpeed c i' s' := by
      simp only [radialSpeed, hd, hsh', Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hspeed] at hne hflag
    exact ⟨i', s', heq.trans his, right_ne_zero_of_mul hne,
      hflag.trans (mul_pos_iff_of_pos_left ha)⟩
  · have hmem : L'.shadow i s ∈ roundDisc c r \ openRoundDisc c r := ⟨hs.le, hs.not_lt⟩
    obtain ⟨i', s', heq⟩ :=
      mem_iUnion.1 ((h.mem_iff _ (hΩ hmem)).1 (mem_iUnion.2 ⟨i, s, rfl⟩))
    obtain ⟨j, hj⟩ := he.2.1 i' s' (by
      rwa [show L.shadow i' s' = L'.shadow i s from congrArg (fun x => (x 0, x 1)) heq])
    exact ⟨j, hj.trans heq⟩

theorem isSlotList (h : L.AgreesOn L' Ω) {P : ℝ × ℝ} {k : ℕ} {e : Fin k → PictureEnd}
    (he : L.IsSlotList P e) (hP : P ∈ Ω) : L'.IsSlotList P e := by
  obtain ⟨hk, ⟨i, s⟩, ⟨i', s'⟩, positive, hu, hw, hz, hcr, hpos, honly, hlist⟩ := he
  dsimp only at hu hw hz hcr hpos honly hlist
  obtain ⟨j, t, a, ha, heq, hd⟩ := h.exists_deriv_shadow (hu.symm ▸ hP)
  obtain ⟨j', t', b, hb, heq', hd'⟩ := h.exists_deriv_shadow (hw.symm ▸ hP)
  have hcross : planeCross (deriv (L.shadow i) s) (deriv (L.shadow i') s') =
      a * b * planeCross (deriv (L'.shadow j) t) (deriv (L'.shadow j') t') := by
    simp only [hd, hd', planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hcross] at hcr hpos
  refine ⟨hk, (j, t), (j', t'), positive, ?_, ?_, ?_, right_ne_zero_of_mul hcr,
    hpos.trans (mul_pos_iff_of_pos_left (mul_pos ha hb)), fun m v hv => ?_, fun n => ?_⟩
  · exact (congrArg (fun x => (x 0, x 1)) heq).trans hu
  · exact (congrArg (fun x => (x 0, x 1)) heq').trans hw
  · simp only [heq, heq']
    exact hz
  · obtain ⟨m', v', hv'⟩ :=
      mem_iUnion.1 ((h.mem_iff _ (show L'.shadow m v ∈ Ω from hv.symm ▸ hP)).1
        (mem_iUnion.2 ⟨m, v, rfl⟩))
    simp only [heq, heq', ← hv']
    exact honly m' v' ((congrArg (fun x => (x 0, x 1)) hv').trans hv)
  · simp only [heq, heq']
    exact hlist n

theorem isHoleList (h : L.AgreesOn L' Ω) {H : PictureHole} {k : ℕ} {e : Fin k → PictureEnd}
    (he : L.IsHoleList H e)
    (hΩ : ∀ P ∈ H.carrier, (∀ c r, H = .disc c r → P ∉ openRoundDisc c r) → P ∈ Ω) :
    L'.IsHoleList H e := by
  cases H with
  | disc c r =>
    exact h.isRimList he fun P hP => hΩ P hP.1 fun c' r' e' => by
      obtain ⟨rfl, rfl⟩ : c = c' ∧ r = r' := by simpa using e'
      exact hP.2
  | crossing P => exact h.isSlotList he (hΩ P rfl (by simp))

/-- A component over an open part is a component of the other link. -/
theorem exists_range_eq (h : L.AgreesOn L' Ω) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {i : Fin L.numComponents} (hi : ∀ s, L.shadow i s ∈ U) :
    ∃ j, range (L'.curve j) = range (L.curve i) := by
  obtain ⟨j, hj⟩ := exists_image_range_eq (Homeomorph.refl _)
    (hU.preimage (f := fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) (by fun_prop))
    (fun x hx => h.mem_iff x (hUΩ hx)) (range_subset_iff.2 hi)
  exact ⟨j, by simpa using hj.symm⟩

variable {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k l → ArcCode.Point k l}

/-- Links that agree over a closed disc less open discs have the same pieces there. -/
theorem isPiece (h : L.AgreesOn L' Ω) (hp : L.IsPiece R hole rim circle arc)
    (hΩ : ∀ P ∈ roundDisc R.centre R.radius,
      (∀ i c r, R.hole i = .disc c r → P ∉ openRoundDisc c r) → P ∈ Ω) :
    L'.IsPiece R hole rim circle arc := by
  have hhole : ∀ i, ∀ P ∈ (R.hole i).carrier,
      (∀ c r, R.hole i = .disc c r → P ∉ openRoundDisc c r) → P ∈ Ω := fun i P hP hopen => by
    refine hΩ P (le_of_lt (α := ℝ) (hp.proper.subset i hP)) fun j c r hj hmem => ?_
    by_cases hij : i = j
    · subst hij
      exact hopen c r hj hmem
    · refine disjoint_left.1 (hp.proper.disjoint hij) hP ?_
      rw [hj]
      exact le_of_lt (α := ℝ) hmem
  have hrim : ∀ o, (((rim o).1 0, (rim o).1 1) : ℝ × ℝ) ∈ Ω := fun o =>
    hΩ _ (hp.isRimList.mem_roundDisc o) fun i c r hi hmem =>
      hp.isRimList.notMem_openRoundDisc o (hp.proper.subset i (by
        rw [hi]
        exact le_of_lt (α := ℝ) hmem))
  have hmap : R.map (Homeomorph.refl (ℝ × ℝ)) = R := by
    obtain ⟨C, ρ, H⟩ := R
    simp only [PictureRegion.map, PictureRegion.hole_mk, Prod.mk.injEq, true_and]
    funext i
    cases H i <;> rfl
  have := hp.map (φ := Homeomorph.refl _) (L' := L') (Homeomorph.refl _) (Ω := Ω)
    (fun _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl)
    (fun P hP => hΩ P (le_of_lt (α := ℝ) hP.1) fun i c r hi hmem => hP.2 (mem_iUnion.2 ⟨i, by
      rw [hi]
      exact le_of_lt (α := ℝ) hmem⟩))
    (fun x => ?_) (fun x hx => h.mem_iff x hx)
    (fun i s hs j t hjt =>
      let ⟨a, ha, hd⟩ := h.exists_pos_smul i s hs j t hjt
      ⟨a, ha, hd ▸ ((L.smooth i).differentiable (by simp) s).hasDerivAt⟩)
    (fun i => ?_) (h.isRimList hp.isRimList fun P hP =>
      hΩ P hP.1 fun i c r hi hmem => hP.2 (hp.proper.subset i (by
        rw [hi]
        exact le_of_lt (α := ℝ) hmem)))
  · rw [hmap] at this
    simpa using this
  · rcases x with ⟨i, j⟩ | o
    · refine hhole i _ ((hp.isHoleList i).shadow_mem j) fun c r hi => ?_
      have hl := hp.isHoleList i
      rw [hi] at hl
      exact hl.notMem_openRoundDisc j
    · exact hrim o
  · rw [show (R.hole i).map (Homeomorph.refl (ℝ × ℝ)) = R.hole i by cases R.hole i <;> rfl]
    simpa using h.isHoleList (hp.isHoleList i) (hhole i)

/-- Links that agree over a hole have the same fillings of it. -/
theorem isFilling (h : L.AgreesOn L' Ω) {m : ℕ} {H : PictureHole} {e : Fin m → PictureEnd}
    {T : VirtualTangleDiagram m} {point : Fin T.numCrossings → ℝ × ℝ}
    {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {inner : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hf : L.IsFilling H e T point ends inner) (hΩ : H.carrier ⊆ Ω) :
    L'.IsFilling H e T point ends inner where
  refines := hf.refines.imp_left fun ⟨c, r, hH, hp⟩ =>
    ⟨c, r, hH, h.isPiece hp fun _ hP _ => hΩ (hH ▸ hP)⟩
  isPositive_eq := hf.isPositive_eq
  isInward_eq := hf.isInward_eq

end AgreesOn

end Link

namespace LinkCobordism.IsSliceAt

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} (hL : T.IsSliceAt t L)
  (hL' : T.IsSliceAt t L')

include hL hL'

/-- Two slices at one time agree over the whole plane. -/
theorem agreesOn : L.AgreesOn L' univ := by
  refine ⟨fun x _ => by rw [← hL'.1.symm.trans hL.1], fun i s _ j v hv => ?_⟩
  obtain ⟨e, g, h⟩ := hL.exists_reparam hL'
  obtain ⟨rfl, n, rfl⟩ := L'.eq_imp (e i) j ((g i).toFun s) v (hv.trans (h i s)).symm
  refine ⟨_, (g i).deriv_pos s, ?_⟩
  have hper : (fun u => L'.curve (e i) (u + n)) = L'.curve (e i) := by
    simpa using funext ((L'.periodic (e i)).int_mul n)
  rw [← deriv_comp_add_const (L'.curve (e i)) (n : ℝ) ((g i).toFun s), hper, funext (h i)]
  exact (((L'.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp s
    ((g i).differentiable s).hasDerivAt).deriv

/-- Two slices at one time have the same pieces. -/
theorem isPiece_congr {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
    {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
    {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    {arc : ArcCode.Point k l → ArcCode.Point k l} (hp : L.IsPiece R hole rim circle arc) :
    L'.IsPiece R hole rim circle arc :=
  (hL.agreesOn hL').isPiece hp fun P _ _ => mem_univ P

/-- Two slices at one time have the same fillings. -/
theorem isFilling_congr {m : ℕ} {H : PictureHole} {e : Fin m → PictureEnd}
    {U : VirtualTangleDiagram m} {point : Fin U.numCrossings → ℝ × ℝ}
    {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {inner : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hf : L.IsFilling H e U point ends inner) : L'.IsFilling H e U point ends inner :=
  (hL.agreesOn hL').isFilling hf (subset_univ _)

end LinkCobordism.IsSliceAt

end Canon

end
