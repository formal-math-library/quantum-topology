/-
A tetrahedron and a bubble on one of its faces as patches.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Triangulation
import Canon.Lemmas.SpineCalculus.Moves.Flip.Flipped
import Canon.Lemmas.SpineCalculus.Moves.Flip.Frontier
import Canon.Lemmas.SpineCalculus.Moves.SamePattern

/-!
# A 1–4 move and a bubble with one 2–3 move

Let `t` be the tetrahedron on one side of a face. A 1–4 move at `t` and a bubble at the face
followed by the 2–3 move between the pillow tetrahedron over `t` and the pushed `t` give
triangulations with the same pattern of gluing: three new tetrahedra correspond by their names, and
the new tetrahedron on the face corresponds to the other tetrahedron of the pillow.

## Main definitions

* `SpineCalculus.centrePatch`: the patch of a 1–4 move.
* `SpineCalculus.pillowPatch`: the patch of the 2–3 move after the bubble.
* `SpineCalculus.pillowEquiv`, `SpineCalculus.pillowTurn`: the correspondence of the tetrahedra.

## Main results

* `SpineCalculus.keepsGluing_pillowEquiv`: the two patterns are the same.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus

/-- The name of the centre alone. -/
abbrev centreName : Finset (Fin 5) := {0}

/-- The only member of `centreName`. -/
abbrev centrePole : ↥centreName := ⟨0, by decide⟩

/-- A new name of the tetrahedron on the face. -/
abbrev frontName : ↥centreNameᶜ := ⟨1, by decide⟩

/-- The order of the vertices of the tetrahedron that misses `p`, for which the vertex `a` of a
tetrahedron that misses `1` has the name `0`. -/
def sideOrder (a : Fin 4) (p : Fin 5) : Perm (Fin 4) :=
  apexExchange 1 p * Equiv.swap a 0

/-- The orders of the new tetrahedra, the same after both moves. -/
abbrev sideOrders {P : Finset (Fin 5)} (a : Fin 4) (q : ↥Pᶜ) : Perm (Fin 4) :=
  sideOrder a q

/-- Exchanging a name with itself changes nothing. -/
theorem apexExchange_self : ∀ p, apexExchange p p = 1 :=
  fun p => Equiv.ext (by revert p; decide +kernel)

/-- Exchanging back and forth changes nothing. -/
theorem apexExchange_zero_one : apexExchange 0 1 * apexExchange 1 0 = 1 :=
  Equiv.ext (by decide +kernel)

/-- Towards the pole `1` the vertices keep their numbers. -/
theorem corr_sideOrder_one (a : Fin 4) (q : Fin 5) :
    corr 1 q (sideOrder a 1) (sideOrder a q) = 1 := by
  simp [corr, sideOrder, apexExchange_self, mul_assoc]

/-- So they do from the pole `0` to the pole `1`. -/
theorem corr_sideOrder_zero_one (a : Fin 4) :
    corr 0 1 (sideOrder a 0) (sideOrder a 1) = 1 := by
  rw [corr, sideOrder, sideOrder, mul_assoc, ← mul_assoc (apexExchange 0 1), apexExchange_zero_one,
    apexExchange_self]
  simp

/-- The vertex named `0` where `1` is missed. -/
theorem place_sideOrder_one_zero (a : Fin 4) : place 1 (sideOrder a 1) 0 = a := by
  rw [place_one_zero, Equiv.symm_apply_eq]
  simp [sideOrder, apexExchange_self]

/-- The vertex named `1` where `0` is missed is the same. -/
theorem place_sideOrder_zero_one (a : Fin 4) : place 0 (sideOrder a 0) 1 = a := by
  have h := corr_place (sideOrder a 0) (sideOrder a 1) (show (0 : Fin 5) ≠ 1 by decide)
  rw [corr_sideOrder_zero_one, place_sideOrder_one_zero] at h
  exact h

/-- Outside the pole `1` the vertices named by a new name are off `a`. -/
theorem place_sideOrder_ne (a : Fin 4) {q : Fin 5} (h0 : q ≠ 0) (h1 : q ≠ 1) :
    place 0 (sideOrder a 0) q ≠ a := fun h =>
  h1 (Patch.place_injOn h0 one_ne_zero (h.trans (place_sideOrder_zero_one a).symm))

/-- A new name other than the two poles. -/
theorem mem_poles_compl {q : ↥centreNameᶜ} (h : (q : Fin 5) ≠ 1) : (q : Fin 5) ∈ polesᶜ :=
  mem_compl.2 fun hm => (mem_insert.1 hm).elim
    (fun h0 => mem_compl.1 q.2 (mem_singleton.2 h0)) fun h1 => h (mem_singleton.1 h1)

/-- Glued sides of two flipped triangulations that correspond keep their gluing. -/
theorem keepsGluing_of_glueTo {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
    [T2Space N] {T : GluedTetrahedra M} {U : GluedTetrahedra N} {P Q : Finset (Fin 5)}
    {X : Patch T P} {Y : Patch U Q} {ord : ↥Pᶜ → Perm (Fin 4)} {ord' : ↥Qᶜ → Perm (Fin 4)}
    {hI : ∀ t a, ¬ T.ideal t a} {hP : P.Nonempty} {hQ : Pᶜ.Nonempty}
    {hI' : ∀ t a, ¬ U.ideal t a} {hP' : Q.Nonempty} {hQ' : Qᶜ.Nonempty}
    {e : X.NewTet → Y.NewTet} {π : X.NewTet → Perm (Fin 4)} {y y' : X.NewTet × Fin 4}
    {z z' : Y.NewTet × Fin 4} {ρ σ : Perm (Fin 4)} (h : X.GlueTo ord y y' ρ)
    (h' : Y.GlueTo ord' z z' σ) (hz : (e y.1, π y.1 y.2) = z) (hz' : (e y'.1, π y'.1 y'.2) = z')
    (hσ : σ = π y'.1 * ρ * (π y.1)⁻¹) :
    KeepsGluing (T := X.flipped ord hI hP hQ) (U := Y.flipped ord' hI' hP' hQ') e π y := by
  obtain ⟨h1, h2⟩ := X.glue_flipped ord hI hP hQ h
  obtain ⟨k1, k2⟩ := Y.glue_flipped ord' hI' hP' hQ' h'
  subst hz hz' hσ
  unfold KeepsGluing
  rw [h1, h2]
  exact ⟨k1, k2⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] {T : GluedTetrahedra M}
  (hT : T.IsQuasiRegular) (f : T.Face) (b : Bool)

omit [T2Space M] in
/-- The other side of the face. -/
theorem neighbourSide_bubbleBase :
    T.neighbourSide (bubbleBase f b) (bubbleApex f b) = T.side (f, !b) := by
  cases b
  exacts [neighbourSide_side_false T f, neighbourSide_side_true T f]

omit [T2Space M] in
/-- The gluing back from the other side of the face. -/
theorem gluingPerm_bubbleBase_not :
    T.gluingPerm (bubbleBase f (!b)) (bubbleApex f (!b)) =
      (T.gluingPerm (bubbleBase f b) (bubbleApex f b)).symm := by
  have h := T.gluingPerm_neighbourSide (bubbleBase f b) (bubbleApex f b)
  rwa [neighbourSide_bubbleBase] at h

omit [T2Space M] in
/-- The gluing carries the apex to the apex. -/
theorem gluingPerm_bubbleApex :
    T.gluingPerm (bubbleBase f b) (bubbleApex f b) (bubbleApex f b) = bubbleApex f (!b) := by
  rw [gluingPerm_apply_self, neighbourSide_bubbleBase]

/-- The gluing to a pushed tetrahedron. -/
theorem bubbleTri_glue_outer (c : Bool) :
    (bubbleTri hT f).neighbourSide (.inr c) (bubbleApex f c) =
        (.inl (bubbleBase f c), bubbleApex f c) ∧
      (bubbleTri hT f).gluingPerm (.inr c) (bubbleApex f c) = 1 :=
  ⟨(bubbleTri_neighbourSide hT f (.inr (.inl c)) true).1,
    (bubbleTri_neighbourSide hT f (.inr (.inl c)) true).2⟩

/-- The gluing inside the pillow. -/
theorem bubbleTri_glue_inner (c : Bool) {o : Fin 4} (ho : o ≠ bubbleApex f c) :
    (bubbleTri hT f).neighbourSide (.inr c) o =
        (.inr (!c), T.gluingPerm (bubbleBase f c) (bubbleApex f c) o) ∧
      (bubbleTri hT f).gluingPerm (.inr c) o =
        T.gluingPerm (bubbleBase f c) (bubbleApex f c) := by
  cases c
  · rw [gluingPerm_side_false]
    exact bubbleTri_neighbourSide hT f (.inr (.inr ⟨o, ho⟩)) false
  · rw [gluingPerm_side_true]
    have ho' : (T.perm f).symm o ≠ bubbleApex f false := fun h => ho (by
      rw [← (T.perm f).apply_symm_apply o, h]
      exact T.perm_apex f)
    have h := bubbleTri_neighbourSide hT f (.inr (.inr ⟨_, ho'⟩)) true
    simp only [bubbleSideFun, Equiv.apply_symm_apply, bubblePerm, if_pos] at h
    exact h

/-- The other gluings are the old ones. -/
theorem bubbleTri_glue_inl {u : T.Tet} {i : Fin 4} (h : ∀ c, (u, i) ≠ T.side (f, c)) :
    (bubbleTri hT f).neighbourSide (.inl u) i =
        (.inl (T.neighbourSide u i).1, (T.neighbourSide u i).2) ∧
      (bubbleTri hT f).gluingPerm (.inl u) i = T.gluingPerm u i := by
  obtain ⟨g, c, hg⟩ := T.exists_side_eq (u, i)
  obtain ⟨rfl, rfl⟩ : (T.side (g, c)).1 = u ∧ (T.side (g, c)).2 = i := by simp [hg]
  have hne : g ≠ f := by rintro rfl; exact h c rfl
  have h' := bubbleTri_neighbourSide hT f (.inl ⟨g, hne⟩) c
  cases c
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact h'
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    exact h'

omit [T2Space M] in
/-- The patch of a 1–4 move at the tetrahedron on one side of a face. -/
@[reducible]
def centrePatch : Patch T centreName where
  tet _ := bubbleBase f b
  tet_injective p q _ := Subtype.ext ((mem_singleton.1 p.2).trans (mem_singleton.1 q.2).symm)
  order _ := sideOrder (bubbleApex f b) 0
  glue p q h := absurd (Subtype.ext ((mem_singleton.1 p.2).trans (mem_singleton.1 q.2).symm)) h

/-- The tetrahedra of the patch of the 2–3 move after the bubble. -/
def pillowTet (p : ↥poles) : T.Tet ⊕ Bool :=
  if p = nearPole then .inr b else .inl (bubbleBase f b)

omit [T2Space M] in
/-- The pillow tetrahedron is the near one. -/
theorem pillowTet_nearPole : pillowTet f b nearPole = .inr b := if_pos rfl

omit [T2Space M] in
/-- The pushed tetrahedron is the far one. -/
theorem pillowTet_farPole : pillowTet f b farPole = .inl (bubbleBase f b) := if_neg (by decide)

/-- The patch of the 2–3 move between a pillow tetrahedron and the pushed one beside it. -/
@[reducible]
def pillowPatch : Patch (bubbleTri hT f) poles where
  tet := pillowTet f b
  tet_injective p q := by
    obtain rfl | rfl := eq_nearPole_or_farPole p <;>
      obtain rfl | rfl := eq_nearPole_or_farPole q <;>
        simp [pillowTet_nearPole, pillowTet_farPole]
  order p := sideOrder (bubbleApex f b) p
  glue p q hne := by
    obtain ⟨h1, h2⟩ := bubbleTri_glue_outer hT f b
    have h := (bubbleTri hT f).neighbourSide_neighbourSide (.inr b) (bubbleApex f b)
    have h' := (bubbleTri hT f).gluingPerm_neighbourSide (.inr b) (bubbleApex f b)
    rw [h1] at h h'
    rw [h2] at h'
    obtain rfl | rfl := eq_nearPole_or_farPole p <;>
      obtain rfl | rfl := eq_nearPole_or_farPole q
    · exact absurd rfl hne
    · simp only [pillowTet_nearPole, pillowTet_farPole, place_sideOrder_one_zero,
        place_sideOrder_zero_one, corr_sideOrder_one]
      exact ⟨h1, h2⟩
    · simp only [pillowTet_nearPole, pillowTet_farPole, place_sideOrder_one_zero,
        place_sideOrder_zero_one, corr_sideOrder_zero_one]
      exact ⟨h, h'⟩
    · exact absurd rfl hne

/-- A side outside the patch after the bubble. -/
theorem corresp_pillow_keep (w : T.Tet ⊕ Bool) (h : w ∉ Set.range (pillowTet f b)) (i : Fin 4) :
    (pillowPatch hT f b).Corresp (sideOrders (bubbleApex f b)) (w, i) (.inl ⟨w, h⟩, i) 1 :=
  Patch.Corresp.keep (X := pillowPatch hT f b) ⟨w, h⟩ i

/-- An outer side of the pillow tetrahedron. -/
theorem corresp_pillow_near (q : ↥polesᶜ) :
    (pillowPatch hT f b).Corresp (sideOrders (bubbleApex f b))
      (.inr b, place 1 (sideOrder (bubbleApex f b) 1) q)
      (.inr q, place 1 (sideOrder (bubbleApex f b) 1) q) 1 := by
  have h := Patch.Corresp.flip (X := pillowPatch hT f b)
    (ord := sideOrders (bubbleApex f b)) nearPole q
  have he := corr_place (p := 1) (q := (q : Fin 5)) (sideOrder (bubbleApex f b) 1)
    (sideOrder (bubbleApex f b) q) (Patch.coe_ne nearPole q)
  rw [corr_sideOrder_one, Perm.one_apply] at he
  simp only [pillowTet_nearPole, sideOrders, corr_sideOrder_one] at h
  rwa [← he] at h

/-- An outer side of the pushed tetrahedron. -/
theorem corresp_pillow_far (q : ↥polesᶜ) :
    (pillowPatch hT f b).Corresp (sideOrders (bubbleApex f b))
      (.inl (bubbleBase f b), place 0 (sideOrder (bubbleApex f b) 0) q)
      (.inr q, place q (sideOrder (bubbleApex f b) q) 0)
      (corr 0 q (sideOrder (bubbleApex f b) 0) (sideOrder (bubbleApex f b) q)) := by
  have h := Patch.Corresp.flip (X := pillowPatch hT f b)
    (ord := sideOrders (bubbleApex f b)) farPole q
  simpa only [pillowTet_farPole, sideOrders] using h

omit [T2Space M] in
/-- A tetrahedron other than the one of the 1–4 move is outside the pillow patch. -/
theorem inl_notMem_pillowTet {u : T.Tet} (h : u ∉ Set.range (centrePatch f b).tet) :
    (Sum.inl u : T.Tet ⊕ Bool) ∉ Set.range (pillowTet f b) := by
  rintro ⟨p, hp⟩
  obtain rfl | rfl := eq_nearPole_or_farPole p
  · rw [pillowTet_nearPole] at hp; cases hp
  · rw [pillowTet_farPole] at hp
    exact h ⟨centrePole, Sum.inl_injective hp⟩

omit [T2Space M] in
/-- The other tetrahedron of the pillow is outside the pillow patch. -/
theorem inr_notMem_pillowTet : (Sum.inr (!b) : T.Tet ⊕ Bool) ∉ Set.range (pillowTet f b) := by
  rintro ⟨p, hp⟩
  obtain rfl | rfl := eq_nearPole_or_farPole p
  · rw [pillowTet_nearPole] at hp
    simp at hp
  · rw [pillowTet_farPole] at hp; cases hp

/-- The tetrahedron after the bubble and the 2–3 move that corresponds to one after the 1–4
move. -/
def pillowImage : (centrePatch f b).NewTet → (pillowPatch hT f b).NewTet
  | .inl u => .inl ⟨.inl u.1, inl_notMem_pillowTet f b u.2⟩
  | .inr q => if h : (q : Fin 5) = 1 then .inl ⟨.inr (!b), inr_notMem_pillowTet f b⟩
    else .inr ⟨q, mem_poles_compl h⟩

/-- The image of the tetrahedron on the face. -/
theorem pillowImage_frontName :
    pillowImage hT f b (.inr frontName) = .inl ⟨.inr (!b), inr_notMem_pillowTet f b⟩ := by
  simp [pillowImage]

/-- The tetrahedra correspond one to one. -/
theorem pillowImage_bijective : Function.Bijective (pillowImage hT f b) := by
  refine ⟨?_, ?_⟩
  · rintro (u | q) (v | r) h
    · simp only [pillowImage, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inl (Subtype.ext h)
    · simp only [pillowImage] at h
      split_ifs at h
      simp at h
    · simp only [pillowImage] at h
      split_ifs at h
      simp at h
    · simp only [pillowImage] at h
      split_ifs at h with h1 h2 h2
      · exact congrArg Sum.inr (Subtype.ext (h1.trans h2.symm))
      · exact congrArg Sum.inr (Subtype.ext (congrArg Subtype.val (Sum.inr_injective h) :))
  · rintro (⟨u | c, hu⟩ | q)
    · exact ⟨.inl ⟨u, fun ⟨p, hp⟩ => hu ⟨farPole, (pillowTet_farPole f b).trans
        (congrArg Sum.inl hp)⟩⟩, rfl⟩
    · have hc : c ≠ b := fun h => hu ⟨nearPole, (pillowTet_nearPole f b).trans (by rw [h])⟩
      exact ⟨.inr frontName, (pillowImage_frontName hT f b).trans
        (congrArg Sum.inl (Subtype.ext (congrArg Sum.inr (Bool.eq_not.2 hc).symm)))⟩
    · have hq := mem_compl.1 q.2
      refine ⟨.inr ⟨q, mem_compl.2 fun h => hq (mem_insert.2 (.inl (mem_singleton.1 h)))⟩, ?_⟩
      exact dif_neg fun h => hq (mem_insert_of_mem (mem_singleton.2 h))

/-- The correspondence of the tetrahedra. -/
def pillowEquiv : (centrePatch f b).NewTet ≃ (pillowPatch hT f b).NewTet :=
  Equiv.ofBijective _ (pillowImage_bijective hT f b)

/-- The renaming of their vertices: across the face by its gluing. -/
def pillowTurn : (centrePatch f b).NewTet → Perm (Fin 4)
  | .inl _ => 1
  | .inr q => if (q : Fin 5) = 1 then T.gluingPerm (bubbleBase f b) (bubbleApex f b) else 1

omit [T2Space M] in
/-- The tetrahedron on the face is turned by the gluing. -/
theorem pillowTurn_frontName :
    pillowTurn f b (.inr frontName) = T.gluingPerm (bubbleBase f b) (bubbleApex f b) :=
  by simp [pillowTurn]

omit [T2Space M] in
/-- The others keep their vertices. -/
theorem pillowTurn_inr {q : ↥centreNameᶜ} (h : (q : Fin 5) ≠ 1) : pillowTurn f b (.inr q) = 1 :=
  if_neg h

/-- The image of the tetrahedron on the face. -/
theorem pillowEquiv_frontName :
    pillowEquiv hT f b (.inr frontName) = .inl ⟨.inr (!b), inr_notMem_pillowTet f b⟩ :=
  pillowImage_frontName hT f b

/-- The image of another new tetrahedron. -/
theorem pillowEquiv_inr {q : ↥centreNameᶜ} (h : (q : Fin 5) ≠ 1) :
    pillowEquiv hT f b (.inr q) = .inr ⟨q, mem_poles_compl h⟩ :=
  dif_neg h

/-- The triangulation after the 1–4 move. -/
abbrev centreTri : GluedTetrahedra M :=
  (centrePatch f b).flipped (sideOrders (bubbleApex f b)) hT.1 (by decide) (by decide)

/-- The triangulation after the bubble and the 2–3 move. -/
abbrev pillowTri : GluedTetrahedra M :=
  (pillowPatch hT f b).flipped (sideOrders (bubbleApex f b))
    (isQuasiRegular_bubbleTri hT f).1 (by decide) (by decide)

/-- The tetrahedron on the face and another new one keep their gluing. -/
theorem keepsGluing_front {r : ↥centreNameᶜ} (hr : (r : Fin 5) ≠ 1) :
    KeepsGluing (T := centreTri hT f b) (U := pillowTri hT f b) (pillowEquiv hT f b)
      (pillowTurn f b) (.inr frontName, place 1 (sideOrder (bubbleApex f b) 1) r) := by
  have hne : frontName ≠ r := fun h => hr (congrArg Subtype.val h).symm
  have hoa : place 1 (sideOrder (bubbleApex f b) 1) r ≠ bubbleApex f b := fun h =>
    mem_compl.1 r.2 (mem_singleton.2 (Patch.place_injOn hr (by decide)
      (h.trans (place_sideOrder_one_zero _).symm)))
  have hro := corr_place (sideOrder (bubbleApex f b) 1) (sideOrder (bubbleApex f b) r) hr.symm
  rw [corr_sideOrder_one, Perm.one_apply] at hro
  have hgo : T.gluingPerm (bubbleBase f b) (bubbleApex f b)
      (place 1 (sideOrder (bubbleApex f b) 1) r) ≠ bubbleApex f (!b) := by
    rw [← gluingPerm_bubbleApex f b]
    exact (Equiv.injective _).ne hoa
  obtain ⟨i1, i2⟩ := bubbleTri_glue_inner hT f (!b) hgo
  rw [gluingPerm_bubbleBase_not, Bool.not_not, Equiv.symm_apply_apply] at i1
  rw [gluingPerm_bubbleBase_not] at i2
  refine keepsGluing_of_glueTo (.inner frontName r hne)
    (.outer (corresp_pillow_keep hT f b (.inr (!b)) (inr_notMem_pillowTet f b) _)
      (by rw [i1]; exact corresp_pillow_near hT f b ⟨r, mem_poles_compl hr⟩)) ?_ ?_ ?_
  · rw [pillowEquiv_frontName, pillowTurn_frontName]
  · rw [pillowEquiv_inr hT f b hr, pillowTurn_inr f b hr, Perm.one_apply, hro]
  · rw [pillowTurn_frontName, pillowTurn_inr f b hr, i2]
    simp only [sideOrders, corr_sideOrder_one]
    simp [Perm.inv_def]

/-- The side at the old face keeps its gluing. -/
theorem keepsGluing_face :
    KeepsGluing (T := centreTri hT f b) (U := pillowTri hT f b) (pillowEquiv hT f b)
      (pillowTurn f b) (.inr frontName, bubbleApex f b) := by
  have hnot : (T.side (f, !b)).1 ∉ Set.range (centrePatch f b).tet := fun ⟨_, hp⟩ => by
    have := bubbleBase_injective hT f hp
    simp at this
  have hflip : (centrePatch f b).Corresp (sideOrders (bubbleApex f b))
      (bubbleBase f b, bubbleApex f b) (.inr frontName, bubbleApex f b) 1 := by
    have := Patch.Corresp.flip (X := centrePatch f b) (ord := sideOrders (bubbleApex f b))
      centrePole frontName
    simpa only [sideOrders, place_sideOrder_zero_one, place_sideOrder_one_zero,
      corr_sideOrder_zero_one] using this
  obtain ⟨o1, o2⟩ := bubbleTri_glue_outer hT f (!b)
  refine keepsGluing_of_glueTo (.outer hflip (y' := (.inl ⟨_, hnot⟩, bubbleApex f (!b))) (ψ := 1)
      (by rw [neighbourSide_bubbleBase]; exact Patch.Corresp.keep ⟨_, hnot⟩ _))
    (.outer (corresp_pillow_keep hT f b (.inr (!b)) (inr_notMem_pillowTet f b)
        (bubbleApex f (!b)))
      (by rw [o1]; exact corresp_pillow_keep hT f b _ (inl_notMem_pillowTet f b hnot) _)) ?_ ?_ ?_
  · rw [pillowEquiv_frontName, pillowTurn_frontName, gluingPerm_bubbleApex]
  · rfl
  · rw [pillowTurn_frontName, o2]
    simp [pillowTurn]

/-- All sides of the new tetrahedra keep their gluing. -/
theorem keepsGluing_new (q : ↥centreNameᶜ) (i : Fin 4) :
    KeepsGluing (T := centreTri hT f b) (U := pillowTri hT f b) (pillowEquiv hT f b)
      (pillowTurn f b) (.inr q, i) := by
  rw [← place_name (q : Fin 5) (sideOrder (bubbleApex f b) q) i]
  obtain ⟨v, hv⟩ : ∃ v, name (q : Fin 5) (sideOrder (bubbleApex f b) q) i = v := ⟨_, rfl⟩
  have hvq : v ≠ (q : Fin 5) := hv ▸ name_ne _ _ _
  rw [hv]
  by_cases hq : (q : Fin 5) = 1
  · obtain rfl : q = frontName := Subtype.ext hq
    by_cases hv0 : v = 0
    · subst hv0
      rw [place_sideOrder_one_zero]
      exact keepsGluing_face hT f b
    · exact keepsGluing_front hT f b (r := ⟨v, mem_compl.2 (by simpa using hv0)⟩) hvq
  have hq0 : (q : Fin 5) ≠ 0 := fun h => mem_compl.1 q.2 (mem_singleton.2 h)
  by_cases hv0 : v = 0
  · subst hv0
    have hoa := place_sideOrder_ne (bubbleApex f b) hq0 hq
    have hside : ∀ d, (bubbleBase f b, place 0 (sideOrder (bubbleApex f b) 0) q) ≠ T.side (f, d) :=
      fun d h => hoa (by
        have e : bubbleBase f b = bubbleBase f d := (Prod.ext_iff.1 h).1
        obtain rfl := bubbleBase_injective hT f e
        exact congrArg Prod.snd h)
    have hu : (T.neighbourSide (bubbleBase f b) (place 0 (sideOrder (bubbleApex f b) 0) q)).1 ∉
        Set.range (centrePatch f b).tet := fun ⟨_, hp⟩ =>
      otherSide_fst_ne hT (bubbleBase f b, _) hp.symm
    obtain ⟨i1, i2⟩ := bubbleTri_glue_inl hT f hside
    refine keepsGluing_of_glueTo
      (.outer (Patch.Corresp.flip (X := centrePatch f b) (ord := sideOrders (bubbleApex f b))
        centrePole q) (Patch.Corresp.keep ⟨_, hu⟩ _))
      (.outer (corresp_pillow_far hT f b ⟨q, mem_poles_compl hq⟩)
        (by rw [i1]; exact corresp_pillow_keep hT f b _ (inl_notMem_pillowTet f b hu) _)) ?_ ?_ ?_
    · rw [pillowEquiv_inr hT f b hq, pillowTurn_inr f b hq]
      rfl
    · rfl
    · rw [pillowTurn_inr f b hq, i2]
      simp [pillowTurn]
  by_cases hv1 : v = 1
  · subst hv1
    have hne : frontName ≠ q := fun h => hq (congrArg Subtype.val h).symm
    have h := (keepsGluing_front hT f b hq).neighbour
    have t1 := ((centrePatch f b).glue_flipped (sideOrders (bubbleApex f b)) hT.1 (by decide)
      (by decide) (.inner frontName q hne)).1
    exact t1 ▸ h
  · have hv' : v ∈ centreNameᶜ := mem_compl.2 (by simpa using hv0)
    refine keepsGluing_of_glueTo
      (.inner q ⟨v, hv'⟩ fun h => hvq (congrArg Subtype.val h).symm)
      (.inner ⟨q, mem_poles_compl hq⟩ ⟨v, mem_poles_compl (q := ⟨v, hv'⟩) hv1⟩
        fun h => hvq (congrArg Subtype.val h :).symm) ?_ ?_ ?_
    · rw [pillowEquiv_inr hT f b hq, pillowTurn_inr f b hq]
      rfl
    · rw [pillowEquiv_inr hT f b (q := ⟨v, hv'⟩) hv1, pillowTurn_inr f b (q := ⟨v, hv'⟩) hv1]
      rfl
    · rw [pillowTurn_inr f b hq, pillowTurn_inr f b (q := ⟨v, hv'⟩) hv1]
      simp

/-- The two triangulations after the moves have the same pattern of gluing. -/
theorem keepsGluing_pillowEquiv (y : (centrePatch f b).NewTet × Fin 4) :
    KeepsGluing (T := centreTri hT f b) (U := pillowTri hT f b) (pillowEquiv hT f b)
      (pillowTurn f b) y := by
  obtain ⟨⟨u, hu⟩ | q, i⟩ := y
  swap
  · exact keepsGluing_new hT f b q i
  by_cases hn : (T.neighbourSide u i).1 = bubbleBase f b
  · -- next to the tetrahedron of the move
    set z := (T.neighbourSide u i).2 with hz
    let q : ↥centreNameᶜ := ⟨name 0 (sideOrder (bubbleApex f b) 0) z,
      mem_compl.2 fun h => name_ne _ _ _ (mem_singleton.1 h)⟩
    have hflip : (centrePatch f b).Corresp (sideOrders (bubbleApex f b)) (T.neighbourSide u i)
        (.inr q, place q (sideOrder (bubbleApex f b) q) 0)
        (corr 0 q (sideOrder (bubbleApex f b) 0) (sideOrder (bubbleApex f b) q)) := by
      rw [show T.neighbourSide u i = (bubbleBase f b, place 0 (sideOrder (bubbleApex f b) 0) q)
        from Prod.ext hn (place_name 0 (sideOrder (bubbleApex f b) 0) z).symm]
      exact Patch.Corresp.flip (X := centrePatch f b) centrePole q
    have t1 := ((centrePatch f b).glue_flipped (sideOrders (bubbleApex f b)) hT.1 (by decide)
      (by decide) (.outer (Patch.Corresp.keep ⟨u, hu⟩ i) hflip)).1
    have t2 := (centreTri hT f b).neighbourSide_neighbourSide (.inl ⟨u, hu⟩) i
    rw [t1] at t2
    exact t2 ▸ (keepsGluing_new hT f b q (place q (sideOrder (bubbleApex f b) q) 0)).neighbour
  · have hu' : (T.neighbourSide u i).1 ∉ Set.range (centrePatch f b).tet := fun ⟨_, hp⟩ =>
      hn hp.symm
    have hside : ∀ d, (u, i) ≠ T.side (f, d) := by
      intro d h
      obtain rfl | rfl := Bool.eq_or_eq_not d b
      · exact hu ⟨centrePole, (congrArg Prod.fst h).symm⟩
      · apply hn
        have h' := T.neighbourSide_neighbourSide (bubbleBase f b) (bubbleApex f b)
        rw [neighbourSide_bubbleBase, ← h] at h'
        exact congrArg Prod.fst h'
    obtain ⟨i1, i2⟩ := bubbleTri_glue_inl hT f hside
    refine keepsGluing_of_glueTo
      (.outer (Patch.Corresp.keep ⟨u, hu⟩ i) (Patch.Corresp.keep ⟨_, hu'⟩ _))
      (.outer (corresp_pillow_keep hT f b (.inl u) (inl_notMem_pillowTet f b hu) i)
        (by rw [i1]; exact corresp_pillow_keep hT f b _ (inl_notMem_pillowTet f b hu') _)) ?_ ?_ ?_
    · rfl
    · rfl
    · rw [i2]
      simp [pillowTurn]

end SpineCalculus

end
