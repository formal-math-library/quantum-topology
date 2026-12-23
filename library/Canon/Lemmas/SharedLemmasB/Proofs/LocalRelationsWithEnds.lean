/-
The local relations between cobordisms with any number of ends, in the two forms.
-/
import Canon.Bridge.Proofs.BarNatan.Relations
import Canon.Lemmas.SharedLemmasB.Proofs.CobordismsWithEnds

/-!
# Bar-Natan's category of cobordisms modulo the local relations: the two definitions agree

For every number `k` of ends, reading a cobordism of `BarNatan.Cob3 k` as the multiset of its
components carries the relations `S`, `T` and `4Tu` of `BarNatan.localGen` to those of
`Canon.BarNatan.localRelations`, and back.  `Canon/Bridge` has this for smoothings without ends.

## Main results

* `SharedLemmasB.CobordismsWithEnds.toUndotted`: the functor from `BarNatan.Cob3l k` to
  `Canon.BarNatan.UndottedCob ℤ k`.
* `toUndotted_full`, `toUndotted_faithful`, `toUndotted_essSurj`: it is an equivalence.
-/

namespace SharedLemmasB.CobordismsWithEnds

open CategoryTheory BarNatan
open Canon.BarNatan (ComponentData Atom amalgamate localRelations localClass glueLocal)
open Canon.BarNatan.Cobordism (flip keepIncl pictureIncl closedSurface sideBySide)

variable {k : ℕ}

section Turning

variable {S T : Canon.BarNatan.Smoothing k} {C : Type} [Fintype C] [DecidableEq C]

/-- Exchanging source and target, with the further circles left in the target. -/
def turnAtom : Atom S (T.addCircles C) → Atom T (S.addCircles C) :=
  Sum.elim (fun s => Sum.inr (Sum.inl (Sum.inl s)))
    (Sum.elim (Sum.elim Sum.inl fun c => Sum.inr (Sum.inl (Sum.inr c))) fun i =>
      Sum.inr (Sum.inr i))

/-- Exchanging source and target twice gives back the piece of the boundary. -/
@[simp] theorem turnAtom_turnAtom (a : Atom S (T.addCircles C)) : turnAtom (turnAtom a) = a := by
  rcases a with a | (a | a) | i <;> rfl

/-- Exchanging source and target is injective on the pieces of the boundary. -/
theorem turnAtom_injective :
    Function.Injective (turnAtom : Atom S (T.addCircles C) → Atom T (S.addCircles C)) :=
  Function.LeftInverse.injective turnAtom_turnAtom

/-- Exchanging source and target keeps the vertical lines of a component. -/
theorem walls_map_turnAtom (p : ComponentData (Atom S (T.addCircles C))) :
    (p.map turnAtom).walls = p.walls := by
  ext i
  simp [ComponentData.walls, turnAtom]

/-- Exchanging source and target keeps the number of boundary circles of a component. -/
theorem boundaryCircles_map_turnAtom (p : ComponentData (Atom S (T.addCircles C))) :
    (p.map turnAtom).boundaryCircles = p.boundaryCircles := by
  have h₁ : (p.map turnAtom).boundary.toLeft = p.boundary.toRight.toLeft.toLeft := by
    ext; simp [turnAtom]
  have h₂ : (p.map turnAtom).boundary.toRight.toLeft.toLeft = p.boundary.toLeft := by
    ext; simp [turnAtom]
  have h₃ : (p.map turnAtom).boundary.toRight.toLeft.toRight =
      p.boundary.toRight.toLeft.toRight := by
    ext; simp [turnAtom]
  have h₄ : Canon.closureUnder T.arc S.arc = Canon.closureUnder S.arc T.arc := by
    funext i
    ext j
    rw [Canon.mem_closureUnder_iff T.arc.injective S.arc.injective,
      Canon.mem_closureUnder_iff S.arc.injective T.arc.injective]
    constructor <;> exact fun h => h.mono fun _ _ => Or.symm
  rw [ComponentData.boundaryCircles, ComponentData.boundaryCircles, h₁, walls_map_turnAtom,
    ← Finset.card_toLeft_add_card_toRight (u := (p.map turnAtom).boundary.toRight.toLeft), h₂, h₃,
    ← Finset.card_toLeft_add_card_toRight (u := p.boundary.toRight.toLeft)]
  change _ + (p.walls.image (Canon.closureUnder T.arc S.arc)).card =
    _ + (p.walls.image (Canon.closureUnder S.arc T.arc)).card
  rw [h₄]
  omega

/-- A cobordism with further circles in its target, turned upside down around them. -/
def turn (X : Canon.BarNatan.Cobordism S (T.addCircles C)) :
    Canon.BarNatan.Cobordism T (S.addCircles C) where
  components := X.components.map (ComponentData.map turnAtom)
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    obtain ⟨a, rfl⟩ : ∃ b, turnAtom b = a := ⟨turnAtom a, turnAtom_turnAtom a⟩
    simpa only [ComponentData.map_boundary, Finset.mem_image, turnAtom_injective.eq_iff,
      exists_eq_right] using X.countP_eq_one a
  isSurface p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨h, g, hg⟩ := X.isSurface q hq
    refine ⟨fun i hi => ?_, g, ?_⟩
    · rw [walls_map_turnAtom] at hi ⊢
      exact (h i hi).symm
    · rw [boundaryCircles_map_turnAtom, walls_map_turnAtom, ComponentData.map_degree]
      exact hg

/-- Turning a cobordism upside down twice gives it back. -/
theorem turn_turn (X : Canon.BarNatan.Cobordism S (T.addCircles C)) : turn (turn X) = X := by
  refine Canon.BarNatan.Cobordism.ext ?_
  show (X.components.map _).map _ = _
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' X.components]
  exact Multiset.map_congr rfl fun p _ => ComponentData.ext
    (by simp [Finset.image_image, Function.comp_def]) rfl rfl

/-- Turning a cobordism without dots upside down gives one without dots. -/
theorem isUndotted_turn {X : Canon.BarNatan.Cobordism S (T.addCircles C)} (h : X.IsUndotted) :
    (turn X).IsUndotted := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exact h q hq

/-- Filling the further circles commutes with turning upside down. -/
theorem fill_turn (X : Canon.BarNatan.Cobordism S (T.addCircles C))
    (P : Canon.BarNatan.Cobordism (Canon.BarNatan.Smoothing.ofCircles C)
      Canon.BarNatan.Smoothing.empty) :
    (turn X).comp (sideBySide (Canon.BarNatan.Cobordism.id S) P) =
      (X.comp (sideBySide (Canon.BarNatan.Cobordism.id T) P)).flip := by
  refine Canon.BarNatan.Cobordism.ext ?_
  have hP : P.components.map (ComponentData.map (pictureIncl (S := T) (T := S))) =
      (P.components.map (ComponentData.map (pictureIncl (S := S) (T := T)))).map
        (ComponentData.map turnAtom) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext x
    rcases x with x | x | x
    · rfl
    · exact x.elim0
    · exact x.elim0
  rw [Canon.BarNatan.Cobordism.flip_components, Canon.BarNatan.Cobordism.fill_components,
    Canon.BarNatan.Cobordism.fill_components, hP,
    show (turn X).components = X.components.map (ComponentData.map turnAtom) from rfl,
    ← Multiset.map_add, Canon.BarNatan.amalgamate_map turnAtom_injective, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply]
  refine ComponentData.ext (Finset.ext fun x => ?_) rfl rfl
  simp only [ComponentData.mem_comap_boundary, ComponentData.map_boundary, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, e⟩
    refine ⟨Canon.BarNatan.flipAtom x, ?_, Canon.BarNatan.flipAtom_flipAtom x⟩
    have e' : keepIncl (Canon.BarNatan.flipAtom x) = a := by
      rw [← turnAtom_turnAtom a, e]
      rcases x with x | x | i <;> rfl
    exact e' ▸ ha
  · rintro ⟨b, hb, rfl⟩
    refine ⟨_, hb, ?_⟩
    rcases b with b | b | i <;> rfl

/-- A closed surface glued in beside a cobordism is one more component. -/
theorem fill_closedSurface (X : Canon.BarNatan.Cobordism S (T.addCircles (Fin 0))) (g : ℕ) :
    (X.comp (sideBySide (Canon.BarNatan.Cobordism.id T) (closedSurface g 0))).components =
      ⟨∅, 2 - 2 * (g : ℤ), 0⟩ ::ₘ (X.comp (sideBySide (Canon.BarNatan.Cobordism.id T)
        (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty))).components := by
  rw [Canon.BarNatan.Cobordism.fill_components, Canon.BarNatan.Cobordism.fill_components,
    show (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty).components = 0 from rfl,
    Multiset.map_zero, add_zero,
    show (closedSurface g 0).components.map (ComponentData.map (pictureIncl (S := S) (T := T))) =
      {(⟨∅, 2 - 2 * (g : ℤ), 0⟩ : ComponentData (Atom S (T.addCircles (Fin 0))))} from by
        simp [closedSurface, ComponentData.map],
    add_comm, amalgamate_add_of_empty _ fun p hp => by
      rw [Multiset.mem_singleton] at hp
      simp [hp],
    Multiset.map_add, Multiset.map_singleton, Multiset.singleton_add]
  congr 1
  exact ComponentData.ext (by ext; simp) rfl rfl

end Turning

variable {O O' : Smoothing k}

/-- The closed component of genus `g` has Euler characteristic `2 - 2g`. -/
theorem piece_empty (O O' : Smoothing k) (g : ℕ) :
    piece O O' ∅ g = ⟨∅, 2 - 2 * (g : ℤ), 0⟩ :=
  ComponentData.ext (Finset.image_empty _)
    (by simp [piece, partWeight, circleCount, pointCount]) rfl

/-- A component with boundary has a boundary circle. -/
theorem one_le_circleCount {K : Finset (Port O O')} (hK : K.Nonempty) :
    1 ≤ circleCount O O' K := by
  obtain ⟨x | l, hx⟩ := hK
  · exact le_add_right (Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)⟩)
  · exact le_add_left (Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hx⟩⟩)

/-- A surface of the other form with boundary and of degree at least zero has genus zero. -/
theorem piece_zero_eq {p : ComponentData (Atom (other O) (other O'))} (hp : p.IsSurface)
    (hd : p.dots = 0) (hdeg : 0 ≤ p.degree) {K : Finset (Port O O')} (hK : K.Nonempty)
    (hb : ∀ x, portAtom O O' x ∈ p.boundary ↔ x ∈ K) : piece O O' K 0 = p := by
  obtain ⟨g, hg⟩ := exists_piece_eq hp hd
  have hKp : (Finset.univ.filter fun x => portAtom O O' x ∈ p.boundary) = K := by
    ext x
    simp [hb]
  rw [hKp] at hg
  have h := one_le_circleCount hK
  have h' : partWeight O O' g K = p.degree := congrArg ComponentData.degree hg
  unfold partWeight at h'
  obtain rfl : g = 0 := by omega
  exact hg

/-- The tube between two of four further loops, in the other form. -/
theorem toOther_tube (O : Smoothing k) {a b : Fin 4} (h : a ≠ b) :
    toOther (Cobordism.tube O a b) =
      (sideBySide (Canon.BarNatan.Cobordism.id (other O))
        (Canon.BarNatan.Cobordism.tube a b h)).flip := by
  set R := (sideBySide (Canon.BarNatan.Cobordism.id (other O))
    (Canon.BarNatan.Cobordism.tube a b h)).flip with hR
  refine Canon.BarNatan.Cobordism.ext ?_
  rw [toOther_components, closedPieces, show (Cobordism.tube O a b).closed = 0 from rfl,
    Multiset.map_zero, add_zero]
  refine Canon.BarNatan.eq_of_forall_mem (countP_openPieces _) R.countP_eq_one
    (openPieces_nonempty _) ?_ ?_
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨q, hq', rfl⟩ := Multiset.mem_map.1 hq
    · rcases Multiset.mem_add.1 hq' with hq' | hq' <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq'
      iterate 2
        exact Finset.Nonempty.image (Finset.Nonempty.image ⟨_, Finset.mem_insert_self _ _⟩ _) _
    · simp only [Canon.BarNatan.Cobordism.tube, Multiset.mem_cons, Multiset.mem_map] at hq'
      rcases hq' with rfl | ⟨c, -, rfl⟩ <;>
        exact Finset.Nonempty.image (Finset.Nonempty.image (by simp) _) _
  intro p hp
  obtain ⟨x, rfl⟩ := (mem_openPieces _).1 hp
  obtain ⟨q, hq, hd, hdeg, hb⟩ : ∃ q ∈ R.components, q.dots = 0 ∧ 0 ≤ q.degree ∧
      ∀ y, portAtom O (O.addLoops 4) y ∈ q.boundary ↔ tubeLabel O a b x = tubeLabel O a b y := by
    have hid : ∀ q ∈ (Canon.BarNatan.Cobordism.id (other O)).components,
        (q.map (Canon.BarNatan.atomMap Sum.inl id id)).map Canon.BarNatan.flipAtom ∈
          R.components := fun q hq =>
      Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hq)))
    have htube : ∀ q ∈ (Canon.BarNatan.Cobordism.tube a b h).components,
        (q.map (Canon.BarNatan.atomMap Sum.inr Fin.elim0 Fin.elim0)).map
          Canon.BarNatan.flipAtom ∈ R.components := fun q hq =>
      Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hq)))
    suffices key : ∃ q ∈ R.components, q.dots = 0 ∧ 0 ≤ q.degree ∧
        ∀ y : Atom (other O) ((other O).addCircles (Fin 4)), y ∈ q.boundary ↔
          tubeLabel O a b x = tubeLabel O a b ((portAtom O (O.addLoops 4)).symm y) by
      obtain ⟨q, hq, hd, hdeg, hb⟩ := key
      exact ⟨q, hq, hd, hdeg, fun y => (hb _).trans (by rw [Equiv.symm_apply_apply])⟩
    have hcyl : ∀ l : O.Loop, ∃ q ∈ R.components, q.dots = 0 ∧ 0 ≤ q.degree ∧
        ∀ y : Atom (other O) ((other O).addCircles (Fin 4)), y ∈ q.boundary ↔
          Sum.inr (Sum.inl l) = tubeLabel O a b ((portAtom O (O.addLoops 4)).symm y) := by
      intro l
      refine ⟨_, hid _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _
        (Finset.mem_univ l)))), rfl, le_rfl, fun y => ?_⟩
      rcases y with m | (m | m) | j
      · change _ ↔ Sum.inr (Sum.inl l) = Sum.inr (Sum.inl m)
        simp [Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap,
          Canon.BarNatan.flipAtom, eq_comm]
      · change _ ↔ Sum.inr (Sum.inl l) = Sum.inr (Sum.inl m)
        simp [Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap,
          Canon.BarNatan.flipAtom, eq_comm]
      · change _ ↔ Sum.inr (Sum.inl l) = Sum.inr (Sum.inr _)
        simp [Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap,
          Canon.BarNatan.flipAtom]
      · change _ ↔ Sum.inr (Sum.inl l) = Sum.inl _
        simp [Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap,
          Canon.BarNatan.flipAtom]
    rcases x with i | l | l | j
    · have hmem : piece O O ((Cobordism.id O).cls (Sum.inl i))
          ((Cobordism.id O).genus (Sum.inl i)) ∈
            (Canon.BarNatan.Cobordism.id (other O)).components := by
        rw [← toOther_id]
        exact Multiset.mem_add.2 (.inl ((mem_openPieces _).2 ⟨_, rfl⟩))
      refine ⟨_, hid _ hmem, rfl, (Cobordism.weight_id O (Sum.inl i)).ge, fun y => ?_⟩
      have hi : ∀ l, Sum.inr l ∉ (Cobordism.id O).cls (Sum.inl i) := fun l hl =>
        not_id_rel i l ((Cobordism.id O).mem_cls.1 hl)
      rcases y with m | (m | m) | j
      iterate 3
        refine iff_of_false ?_ Sum.inl_ne_inr
        simp [piece, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom, hi]
      have hrel : Sum.inl j ∈ (Cobordism.id O).cls (Sum.inl i) ↔
          tubeLabel O a b (Sum.inl i) = tubeLabel O a b (Sum.inl j) := by
        rw [Cobordism.mem_cls]
        change (Sum.inl (min i (O.pair i)) : Port O O) = Sum.inl (min j (O.pair j)) ↔ _
        simp only [tubeLabel, Sum.inl.injEq]
      refine Iff.trans ?_ hrel
      simp [piece, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
    · exact hcyl l
    · exact hcyl l
    by_cases hj : j = a ∨ j = b
    · refine ⟨_, htube ⟨{Sum.inl a, Sum.inl b}, 0, 0⟩
        (by simp [Canon.BarNatan.Cobordism.tube]), rfl, le_rfl, fun y => ?_⟩
      have hL : tubeLabel O a b (Sum.inr (Sum.inr (Sum.inr j))) = Sum.inr (Sum.inr a) := by
        rcases hj with rfl | rfl <;> simp [tubeLabel, h]
      rw [hL]
      rcases y with m | (m | m) | i
      · refine iff_of_false ?_ fun e => by simpa using Sum.inr_injective e
        simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · refine iff_of_false ?_ fun e => by simpa using Sum.inr_injective e
        simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · change _ ↔ Sum.inr (Sum.inr a) = Sum.inr (Sum.inr (if m = b then a else m))
        by_cases hm : m = b
        · subst hm
          simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
        · simp [hm, Ne.symm hm, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom, eq_comm]
      · refine iff_of_false ?_ Sum.inr_ne_inl
        simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
    · rw [not_or] at hj
      refine ⟨_, htube ⟨{Sum.inl j}, 1, 0⟩ (Multiset.mem_cons_of_mem (Multiset.mem_map.2
        ⟨j, Finset.mem_compl.2 (show j ∉ ({a, b} : Finset (Fin 4)) by simp [hj]), rfl⟩)), rfl,
        zero_le_one, fun y => ?_⟩
      have hL : tubeLabel O a b (Sum.inr (Sum.inr (Sum.inr j))) = Sum.inr (Sum.inr j) := by
        simp [tubeLabel, hj]
      rw [hL]
      rcases y with m | (m | m) | i
      · refine iff_of_false ?_ fun e => by simpa using Sum.inr_injective e
        simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · refine iff_of_false ?_ fun e => by simpa using Sum.inr_injective e
        simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · change _ ↔ Sum.inr (Sum.inr j) = Sum.inr (Sum.inr (if m = b then a else m))
        by_cases hm : m = b
        · subst hm
          simp [hj, Ne.symm hj.2, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
        · simp [hm, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom, eq_comm]
      · refine iff_of_false ?_ Sum.inr_ne_inl
        simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
  rw [show (Cobordism.tube O a b).genus x = 0 from rfl, piece_zero_eq (R.isSurface q hq) hd hdeg
    ⟨x, (Cobordism.tube O a b).mem_cls.2 ((Cobordism.tube O a b).rel.refl x)⟩ fun y =>
      (hb y).trans (Cobordism.tube O a b).mem_cls.symm]
  exact hq

/-- Gluing a tube between the further loops at the bottom of a cobordism is filling the further
circles with it. -/
theorem flip_tube_comp (f : Canon.BarNatan.Cobordism (other (O.addLoops 4))
    (other O')) {a b : Fin 4} (h : a ≠ b) :
    (toOther (Cobordism.tube O a b)).comp f =
      (turn (flip (S := (other O).addCircles (Fin 4)) f)).comp
        (sideBySide (Canon.BarNatan.Cobordism.id (other O'))
          (Canon.BarNatan.Cobordism.tube a b h)) := by
  rw [fill_turn, Canon.BarNatan.Cobordism.flip_comp, toOther_tube O h]
  exact congrArg _ (Canon.BarNatan.Cobordism.flip_flip f).symm

section Functor

/-- Smoothings and cobordisms without ends, read in the undotted category over the integers. -/
noncomputable def cob3ToUndotted (k : ℕ) : Cob3 k ⥤ Canon.BarNatan.UndottedCob ℤ k where
  obj X := ⟨other (Cob3.smoothing X)⟩
  map f := Canon.BarNatan.UndottedCob.ofCobordism (toOther (Cob3.cob f)) (isUndotted_toOther _)
  map_id X := Subtype.ext (congrArg (localClass (localRelations ℤ))
    (toOther_id (Cob3.smoothing X)))
  map_comp f g := by
    rw [Canon.BarNatan.UndottedCob.ofCobordism_comp]
    exact Subtype.ext (congrArg (localClass (localRelations ℤ))
      (toOther_comp (Cob3.cob f) (Cob3.cob g)))

/-- Formal combinations of cobordisms, read in the undotted category over the integers. -/
noncomputable def freeToUndotted (k : ℕ) : Free ℤ (Cob3 k) ⥤ Canon.BarNatan.UndottedCob ℤ k :=
  Free.lift ℤ (cob3ToUndotted k)

instance : (freeToUndotted k).Additive :=
  inferInstanceAs (Free.lift ℤ (cob3ToUndotted k)).Additive

/-- A cobordism goes to the class of its other form. -/
theorem freeToUndotted_map_freeMk (C : Cobordism O O') :
    ((freeToUndotted k).map (Cob3.freeMk C)).1 = localClass (localRelations ℤ) (toOther C) := by
  have h : (freeToUndotted k).map (Cob3.freeMk C) = (cob3ToUndotted k).map (Cob3.homMk C) :=
    (Free.lift_map_single ℤ (cob3ToUndotted k) (Cob3.homMk C) 1).trans (one_smul _ _)
  rw [h]
  rfl

/-- The generators of the local relations go to zero. -/
theorem freeToUndotted_map_eq_zero {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    (freeToUndotted k).map x = 0 := by
  refine Subtype.ext ?_
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [freeToUndotted_map_freeMk]
    refine Canon.BarNatan.localClass_eq_zero_of_sphere
      (toOther { C with closed := C.closed.erase 0 }) _ ?_
    rw [toOther_components, toOther_components, ← Multiset.add_cons]
    congr 1
    show C.closed.map (piece _ _ ∅) = _ ::ₘ (C.closed.erase 0).map (piece _ _ ∅)
    conv_lhs => rw [← Multiset.cons_erase hC, Multiset.map_cons]
    simp [piece_empty]
  · have ht : localClass (localRelations ℤ) (toOther (C.addClosed 1)) =
        (2 : ℤ) • localClass (localRelations ℤ) (toOther C) := by
      refine Canon.BarNatan.localClass_eq_two_smul_of_torus _ _ ?_
      rw [toOther_components, toOther_components, ← Multiset.add_cons]
      congr 1
      show (1 ::ₘ C.closed).map (piece _ _ ∅) = _
      rw [Multiset.map_cons]
      simp [piece_empty, closedPieces]
    rw [Functor.map_sub, Functor.map_add]
    change ((freeToUndotted k).map _).1 -
      (((freeToUndotted k).map _).1 + ((freeToUndotted k).map _).1) = 0
    rw [freeToUndotted_map_freeMk, freeToUndotted_map_freeMk]
    exact sub_eq_zero.2 (ht.trans (two_smul ℤ _))
  · simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, Functor.map_add, Functor.map_neg]
    change ((freeToUndotted k).map _).1 + (((freeToUndotted k).map _).1 +
      (-((freeToUndotted k).map _).1 + -((freeToUndotted k).map _).1)) = 0
    simp only [freeToUndotted_map_freeMk, toOther_comp]
    rw [flip_tube_comp _ (by decide : (0 : Fin 4) ≠ 1), flip_tube_comp _
        (by decide : (2 : Fin 4) ≠ 3),
      flip_tube_comp _ (by decide : (0 : Fin 4) ≠ 2), flip_tube_comp _
          (by decide : (1 : Fin 4) ≠ 3)]
    have h := Canon.BarNatan.glueLocal_mem (R := localRelations ℤ)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (turn (flip (S := (other O).addCircles (Fin 4)) (toOther D)))
    simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single] at h
    have h' := (Submodule.Quotient.mk_eq_zero _).2 h
    simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add] at h'
    refine Eq.trans ?_ h'
    simp only [localClass]
    abel

/-- The category `Cob³/l(∅)`, read in the undotted category over the integers. -/
noncomputable def toUndotted (k : ℕ) : Cob3l k ⥤ Canon.BarNatan.UndottedCob ℤ k :=
  CategoryTheory.Quotient.lift (localRel k) (freeToUndotted k) fun X Y f g h => by
    rw [← sub_eq_zero, ← Functor.map_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => (freeToUndotted k).map y = 0) ?_
      (Functor.map_zero _ _ _) (fun y z _ _ hy hz => by rw [Functor.map_add, hy, hz, add_zero])
      (fun y _ hy => by rw [Functor.map_neg, hy, neg_zero]) h
    rintro y ⟨O, O', a, x, b, hx, rfl⟩
    rw [Functor.map_comp, Functor.map_comp, freeToUndotted_map_eq_zero hx, Limits.zero_comp,
      Limits.comp_zero]

/-- The class of a cobordism goes to the class of its other form. -/
theorem toUndotted_map_homMk (C : Cobordism O O') :
    ((toUndotted k).map (Cob3l.homMk C)).1 = localClass (localRelations ℤ) (toOther C) :=
  freeToUndotted_map_freeMk C

instance : (toUndotted k).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective g
    exact (congrArg (toUndotted k).map ((Cob3l.quotient k).map_add (f := f) (g := g)).symm).trans
        (freeToUndotted k).map_add

/-- Every combination of cobordisms without dots comes from `Cob3l k`. -/
theorem exists_toUndotted_map_eq {X Y : Cob3l k}
    (x : (toUndotted k).obj X ⟶ (toUndotted k).obj Y) : ∃ f, (toUndotted k).map f = x := by
  suffices h : ∀ z ∈ Canon.BarNatan.undottedHom ℤ (other X.smoothing)
      (other Y.smoothing), ∃ f : X ⟶ Y, ((toUndotted k).map f).1 = z by
    obtain ⟨f, hf⟩ := h x.1 x.2
    exact ⟨f, Subtype.ext hf⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, hg, rfl⟩ := hz
    obtain ⟨C, rfl⟩ := exists_toOther_eq g hg
    exact ⟨Cob3l.homMk C, toUndotted_map_homMk C⟩
  | zero => exact ⟨0, congrArg Subtype.val ((toUndotted k).map_zero X Y)⟩
  | add z z' _ _ h h' =>
    obtain ⟨f, rfl⟩ := h
    obtain ⟨f', rfl⟩ := h'
    exact ⟨f + f', congrArg Subtype.val (toUndotted k).map_add⟩
  | smul n z _ h =>
    obtain ⟨f, rfl⟩ := h
    exact ⟨n • f, (congrArg Subtype.val ((toUndotted k).map_zsmul (f := f) (r := n))).trans
      (map_zsmul (Canon.BarNatan.undottedHom ℤ _ _).subtype n ((toUndotted k).map f))⟩

instance toUndotted_full : (toUndotted k).Full :=
  ⟨fun x => exists_toUndotted_map_eq x⟩

/-- The class in `Cob3l k` of the cobordism without dots that a cobordism is, or zero. -/
noncomputable def fromOther (g : Canon.BarNatan.Cobordism (other O) (other O')) :
    Cob3l.of O ⟶ Cob3l.of O' :=
  Function.extend toOther Cob3l.homMk 0 g

/-- The class of a cobordism comes back from its other form. -/
theorem fromOther_toOther (C : Cobordism O O') : fromOther (toOther C) = Cob3l.homMk C :=
  toOther_injective.extend_apply Cob3l.homMk 0 C

/-- The combination in `Cob3l k` of a combination of cobordisms. -/
noncomputable def fromOtherLinear :
    (Canon.BarNatan.Cobordism (other O) (other O') →₀ ℤ) →+
      (Cob3l.of O ⟶ Cob3l.of O') :=
  Finsupp.liftAddHom fun g => zmultiplesHom _ (fromOther g)

/-- A multiple of one cobordism goes to the multiple of its class. -/
theorem fromOtherLinear_single (g : Canon.BarNatan.Cobordism (other O) (other O'))
    (n : ℤ) : fromOtherLinear (Finsupp.single g n) = n • fromOther g := by
  simp [fromOtherLinear]

/-- The local relations of the other form, glued into a cobordism without dots, go to zero. -/
theorem fromOtherLinear_glueLocal {r : Canon.BarNatan.LocalPicture ℤ}
    (hr : r ∈ localRelations ℤ)
    (X : Canon.BarNatan.Cobordism (other O) ((other O').addCircles (Fin r.1)))
    (hX : X.IsUndotted) : fromOtherLinear (glueLocal X r.2) = 0 := by
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  have hclosed : ∀ (X : Canon.BarNatan.Cobordism (other O)
      ((other O').addCircles (Fin 0))), X.IsUndotted → ∃ C : Cobordism O O',
      X.comp (sideBySide (Canon.BarNatan.Cobordism.id _)
          (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty)) = toOther C ∧
        ∀ g, X.comp (sideBySide (Canon.BarNatan.Cobordism.id _) (closedSurface g 0)) =
          toOther (C.addClosed g) := by
    intro X hX
    obtain ⟨C, hC⟩ := exists_toOther_eq (X.comp (sideBySide (Canon.BarNatan.Cobordism.id _)
      (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty))) (by
        rw [Canon.BarNatan.Cobordism.isUndotted_iff_sum_dots, Canon.BarNatan.sum_dots_fill,
          (Canon.BarNatan.Cobordism.isUndotted_iff_sum_dots X).1 hX]
        rfl)
    refine ⟨C, hC.symm, fun g => Canon.BarNatan.Cobordism.ext ?_⟩
    rw [fill_closedSurface, ← hC, toOther_components, toOther_components, ← Multiset.add_cons]
    congr 1
    show _ = (g ::ₘ C.closed).map (piece _ _ ∅)
    rw [Multiset.map_cons]
    simp [piece_empty, closedPieces]
  rcases hr with rfl | rfl | rfl
  · obtain ⟨C, -, h⟩ := hclosed X hX
    simp only [glueLocal, Finsupp.mapDomain_single, fromOtherLinear_single, one_smul]
    rw [h, fromOther_toOther, Cob3l.homMk_addClosed_zero]
  · obtain ⟨C, h₀, h⟩ := hclosed X hX
    simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, map_sub,
      fromOtherLinear_single]
    rw [h, h₀, fromOther_toOther, fromOther_toOther, Cob3l.homMk_addClosed_one]
    abel
  · obtain ⟨D, hD⟩ := exists_toOther_eq (O := O.addLoops 4) (O' := O') (turn X).flip
      (Canon.BarNatan.Cobordism.flip_dots (isUndotted_turn hX))
    have key : ∀ {a b : Fin 4} (h : a ≠ b),
        X.comp (sideBySide (Canon.BarNatan.Cobordism.id _)
            (Canon.BarNatan.Cobordism.tube a b h)) =
          toOther ((Cobordism.tube O a b).comp D) := by
      intro a b h
      rw [toOther_comp, flip_tube_comp (toOther D) h, hD, Canon.BarNatan.Cobordism.flip_flip,
        turn_turn]
    simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      map_sub, map_add, fromOtherLinear_single, one_smul]
    rw [key, key, key, key, fromOther_toOther, fromOther_toOther, fromOther_toOther,
      fromOther_toOther, Cob3l.homMk_fourTu]
    abel

/-- A combination of cobordisms goes to the class of the combination of their other forms. -/
theorem freeToUndotted_map_eq_mk (c : Cobordism O O' →₀ ℤ) :
    ((freeToUndotted k).map (X := Cob3.freeOf O) (Y := Cob3.freeOf O') c).1 =
      Submodule.Quotient.mk (c.mapDomain toOther) := by
  have h : ((freeToUndotted k).map (X := Cob3.freeOf O) (Y := Cob3.freeOf O') c) =
      c.sum fun C n => n • (cob3ToUndotted k).map (Cob3.homMk C) := rfl
  rw [h, Finsupp.sum, Finsupp.mapDomain, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
  refine Eq.trans ?_ (map_sum (Submodule.mkQ _) _ _).symm
  refine Finset.sum_congr rfl fun C _ => ?_
  have e : Finsupp.single (toOther C) (c C) = c C • Finsupp.single (toOther C) (1 : ℤ) := by
    simp
  rw [e]
  exact (map_zsmul (Submodule.mkQ _) (c C) _).symm

/-- Only zero becomes zero among combinations of cobordisms without dots. -/
theorem eq_zero_of_toUndotted_map (f : Cob3l.of O ⟶ Cob3l.of O') (hf : (toUndotted k).map f = 0) :
    f = 0 := by
  classical
  obtain ⟨c, rfl⟩ : ∃ c : Cobordism O O' →₀ ℤ,
      (CategoryTheory.Quotient.functor (localRel k)).map (X := Cob3.freeOf O)
        (Y := Cob3.freeOf O') c = f :=
    (CategoryTheory.Quotient.functor (localRel k)).map_surjective f
  have hmem : Finsupp.mapDomain toOther c ∈ Canon.BarNatan.localSubmodule (localRelations ℤ)
      (other O) (other O') :=
    (Submodule.Quotient.mk_eq_zero _).1
      ((freeToUndotted_map_eq_mk c).symm.trans (congrArg Subtype.val hf))
  have hspan := Canon.BarNatan.mem_span_undotted_gluings hmem fun g hg => by
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
    exact isUndotted_toOther C
  have hz : fromOtherLinear (Finsupp.mapDomain toOther c) = 0 := by
    refine Submodule.span_induction (p := fun y _ => fromOtherLinear y = 0) ?_ (map_zero _)
      (fun y z _ _ hy hz => by rw [map_add, hy, hz, add_zero])
      (fun n y _ hy => (map_zsmul fromOtherLinear n y).trans (by rw [hy, smul_zero])) hspan
    rintro y ⟨r, hr, X', hX', rfl⟩
    exact fromOtherLinear_glueLocal hr X' hX'
  rw [← hz, Cob3l.map_eq_sum_homMk, fromOtherLinear, Finsupp.liftAddHom_apply,
    Finsupp.sum_mapDomain_index (fun _ => map_zero _) fun _ _ _ => map_add _ _ _]
  exact Finsupp.sum_congr fun C _ => by rw [zmultiplesHom_apply, fromOther_toOther]

instance toUndotted_faithful : (toUndotted k).Faithful where
  map_injective {X Y f g} h := sub_eq_zero.1
    (eq_zero_of_toUndotted_map (O := X.smoothing) (O' := Y.smoothing) (f - g)
      (((toUndotted k).map_sub).trans (sub_eq_zero.2 h)))

instance toUndotted_essSurj : (toUndotted k).EssSurj :=
  ⟨fun Y => ⟨Cob3l.of (Smoothings.equiv.symm Y.smoothing),
    ⟨eqToIso (congrArg Canon.BarNatan.UndottedCob.mk
      (Smoothings.equiv.apply_symm_apply Y.smoothing))⟩⟩⟩

/-- **The two categories of cobordisms modulo the local relations are equivalent.** -/
instance toUndotted_isEquivalence : (toUndotted k).IsEquivalence where

end Functor

end SharedLemmasB.CobordismsWithEnds
