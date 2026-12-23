import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Grouping
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps

/-!
# Cuts of a filled disc are determined by their places

A filling of a crossing hole is determined by the crossing, and fillings and their cuts pass to a
link that agrees over the disc. So two pairs of cuts of the fillings of a disc at two times, along
holes that correspond by their places, give the same maps, up to one sign.

## Main results

* `Link.HoleFilling.eq_of_crossing`;
* `Link.HoleFilling.ofAgreesOn`, `Link.HoleCut.ofAgreesOn`, `Link.HoleFilling.Same`;
* `Link.HoleCut.map_slot_congr`.
-/

noncomputable section

open Set Function Sum

namespace Canon.Link

open CategoryTheory BarNatan

variable {L L' : Link} {n : ℕ}

/-- A crossing has one filling. -/
theorem HoleFilling.eq_of_crossing {P : ℝ × ℝ} {e : Fin n → PictureEnd}
    (F F' : L.HoleFilling (.crossing P) e) : F = F' := by
  obtain ⟨⟨⟨N, M, edge, hee, hen⟩, pos, inw, hout⟩, point, ends, circle, hT, hF⟩ := F
  obtain ⟨⟨⟨N', M', edge', hee', hen'⟩, pos', inw', hout'⟩, point', ends', circle', hT', hF'⟩ := F'
  rcases hF.refines with ⟨c, r, h, -⟩ | ⟨hk, h0⟩
  · simp at h
  rcases hF'.refines with ⟨c, r, h, -⟩ | ⟨hk', h0'⟩
  · simp at h
  dsimp at h0 h0' hk hk' point point' ends ends'
  obtain rfl : N = 1 := hk.eq_one
  obtain rfl : N' = 1 := hk'.eq_one
  obtain rfl : M = 0 := h0
  obtain rfl : M' = 0 := h0'
  obtain rfl : inw = inw' := funext fun o => (hF.isInward_eq o).trans (hF'.isInward_eq o).symm
  obtain rfl : point = point' := funext fun x =>
    PictureHole.crossing.inj ((hk.hole_eq x).trans (hk'.hole_eq x).symm)
  obtain rfl : ends = ends' := funext₂ fun x j => (hk.end_eq x j).trans (hk'.end_eq x j).symm
  obtain rfl : pos = pos' := funext fun x => (hF.isPositive_eq x).trans (hF'.isPositive_eq x).symm
  obtain rfl : edge = edge' := by
    refine Equiv.ext fun y => ?_
    let U : VirtualTangleDiagram n := ⟨⟨1, 0, edge, hee, hen⟩, pos, inw, hout⟩
    let U' : VirtualTangleDiagram n := ⟨⟨1, 0, edge', hee', hen'⟩, pos, inw, hout'⟩
    obtain ⟨p, rfl⟩ := (ArcCode.crossingPointEquiv 1 n).surjective y
    have key : ∀ p, tangleArc U' p = tangleArc U p := by
      have hi : ∀ (V : VirtualTangleDiagram n), Involutive (tangleArc V) := fun V q => by
        simp [tangleArc, V.edge_edge]
      rintro (⟨x, j⟩ | o)
      · exact (hk'.arc_eq x j).trans (hk.arc_eq x j).symm
      · obtain ⟨j, rfl⟩ : ∃ j, Fin.cast (hk.card_eq 0) j = o :=
          ⟨Fin.cast (hk.card_eq 0).symm o, Fin.ext rfl⟩
        have h := hk.arc_eq 0 j
        have h' := hk'.arc_eq 0 j
        rw [show tangleArc U' (inr (Fin.cast (hk.card_eq 0) j)) =
            inl ⟨0, j⟩ from (congrArg (tangleArc U') h'.symm).trans (hi U' _),
          show tangleArc U (inr (Fin.cast (hk.card_eq 0) j)) =
            inl ⟨0, j⟩ from (congrArg (tangleArc U) h.symm).trans (hi U _)]
    simpa [tangleArc, U, U'] using (key p).symm
  obtain rfl : circle = circle' := funext fun a => (Fin.elim0 a)
  rfl

/-- Fillings in possibly different links are the same code with crossings and circles at the same
places. -/
def HoleFilling.Same {n' : ℕ} {H H' : PictureHole} {e : Fin n → PictureEnd}
    {e' : Fin n' → PictureEnd} (F : L.HoleFilling H e) (F' : L'.HoleFilling H' e') : Prop :=
  n = n' ∧ HEq F.code F'.code ∧ HEq F.point F'.point ∧ HEq F.ends F'.ends ∧ HEq F.circle F'.circle

namespace HoleFilling.Same

variable {L'' : Link} {n' n'' : ℕ} {H H' H'' : PictureHole} {e : Fin n → PictureEnd}
  {e' : Fin n' → PictureEnd} {e'' : Fin n'' → PictureEnd} {F : L.HoleFilling H e}
  {F' : L'.HoleFilling H' e'} {F'' : L''.HoleFilling H'' e''}

theorem refl (F : L.HoleFilling H e) : F.Same F :=
  ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem symm (h : F.Same F') : F'.Same F :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem trans (h : F.Same F') (h' : F'.Same F'') : F.Same F'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩

/-- In one link, with one hole and one list they are one filling. -/
theorem heq {F' : L.HoleFilling H' e'} (h : F.Same F') (hH : H = H') (he : HEq e e') :
    HEq F F' := by
  obtain ⟨_, _, _, _, _, _⟩ := F
  obtain ⟨_, _, _, _, _, _⟩ := F'
  obtain ⟨rfl, hc, hp, hx, hi⟩ := h
  obtain rfl := hH
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hi
  rfl

/-- The same filling with its list given in another way. -/
theorem exists_filling (F : L.HoleFilling H e) (hn : n = n') (he : HEq e e') :
    ∃ F' : L.HoleFilling H e', F.Same F' := by
  subst hn
  obtain rfl := eq_of_heq he
  exact ⟨F, .refl F⟩

end HoleFilling.Same

/-- The filling of a hole in a link that agrees over it. -/
def HoleFilling.ofAgreesOn {H : PictureHole} {e : Fin n → PictureEnd} (F : L.HoleFilling H e)
    {Ω : Set (ℝ × ℝ)} (h : L.AgreesOn L' Ω) (hΩ : H.carrier ⊆ Ω) : L'.HoleFilling H e :=
  { F with isFilling := h.isFilling F.isFilling hΩ }

theorem HoleFilling.same_ofAgreesOn {H : PictureHole} {e : Fin n → PictureEnd}
    (F : L.HoleFilling H e) {Ω : Set (ℝ × ℝ)} (h : L.AgreesOn L' Ω) (hΩ : H.carrier ⊆ Ω) :
    F.Same (F.ofAgreesOn h hΩ) :=
  ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

variable {c : ℝ × ℝ} {r : ℝ} {e : Fin n → PictureEnd} {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k n}
  {H : Fin d → PictureHole} {he : ∀ i, Fin (k i) → PictureEnd}

namespace HoleCut

variable {F : L.HoleFilling (.disc c r) e} {part : ∀ i, L.HoleFilling (H i) (he i)}

/-- The holes of a cut of a disc lie over it. -/
theorem carrier_subset (C : L.HoleCut F A H he part) (hne : ∀ i, H i ≠ .disc c r)
    (i : Fin d) : (H i).carrier ⊆ roundDisc c r :=
  ((C.isPiece hne).proper.subset i).trans fun _ hP => le_of_lt (α := ℝ) hP

/-- The cut of a filled disc in a link that agrees over the disc. -/
def ofAgreesOn (C : L.HoleCut F A H he part) (hne : ∀ i, H i ≠ .disc c r) {Ω : Set (ℝ × ℝ)}
    (h : L.AgreesOn L' Ω) (hΩ : roundDisc c r ⊆ Ω) :
    L'.HoleCut (F.ofAgreesOn h hΩ) A H he
      fun i => (part i).ofAgreesOn h ((C.carrier_subset hne i).trans hΩ) where
  circle := C.circle
  refines := .inl ⟨c, r, rfl, h.isPiece (C.isPiece hne) fun _ hP _ => hΩ hP⟩
  cut := C.cut
  crossingPoint_cut := C.crossingPoint_cut
  circle_cut z := by
    suffices key : ∀ q, F.circle (C.cut.circle z) = L.filledCircle (fun i => (part i).ends) he e
        C.circle (fun i => (part i).circle) q →
        F.circle (C.cut.circle z) = L'.filledCircle (fun i => (part i).ends) he e C.circle
          (fun i => (part i).circle) q from key _ (C.circle_cut z)
    intro q hX
    refine hX.trans ?_
    rcases q with a | ⟨j, a⟩ | S
    · rfl
    · rfl
    have hp := F.isTangleIn.isPiece
    obtain ⟨m, hm, hin⟩ := (Set.ext_iff.1 hp.range_circle _).1 ⟨_, rfl⟩
    refine hX.symm.trans (hm.trans (h.loopCircle_eq
      (U := (show PictureRegion _ from ⟨c, r, fun x => .crossing (F.point x)⟩).interior)
      (PictureRegion.isOpen_interior _)
      (fun _ hmem => hΩ (le_of_lt (α := ℝ) hmem.1)) hin (hX.symm.trans hm) ?_).symm)
    rintro (⟨j, ⟨x, o⟩ | o⟩ | ⟨j, o⟩ | o) -
    · rcases (part j).isFilling.refines with ⟨_, _, -, hp'⟩ | ⟨hk, -⟩
      · exact (hp'.isHoleList x).mem_image o
      · show ∃ m, ((part j).ends x o).1 ∈ range (L.curve m)
        rw [hk.end_eq x o]
        exact ((C.isPiece hne).isHoleList j).mem_image _
    · exact ((C.isPiece hne).isHoleList j).mem_image o
    · exact ((C.isPiece hne).isHoleList j).mem_image o
    · obtain ⟨i, u, hu, -⟩ := (C.isPiece hne).isRimList.1 o
      exact ⟨i, u, hu⟩

variable {e' : Fin n → PictureEnd} {F' : L'.HoleFilling (.disc c r) e'}
  {H' : Fin d → PictureHole} {he' : ∀ i, Fin (k i) → PictureEnd}
  {part' : ∀ i, L'.HoleFilling (H' i) (he' i)}
  {d₁ : ℕ} {k₁ : Fin d₁ → ℕ} {A₁ : ArcCode k₁ n} {H₁ H₁' : Fin d₁ → PictureHole}
  {he₁ he₁' : ∀ i, Fin (k₁ i) → PictureEnd} {part₁ : ∀ i, L.HoleFilling (H₁ i) (he₁ i)}
  {part₁' : ∀ i, L'.HoleFilling (H₁' i) (he₁' i)}

/-- Two pairs of cuts whose holes differ in their order only give one map, up to one sign. -/
theorem map_slot_reindex {π : Fin d₁ ≃ Fin d} {A₁ : ArcCode (fun i => k (π i)) n}
    (C : L.HoleCut F A H he part) (C' : L'.HoleCut F' A H' he' part')
    (C₁ : L.HoleCut F A₁ (fun i => H (π i)) (fun i => he (π i)) fun i => part (π i))
    (C₁' : L'.HoleCut F' A₁ (fun i => H' (π i)) (fun i => he' (π i)) fun i => part' (π i))
    (hne : ∀ i, H i ≠ .disc c r) (hne' : ∀ i, H' i ≠ .disc c r) (i₁ : Fin d₁)
    (hcircle : ∀ a a₁, C.circle a = C₁.circle a₁ → C'.circle a = C₁'.circle a₁)
    (g : (part (π i₁)).code.bracket ℤ (part (π i₁)).isPlanar ⟶
      (part' (π i₁)).code.bracket ℤ (part' (π i₁)).isPlanar) :
    C.cut.map C'.cut F.isPlanar F'.isPlanar
        (slotFamily (hT := fun i => (part i).isPlanar) (hT' := fun i => (part' i).isPlanar)
          (π i₁) g) =
      C₁.cut.map C₁'.cut F.isPlanar F'.isPlanar
        (slotFamily (hT := fun i => (part (π i)).isPlanar) (hT' := fun i => (part' (π i)).isPlanar)
          i₁ g) ∨
    C.cut.map C'.cut F.isPlanar F'.isPlanar
        (slotFamily (hT := fun i => (part i).isPlanar) (hT' := fun i => (part' i).isPlanar)
          (π i₁) g) =
      -C₁.cut.map C₁'.cut F.isPlanar F'.isPlanar
        (slotFamily (hT := fun i => (part (π i)).isPlanar) (hT' := fun i => (part' (π i)).isPlanar)
          i₁ g) := by
  have hA := C.isPiece hne
  have hA' := C'.isPiece hne'
  have hA₁ := C₁.isPiece fun i => hne (π i)
  obtain ⟨h, hfree⟩ := hA.exists_reindexing (π := π) hA₁
  have hI := hA.isReindexing (T := fun i => (part i).code) (fun i => (part i).isFilling) F.isTangleIn hfree C₁.crossingPoint_cut
    C₁.circle_cut C.crossingPoint_cut C.circle_cut
  have hI' := hA'.isReindexing (T := fun i => (part' i).code) (h := h) (circle₁ := C₁'.circle)
    (fun i => (part' i).isFilling)
    F'.isTangleIn (fun a => hcircle _ _ (hfree a)) C₁'.crossingPoint_cut C₁'.circle_cut
    C'.crossingPoint_cut C'.circle_cut
  have hfam : (fun i => slotFamily (hT := fun i => (part i).isPlanar)
      (hT' := fun i => (part' i).isPlanar) (π i₁) g (π i)) =
      slotFamily (hT := fun i => (part (π i)).isPlanar) (hT' := fun i => (part' (π i)).isPlanar)
        i₁ g := funext fun i => by
    rcases eq_or_ne i i₁ with rfl | hi
    · exact (slotFamily_self (hT := fun i => (part i).isPlanar)
        (hT' := fun i => (part' i).isPlanar) (π i) g).trans
        (slotFamily_self (hT := fun i => (part (π i)).isPlanar)
          (hT' := fun i => (part' (π i)).isPlanar) i g).symm
    · rw [slotFamily_of_ne (π.injective.ne hi), slotFamily_of_ne hi]
      rfl
  have key := hI.map_eq_or_eq_neg hI' (hT := fun i => (part i).isPlanar)
    (hT' := fun i => (part' i).isPlanar) (D := F.code) (D' := F'.code) F.isPlanar F'.isPlanar
    (slotFamily (hT := fun i => (part i).isPlanar) (hT' := fun i => (part' i).isPlanar) (π i₁) g)
  refine key.imp (fun e => e.trans (congrArg _ hfam)) fun e => e.trans ?_
  exact congrArg Neg.neg (congrArg _ hfam)

/-- **Two pairs of cuts along holes that correspond by places give one map.** At each of two
times a filled disc is cut along two lists of holes, all crossings but one, which is filled alike
in both lists, and the circles of the two pieces correspond at both times alike. Then a map at
that hole gives the same map of the fillings of the disc, up to one sign. -/
theorem map_slot_congr (C : L.HoleCut F A H he part) (C' : L'.HoleCut F' A H' he' part')
    (C₁ : L.HoleCut F A₁ H₁ he₁ part₁) (C₁' : L'.HoleCut F' A₁ H₁' he₁' part₁')
    (hne : ∀ i, H i ≠ .disc c r) (hne' : ∀ i, H' i ≠ .disc c r) (π : Fin d₁ ≃ Fin d)
    (i₁ : Fin d₁) (hH : ∀ i, H₁ i = H (π i)) (hH' : ∀ i, H₁' i = H' (π i))
    (hcross : ∀ i, i ≠ i₁ → ∃ P Q, H₁ i = .crossing P ∧ H₁' i = .crossing Q)
    (hk : k₁ i₁ = k (π i₁)) (hlist : HEq (he₁ i₁) (he (π i₁)))
    (hlist' : HEq (he₁' i₁) (he' (π i₁))) (hpart : HEq (part₁ i₁) (part (π i₁)))
    (hpart' : HEq (part₁' i₁) (part' (π i₁)))
    (hcircle : ∀ a a₁, C.circle a = C₁.circle a₁ → C'.circle a = C₁'.circle a₁)
    (g : (part (π i₁)).code.bracket ℤ (part (π i₁)).isPlanar ⟶
      (part' (π i₁)).code.bracket ℤ (part' (π i₁)).isPlanar) :
    ∃ g₁ : (part₁ i₁).code.bracket ℤ (part₁ i₁).isPlanar ⟶
        (part₁' i₁).code.bracket ℤ (part₁' i₁).isPlanar, HEq g₁ g ∧
      (C.cut.map C'.cut F.isPlanar F'.isPlanar
          (slotFamily (hT := fun i => (part i).isPlanar) (hT' := fun i => (part' i).isPlanar)
            (π i₁) g) =
        C₁.cut.map C₁'.cut F.isPlanar F'.isPlanar
          (slotFamily (hT := fun i => (part₁ i).isPlanar) (hT' := fun i => (part₁' i).isPlanar)
            i₁ g₁) ∨
      C.cut.map C'.cut F.isPlanar F'.isPlanar
          (slotFamily (hT := fun i => (part i).isPlanar) (hT' := fun i => (part' i).isPlanar)
            (π i₁) g) =
        -C₁.cut.map C₁'.cut F.isPlanar F'.isPlanar
          (slotFamily (hT := fun i => (part₁ i).isPlanar) (hT' := fun i => (part₁' i).isPlanar)
            i₁ g₁)) := by
  have hA := C.isPiece hne
  have hA' := C'.isPiece hne'
  have hne₁ : ∀ i, H₁ i ≠ .disc c r := fun i => hH i ▸ hne _
  have hne₁' : ∀ i, H₁' i ≠ .disc c r := fun i => hH' i ▸ hne' _
  have hA₁ := C₁.isPiece hne₁
  have hA₁' := C₁'.isPiece hne₁'
  obtain rfl : H₁ = fun i => H (π i) := funext hH
  obtain rfl : H₁' = fun i => H' (π i) := funext hH'
  have hslot : ∀ i, i ≠ i₁ → ∃ P Q, H (π i) = .crossing P ∧ H' (π i) = .crossing Q ∧
      L.IsSlotList P (he₁ i) ∧ L.IsSlotList P (he (π i)) ∧
      L'.IsSlotList Q (he₁' i) ∧ L'.IsSlotList Q (he' (π i)) := fun i hi => by
    obtain ⟨P, Q, hP, hQ⟩ := hcross i hi
    replace hP : H (π i) = .crossing P := hP
    replace hQ : H' (π i) = .crossing Q := hQ
    have h₁ := hA₁.isHoleList i
    have h₂ := hA₁'.isHoleList i
    have h₃ := hA.isHoleList (π i)
    have h₄ := hA'.isHoleList (π i)
    simp only [PictureRegion.hole_mk] at h₁ h₂ h₃ h₄
    rw [hP] at h₁ h₃
    rw [hQ] at h₂ h₄
    exact ⟨P, Q, hP, hQ, h₁, h₃, h₂, h₄⟩
  obtain rfl : k₁ = fun i => k (π i) := funext fun i => by
    rcases eq_or_ne i i₁ with rfl | hi
    · exact hk
    · obtain ⟨P, Q, -, -, h₁, h₂, -⟩ := hslot i hi
      exact h₁.choose.trans h₂.choose.symm
  obtain rfl : he₁ = fun i => he (π i) := funext fun i => by
    rcases eq_or_ne i i₁ with rfl | hi
    · exact eq_of_heq hlist
    · obtain ⟨P, Q, -, -, h₁, h₂, -⟩ := hslot i hi
      exact h₁.unique h₂
  obtain rfl : he₁' = fun i => he' (π i) := funext fun i => by
    rcases eq_or_ne i i₁ with rfl | hi
    · exact eq_of_heq hlist'
    · obtain ⟨P, Q, -, -, -, -, h₁, h₂⟩ := hslot i hi
      exact h₁.unique h₂
  have key : ∀ {M : Link} {m : ℕ} {K : PictureHole} {x : Fin m → PictureEnd} {P : ℝ × ℝ},
      K = .crossing P → ∀ G G' : M.HoleFilling K x, G = G' := by
    rintro M m K x P rfl G G'
    exact G.eq_of_crossing G'
  obtain rfl : part₁ = fun i => part (π i) := funext fun i => by
    rcases eq_or_ne i i₁ with rfl | hi
    · exact eq_of_heq hpart
    · obtain ⟨P, Q, hP, -⟩ := hslot i hi
      exact key hP _ _
  obtain rfl : part₁' = fun i => part' (π i) := funext fun i => by
    rcases eq_or_ne i i₁ with rfl | hi
    · exact eq_of_heq hpart'
    · obtain ⟨P, Q, -, hQ, -⟩ := hslot i hi
      exact key hQ _ _
  exact ⟨g, HEq.rfl, map_slot_reindex C C' C₁ C₁' hne hne' i₁ hcircle g⟩

end HoleCut

end Canon.Link

end
