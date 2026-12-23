/-
Starring an edge in its ring of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EdgeCycle
import Canon.Lemmas.Topology.TetrahedralGluing.Starring
import Mathlib.Data.Sym.Sym2

/-!
# Rings are exchanged for stars

A ring of tetrahedra around an edge is exchanged for the star of the middle of the edge by the
four moves.  A cycle in which no tetrahedron has the same neighbour on both sides is a region:
the vertices are the two ends and the pairs of neighbours.
-/

open Equiv Finset

namespace TetrahedralGluing

namespace Patch

variable {O : Type}

/-- The names in a ring: the two ends, and a vertex for each pair of neighbours. -/
def ringName (R : EdgeCycle O) (o : O) (c : Fin 4) : Fin 3 ⊕ Bool × Sym2 O :=
  ![.inl 0, .inl 1, .inr (false, s(o, R.right o)), .inr (true, s(o, R.left o))] c

/-- The names at the ports of a ring. -/
def ringPortName (R : EdgeCycle O) (b : O × Fin 2) (c : Fin 4) : Fin 3 ⊕ Bool × Sym2 O :=
  ringName R b.1 (swap (endLabel b.2) 3 c)

/-- The names in the star, the new vertex the third. -/
def edgeStarName (R : EdgeCycle O) (x : O × Fin 2) (c : Fin 4) : Fin 3 ⊕ Bool × Sym2 O :=
  if c = endLabel x.2 then .inl 2 else ringName R x.1 c

/-- The label that a name stands at. -/
def nameLabel : Fin 3 ⊕ Bool × Sym2 O → Fin 4 :=
  Sum.elim ![0, 1, 0] fun p => if p.1 then 3 else 2

/-- A name stands at its label. -/
theorem nameLabel_ringName (R : EdgeCycle O) (o : O) (c : Fin 4) :
    nameLabel (ringName R o c) = c := by
  fin_cases c <;> simp [nameLabel, ringName]

/-- Two tetrahedra of the cycle with one vertex at a label. -/
theorem eq_or_eq_of_ringName_eq (R : EdgeCycle O) {o o' : O} :
    (ringName R o 2 = ringName R o' 2 → o' = o ∨ o' = R.right o) ∧
      (ringName R o 3 = ringName R o' 3 → o' = o ∨ o' = R.left o) := by
  constructor <;> intro h <;> simp [ringName] at h <;> rcases h with h | h
  exacts [.inl h.1.symm, .inr h.2.symm, .inl h.1.symm, .inr h.2.symm]

/-- Two tetrahedra of a simple cycle with both further vertices in common are one. -/
theorem eq_of_ringName_eq (R : EdgeCycle O) (hR : ∀ o, R.left o ≠ R.right o) {o o' : O}
    (h2 : ringName R o 2 = ringName R o' 2) (h3 : ringName R o 3 = ringName R o' 3) : o' = o := by
  rcases (eq_or_eq_of_ringName_eq R).1 h2 with h | h
  · exact h
  rcases (eq_or_eq_of_ringName_eq R).2 h3 with h' | h'
  · exact h'
  · exact absurd (h'.symm.trans h) (hR o)

/-- Across each face of a ring the names are kept. -/
theorem ringName_left_right (R : EdgeCycle O) (o : O) (c : Fin 4) :
    (c ≠ 2 → ringName R (R.left o) c = ringName R o c) ∧
      (c ≠ 3 → ringName R (R.right o) c = ringName R o c) := by
  fin_cases c <;> simp [ringName, R.left_left, R.right_right, Sym2.eq_swap]

/-- A simple ring with its names is a region. -/
theorem ring_isNaming [DecidableEq O] (R : EdgeCycle O) (hR : ∀ o, R.left o ≠ R.right o) :
    (ring R).IsNaming (ringName R) (ringPortName R) := by
  let site : O × Fin 4 ⊕ O × Fin 2 → O × Fin 4 := Sum.elim id fun b => (b.1, endLabel b.2)
  let T : O → Fin 4 → Finset (Fin 3 ⊕ Bool × Sym2 O) := fun o c =>
    (univ.erase c).image (ringName R o)
  have htri : ∀ x, slotTriangle (ringName R) (ringPortName R) x = T (site x).1 (site x).2 := by
    rintro (f | b)
    · rfl
    · change (univ.erase 3).image (ringPortName R b) = (univ.erase (endLabel b.2)).image _
      rw [show ringPortName R b = ringName R b.1 ∘ swap (endLabel b.2) 3 from rfl, ← image_image,
        image_erase (swap (endLabel b.2) 3).injective, image_univ_equiv, swap_apply_right]
      rfl
  have hT : ∀ o o' c c', T o c = T o' c' → c = c' ∧
      ∀ d, d ≠ c → ringName R o d = ringName R o' d := by
    intro o o' c c' h
    have key : ∀ d, d ≠ c → d ≠ c' ∧ ringName R o d = ringName R o' d := by
      intro d hd
      have hm : ringName R o d ∈ T o' c' := by
        rw [← h]
        exact mem_image_of_mem _ (mem_erase.2 ⟨hd, mem_univ d⟩)
      obtain ⟨d', hd', he⟩ := mem_image.1 hm
      have := congrArg nameLabel he
      rw [nameLabel_ringName, nameLabel_ringName] at this
      subst this
      exact ⟨(mem_erase.1 hd').1, he.symm⟩
    refine ⟨?_, fun d hd => (key d hd).2⟩
    by_contra hne
    exact (key c' (Ne.symm hne)).1 rfl
  have hcompat : ∀ x c, c ≠ portLabel x →
      slotName (ringName R) (ringPortName R) ((ring R).partner x) ((ring R).map x c) =
        slotName (ringName R) (ringPortName R) x c := by
    rintro (⟨o, a⟩ | ⟨o, e⟩) c hc
    · fin_cases a
      · simp [slotName, ring, ringPortName, endLabel]
      · simp [slotName, ring, ringPortName, endLabel]
      · simpa [slotName, ring] using (ringName_left_right R o c).1 hc
      · simpa [slotName, ring] using (ringName_left_right R o c).2 hc
    · simp [slotName, ring, ringPortName]
  have hpartner : ∀ x y, slotTriangle (ringName R) (ringPortName R) y =
      slotTriangle (ringName R) (ringPortName R) x → y = x ∨ y = (ring R).partner x := by
    intro x y h
    rw [htri, htri] at h
    obtain ⟨hc, hn⟩ := hT _ _ _ _ h
    have hsame : ∀ c, c ≠ (site y).2 → ringName R (site x).1 c = ringName R (site y).1 c :=
      fun c hc' => (hn c hc').symm
    generalize hsx : site x = sx at hc hsame
    generalize hsy : site y = sy at hc hsame
    obtain ⟨o, a⟩ := sx
    obtain ⟨o', a'⟩ := sy
    simp only at hc hsame
    subst hc
    have hend : a' = 0 ∨ a' = 1 → o' = o := fun ha => eq_of_ringName_eq R hR
      (hsame 2 (by rcases ha with rfl | rfl <;> decide))
      (hsame 3 (by rcases ha with rfl | rfl <;> decide))
    have hend' : ∀ e : Fin 2, endLabel e = 0 ∨ endLabel e = 1 := by decide
    rcases x with ⟨o₁, a₁⟩ | ⟨o₁, e₁⟩ <;> rcases y with ⟨o₂, a₂⟩ | ⟨o₂, e₂⟩ <;>
      simp only [site, Sum.elim_inl, Sum.elim_inr, id, Prod.mk.injEq] at hsx hsy <;>
      obtain ⟨rfl, rfl⟩ := hsy <;> obtain ⟨rfl, hsx⟩ := hsx
    · subst hsx
      fin_cases a₁
      · exact .inl (by rw [hend (.inl rfl)])
      · exact .inl (by rw [hend (.inr rfl)])
      · rcases (eq_or_eq_of_ringName_eq R).2 (hsame 3 (by decide)) with h' | h'
        · exact .inl (by rw [h'])
        · exact .inr (by simp [ring, h'])
      · rcases (eq_or_eq_of_ringName_eq R).1 (hsame 2 (by decide)) with h' | h'
        · exact .inl (by rw [h'])
        · exact .inr (by simp [ring, h'])
    · subst hsx
      rw [hend (hend' e₂)]
      refine .inr ?_
      fin_cases e₂ <;> simp [ring, endLabel]
    · subst hsx
      rw [hend (hend' e₁)]
      exact .inr rfl
    · have he : e₁ = e₂ := Fin.castLE_injective _ hsx
      subst he
      rw [hend (hend' e₁)]
      exact .inl rfl
  have htwo : ∀ x, slotTriangle (ringName R) (ringPortName R) ((ring R).partner x) =
      slotTriangle (ringName R) (ringPortName R) x := by
    intro x
    ext u
    simp only [slotTriangle, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨c, rfl⟩ := ((ring R).map x).surjective d
      have hc : c ≠ portLabel x := fun e => hd (by rw [e]; exact (ring R).map_self x)
      exact ⟨c, hc, (hcompat x c hc).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(ring R).map x c,
        fun e => hc (((ring R).map x).injective (e.trans ((ring R).map_self x).symm)),
        hcompat x c hc⟩
  refine ⟨⟨fun o c d e => ?_, fun b c _ d _ e => ?_, fun o o' e => ?_,
    fun x => ⟨_, (ring R).partner_ne x, htwo x⟩,
    fun x y z hy hz ey ez => ((hpartner x y ey).resolve_left hy).trans
      ((hpartner x z ez).resolve_left hz).symm,
    fun b b' e => ?_⟩, hcompat⟩
  · simpa [nameLabel_ringName] using congrArg nameLabel e
  · simpa [ringPortName, nameLabel_ringName] using congrArg nameLabel e
  · have key : ∀ d, ringName R o d = ringName R o' d := fun d => by
      have hm : ringName R o d ∈ univ.image (ringName R o') :=
        e ▸ mem_image_of_mem _ (mem_univ d)
      obtain ⟨d', -, he⟩ := mem_image.1 hm
      have := congrArg nameLabel he
      rw [nameLabel_ringName, nameLabel_ringName] at this
      subst this
      exact he.symm
    exact (eq_of_ringName_eq R hR (key 2) (key 3)).symm
  · exact Sum.inr_injective ((hpartner _ _ e).resolve_right (by simp [ring]))

/-- Rings are exchanged for the stars of their edges by the four moves. -/
theorem markedEquivalent_edgeStar [Finite O] [Nonempty O] (R : EdgeCycle O) (p q : Prop) :
    (ring R).MarkedEquivalent (ringMarks p q) (edgeStar R) (edgeStarMarks p q) := by
  classical
  by_cases hR : ∀ o, R.left o ≠ R.right o
  swap
  · -- two tetrahedra
    push Not at hR
    obtain ⟨o₀, h₀⟩ := hR
    let g : Fin 2 → O := ![o₀, R.left o₀]
    have hall : ∀ o, o = o₀ ∨ o = R.left o₀ := by
      have := R.connected {o | o = o₀ ∨ o = R.left o₀} ⟨o₀, .inl rfl⟩ ?_
      · exact fun o => (Set.eq_univ_iff_forall.1 this o)
      rintro o (rfl | rfl)
      · exact ⟨.inr rfl, .inr h₀.symm⟩
      · exact ⟨.inl (R.left_left o₀), .inl (by rw [h₀]; exact R.right_right o₀)⟩
    have hg : Function.Bijective g := by
      refine ⟨fun i j e => ?_, fun o => ?_⟩
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        all_goals first | rfl | simp [g, R.left_ne, Ne.symm (R.left_ne o₀)] at e
      · rcases hall o with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    let φ := Equiv.ofBijective g hg
    have hφ : ∀ i, R.left (φ i) = φ (swap 0 1 i) ∧ R.right (φ i) = φ (swap 0 1 i) := by
      intro i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [φ, g, h₀]
      · simp only [φ, Equiv.ofBijective_apply, g, swap_apply_right]
        exact ⟨R.left_left o₀, by simp [h₀, R.right_right]⟩
    have hring : ((ring twoCycle).mapPorts (φ.prodCongr (Equiv.refl _))).MarkedEquivalent
        (ringMarks p q) (ring R) (ringMarks p q) := by
      refine .of_iso φ (fun _ => 1) (fun f => ?_) fun c => Iff.rfl
      obtain ⟨i, c⟩ := f
      fin_cases c <;>
        simp [Patch.mapPorts, Pairing.mapPorts, ring, twoCycle, (hφ i).1, (hφ i).2]
    have hstar : ((edgeStar twoCycle).mapPorts (φ.prodCongr (Equiv.refl _))).MarkedEquivalent
        (edgeStarMarks p q) (edgeStar R) (edgeStarMarks p q) := by
      refine .of_iso (φ.prodCongr (Equiv.refl _)) (fun _ => 1) (fun f => ?_) fun c => Iff.rfl
      obtain ⟨⟨i, e⟩, c⟩ := f
      fin_cases e <;> fin_cases c <;>
        simp [Patch.mapPorts, Pairing.mapPorts, edgeStar, twoCycle, endLabel, (hφ i).1, (hφ i).2]
    exact hring.symm.trans (((markedEquivalent_twoCycle p q).mapPorts _).trans hstar)
  -- a region
  have := Fintype.ofFinite O
  set v := ringName R with hv
  set w := ringPortName R with hw
  have hnaming := ring_isNaming R hR
  set F := univ.image fun o => univ.image (v o) with hF
  have hregion : IsRegion F w := hnaming.isRegion
  have hP : (ring R).Realises v F w := ⟨hregion, hnaming, fun s => by simp [F]⟩
  let μ : Fin 3 ⊕ Bool × Sym2 O → Prop := Sum.elim ![p, q, False] fun _ => False
  have hends : ∀ o, ({.inl 0, .inl 1} : Finset (Fin 3 ⊕ Bool × Sym2 O)) ⊆ univ.image (v o) :=
    fun o => by
      simp only [insert_subset_iff, singleton_subset_iff, mem_image, mem_univ, true_and]
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hall : F.filter (({.inl 0, .inl 1} : Finset (Fin 3 ⊕ Bool × Sym2 O)) ⊆ ·) = F :=
    filter_true_of_mem fun s hs => by
      obtain ⟨o, -, rfl⟩ := mem_image.1 hs
      exact hends o
  have hstep : RegionEquivalent w μ F (starFacets F {.inl 0, .inl 1} (.inl 2)) := by
    refine RegionEquivalent.starEdge hregion (by simp) ?_ (fun b h => ?_) (fun A hA hne hclosed => ?_)
      (fun f hf h => ?_) (by simp [μ])
    · rw [hall]
      exact univ_nonempty.image _
    · obtain ⟨o, e⟩ := b
      simp only [portTriangle, insert_subset_iff, singleton_subset_iff, mem_image, mem_erase,
        mem_univ, and_true] at h
      obtain ⟨⟨c, hc, h0⟩, ⟨d, hd, h1⟩⟩ := h
      replace h0 := congrArg nameLabel h0
      replace h1 := congrArg nameLabel h1
      rw [hw, ringPortName, nameLabel_ringName, swap_apply_eq_iff] at h0 h1
      fin_cases e
      · exact hc (by simpa [endLabel, nameLabel] using h0)
      · exact hd (by simpa [endLabel, nameLabel] using h1)
    · rw [hall] at hA hclosed ⊢
      have hS : {o | univ.image (v o) ∈ A} = Set.univ := by
        refine R.connected _ ?_ fun o ho => ⟨?_, ?_⟩
        · obtain ⟨s, hs⟩ := hne
          obtain ⟨o, -, rfl⟩ := mem_image.1 (hA hs)
          exact ⟨o, hs⟩
        · refine hclosed _ ho _ (mem_image_of_mem _ (mem_univ _)) (v o 3) (by simp [v, ringName])
            (mem_image_of_mem _ (mem_univ _)) ?_
          rw [hv, ← (ringName_left_right R o 3).1 (by decide)]
          exact mem_image_of_mem _ (mem_univ _)
        · refine hclosed _ ho _ (mem_image_of_mem _ (mem_univ _)) (v o 2) (by simp [v, ringName])
            (mem_image_of_mem _ (mem_univ _)) ?_
          rw [hv, ← (ringName_left_right R o 2).2 (by decide)]
          exact mem_image_of_mem _ (mem_univ _)
      refine hA.antisymm fun s hs => ?_
      obtain ⟨o, -, rfl⟩ := mem_image.1 hs
      exact (Set.eq_univ_iff_forall.1 hS o)
    · obtain ⟨o, -, rfl⟩ := mem_image.1 hf
      obtain ⟨c, -, hc⟩ := mem_image.1 h
      fin_cases c <;> simp [v, ringName] at hc
  have hinj : ∀ x, Function.Injective (edgeStarName R x) := by
    intro x c d e
    have hm : ∀ c, c ≠ endLabel x.2 → ringName R x.1 c ≠ .inl 2 := fun c _ => by
      fin_cases c <;> simp [ringName]
    simp only [edgeStarName] at e
    split_ifs at e with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd e.symm (hm d h2)
    · exact absurd e (hm c h1)
    · simpa [nameLabel_ringName] using congrArg nameLabel e
  have himage : ∀ o e, insert (.inl 2) ((univ.image (v o)).erase (v o (endLabel e))) =
      univ.image (edgeStarName R (o, e)) := by
    intro o e
    rw [← image_erase (hnaming.1.injective o)]
    ext u
    simp only [edgeStarName, mem_insert, mem_image, mem_erase, mem_univ, and_true, true_and]
    constructor
    · rintro (rfl | ⟨c, hc, rfl⟩)
      · exact ⟨endLabel e, if_pos rfl⟩
      · exact ⟨c, if_neg hc⟩
    · rintro ⟨c, rfl⟩
      by_cases hc : c = endLabel e
      · exact .inl (if_pos hc)
      · exact .inr ⟨c, hc, (if_neg hc).symm⟩
  have hfac : ∀ s, s ∈ starFacets F {.inl 0, .inl 1} (.inl 2) ↔
      ∃ x, univ.image (edgeStarName R x) = s := by
    intro s
    rw [starFacets, filter_not, hall, sdiff_self, Finset.bot_eq_empty, empty_union, mem_biUnion]
    simp only [image_insert, image_singleton, mem_insert, mem_singleton, Prod.exists,
      Fin.exists_fin_two, F, mem_image, mem_univ, true_and, ← himage]
    constructor
    · rintro ⟨_, ⟨o, rfl⟩, h | h⟩
      exacts [⟨o, .inl h.symm⟩, ⟨o, .inr h.symm⟩]
    · rintro ⟨o, h | h⟩
      exacts [⟨_, ⟨o, rfl⟩, .inl h.symm⟩, ⟨_, ⟨o, rfl⟩, .inr h.symm⟩]
  have hregion' := (RegionEquivalent.isRegion_iff hstep).1 hregion
  have hinj' : ∀ x y, univ.image (edgeStarName R x) = univ.image (edgeStarName R y) → x = y := by
    rintro ⟨o, e⟩ ⟨o', e'⟩ h
    have key : ∀ d, d ≠ endLabel e → d ≠ endLabel e' ∧ ringName R o d = ringName R o' d := by
      intro d hd
      have hm : ringName R o d ∈ univ.image (edgeStarName R (o', e')) := by
        rw [← h]
        exact mem_image.2 ⟨d, mem_univ _, if_neg hd⟩
      obtain ⟨d', -, he⟩ := mem_image.1 hm
      simp only [edgeStarName] at he
      split_ifs at he with hd'
      · fin_cases d <;> simp [ringName] at he
      have := congrArg nameLabel he
      rw [nameLabel_ringName, nameLabel_ringName] at this
      subst this
      exact ⟨hd', he.symm⟩
    have h23 : ∀ e : Fin 2, (2 : Fin 4) ≠ endLabel e ∧ (3 : Fin 4) ≠ endLabel e := by decide
    obtain rfl := (eq_of_ringName_eq R hR (key 2 (h23 e).1).2 (key 3 (h23 e).2).2).symm
    by_contra hne
    exact (key _ fun he => hne (by rw [Fin.castLE_injective _ he])).1 rfl
  have hQ : (edgeStar R).Realises (edgeStarName R) (starFacets F {.inl 0, .inl 1} (.inl 2)) w := by
    refine ⟨hregion', ⟨hregion'.isNamed hinj hinj' hfac, ?_⟩, hfac⟩
    rintro (⟨⟨o, e⟩, a⟩ | ⟨o, e⟩) c hc
    · fin_cases e <;> fin_cases a <;> fin_cases c <;>
        first
          | exact absurd rfl hc
          | simp [slotName, edgeStar, edgeStarName, endLabel, w, ringPortName, ringName,
              swap_apply_of_ne_of_ne, R.left_left, R.right_right, Sym2.eq_swap]
    · fin_cases e <;> fin_cases c <;>
        first
          | exact absurd rfl hc
          | simp [slotName, edgeStar, edgeStarName, endLabel, w, ringPortName, ringName,
              swap_apply_of_ne_of_ne]
  have hm0 : ringMarks p q = fun c : O × Fin 4 => μ (v c.1 c.2) := by
    funext c
    obtain ⟨o, c⟩ := c
    fin_cases c <;> simp [ringMarks, μ, v, ringName]
  have hm1 : edgeStarMarks p q = fun c : (O × Fin 2) × Fin 4 => μ (edgeStarName R c.1 c.2) := by
    funext c
    obtain ⟨⟨o, e⟩, c⟩ := c
    fin_cases e <;> fin_cases c <;>
      simp [edgeStarMarks, ringMarks, edgeStarName, endLabel, μ, ringName]
  rw [hm0, hm1]
  exact hstep.markedEquivalent hP hQ

end Patch

end TetrahedralGluing
