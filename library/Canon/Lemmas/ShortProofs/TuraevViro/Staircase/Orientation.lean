/-
The tetrahedra of a collapsed staircase and their orientations.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Collapse
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# The tetrahedra of a collapsed staircase

Over a triangle with increasing corners `t` the staircase has one tetrahedron for each corner
outside `c`: that corner at both levels, those before it at the bottom and those after it at the
top.  In a relative complex between two copies of the surface, carried by the bottom and by the
top, it is positive exactly when the triangle is positive and the corner is the first or the last,
or neither holds.

## Main definitions

* `ShortProofs.TuraevViroExtended.stairTetrahedron`: the tetrahedra.

## Main results

* `ShortProofs.TuraevViroExtended.exists_eq_stairTetrahedron`: there are no others.
* `ShortProofs.TuraevViroExtended.stairTetrahedron_mem_orientation_iff`: the signs.
-/

open PreAbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} (c : Finset (Fin n))

/-- The tetrahedron over the triangle `t` that has the corner `i` at both levels. -/
def stairTetrahedron (t : Fin 3 → Fin n) (i : Fin 3) : Fin 4 → Fin (collapseCount c) :=
  ![![bottomCopy c (t 0), topCopy c (t 0), topCopy c (t 1), topCopy c (t 2)],
    ![bottomCopy c (t 0), bottomCopy c (t 1), topCopy c (t 1), topCopy c (t 2)],
    ![bottomCopy c (t 0), bottomCopy c (t 1), bottomCopy c (t 2), topCopy c (t 2)]] i

variable {c}

/-- A bottom copy comes before a top copy of a later vertex. -/
theorem bottomCopy_lt_topCopy {a b : Fin n} (h : a < b ∨ a = b ∧ b ∉ c) :
    bottomCopy c a < topCopy c b :=
  (collapseIso c).symm.strictMono (Subtype.mk_lt_mk.2 (Prod.Lex.toLex_lt_toLex.2 (by
    rcases h with h | ⟨rfl, h⟩
    exacts [Or.inl h, Or.inr ⟨rfl, by simp [h]⟩])))

/-- The corners of a tetrahedron increase. -/
theorem strictMono_stairTetrahedron {t : Fin 3 → Fin n} (ht : StrictMono t) {i : Fin 3}
    (hi : t i ∉ c) : StrictMono (stairTetrahedron c t i) := by
  have h01 : t 0 < t 1 := ht (by decide)
  have h12 : t 1 < t 2 := ht (by decide)
  have b01 := strictMono_bottomCopy (c := c) h01
  have b12 := strictMono_bottomCopy (c := c) h12
  have T01 := strictMono_topCopy (c := c) h01
  have T12 := strictMono_topCopy (c := c) h12
  refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
  fin_cases i <;> fin_cases j
  exacts [bottomCopy_lt_topCopy (Or.inr ⟨rfl, hi⟩), T01, T12,
    b01, bottomCopy_lt_topCopy (Or.inr ⟨rfl, hi⟩), T12,
    b01, b12, bottomCopy_lt_topCopy (Or.inr ⟨rfl, hi⟩)]

/-- The tetrahedron lies over the triangle and has the bottom copies up to the doubled corner
and the top copies from it on. -/
theorem mem_image_stairTetrahedron {t : Fin 3 → Fin n} {i : Fin 3}
    {x : Fin (collapseCount c)} :
    x ∈ Finset.univ.image (stairTetrahedron c t i) ↔
      (∃ j ≤ i, x = bottomCopy c (t j)) ∨ ∃ j, i ≤ j ∧ x = topCopy c (t j) := by
  fin_cases i <;> simp [stairTetrahedron, Fin.exists_fin_succ, eq_comm, or_assoc]

/-- **The tetrahedron is a simplex of the staircase.** -/
theorem stairTetrahedron_mem {F : Set (Finset (Fin n))} {t : Fin 3 → Fin n} (ht : StrictMono t)
    (htF : Finset.univ.image t ∈ F) (i : Fin 3) :
    Finset.univ.image (stairTetrahedron c t i) ∈ collapseFaces c F := by
  refine ⟨?_, fun u hu w hw hc hlu hlw => ?_⟩
  · suffices h : (Finset.univ.image (stairTetrahedron c t i)).image (copyBase c) =
        Finset.univ.image t by rwa [h]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨j', -, e⟩ | ⟨j', -, e⟩ := mem_image_stairTetrahedron.1
        (Finset.mem_image_of_mem (stairTetrahedron c t i) (Finset.mem_univ j))
      exacts [⟨j', by rw [e, copyBase_bottomCopy]⟩, ⟨j', by rw [e, copyBase_topCopy]⟩]
    · rintro ⟨j, rfl⟩
      rcases le_total j i with h | h
      · obtain ⟨j₀, -, e⟩ := Finset.mem_image.1
          (mem_image_stairTetrahedron.2 (Or.inl ⟨j, h, rfl⟩) :
            bottomCopy c (t j) ∈ Finset.univ.image (stairTetrahedron c t i))
        exact ⟨_, ⟨j₀, e⟩, copyBase_bottomCopy _⟩
      · obtain ⟨j₀, -, e⟩ := Finset.mem_image.1
          (mem_image_stairTetrahedron.2 (Or.inr ⟨j, h, rfl⟩) :
            topCopy c (t j) ∈ Finset.univ.image (stairTetrahedron c t i))
        exact ⟨_, ⟨j₀, e⟩, copyBase_topCopy _⟩
  · rcases mem_image_stairTetrahedron.1 hu with ⟨j, hj, rfl⟩ | ⟨j, -, rfl⟩
    · rcases mem_image_stairTetrahedron.1 hw with ⟨j', -, rfl⟩ | ⟨j', hj', rfl⟩
      · rw [copyLevel_bottomCopy] at hlw
        exact absurd hlw Bool.false_ne_true
      · rw [copyBase_bottomCopy, copyBase_topCopy]
        exact ht.monotone (hj.trans hj')
    · rw [copyBase_topCopy] at hc
      rw [copyLevel_topCopy, decide_eq_true hc] at hlu
      exact absurd hlu Bool.noConfusion

/-- **Every simplex of four corners is one of these tetrahedra.** -/
theorem exists_eq_stairTetrahedron {F : Set (Finset (Fin n))} (hF : ∀ s ∈ F, s.card ≤ 3)
    {σ : Fin 4 → Fin (collapseCount c)} (hσ : StrictMono σ)
    (hσF : Finset.univ.image σ ∈ collapseFaces c F) :
    ∃ t i, StrictMono t ∧ Finset.univ.image t ∈ F ∧ t i ∉ c ∧ σ = stairTetrahedron c t i := by
  classical
  set s := Finset.univ.image σ with hs
  have hs4 : s.card = 4 := by
    rw [hs, Finset.card_image_of_injective _ hσ.injective, Finset.card_univ, Fintype.card_fin]
  have h3 := hF _ hσF.1
  obtain ⟨u, hu, w, hw, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (s.image (copyBase c)).card < s.card by omega)
    (f := copyBase c) fun x hx => Finset.mem_image_of_mem _ hx
  -- the doubled vertex
  obtain ⟨a, ha, hab, haT⟩ : ∃ a, a ∉ c ∧ bottomCopy c a ∈ s ∧ topCopy c a ∈ s := by
    have hl : copyLevel c u ≠ copyLevel c w := fun h => hne (copy_ext he h)
    rcases Bool.eq_false_or_eq_true (copyLevel c u) with h | h
    · rw [h] at hl
      have hw' : copyLevel c w = false := Bool.eq_false_iff.2 fun e => hl e.symm
      refine ⟨copyBase c u, notMem_of_copyLevel h, ?_, ?_⟩
      · rwa [show bottomCopy c (copyBase c u) = w from
          copy_ext (by rw [copyBase_bottomCopy, he]) (by rw [copyLevel_bottomCopy, hw'])]
      · rwa [show topCopy c (copyBase c u) = u from copy_ext (copyBase_topCopy _)
          (by rw [copyLevel_topCopy, h, decide_eq_true (notMem_of_copyLevel h)])]
    · rw [h] at hl
      have hw' : copyLevel c w = true := by
        rcases Bool.eq_false_or_eq_true (copyLevel c w) with e | e
        exacts [e, absurd e.symm hl]
      refine ⟨copyBase c w, notMem_of_copyLevel hw', ?_, ?_⟩
      · rwa [show bottomCopy c (copyBase c w) = u from
          copy_ext (by rw [copyBase_bottomCopy, he]) (by rw [copyLevel_bottomCopy, h])]
      · rwa [show topCopy c (copyBase c w) = w from copy_ext (copyBase_topCopy _)
          (by rw [copyLevel_topCopy, hw', decide_eq_true (notMem_of_copyLevel hw')])]
  -- the simplex is below the doubled vertex at the bottom and above it at the top
  have hsub : s ⊆ ((s.image (copyBase c)).filter (· ≤ a)).image (bottomCopy c) ∪
      ((s.image (copyBase c)).filter (a ≤ ·)).image (topCopy c) := fun x hx => by
    have hxB := Finset.mem_image_of_mem (copyBase c) hx
    rcases eq_bottomCopy_or_topCopy x with e | e
    · rcases le_total (copyBase c x) a with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hxB, h⟩, e.symm⟩)
      · by_cases hxc : copyBase c x ∈ c
        · exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨_, Finset.mem_filter.2 ⟨hxB, h⟩, (topCopy_of_mem hxc).trans e.symm⟩)
        · have := hσF.2 x hx _ haT hxc (by rw [e, copyLevel_bottomCopy])
            (by rw [copyLevel_topCopy, decide_eq_true ha])
          rw [copyBase_topCopy] at this
          exact Finset.mem_union_left _
            (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hxB, this⟩, e.symm⟩)
    · rcases le_total a (copyBase c x) with h | h
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hxB, h⟩, e.symm⟩)
      · by_cases hxc : copyBase c x ∈ c
        · exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨_, Finset.mem_filter.2 ⟨hxB, h⟩, ((topCopy_of_mem hxc).symm.trans e.symm)⟩)
        · have := hσF.2 _ hab x hx (by rwa [copyBase_bottomCopy]) (copyLevel_bottomCopy a)
            (by rw [e, copyLevel_topCopy, decide_eq_true hxc])
          rw [copyBase_bottomCopy] at this
          exact Finset.mem_union_right _
            (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hxB, this⟩, e.symm⟩)
  have haB : a ∈ s.image (copyBase c) :=
    Finset.mem_image.2 ⟨_, hab, copyBase_bottomCopy a⟩
  have hB : (s.image (copyBase c)).card = 3 := by
    have h₁ := Finset.card_le_card hsub
    have h₂ := (Finset.card_union_le _ _).trans'
      h₁ |>.trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have h₃ : ((s.image (copyBase c)).filter (· ≤ a)).card +
        ((s.image (copyBase c)).filter (a ≤ ·)).card ≤ (s.image (copyBase c)).card + 1 := by
      rw [← Finset.card_union_add_card_inter]
      refine Nat.add_le_add (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))) ((Finset.card_le_one).2 fun x hx y hy => ?_)
      simp only [Finset.mem_inter, Finset.mem_filter] at hx hy
      exact (le_antisymm hx.1.2 hx.2.2).trans (le_antisymm hy.2.2 hy.1.2)
    omega
  set t : Fin 3 → Fin n := ⇑((s.image (copyBase c)).orderEmbOfFin hB)
  have htm : StrictMono t := ((s.image (copyBase c)).orderEmbOfFin hB).strictMono
  have him : Finset.univ.image t = s.image (copyBase c) :=
    Finset.image_orderEmbOfFin_univ _ _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (him ▸ haB : a ∈ Finset.univ.image t)
  refine ⟨t, i, htm, him ▸ hσF.1, hi ▸ ha, ?_⟩
  have hmono := strictMono_stairTetrahedron htm (hi ▸ ha : t i ∉ c)
  have hsub' : s ⊆ Finset.univ.image (stairTetrahedron c t i) := fun x hx => by
    rcases Finset.mem_union.1 (hsub hx) with h | h <;>
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h <;>
      rw [Finset.mem_filter, ← him] at hb <;>
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb.1
    · exact mem_image_stairTetrahedron.2 (Or.inl ⟨j, htm.le_iff_le.1 (hi ▸ hb.2), rfl⟩)
    · exact mem_image_stairTetrahedron.2 (Or.inr ⟨j, htm.le_iff_le.1 (hi ▸ hb.2), rfl⟩)
  have heq : s = Finset.univ.image (stairTetrahedron c t i) :=
    Finset.eq_of_subset_of_card_le hsub' (by
      rw [hs4, Finset.card_image_of_injective _ hmono.injective]
      simp)
  exact (Finset.orderEmbOfFin_unique hs4 (fun x => Finset.mem_image_of_mem σ (Finset.mem_univ x))
    hσ).trans (Finset.orderEmbOfFin_unique hs4
      (fun x => heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)) hmono).symm

open TuraevViro

variable {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {S : DiscClosure K P v}
  {L : PreAbstractSimplicialComplex (Fin (collapseCount c))}
  {Q : Set (Fin 4 → Fin (collapseCount c))}

/-- **The signs of the tetrahedra** in a relative complex between the bottom and the top. -/
theorem stairTetrahedron_mem_orientation_iff (R : RelativeComplex S S L Q)
    (hL : L.faces = collapseFaces c K.faces) (hs : R.source = bottomCopy c)
    (ht : R.target = topCopy c) {t : Fin 3 → Fin n} (htm : StrictMono t)
    (htK : Finset.univ.image t ∈ K.faces) {i : Fin 3} (hi : t i ∉ c) :
    stairTetrahedron c t i ∈ Q ↔ (t ∈ P ↔ i ≠ 1) := by
  classical
  have hface : ∀ j, Finset.univ.image (stairTetrahedron c t j) ∈ L.faces := fun j =>
    hL ▸ stairTetrahedron_mem htm htK j
  have h01 : t 0 < t 1 := htm (by decide)
  have h12 : t 1 < t 2 := htm (by decide)
  -- a tetrahedron on the bottom triangle
  have hsource : ∀ w, w ∉ Set.range (bottomCopy c ∘ t) →
      Finset.univ.image ![bottomCopy c (t 0), bottomCopy c (t 1), bottomCopy c (t 2), w] ∈
        L.faces →
      (![bottomCopy c (t 0), bottomCopy c (t 1), bottomCopy c (t 2), w] ∈ Q ↔ t ∈ P) := by
    intro w
    rw [← hs]
    exact R.source_orientation t w htm htK
  have hlast : t 2 ∉ c → (stairTetrahedron c t 2 ∈ Q ↔ t ∈ P) := fun h2 => by
    refine hsource _ ?_ (hface 2)
    rintro ⟨j, hj⟩
    have := (mem_of_bottomCopy_eq_topCopy hj).2
    exact h2 this
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · -- the first corner doubled: a tetrahedron on the top triangle
    have hne : bottomCopy c (t 0) ∉ Set.range (topCopy c ∘ t) := by
      rintro ⟨j, hj⟩
      obtain ⟨he, hc⟩ := mem_of_bottomCopy_eq_topCopy hj.symm
      exact hi (he ▸ hc)
    have heq : stairTetrahedron c t 0 ∘ ⇑(finRotate 4) =
        ![topCopy c (t 0), topCopy c (t 1), topCopy c (t 2), bottomCopy c (t 0)] := by
      funext j
      fin_cases j <;> rfl
    have hinj := (strictMono_stairTetrahedron htm hi).injective
    have hperm := R.isOrientation.comp_perm_mem_iff hinj (hface 0) (finRotate 4)
    rw [heq] at hperm
    have himg : Finset.univ.image
        ![topCopy c (t 0), topCopy c (t 1), topCopy c (t 2), bottomCopy c (t 0)] ∈ L.faces := by
      rw [← heq, ← Finset.image_image, Finset.image_univ_equiv]
      exact hface 0
    have key : ![topCopy c (t 0), topCopy c (t 1), topCopy c (t 2), bottomCopy c (t 0)] ∈ Q ↔
        t ∉ P := by
      have := R.target_orientation t (bottomCopy c (t 0)) htm htK
      rw [ht] at this
      exact this hne himg
    have hsgn : Equiv.Perm.sign (finRotate 4) = -1 := by decide
    rw [hsgn, key] at hperm
    show stairTetrahedron c t 0 ∈ Q ↔ (t ∈ P ↔ (0 : Fin 3) ≠ 1)
    simp only [show ((0 : Fin 3) ≠ 1) = True from eq_true (by decide),
      show ((-1 : ℤˣ) = 1) = False from eq_false (by decide), iff_false, iff_true] at hperm ⊢
    tauto
  · show stairTetrahedron c t 1 ∈ Q ↔ (t ∈ P ↔ (1 : Fin 3) ≠ 1)
    simp only [ne_eq, not_true, iff_false]
    have hinj := (strictMono_stairTetrahedron htm hi).injective
    by_cases h2 : t 2 ∈ c
    · -- the bottom triangle is one of its faces
      have heq : stairTetrahedron c t 1 ∘ ⇑(Equiv.swap (2 : Fin 4) 3) =
          ![bottomCopy c (t 0), bottomCopy c (t 1), bottomCopy c (t 2), topCopy c (t 1)] := by
        funext j
        fin_cases j
        exacts [rfl, rfl, topCopy_of_mem h2, rfl]
      have hswap := R.isOrientation.comp_swap_mem_iff hinj (hface 1)
        (show (2 : Fin 4) ≠ 3 by decide)
      rw [heq] at hswap
      have hne : topCopy c (t 1) ∉ Set.range (bottomCopy c ∘ t) := by
        rintro ⟨j, hj⟩
        obtain ⟨-, hc⟩ := mem_of_bottomCopy_eq_topCopy hj
        exact hi hc
      have himg : Finset.univ.image
          ![bottomCopy c (t 0), bottomCopy c (t 1), bottomCopy c (t 2), topCopy c (t 1)] ∈
            L.faces := by
        rw [← heq, ← Finset.image_image, Finset.image_univ_equiv]
        exact hface 1
      rw [hsource _ hne himg] at hswap
      tauto
    · -- next to the tetrahedron with the last corner doubled
      have hinj2 := (strictMono_stairTetrahedron htm h2).injective
      have himg : ∀ j, Finset.univ.image (stairTetrahedron c t j ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) ∈
          L.faces := fun j => by
        rw [← Finset.image_image, Finset.image_univ_equiv]
        exact hface j
      have hopp := R.isOrientation.2.2.1 (stairTetrahedron c t 1 ∘ Equiv.swap (0 : Fin 4) 2)
        (stairTetrahedron c t 2 ∘ Equiv.swap (0 : Fin 4) 2) (hinj.comp (Equiv.injective _))
        (himg 1) (hinj2.comp (Equiv.injective _)) (himg 2)
        (fun e => hi (mem_of_bottomCopy_eq_topCopy
          (show bottomCopy c (t 2) = topCopy c (t 1) from e.symm)).2)
        fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          all_goals simp [stairTetrahedron, Equiv.swap_apply_def]
      rw [R.isOrientation.comp_swap_mem_iff hinj (hface 1) (show (0 : Fin 4) ≠ 2 by decide),
        R.isOrientation.comp_swap_mem_iff hinj2 (hface 2) (show (0 : Fin 4) ≠ 2 by decide),
        hlast h2] at hopp
      tauto
  · show stairTetrahedron c t 2 ∈ Q ↔ (t ∈ P ↔ (2 : Fin 3) ≠ 1)
    simp only [show ((2 : Fin 3) ≠ 1) = True from eq_true (by decide), iff_true]
    exact hlast hi

end ShortProofs.TuraevViroExtended
