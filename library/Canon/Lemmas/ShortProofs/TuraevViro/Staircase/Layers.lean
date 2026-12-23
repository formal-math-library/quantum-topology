/-
A collapsed staircase cut into the layer of its lowest moved vertex and the rest.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.EndsSum
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Orientation

/-!
# The layers of a collapsed staircase

Let `p` lie in `c` below every vertex outside `c`.  The staircase collapsed over `c` without `p`
is the staircase collapsed over `c`, followed by the one collapsed over all vertices but `p`,
which moves `p` alone, glued along the surface between them.

## Main definitions

* `ShortProofs.TuraevViroExtended.stairSigns`: the signs of the tetrahedra.
* `ShortProofs.TuraevViroExtended.stairEnds`: the two ends.
* `ShortProofs.TuraevViroExtended.layerInl`, `layerInr`: the maps of the two parts.

## Main results

* `ShortProofs.TuraevViroExtended.isPushout_layers`
* `ShortProofs.TuraevViroExtended.stairEnds_stateSum_erase`: the state sums compose.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision

variable {n : ℕ}

/-- One copy comes before another when its vertex does, or it is the bottom one of the same. -/
theorem copy_lt_iff {c : Finset (Fin n)} {u w : Fin (collapseCount c)} :
    u < w ↔ copyBase c u < copyBase c w ∨
      copyBase c u = copyBase c w ∧ copyLevel c u = false ∧ copyLevel c w = true := by
  rw [← (collapseIso c).lt_iff_lt, ← Subtype.coe_lt_coe,
    ← toLex_ofLex (collapseIso c u).1, ← toLex_ofLex (collapseIso c w).1,
    Prod.Lex.toLex_lt_toLex]
  exact or_congr Iff.rfl (and_congr Iff.rfl Bool.lt_iff)

/-- A vertex outside `c` is at the top in its top copy. -/
theorem copyLevel_topCopy_of_notMem {c : Finset (Fin n)} {a : Fin n} (h : a ∉ c) :
    copyLevel c (topCopy c a) = true := by
  rw [copyLevel_topCopy, decide_eq_true h]

/-- The first and last doubled corners are told apart. -/
theorem stairTetrahedron_inj {c : Finset (Fin n)} {t t' : Fin 3 → Fin n} {i i' : Fin 3}
    (ht : StrictMono t) (ht' : StrictMono t') (hi : t i ∉ c) (hi' : t' i' ∉ c)
    (h : stairTetrahedron c t i = stairTetrahedron c t' i') : t = t' ∧ i = i' := by
  classical
  have him : ∀ (t : Fin 3 → Fin n) (i : Fin 3) (a : Fin n),
      (∃ x ∈ Finset.univ.image (stairTetrahedron c t i), copyBase c x = a) ↔ ∃ j, t j = a := by
    intro t i a
    simp only [mem_image_stairTetrahedron]
    constructor
    · rintro ⟨x, ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩, rfl⟩
      exacts [⟨j, (copyBase_bottomCopy _).symm⟩, ⟨j, (copyBase_topCopy _).symm⟩]
    · rintro ⟨j, rfl⟩
      rcases le_total j i with hj | hj
      exacts [⟨_, Or.inl ⟨j, hj, rfl⟩, copyBase_bottomCopy _⟩,
        ⟨_, Or.inr ⟨j, hj, rfl⟩, copyBase_topCopy _⟩]
  have htt : t = t' := by
    have e : Finset.univ.image t = Finset.univ.image t' := by
      ext a
      have h₁ := him t i a
      rw [h] at h₁
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact h₁.symm.trans (him t' i' a)
    have h3 : (Finset.univ.image t).card = 3 := by
      rw [Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
    exact (Finset.orderEmbOfFin_unique h3
      (fun j => Finset.mem_image_of_mem t (Finset.mem_univ j)) ht).trans
      (Finset.orderEmbOfFin_unique h3
        (fun j => e ▸ Finset.mem_image_of_mem t' (Finset.mem_univ j)) ht').symm
  subst htt
  have key : ∀ i i', t i ∉ c → Finset.univ.image (stairTetrahedron c t i) =
      Finset.univ.image (stairTetrahedron c t i') → i ≤ i' := by
    intro i i' hi e
    have hb : bottomCopy c (t i) ∈ Finset.univ.image (stairTetrahedron c t i') :=
      e ▸ mem_image_stairTetrahedron.2 (Or.inl ⟨i, le_rfl, rfl⟩)
    rcases mem_image_stairTetrahedron.1 hb with ⟨j, hj, he⟩ | ⟨j, -, he⟩
    · exact (ht.injective (strictMono_bottomCopy.injective he)).trans_le hj
    · exact absurd ((mem_of_bottomCopy_eq_topCopy he).1 ▸ (mem_of_bottomCopy_eq_topCopy he).2) hi
  exact ⟨rfl, le_antisymm (key i i' hi (by rw [h])) (key i' i hi' (by rw [h]))⟩

variable {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n}

/-- The positive tetrahedra of a staircase over an oriented surface. -/
def stairSigns (c : Finset (Fin n)) (K : PreAbstractSimplicialComplex (Fin n))
    (P : Set (Fin 3 → Fin n)) : Set (Fin 4 → Fin (collapseCount c)) :=
  {σ | ∃ t i, StrictMono t ∧ Finset.univ.image t ∈ K.faces ∧ t i ∉ c ∧
    σ = stairTetrahedron c t i ∧ (t ∈ P ↔ i ≠ 1)}

/-- The sign of a tetrahedron of the staircase. -/
theorem stairTetrahedron_mem_stairSigns_iff {c : Finset (Fin n)} {t : Fin 3 → Fin n} {i : Fin 3}
    (ht : StrictMono t) (htK : Finset.univ.image t ∈ K.faces) (hi : t i ∉ c) :
    stairTetrahedron c t i ∈ stairSigns c K P ↔ (t ∈ P ↔ i ≠ 1) := by
  refine ⟨?_, fun h => ⟨t, i, ht, htK, hi, rfl, h⟩⟩
  rintro ⟨t', i', ht', -, hi', e, h⟩
  obtain ⟨rfl, rfl⟩ := stairTetrahedron_inj ht ht' hi hi' e
  exact h

/-- The corners of an ordered tetrahedron increase. -/
theorem strictMono_toFun {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    (σ : L.OrdTetrahedron) : StrictMono σ.toFun := by
  refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
  fin_cases j
  exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1]

/-- The corners of an ordered tetrahedron are one of the simplices. -/
theorem image_toFun_mem {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    (σ : L.OrdTetrahedron) : Finset.univ.image σ.toFun ∈ L.faces := by
  convert σ.2.2.2.2
  ext x
  simp [Fin.exists_fin_succ, OrdTetrahedron.toFun, eq_comm]

/-- In a relative complex between bottom and top the positive tetrahedra are those of
`stairSigns`. -/
theorem toFun_mem_iff_stairSigns {c : Finset (Fin n)} {S : DiscClosure K P v}
    {Q : Set (Fin 4 → Fin (collapseCount c))}
    (R : RelativeComplex S S (collapsePre c K) Q) (hs : R.source = bottomCopy c)
    (ht : R.target = topCopy c) (σ : (collapsePre c K).OrdTetrahedron) :
    σ.toFun ∈ Q ↔ σ.toFun ∈ stairSigns c K P := by
  obtain ⟨t, i, htm, htK, hi, he⟩ := exists_eq_stairTetrahedron S.card_le_three
    (strictMono_toFun σ) (image_toFun_mem σ)
  rw [he, stairTetrahedron_mem_orientation_iff R rfl hs ht htm htK hi,
    stairTetrahedron_mem_stairSigns_iff htm htK hi]

variable (S : DiscClosure K P v)

/-- The vertices of the discs of a surface lie in `c`. -/
def DiscsIn (c : Finset (Fin n)) : Prop :=
  ∀ j : ι, ∀ d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inr j)), d.1.1 ∈ c ∧ d.1.2 ∈ c

/-- The two ends of a staircase collapsed over a set containing the discs. -/
def stairEnds {c : Finset (Fin n)} (hc : DiscsIn S c) : SurfaceEnds S (collapsePre c K) where
  first := bottomCopy c
  second := topCopy c
  first_strictMono := strictMono_bottomCopy
  second_strictMono := strictMono_topCopy
  image_first_mem _ := image_bottomCopy_mem
  image_second_mem _ := image_topCopy_mem
  disc_sides j := List.map_congr_left fun d hd => Prod.ext (topCopy_of_mem (hc j d hd).1).symm
    (topCopy_of_mem (hc j d hd).2).symm

section Layers

variable (c : Finset (Fin n)) (p : Fin n)

/-- The first part in the union. -/
def layerInl (x : Fin (collapseCount c)) : Fin (collapseCount (c.erase p)) :=
  if copyLevel c x then topCopy (c.erase p) (copyBase c x)
  else bottomCopy (c.erase p) (copyBase c x)

/-- The layer of `p` in the union. -/
def layerInr (x : Fin (collapseCount (Finset.univ.erase p))) :
    Fin (collapseCount (c.erase p)) :=
  if copyBase (Finset.univ.erase p) x = p ∧ copyLevel (Finset.univ.erase p) x = false then
    bottomCopy (c.erase p) p
  else topCopy (c.erase p) (copyBase (Finset.univ.erase p) x)

variable {c p}

/-- The first part keeps the vertex and the level. -/
theorem copy_layerInl (x : Fin (collapseCount c)) :
    copyBase (c.erase p) (layerInl c p x) = copyBase c x ∧
      copyLevel (c.erase p) (layerInl c p x) = copyLevel c x := by
  unfold layerInl
  cases h : copyLevel c x
  · simp [copyBase_bottomCopy, copyLevel_bottomCopy]
  · simp [copyBase_topCopy, copyLevel_topCopy, notMem_of_copyLevel h]

/-- The layer keeps the vertex. -/
theorem copyBase_layerInr (x : Fin (collapseCount (Finset.univ.erase p))) :
    copyBase (c.erase p) (layerInr c p x) = copyBase (Finset.univ.erase p) x := by
  unfold layerInr
  split_ifs with h
  · rw [copyBase_bottomCopy, h.1]
  · rw [copyBase_topCopy]

/-- The first part on the bottom copies. -/
theorem layerInl_bottomCopy (a : Fin n) :
    layerInl c p (bottomCopy c a) = bottomCopy (c.erase p) a := by
  simp [layerInl, copyLevel_bottomCopy, copyBase_bottomCopy]

/-- The first part on the top copies. -/
theorem layerInl_topCopy (a : Fin n) :
    layerInl c p (topCopy c a) =
      if a = p ∧ p ∈ c then bottomCopy (c.erase p) p else topCopy (c.erase p) a := by
  by_cases h : a ∈ c
  · simp only [layerInl, copyLevel_topCopy, h, not_true_eq_false, decide_false,
      Bool.false_eq_true, if_false, copyBase_topCopy]
    by_cases hp : a = p
    · subst hp; rw [if_pos ⟨rfl, h⟩]
    · rw [if_neg fun e => hp e.1, topCopy_of_mem (Finset.mem_erase.2 ⟨hp, h⟩)]
  · simp only [layerInl, copyLevel_topCopy, h, not_false_eq_true, decide_true, if_true,
      copyBase_topCopy]
    rw [if_neg]
    rintro ⟨rfl, h'⟩
    exact h h'

/-- The layer on the bottom copies. -/
theorem layerInr_bottomCopy (a : Fin n) :
    layerInr c p (bottomCopy (Finset.univ.erase p) a) =
      if a = p then bottomCopy (c.erase p) p else topCopy (c.erase p) a := by
  simp [layerInr, copyLevel_bottomCopy, copyBase_bottomCopy]

/-- The layer on the top copies. -/
theorem layerInr_topCopy (a : Fin n) :
    layerInr c p (topCopy (Finset.univ.erase p) a) = topCopy (c.erase p) a := by
  unfold layerInr
  rw [copyBase_topCopy, copyLevel_topCopy, if_neg]
  rintro ⟨rfl, h⟩
  simp at h

/-- The first part keeps the order. -/
theorem strictMono_layerInl : StrictMono (layerInl c p) := fun x y h => by
  rw [copy_lt_iff] at h ⊢
  rwa [(copy_layerInl x).1, (copy_layerInl y).1, (copy_layerInl x).2, (copy_layerInl y).2]

/-- The layer keeps the order. -/
theorem strictMono_layerInr : StrictMono (layerInr c p) := fun x y h => by
  rcases copy_lt_iff.1 h with h | ⟨he, hx, hy⟩
  · exact copy_lt_iff.2 (Or.inl (by rwa [copyBase_layerInr, copyBase_layerInr]))
  · have hp : copyBase (Finset.univ.erase p) y = p := by
      simpa using notMem_of_copyLevel hy
    refine copy_lt_iff.2 (Or.inr ⟨by rw [copyBase_layerInr, copyBase_layerInr, he], ?_, ?_⟩)
    · rw [layerInr, if_pos ⟨he.trans hp, hx⟩, copyLevel_bottomCopy]
    · rw [layerInr, if_neg (by rw [hy]; simp), hp]
      exact copyLevel_topCopy_of_notMem (Finset.notMem_erase p c)

variable (hp : p ∈ c) (hmin : ∀ a ∉ c, p < a) (hK : ∀ a : Fin n, {a} ∈ K.faces)

/-- A copy in the union other than the top one of `p` comes from the first part. -/
theorem exists_layerInl_eq {x : Fin (collapseCount (c.erase p))}
    (hx : x ≠ topCopy (c.erase p) p) : ∃ y, layerInl c p y = x := by
  rcases eq_bottomCopy_or_topCopy x with e | e
  · exact ⟨_, (layerInl_bottomCopy _).trans e.symm⟩
  · refine ⟨topCopy c (copyBase (c.erase p) x), ?_⟩
    rw [layerInl_topCopy, if_neg, ← e]
    rintro ⟨h, -⟩
    rw [h] at e
    exact hx e

include hp hmin hK in
/-- **The staircase is glued from the two parts.** -/
theorem isPushout_layers :
    IsPushout K (collapsePre c K) (collapsePre (Finset.univ.erase p) K)
      (collapsePre (c.erase p) K) (topCopy c) (bottomCopy (Finset.univ.erase p))
      (layerInl c p) (layerInr c p) where
  strictMono_left := strictMono_topCopy
  strictMono_right := strictMono_bottomCopy
  strictMono_inl := strictMono_layerInl
  strictMono_inr := strictMono_layerInr
  image_left_mem _ := image_topCopy_mem
  image_right_mem _ := image_bottomCopy_mem
  comp_eq a := by
    rw [layerInl_topCopy, layerInr_bottomCopy]
    simp [hp]
  singleton_mem_left := singleton_mem_collapsePre hK
  singleton_mem_right := singleton_mem_collapsePre hK
  singleton_mem := singleton_mem_collapsePre hK
  faces_iff s := by
    classical
    constructor
    · intro hs
      by_cases hT : topCopy (c.erase p) p ∈ s
      · have hpe : p ∉ c.erase p := Finset.notMem_erase p c
        have hlow : ∀ x ∈ s, copyLevel (c.erase p) x = false →
            copyBase (c.erase p) x ∈ c.erase p ∨ copyBase (c.erase p) x = p := fun x hx hl => by
          by_contra hc
          rw [not_or] at hc
          have h₁ := hs.2 x hx _ hT hc.1 hl (copyLevel_topCopy_of_notMem hpe)
          rw [copyBase_topCopy] at h₁
          exact (hmin _ fun hm => hc.1 (Finset.mem_erase.2 ⟨hc.2, hm⟩)).not_ge h₁
        refine Or.inr ⟨s.preimage (layerInr c p) strictMono_layerInr.injective.injOn, ⟨?_, ?_⟩, ?_⟩
        · refine (K.isRelLowerSet_faces hs.1).2 (fun a ha => ?_) ?_
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
            exact Finset.mem_image.2 ⟨_, Finset.mem_preimage.1 hy, copyBase_layerInr y⟩
          · refine Finset.Nonempty.image ⟨topCopy _ p, ?_⟩ _
            rw [Finset.mem_preimage, layerInr_topCopy]
            exact hT
        · intro u hu w hw hc₁ hlu hlw
          have h1 : copyBase (Finset.univ.erase p) u = p := by simpa using hc₁
          have h2 : copyBase (Finset.univ.erase p) w = p := by
            simpa using notMem_of_copyLevel hlw
          rw [h1, h2]
        · rw [Finset.image_preimage, Finset.filter_eq_self]
          intro x hx
          rcases eq_bottomCopy_or_topCopy x with e | e
          · have hl : copyLevel (c.erase p) x = false := by rw [e, copyLevel_bottomCopy]
            rcases hlow x hx hl with h | h
            · refine ⟨topCopy _ (copyBase (c.erase p) x), ?_⟩
              rw [layerInr_topCopy, topCopy_of_mem h]
              exact e.symm
            · refine ⟨bottomCopy _ p, ?_⟩
              rw [layerInr_bottomCopy, if_pos rfl]
              conv_rhs => rw [e, h]
          · exact ⟨topCopy _ (copyBase (c.erase p) x), (layerInr_topCopy _).trans e.symm⟩
      · have hsur : ∀ x ∈ s, ∃ y, layerInl c p y = x := fun x hx =>
          exists_layerInl_eq fun e => hT (e ▸ hx)
        refine Or.inl ⟨s.preimage (layerInl c p) strictMono_layerInl.injective.injOn,
          ⟨?_, fun u hu w hw hc hlu hlw => ?_⟩, ?_⟩
        · convert hs.1 using 1
          ext a
          simp only [Finset.mem_image, Finset.mem_preimage]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨_, hy, (copy_layerInl y).1⟩
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨y, rfl⟩ := hsur x hx
            exact ⟨y, hx, (copy_layerInl y).1.symm⟩
        · have := hs.2 _ (Finset.mem_preimage.1 hu) _ (Finset.mem_preimage.1 hw)
            (by rw [(copy_layerInl u).1]; exact fun h => hc (Finset.mem_of_mem_erase h))
            ((copy_layerInl u).2.trans hlu) ((copy_layerInl w).2.trans hlw)
          rwa [(copy_layerInl u).1, (copy_layerInl w).1] at this
        · rw [Finset.image_preimage, Finset.filter_eq_self]
          exact hsur
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨?_, fun u hu w hw hc hlu hlw => ?_⟩
        · rw [Finset.image_image, show copyBase (c.erase p) ∘ layerInl c p = copyBase c from
            funext fun x => (copy_layerInl x).1]
          exact ht.1
        · obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hw
          rw [(copy_layerInl u).1] at hc ⊢
          rw [(copy_layerInl w).1]
          rw [(copy_layerInl u).2] at hlu
          rw [(copy_layerInl w).2] at hlw
          by_cases h : copyBase c u = p
          · exact h ▸ (hmin _ (notMem_of_copyLevel hlw)).le
          · exact ht.2 u hu' w hw' (fun h' => hc (Finset.mem_erase.2 ⟨h, h'⟩)) hlu hlw
      · refine ⟨?_, fun u hu w hw hc hlu hlw => ?_⟩
        · rw [Finset.image_image, show copyBase (c.erase p) ∘ layerInr c p =
            copyBase (Finset.univ.erase p) from funext copyBase_layerInr]
          exact ht.1
        · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hw
          have hcw := notMem_of_copyLevel hlw
          rw [copyBase_layerInr] at hc hcw ⊢
          rw [copyBase_layerInr]
          have h1 : copyBase (Finset.univ.erase p) u = p := by
            by_contra h
            rw [layerInr, if_neg fun e => h e.1, copyLevel_topCopy, decide_eq_true hc] at hlu
            exact Bool.noConfusion hlu
          rw [h1]
          by_cases h : copyBase (Finset.univ.erase p) w = p
          · rw [h]
          · exact (hmin _ fun hm => hcw (Finset.mem_erase.2 ⟨h, hm⟩)).le
  common t ht t' _ he := by
    classical
    refine ⟨t.image (copyBase c), ht.1, ?_⟩
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := t)]
    refine Finset.image_congr fun x hx => ?_
    show topCopy c (copyBase c x) = x
    rcases eq_bottomCopy_or_topCopy x with e | e
    · by_cases hc : copyBase c x ∈ c
      · exact (topCopy_of_mem hc).trans e.symm
      · obtain ⟨y, -, hy⟩ := Finset.mem_image.1
          (he ▸ Finset.mem_image_of_mem (layerInl c p) hx)
        have h1 := (copy_layerInl (p := p) x).1
        have h2 := (copy_layerInl (p := p) x).2
        rw [← hy, copyBase_layerInr] at h1
        rw [← hy, layerInr,
          if_neg fun e' : copyBase _ y = p ∧ copyLevel _ y = false =>
            hc ((h1.symm.trans e'.1) ▸ hp), h1,
          copyLevel_topCopy, decide_eq_true (p := copyBase c x ∉ c.erase p)
            fun hm => hc (Finset.mem_of_mem_erase hm)] at h2
        rw [show copyLevel c x = false by rw [e, copyLevel_bottomCopy]] at h2
        exact Bool.noConfusion h2
    · exact e.symm

include hmin in
/-- A tetrahedron of the first part keeps its place. -/
theorem layerInl_comp_stairTetrahedron {t : Fin 3 → Fin n} (ht : StrictMono t) {i : Fin 3}
    (hi : t i ∉ c) :
    layerInl c p ∘ stairTetrahedron c t i = stairTetrahedron (c.erase p) t i := by
  have htop : ∀ j, i ≤ j → layerInl c p (topCopy c (t j)) = topCopy (c.erase p) (t j) := by
    intro j hj
    rw [layerInl_topCopy, if_neg]
    rintro ⟨h, -⟩
    exact ((hmin _ hi).trans_le (ht.monotone hj)).ne' h
  funext m
  fin_cases i <;> fin_cases m
  exacts [layerInl_bottomCopy _, htop _ (by decide), htop _ (by decide), htop _ (by decide),
    layerInl_bottomCopy _, layerInl_bottomCopy _, htop _ (by decide), htop _ (by decide),
    layerInl_bottomCopy _, layerInl_bottomCopy _, layerInl_bottomCopy _, htop _ (by decide)]

include hmin in
/-- A tetrahedron of the layer keeps its place. -/
theorem layerInr_comp_stairTetrahedron {t : Fin 3 → Fin n} (ht : StrictMono t) {i : Fin 3}
    (hi : t i = p) :
    layerInr c p ∘ stairTetrahedron (Finset.univ.erase p) t i =
      stairTetrahedron (c.erase p) t i := by
  have hbot : ∀ j, j ≤ i → layerInr c p (bottomCopy _ (t j)) = bottomCopy (c.erase p) (t j) := by
    intro j hj
    rw [layerInr_bottomCopy]
    split_ifs with h
    · rw [h]
    · refine topCopy_of_mem (Finset.mem_erase.2 ⟨h, ?_⟩)
      by_contra hc
      exact ((hmin _ hc).trans_le ((ht.monotone hj).trans hi.le)).false
  funext m
  fin_cases i <;> fin_cases m
  exacts [hbot _ le_rfl, layerInr_topCopy _, layerInr_topCopy _, layerInr_topCopy _,
    hbot _ (by decide), hbot _ le_rfl, layerInr_topCopy _, layerInr_topCopy _,
    hbot _ (by decide), hbot _ (by decide), hbot _ le_rfl, layerInr_topCopy _]

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

include hp hmin in
/-- **The state sum of the staircase is that of the layer after that of the rest.** -/
theorem stairEnds_stateSum_erase (hc : DiscsIn S (c.erase p)) (hc' : DiscsIn S c)
    (he : DiscsIn S (Finset.univ.erase p)) :
    (stairEnds S he).stateSum k (stairSigns _ K P) Y r D ∘ₗ
        (stairEnds S hc').stateSum k (stairSigns _ K P) Y r D =
      (stairEnds S hc).stateSum k (stairSigns _ K P) Y r D := by
  refine SurfaceEnds.stateSum_comp (f := layerInl c p) (g := layerInr c p) k Y r D
    (isPushout_layers hp hmin fun a => S.singleton_mem_faces a)
    (fun a => (layerInl_bottomCopy a).symm) (fun a => (layerInr_topCopy a).symm) (fun σ => ?_)
    fun σ => ?_
  · obtain ⟨t, i, htm, htK, hi, hσ⟩ := exists_eq_stairTetrahedron S.card_le_three
      (strictMono_toFun σ) (image_toFun_mem σ)
    rw [hσ, layerInl_comp_stairTetrahedron hmin htm hi,
      stairTetrahedron_mem_stairSigns_iff htm htK fun h => hi (Finset.mem_of_mem_erase h),
      stairTetrahedron_mem_stairSigns_iff htm htK hi]
  · obtain ⟨t, i, htm, htK, hi, hσ⟩ := exists_eq_stairTetrahedron S.card_le_three
      (strictMono_toFun σ) (image_toFun_mem σ)
    have hi' : t i = p := by simpa using hi
    rw [hσ, layerInr_comp_stairTetrahedron hmin htm hi',
      stairTetrahedron_mem_stairSigns_iff htm htK (hi' ▸ Finset.notMem_erase p c),
      stairTetrahedron_mem_stairSigns_iff htm htK hi]

end Layers

end ShortProofs.TuraevViroExtended
