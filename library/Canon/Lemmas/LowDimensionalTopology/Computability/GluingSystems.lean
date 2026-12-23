/-
The linear systems that match two gluings of pieces with affine families of actions on the ends.
-/
import Canon.Lemmas.LowDimensionalTopology.Computability.ParameterBlocks
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch

/-!
# Systems of gluings

A gluing lists pairs of numbered ends with constant matrices.  A family for a piece is a block of
parameters with a list of its ends, the end that each is sent to, and the affine matrix of the
action there.  For chosen families, one a piece, the systems say that some parameters carry every
gluing to a gluing of the other side.

## Main definitions

* `LowDimensionalTopology.AffineGluing.choiceSystems`, `LowDimensionalTopology.AffineGluing.CarriesGluing`.

## Main results

* `LowDimensionalTopology.AffineGluing.exists_solvable_choiceSystems_iff`.
* `LowDimensionalTopology.AffineGluing.primrec_choiceSystems`.
-/

open Computability Computability.IntegerSystem Finset

namespace LowDimensionalTopology.AffineGluing

/-- A glued pair of ends and the matrix of the gluing. -/
abbrev Glue : Type := (ℕ × ℕ) × Constants

/-- The action of a piece on its ends: an end, its image and the affine matrix. -/
abbrev EndAction : Type := (ℕ × ℕ) × Entries

/-- A family of actions: a block of parameters and the actions on the ends. -/
abbrev Family : Type := Block × List EndAction

/-- The actions of the chosen families, each with the number of its piece. -/
def endTable (fam : List Family) : List (ℕ × EndAction) :=
  (List.range fam.length).flatMap fun v =>
    ((fam.getD v ((0, []), [])).2).map fun a => (v, a)

/-- The chosen action at an end. -/
def actionAt (fam : List Family) (e : ℕ) : Option (ℕ × EndAction) :=
  ((endTable fam).filter fun p => p.2.1.1 == e).head?

/-- The matrix of the gluing of two ends. -/
def gluingAt (E : List Glue) (e : ℕ × ℕ) : Option Constants :=
  ((E.filter fun p => decide (p.1 = e)).head?).map Prod.snd

/-- What has to agree for one glued pair: the other matrix and both actions. -/
def glueData (E : List Glue) (fam : List Family) (d : Glue) :
    Option (Constants × (ℕ × EndAction) × (ℕ × EndAction)) :=
  (actionAt fam d.1.1).bind fun p => (actionAt fam d.1.2).bind fun q =>
    (gluingAt E (p.2.1.2, q.2.1.2)).map fun g => (g, p, q)

/-- The rows of one glued pair. -/
def glueRows (bs : List Block) (g : Constants)
    (r : Constants × (ℕ × EndAction) × (ℕ × EndAction)) : List (List ℤ × ℤ) :=
  gluingRows r.1 (shiftEntries (offset bs r.2.1.1) r.2.1.2.2)
    (shiftEntries (offset bs r.2.2.1) r.2.2.2.2) g

/-- The system of a choice, if all glued pairs go to glued pairs. -/
def choiceSystems (D E : List Glue) (fam : List Family) : List (List (List ℤ × ℤ)) :=
  bif D.all fun d => (glueData E fam d).isSome then
    [blockRows (fam.map Prod.fst) ++ D.flatMap fun d =>
      ((glueData E fam d).map (glueRows (fam.map Prod.fst) d.2)).getD []]
  else []

/-- All choices, one member of each list. -/
def selections {α : Type} (ls : List (List α)) : List (List α) :=
  ls.foldr (fun l acc => l.flatMap fun a => acc.map fun r => a :: r) [[]]

/-- A choice of families and parameters carries the gluing `D` to the gluing `E`. -/
def CarriesGluing (D E : List Glue) (fam : List Family) (xs : ℕ → List ℤ) : Prop :=
  (∀ v < fam.length, ∀ e ∈ (fam.getD v ((0, []), [])).1.2, eval e.1 (xs v) = e.2) ∧
    ∀ d ∈ D, ∃ p q g, actionAt fam d.1.1 = some p ∧ actionAt fam d.1.2 = some q ∧
      gluingAt E (p.2.1.2, q.2.1.2) = some g ∧
        const g * value p.2.2 (xs p.1) = value q.2.2 (xs q.1) * const d.2

/-- No form of an affine matrix is longer than the number of parameters. -/
def FitsIn (w : ℕ) (H : Entries) : Prop :=
  H.1.1.1.length ≤ w ∧ H.1.2.1.length ≤ w ∧ H.2.1.1.length ≤ w ∧ H.2.2.1.length ≤ w

/-- No form of a family is longer than its number of parameters. -/
def IsBounded (F : Family) : Prop :=
  (∀ e ∈ F.1.2, e.1.length ≤ F.1.1) ∧ ∀ a ∈ F.2, FitsIn F.1.1 a.2

/-- An action at an end is one of the family of its piece. -/
theorem mem_of_actionAt {fam : List Family} {e : ℕ} {p : ℕ × EndAction}
    (h : actionAt fam e = some p) :
    p.1 < fam.length ∧ p.2 ∈ (fam.getD p.1 ((0, []), [])).2 ∧ p.2.1.1 = e := by
  obtain ⟨hmem, he⟩ := List.mem_filter.1 (List.mem_of_mem_head? h)
  obtain ⟨v, hv, a, ha, rfl⟩ : ∃ v < fam.length, ∃ a ∈ (fam.getD v ((0, []), [])).2,
      (v, a) = p := by
    simpa [endTable] using hmem
  exact ⟨hv, ha, by simpa using he⟩

/-- The members of the selections are the choices. -/
theorem mem_selections {α : Type} {ls : List (List α)} {r : List α} :
    r ∈ selections ls ↔ List.Forall₂ (· ∈ ·) r ls := by
  induction ls generalizing r with
  | nil => simp [selections]
  | cons l ls ih =>
    simp only [selections, List.foldr_cons, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, r', hr', rfl⟩
      exact List.Forall₂.cons ha (ih.1 hr')
    · intro h
      obtain ⟨a, r', ha, hr', rfl⟩ := List.forall₂_cons_right_iff.1 h
      exact ⟨a, ha, r', ih.2 hr', rfl⟩

/-- Matrices with forms that fit take one value at vectors that such forms do not tell apart. -/
theorem value_congr {w : ℕ} {H : Entries} (hH : FitsIn w H) {x y : List ℤ}
    (h : ∀ a : List ℤ, a.length ≤ w → eval a x = eval a y) : value H x = value H y := by
  simp only [value, formValue, h _ hH.1, h _ hH.2.1, h _ hH.2.2.1, h _ hH.2.2.2]

/-- The system of a choice has a solution exactly when the choice carries the gluing. -/
theorem exists_solvable_choiceSystems_iff {D E : List Glue} {fam : List Family}
    (hfam : ∀ F ∈ fam, IsBounded F) :
    (∃ s ∈ choiceSystems D E fam, IsSolvable s) ↔ ∃ xs, CarriesGluing D E fam xs := by
  have hblk : ∀ v, (fam.map Prod.fst).getD v (0, []) = (fam.getD v ((0, []), [])).1 := fun _ =>
    List.getD_map fam (((0, []), []) : Family) Prod.fst
  have hfamv : ∀ v < fam.length, IsBounded (fam.getD v ((0, []), [])) := fun v hv => by
    rw [List.getD_eq_getElem _ _ hv]
    exact hfam _ (List.getElem_mem hv)
  constructor
  · rintro ⟨s, hs, x, hx⟩
    cases hall : D.all fun d => (glueData E fam d).isSome
    · simp [choiceSystems, hall] at hs
    simp only [choiceSystems, hall, cond_true, List.mem_singleton] at hs
    subst hs
    refine ⟨fun v => x.drop (offset (fam.map Prod.fst) v), fun v hv e he => ?_, fun d hd => ?_⟩
    · refine (solves_blockRows_iff _ x).1 (fun e he => hx e (List.mem_append_left _ he)) v
        (by simpa using hv) e ?_
      rwa [hblk]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall d hd)
      have hrows : ∀ e ∈ glueRows (fam.map Prod.fst) d.2 r, eval e.1 x = e.2 := fun e he =>
        hx e (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, by simpa [hr] using he⟩))
      simp only [glueData, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨p, hp, q, hq, g, hg, rfl⟩ := hr
      refine ⟨p, q, g, hp, hq, hg, ?_⟩
      simpa only [value_shiftEntries] using (solves_gluingRows_iff _ _ _ _ x).1 hrows
  · rintro ⟨xs, hblocks, hglue⟩
    obtain ⟨x, hx⟩ := exists_joined_parameters (fam.map Prod.fst) xs
    have hall : (D.all fun d => (glueData E fam d).isSome) = true := by
      refine List.all_eq_true.2 fun d hd => ?_
      obtain ⟨p, q, g, hp, hq, hg, -⟩ := hglue d hd
      simp [glueData, hp, hq, hg]
    refine ⟨_, by rw [choiceSystems, hall, cond_true]; exact List.mem_singleton_self _, x,
      fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · refine (solves_blockRows_iff _ x).2 (fun v hv e he => ?_) e he
      have hv' : v < fam.length := by simpa using hv
      rw [hblk] at he
      rw [hx v hv e.1 (by rw [hblk]; exact (hfamv v hv').1 e he)]
      exact hblocks v hv' e he
    · obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 he
      obtain ⟨p, q, g, hp, hq, hg, heq⟩ := hglue d hd
      simp only [glueData, hp, hq, hg, Option.bind_some, Option.map_some, Option.getD_some] at he
      refine (solves_gluingRows_iff _ _ _ _ x).2 ?_ e he
      obtain ⟨hpv, hpa, -⟩ := mem_of_actionAt hp
      obtain ⟨hqv, hqa, -⟩ := mem_of_actionAt hq
      rw [value_shiftEntries, value_shiftEntries,
        value_congr ((hfamv _ hpv).2 _ hpa) (fun a ha =>
          hx p.1 (by simpa using hpv) a (by rw [hblk]; exact ha)),
        value_congr ((hfamv _ hqv).2 _ hqa) (fun a ha =>
          hx q.1 (by simpa using hqv) a (by rw [hblk]; exact ha))]
      exact heq

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 1024

/-- A shifted matrix is primitive recursive. -/
theorem primrec_shiftEntries : Primrec₂ shiftEntries :=
  (Primrec.pair
    (Primrec.pair (primrec_shift.comp fst (fst.comp (fst.comp snd)))
      (primrec_shift.comp fst (snd.comp (fst.comp snd))))
    (Primrec.pair (primrec_shift.comp fst (fst.comp (snd.comp snd)))
      (primrec_shift.comp fst (snd.comp (snd.comp snd))))).to₂

/-- The chosen action at an end is primitive recursive. -/
theorem primrec_actionAt : Primrec₂ actionAt := by
  have ht : Primrec endTable := list_flatMap (list_range.comp list_length)
    (list_map (snd.comp ((list_getD (((0, []), []) : Family)).comp fst snd))
      (Primrec.pair (snd.comp fst) Primrec.snd).to₂).to₂
  exact (list_head?.comp (NormalSurfaces.primrec_list_filter (ht.comp fst)
    (Primrec.beq.comp (fst.comp (fst.comp (snd.comp snd))) (snd.comp fst)).to₂)).to₂

/-- The matrix of the gluing of two ends is primitive recursive. -/
theorem primrec_gluingAt : Primrec₂ gluingAt :=
  (option_map (list_head?.comp (NormalSurfaces.primrec_list_filter fst
    (Primrec.eq.comp (fst.comp snd) (snd.comp fst)).decide.to₂)) (snd.comp snd).to₂).to₂

/-- The data of a glued pair are primitive recursive. -/
theorem primrec_glueData :
    Primrec fun p : (List Glue × List Family) × Glue => glueData p.1.1 p.1.2 p.2 := by
  have h₂ : Primrec fun z : (((List Glue × List Family) × Glue) × (ℕ × EndAction)) ×
      (ℕ × EndAction) => (gluingAt z.1.1.1.1 (z.1.2.2.1.2, z.2.2.1.2)).map
        fun g => (g, z.1.2, z.2) :=
    option_map (primrec_gluingAt.comp (fst.comp (fst.comp (fst.comp fst)))
      (Primrec.pair (snd.comp (fst.comp (snd.comp (snd.comp fst))))
        (snd.comp (fst.comp (snd.comp snd)))))
      (Primrec.pair Primrec.snd (Primrec.pair (snd.comp (fst.comp fst)) (snd.comp fst))).to₂
  have h₁ : Primrec fun y : ((List Glue × List Family) × Glue) × (ℕ × EndAction) =>
      (actionAt y.1.1.2 y.1.2.1.2).bind fun q =>
        (gluingAt y.1.1.1 (y.2.2.1.2, q.2.1.2)).map fun g => (g, y.2, q) :=
    option_bind (primrec_actionAt.comp (snd.comp (fst.comp fst))
      (snd.comp (fst.comp (snd.comp fst)))) h₂.to₂
  exact option_bind (primrec_actionAt.comp (snd.comp fst) (fst.comp (fst.comp snd))) h₁.to₂

/-- The rows of one glued pair are primitive recursive. -/
theorem primrec_gluingRows :
    Primrec fun p : (Constants × Entries) × (Entries × Constants) =>
      gluingRows p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hA : Primrec fun p : (Constants × Entries) × (Entries × Constants) => p.1.1 := fst.comp fst
  have hH : Primrec fun p : (Constants × Entries) × (Entries × Constants) => p.1.2 := snd.comp fst
  have hK : Primrec fun p : (Constants × Entries) × (Entries × Constants) => p.2.1 := fst.comp snd
  have hB : Primrec fun p : (Constants × Entries) × (Entries × Constants) => p.2.2 := snd.comp snd
  have four : ∀ {a b c d : (Constants × Entries) × (Entries × Constants) → ℤ × Form},
      Primrec a → Primrec b → Primrec c → Primrec d →
        Primrec fun p => vanishes [a p, b p, c p, d p] := fun ha hb hc hd =>
    primrec_vanishes.comp (list_cons.comp ha (list_cons.comp hb (list_cons.comp hc
      (list_cons.comp hd (Primrec.const [])))))
  have neg : ∀ {a : (Constants × Entries) × (Entries × Constants) → ℤ},
      Primrec a → Primrec fun p => -a p := fun ha => int_neg.comp ha
  have a₁ := fst.comp (fst.comp hA)
  have a₂ := snd.comp (fst.comp hA)
  have a₃ := fst.comp (snd.comp hA)
  have a₄ := snd.comp (snd.comp hA)
  have b₁ := neg (fst.comp (fst.comp hB))
  have b₂ := neg (snd.comp (fst.comp hB))
  have b₃ := neg (fst.comp (snd.comp hB))
  have b₄ := neg (snd.comp (snd.comp hB))
  have h₁ := fst.comp (fst.comp hH)
  have h₂ := snd.comp (fst.comp hH)
  have h₃ := fst.comp (snd.comp hH)
  have h₄ := snd.comp (snd.comp hH)
  have k₁ := fst.comp (fst.comp hK)
  have k₂ := snd.comp (fst.comp hK)
  have k₃ := fst.comp (snd.comp hK)
  have k₄ := snd.comp (snd.comp hK)
  exact list_cons.comp
    (four (a₁.pair h₁) (a₂.pair h₃) (b₁.pair k₁) (b₃.pair k₂))
    (list_cons.comp (four (a₁.pair h₂) (a₂.pair h₄) (b₂.pair k₁) (b₄.pair k₂))
    (list_cons.comp (four (a₃.pair h₁) (a₄.pair h₃) (b₁.pair k₃) (b₃.pair k₄))
    (list_cons.comp (four (a₃.pair h₂) (a₄.pair h₄) (b₂.pair k₃) (b₄.pair k₄))
    (Primrec.const []))))

/-- The systems of a choice are primitive recursive. -/
theorem primrec_choiceSystems :
    Primrec fun p : (List Glue × List Glue) × List Family => choiceSystems p.1.1 p.1.2 p.2 := by
  have hdata : Primrec fun z : ((List Glue × List Glue) × List Family) × Glue =>
      glueData z.1.1.2 z.1.2 z.2 :=
    primrec_glueData.comp (Primrec.pair (Primrec.pair (snd.comp (fst.comp fst)) (snd.comp fst))
      Primrec.snd)
  have hall : Primrec fun p : (List Glue × List Glue) × List Family =>
      p.1.1.all fun d => (glueData p.1.2 p.2 d).isSome :=
    NormalSurfaces.primrec_list_all (fst.comp fst) (option_isSome.comp hdata).to₂
  have hrows : Primrec fun w : (((List Glue × List Glue) × List Family) × Glue) ×
      (Constants × (ℕ × EndAction) × (ℕ × EndAction)) =>
        glueRows (w.1.1.2.map Prod.fst) w.1.2.2 w.2 := by
    have hbs : Primrec fun w : (((List Glue × List Glue) × List Family) × Glue) ×
        (Constants × (ℕ × EndAction) × (ℕ × EndAction)) => w.1.1.2.map Prod.fst :=
      list_map (snd.comp (fst.comp fst)) (fst.comp Primrec.snd).to₂
    refine primrec_gluingRows.comp (Primrec.pair (Primrec.pair (fst.comp snd) ?_)
      (Primrec.pair ?_ (snd.comp (snd.comp fst))))
    · exact primrec_shiftEntries.comp
        (primrec_offset.comp hbs (fst.comp (fst.comp (snd.comp snd))))
        (snd.comp (snd.comp (fst.comp (snd.comp snd))))
    · exact primrec_shiftEntries.comp
        (primrec_offset.comp hbs (fst.comp (snd.comp (snd.comp snd))))
        (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have hsys : Primrec fun p : (List Glue × List Glue) × List Family =>
      blockRows (p.2.map Prod.fst) ++ p.1.1.flatMap fun d =>
        ((glueData p.1.2 p.2 d).map (glueRows (p.2.map Prod.fst) d.2)).getD [] :=
    list_append.comp (primrec_blockRows.comp (list_map Primrec.snd (fst.comp Primrec.snd).to₂))
      (list_flatMap (fst.comp fst)
        (option_getD.comp (option_map hdata hrows.to₂) (Primrec.const [])).to₂)
  exact Primrec.cond hall (list_cons.comp hsys (Primrec.const [])) (Primrec.const [])

end Computability

end LowDimensionalTopology.AffineGluing
