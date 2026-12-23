import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Mathlib.Data.Finset.Sort

/-!
# Restrictions to strata in the factorisation operad

A map to one colour with separate labels restricts to a stratum when it keeps one position and
reaches all labels.  Every map to one colour with separate labels is a family of such restrictions,
one for each position over the output, followed by a map along which labels stay apart.

## Main definitions and results

* `SatakeTheory.IsStratumMap`: restriction of one colour to a stratum.
* `SatakeTheory.IsUnaryMap`: a family of restrictions.
* `SatakeTheory.IsSeparateMap`: a map of tuples of separate labels that stay apart.
* `SatakeTheory.exists_unary_separate`: the factorisation.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace SatakeTheory

variable {X Y Z : FactorisationOperad.{w}}

/-- The tuple has one colour, in which all labels are in different clusters. -/
def IsSeparateAt (Z : FactorisationOperad.{w}) (c : Fin Z.index.card) : Prop :=
  (∀ c', c' = c) ∧ (Z.colour c).cluster = ⊥

/-- A map is a family of restrictions: each position of the target comes from one position, of the
same kind, whose labels reach all its labels. -/
structure IsUnaryMap (f : X ⟶ Y) : Prop where
  /-- One position over each. -/
  existsUnique : ∀ b, ∃! a, f.index a = some b
  /-- All labels are reached. -/
  surjective : ∀ a b h, Function.Surjective (f.label a b h)
  /-- The kind stays. -/
  isHecke_eq : ∀ a b, f.index a = some b → (Y.colour b).isHecke = (X.colour a).isHecke

/-- A map restricts one colour to a stratum: the target has one colour, with separate labels. -/
structure IsStratumMap (f : X ⟶ Y) : Prop extends IsUnaryMap f where
  /-- The target has one colour, with separate labels. -/
  isSeparateAt : ∃ c, IsSeparateAt Y c

/-- Labels are separate in all colours, and stay apart along a map to one colour. -/
structure IsSeparateMap (f : X ⟶ Y) : Prop where
  /-- The target has one colour, with separate labels. -/
  isSeparateAt : ∃ c, IsSeparateAt Y c
  /-- All positions go to it. -/
  index_ne_none : ∀ a, f.index a ≠ none
  /-- Labels of the source are separate. -/
  cluster_eq : ∀ a, (X.colour a).cluster = ⊥
  /-- Labels stay apart. -/
  injective : ∀ a b h, Function.Injective (f.label a b h)

/-- A family of restrictions followed by another. -/
theorem IsUnaryMap.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnaryMap f) (hg : IsUnaryMap g) :
    IsUnaryMap (f ≫ g) where
  existsUnique c := by
    obtain ⟨b, hb, hub⟩ := hg.existsUnique c
    obtain ⟨a, ha, hua⟩ := hf.existsUnique b
    refine ⟨a, FactorisationOperad.comp_eq_some ha hb, fun a' ha' => ?_⟩
    obtain ⟨b', hb', hc'⟩ := FactorisationOperad.exists_of_comp_eq_some ha'
    obtain rfl := hub b' hc'
    exact hua a' hb'
  surjective a c h := by
    obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
    intro k
    obtain ⟨j, rfl⟩ := hg.surjective b c hc k
    obtain ⟨i, rfl⟩ := hf.surjective a b hb j
    exact ⟨i, FactorisationOperad.Hom.comp_label f g hb hc i⟩
  isHecke_eq a c h := by
    obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
    exact (hg.isHecke_eq b c hc).trans (hf.isHecke_eq a b hb)

/-- A family of restrictions followed by a restriction to a stratum. -/
theorem IsUnaryMap.comp_stratum {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnaryMap f)
    (hg : IsStratumMap g) : IsStratumMap (f ≫ g) :=
  { hf.comp hg.toIsUnaryMap with isSeparateAt := hg.isSeparateAt }

/-- A map of labels is a surjective one followed by an injective one. -/
theorem exists_surjective_injective {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    ∃ (l : ℕ) (π : Fin (m + 1) → Fin (l + 1)) (ι : Fin (l + 1) → Fin (n + 1)),
      Function.Surjective π ∧ Function.Injective ι ∧ ∀ i, ι (π i) = φ i := by
  let R := Finset.univ.image φ
  have hR : 0 < R.card := Finset.card_pos.2 ⟨φ 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let e := R.orderIsoOfFin (Nat.succ_pred_eq_of_pos hR).symm
  refine ⟨_, fun i => e.symm ⟨φ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
    fun j => (e j).1, fun j => ?_, fun j j' h => e.injective (Subtype.ext h), fun i => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e j).2
    exact ⟨i, e.symm_apply_eq.2 (Subtype.ext hi)⟩
  · exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The positions over an output are numbered. -/
theorem exists_positions {n m : ℕ} (f : Fin n → Option (Fin m)) (c : Fin m) :
    ∃ (r : ℕ) (e : Fin r → Fin n), Function.Injective e ∧ (∀ b, f (e b) = some c) ∧
      ∀ a, f a = some c → ∃ b, e b = a := by
  let S := Finset.univ.filter fun a => f a = some c
  let e := S.orderIsoOfFin rfl
  refine ⟨S.card, fun b => (e b).1, fun b b' h => e.injective (Subtype.ext h),
    fun b => (Finset.mem_filter.1 (e b).2).2, fun a ha => ?_⟩
  exact ⟨e.symm ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩

open FactorisationOperad in
/-- **A map to one colour with separate labels** is a family of restrictions followed by a map along
which labels stay apart. -/
theorem exists_unary_separate (h : X ⟶ Z) {c : Fin Z.index.card} (hc : IsSeparateAt Z c) :
    ∃ (Y : FactorisationOperad.{w}) (f : X ⟶ Y) (g : Y ⟶ Z),
      f ≫ g = h ∧ IsUnaryMap f ∧ IsSeparateMap g := by
  classical
  obtain ⟨r, e, he, hec, hes⟩ := exists_positions h.index c
  choose l π ι hπ hι hπι using fun b => exists_surjective_injective (h.label (e b) c (hec b))
  let Y : FactorisationOperad.{w} :=
    { index := FinPtd.of r
      colour := fun b => ⟨l b, ⊥, (X.colour (e b)).isHecke⟩ }
  let s : Fin X.index.card → Option (Fin r) :=
    fun a => if ha : ∃ b, e b = a then some ha.choose else none
  have hs : ∀ {a b}, s a = some b → a = e b := fun {a b} h => by
    by_cases ha : ∃ b, e b = a
    · rw [← ha.choose_spec]
      exact congrArg e (Option.some_injective _ ((dif_pos ha).symm.trans h))
    · cases (dif_neg ha).symm.trans h
  have hs' : ∀ b, s (e b) = some b := fun b =>
    have hb : ∃ b', e b' = e b := ⟨b, rfl⟩
    (dif_pos hb).trans (congrArg some (he hb.choose_spec))
  have hcl : ∀ {i j}, (Z.colour c).cluster i j ↔ i = j := fun {i j} => by rw [hc.2]; rfl
  let f : X ⟶ Y :=
    { index := s
      label := fun a b ha i => π b (Fin.cast (by rw [hs ha]) i)
      reflects := fun a b ha i i' hi => by
        obtain rfl := hs ha
        exact h.reflects (e b) c (hec b) i i' (hcl.2 ((hπι b i).symm.trans
          ((congrArg (ι b) hi).trans (hπι b i'))))
      isHecke_eq_false := fun a b ha hk => by
        obtain rfl := hs ha
        exact hk
      exists_eq_label := fun b hk j => by
        obtain ⟨i, hi⟩ := hπ b j
        exact ⟨e b, hs' b, i, hk, hi⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j a a' ha ha' hne =>
        absurd ((hs ha.2.choose).trans (hs ha'.2.choose).symm) hne }
  let gl : ∀ (a : Fin r) (b : Fin Z.index.card), some c = some b → (Y.colour a).Label →
    (Z.colour b).Label := fun a b hb i => Fin.cast (by rw [Option.some_injective _ hb]) (ι a i)
  have hgl : ∀ a b (hb : some c = some b) (hb' : h.index (e a) = some b) i,
      gl a b hb (π a i) = h.label (e a) b hb' i := fun a b hb hb' i => by
    obtain rfl := Option.some_injective _ hb
    exact hπι a i
  have hmeets : ∀ b j a, Meets (X := Y) (Y := Z) (fun _ => some c) gl b j a ↔
      Meets h.index h.label b j (e a) := fun b j a => by
    refine and_congr_right fun _ => ⟨fun ⟨hb, i, hi⟩ => ?_, fun ⟨hb, i, hi⟩ => ?_⟩
    · obtain rfl := Option.some_injective _ hb
      obtain ⟨i, rfl⟩ := hπ a i
      exact ⟨hec a, i, hgl a c rfl (hec a) i ▸ hi⟩
    · have hb' := (hec a).symm.trans hb
      exact ⟨hb', π a i, (hgl a b hb' hb i).symm ▸ hi⟩
  let g : Y ⟶ Z :=
    { index := fun _ => some c
      label := gl
      reflects := fun a b hb i i' hi => by
        obtain rfl := Option.some_injective _ hb
        exact hι a (hcl.1 hi)
      isHecke_eq_false := fun a b hb hk => h.isHecke_eq_false (e a) b ((hec a).trans hb) hk
      exists_eq_label := fun b hk j => by
        obtain ⟨a, ha, i, hka, rfl⟩ := h.exists_eq_label b hk j
        obtain rfl := hc.1 b
        obtain ⟨a, rfl⟩ := hes a ha
        exact ⟨a, rfl, π a i, hka, hgl a b rfl ha i⟩
      before := fun b j a a' => h.before b j (e a) (e a')
      before_congr := fun b j j' hj => by
        funext a a'
        rw [h.before_congr b j j' hj]
      meets_of_before := fun b j a a' ha =>
        ⟨(hmeets b j a).2 (h.meets_of_before b j _ _ ha).1,
          (hmeets b j a').2 (h.meets_of_before b j _ _ ha).2⟩
      acyclic := fun a ha => h.acyclic (e a) (ha.lift e fun _ _ h => h)
      before_trans := fun b j a a' a'' => h.before_trans b j _ _ _
      before_total := fun b j a a' ha ha' hne => h.before_total b j _ _ ((hmeets b j a).1 ha)
        ((hmeets b j a').1 ha') fun h => hne (he h) }
  refine ⟨Y, f, g, ?_, ⟨fun b => ⟨e b, hs' b, fun a ha => hs ha⟩, fun a b ha j => ?_,
    fun a b ha => ?_⟩, ⟨⟨c, hc⟩, fun a => Option.some_ne_none c, fun _ => rfl,
      fun a b hb i i' hi => ?_⟩⟩
  · refine Hom.ext_of (funext fun a => ?_) (fun a b ha ha' i => ?_)
      fun b j a a' => ⟨?_, fun ha => ?_⟩
    · change (s a).bind (fun _ => some c) = h.index a
      rcases ha : s a with _ | b
      · rcases ha' : h.index a with _ | c'
        · rfl
        · obtain rfl := hc.1 c'
          obtain ⟨b, rfl⟩ := hes a ha'
          cases ha.symm.trans (hs' b)
      · rw [hs ha, hec]
        rfl
    · obtain ⟨a', hf, hg⟩ := exists_of_comp_eq_some ha
      refine (Hom.comp_label f g hf hg i).trans ?_
      obtain rfl := hs hf
      exact hgl a' b hg ha' i
    · rintro ⟨-, -, ⟨d, -, i, -, -, -, h⟩ | ⟨d, d', hd, hd', h⟩⟩
      · exact h.elim
      · obtain rfl := hs hd
        obtain rfl := hs hd'
        exact h
    · obtain rfl := hc.1 b
      obtain ⟨⟨hk, hb, i, hi⟩, hk', hb', i', hi'⟩ := h.meets_of_before _ j a a' ha
      obtain ⟨a, rfl⟩ := hes a hb
      obtain ⟨a', rfl⟩ := hes a' hb'
      have key : ∀ a hb i, (Z.colour b).cluster (h.label (e a) b hb i) j →
          (Z.colour b).cluster (gl a b rfl (π a i)) j := fun a hb i hi =>
        (congrArg (fun l => (Z.colour b).cluster l j) (hgl a b rfl hb i)).mpr hi
      exact ⟨(meets_comp_iff f g).2 ⟨hk, a, hs' a, rfl, i, key a hb i hi⟩,
        (meets_comp_iff f g).2 ⟨hk', a', hs' a', rfl, i', key a' hb' i' hi'⟩,
        Or.inr ⟨a, a', hs' a, hs' a', ha⟩⟩
  · obtain rfl := hs ha
    exact hπ b j
  · obtain rfl := hs ha
    rfl
  · obtain rfl := Option.some_injective _ hb
    exact hι a hi

end SatakeTheory
