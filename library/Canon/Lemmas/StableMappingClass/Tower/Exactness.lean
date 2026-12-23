/-
The faces of the stages as interleaved systems of loops.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Sorted
import Canon.Lemmas.StableMappingClass.Assembly.Range
import Canon.Lemmas.StableMappingClass.FreeModel.Acyclicity
import Canon.Lemmas.StableMappingClass.FreeModel.ChainPattern
import Canon.Lemmas.StableMappingClass.FreeModel.Classification

/-!
# The faces of the stages as interleaved systems

The faces of a stage are translates of an end of the standard chain.  A loop system with
independent classes is determined up to the stabiliser of the word by the order of its ends and
the standard chain is interleaved, so the faces are the sorted interleaved systems above the
protected loops, before the fixed end of the chain.  These complexes are acyclic, so the chains of
every stage are exact in the range.

## Main results

* `StableMappingClass.Tower.suffixList_interleaved`: an end of the chain is interleaved.
* `StableMappingClass.Tower.exists_map_standardList_iff`: the faces.
* `StableMappingClass.Tower.isExactInRange`: exactness in the range.
-/

open Surface Surface.Johnson
open StableMappingClass.Boundaries (protectedStabilizer mem_protectedStabilizer)
open StableMappingClass.FreeModel

noncomputable section

namespace StableMappingClass.Tower

variable {g p : ℕ}

attribute [local instance] ribbonLinearOrder

/-- An element comes before another one in the keys. -/
def keyBefore (a b : FreeGroup (Fin g ⊕ Fin g)) : Prop := ribbonKey a < ribbonKey b

/-- The protected loops. -/
def protectedSet (g p : ℕ) : Finset (FreeGroup (Fin g ⊕ Fin g)) :=
  (Finset.univ.filter fun j : Fin g => j.1 < p).image genA

/-- There are `p` protected loops. -/
theorem card_protectedSet (h : p ≤ g) : (protectedSet g p).card = p := by
  rw [protectedSet, Finset.card_image_of_injective]
  · rw [show (Finset.univ.filter fun j : Fin g => j.1 < p) =
      (Finset.univ : Finset (Fin p)).map (Fin.castLEEmb h) from ?_]
    · simp
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
  · intro i j hij
    exact Sum.inl_injective (FreeGroup.of_injective hij)

/-- The end of the standard chain from `m` on. -/
def suffixList (g m : ℕ) : List (FreeGroup (Fin g ⊕ Fin g)) := standardList g (2 * g) (2 * g - m)

/-- Keys are irreflexive, transitive and total. -/
theorem ordersFaces_keyBefore (K : Set (Finset (FreeGroup (Fin g ⊕ Fin g)))) :
    Acyclic.OrdersFaces keyBefore K where
  irrefl _ _ a _ := lt_irrefl (ribbonKey a)
  trans _ _ _ _ _ _ _ _ := lt_trans
  total _ _ _ _ _ _ h := lt_or_gt_of_ne (ribbonKey_injective.ne h)

/-- An automorphism that fixes the word keeps independent systems. -/
theorem isIndependentSystem_image {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hθ : θ ∈ wordStabilizer g) {s : Finset (FreeGroup (Fin g ⊕ Fin g))}
    (hs : IsIndependentSystem s) : IsIndependentSystem (s.image θ) := by
  refine ⟨fun x hx y hy u hl => ?_, ?_⟩
  · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    refine hs.1 x hx' y hy' (θ.symm u) ?_
    have e : θ (θ.symm u * x) = u * θ x := by simp
    have e' : θ (θ.symm u) = u := θ.apply_symm_apply u
    rw [← e, ← map_one θ] at hl
    conv at hl => arg 1; rw [← e']
    simpa only [Chord.Linked, between_map hθ] using hl
  · rw [Finset.coe_image]
    exact LinearIndepOn.image_of_comp (⇑θ) homClass (linearIndependent_homClass_map θ hs.2)

/-- An automorphism that fixes the word and the protected loops keeps interleaved systems. -/
theorem image_mem_interleavedFaces {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hθ : θ ∈ wordStabilizer g) {P s : Finset (FreeGroup (Fin g ⊕ Fin g))}
    (hP : ∀ e ∈ P, θ e = e) (hs : s ∈ interleavedFaces P) : s.image θ ∈ interleavedFaces P := by
  obtain ⟨hsys, habove, hlo, hmono⟩ := hs
  have hne : ∀ x ∈ s ∪ P, x ≠ 1 := fun x hx h =>
    hsys.2.ne_zero (i := x) (by simpa using hx) (by rw [h, homClass_one])
  have hne' : ∀ x ∈ s, x ≠ 1 ∧ x⁻¹ ≠ 1 := fun x hx =>
    ⟨hne x (Finset.mem_union_left _ hx), inv_ne_one.2 (hne x (Finset.mem_union_left _ hx))⟩
  have hkey : ∀ {a b : FreeGroup (Fin g ⊕ Fin g)}, a ≠ 1 → b ≠ 1 →
      (ribbonKey (θ a) < ribbonKey (θ b) ↔ ribbonKey a < ribbonKey b) :=
    fun _ _ => map_lt_map_iff hθ
  have hu : s.image θ ∪ P = (s ∪ P).image θ := by
    rw [Finset.image_union, Finset.image_congr (s := P) (g := id) fun e he => hP e he,
      Finset.image_id]
  refine ⟨hu ▸ isIndependentSystem_image hθ hsys, fun x hx e he => ?_, fun x hx y hy => ?_,
    fun x hx y hy h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have h1 := hne e (Finset.mem_union_right _ he)
    constructor
    · conv_lhs => rw [← hP e he]
      exact (hkey h1 (hne' a ha).1).2 (habove a ha e he).1
    · conv_lhs => rw [← hP e he, ← map_inv]
      exact (hkey (inv_ne_one.2 h1) (hne' a ha).1).2 (habove a ha e he).2
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [← map_inv]
    exact (hkey (hne' a ha).1 (hne' b hb).2).2 (hlo a ha b hb)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [← map_inv, ← map_inv]
    exact (hkey (hne' a ha).2 (hne' b hb).2).2
      (hmono a ha b hb ((hkey (hne' a ha).1 (hne' b hb).1).1 h))

/-- Subsets of interleaved systems are interleaved systems. -/
theorem mem_interleavedFaces_mono {P s t : Finset (FreeGroup (Fin g ⊕ Fin g))} (hts : t ⊆ s)
    (hs : s ∈ interleavedFaces P) : t ∈ interleavedFaces P :=
  ⟨⟨fun x hx y hy => hs.1.1 x (Finset.union_subset_union hts subset_rfl hx) y
      (Finset.union_subset_union hts subset_rfl hy),
    hs.1.2.mono (Finset.coe_subset.2 (Finset.union_subset_union hts subset_rfl))⟩,
    fun x hx => hs.2.1 x (hts hx), fun x hx y hy => hs.2.2.1 x (hts hx) y (hts hy),
    fun x hx y hy => hs.2.2.2 x (hts hx) y (hts hy)⟩

/-- An increasing interleaved list above protected loops gives a loop system, with independent
classes, of the protected loops and the entries. -/
theorem isLoopSystem_elim {P : Finset (FreeGroup (Fin g ⊕ Fin g))}
    {z : List (FreeGroup (Fin g ⊕ Fin g))} (hz : z.Pairwise keyBefore)
    (hs : z.toFinset ∈ interleavedFaces P) :
    IsLoopSystem (Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g))) z.get) ∧
      LinearIndependent ℚ
        (homClass ∘ Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g))) z.get) := by
  obtain ⟨hsys, habove, -, -⟩ := hs
  set x := Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g))) z.get with hx
  have hmem : ∀ i, x i ∈ z.toFinset ∪ P := by
    rintro (e | i)
    · exact Finset.mem_union_right _ e.2
    · exact Finset.mem_union_left _ (List.mem_toFinset.2 (z.get_mem i))
  have hnd : z.Nodup := hz.imp fun {a b} h => (ne_of_lt h) ∘ congrArg ribbonKey
  have hinj : Function.Injective x := Subtype.val_injective.sumElim hnd.injective_get fun e i h =>
    lt_irrefl _ (h ▸ (habove (z.get i) (List.mem_toFinset.2 (z.get_mem i)) e e.2).1)
  have hli : LinearIndependent ℚ (homClass ∘ x) :=
    hsys.2.linearIndependent.comp (fun i => ⟨x i, hmem i⟩)
      fun i j h => hinj (congrArg Subtype.val h)
  refine ⟨⟨fun i h => hli.ne_zero i (by simp [h]), ?_, fun i j h hl => ?_⟩, hli⟩
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp only [germ_true, germ_false, inv_inj] at h
    · rw [hinj h]
    · exact absurd (hmem i) (fun hi => hsys.inv_notMem hi (h ▸ hmem j))
    · exact absurd (hmem j) (fun hj => hsys.inv_notMem hj (h ▸ hmem i))
    · rw [hinj h]
  · refine hsys.1 (x i) (hmem i) (x j) (hmem j) h⁻¹ ?_
    have e : ∀ a b c d u : FreeGroup (Fin g ⊕ Fin g),
        Chord.Linked (u * a) (u * b) (u * c) (u * d) ↔ Chord.Linked a b c d :=
      fun a b c d u => by simp only [Chord.Linked, between_mul_left]
    rw [← e 1 (x i) h (h * x j) h⁻¹] at hl
    simpa using hl

/-- The order of the ends of an increasing interleaved list above protected loops is fixed. -/
theorem germ_lt_iff {P : Finset (FreeGroup (Fin g ⊕ Fin g))}
    {z z' : List (FreeGroup (Fin g ⊕ Fin g))} (hlen : z.length = z'.length)
    (hz : z.Pairwise keyBefore) (hs : z.toFinset ∈ interleavedFaces P)
    (hz' : z'.Pairwise keyBefore) (hs' : z'.toFinset ∈ interleavedFaces P)
    (d e : (↥P ⊕ Fin z.length) × Bool) :
    germ (Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g))) z.get) d <
        germ (Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g))) z.get) e ↔
      germ (Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g)))
          fun i => z'.get (Fin.cast hlen i)) d <
        germ (Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g)))
          fun i => z'.get (Fin.cast hlen i)) e := by
  -- the ends of any such list compare in the same way
  have key : ∀ {w : List (FreeGroup (Fin g ⊕ Fin g))}, w.Pairwise keyBefore →
      w.toFinset ∈ interleavedFaces P →
      ∀ i j : Fin w.length,
        ((w.get i < w.get j ↔ i < j) ∧ ((w.get i)⁻¹ < (w.get j)⁻¹ ↔ i < j) ∧
          w.get i < (w.get j)⁻¹) ∧
        ∀ e ∈ P, (e < w.get i ∧ e < (w.get i)⁻¹) ∧ (e⁻¹ < w.get i ∧ e⁻¹ < (w.get i)⁻¹) := by
    intro w hw hs i j
    have hm : ∀ k, w.get k ∈ w.toFinset := fun k => List.mem_toFinset.2 (w.get_mem k)
    have hup : ∀ {a b : Fin w.length}, a < b → w.get a < w.get b := fun h =>
      lt_iff_ribbonKey.2 (List.pairwise_iff_get.1 hw _ _ h)
    have hup' : ∀ {a b : Fin w.length}, a < b → (w.get a)⁻¹ < (w.get b)⁻¹ := fun h =>
      lt_iff_ribbonKey.2 (hs.2.2.2 _ (hm _) _ (hm _) (lt_iff_ribbonKey.1 (hup h)))
    have hmid : ∀ a b, w.get a < (w.get b)⁻¹ := fun a b =>
      lt_iff_ribbonKey.2 (hs.2.2.1 _ (hm a) _ (hm b))
    refine ⟨⟨⟨fun h => ?_, hup⟩, ⟨fun h => ?_, hup'⟩, hmid i j⟩, fun e he => ?_⟩
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      exacts [hlt, absurd h (lt_irrefl _), absurd h (lt_asymm (hup hgt))]
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      exacts [hlt, absurd h (lt_irrefl _), absurd h (lt_asymm (hup' hgt))]
    · have h₁ : e < w.get i := lt_iff_ribbonKey.2 (hs.2.1 _ (hm i) e he).1
      have h₂ : e⁻¹ < w.get i := lt_iff_ribbonKey.2 (hs.2.1 _ (hm i) e he).2
      exact ⟨⟨h₁, h₁.trans (hmid i i)⟩, h₂, h₂.trans (hmid i i)⟩
  have hno : ∀ {a b c d : FreeGroup (Fin g ⊕ Fin g)}, b < a → d < c → (a < b ↔ c < d) :=
    fun h h' => iff_of_false (lt_asymm h) (lt_asymm h')
  obtain ⟨d, b⟩ := d
  obtain ⟨e, c⟩ := e
  rcases d with d | i <;> rcases e with e | j
  · cases b <;> cases c <;> simp only [germ_true, germ_false, Sum.elim_inl]
  · have h := (key hz hs j j).2 d d.2
    have h' := (key hz' hs' (Fin.cast hlen j) (Fin.cast hlen j)).2 d d.2
    cases b <;> cases c <;> simp only [germ_true, germ_false, Sum.elim_inl, Sum.elim_inr]
    exacts [iff_of_true h.2.2 h'.2.2, iff_of_true h.2.1 h'.2.1, iff_of_true h.1.2 h'.1.2,
      iff_of_true h.1.1 h'.1.1]
  · have h := (key hz hs i i).2 e e.2
    have h' := (key hz' hs' (Fin.cast hlen i) (Fin.cast hlen i)).2 e e.2
    cases b <;> cases c <;> simp only [germ_true, germ_false, Sum.elim_inl, Sum.elim_inr]
    exacts [hno h.2.2 h'.2.2, hno h.1.2 h'.1.2, hno h.2.1 h'.2.1, hno h.1.1 h'.1.1]
  · have h := (key hz hs i j).1
    have h' := (key hz' hs' (Fin.cast hlen i) (Fin.cast hlen j)).1
    cases b <;> cases c <;> simp only [germ_true, germ_false, Sum.elim_inr]
    exacts [h.2.1.trans h'.2.1.symm,
      hno ((key hz hs j i).1.2.2) ((key hz' hs' (Fin.cast hlen j) (Fin.cast hlen i)).1.2.2),
      iff_of_true h.2.2 h'.2.2, h.1.trans h'.1.symm]

/-- Increasing interleaved lists of one length differ by an automorphism fixing the word and the
protected loops. -/
theorem exists_map_eq {P : Finset (FreeGroup (Fin g ⊕ Fin g))}
    {z z' : List (FreeGroup (Fin g ⊕ Fin g))} (hlen : z.length = z'.length)
    (hz : z.Pairwise keyBefore)
    (hs : z.toFinset ∈ interleavedFaces P) (hz' : z'.Pairwise keyBefore)
    (hs' : z'.toFinset ∈ interleavedFaces P) :
    ∃ θ ∈ wordStabilizer g, (∀ e ∈ P, θ e = e) ∧ z.map θ = z' := by
  obtain ⟨hx, hxi⟩ := isLoopSystem_elim hz hs
  obtain ⟨hy, hyi⟩ := isLoopSystem_elim hz' hs'
  have ht : (Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g)))
        fun i => z'.get (Fin.cast hlen i)) =
      Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g))) z'.get ∘
        Sum.map id (Fin.cast hlen) :=
    funext fun i => by rcases i with e | i <;> rfl
  have hinj : Function.Injective (Sum.map (id : ↥P → ↥P) (Fin.cast hlen)) :=
    Function.injective_id.sumMap (Fin.cast_injective hlen)
  obtain ⟨θ, hθ, h⟩ := exists_mem_wordStabilizer_map_eq
    (x := Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g))) z.get)
    (x' := Sum.elim (fun e : ↥P => (e : FreeGroup (Fin g ⊕ Fin g)))
      fun i => z'.get (Fin.cast hlen i)) hx hxi
    ⟨fun i => ht ▸ hy.ne_one _, by
      rw [ht]
      rintro ⟨i, b⟩ ⟨j, c⟩ h
      have h2 := hy.germ_injective (a₁ := (Sum.map id (Fin.cast hlen) i, b))
        (a₂ := (Sum.map id (Fin.cast hlen) j, c)) (by cases b <;> cases c <;> exact h)
      exact Prod.ext (hinj (congrArg Prod.fst h2)) (Prod.ext_iff.1 h2).2,
      fun i j u => ht ▸ hy.not_linked _ _ u⟩
    (ht ▸ (hyi.comp _ hinj)) (germ_lt_iff hlen hz hs hz' hs')
  refine ⟨θ, hθ, fun e he => h (Sum.inl ⟨e, he⟩), List.ext_getElem (by simpa using hlen) ?_⟩
  intro n h₁ h₂
  have h1 : n < z.length := by simpa using h₁
  simpa using h (Sum.inr ⟨n, h1⟩)

/-! ### The faces of the stages -/

/-- The complex whose sorted lists are the faces of a stage. -/
def stageSystems (g p m : ℕ) : Set (Finset (FreeGroup (Fin g ⊕ Fin g))) :=
  {s | s ∪ (suffixList g m).toFinset ∈ interleavedFaces (protectedSet g p) ∧
    ∀ x ∈ s, ∀ y ∈ suffixList g m, keyBefore x y}

/-- A standard tuple followed by the end of the chain is the end of the chain. -/
theorem standardList_append {m k : ℕ} (hk : k ≤ m) (hm : m ≤ 2 * g) :
    standardList g m k ++ suffixList g m = suffixList g (m - k) := by
  refine List.ext_getElem (by simp [standardList, suffixList]; omega) fun i h₁ h₂ => ?_
  simp only [standardList, suffixList, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
  split_ifs with h <;> congr 1 <;> omega

/-- An end of the chain is the tail of a longer one. -/
theorem suffixList_suffix {a b : ℕ} (h : a ≤ b) (hb : b ≤ 2 * g) :
    suffixList g b <:+ suffixList g a :=
  ⟨standardList g b (b - a), by rw [standardList_append (by omega) hb]; congr 1; omega⟩

/-- The standard chain above the protected handles is an interleaved system above the protected
loops, listed in increasing order. -/
theorem suffixList_interleaved (hp : p ≤ g) :
    (suffixList g (2 * p)).Pairwise keyBefore ∧
      (suffixList g (2 * p)).toFinset ∈ interleavedFaces (protectedSet g p) := by
  have hget : ∀ x ∈ suffixList g (2 * p), ∃ i : Fin (2 * g), 2 * p ≤ i.1 ∧ chainLoop g i = x := by
    intro x hx
    simp only [suffixList, standardList, List.mem_ofFn] at hx
    obtain ⟨l, rfl⟩ := hx
    exact ⟨⟨2 * g - (2 * g - 2 * p) + l, by omega⟩, by simp only; omega,
      (chainAt_of_lt _).symm⟩
  have hchain : ∀ i j : Fin (2 * g), ribbonKey (chainLoop g i) < ribbonKey (chainLoop g j)⁻¹ := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact lt_iff_ribbonKey.1 ((chainLoop_pattern h).1.trans (chainLoop_self j).2.1)
    · exact lt_iff_ribbonKey.1 (chainLoop_self i).2.1
    · exact lt_iff_ribbonKey.1 (chainLoop_pattern h).2.1
  have hmem : ∀ x ∈ (suffixList g (2 * p)).toFinset ∪ protectedSet g p,
      x ∈ Set.range (markedFamily g p (2 * p)) := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := hget x (List.mem_toFinset.1 hx)
      exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨Sum.inl ⟨j, (Finset.mem_filter.1 hj).2⟩, rfl⟩
  refine ⟨?_, ⟨fun x hx y hy u hl => ?_, ?_⟩, fun x hx e he => ?_, fun x hx y hy => ?_,
    fun x hx y hy h => ?_⟩
  · refine List.pairwise_ofFn.2 fun i j hij => ?_
    rw [chainAt_of_lt (by omega), chainAt_of_lt (by omega)]
    exact lt_iff_ribbonKey.1 (chainLoop_pattern (Fin.lt_def.2 (by simp only; omega))).1
  · obtain ⟨i, rfl⟩ := hmem x hx
    obtain ⟨j, rfl⟩ := hmem y hy
    refine (isLoopSystem_markedFamily le_rfl).not_linked i j u⁻¹ ?_
    have e : ∀ a b c d : FreeGroup (Fin g ⊕ Fin g),
        Chord.Linked (u⁻¹ * a) (u⁻¹ * b) (u⁻¹ * c) (u⁻¹ * d) ↔ Chord.Linked a b c d :=
      fun a b c d => by simp only [Chord.Linked, between_mul_left]
    rw [← e u (u * _) 1 _] at hl
    simpa using hl
  · refine LinearIndepOn.mono ?_ fun x hx => hmem x (by simpa using hx)
    rw [← Set.image_univ]
    exact LinearIndepOn.image_of_comp _ homClass
      (linearIndepOn_univ_iff.2 (linearIndependent_homClass_markedFamily le_rfl))
  · obtain ⟨i, hi, rfl⟩ := hget x (List.mem_toFinset.1 hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    have hji : 2 * j.1 + 1 < i.1 := by have := (Finset.mem_filter.1 hj).2; omega
    have h₁ := (genA_lt_chainLoop hji).1
    refine ⟨lt_iff_ribbonKey.1 (lt_trans ?_ h₁), lt_iff_ribbonKey.1 h₁⟩
    rw [lt_iff_ribbonKey, (ribbonKey_genA j).1, (ribbonKey_genA j).2]
    exact List.cons_lt_cons_iff.2 (Or.inl (by omega))
  · obtain ⟨i, -, rfl⟩ := hget x (List.mem_toFinset.1 hx)
    obtain ⟨j, -, rfl⟩ := hget y (List.mem_toFinset.1 hy)
    exact hchain i j
  · obtain ⟨i, -, rfl⟩ := hget x (List.mem_toFinset.1 hx)
    obtain ⟨j, -, rfl⟩ := hget y (List.mem_toFinset.1 hy)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact lt_iff_ribbonKey.1 (chainLoop_pattern hij).2.2.1
    · exact absurd h (lt_irrefl _)
    · exact absurd (lt_iff_ribbonKey.2 h) (lt_asymm (chainLoop_pattern hij).1)

/-- The translates of a standard tuple are the sorted lists of the systems. -/
theorem exists_map_standardList_iff {m k : ℕ} (hmg : m ≤ 2 * g) (hk : 2 * p + k ≤ m)
    {l : List (FreeGroup (Fin g ⊕ Fin g))} :
    (∃ θ : suffixStabilizer g p m, (standardList g m k).map (θ • ·) = l) ↔
      l.Pairwise keyBefore ∧ l.length = k ∧ l.toFinset ∈ stageSystems g p m := by
  obtain ⟨hpw, hmem⟩ := suffixList_interleaved (g := g) (p := p) (by omega)
  have hsuf : suffixList g (m - k) <:+ suffixList g (2 * p) :=
    suffixList_suffix (by omega) (by omega)
  have hs₀ : (suffixList g (m - k)).Pairwise keyBefore ∧
      (suffixList g (m - k)).toFinset ∈ interleavedFaces (protectedSet g p) :=
    ⟨hpw.sublist hsuf.sublist, mem_interleavedFaces_mono (fun x hx =>
      List.mem_toFinset.2 (hsuf.subset (List.mem_toFinset.1 hx))) hmem⟩
  have hY : (suffixList g m).Pairwise keyBefore :=
    hs₀.1.sublist (standardList_append (g := g) (k := k) (by omega) hmg ▸
      List.sublist_append_right _ _)
  -- a list is sorted in the complex exactly when with the end of the chain it is interleaved
  have hiff : ∀ w : List (FreeGroup (Fin g ⊕ Fin g)), (w ++ suffixList g m).Pairwise keyBefore ∧
        (w ++ suffixList g m).toFinset ∈ interleavedFaces (protectedSet g p) ↔
      w.Pairwise keyBefore ∧ w.toFinset ∈ stageSystems g p m := by
    intro w
    simp only [List.pairwise_append, List.toFinset_append, stageSystems, Set.mem_ofPred_eq,
      List.mem_toFinset]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, hY, h.2.2⟩, h.2.1⟩⟩
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨hp, hfix⟩ := mem_suffixStabilizer.1 θ.2
    obtain ⟨hw, hA⟩ := mem_protectedStabilizer.1 hp
    have hP : ∀ e ∈ protectedSet g p, θ.1 e = e := fun e he => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
      exact hA j (Finset.mem_filter.1 hj).2
    have hfixY : (suffixList g m).map θ.1 = suffixList g m := by
      conv_rhs => rw [← List.map_id (suffixList g m)]
      refine List.map_congr_left fun y hy => ?_
      simp only [suffixList, standardList, List.mem_ofFn] at hy
      obtain ⟨i, rfl⟩ := hy
      rw [chainAt_of_lt (by omega)]
      exact hfix _ (by simp only; omega)
    have hne : ∀ y ∈ suffixList g (m - k), y ≠ 1 := fun y hy h =>
      hs₀.2.1.2.ne_zero (i := y) (by simp [hy]) (by rw [h, homClass_one])
    have h1 : ((suffixList g (m - k)).map θ.1).Pairwise keyBefore :=
      List.pairwise_map.2 (hs₀.1.imp_of_mem fun ha hb h =>
        (map_lt_map_iff hw).2 h)
    have h2 : ((suffixList g (m - k)).map θ.1).toFinset ∈ interleavedFaces (protectedSet g p) := by
      have h3 := image_mem_interleavedFaces hw hP hs₀.2
      convert h3 using 1
      ext y
      simp
    have hsplit : (standardList g m k).map θ.1 ++ suffixList g m =
        (suffixList g (m - k)).map θ.1 := by
      rw [← standardList_append (g := g) (k := k) (by omega) hmg, List.map_append, hfixY]
    rw [← hsplit] at h1 h2
    obtain ⟨a, b⟩ := (hiff _).1 ⟨h1, h2⟩
    exact ⟨a, by simp [standardList], b⟩
  · rintro ⟨hl, hlen, hls⟩
    obtain ⟨hz, hzs⟩ := (hiff l).2 ⟨hl, hls⟩
    obtain ⟨θ, hθ, hP, hmap⟩ := exists_map_eq
      (z := suffixList g (m - k)) (z' := l ++ suffixList g m)
      (by simp [suffixList, standardList, hlen]; omega) hs₀.1 hs₀.2 hz hzs
    rw [← standardList_append (g := g) (k := k) (by omega) hmg, List.map_append] at hmap
    obtain ⟨h₁, h₂⟩ := List.append_inj hmap (by simp [standardList, hlen])
    have hθs : θ ∈ suffixStabilizer g p m := by
      refine mem_suffixStabilizer.2 ⟨mem_protectedStabilizer.2 ⟨hθ, fun i hi => hP _ ?_⟩,
        fun i hi => ?_⟩
      · exact Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩
      · have hi' : chainLoop g i ∈ suffixList g m := by
          simp only [suffixList, standardList, List.mem_ofFn]
          refine ⟨⟨i.1 - m, by omega⟩, ?_⟩
          rw [chainAt_of_lt (by simp only; omega)]
          exact congrArg _ (Fin.ext (by simp only; omega))
        exact List.map_eq_map_iff.1 (h₂.trans (List.map_id _).symm) _ hi'
    exact ⟨⟨θ, hθs⟩, h₁⟩

/-- **Exactness in the range**: the chains of every tower are exact from the stage `4 q + 8` on. -/
theorem isExactInRange : Assembly.IsExactInRange := by
  intro p q N hN k hk w hw hbd
  simp only [Assembly.exactFrom] at hN
  have hG : stageGenus p N = (2 * p + N + 1) / 2 := rfl
  have hp : IsIndependentSystem (protectedSet (stageGenus p N) p) := by
    simpa using (mem_interleavedFaces_mono (Finset.empty_subset _)
      (suffixList_interleaved (g := stageGenus p N) (p := p) (by omega)).2).1
  have hA := acyclic_interleaved (by omega : 0 < stageGenus p N) hp
  have hA' := fun y => acyclic_interleaved_before (y := y) (by omega : 0 < stageGenus p N) hp
  rw [card_protectedSet (by omega)] at hA hA'
  have hset : ∀ j, j ≤ N → stageFaces p N j =
      {l | l.Pairwise keyBefore ∧ l.length = j ∧
        l.toFinset ∈ stageSystems (stageGenus p N) p (2 * p + N)} := fun j hj => Set.ext fun l =>
    (and_iff_right hj).trans (exists_map_standardList_iff
      (by omega) (by omega))
  have hK : StableMappingClass.Acyclic (stageSystems (stageGenus p N) p (2 * p + N)) (q + 2) := by
    generalize hg : stageGenus p N = g at hG hA hA' ⊢
    rcases Nat.lt_or_ge (2 * p + N) (2 * g) with hlt | hge
    · have he : suffixList g (2 * p + N) = [chainAt g (2 * p + N)] := by
        rw [suffixList, standardList, show 2 * g - (2 * p + N) = 1 by omega, List.ofFn_succ,
          List.ofFn_zero]
        congr 2
        simp only [Fin.val_zero]
        omega
      have hsuf : suffixList g (2 * p + N) <:+ suffixList g (2 * p) :=
        suffixList_suffix (by omega) (by omega)
      refine StableMappingClass.Acyclic.mono ?_ (show q + 2 ≤ (g - p) / 2 by omega)
      convert hA' (chainAt g (2 * p + N))
        (mem_interleavedFaces_mono (fun x hx => ?_)
          (suffixList_interleaved (g := g) (p := p) (by omega)).2) using 1
      · ext s
        simp only [stageSystems, he, Set.mem_ofPred_eq, List.toFinset_cons, List.toFinset_nil,
          List.mem_singleton, forall_eq, keyBefore, insert_empty_eq, Finset.union_singleton]
        exact ⟨fun h => ⟨fun hy => lt_irrefl _ (h.2 _ hy), h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact List.mem_toFinset.2 (hsuf.subset (by simp [he]))
    · refine StableMappingClass.Acyclic.mono ?_ (show q + 2 ≤ (g - p + 1) / 2 by omega)
      convert hA using 1
      have he : suffixList g (2 * p + N) = [] := by
        rw [suffixList, standardList, show 2 * g - (2 * p + N) = 0 by omega, List.ofFn_zero]
      ext s
      simp [stageSystems, he]
  rw [hset _ (by omega)] at hw ⊢
  classical exact Acyclic.exists_sorted hK (ordersFaces_keyBefore _) (by omega) hw hbd

end StableMappingClass.Tower
