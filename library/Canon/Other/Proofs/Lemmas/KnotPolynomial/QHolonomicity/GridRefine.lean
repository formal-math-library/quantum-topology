import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridFrame
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Turning

/-!
# Loop weights in the cable of a diagram with turnings

Round a crossing the bundles form one block. The crossings of its grid are separated from this
block one by one from above, each time bringing in the two parallels below with the cap weight;
at the end every crossing of the cable is a block of its own.
-/

namespace Canon.QHolonomicity

open LinkDiagram BracketTransfer Loops

variable {D : LinkDiagram} {j : D.Component → ℕ} {R : Type*} [CommRing R] (A : Rˣ)

namespace Loops

variable {Y Z ι : Type*} [DecidableEq Y] [DecidableEq Z]

/-- Loop weights are carried along an injection that respects the edges. -/
theorem IsLoopWeight.map {f : Y → Y} {f' : Z → Z} {s : Finset Y} {blk : Z → ι} {p : Z → ℤ}
    {Ω : Finset Y → R} {Ω' : Finset Z → R} {ρ : Y → Z} (hρ : Function.Injective ρ)
    (h : IsLoopWeight A f s (blk ∘ ρ) (p ∘ ρ) Ω) (hf : ∀ y, f' (ρ y) = ρ (f y))
    (hΩ : ∀ t ⊆ s, Ω' (t.image ρ) = Ω t) :
    IsLoopWeight A f' (s.image ρ) blk p Ω' := by
  classical
  intro g' hg'
  let g : Y → Y := fun y => if h : ∃ z, ρ z = g' (ρ y) then h.choose else y
  have hg : ∀ y ∈ s, ρ (g y) = g' (ρ y) := by
    intro y hy
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (hg'.mem _ (Finset.mem_image_of_mem ρ hy))
    have h : ∃ z, ρ z = g' (ρ y) := ⟨z, hz⟩
    simp only [g, dif_pos h]
    exact h.choose_spec
  have hmem : ∀ y ∈ s, g y ∈ s := by
    intro y hy
    obtain ⟨z, hzs, hz⟩ := Finset.mem_image.1 (hg'.mem _ (Finset.mem_image_of_mem ρ hy))
    rwa [← hρ (hz.trans (hg y hy).symm)]
  have hP : IsPlanarPairing s (blk ∘ ρ) (p ∘ ρ) g := by
    have hm := fun y (hy : y ∈ s) => Finset.mem_image_of_mem ρ hy
    refine ⟨hmem, fun y hy => hρ ?_, fun y hy e => hg'.ne _ (hm y hy) (by rw [← hg y hy, e]),
      fun y hy => by simpa [hg y hy] using hg'.blk_eq _ (hm y hy),
      fun a ha b hb h1 h2 => hρ (hg'.injOn _ (hm a ha) _ (hm b hb) h1 h2), fun a ha b hb h1 => ?_⟩
    · rw [hg _ (hmem y hy), hg y hy, hg'.apply_apply _ (hm y hy)]
    · simpa [hg a ha, hg b hb] using hg'.noncrossing _ (hm a ha) _ (hm b hb) h1
  have hloops : loops f' g' (s.image ρ) = loops f g s := by
    let F : s → {z // z ∈ s.image ρ} := fun y => ⟨ρ y, Finset.mem_image_of_mem ρ y.2⟩
    have hF : Function.Surjective F := fun ⟨z, hz⟩ => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨⟨y, hy⟩, rfl⟩
    have hrel : ∀ a b : s, (f a = b ∨ g a = b) ↔ (f' (F a) = F b ∨ g' (F a) = F b) := fun a b => by
      simp only [F, hf, ← hg _ a.2, hρ.eq_iff]
    refine (card_quotient_eq_of_inverse F (Function.surjInv hF) (Setoid.eqvGen_le ?_)
      (Setoid.eqvGen_le ?_) (fun a => ?_) fun b => ?_).symm
    · exact fun a b h => .rel _ _ ((hrel a b).1 h)
    · intro a b h
      refine .rel _ _ ((hrel _ _).2 ?_)
      simpa [Function.surjInv_eq hF] using h
    · have : Function.surjInv hF (F a) = a := by
        apply Subtype.ext
        exact hρ (congrArg Subtype.val (Function.surjInv_eq hF (F a)))
      rw [this]
    · rw [Function.surjInv_eq hF]
  rw [hloops, h g hP]
  refine Finset.sum_bij (fun t _ => t.image ρ) (fun t ht => ?_) (fun t _ t' _ e => ?_)
    (fun u hu => ?_) fun t ht => ?_
  · exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 ht))
  · exact Finset.image_injective hρ e
  · obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.1 (Finset.mem_powerset.1 hu)
    exact ⟨t, Finset.mem_powerset.2 (by exact_mod_cast ht), rfl⟩
  · rw [hΩ t (Finset.mem_powerset.1 ht), arcProduct, arcProduct,
      Finset.prod_image fun a _ b _ e => hρ e]
    refine congrArg (· * Ω t) (Finset.prod_congr rfl fun y hy => ?_)
    simp [← hg y hy, Finset.mem_image, hρ.eq_iff]

omit [DecidableEq Z] in
/-- An interval of one block may become a block of its own. -/
theorem IsLoopWeight.split_interval {f : Y → Y} {s : Finset Y} {blk : Y → ι}
    {p p' : Y → ℤ} {blk' : Y → ι} {Ω : Finset Y → R} (h : IsLoopWeight A f s blk p Ω) (i' i : ι)
    (hin : ∀ a ∈ s, blk' a = i' → blk a = i)
    (hout : ∀ a ∈ s, blk' a ≠ i' → blk a = blk' a)
    (hint : ∀ a ∈ s, ∀ b ∈ s, blk' a = i' → blk' b ≠ i' → blk' b = i →
      ∀ c ∈ s, blk' c = i' → ¬ (p a < p b ∧ p b < p c))
    (hp : ∀ a ∈ s, ∀ b ∈ s, blk' a = blk' b → (p a < p b ↔ p' a < p' b))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, blk a = blk b → p a = p b → a = b) :
    IsLoopWeight A f s blk' p' Ω := by
  refine h.of_refines A (fun a ha b hb hab => ?_) hp hinj
    fun a ha b hb c hc d hd hac hbd hab hne => ?_
  · by_cases ha' : blk' a = i'
    · rw [hin a ha ha', hin b hb (hab ▸ ha')]
    · rw [hout a ha ha', hout b hb (fun e => ha' (hab.trans e)), hab]
  · rintro ⟨h1, h2, h3⟩
    by_cases ha' : blk' a = i'
    · have hb' : blk' b ≠ i' := fun e => hne (ha'.trans e.symm)
      exact hint a ha b hb ha' hb' (by rw [← hout b hb hb', ← hab, hin a ha ha']) c hc
        (hac ▸ ha') ⟨h1, h2⟩
    · by_cases hb' : blk' b = i'
      · have hc' : blk' c ≠ i' := fun e => ha' (hac.trans e)
        exact hint b hb c hc hb' hc' (by rw [← hac, ← hout a ha ha', hab, hin b hb hb']) d hd
          (hbd ▸ hb') ⟨h2, h3⟩
      · exact hne (by rw [← hout a ha ha', ← hout b hb hb', hab])

end Loops

open Classical in
/-- The points that are seen when the crossings of `U` are not yet separated. -/
noncomputable def visiblePoints (U : Finset (Fin (D.cable j).numCrossings)) :
    Finset (ModelPoint D j) :=
  Finset.univ.filter fun z => ¬ IsHidden U z

theorem mem_visiblePoints {U : Finset (Fin (D.cable j).numCrossings)} {z : ModelPoint D j} :
    z ∈ visiblePoints U ↔ ¬ IsHidden U z := by
  simp [visiblePoints]

/-- The blocks when the crossings of `U` are not yet separated. -/
def frameBlock (U : Finset (Fin (D.cable j).numCrossings)) :
    ModelPoint D j → Fin D.numCrossings ⊕ Fin (D.cable j).numCrossings
  | .inl (q, _) => .inl q.1.1
  | .inr (a, _) => if visitCrossing a ∈ U then .inl a.1.1 else .inr (visitCrossing a)

/-- The places when the crossings of `U` are not yet separated. -/
def framePlace (U : Finset (Fin (D.cable j).numCrossings)) : ModelPoint D j → ℤ
  | .inl x => modelPlace D j (.inl x)
  | .inr (a, o) => if visitCrossing a ∈ U then
      heightPlace (pointParallel (.inr (a, o))) (pointHeight (.inr (a, o)))
    else modelPlace D j (.inr (a, o))

theorem framePlace_of_isHeightPoint {U : Finset (Fin (D.cable j).numCrossings)}
    {z : ModelPoint D j} (h : IsHeightPoint U z) :
    framePlace U z = heightPlace (pointParallel z) (pointHeight z) ∧
      frameBlock U z = .inl (pointParallel z).1.1 := by
  obtain ⟨q, o⟩ | ⟨a, o⟩ := z
  · obtain rfl : o = true := h
    refine ⟨?_, rfl⟩
    simp [framePlace, modelPlace, heightPlace, pointParallel, pointHeight]
  · simp [framePlace, frameBlock, h.2, pointParallel]

theorem modelEdge_inr_false_ne (a b : D.CableVisit j) :
    modelEdge (.inr (a, false)) ≠ (.inr (b, false) : ModelPoint D j) ∧
      ∀ q, modelEdge (.inr (a, false)) ≠ (.inl (q, false) : ModelPoint D j) := by
  simp only [modelEdge]
  split <;> simp

theorem modelEdge_lastPoint (q : Parallel D j) :
    modelEdge (lastPoint q) = (.inl (q.next, false) : ModelPoint D j) := by
  simpa [modelEdge] using
    modelEdge_involutive (.inl (q.next, false) : ModelPoint D j)

theorem lastPoint_ne_port (q r : Parallel D j) :
    lastPoint q ≠ (.inl (r, false) : ModelPoint D j) := by
  simp only [lastPoint]
  split <;> simp

theorem not_isHidden_lastPoint (U : Finset (Fin (D.cable j).numCrossings)) (q : Parallel D j) :
    ¬ IsHidden U (lastPoint q) ∧ ¬ IsHidden U (.inl (q, false) : ModelPoint D j) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, -, h | h⟩
    · simp only [lastPoint] at h
      split at h <;> simp at h
    · have := congrArg modelEdge h
      rw [modelEdge_lastPoint, modelEdge_involutive] at this
      simp at this
  · rintro ⟨a, -, h | h⟩
    · simp at h
    · exact (modelEdge_inr_false_ne a a).2 q h.symm

/-- The weight of an edge inside a grid, read from left to right. -/
def innerWeight (a : D.CableVisit j) (t : Finset (ModelPoint D j)) : R :=
  if isLeftVisit D a.1 then capWeight A (decide (modelEdge (.inr (a, false)) ∈ t))
    (decide ((Sum.inr (a, false) : ModelPoint D j) ∈ t))
  else capWeight A (decide ((Sum.inr (a, false) : ModelPoint D j) ∈ t))
    (decide (modelEdge (.inr (a, false)) ∈ t))

/-- The weight of the edges seen when the crossings of `U` are not yet separated. -/
def frameWeight (e : Fin D.numCrossings × Bool → ℤ)
    (U : Finset (Fin (D.cable j).numCrossings)) (t : Finset (ModelPoint D j)) : R :=
  (∏ q : Parallel D j, capWeight A (decide (lastPoint q ∈ t))
      (decide ((Sum.inl (q.next, false) : ModelPoint D j) ∈ t)) *
        ((turnWeight A (decide (lastPoint q ∈ t)) ^ e q.1 : Rˣ) : R)) *
    ∏ a ∈ Finset.univ.filter (fun a => visitCrossing a ∉ U), innerWeight A a t

theorem not_isHidden_of_notMem {U : Finset (Fin (D.cable j).numCrossings)}
    {a : D.CableVisit j} (ha : visitCrossing a ∉ U) :
    ¬ IsHidden U (.inr (a, false) : ModelPoint D j) ∧
      ¬ IsHidden U (modelEdge (.inr (a, false)) : ModelPoint D j) := by
  constructor
  · rintro ⟨b, hb, h | h⟩
    · obtain rfl : a = b := by simpa using h
      exact ha hb
    · exact (modelEdge_inr_false_ne b a).1 h.symm
  · rintro ⟨b, hb, h | h⟩
    · exact (modelEdge_inr_false_ne a b).1 h
    · obtain rfl : a = b := by simpa using modelEdge_involutive.injective h
      exact ha hb

theorem frameWeight_congr {U : Finset (Fin (D.cable j).numCrossings)}
    (e : Fin D.numCrossings × Bool → ℤ) {t t' : Finset (ModelPoint D j)}
    (h : ∀ z, ¬ IsHidden U z → (z ∈ t ↔ z ∈ t')) :
    (frameWeight A e U t : R) = frameWeight A e U t' := by
  unfold frameWeight
  congr 1
  · refine Finset.prod_congr rfl fun q _ => ?_
    rw [decide_eq_decide.2 (h _ (not_isHidden_lastPoint U q).1),
      decide_eq_decide.2 (h _ (not_isHidden_lastPoint U q.next).2)]
  · refine Finset.prod_congr rfl fun a ha => ?_
    obtain ⟨h1, h2⟩ := not_isHidden_of_notMem (Finset.mem_filter.1 ha).2
    unfold innerWeight
    rw [decide_eq_decide.2 (h _ h1), decide_eq_decide.2 (h _ h2)]

/-- The end of a point in a block of a diagram crossing is a port or a visible height point. -/
theorem port_or_isHeightPoint {U : Finset (Fin (D.cable j).numCrossings)} {z : ModelPoint D j}
    (hz : ¬ IsHidden U z) {c : Fin D.numCrossings} (h : frameBlock U z = .inl c) :
    (∃ q : Parallel D j, z = .inl (q, false) ∧ q.1.1 = c) ∨
      IsHeightPoint U z ∧ (pointParallel z).1.1 = c := by
  obtain ⟨q, o⟩ | ⟨a, o⟩ := z
  · cases o
    · exact .inl ⟨q, rfl, by simpa [frameBlock] using h⟩
    · exact .inr ⟨rfl, by simpa [frameBlock, pointParallel] using h⟩
  · by_cases ha : visitCrossing a ∈ U
    · cases o
      · exact absurd ⟨a, ha, .inl rfl⟩ hz
      · exact .inr ⟨⟨rfl, ha⟩, by simpa [frameBlock, ha, pointParallel] using h⟩
    · simp [frameBlock, ha] at h

theorem crossedCopies_add_strandCopies (v : Fin D.numCrossings × Bool) :
    D.crossedCopies j v + D.strandCopies j v =
      D.strandCopies j (v.1, true) + D.strandCopies j (v.1, false) := by
  obtain ⟨c, o⟩ := v
  cases o <;> simp [crossedCopies, add_comm]

/-- The places are different within each block. -/
theorem framePlace_injective {U : Finset (Fin (D.cable j).numCrossings)} (hU : IsLower U)
    {z w : ModelPoint D j} (hz : ¬ IsHidden U z) (hw : ¬ IsHidden U w)
    (hb : frameBlock U z = frameBlock U w) (hp : framePlace U z = framePlace U w) : z = w := by
  have hport : ∀ (q : Parallel D j) (u : ModelPoint D j), IsHeightPoint U u →
      (pointParallel u).1.1 = q.1.1 → framePlace U (.inl (q, false)) ≠ framePlace U u := by
    intro q u hu hc
    rw [(framePlace_of_isHeightPoint hu).1]
    have h1 := pointHeight_le (z := u)
    have h2 := (pointParallel u).2.isLt
    have h3 := crossedCopies_add_strandCopies (j := j) (pointParallel u).1
    have h4 := crossedCopies_add_strandCopies (j := j) q.1
    rw [hc] at h3
    have h5 := q.2.isLt
    simp only [framePlace, modelPlace, heightPlace, Bool.false_eq_true, if_false]
    split <;> split <;> omega
  rcases hc : frameBlock U z with c | x
  · have hc' : frameBlock U w = .inl c := hb ▸ hc
    rcases port_or_isHeightPoint hz hc with ⟨q, rfl, hq⟩ | ⟨hh, hq⟩ <;>
      rcases port_or_isHeightPoint hw hc' with ⟨r, rfl, hr⟩ | ⟨hh', hr⟩
    · obtain ⟨⟨c₁, o₁⟩, k⟩ := q
      obtain ⟨⟨c₂, o₂⟩, k'⟩ := r
      obtain rfl : c₁ = c₂ := hq.trans hr.symm
      have hk := k.isLt
      have hk' := k'.isLt
      simp only [framePlace, modelPlace, isLeftVisit] at hp
      cases o₁ <;> cases o₂ <;> cases hP : D.isPositive c₁ <;>
        simp [hP, crossedCopies] at hp <;>
        first
          | (obtain rfl := Fin.ext hp; rfl)
          | omega
    · exact absurd hp (hport q w hh' (hr.trans hq.symm))
    · exact absurd hp.symm (hport r z hh (hq.trans hr.symm))
    · rw [(framePlace_of_isHeightPoint hh).1, (framePlace_of_isHeightPoint hh').1] at hp
      exact heightPlace_injective hU hh hh' hz hw (hq.trans hr.symm) hp
  · have hx : ∀ u, frameBlock U u = .inr x → ∃ a o, u = .inr (a, o) ∧ visitCrossing a = x ∧
        framePlace U u = modelPlace D j (.inr (a, o)) := by
      rintro (⟨q, o⟩ | ⟨a, o⟩) hu
      · simp [frameBlock] at hu
      · by_cases ha : visitCrossing a ∈ U
        · simp [frameBlock, ha] at hu
        · exact ⟨a, o, rfl, by simpa [frameBlock, ha] using hu, by simp [framePlace, ha]⟩
    obtain ⟨a, o, rfl, ha, ea⟩ := hx z hc
    obtain ⟨a', o', rfl, ha', ea'⟩ := hx w (hb ▸ hc)
    rw [ea, ea'] at hp
    have e1 := sideVisit_visitCrossing a
    have e2 := sideVisit_visitCrossing a'
    rw [ha] at e1; rw [ha'] at e2
    simp only [modelPlace] at hp
    cases h1 : isLeftVisit D a.1 <;> cases h2 : isLeftVisit D a'.1 <;> cases o <;> cases o' <;>
      simp [h1, h2] at hp <;>
      rw [h1] at e1 <;> rw [h2] at e2 <;> rw [← e1, ← e2]

/-- The sum of the two heights at a crossing of the cable. -/
def crossingGrade (x : Fin (D.cable j).numCrossings) : ℕ :=
  (sideVisit x true).2.2 + (sideVisit x false).2.2

theorem crossingGrade_eq (a : D.CableVisit j) :
    crossingGrade (visitCrossing a) = (a.2.2 : ℕ) +
      if isLeftVisit D a.1 then D.strandCopies j a.1 - 1 - a.2.1 else (a.2.1 : ℕ) := by
  obtain ⟨f1, f2⟩ := sideVisit_facts (visitCrossing a)
  have hs := sideVisit_visitCrossing a
  have hcr : D.crossedCopies j (sideVisit (visitCrossing a) false).1 =
      D.strandCopies j (sideVisit (visitCrossing a) true).1 :=
    crossedCopies_eq_of_ne (by rw [sideVisit_fst_fst, sideVisit_fst_fst])
      (by simp [isLeftVisit_sideVisit])
  cases h : isLeftVisit D a.1 <;> rw [h] at hs <;> simp only [crossingGrade] <;>
    rw [hs] at f1 f2 hcr ⊢ <;> simp <;> omega

theorem exists_minimal_of_ne_univ {U : Finset (Fin (D.cable j).numCrossings)} (hU : IsLower U)
    (h : U ≠ Finset.univ) : ∃ x, x ∉ U ∧ IsLower (insert x U) := by
  have hne : (Finset.univ \ U).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h' => h (Finset.univ_subset_iff.1 h')
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ crossingGrade hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hmin
  refine ⟨x, hx, fun a b ha hv hk hp => ?_⟩
  rcases Finset.mem_insert.1 ha with ha | ha
  · by_contra hb
    simp only [Finset.mem_insert, not_or] at hb
    have h1 := hmin _ hb.2
    rw [← ha, crossingGrade_eq, crossingGrade_eq] at h1
    have h2 := congrArg (D.strandCopies j) hv
    have h3 := congrArg (isLeftVisit D) hv
    cases h4 : isLeftVisit D a.1 <;>
      simp only [h4, h3.trans h4, Bool.false_eq_true, if_false, if_true] at h1 <;> omega
  · exact Finset.mem_insert_of_mem (hU a b ha hv hk hp)

/-- The ends of the edges into the crossing `x`. -/
def newPoints (x : Fin (D.cable j).numCrossings) : Finset (ModelPoint D j) :=
  {modelEdge (.inr (sideVisit x true, false)), .inr (sideVisit x true, false),
    .inr (sideVisit x false, false), modelEdge (.inr (sideVisit x false, false))}

theorem eq_sideVisit_of_visitCrossing {x : Fin (D.cable j).numCrossings} {d : D.CableVisit j}
    (h : visitCrossing d = x) : d = sideVisit x true ∨ d = sideVisit x false := by
  have h' := sideVisit_visitCrossing d
  rw [h] at h'
  cases hs : isLeftVisit D d.1 <;> rw [hs] at h'
  · exact .inr h'.symm
  · exact .inl h'.symm

theorem isHidden_insert_iff {U : Finset (Fin (D.cable j).numCrossings)}
    {x : Fin (D.cable j).numCrossings} {z : ModelPoint D j} :
    IsHidden (insert x U) z ↔ IsHidden U z ∨ z ∈ newPoints x := by
  simp only [newPoints, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨d, hd, hzd⟩
    rcases Finset.mem_insert.1 hd with hd | hd
    · right
      rcases eq_sideVisit_of_visitCrossing hd with rfl | rfl <;> tauto
    · exact .inl ⟨d, hd, hzd⟩
  · have hm : ∀ o, visitCrossing (sideVisit x o) ∈ insert x U := by simp
    rintro (⟨d, hd, hzd⟩ | rfl | rfl | rfl | rfl)
    · exact ⟨d, Finset.mem_insert_of_mem hd, hzd⟩
    exacts [⟨_, hm true, .inr rfl⟩, ⟨_, hm true, .inl rfl⟩, ⟨_, hm false, .inl rfl⟩,
      ⟨_, hm false, .inr rfl⟩]

theorem visiblePoints_eq_insert {U : Finset (Fin (D.cable j).numCrossings)}
    {x : Fin (D.cable j).numCrossings} (hx : x ∉ U) :
    visiblePoints U = insert (modelEdge (.inr (sideVisit x true, false)))
      (insert (.inr (sideVisit x true, false)) (insert (.inr (sideVisit x false, false))
        (insert (modelEdge (.inr (sideVisit x false, false))) (visiblePoints (insert x U))))) := by
  ext z
  simp only [Finset.mem_insert, mem_visiblePoints, isHidden_insert_iff, newPoints,
    Finset.mem_singleton]
  have hn := fun o => not_isHidden_of_notMem (a := sideVisit x o)
    (by rw [visitCrossing_sideVisit]; exact hx)
  constructor
  · intro hz; tauto
  · rintro (rfl | rfl | rfl | rfl | hz)
    exacts [(hn true).2, (hn true).1, (hn false).1, (hn false).2, fun h => hz (.inl h)]

theorem not_isHidden_top {U : Finset (Fin (D.cable j).numCrossings)}
    {x : Fin (D.cable j).numCrossings} (hU : IsLower U) (hx : x ∉ U) {d : D.CableVisit j}
    (hd : visitCrossing d = x) : ¬ IsHidden (insert x U) (.inr (d, true) : ModelPoint D j) := by
  rintro ⟨d', hd', h' | h'⟩
  · simp at h'
  have h'' := congrArg modelEdge h'
  rw [modelEdge_involutive] at h''
  simp only [modelEdge] at h''
  split at h''
  · obtain rfl := (by simpa using h'' : _ = d').symm
    rcases Finset.mem_insert.1 hd' with hd' | hd'
    · have h1 := crossingGrade_eq d
      rw [hd, ← hd', crossingGrade_eq] at h1
      split at h1 <;> simp at h1
    · exact hx (hd ▸ hU _ d hd' rfl rfl (by simp))
  · simp at h''

theorem bottom_facts {U : Finset (Fin (D.cable j).numCrossings)}
    {x : Fin (D.cable j).numCrossings} (hV : IsLower (insert x U)) {d : D.CableVisit j}
    (hd : visitCrossing d = x) :
    IsHeightPoint U (modelEdge (.inr (d, false)) : ModelPoint D j) ∧
      pointParallel (modelEdge (.inr (d, false)) : ModelPoint D j) = ⟨d.1, d.2.1⟩ ∧
      pointHeight (modelEdge (.inr (d, false)) : ModelPoint D j) = d.2.2 := by
  simp only [modelEdge]
  split
  · rename_i h0
    exact ⟨rfl, rfl, h0.symm⟩
  · rename_i h0
    refine ⟨⟨rfl, ?_⟩, rfl, by simp [pointHeight]; omega⟩
    let d' : D.CableVisit j :=
      ⟨d.1, d.2.1, ⟨d.2.2 - 1, lt_of_le_of_lt (Nat.sub_le _ _) d.2.2.isLt⟩⟩
    have h1 : visitCrossing d' ∈ insert x U :=
      hV d d' (hd ▸ Finset.mem_insert_self _ _) rfl rfl (by simp [d']; omega)
    refine (Finset.mem_insert.1 h1).resolve_left fun h2 => ?_
    have h3 := crossingGrade_eq d'
    rw [h2, ← hd, crossingGrade_eq] at h3
    simp only [d'] at h3
    split at h3 <;> omega

theorem frame_insert_eq {U : Finset (Fin (D.cable j).numCrossings)}
    {x : Fin (D.cable j).numCrossings} {z : ModelPoint D j}
    (hz : ∀ o o', z ≠ .inr (sideVisit x o, o')) :
    frameBlock U z = frameBlock (insert x U) z ∧ framePlace U z = framePlace (insert x U) z := by
  obtain w | ⟨d, o⟩ := z
  · exact ⟨rfl, rfl⟩
  · have hne : visitCrossing d ≠ x := fun hd => by
      rcases eq_sideVisit_of_visitCrossing hd with rfl | rfl <;> exact hz _ o rfl
    simp [frameBlock, framePlace, hne]

/-- The place at which the left strand of `x` arrives, just before the right one. -/
def leftArrival (x : Fin (D.cable j).numCrossings) : ℤ :=
  heightPlace ⟨(sideVisit x false).1, (sideVisit x false).2.1⟩ ((sideVisit x false).2.2 + 1)

theorem arrival_places (x : Fin (D.cable j).numCrossings) :
    heightPlace ⟨(sideVisit x true).1, (sideVisit x true).2.1⟩ (sideVisit x true).2.2 =
        leftArrival x ∧
      heightPlace ⟨(sideVisit x false).1, (sideVisit x false).2.1⟩ (sideVisit x false).2.2 =
        leftArrival x + 1 ∧
      heightPlace ⟨(sideVisit x true).1, (sideVisit x true).2.1⟩ ((sideVisit x true).2.2 + 1) =
        leftArrival x + 1 := by
  obtain ⟨f1, f2⟩ := sideVisit_facts x
  simp only [leftArrival, heightPlace, isLeftVisit_sideVisit, Bool.false_eq_true, if_false,
    if_true]
  omega

theorem frameWeight_separate (e : Fin D.numCrossings × Bool → ℤ)
    {U : Finset (Fin (D.cable j).numCrossings)} {x : Fin (D.cable j).numCrossings} (hx : x ∉ U)
    (t : Finset (ModelPoint D j)) :
    frameWeight A e U t =
      capWeight A (decide (modelEdge (.inr (sideVisit x true, false)) ∈ t))
          (decide ((Sum.inr (sideVisit x true, false) : ModelPoint D j) ∈ t)) *
        (capWeight A (decide ((Sum.inr (sideVisit x false, false) : ModelPoint D j) ∈ t))
            (decide (modelEdge (.inr (sideVisit x false, false)) ∈ t)) *
          frameWeight A e (insert x U) t) := by
  have hLR : sideVisit x true ≠ sideVisit x false := fun h => by
    have := isLeftVisit_sideVisit x true
    rw [h, isLeftVisit_sideVisit] at this
    simp at this
  have hfil : Finset.univ.filter (fun d : D.CableVisit j => visitCrossing d ∉ U) =
      insert (sideVisit x true) (insert (sideVisit x false)
        (Finset.univ.filter fun d => visitCrossing d ∉ insert x U)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · intro hd
      by_cases hdx : visitCrossing d = x
      · exact (eq_sideVisit_of_visitCrossing hdx).imp_right .inl
      · exact .inr (.inr ⟨hdx, hd⟩)
    · rintro (rfl | rfl | ⟨-, hd⟩)
      exacts [by rwa [visitCrossing_sideVisit], by rwa [visitCrossing_sideVisit], hd]
  rw [frameWeight, frameWeight, hfil, Finset.prod_insert (by simp [hLR]),
    Finset.prod_insert (by simp)]
  simp only [innerWeight, isLeftVisit_sideVisit, Bool.false_eq_true, if_true, if_false]
  ring

/-- Separating the top crossing `x` keeps loop weights. -/
theorem isLoopWeight_separate (e : Fin D.numCrossings × Bool → ℤ)
    {U : Finset (Fin (D.cable j).numCrossings)} {x : Fin (D.cable j).numCrossings}
    (hU : IsLower U) (hx : x ∉ U) (hV : IsLower (insert x U))
    (h : IsLoopWeight A modelEdge (visiblePoints (insert x U)) (frameBlock (insert x U))
      (framePlace (insert x U)) (frameWeight A e (insert x U))) :
    IsLoopWeight A modelEdge (visiblePoints U) (frameBlock U) (framePlace U)
      (frameWeight A e U) := by
  classical
  have hset := visiblePoints_eq_insert hx
  have hnew := fun z => isHidden_insert_iff (U := U) (x := x) (z := z)
  have hwt := frameWeight_separate A e hx
  obtain ⟨ha1, ha2, ha3⟩ := bottom_facts hV (visitCrossing_sideVisit x true)
  obtain ⟨hb1, hb2, hb3⟩ := bottom_facts hV (visitCrossing_sideVisit x false)
  obtain ⟨r1, r2, r3⟩ := arrival_places x
  set π := leftArrival x with hπ
  set c := (sideVisit x true).1.1 with hc
  have hcR : (sideVisit x false).1.1 = c := by rw [hc, sideVisit_fst_fst, sideVisit_fst_fst]
  set iA : ModelPoint D j := .inr (sideVisit x true, false) with hiA
  set iB : ModelPoint D j := .inr (sideVisit x false, false) with hiB
  set oA : ModelPoint D j := .inr (sideVisit x false, true) with hoA
  set oB : ModelPoint D j := .inr (sideVisit x true, true) with hoB
  set a := modelEdge iA with ha
  set b := modelEdge iB with hb
  have qa : framePlace U a = π := by rw [(framePlace_of_isHeightPoint ha1).1, ha2, ha3, r1]
  have qb : framePlace U b = π + 1 := by rw [(framePlace_of_isHeightPoint hb1).1, hb2, hb3, r2]
  have ca : frameBlock U a = .inl c := by rw [(framePlace_of_isHeightPoint ha1).2, ha2]
  have cb : frameBlock U b = .inl c := by rw [(framePlace_of_isHeightPoint hb1).2, hb2, hcR]
  have hoAh : IsHeightPoint (insert x U) oA := ⟨rfl, by simp⟩
  have hoBh : IsHeightPoint (insert x U) oB := ⟨rfl, by simp⟩
  have hoAv : ¬ IsHidden (insert x U) oA := not_isHidden_top hU hx (visitCrossing_sideVisit x false)
  have hoBv : ¬ IsHidden (insert x U) oB := not_isHidden_top hU hx (visitCrossing_sideVisit x true)
  have pA : framePlace (insert x U) oA = π := (framePlace_of_isHeightPoint hoAh).1.trans rfl
  have pB : framePlace (insert x U) oB = π + 1 := (framePlace_of_isHeightPoint hoBh).1.trans r3
  have bA : frameBlock (insert x U) oA = .inl c := by
    rw [(framePlace_of_isHeightPoint hoAh).2, ← hcR]; rfl
  have bB : frameBlock (insert x U) oB = .inl c := (framePlace_of_isHeightPoint hoBh).2
  -- the frame in which the new crossing is still joined to the block of the grid
  set blkM : ModelPoint D j → Fin D.numCrossings ⊕ Fin (D.cable j).numCrossings := fun z =>
    if z = iA ∨ z = oA ∨ z = oB ∨ z = iB then .inl c else frameBlock U z with hblkM
  set pM : ModelPoint D j → ℤ := fun z =>
    if z = iA then 8 * π - 1 else if z = oA then 8 * π else if z = oB then 8 * π + 8
      else if z = iB then 8 * π + 9
      else 8 * framePlace U z + if z = a then -2 else if z = b then 2 else 0 with hpM
  have haiA : a ≠ iA := (modelEdge_inr_false_ne _ _).1
  have haiB : a ≠ iB := (modelEdge_inr_false_ne _ _).1
  have hbiA : b ≠ iA := (modelEdge_inr_false_ne _ _).1
  have hbiB : b ≠ iB := (modelEdge_inr_false_ne _ _).1
  have hLR : sideVisit x true ≠ sideVisit x false := fun e' => by
    have := isLeftVisit_sideVisit x true
    rw [e', isLeftVisit_sideVisit] at this
    simp at this
  have hiAB : iA ≠ iB := by simp [iA, iB, hLR]
  have hab : a ≠ b := fun e' => hiAB (modelEdge_involutive.injective e')
  have hAA : iA ≠ oA ∧ iA ≠ oB ∧ oA ≠ oB ∧ iB ≠ oA ∧ iB ≠ oB := by
    simp [iA, iB, oA, oB, hLR.symm]
  have hold : ∀ z ∈ visiblePoints (insert x U), z ≠ a ∧ z ≠ iA ∧ z ≠ iB ∧ z ≠ b := by
    intro z hz
    rw [mem_visiblePoints, hnew] at hz
    simp only [newPoints, Finset.mem_insert, Finset.mem_singleton] at hz
    exact ⟨fun h => hz (.inr (.inl h)), fun h => hz (.inr (.inr (.inl h))),
      fun h => hz (.inr (.inr (.inr (.inl h)))), fun h => hz (.inr (.inr (.inr (.inr h))))⟩
  have hmA := mem_visiblePoints.2 hoAv
  have hmB := mem_visiblePoints.2 hoBv
  have haM : a ≠ oA ∧ a ≠ oB ∧ b ≠ oA ∧ b ≠ oB :=
    ⟨fun e' => (hold oA hmA).1 e'.symm, fun e' => (hold oB hmB).1 e'.symm,
      fun e' => (hold oA hmA).2.2.2 e'.symm, fun e' => (hold oB hmB).2.2.2 e'.symm⟩
  have va : pM a = 8 * π - 2 := by simp [pM, haiA, haiB, haM, qa]; ring
  have vb : pM b = 8 * π + 10 := by simp [pM, hbiA, hbiB, haM, qb, hab.symm]; ring
  have vA : pM iA = 8 * π - 1 := by simp [pM]
  have vB : pM iB = 8 * π + 9 := by simp [pM, hAA, hiAB.symm]
  have ma : blkM a = .inl c := by simp [blkM, ca]
  have mb : blkM b = .inl c := by simp [blkM, cb]
  have mA : blkM iA = .inl c := by simp [blkM]
  have mB : blkM iB = .inl c := by simp [blkM]
  have hMold : ∀ z ∈ visiblePoints (insert x U),
      blkM z = frameBlock (insert x U) z ∧ pM z = 8 * framePlace (insert x U) z := by
    intro z hz
    obtain ⟨n1, n2, n3, n4⟩ := hold z hz
    by_cases h1 : z = oA
    · subst h1; simp [blkM, pM, bA, pA, hAA.1.symm]
    by_cases h2 : z = oB
    · subst h2; simp [blkM, pM, bB, pB, hAA.2.1.symm, hAA.2.2.1.symm]; ring
    obtain ⟨e1, e2⟩ := frame_insert_eq (U := U) (x := x) (z := z)
      (by rintro (_ | _) (_ | _) <;> assumption)
    simp [blkM, pM, n1, n2, n3, n4, h1, h2, e1, e2]
  -- the places in the block of the grid leave room between the tops
  have hgap : ∀ z ∈ visiblePoints (insert x U), blkM z = .inl c →
      pM z = 8 * π ∨ pM z = 8 * π + 8 ∨ pM z ≤ 8 * π - 8 ∨ 8 * π + 16 ≤ pM z := by
    intro z hz hzc
    rw [(hMold z hz).2]
    omega
  have h0 : IsLoopWeight A modelEdge (visiblePoints (insert x U)) blkM pM
      (frameWeight A e (insert x U)) := by
    refine h.of_refines A (fun z hz w hw hzw => ?_) (fun z hz w hw _ => ?_)
      (fun z hz w hw hzw hp => framePlace_injective hV (mem_visiblePoints.1 hz)
        (mem_visiblePoints.1 hw) hzw hp)
      fun z hz w hw u hu v hv _ _ hzw hne => absurd ?_ hne
    · rwa [(hMold z hz).1, (hMold w hw).1] at hzw
    · rw [(hMold z hz).2, (hMold w hw).2]; omega
    · rw [(hMold z hz).1, (hMold w hw).1]; exact hzw
  have hiBn : iB ∉ visiblePoints (insert x U) := fun h' => (hold _ h').2.2.1 rfl
  have hbn : b ∉ visiblePoints (insert x U) := fun h' => (hold _ h').2.2.2 rfl
  set w1 : Finset (ModelPoint D j) → R := fun t => capWeight A (decide (iB ∈ t)) (decide (b ∈ t)) *
    frameWeight A e (insert x U) ((t.erase iB).erase b) with hw1
  have h1 : IsLoopWeight A modelEdge (insert iB (insert b (visiblePoints (insert x U)))) blkM pM
      w1 := by
    refine h0.insert_pair A modelEdge_involutive hiBn hbn hbiB.symm rfl (mB.trans mb.symm)
      (by omega) (fun z hz hzc => ?_) fun t _ => rfl
    have := hgap z hz (hzc.trans mB)
    omega
  have h2 : IsLoopWeight A modelEdge
      (insert a (insert iA (insert iB (insert b (visiblePoints (insert x U)))))) blkM pM
      (frameWeight A e U) := by
    refine h1.insert_pair A modelEdge_involutive (x := a) (y := iA) ?_ ?_ haiA
      (modelEdge_involutive iA) (ma.trans mA.symm) (by omega) (fun z hz hzc => ?_) fun t _ => ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨haiB, hab, fun h' => (hold _ h').1 rfl⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨hiAB, hbiA.symm, fun h' => (hold _ h').2.1 rfl⟩
    · simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      · have := hgap z hz (hzc.trans ma)
        omega
    · rw [hwt t, hw1]
      simp only [Finset.mem_erase, ne_eq, haiB.symm, hab.symm, hbiA, hiAB.symm, not_false_eq_true,
        true_and]
      congr 2
      refine (frameWeight_congr A e fun z hz => ?_).symm
      obtain ⟨n1, n2, n3, n4⟩ := hold z (mem_visiblePoints.2 hz)
      simp [n1, n2, n3, n4]
  rw [← hset] at h2
  -- separate
  have gM : ∀ z ∈ visiblePoints U,
      frameBlock U z = .inr x ↔ z = iA ∨ z = oA ∨ z = oB ∨ z = iB := by
    intro z _
    refine ⟨fun hzx => ?_, ?_⟩
    · obtain w | ⟨d, o⟩ := z
      · simp [frameBlock] at hzx
      · by_cases hd : visitCrossing d ∈ U
        · simp [frameBlock, hd] at hzx
        · have hdx : visitCrossing d = x := by simpa [frameBlock, hd] using hzx
          rcases eq_sideVisit_of_visitCrossing hdx with rfl | rfl <;> cases o <;>
            simp [iA, iB, oA, oB]
    · rintro (rfl | rfl | rfl | rfl) <;> simp [iA, iB, oA, oB, frameBlock, hx]
  have hout : ∀ z ∈ visiblePoints U, frameBlock U z ≠ .inr x →
      blkM z = frameBlock U z ∧ 8 * framePlace U z - 2 ≤ pM z ∧ pM z ≤ 8 * framePlace U z + 2 ∧
        (frameBlock U z = .inl c → pM z ≤ 8 * π - 2 ∨ 8 * π + 10 ≤ pM z) := by
    intro z hz hzx
    rw [ne_eq, gM z hz] at hzx
    push Not at hzx
    obtain ⟨n1, n2, n3, n4⟩ := hzx
    have hb1 : blkM z = frameBlock U z := by simp [blkM, n1, n2, n3, n4]
    have hb2 : pM z = 8 * framePlace U z + if z = a then -2 else if z = b then 2 else 0 := by
      simp [pM, n1, n2, n3, n4]
    refine ⟨hb1, by rw [hb2]; split_ifs <;> omega, by rw [hb2]; split_ifs <;> omega, fun hzc => ?_⟩
    have hzv := mem_visiblePoints.1 hz
    by_cases k1 : framePlace U z = π
    · obtain rfl : z = a := framePlace_injective hU hzv
        (not_isHidden_of_notMem (by simpa using hx)).2 (hzc.trans ca.symm) (k1.trans qa.symm)
      omega
    by_cases k2 : framePlace U z = π + 1
    · obtain rfl : z = b := framePlace_injective hU hzv
        (not_isHidden_of_notMem (by simpa using hx)).2 (hzc.trans cb.symm) (k2.trans qb.symm)
      omega
    rw [hb2]
    split_ifs <;> omega
  have hin : ∀ z ∈ visiblePoints U, frameBlock U z = .inr x → blkM z = .inl c ∧
      8 * π - 1 ≤ pM z ∧ pM z ≤ 8 * π + 9 ∧
      ((framePlace U z = 0 ∧ pM z = 8 * π - 1) ∨ (framePlace U z = 1 ∧ pM z = 8 * π) ∨
        (framePlace U z = 2 ∧ pM z = 8 * π + 8) ∨ (framePlace U z = 3 ∧ pM z = 8 * π + 9)) := by
    intro z hz hzx
    rcases (gM z hz).1 hzx with rfl | rfl | rfl | rfl <;>
      simp [blkM, pM, hAA, hAA.1.symm, hAA.2.1.symm, hAA.2.2.1.symm, hiAB.symm] <;>
      simp [iA, iB, oA, oB, framePlace, hx, modelPlace, isLeftVisit_sideVisit] <;> omega
  exact h2.split_interval A (.inr x) (.inl c) (fun z hz hzx => (hin z hz hzx).1)
    (fun z hz hzx => (hout z hz hzx).1)
    (fun z hz w hw hzx hwx hzc u hu hux => by
      have := hin z hz hzx; have := hin u hu hux; have := (hout w hw hwx).2.2.2 hzc; omega)
    (fun z hz w hw hzw => by
      by_cases hzx : frameBlock U z = .inr x
      · have := (hin z hz hzx).2.2.2; have := (hin w hw (hzw ▸ hzx)).2.2.2; omega
      · have := hout z hz hzx; have := hout w hw (fun e' => hzx (hzw.trans e'))
        rcases eq_or_ne (framePlace U z) (framePlace U w) with hzw' | hzw'
        · obtain rfl := framePlace_injective hU (mem_visiblePoints.1 hz) (mem_visiblePoints.1 hw)
            hzw hzw'
          simp
        · omega)
    fun z hz w hw hzw hp => by
      refine framePlace_injective hU (mem_visiblePoints.1 hz) (mem_visiblePoints.1 hw) ?_ ?_ <;>
        by_cases hzx : frameBlock U z = .inr x <;> by_cases hwx : frameBlock U w = .inr x
      · exact hzx.trans hwx.symm
      · have := hin z hz hzx
        have := (hout w hw hwx).2.2.2 ((hout w hw hwx).1.symm.trans (hzw.symm.trans this.1))
        omega
      · have := hin w hw hwx
        have := (hout z hz hzx).2.2.2 ((hout z hz hzx).1.symm.trans (hzw.trans this.1))
        omega
      · rw [← (hout z hz hzx).1, ← (hout w hw hwx).1, hzw]
      · have := (hin z hz hzx).2.2.2; have := (hin w hw hwx).2.2.2; omega
      · have := hin z hz hzx
        have := (hout w hw hwx).2.2.2 ((hout w hw hwx).1.symm.trans (hzw.symm.trans this.1))
        omega
      · have := hin w hw hwx
        have := (hout z hz hzx).2.2.2 ((hout z hz hzx).1.symm.trans (hzw.trans this.1))
        omega
      · have := hout z hz hzx; have := hout w hw hwx; omega

end Canon.QHolonomicity
