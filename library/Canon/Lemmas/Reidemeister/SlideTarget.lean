/-
Plane pictures of a slide whose two pivots and whose target are in general position.
-/
import Canon.Lemmas.Reidemeister.IncidenceFree

/-!
# Slides with pivots and target in general position

The plane half of the perturbation argument for slides (see
`Canon.Lemmas.Reidemeister.EventAnalysis` for the notions).  A vertex `m` of a picture without
incidences is to be moved along a straight segment.

* `Reidemeister.exists_finset_events`: if the two neighbours of `m` are not collinear with two
  different far points and the target lies on no line through two different points of the finite
  set `Reidemeister.TargetPoint`, the pictures of the move have no incidences except at finitely
  many times, where they are single events.
* `Reidemeister.anchors_update`: the condition on the two neighbours is obtained by putting the
  first neighbour off the lines through its far points and then the second off the lines through
  the finite set `Reidemeister.PivotPoint`.
-/

open Set Diagram

namespace Reidemeister

variable {ι : Type*} {next : ι → ι}

/-- The fixed points depend only on the vertices other than the moving one. -/
theorem FixedPoint.congr {x y : ι → EuclideanSpace ℝ (Fin 2)} {m : ι}
    (hxy : ∀ a, a ≠ m → y a = x a) {p : EuclideanSpace ℝ (Fin 2)} (h : FixedPoint next x m p) :
    FixedPoint next y m p := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨b, d, hbd, hb, hd, hpb, hpd⟩
  · exact Or.inl ⟨c, hc, (hxy c hc).symm⟩
  · refine Or.inr ⟨b, d, hbd, hb, hd, ?_, ?_⟩
    · rw [hxy b hb.1, hxy _ hb.2]; exact hpb
    · rw [hxy d hd.1, hxy _ hd.2]; exact hpd

/-- The far points of a neighbour `k` of the moving vertex `m` depend only on the vertices other
than `m` and `k`. -/
theorem FarPoint.congr {x y : ι → EuclideanSpace ℝ (Fin 2)} {m k : ι}
    (hxy : ∀ a, a ≠ m → a ≠ k → y a = x a) {p : EuclideanSpace ℝ (Fin 2)}
    (h : FarPoint next x m k p) : FarPoint next y m k p := by
  rcases h with ⟨c, hc, hck, rfl⟩ | ⟨b, d, hbd, hb, hd, hbk, hdk, hpb, hpd⟩
  · exact Or.inl ⟨c, hc, hck, (hxy c hc hck).symm⟩
  · refine Or.inr ⟨b, d, hbd, hb, hd, hbk, hdk, ?_, ?_⟩
    · rw [hxy b hb.1 hbk.1, hxy _ hb.2 hbk.2]; exact hpb
    · rw [hxy d hd.1 hdk.1, hxy _ hd.2 hdk.2]; exact hpd

/-- A far point of a neighbour `k` in a picture without incidences is not the vertex `k`. -/
theorem FarPoint.ne_anchor {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : IncidenceFree next x)
    (h2 : ∀ a, next (next a) ≠ a) {m k : ι} {p : EuclideanSpace ℝ (Fin 2)}
    (h : FarPoint next x m k p) : p ≠ x k := by
  rcases h with ⟨c, -, hck, rfl⟩ | ⟨b, d, -, -, -, hbk, -, hpb, -⟩
  · exact fun h' => hck (hx.injective h2 h')
  · rintro rfl
    rcases hx.eq_or_eq_of_mem hpb with h' | h'
    · exact hbk.1 h'.symm
    · exact hbk.2 h'.symm

/-- A picture without incidences whose moving vertex is put at a point in general position is in
general position for the move. -/
theorem slideGeneric_update [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective next) (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    (hx : IncidenceFree next x) {m : ι}
    (hanchor : ∀ k, next k = m ∨ next m = k → ∀ p q, FarPoint next x m k p →
      FarPoint next x m k q → p ≠ q → ¬ OnLine p q (x k))
    {z : EuclideanSpace ℝ (Fin 2)} (hoff : ¬ FixedPoint next x m z)
    (hone : ∀ p q p' q', FixedPoint next x m p → FixedPoint next x m q → FixedPoint next x m p' →
      FixedPoint next x m q' → p ≠ q → p' ≠ q' → OnLine p q z → OnLine p' q' z →
      OnLine p q p' ∧ OnLine p q q') :
    SlideGeneric next (Function.update x m z) m := by
  have hcongr : ∀ a, a ≠ m → x a = Function.update x m z a :=
    fun a ha => (Function.update_of_ne ha z x).symm
  have hfix : ∀ p, FixedPoint next (Function.update x m z) m p → FixedPoint next x m p :=
    fun p hp => hp.congr hcongr
  refine ⟨hinj, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c c' hc hc' h
    rw [Function.update_of_ne hc, Function.update_of_ne hc'] at h
    exact hx.injective h2 h
  · intro c e hc he h
    exact hx.1 c e (h.congr (hcongr c hc) (hcongr e he.1) (hcongr _ he.2))
  · intro a b d ha hb hd h
    exact hx.2 a b d (h.congr (hcongr a ha.1) (hcongr _ ha.2) (hcongr b hb.1) (hcongr _ hb.2)
      (hcongr d hd.1) (hcongr _ hd.2))
  · intro k hk p q fp fq hpq h
    have hkm : k ≠ m := by
      rintro rfl
      rcases hk with h' | h'
      · exact h1 _ h'
      · exact h1 _ h'
    rw [Function.update_of_ne hkm] at h
    exact hanchor k hk p q (fp.congr fun a ha _ => hcongr a ha) (fq.congr fun a ha _ => hcongr a ha)
      hpq h
  · rw [Function.update_self]
    exact fun h => hoff (hfix z h)
  · intro p q p' q' fp fq fp' fq' hpq hpq' h h'
    rw [Function.update_self] at h h'
    exact hone p q p' q' (hfix p fp) (hfix q fq) (hfix p' fp') (hfix q' fq') hpq hpq' h h'

/-- The points that the target of a move has to avoid, together with the lines through two of
them: the fixed points, the position of the moving vertex, and the common points of two different
lines through fixed points. -/
def TargetPoint (next : ι → ι) (x : ι → EuclideanSpace ℝ (Fin 2)) (m : ι)
    (Y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  FixedPoint next x m Y ∨ Y = x m ∨
    ∃ p q p' q', FixedPoint next x m p ∧ FixedPoint next x m q ∧ FixedPoint next x m p' ∧
      FixedPoint next x m q' ∧ p ≠ q ∧ p' ≠ q' ∧ OnLine p q Y ∧ OnLine p' q' Y ∧
      ¬ (OnLine p q p' ∧ OnLine p q q')

/-- Two different lines have at most one common point. -/
theorem subsingleton_setOf_onLine_and_onLine {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (hpq' : p' ≠ q') (hne : ¬ (OnLine p q p' ∧ OnLine p q q')) :
    {Y | OnLine p q Y ∧ OnLine p' q' Y}.Subsingleton := by
  rintro Y₁ ⟨h1, h1'⟩ Y₂ ⟨h2, h2'⟩
  by_contra hY
  exact hne ⟨OnLine.anti hY h1 h2 (OnLine.mono hpq' h1' h2' (onLine_left _ _)),
    OnLine.anti hY h1 h2 (OnLine.mono hpq' h1' h2' (onLine_right _ _))⟩

/-- If the fixed points are finitely many, so are the points that the target has to avoid. -/
theorem finite_targetPoint {x : ι → EuclideanSpace ℝ (Fin 2)} {m : ι}
    (hfin : {p | FixedPoint next x m p}.Finite) : {Y | TargetPoint next x m Y}.Finite := by
  have hsub : {Y | TargetPoint next x m Y} ⊆ {p | FixedPoint next x m p} ∪ {x m} ∪
      ⋃ t ∈ ({p | FixedPoint next x m p} ×ˢ {p | FixedPoint next x m p}) ×ˢ
          ({p | FixedPoint next x m p} ×ˢ {p | FixedPoint next x m p}),
        {Y | t.2.1 ≠ t.2.2 ∧ ¬ (OnLine t.1.1 t.1.2 t.2.1 ∧ OnLine t.1.1 t.1.2 t.2.2) ∧
          OnLine t.1.1 t.1.2 Y ∧ OnLine t.2.1 t.2.2 Y} := by
    rintro Y (h | h | ⟨p, q, p', q', fp, fq, fp', fq', -, hpq', h1, h2, hne⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion₂.2 ⟨((p, q), (p', q')), ⟨⟨fp, fq⟩, ⟨fp', fq'⟩⟩, hpq', hne, h1, h2⟩)
  refine ((hfin.union (finite_singleton _)).union
    (((hfin.prod hfin).prod (hfin.prod hfin)).biUnion fun t _ => ?_)).subset hsub
  by_cases ht : t.2.1 ≠ t.2.2 ∧ ¬ (OnLine t.1.1 t.1.2 t.2.1 ∧ OnLine t.1.1 t.1.2 t.2.2)
  · exact ((subsingleton_setOf_onLine_and_onLine ht.1 ht.2).anti fun Y hY => hY.2.2).finite
  · have : {Y | t.2.1 ≠ t.2.2 ∧ ¬ (OnLine t.1.1 t.1.2 t.2.1 ∧ OnLine t.1.1 t.1.2 t.2.2) ∧
        OnLine t.1.1 t.1.2 Y ∧ OnLine t.2.1 t.2.2 Y} = ∅ := by
      ext Y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => ht ⟨h.1, h.2.1⟩
    rw [this]
    exact finite_empty

/-- **A slide with a target in general position.**  Let the picture `x` have no incidences, let
the two neighbours of the vertex `m` be not collinear with two different far points, and let the
target `z₁` lie on no line through two different points that the target has to avoid.  Then the
pictures of the straight move of `m` to `z₁` have no incidences except at finitely many times
strictly between the beginning and the end, where they have exactly one elementary incidence. -/
theorem exists_finset_events [Finite ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective next) (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    (hx : IncidenceFree next x) {m u : ι} (hu : next u = m)
    (hanchor : ∀ k, next k = m ∨ next m = k → ∀ p q, FarPoint next x m k p →
      FarPoint next x m k q → p ≠ q → ¬ OnLine p q (x k))
    {z₁ : EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ p q, TargetPoint next x m p → TargetPoint next x m q → p ≠ q → ¬ OnLine p q z₁) :
    ∃ T : Finset ℝ,
      (∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T →
        IncidenceFree next (Function.update x m ((1 - τ) • x m + τ • z₁))) ∧
      ∀ τ ∈ T, τ ∈ Ioo (0 : ℝ) 1 ∧
        SingleEvent next (Function.update x m ((1 - τ) • x m + τ • z₁)) := by
  have hfin := hx.finite_fixedPoint hinj h1 h2 m
  have hum : u ≠ m := fun h => h1 m (h ▸ hu)
  have hxu : x u ≠ x m := fun h => hum (hx.injective h2 h)
  have hfixT : ∀ p, FixedPoint next x m p → TargetPoint next x m p := fun p hp => Or.inl hp
  have hz₁ : z₁ ≠ x m := by
    intro h
    exact hz (x m) (x u) (Or.inr (Or.inl rfl)) (hfixT _ (fixedPoint_vertex hum)) (Ne.symm hxu)
      (h ▸ onLine_left _ _)
  have hd : z₁ - x m ≠ 0 := sub_ne_zero.2 hz₁
  have hzτ : ∀ τ : ℝ, (1 - τ) • x m + τ • z₁ = x m + τ • (z₁ - x m) := by
    intro τ
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hτne : ∀ τ : ℝ, τ ≠ 0 → x m + τ • (z₁ - x m) ≠ x m := by
    intro τ hτ h
    rw [add_eq_left] at h
    rcases smul_eq_zero.1 h with h' | h'
    · exact hτ h'
    · exact hd h'
  have hline : ∀ τ₁ τ₂ : ℝ, OnLine (x m + τ₁ • (z₁ - x m)) (x m + τ₂ • (z₁ - x m)) z₁ := by
    intro τ₁ τ₂
    have h := onLine_param (x m) (z₁ - x m) τ₁ τ₂ 1
    rwa [one_smul, add_sub_cancel] at h
  have hnot : ∀ τ : ℝ, τ ≠ 0 → ¬ TargetPoint next x m (x m + τ • (z₁ - x m)) := by
    intro τ hτ ht
    have h := hline 0 τ
    rw [zero_smul, add_zero] at h
    exact hz (x m) _ (Or.inr (Or.inl rfl)) ht (Ne.symm (hτne τ hτ)) h
  have hgen : ∀ τ : ℝ, τ ≠ 0 →
      SlideGeneric next (Function.update x m (x m + τ • (z₁ - x m))) m := by
    intro τ hτ
    refine slideGeneric_update hinj h1 h2 hx hanchor (fun h => hnot τ hτ (Or.inl h)) ?_
    intro p q p' q' fp fq fp' fq' hpq hpq' h h'
    by_contra hne
    exact hnot τ hτ (Or.inr (Or.inr ⟨p, q, p', q', fp, fq, fp', fq', hpq, hpq', h, h', hne⟩))
  have hfix : ∀ (τ : ℝ) p, FixedPoint next (Function.update x m (x m + τ • (z₁ - x m))) m p →
      FixedPoint next x m p :=
    fun τ p hp => hp.congr fun a ha => (Function.update_of_ne ha _ x).symm
  -- the times at which the moving vertex is on a special line
  have hT' : {τ : ℝ | ∃ p q, FixedPoint next x m p ∧ FixedPoint next x m q ∧ p ≠ q ∧
      OnLine p q (x m + τ • (z₁ - x m))}.Finite := by
    have hsub : {τ : ℝ | ∃ p q, FixedPoint next x m p ∧ FixedPoint next x m q ∧ p ≠ q ∧
        OnLine p q (x m + τ • (z₁ - x m))} ⊆
        ⋃ t ∈ {p | FixedPoint next x m p} ×ˢ {p | FixedPoint next x m p},
          {τ : ℝ | t.1 ≠ t.2 ∧ OnLine t.1 t.2 (x m + τ • (z₁ - x m))} := by
      rintro τ ⟨p, q, fp, fq, hpq, h⟩
      exact mem_iUnion₂.2 ⟨(p, q), ⟨fp, fq⟩, hpq, h⟩
    refine ((hfin.prod hfin).biUnion fun t ht => ?_).subset hsub
    refine Set.Subsingleton.finite ?_
    rintro τ₁ ⟨hpq, h₁⟩ τ₂ ⟨-, h₂⟩
    by_contra hτ
    have hne : x m + τ₁ • (z₁ - x m) ≠ x m + τ₂ • (z₁ - x m) := by
      intro h
      have h' : (τ₁ - τ₂) • (z₁ - x m) = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel h
      exact hτ (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hd))
    exact hz t.1 t.2 (hfixT _ ht.1) (hfixT _ ht.2) hpq (OnLine.anti hne h₁ h₂ (hline τ₁ τ₂))
  have hfree : ∀ τ : ℝ, τ ≠ 0 → (¬ ∃ p q, FixedPoint next x m p ∧ FixedPoint next x m q ∧ p ≠ q ∧
      OnLine p q (x m + τ • (z₁ - x m))) →
      IncidenceFree next (Function.update x m (x m + τ • (z₁ - x m))) := by
    intro τ hτ hno
    refine (hgen τ hτ).incidenceFree_of_not_onLine hu ?_
    intro p q fp fq hpq h
    rw [Function.update_self] at h
    exact hno ⟨p, q, hfix τ p fp, hfix τ q fq, hpq, h⟩
  have hTfin : {τ : ℝ | τ ∈ Ioo (0 : ℝ) 1 ∧
      ¬ IncidenceFree next (Function.update x m (x m + τ • (z₁ - x m)))}.Finite := by
    refine hT'.subset ?_
    rintro τ ⟨hτ, hnf⟩
    by_contra hno
    exact hnf (hfree τ hτ.1.ne' hno)
  refine ⟨hTfin.toFinset, ?_, ?_⟩
  · intro τ hτ hτT
    rw [hzτ]
    rw [Set.Finite.mem_toFinset] at hτT
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · rw [← h0, zero_smul, add_zero, Function.update_eq_self]
      exact hx
    · rcases eq_or_lt_of_le hτ.2 with h1' | h1'
      · refine hfree τ h0.ne' ?_
        rintro ⟨p, q, fp, fq, hpq, h⟩
        rw [h1', one_smul, add_sub_cancel] at h
        exact hz p q (hfixT p fp) (hfixT q fq) hpq h
      · by_contra hnf
        exact hτT ⟨⟨h0, h1'⟩, hnf⟩
  · intro τ hτT
    rw [Set.Finite.mem_toFinset] at hτT
    rw [hzτ]
    exact ⟨hτT.1, ((hgen τ hτT.1.1.ne').incidenceFree_or_singleEvent hu).resolve_left hτT.2⟩

/-- The point `p` of the plane is a vertex other than `m`, `u` and `w`, or a common point of two
different edges that contain none of `m`, `u`, `w`. -/
def FarFarPoint (next : ι → ι) (x : ι → EuclideanSpace ℝ (Fin 2)) (m u w : ι)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ c, c ≠ m ∧ c ≠ u ∧ c ≠ w ∧ p = x c) ∨
    ∃ b d, b ≠ d ∧ FixedEdge next m b ∧ FixedEdge next m d ∧
      (b ≠ u ∧ next b ≠ u) ∧ (d ≠ u ∧ next d ≠ u) ∧ (b ≠ w ∧ next b ≠ w) ∧ (d ≠ w ∧ next d ≠ w) ∧
      p ∈ segment ℝ (x b) (x (next b)) ∧ p ∈ segment ℝ (x d) (x (next d))

theorem FarFarPoint.farPoint_left {x : ι → EuclideanSpace ℝ (Fin 2)} {m u w : ι}
    {p : EuclideanSpace ℝ (Fin 2)} (h : FarFarPoint next x m u w p) : FarPoint next x m u p := by
  rcases h with ⟨c, hc, hcu, -, rfl⟩ | ⟨b, d, hbd, hb, hd, hbu, hdu, -, -, hpb, hpd⟩
  · exact Or.inl ⟨c, hc, hcu, rfl⟩
  · exact Or.inr ⟨b, d, hbd, hb, hd, hbu, hdu, hpb, hpd⟩

theorem FarFarPoint.farPoint_right {x : ι → EuclideanSpace ℝ (Fin 2)} {m u w : ι}
    {p : EuclideanSpace ℝ (Fin 2)} (h : FarFarPoint next x m u w p) : FarPoint next x m w p := by
  rcases h with ⟨c, hc, -, hcw, rfl⟩ | ⟨b, d, hbd, hb, hd, -, -, hbw, hdw, hpb, hpd⟩
  · exact Or.inl ⟨c, hc, hcw, rfl⟩
  · exact Or.inr ⟨b, d, hbd, hb, hd, hbw, hdw, hpb, hpd⟩

/-- When the neighbour `w` of the moving vertex is put at `z`, a far point of the other neighbour
`u` is a point far from both, or `z`, or a point of the edge that starts at `w`. -/
theorem farPoint_update_cases [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective next) (h1 : ∀ a, next a ≠ a) {m u w : ι} (hw : next m = w)
    {z p : EuclideanSpace ℝ (Fin 2)} (h : FarPoint next (Function.update x w z) m u p) :
    FarFarPoint next x m u w p ∨ p = z ∨
      (next w ≠ u ∧ p ∈ segment ℝ z (x (next w)) ∧ ∃ d, FixedEdge next m d ∧
        (d ≠ u ∧ next d ≠ u) ∧ p ∈ segment ℝ (x d) (x (next d))) := by
  rcases h with ⟨c, hcm, hcu, rfl⟩ | ⟨b, d, hbd, hb, hd, hbu, hdu, hpb, hpd⟩
  · by_cases hcw : c = w
    · right; left
      rw [hcw, Function.update_self]
    · left
      exact Or.inl ⟨c, hcm, hcu, hcw, Function.update_of_ne hcw _ _⟩
  · have hnb : next b ≠ w := fun h' => hb.1 (hinj (h'.trans hw.symm))
    have hnd : next d ≠ w := fun h' => hd.1 (hinj (h'.trans hw.symm))
    by_cases hbw : b = w
    · right; right
      have hdw : d ≠ w := fun h' => hbd (hbw.trans h'.symm)
      rw [hbw] at hpb hbu
      rw [Function.update_self, Function.update_of_ne (h1 w)] at hpb
      rw [Function.update_of_ne hdw, Function.update_of_ne hnd] at hpd
      exact ⟨hbu.2, hpb, d, hd, hdu, hpd⟩
    · by_cases hdw : d = w
      · right; right
        rw [hdw] at hpd hdu
        rw [Function.update_self, Function.update_of_ne (h1 w)] at hpd
        rw [Function.update_of_ne hbw, Function.update_of_ne hnb] at hpb
        exact ⟨hdu.2, hpd, b, hb, hbu, hpb⟩
      · left
        rw [Function.update_of_ne hbw, Function.update_of_ne hnb] at hpb
        rw [Function.update_of_ne hdw, Function.update_of_ne hnd] at hpd
        exact Or.inr ⟨b, d, hbd, hb, hd, hbu, hdu, ⟨hbw, hnb⟩, ⟨hdw, hnd⟩, hpb, hpd⟩

/-- The points that the second neighbour `w` of the moving vertex has to avoid, together with the
lines through two of them, once the first neighbour `u` is in place: its own far points, and the
points where a line through `u` and a point far from both neighbours meets the line of a fixed
edge that does not end at `u`. -/
def PivotPoint (next : ι → ι) (x : ι → EuclideanSpace ℝ (Fin 2)) (m u w : ι)
    (R : EuclideanSpace ℝ (Fin 2)) : Prop :=
  FarPoint next x m w R ∨ ∃ q d, FarFarPoint next x m u w q ∧ FixedEdge next m d ∧
    (d ≠ u ∧ next d ≠ u) ∧ OnLine (x u) q R ∧ OnLine (x d) (x (next d)) R

/-- **Both neighbours in general position.**  Let the first neighbour `u` of the moving vertex be
not collinear with two different far points, and put the second neighbour `w` at a point `z` on
no line through two different points that it has to avoid.  Then each of the two neighbours is
not collinear with two different far points of the new picture. -/
theorem anchors_update [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective next) (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    (hx : IncidenceFree next x) {m u w : ι} (hu : next u = m) (hw : next m = w)
    (hNu : ∀ p q, FarPoint next x m u p → FarPoint next x m u q → p ≠ q → ¬ OnLine p q (x u))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ p q, PivotPoint next x m u w p → PivotPoint next x m u w q → p ≠ q → ¬ OnLine p q z) :
    ∀ k, next k = m ∨ next m = k → ∀ p q, FarPoint next (Function.update x w z) m k p →
      FarPoint next (Function.update x w z) m k q → p ≠ q →
      ¬ OnLine p q (Function.update x w z k) := by
  have hxinj := hx.injective h2
  have hum : u ≠ m := fun h => h1 m (h ▸ hu)
  have hwm : w ≠ m := fun h => h1 m (h ▸ hw)
  have huw : u ≠ w := fun h => h2 u (by rw [hu, hw]; exact h.symm)
  have hnwm : next w ≠ m := fun h => h2 m (by rw [hw]; exact h)
  have hU : FarPoint next x m w (x u) := farPoint_vertex hum huw
  have hY : FarPoint next x m w (x (next w)) := farPoint_vertex hnwm (h1 w)
  intro k hk p q fp fq hpq hon
  have hk' : k = u ∨ k = w := hk.imp (fun h => hinj (h.trans hu.symm)) (fun h => h.symm.trans hw)
  rcases hk' with rfl | rfl
  · rw [Function.update_of_ne huw] at hon
    -- the three kinds of pairs
    have s1 : ∀ p q, FarFarPoint next x m k w p → FarFarPoint next x m k w q → p ≠ q →
        ¬ OnLine p q (x k) := fun p q fp fq hpq => hNu p q fp.farPoint_left fq.farPoint_left hpq
    have s3 : ∀ p q, p ∈ segment ℝ z (x (next w)) → q ∈ segment ℝ z (x (next w)) → next w ≠ k →
        p ≠ q → ¬ OnLine p q (x k) := by
      intro p q hp hq hnw hpq h
      have h' : OnLine z (x (next w)) (x k) :=
        OnLine.anti hpq (onLine_of_mem_segment hp) (onLine_of_mem_segment hq) h
      exact hz (x k) (x (next w)) (Or.inl hU) (Or.inl hY) (fun e => hnw (hxinj e).symm)
        h'.rotate.symm
    have s4 : ∀ p q, (p = z ∨ (next w ≠ k ∧ p ∈ segment ℝ z (x (next w)) ∧ ∃ d, FixedEdge next m d ∧
        (d ≠ k ∧ next d ≠ k) ∧ p ∈ segment ℝ (x d) (x (next d)))) → FarFarPoint next x m k w q →
        p ≠ q → ¬ OnLine p q (x k) := by
      rintro p q (rfl | ⟨hnw, hpD, d, hd, hdk, hpd⟩) fq hpq h
      · exact hz (x k) q (Or.inl hU) (Or.inl fq.farPoint_right)
          (Ne.symm (fq.farPoint_left.ne_anchor hx h2)) h.rotate.symm
      · by_cases hpy : p = x (next w)
        · exact s1 p q (Or.inl ⟨next w, hnwm, hnw, h1 w, hpy⟩) fq hpq h
        · have hp : PivotPoint next x m k w p :=
            Or.inr ⟨q, d, fq, hd, hdk, h.rotate.symm, onLine_of_mem_segment hpd⟩
          exact hz (x (next w)) p (Or.inl hY) hp (Ne.symm hpy) (onLine_of_mem_segment hpD).rotate
    rcases farPoint_update_cases hinj h1 hw fp with fp | fp <;>
      rcases farPoint_update_cases hinj h1 hw fq with fq | fq
    · exact s1 p q fp fq hpq hon
    · exact s4 q p fq fp (Ne.symm hpq) hon.symm
    · exact s4 p q fp fq hpq hon
    · have hnw : next w ≠ k := by
        rcases fp with rfl | fp
        · rcases fq with rfl | fq
          · exact absurd rfl hpq
          · exact fq.1
        · exact fp.1
      have hp : p ∈ segment ℝ z (x (next w)) := by
        rcases fp with rfl | fp
        · exact left_mem_segment ℝ _ _
        · exact fp.2.1
      have hq : q ∈ segment ℝ z (x (next w)) := by
        rcases fq with rfl | fq
        · exact left_mem_segment ℝ _ _
        · exact fq.2.1
      exact s3 p q hp hq hnw hpq hon
  · rw [Function.update_self] at hon
    have hcongr : ∀ a, a ≠ m → a ≠ k → x a = Function.update x k z a :=
      fun a _ ha => (Function.update_of_ne ha z x).symm
    exact hz p q (Or.inl (fp.congr hcongr)) (Or.inl (fq.congr hcongr)) hpq hon

/-- If the fixed points are finitely many and the first neighbour is in general position, the
points that the second neighbour has to avoid are finitely many. -/
theorem finite_pivotPoint [Finite ι] {x : ι → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    (hx : IncidenceFree next x) {m u w : ι}
    (hfin : {p | FixedPoint next x m p}.Finite)
    (hNu : ∀ p q, FarPoint next x m u p → FarPoint next x m u q → p ≠ q → ¬ OnLine p q (x u)) :
    {R | PivotPoint next x m u w R}.Finite := by
  have hxinj := hx.injective h2
  have hsub : {R | PivotPoint next x m u w R} ⊆ {p | FixedPoint next x m p} ∪
      ⋃ q ∈ {p | FixedPoint next x m p}, ⋃ d : ι,
        {R | (FarFarPoint next x m u w q ∧ FixedEdge next m d ∧ (d ≠ u ∧ next d ≠ u)) ∧
          OnLine (x u) q R ∧ OnLine (x d) (x (next d)) R} := by
    rintro R (h | ⟨q, d, fq, hd, hdu, h, h'⟩)
    · exact Or.inl h.fixedPoint
    · exact Or.inr (mem_iUnion₂.2 ⟨q, fq.farPoint_left.fixedPoint,
        mem_iUnion.2 ⟨d, ⟨fq, hd, hdu⟩, h, h'⟩⟩)
  refine (hfin.union (hfin.biUnion fun q _ => finite_iUnion fun d => ?_)).subset hsub
  by_cases hc : FarFarPoint next x m u w q ∧ FixedEdge next m d ∧ (d ≠ u ∧ next d ≠ u)
  · obtain ⟨fq, hd, hdu⟩ := hc
    have hdd : x d ≠ x (next d) := fun e => h1 d (hxinj e).symm
    have hne : ¬ (OnLine (x u) q (x d) ∧ OnLine (x u) q (x (next d))) := by
      rintro ⟨a1, a2⟩
      exact hNu (x d) (x (next d)) (farPoint_vertex hd.1 hdu.1) (farPoint_vertex hd.2 hdu.2) hdd
        (OnLine.mono (Ne.symm (fq.farPoint_left.ne_anchor hx h2)) a1 a2 (onLine_left _ _))
    exact ((subsingleton_setOf_onLine_and_onLine hdd hne).anti fun R hR => hR.2).finite
  · have : {R | (FarFarPoint next x m u w q ∧ FixedEdge next m d ∧ (d ≠ u ∧ next d ≠ u)) ∧
        OnLine (x u) q R ∧ OnLine (x d) (x (next d)) R} = ∅ := by
      ext R
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hc h.1
    rw [this]
    exact finite_empty

end Reidemeister
