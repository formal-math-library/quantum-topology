import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabMap

/-!
# Slab bands side by side

Two slab bands, the first left of the second at every level, form one slab band, with the ends of
the first numbered before those of the second on each face.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m n' m' a l a' l' : ℕ}

/-- The components of two bands, numbered one after the other. -/
def besideComponent (a l a' l' : ℕ) :
    (Fin a ⊕ Fin l) ⊕ (Fin a' ⊕ Fin l') ≃ Fin (a + a') ⊕ Fin (l + l') :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)

/-- The curves of two bands together. -/
def besideCurve {X : Type*} (γ : Fin a ⊕ Fin l → X) (γ' : Fin a' ⊕ Fin l' → X)
    (c : Fin (a + a') ⊕ Fin (l + l')) : X :=
  Sum.elim γ γ' ((besideComponent a l a' l').symm c)

/-- The ends of two bands, on each face those of the first before those of the second. -/
def besideEnds (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m') :
    Fin (a + a') × Fin 2 ≃ Fin (n + n') ⊕ Fin (m + m') :=
  ((finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
    ((e.sumCongr e').trans ((Equiv.sumSumSumComm _ _ _ _).trans
      (finSumFinEquiv.sumCongr finSumFinEquiv)))

@[simp] lemma besideCurve_component {X : Type*} (γ : Fin a ⊕ Fin l → X)
    (γ' : Fin a' ⊕ Fin l' → X) (c : (Fin a ⊕ Fin l) ⊕ (Fin a' ⊕ Fin l')) :
    besideCurve γ γ' (besideComponent a l a' l' c) = Sum.elim γ γ' c := by simp [besideCurve]

@[simp] lemma besideCurve_arc_left {X : Type*} (γ : Fin a ⊕ Fin l → X)
    (γ' : Fin a' ⊕ Fin l' → X) (i : Fin a) :
    besideCurve γ γ' (.inl (Fin.castAdd a' i)) = γ (.inl i) := by
  simp [besideCurve, besideComponent]

@[simp] lemma besideCurve_arc_right {X : Type*} (γ : Fin a ⊕ Fin l → X)
    (γ' : Fin a' ⊕ Fin l' → X) (i : Fin a') :
    besideCurve γ γ' (.inl (Fin.natAdd a i)) = γ' (.inl i) := by
  simp [besideCurve, besideComponent]

@[simp] lemma besideEnds_left (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m') (i : Fin a) (b : Fin 2) :
    besideEnds e e' (Fin.castAdd a' i, b) =
      (e (i, b)).map (Fin.castAdd n') (Fin.castAdd m') := by
  rcases h : e (i, b) with x | x <;> simp [besideEnds, h]

@[simp] lemma besideEnds_right (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m') (i : Fin a') (b : Fin 2) :
    besideEnds e e' (Fin.natAdd a i, b) = (e' (i, b)).map (Fin.natAdd n) (Fin.natAdd m) := by
  rcases h : e' (i, b) with x | x <;> simp [besideEnds, h]

lemma slabTimes_besideComponent (c : (Fin a ⊕ Fin l) ⊕ (Fin a' ⊕ Fin l')) :
    slabTimes (besideComponent a l a' l' c) = Sum.elim slabTimes slabTimes c := by
  rcases c with (i | i) | (i | i) <;> simp [besideComponent, slabTimes]

/-- The first band is left of the second wherever they have the same level. -/
def IsLeftOf (γ : Fin a ⊕ Fin l → ℝ → E) (γ' : Fin a' ⊕ Fin l' → ℝ → E) : Prop :=
  ∀ c d, ∀ s ∈ slabTimes c, ∀ t ∈ slabTimes d, γ c s 2 = γ' d t 2 → γ c s 0 < γ' d t 0

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'}
  {γ W : Fin a ⊕ Fin l → ℝ → E} {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}

/-- Two slab bands side by side are a slab band. -/
theorem IsSlabBand.beside (h : IsSlabBand e γ W) (h' : IsSlabBand e' γ' W')
    (hl : IsLeftOf γ γ') :
    IsSlabBand (besideEnds e e') (besideCurve γ γ') (besideCurve W W') := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hcross : ∀ c d, ∀ s ∈ slabTimes c, ∀ t ∈ slabTimes d, γ c s ≠ γ' d t :=
    fun c d s hs t ht he => (hl c d s hs t ht (congrArg (fun x : E => x 2) he)).ne
      (congrArg (fun x : E => x 0) he)
  have arcs : ∀ {P : Fin (a + a') → Prop}, (∀ i, P (Fin.castAdd a' i)) →
      (∀ i, P (Fin.natAdd a i)) → ∀ i, P i := fun hP hQ i => Fin.addCases hP hQ i
  have circ : ∀ (γ : Fin a ⊕ Fin l → ℝ → E) (γ' : Fin a' ⊕ Fin l' → ℝ → E)
      {P : (ℝ → E) → Prop}, (∀ i, P (γ (.inr i))) → (∀ i, P (γ' (.inr i))) →
      ∀ i, P (besideCurve γ γ' (.inr i)) := fun γ γ' P hP hQ i => by
    induction i using Fin.addCases with
    | left i => simpa [besideCurve, besideComponent] using hP i
    | right i => simpa [besideCurve, besideComponent] using hQ i
  exact
  { smooth := fun c => by
      obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
      rw [slabTimes_besideComponent, besideCurve_component]
      rcases c with c | c
      exacts [h.smooth c, h'.smooth c]
    smooth_field := fun c => by
      obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
      rw [slabTimes_besideComponent, besideCurve_component]
      rcases c with c | c
      exacts [h.smooth_field c, h'.smooth_field c]
    periodic := fun i => circ γ γ' (P := fun f => Periodic f 1) h.periodic h'.periodic i
    periodic_field := fun i =>
      circ W W' (P := fun f => Periodic f 1) h.periodic_field h'.periodic_field i
    independent := fun c => by
      obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
      rw [slabTimes_besideComponent, besideCurve_component, besideCurve_component]
      rcases c with c | c
      exacts [h.independent c, h'.independent c]
    eq_imp := fun c d s hs t ht he => by
      obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
      obtain ⟨d, rfl⟩ := (besideComponent a l a' l').surjective d
      rw [slabTimes_besideComponent] at hs ht
      rw [besideCurve_component, besideCurve_component] at he
      rcases c with c | c <;> rcases d with d | d <;> simp only [Sum.elim_inl, Sum.elim_inr] at *
      · obtain ⟨rfl, h₂⟩ := h.eq_imp c d s hs t ht he
        refine ⟨rfl, h₂.imp id fun ⟨⟨i, hi⟩, hj⟩ => ⟨⟨Fin.castAdd l' i, ?_⟩, hj⟩⟩
        simp [hi, besideComponent]
      · exact absurd he (hcross c d s hs t ht)
      · exact absurd he.symm (hcross d c t ht s hs)
      · obtain ⟨rfl, h₂⟩ := h'.eq_imp c d s hs t ht he
        refine ⟨rfl, h₂.imp id fun ⟨⟨i, hi⟩, hj⟩ => ⟨⟨Fin.natAdd l i, ?_⟩, hj⟩⟩
        simp [hi, besideComponent]
    arc_mem_slab := arcs (fun i => by simpa using h.arc_mem_slab i)
      fun i => by simpa using h'.arc_mem_slab i
    circle_mem_slab := fun i => circ γ γ' (P := fun f => ∀ t, f t 2 ∈ Ioo (0 : ℝ) 1)
      h.circle_mem_slab h'.circle_mem_slab i
    end_height := arcs (fun i b => by
        rw [besideCurve_arc_left, besideEnds_left, h.end_height, tangleBoundaryPoint_two,
          tangleBoundaryPoint_two]
        cases e (i, b) <;> rfl)
      fun i b => by
        rw [besideCurve_arc_right, besideEnds_right, h'.end_height, tangleBoundaryPoint_two,
          tangleBoundaryPoint_two]
        cases e' (i, b) <;> rfl
    bottom_strictMono := fun j k hjk => by
      induction j using Fin.addCases with
      | left j =>
        induction k using Fin.addCases with
        | left k => simpa [besideEnds] using h.bottom_strictMono (by
            simp only [Fin.lt_def, Fin.val_castAdd] at hjk ⊢; omega)
        | right k =>
          simp [besideEnds]
          refine hl _ _ _ (hb _) _ (hb _) ?_
          simp [h.end_height, h'.end_height, tangleBoundaryPoint_two]
      | right j =>
        induction k using Fin.addCases with
        | left k => simp [Fin.lt_def] at hjk; omega
        | right k => simpa [besideEnds] using h'.bottom_strictMono (by
            simp only [Fin.lt_def, Fin.val_natAdd] at hjk ⊢; omega)
    top_strictMono := fun j k hjk => by
      induction j using Fin.addCases with
      | left j =>
        induction k using Fin.addCases with
        | left k => simpa [besideEnds] using h.top_strictMono (by
            simp only [Fin.lt_def, Fin.val_castAdd] at hjk ⊢; omega)
        | right k =>
          simp [besideEnds]
          refine hl _ _ _ (hb _) _ (hb _) ?_
          simp [h.end_height, h'.end_height, tangleBoundaryPoint_two]
      | right j =>
        induction k using Fin.addCases with
        | left k => simp [Fin.lt_def] at hjk; omega
        | right k => simpa [besideEnds] using h'.top_strictMono (by
            simp only [Fin.lt_def, Fin.val_natAdd] at hjk ⊢; omega)
    transverse := arcs (fun i b => by
        have := h.transverse i b
        rw [besideCurve_arc_left, besideEnds_left]
        revert this; rcases e (i, b) with x | x <;> simp [faceSign])
      fun i b => by
        have := h'.transverse i b
        rw [besideCurve_arc_right, besideEnds_right]
        revert this; rcases e' (i, b) with x | x <;> simp [faceSign]
    end_field := arcs (fun i b => by simpa using h.end_field i b)
      fun i b => by simpa using h'.end_field i b }

/-- Two smooth families side by side at all times are a smooth family. -/
theorem IsSlabFamily.beside {F G : Fin a ⊕ Fin l → ℝ × ℝ → E}
    {F' G' : Fin a' ⊕ Fin l' → ℝ × ℝ → E} (h : IsSlabFamily e F G) (h' : IsSlabFamily e' F' G')
    (hl : ∀ u, IsLeftOf (fun c t => F c (u, t)) fun c t => F' c (u, t)) :
    IsSlabFamily (besideEnds e e') (besideCurve F F') (besideCurve G G') := by
  refine ⟨fun c => ?_, fun c => ?_, fun u => ?_⟩
  · obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
    rw [slabTimes_besideComponent, besideCurve_component]
    rcases c with c | c
    exacts [h.smooth c, h'.smooth c]
  · obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
    rw [slabTimes_besideComponent, besideCurve_component]
    rcases c with c | c
    exacts [h.smooth_field c, h'.smooth_field c]
  have e₀ : ∀ (F : Fin a ⊕ Fin l → ℝ × ℝ → E) (F' : Fin a' ⊕ Fin l' → ℝ × ℝ → E),
      (fun c t => besideCurve F F' c (u, t)) =
        besideCurve (fun c t => F c (u, t)) fun c t => F' c (u, t) := fun F F' => by
    funext c t
    obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
    rcases c with c | c <;> simp
  rw [e₀, e₀]
  exact (h.band u).beside (h'.band u) (hl u)

end Canon
