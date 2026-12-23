import Canon.Other.Proofs.Knot.Families.RationalTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity

/-!
# Counting labellings of sums and closures of tangle codes

A labelling of a tangle code gives an element of `ZMod 2` to every slot and end, changes by a
fixed amount along every edge and obeys a rule at every crossing. Its counts, with a factor two
for each free circle, are computed for juxtapositions, joins, sums and closures. With suitable
rules they count the pieces, the components and the pieces left by cutting out a crossing.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {b b' : ℕ}

/-- The labellings with change `δ` along edges, rule `R` at the crossings and values `e` at the
ends. -/
def labellings (D : UnorientedVirtualTangleDiagram b) (δ : ZMod 2)
    (R : Fin D.numCrossings → (Fin 4 → ZMod 2) → Prop) (e : Fin b → ZMod 2) :
    Set (D.Place → ZMod 2) :=
  {f | (∀ x, f (D.edge x) = f x + δ) ∧ (∀ c, R c fun s => f (inl (c, s))) ∧
    ∀ i, f (inr i) = e i}

/-- The number of labellings, free circles having two choices each. -/
noncomputable def labellingCount (D : UnorientedVirtualTangleDiagram b) (δ : ZMod 2)
    (R : Fin D.numCrossings → (Fin 4 → ZMod 2) → Prop) (e : Fin b → ZMod 2) : ℕ :=
  2 ^ D.numFreeCircles * (D.labellings δ R e).ncard

variable {D : UnorientedVirtualTangleDiagram b} {δ : ZMod 2}
  {R : Fin D.numCrossings → (Fin 4 → ZMod 2) → Prop} {e : Fin b → ZMod 2}

/-- A count is positive exactly when a labelling exists. -/
theorem labellingCount_pos_iff : 0 < D.labellingCount δ R e ↔ (D.labellings δ R e).Nonempty := by
  simp [labellingCount, Set.ncard_pos (Set.toFinite _)]

/-- Adding one to every value is a bijection of labellings. -/
theorem labellingCount_translate :
    D.labellingCount δ R e =
      D.labellingCount δ (fun c v => R c fun s => v s + 1) (fun i => e i + 1) := by
  refine congrArg (2 ^ D.numFreeCircles * ·) (Set.ncard_congr (fun f _ x => f x + 1) ?_ ?_ ?_)
  · rintro f ⟨h₁, h₂, h₃⟩
    refine ⟨fun x => by simp only [h₁, add_right_comm], fun c => ?_, fun i => by simp only [h₃]⟩
    simpa [add_assoc, CharTwo.add_self_eq_zero] using h₂ c
  · exact fun f g _ _ h => funext fun x => add_right_cancel (congrFun h x)
  · rintro g ⟨h₁, h₂, h₃⟩
    refine ⟨fun x => g x + 1, ⟨fun x => by simp only [h₁, add_right_comm], h₂, fun i => ?_⟩,
      funext fun x => by simp [add_assoc, CharTwo.add_self_eq_zero]⟩
    simp only [h₃, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Values that agree along every edge, and add up to zero at every crossing, add up to zero at
the ends. -/
theorem sum_eq_zero_of_labelling {f : D.Place → ZMod 2} (hf : ∀ x, f (D.edge x) = f x)
    (hc : ∀ c, ∑ s, f (inl (c, s)) = 0) : ∑ i, f (inr i) = 0 := by
  have h : ∑ x, f x = 0 :=
    Finset.sum_involution (fun x _ => D.edge x)
      (fun x _ => by rw [hf, CharTwo.add_self_eq_zero]) (fun x _ _ => D.edge_ne x)
      (fun x _ => Finset.mem_univ _) fun x _ => D.edge_edge x
  simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, hc] using h

/-- If the rules force even sums and no change is made along edges, the ends have an even sum. -/
theorem labellingCount_eq_zero_of_sum_ne (hR : ∀ c v, R c v → ∑ s, v s = 0)
    (he : ∑ i, e i ≠ 0) : D.labellingCount 0 R e = 0 := by
  by_contra h
  obtain ⟨f, h₁, h₂, h₃⟩ := labellingCount_pos_iff.1 (Nat.pos_of_ne_zero h)
  refine he ?_
  rw [← sum_eq_zero_of_labelling (f := f) (fun x => by simpa using h₁ x) fun c => hR c _ (h₂ c)]
  simp only [h₃]

/-- A constant allowed by all rules is a labelling. -/
theorem labellingCount_const_pos (a : ZMod 2) (hR : ∀ c, R c fun _ => a) :
    0 < D.labellingCount 0 R fun _ => a :=
  labellingCount_pos_iff.2 ⟨fun _ => a, fun _ => (add_zero a).symm, hR, fun _ => rfl⟩

/-- Renumbering the ends. -/
theorem labellingCount_renumberEnds (σ : Fin b ≃ Fin b') (e' : Fin b' → ZMod 2) :
    (D.renumberEnds σ).labellingCount δ R e' = D.labellingCount δ R (e' ∘ σ) := by
  refine congrArg (2 ^ D.numFreeCircles * ·) ?_
  set φ := Equiv.sumCongr (Equiv.refl (Fin D.numCrossings × Fin 4)) σ
  refine Set.ncard_congr (fun f _ => f ∘ φ) ?_ ?_ ?_
  · rintro f ⟨h₁, h₂, h₃⟩
    refine ⟨fun x => ?_, h₂, fun i => h₃ (σ i)⟩
    have h := h₁ (φ x)
    change f (φ.permCongr D.edge (φ x)) = f (φ x) + δ at h
    rw [Equiv.permCongr_apply, φ.symm_apply_apply] at h
    exact h
  · exact fun f g _ _ h => φ.surjective.injective_comp_right h
  · rintro g ⟨h₁, h₂, h₃⟩
    refine ⟨fun x : (Fin D.numCrossings × Fin 4) ⊕ Fin b' => g (φ.symm x),
      ⟨fun x => ?_, h₂, fun i => ?_⟩, funext fun x => congrArg g (φ.symm_apply_apply x)⟩
    · exact (congrArg g (φ.symm_apply_apply _)).trans (h₁ _)
    · exact (h₃ (σ.symm i)).trans (congrArg e' (σ.apply_symm_apply i))

/-- Two diagrams drawn apart. -/
theorem labellingCount_juxtapose (T : UnorientedVirtualTangleDiagram b)
    (S : UnorientedVirtualTangleDiagram b')
    (R : Fin (T.numCrossings + S.numCrossings) → (Fin 4 → ZMod 2) → Prop)
    (e : Fin (b + b') → ZMod 2) :
    (T.juxtapose S).labellingCount δ R e =
      T.labellingCount δ (R ∘ Fin.castAdd _) (e ∘ Fin.castAdd b') *
        S.labellingCount δ (R ∘ Fin.natAdd _) (e ∘ Fin.natAdd b) := by
  set φ := juxtaposeEquiv T.numCrossings S.numCrossings b b'
  have key : ((T.juxtapose S).labellings δ R e).ncard =
      (T.labellings δ (R ∘ Fin.castAdd _) (e ∘ Fin.castAdd b') ×ˢ
        S.labellings δ (R ∘ Fin.natAdd _) (e ∘ Fin.natAdd b)).ncard := by
    refine Set.ncard_congr (fun f _ => (f ∘ φ ∘ inl, f ∘ φ ∘ inr)) ?_ ?_ ?_
    · rintro f ⟨h₁, h₂, h₃⟩
      have h : ∀ y, f (φ (Sum.map T.edge S.edge y)) = f (φ y) + δ := fun y => by
        have := h₁ (φ y)
        change f (φ.permCongr (Equiv.sumCongr T.edge S.edge) (φ y)) = f (φ y) + δ at this
        rw [Equiv.permCongr_apply, φ.symm_apply_apply] at this
        exact this
      exact ⟨⟨fun x => h (inl x), fun c => h₂ (Fin.castAdd _ c), fun i => h₃ (Fin.castAdd b' i)⟩,
        fun x => h (inr x), fun c => h₂ (Fin.natAdd _ c), fun i => h₃ (Fin.natAdd b i)⟩
    · intro f g _ _ h
      refine φ.surjective.injective_comp_right (funext ?_)
      rintro (x | x)
      exacts [congrFun (congrArg Prod.fst h) x, congrFun (congrArg Prod.snd h) x]
    · rintro ⟨u, v⟩ ⟨⟨u₁, u₂, u₃⟩, v₁, v₂, v₃⟩
      have hu : ∀ y, Sum.elim u v (φ.symm (φ (inl y))) = u y := fun y => by
        rw [φ.symm_apply_apply]; rfl
      have hv : ∀ y, Sum.elim u v (φ.symm (φ (inr y))) = v y := fun y => by
        rw [φ.symm_apply_apply]; rfl
      refine ⟨Sum.elim u v ∘ φ.symm, ⟨fun x => ?_, fun c => ?_, fun i => ?_⟩,
        Prod.ext (funext hu) (funext hv)⟩
      · obtain ⟨y, rfl⟩ := φ.surjective x
        show Sum.elim u v (φ.symm (φ.permCongr (Equiv.sumCongr T.edge S.edge) (φ y))) = _
        simp only [Equiv.permCongr_apply, φ.symm_apply_apply]
        rcases y with y | y
        · show u (T.edge y) = Sum.elim u v (φ.symm (φ (inl y))) + δ
          rw [φ.symm_apply_apply]
          exact u₁ y
        · show v (S.edge y) = Sum.elim u v (φ.symm (φ (inr y))) + δ
          rw [φ.symm_apply_apply]
          exact v₁ y
      · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
        · exact (congrArg (R (Fin.castAdd _ c)) (funext fun s => (hu (inl (c, s))).symm)).mp (u₂ c)
        · exact (congrArg (R (Fin.natAdd _ c)) (funext fun s => (hv (inl (c, s))).symm)).mp (v₂ c)
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        exacts [(hu (inr i)).trans (u₃ i), (hv (inr i)).trans (v₃ i)]
  show 2 ^ (T.numFreeCircles + S.numFreeCircles) * _ = _
  rw [key, Set.ncard_prod, labellingCount, labellingCount, pow_add]
  ring

section Join

variable {J : UnorientedVirtualTangleDiagram (b + 2)}
  {R : Fin J.numCrossings → (Fin 4 → ZMod 2) → Prop}

/-- Where the edges of a joined code lead, read in the code before the join. -/
theorem keepEnds_edge_joinLastEnds (x : (Fin J.numCrossings × Fin 4) ⊕ Fin b) :
    keepEnds J.numCrossings (J.joinLastEnds.edge x) = J.throughJoin x :=
  (J.throughJoin_spec x).1

private theorem labelling_throughJoin {f : J.Place → ZMod 2} {g : J.Place → ZMod 2}
    (hf : ∀ x, f (J.edge x) = f x + g x)
    (hgpq : g (inr ⟨b + 1, by omega⟩) = g (inr ⟨b, by omega⟩))
    (hpq : f (inr ⟨b + 1, by omega⟩) = f (inr ⟨b, by omega⟩) + g (inr ⟨b, by omega⟩))
    (x : (Fin J.numCrossings × Fin 4) ⊕ Fin b) :
    f (J.throughJoin x) = f (keepEnds _ x) + g (keepEnds _ x) := by
  unfold throughJoin
  dsimp only
  split_ifs with h₁ h₂
  · have h := hf (keepEnds _ x)
    rw [h₁] at h
    rw [hf, hpq, hgpq, add_assoc, CharTwo.add_self_eq_zero, add_zero, h]
  · have h := hf (keepEnds _ x)
    rw [h₂] at h
    rw [hf, ← hpq, h]
  · exact hf _

/-- Potentials of a code pass to the code with its last two ends joined. -/
theorem potential_joinLastEnds {f : J.Place → ZMod 2} {g : J.Place → ZMod 2}
    (hf : ∀ x, f (J.edge x) = f x + g x)
    (hgpq : g (inr ⟨b + 1, by omega⟩) = g (inr ⟨b, by omega⟩))
    (hpq : f (inr ⟨b + 1, by omega⟩) = f (inr ⟨b, by omega⟩) + g (inr ⟨b, by omega⟩))
    (x : (Fin J.numCrossings × Fin 4) ⊕ Fin b) :
    f (keepEnds _ (J.joinLastEnds.edge x)) = f (keepEnds _ x) + g (keepEnds _ x) :=
  keepEnds_edge_joinLastEnds x ▸ labelling_throughJoin hf hgpq hpq x

private theorem exists_keepEnds {z : J.Place}
    (h : z ≠ inr ⟨b, by omega⟩) (h' : z ≠ inr ⟨b + 1, by omega⟩) :
    ∃ x : (Fin J.numCrossings × Fin 4) ⊕ Fin b, keepEnds _ x = z := by
  rcases z with a | i
  · exact ⟨inl a, rfl⟩
  · refine ⟨inr ⟨i, ?_⟩, rfl⟩
    by_contra hi
    rcases (show (i : ℕ) = b ∨ (i : ℕ) = b + 1 by omega) with e | e
    exacts [h (congrArg inr (Fin.ext e)), h' (congrArg inr (Fin.ext e))]

/-- Labellings of a joined code are those of the code before the join in which the values at the
joined ends differ by the change along an edge. -/
theorem labellingCount_joinLastEnds (e : Fin b → ZMod 2) :
    J.joinLastEnds.labellingCount δ R e =
      ∑ a, J.labellingCount δ R (Fin.snoc (Fin.snoc e a) (a + δ)) := by
  classical
  set p : J.Place := inr ⟨b, by omega⟩ with hp'
  set q : J.Place := inr ⟨b + 1, by omega⟩ with hq'
  have hpq : p ≠ q := by simp [hp', hq']
  have hkp : ∀ x : (Fin J.numCrossings × Fin 4) ⊕ Fin b, keepEnds _ x ≠ p := fun x => keepEnds_ne x _ le_rfl
  have hkq : ∀ x : (Fin J.numCrossings × Fin 4) ⊕ Fin b, keepEnds _ x ≠ q := fun x => keepEnds_ne x _ (by simp)
  let P : Set (J.Place → ZMod 2) :=
    {f | (∀ x, f (J.edge x) = f x + δ) ∧ (∀ c, R c fun s => f (inl (c, s))) ∧
      (∀ i, f (inr (Fin.castAdd 2 i)) = e i) ∧ f q = f p + δ}
  have hP : P.ncard = ∑ a, (J.labellings δ R (Fin.snoc (Fin.snoc e a) (a + δ))).ncard := by
    have hu : ∀ A : ZMod 2 → Set (J.Place → ZMod 2), Pairwise (Disjoint on A) →
        (⋃ a, A a).ncard = ∑ a, (A a).ncard := fun A hA => by
      rw [show (⋃ a, A a) = A (0 : ZMod 2) ∪ A 1 from Set.ext fun f => by
          simp only [Set.mem_iUnion, Set.mem_union]
          refine ⟨?_, fun h => h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
          rintro ⟨a, h⟩
          rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
          exacts [.inl h, .inr h],
        Set.ncard_union_eq (hA (by decide : (0 : ZMod 2) ≠ 1))]
      exact (Fin.sum_univ_two fun a : ZMod 2 => (A a).ncard).symm
    rw [← hu _ ?_]
    · congr 1
      ext f
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        refine ⟨f p, h₁, h₂, fun i => ?_⟩
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact h₄
        · rw [Fin.snoc_castSucc]
          refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [Fin.snoc_last]; rfl
          · rw [Fin.snoc_castSucc]; exact h₃ i
      · rintro ⟨a, h₁, h₂, h₃⟩
        refine ⟨h₁, h₂, fun i => ?_, ?_⟩
        · rw [h₃, show Fin.castAdd 2 i = i.castSucc.castSucc from rfl, Fin.snoc_castSucc,
            Fin.snoc_castSucc]
        · have hq : (⟨b + 1, by omega⟩ : Fin (b + 2)) = Fin.last _ := rfl
          have hp : (⟨b, by omega⟩ : Fin (b + 2)) = (Fin.last b).castSucc := rfl
          rw [hq', hp', h₃, h₃, hq, hp, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
    · intro a a' hne
      refine Set.disjoint_left.2 fun f hf hf' => hne ?_
      have h := (hf.2.2 (Fin.last b).castSucc).symm.trans (hf'.2.2 (Fin.last b).castSucc)
      simpa using h
  have hmem : ∀ f ∈ P, f ∘ keepEnds _ ∈ J.joinLastEnds.labellings δ R e := fun f hf =>
    ⟨fun x => potential_joinLastEnds (g := fun _ => δ) hf.1 rfl hf.2.2.2 x,
      hf.2.1, hf.2.2.1⟩
  have hfac : 2 ^ J.joinLastEnds.numFreeCircles =
      2 ^ J.numFreeCircles * 2 ^ (if J.edge p = q then 1 else 0) := pow_add _ _ _
  simp only [labellingCount, ← Finset.mul_sum, ← hP, hfac, mul_assoc]
  refine congrArg (2 ^ J.numFreeCircles * ·) ?_
  have hext : ∀ f g : J.Place → ZMod 2, f ∘ keepEnds _ (b := b) = g ∘ keepEnds _ →
      f p = g p → f q = g q → f = g := by
    intro f g h h' h''
    funext z
    by_cases z = p <;> by_cases z = q
    all_goals first | (subst z; first | exact h' | exact h'') | skip
    obtain ⟨x, rfl⟩ := exists_keepEnds (z := z) ‹_› ‹_›
    exact congrFun h x
  have hinj : Injective (keepEnds J.numCrossings (b := b)) := fun x y h => by
    have := congrArg (dropEnds x) h
    rwa [dropEnds_keepEnds, dropEnds_keepEnds] at this
  -- a labelling of the joined code with given values at the two joined ends
  let extend' (g : (Fin J.numCrossings × Fin 4) ⊕ Fin b → ZMod 2) (u v : ZMod 2) : J.Place → ZMod 2 :=
    Function.extend (keepEnds J.numCrossings) g fun z => if z = p then u else v
  have hk : ∀ g u v x, extend' g u v (keepEnds _ x) = g x := fun g u v x => hinj.extend_apply g _ x
  have hep : ∀ g u v, extend' g u v p = u := fun g u v => by
    simp only [extend']
    rw [extend_apply' _ _ _ fun ⟨x, hx⟩ => hkp x hx, if_pos rfl]
  have heq : ∀ g u v, extend' g u v q = v := fun g u v => by
    simp only [extend']
    rw [extend_apply' _ _ _ fun ⟨x, hx⟩ => hkq x hx, if_neg hpq.symm]
  have hmk : ∀ g : (Fin J.numCrossings × Fin 4) ⊕ Fin b → ZMod 2,
      g ∈ J.joinLastEnds.labellings δ R e → ∀ u, (∀ x, J.edge (keepEnds _ x) = p →
      g x = u + δ) → (∀ x, J.edge (keepEnds _ x) = q → g x = u) →
      extend' g u (u + δ) ∈ P ∧ extend' g u (u + δ) ∘ keepEnds _ = g := by
    rintro g ⟨g₁, g₂, g₃⟩ u hu hv
    set f := extend' g u (u + δ)
    have hadd : ∀ a : ZMod 2, a + δ + δ = a := fun a => by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine ⟨⟨fun z => ?_, fun c => ?_, fun i => ?_, ?_⟩, funext fun x => hk _ _ _ x⟩
    · have hflip : ∀ x, f (J.edge (keepEnds _ x)) = f (keepEnds _ x) + δ := fun x => by
        by_cases h : J.edge (keepEnds _ x) = p
        · simp only [f, h, hep, hk, hu x h, hadd]
        by_cases h' : J.edge (keepEnds _ x) = q
        · simp only [f, h', heq, hk, hv x h']
        obtain ⟨y, hy⟩ := exists_keepEnds h h'
        have : J.joinLastEnds.edge x = y := hinj <| by
          rw [keepEnds_edge_joinLastEnds, throughJoin]
          exact (if_neg h).trans ((if_neg h').trans hy.symm)
        rw [← hy]
        show extend' g u (u + δ) (keepEnds _ y) = extend' g u (u + δ) (keepEnds _ x) + δ
        rw [hk, hk, ← this]
        exact g₁ x
      by_cases h : J.edge z = p
      · by_cases h' : z = q
        · rw [h, h']
          simp only [f, hep, heq, hadd]
        obtain ⟨y, rfl⟩ := exists_keepEnds (fun h'' => J.edge_ne z (by rw [h, hp', h''])) h'
        exact hflip y
      by_cases h' : J.edge z = q
      · by_cases h'' : z = p
        · rw [h', h'']
          simp only [f, hep, heq]
        obtain ⟨y, rfl⟩ := exists_keepEnds h'' (fun h3 => J.edge_ne z (by rw [h', hq', h3]))
        exact hflip y
      obtain ⟨y, hy⟩ := exists_keepEnds h h'
      have := hflip y
      rw [hy, J.edge_edge] at this
      rw [this, hadd]
    · rw [show (fun s => f (inl (c, s))) = fun s => g (inl (c, s)) from
        funext fun s => hk g u _ (inl (c, s))]
      exact g₂ c
    · exact (hk g u _ (inr i)).trans (g₃ i)
    · exact (heq g u _).trans (congrArg (· + δ) (hep g u _).symm)
  by_cases h : J.edge p = q
  · rw [if_pos h, pow_one]
    have hnone : ∀ x, J.edge (keepEnds _ x) ≠ p ∧ J.edge (keepEnds _ x) ≠ q := fun x => by
      refine ⟨fun h' => hkq x ?_, fun h' => hkp x (J.edge.injective (h'.trans h.symm))⟩
      rw [← J.edge_edge (keepEnds _ x), h', h]
    have : P.ncard = (J.joinLastEnds.labellings δ R e ×ˢ (Set.univ : Set (ZMod 2))).ncard :=
      Set.ncard_congr (fun f _ => (f ∘ keepEnds _, f p))
        (fun f hf => ⟨hmem f hf, Set.mem_univ _⟩)
        (fun f g hf hg h => hext f g (congrArg Prod.fst h) (congrArg Prod.snd h)
          (hf.2.2.2.trans ((congrArg (· + δ) (congrArg Prod.snd h : f p = g p)).trans hg.2.2.2.symm)))
        (fun ⟨g, u⟩ ⟨hg, _⟩ => by
          obtain ⟨hf, hf'⟩ := hmk g hg u (fun x h => absurd h (hnone x).1)
            (fun x h => absurd h (hnone x).2)
          exact ⟨_, hf, Prod.ext hf' (hep _ _ _)⟩)
    rw [this, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card, mul_comm]
  · rw [if_neg h, pow_zero, one_mul]
    obtain ⟨xp, hxp⟩ := exists_keepEnds (J.edge_ne p) h
    refine (Set.ncard_congr (fun f _ => f ∘ keepEnds _) hmem
      (fun f g hf hg hfg => ?_) fun g hg => ?_).symm
    · have hfp : f p = g p := by
        have h1 := hf.1 (keepEnds _ xp)
        have h2 := hg.1 (keepEnds _ xp)
        rw [hxp, J.edge_edge] at h1 h2
        rw [h1, h2, ← hxp]
        exact congrArg (· + δ) (congrFun hfg xp)
      exact hext f g hfg hfp (by rw [hf.2.2.2, hg.2.2.2, hfp])
    · have hp₀ : ∀ x, J.edge (keepEnds _ x) = p → g x = g xp + δ + δ := fun x hx => by
        rw [hinj (J.edge.injective (hx.trans (by rw [hxp, J.edge_edge]))), add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
      have hq₀ : ∀ x, J.edge (keepEnds _ x) = q → g x = g xp + δ := fun x hx => by
        have : J.joinLastEnds.edge x = xp := hinj <| by
          rw [keepEnds_edge_joinLastEnds, throughJoin, hxp]
          exact (if_neg fun h' => hpq (h'.symm.trans hx)).trans (if_pos hx)
        have h₁ := hg.1 x
        erw [this] at h₁
        rw [h₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact ⟨_, (hmk g hg (g xp + δ) hp₀ hq₀).1, (hmk g hg (g xp + δ) hp₀ hq₀).2⟩

end Join

section Four

variable (T S : UnorientedVirtualTangleDiagram 4)

/-- A sum of tangles: the values at the two joins are summed over. -/
theorem labellingCount_sum (R : Fin (T.numCrossings + S.numCrossings) → (Fin 4 → ZMod 2) → Prop)
    (e : Fin 4 → ZMod 2) :
    (T.sum S).labellingCount δ R e = ∑ a, ∑ a',
      T.labellingCount δ (R ∘ Fin.castAdd _) ![e 0, a, a', e 3] *
        S.labellingCount δ (R ∘ Fin.natAdd _) ![a + δ, e 1, e 2, a' + δ] := by
  refine (labellingCount_joinLastEnds (J := ((T.juxtapose S).renumberEnds sumOrder).joinLastEnds)
    (R := R) e).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (labellingCount_joinLastEnds (J := (T.juxtapose S).renumberEnds sumOrder)
    (R := R) _).trans (Finset.sum_congr rfl fun a' _ => ?_)
  refine (labellingCount_renumberEnds (D := T.juxtapose S) sumOrder _).trans ?_
  refine (labellingCount_juxtapose T S R _).trans ?_
  congr 2 <;> funext i <;> fin_cases i <;> rfl

/-- The numerator closure joins the two lower ends and the two upper ends. -/
theorem labellingCount_numeratorClosure (R : Fin T.numCrossings → (Fin 4 → ZMod 2) → Prop) :
    (T.joinLastEnds (b := 2)).joinLastEnds.labellingCount δ R Fin.elim0 =
      ∑ a, ∑ a', T.labellingCount δ R ![a, a + δ, a', a' + δ] := by
  refine (labellingCount_joinLastEnds (J := T.joinLastEnds (b := 2)) (R := R) _).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  refine (labellingCount_joinLastEnds (J := T) (R := R) _).trans
    (Finset.sum_congr rfl fun a' _ => ?_)
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A single crossing has at most one labelling: the values at the slots are forced by the
ends. -/
theorem labellingCount_singleCrossing (p : Bool) (R : Fin 1 → (Fin 4 → ZMod 2) → Prop)
    [DecidablePred (R 0)] (e : Fin 4 → ZMod 2) :
    (singleCrossing p).labellingCount δ R e =
      if R 0 (fun s => e (s + if p then 1 else 0) + δ) then 1 else 0 := by
  set k : Fin 4 := if p then 1 else 0
  have hsub : ∀ f ∈ (singleCrossing p).labellings δ R e, ∀ s : Fin 4,
      f (inl ((0 : Fin 1), s)) = e (s + k) + δ := fun f hf s => by
    have h := hf.1 (inl ((0 : Fin 1), s))
    change f (inr (s + k)) = _ at h
    rw [hf.2.2] at h
    rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  show 2 ^ 0 * _ = _
  rw [pow_zero, one_mul]
  split_ifs with h
  · refine Set.ncard_eq_one.2 ⟨Sum.elim (fun x => e (x.2 + k) + δ) e, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨?_, fun c => ?_, fun i => rfl⟩, fun f hf => funext ?_⟩⟩
    · rintro (⟨c, s⟩ | i)
      · show e (s + k) = e (s + k) + δ + δ
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · show e (i - k + k) + δ = e i + δ
        rw [sub_add_cancel]
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h
    · rintro (⟨c, s⟩ | i)
      · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact hsub f hf s
      · exact hf.2.2 i
  · refine Set.ncard_eq_zero (Set.toFinite _) |>.2 (Set.eq_empty_iff_forall_notMem.2 fun f hf => h ?_)
    exact (congrArg (R 0) (funext (hsub f hf))).mp (hf.2.1 (0 : Fin 1))

end Four

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.UnorientedDiagram

/-- The labellings of the slots that two injective maps leave unchanged are counted by the
classes of the two maps. -/
theorem ncard_invariant_eq {α : Type*} [Fintype α] [DecidableEq α] {f g : α → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    {F : α → ZMod 2 | (∀ x, F (f x) = F x) ∧ ∀ x, F (g x) = F x}.ncard =
      2 ^ numClassesUnder f g := by
  classical
  have e : {F : α → ZMod 2 | (∀ x, F (f x) = F x) ∧ ∀ x, F (g x) = F x} ≃
      (Quotient (generatedSetoid f g) → ZMod 2) :=
    { toFun := fun F => Quotient.lift F.1 fun a b h => by
        induction h with
        | rel a b h => rcases h with rfl | rfl; exacts [(F.2.1 a).symm, (F.2.2 a).symm]
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      invFun := fun G => ⟨fun x => G (Quotient.mk'' x),
        fun x => congrArg G (Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))),
        fun x => congrArg G (Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl))))⟩
      left_inv := fun F => rfl
      right_inv := fun G => funext fun q => Quotient.inductionOn' q fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_fun, numClassesUnder_eq_card_quotient hf hg,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]

end Canon.UnorientedDiagram

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

/-- Without change along edges, and with the rule that a map of the slots leaves the values at
each crossing unchanged, labellings of a closed code count the classes of the edges and that
map. -/
theorem labellingCount_toUnorientedDiagram (D : UnorientedVirtualTangleDiagram 0)
    (R : Fin D.numCrossings → (Fin 4 → ZMod 2) → Prop) {g : Fin 4 → Fin D.numCrossings → Fin 4}
    (hg : ∀ c, Function.Injective fun s => g s c)
    (hR : ∀ c v, R c v ↔ ∀ s, v (g s c) = v s) :
    D.labellingCount 0 R Fin.elim0 =
      2 ^ (numClassesUnder D.toUnorientedDiagram.edge
        (fun x : Fin D.numCrossings × Fin 4 => ((x.1, g x.2 x.1) : Fin D.numCrossings × Fin 4)) +
        D.numFreeCircles) := by
  have hinj : Function.Injective
      fun x : Fin D.numCrossings × Fin 4 => ((x.1, g x.2 x.1) : Fin D.numCrossings × Fin 4) := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [hg c h]
  have hedge : ∀ x, D.edge (inl x) = inl (D.toUnorientedDiagram.edge x) := fun x => by
    show _ = inl (Equiv.sumEmpty _ _ (D.edge (inl x)))
    rcases D.edge (inl x) with y | i
    exacts [rfl, i.elim0]
  rw [pow_add, mul_comm, labellingCount]
  refine congrArg (2 ^ D.numFreeCircles * ·) ?_
  refine Eq.trans ?_ (UnorientedDiagram.ncard_invariant_eq D.toUnorientedDiagram.edge.injective hinj)
  refine Set.ncard_congr (fun f _ x => f (inl x)) ?_ ?_ ?_
  · rintro f ⟨h₁, h₂, -⟩
    exact ⟨fun x => (congrArg f (hedge x)).symm.trans ((h₁ _).trans (add_zero _)), fun x => (hR x.1 _).1 (h₂ x.1) x.2⟩
  · intro f f' _ _ h
    funext x
    rcases x with x | i
    exacts [congrFun h x, i.elim0]
  · rintro F ⟨F₁, F₂⟩
    refine ⟨Sum.elim F fun i => i.elim0, ⟨?_, fun c => (hR c _).2 fun s => F₂ (c, s),
      fun i => i.elim0⟩, rfl⟩
    rintro (x | i)
    · exact (congrArg (Sum.elim F _) (hedge x)).trans ((F₁ x).trans (add_zero _).symm)
    · exact i.elim0

end Canon.UnorientedVirtualTangleDiagram
