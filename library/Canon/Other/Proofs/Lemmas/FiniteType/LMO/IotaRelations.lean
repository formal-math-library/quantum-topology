import Canon.Other.Proofs.FiniteType.LMO.IotaDiagram
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Forest

/-!
# Replacing solid circles respects the relations

The value of `ι_n` on a diagram is invariant under isomorphisms, by the rotation invariance of
the forests, respects AS and IHX, and respects STU by the STU property of the forests
(Le, Murakami and Ohtsuki, after Proposition 2.8).
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram LeggedGraph

variable {k : ℕ}

namespace JacobiDiagram

variable (D : JacobiDiagram (Skeleton.circles k) Empty)

/-- The edges of the dashed graph are those of the diagram. -/
theorem skeletonGraph_mate (a : D.Ends) :
    D.skeletonGraph.mate (D.skeletonPorts a) = D.skeletonPorts (D.mate a) := by
  simp [skeletonGraph, Equiv.permCongr_apply]

/-- An end at a vertex stays. -/
@[simp] theorem skeletonPorts_inl (q : Fin D.numVertices × Fin 3) :
    D.skeletonPorts (.inl q) = .inl q := rfl

/-- A point on a circle becomes a leg. -/
@[simp] theorem skeletonPorts_point (i : Fin k) (p : Fin (D.numPoints (.inl i))) :
    D.skeletonPorts (.inr (.inl ⟨.inl i, p⟩)) = .inr ⟨i, p⟩ := rfl

/-- The ends are the vertex ends and the points on the circles. -/
theorem ends_cases {motive : D.Ends → Prop} (vertex : ∀ q, motive (.inl q))
    (point : ∀ i p, motive (.inr (.inl ⟨.inl i, p⟩))) : ∀ a, motive a := by
  rintro (q | ⟨i | i, p⟩ | j)
  · exact vertex q
  · exact point i p
  · exact i.elim0
  · exact (D.colour j).elim

/-- Moving ends at vertices moves those of the dashed graph. -/
theorem skeletonGraph_rewire (g : Equiv.Perm D.Ends) (g₀ : Equiv.Perm (Fin D.numVertices × Fin 3))
    (hg : ∀ q, g (.inl q) = .inl (g₀ q)) (hg' : ∀ x, g (.inr x) = .inr x) :
    (D.rewire g).skeletonGraph = D.skeletonGraph.rewire g₀ := by
  refine eq_of_mate fun p => ?_
  obtain ⟨q, rfl⟩ := (g₀.sumCongr (Equiv.refl _)).surjective p
  obtain ⟨a, rfl⟩ := D.skeletonPorts.surjective q
  have key : ∀ b, g₀.sumCongr (Equiv.refl _) (D.skeletonPorts b) =
      (D.rewire g).skeletonPorts (g b) := by
    rintro (q | x)
    · rw [hg]; rfl
    · rw [hg']; rfl
  refine Eq.trans ?_ (map_mate _ D.skeletonGraph _).symm
  refine (congrArg _ (key a)).trans (((D.rewire g).skeletonGraph_mate (g a)).trans ?_)
  rw [skeletonGraph_mate]
  exact (congrArg _ (by simp [JacobiDiagram.rewire])).trans (key (D.mate a)).symm

/-- Exchanging two points renames two legs of the dashed graph. -/
theorem skeletonGraph_swapPoints (i : Fin k) (p : ℕ) (hp : p + 1 < D.numPoints (.inl i)) :
    (D.swapPoints (.inl i) p hp).skeletonGraph = D.skeletonGraph.mapLegs
      (Equiv.swap ⟨i, ⟨p, Nat.lt_of_succ_lt hp⟩⟩ ⟨i, ⟨p + 1, hp⟩⟩) := by
  set g := Equiv.swap (pointEnd (.inl i) ⟨p, Nat.lt_of_succ_lt hp⟩ : D.Ends)
    (pointEnd (.inl i) ⟨p + 1, hp⟩)
  refine eq_of_mate fun x => ?_
  obtain ⟨y, rfl⟩ := ((Equiv.refl (Fin D.numVertices × Fin 3)).sumCongr
    (Equiv.swap (⟨i, ⟨p, Nat.lt_of_succ_lt hp⟩⟩ : Σ i, Fin (D.numPoints (.inl i)))
      ⟨i, ⟨p + 1, hp⟩⟩)).surjective x
  obtain ⟨a, rfl⟩ := D.skeletonPorts.surjective y
  have key : ∀ b, (Equiv.refl (Fin D.numVertices × Fin 3)).sumCongr
      (Equiv.swap (⟨i, ⟨p, Nat.lt_of_succ_lt hp⟩⟩ : Σ i, Fin (D.numPoints (.inl i)))
        ⟨i, ⟨p + 1, hp⟩⟩) (D.skeletonPorts b) = D.skeletonPorts (g b) := by
    intro b
    refine Eq.trans ?_ (D.skeletonPorts.injective.swap_apply _ _ b)
    simp only [pointEnd]
    generalize D.skeletonPorts b = c
    rcases c with q | l
    · exact (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr).symm
    · exact (Sum.inr_injective.swap_apply _ _ l).symm
  refine Eq.trans ?_ (map_mate _ D.skeletonGraph _).symm
  refine (congrArg _ (key a)).trans
    (((D.swapPoints (.inl i) p hp).skeletonGraph_mate (g a)).trans ?_)
  rw [skeletonGraph_mate]
  exact (congrArg _ (by simp [g, swapPoints, JacobiDiagram.rewire])).trans (key (D.mate a)).symm

end JacobiDiagram

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- A forest on legs numbered otherwise. -/
theorem forest_cast {m m' : ℕ} (h : m = m') :
    forest R n m' = mapLegsCls R (finCongr h) (forest R n m) := by
  subst h
  exact (mapLegsCls_refl _).symm

/-- Forests are invariant under all rotations. -/
theorem forest_rotate_pow (m r : ℕ) :
    mapLegsCls R (finRotate m ^ r) (forest R n m) = forest R n m := by
  induction r with
  | zero => exact mapLegsCls_refl _
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_def, ← mapLegsCls_trans, ih, forest_rotate]

/-- The legs when `p` is put back among `M'` numbered legs. -/
def insertPoint {M M' : ℕ} (hM : M' + 1 = M) (p : ℕ) (hp : p < M) : Fin M' ⊕ Fin 1 ≃ Fin M where
  toFun := Sum.elim (fun j => ⟨if (j : ℕ) < p then j else j + 1, by split_ifs <;> omega⟩)
    fun _ => ⟨p, hp⟩
  invFun l := if h : (l : ℕ) = p then .inr 0
    else .inl ⟨if (l : ℕ) < p then l else l - 1, by split_ifs <;> omega⟩
  left_inv := by
    rintro (j | j)
    · refine (dif_neg (show ¬ (if (j : ℕ) < p then (j : ℕ) else j + 1) = p by
        split_ifs <;> omega)).trans ?_
      exact congrArg Sum.inl (Fin.ext (by simp only [Sum.elim_inl]; split_ifs <;> omega))
    · simp [Subsingleton.elim j 0]
  right_inv l := by
    by_cases h : (l : ℕ) = p
    · simp [← h]
    · simp only [dif_neg h, Sum.elim_inl]
      exact Fin.ext (by simp only; split_ifs <;> omega)

/-- STU for forests, on legs numbered in any bound. -/
theorem forest_stu_insertPoint {M M' : ℕ} (hM : M' + 1 = M) (p : ℕ) (hp : p + 1 < M) :
    forest R n M - mapLegsCls R (Equiv.swap ⟨p, Nat.lt_of_succ_lt hp⟩ ⟨p + 1, hp⟩)
        (forest R n M) =
      mapLegsCls R (insertPoint hM p (Nat.lt_of_succ_lt hp))
        (attachCls R (⟨p, by omega⟩ : Fin M') (forest R n M')) := by
  subst hM
  obtain ⟨q, rfl⟩ : ∃ q, M' = q + 1 := ⟨M' - 1, by omega⟩
  have h := forest_stu (R := R) n q (⟨p, by omega⟩ : Fin (q + 1))
  rw [graftCls_apply] at h
  refine (Eq.trans ?_ h).trans ?_
  · rfl
  · congr 2
    refine Equiv.ext ?_
    rintro (j | j)
    · refine Fin.ext ?_
      simp [insertPoint, graftEquiv, Fin.succAbove, Fin.lt_def]
      split_ifs <;> rfl
    · rfl

variable (R n) in
/-- The value on one diagram when a circle without vertices formed on joining counts as `q`. -/
def joinForests (q : R) (D : JacobiDiagram (Skeleton.circles k) Empty) : TrivalentSpace R :=
  TrivalentSpace.ofLegged (pairCls q (cls R D.skeletonGraph)
    (circleForests R n fun i => D.numPoints (.inl i)))

variable (q : R)

/-- The value on a diagram does not change under isomorphisms. -/
theorem joinForests_iso {D D' : JacobiDiagram (Skeleton.circles k) Empty} (e : D.Iso D') :
    joinForests R n q D = joinForests R n q D' := by
  have hm : ∀ i, D.numPoints (.inl i) = D'.numPoints (.inl i) :=
    fun i => congrFun e.numPoints_eq _
  set π : (Σ i : Fin k, Fin (D.numPoints (.inl i))) ≃ Σ i : Fin k, Fin (D'.numPoints (.inl i)) :=
    Equiv.sigmaCongrRight fun i => (e.pointPerm (.inl i)).trans (finCongr (hm i))
  have key : D'.skeletonGraph =
      (D.skeletonGraph.rewire (rotateVertices e.vertexEquiv e.rotation)).mapLegs π := by
    rw [← map_sumCongr]
    refine eq_of_mate fun p => ?_
    obtain ⟨q, rfl⟩ := ((rotateVertices e.vertexEquiv e.rotation).sumCongr π).surjective p
    obtain ⟨a, rfl⟩ := D.skeletonPorts.surjective q
    have hrel : ∀ b, (rotateVertices e.vertexEquiv e.rotation).sumCongr π (D.skeletonPorts b) =
        D'.skeletonPorts (relabelEnd e.vertexEquiv e.rotation e.numPoints_eq
          (fun x => e.pointPerm x) e.legEquiv b) := by
      intro b
      induction b using D.ends_cases with
      | vertex q => rfl
      | point i p => rfl
    rw [map_mate, skeletonGraph_mate, hrel, hrel, skeletonGraph_mate, e.mate_comm]
  have hF : circleForests R n (fun i => D'.numPoints (.inl i)) =
      mapLegsCls R π (circleForests R n fun i => D.numPoints (.inl i)) := by
    rw [circleForests, circleForests, ← familyCls_mapLegsCls]
    refine congrArg _ (funext fun i => ?_)
    obtain ⟨r, hr⟩ := e.isRenumbering.1 i
    rw [← mapLegsCls_trans, hr, forest_rotate_pow, ← forest_cast]
  rw [joinForests, joinForests, key, hF, ← mapLegsCls_cls, pairCls_mapLegsCls,
    cls_rotateVertices]

/-- The value respects AS. -/
theorem joinForests_flip (D : JacobiDiagram (Skeleton.circles k) Empty)
    (w : Fin D.numVertices) : joinForests R n q D + joinForests R n q (D.flipVertex w) = 0 := by
  classical
  have key : (D.flipVertex w).skeletonGraph =
      D.skeletonGraph.rewire (atVertex w (Equiv.swap 1 2)) := by
    refine D.skeletonGraph_rewire _ _ (fun q => ?_)
      fun x => Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
    obtain ⟨v, i⟩ := q
    by_cases hv : v = w
    · subst hv
      simp only [atVertex, Equiv.prodCongrRight_apply, if_true]
      exact Function.Injective.swap_apply (f := fun i => (.inl (v, i) : D.Ends))
        (fun a b e => congrArg Prod.snd (Sum.inl.inj e)) 1 2 i
    · simp [atVertex, hv, Equiv.swap_apply_of_ne_of_ne]
  have : cls R (D.flipVertex w).skeletonGraph = -cls R D.skeletonGraph := by
    rw [key]
    exact (cls_atVertex _ w _).trans
      (by rw [show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 by decide]; simp; rfl)
  refine Eq.trans ?_ (add_neg_cancel (joinForests R n q D))
  rw [joinForests, joinForests, ← map_neg, ← LinearMap.neg_apply, ← map_neg, ← this]
  rfl

/-- The value respects IHX. -/
theorem joinForests_ihx (D : JacobiDiagram (Skeleton.circles k) Empty) (u : Fin D.numVertices)
    (i : Fin 3) (w : Fin D.numVertices) (j : Fin 3) (huw : u ≠ w)
    (he : D.mate (vertexEnd u i) = vertexEnd w j) :
    joinForests R n q D + joinForests R n q (D.rewire (D.ihxCycle u i w j)) +
      joinForests R n q (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0 := by
  classical
  set c : Equiv.Perm (Fin D.numVertices × Fin 3) :=
    Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)
  have hc : ∀ q, D.ihxCycle u i w j (.inl q) = .inl (c q) := fun q => by
    simp only [ihxCycle, c, Equiv.Perm.mul_apply]
    rw [← Sum.inl_injective.swap_apply, ← Sum.inl_injective.swap_apply]
  have hc' : ∀ x, D.ihxCycle u i w j (.inr x) = .inr x := fun x => by
    simp [ihxCycle, Equiv.swap_apply_of_ne_of_ne]
  have h₁ := D.skeletonGraph_rewire _ c hc hc'
  have h₂ : (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)).skeletonGraph =
      (D.skeletonGraph.rewire c).rewire c := by
    rw [rewire_rewire]
    exact D.skeletonGraph_rewire _ _ (fun q => by rw [Equiv.Perm.mul_apply, hc, hc]; rfl)
      fun x => by rw [Equiv.Perm.mul_apply, hc', hc']
  have hm : D.skeletonGraph.mate (.inl (u, i)) = .inl (w, j) :=
    (D.skeletonGraph_mate (vertexEnd u i)).trans (congrArg _ he)
  have h := cls_ihx_at (R := R) D.skeletonGraph u i w j huw hm
  simp only [joinForests]
  rw [← map_add, ← map_add]
  refine (congrArg _ ?_).trans (map_zero _)
  rw [show cls R (D.rewire (D.ihxCycle u i w j)).skeletonGraph = cls R (D.skeletonGraph.rewire c)
      from congrArg (cls R) h₁, show cls R (D.rewire (D.ihxCycle u i w j *
        D.ihxCycle u i w j)).skeletonGraph = cls R ((D.skeletonGraph.rewire c).rewire c) from
      congrArg (cls R) h₂]
  refine Eq.trans ?_ ((congrArg (fun z => pairCls q z
    (circleForests R n fun i => D.numPoints (.inl i))) h).trans (LinearMap.map_zero₂ _ _))
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  rfl

/-- The value respects STU. -/
theorem joinForests_stu (T : JacobiDiagram (Skeleton.circles k) Empty) (x : Fin k) (p : ℕ)
    (hp : p + 1 < T.numPoints (.inl x)) :
    joinForests R n q (T.mergePoints (.inl x) p hp) - joinForests R n q T +
      joinForests R n q (T.swapPoints (.inl x) p hp) = 0 := by
  classical
  set S := T.mergePoints (.inl x) p hp
  set m : Fin k → ℕ := fun i => T.numPoints (.inl i)
  set m' : Fin k → ℕ := fun i => S.numPoints (.inl i)
  have hm : ∀ i, m' i = if i = x then m i - 1 else m i := fun i => by
    by_cases h : i = x <;> simp [m', m, S, mergePoints, ofBijection, h]
  have hpx : p + 1 < m x := hp
  have hx : m' x + 1 = m x := by rw [hm, if_pos rfl]; omega
  have hp' : p < m' x := by omega
  have hne : ∀ i, i ≠ x → m' i = m i := fun i h => by rw [hm, if_neg h]
  set a : Σ i, Fin (m i) := ⟨x, ⟨p, Nat.lt_of_succ_lt hp⟩⟩
  set c : Σ i, Fin (m i) := ⟨x, ⟨p + 1, hp⟩⟩
  have hac : a ≠ c := fun h => by
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    simp at this
  set E : (Σ i, Fin (m' i)) ⊕ Fin 1 → Σ i, Fin (m i) := Sum.elim
    (fun y => if h : y.1 = x then ⟨x, insertPoint hx p (Nat.lt_of_succ_lt hp) (.inl (h ▸ y.2))⟩
      else ⟨y.1, finCongr (hne y.1 h) y.2⟩) fun _ => a
  have hEx : ∀ l, E (.inl ⟨x, l⟩) = ⟨x, insertPoint hx p (Nat.lt_of_succ_lt hp) (.inl l)⟩ :=
    fun l => by simp [E]
  have hEne : ∀ i (h : i ≠ x) l, E (.inl ⟨i, l⟩) = ⟨i, finCongr (hne i h) l⟩ :=
    fun i h l => by simp [E, h]
  have hE : Function.Bijective E := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, l⟩
      by_cases h : i = x
      · subst h
        obtain ⟨(j | j), rfl⟩ := (insertPoint hx p (Nat.lt_of_succ_lt hp)).surjective l
        · exact ⟨.inl ⟨i, j⟩, hEx j⟩
        · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inl ⟨i, finCongr (hne i h).symm l⟩, by rw [hEne i h]; simp⟩
    · simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ x),
        Finset.sum_congr rfl fun i hi => hne i (Finset.ne_of_mem_erase hi), add_assoc, hx]
  set E₁ := Equiv.ofBijective E hE
  have hna : ∀ y, E (.inl y) ≠ a := fun y h => by
    have := @hE.1 (.inl y) (.inr 0) h
    simp at this
  have hbij : Function.Bijective
      (fun y => (⟨E (.inl y), hna y⟩ : {l : Σ i, Fin (m i) // l ≠ a})) := by
    refine ⟨fun y y' h => Sum.inl_injective (hE.1 (congrArg Subtype.val h)), fun l => ?_⟩
    obtain ⟨(y | j), hy⟩ := hE.2 l.1
    · exact ⟨y, Subtype.ext hy⟩
    · exact absurd hy.symm l.2
  set E₂ : (Σ i, Fin (m' i)) ≃ {l : Σ i, Fin (m i) // l ≠ a} := Equiv.ofBijective _ hbij
  -- the merged diagram has the two legs on a new vertex
  have hS : S.skeletonGraph = ((T.skeletonGraph.fuseLegs hac).mapLegs E₂.symm).mapVertices
      finSumFinEquiv := by
    rw [mapVertices, LeggedGraph.rewire, mapLegs, map_map, fuseLegs, map_map]
    refine eq_of_mate fun z => ?_
    set M := ((Equiv.refl ((Fin T.numVertices ⊕ Fin 1) × Fin 3)).sumCongr E₂.symm).trans
      ((finSumFinEquiv.prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.refl _))
    set P := (T.skeletonPorts.sumCongr (Equiv.refl (Fin 2))).trans (Equiv.sumAssoc _ _ _)
    obtain ⟨w, rfl⟩ := ((joinPorts hac).trans M).surjective z
    obtain ⟨e, rfl⟩ := P.surjective w
    have hJa : joinPorts (V := Fin T.numVertices) hac (.inr (.inl a)) = .inl (.inr 0, 2) :=
      dif_pos rfl
    have hJc : joinPorts (V := Fin T.numVertices) hac (.inr (.inl c)) = .inl (.inr 0, 1) :=
      (dif_neg hac.symm).trans (if_pos rfl)
    have hJo : ∀ l (na : l ≠ a), l ≠ c →
        joinPorts (V := Fin T.numVertices) hac (.inr (.inl l)) = .inr ⟨l, na⟩ :=
      fun l na nc => (dif_neg na).trans (if_neg nc)
    have hleg : ∀ (l : {l : Σ i, Fin (m i) // l ≠ a}) (y : Σ i, Fin (m' i)),
        (l : Σ i, Fin (m i)) = E (.inl y) → E₂.symm l = y := fun l y h =>
      E₂.symm_apply_eq.2 (Subtype.ext h)
    have key : ∀ e : T.Ends ⊕ Fin 2, M (joinPorts hac (P e)) =
        S.skeletonPorts (T.mergeEnd (.inl x) p hp e) := by
      rintro (a' | j)
      · induction a' using T.ends_cases with
        | vertex q => exact congrArg Sum.inl (Prod.ext (Fin.ext rfl) rfl)
        | point i l =>
          by_cases h1 : (Sum.inl i : (Skeleton.circles k).Component) = .inl x ∧ (l : ℕ) = p
          · obtain ⟨hi, hl⟩ := h1
            obtain rfl := Sum.inl.inj hi
            obtain rfl : l = ⟨p, Nat.lt_of_succ_lt hp⟩ := Fin.ext hl
            refine (congrArg M hJa).trans
              (Eq.trans ?_ (congrArg S.skeletonPorts (dif_pos ⟨rfl, rfl⟩)).symm)
            exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp; rfl)) rfl)
          by_cases h2 : (Sum.inl i : (Skeleton.circles k).Component) = .inl x ∧ (l : ℕ) = p + 1
          · obtain ⟨hi, hl⟩ := h2
            obtain rfl := Sum.inl.inj hi
            obtain rfl : l = ⟨p + 1, hp⟩ := Fin.ext hl
            refine (congrArg M hJc).trans
              (Eq.trans ?_ (congrArg S.skeletonPorts ((dif_neg h1).trans
                  (dif_pos ⟨rfl, rfl⟩))).symm)
            exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp; rfl)) rfl)
          have na : (⟨i, l⟩ : Σ i, Fin (m i)) ≠ a := fun h => h1 (by
            obtain ⟨hi, hl⟩ := Sigma.mk.inj_iff.1 h
            subst hi
            exact ⟨rfl, congrArg Fin.val (eq_of_heq hl)⟩)
          have nc : (⟨i, l⟩ : Σ i, Fin (m i)) ≠ c := fun h => h2 (by
            obtain ⟨hi, hl⟩ := Sigma.mk.inj_iff.1 h
            subst hi
            exact ⟨rfl, congrArg Fin.val (eq_of_heq hl)⟩)
          refine (congrArg M (hJo _ na nc)).trans
            (Eq.trans ?_ (congrArg S.skeletonPorts ((dif_neg h1).trans (dif_neg h2))).symm)
          refine congrArg Sum.inr (hleg _ ⟨i, _⟩ ?_)
          by_cases hi : i = x
          · subst hi
            refine Eq.trans ?_ (hEx _).symm
            refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
            have h1' : (l : ℕ) ≠ p := fun e => h1 ⟨rfl, e⟩
            have h2' : (l : ℕ) ≠ p + 1 := fun e => h2 ⟨rfl, e⟩
            simp only [insertPoint, Equiv.coe_fn_mk, true_and]
            show (l : ℕ) = if (if p + 1 < (l : ℕ) then (l : ℕ) - 1 else l) < p
              then (if p + 1 < (l : ℕ) then (l : ℕ) - 1 else l)
              else (if p + 1 < (l : ℕ) then (l : ℕ) - 1 else l) + 1
            split_ifs <;> omega
          · refine Eq.trans ?_ (hEne i hi _).symm
            refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
            simp [hi]; rfl
      · fin_cases j
        · exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp; rfl)) rfl)
        · refine congrArg Sum.inr (hleg ⟨c, hac.symm⟩ ⟨x, ⟨p, hp'⟩⟩ ?_)
          refine Eq.trans ?_ (hEx _).symm
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (show p + 1 =
            if p < p then p else p + 1 by simp)))
    have hmate : S.mate (T.mergeEnd (.inl x) p hp e) =
        T.mergeEnd (.inl x) p hp (e.map T.mate Fin.rev) :=
      congrArg (fun e => T.mergeEnd (.inl x) p hp (Sum.map T.mate Fin.rev e))
        (Fintype.leftInverse_bijInv _ e)
    have hadd : T.skeletonGraph.addEdge.mate (P e) = P (e.map T.mate Fin.rev) := by
      rcases e with e | j <;> simp [P, addEdge, Equiv.permCongr_apply, skeletonGraph_mate]
    refine Eq.trans ?_ (map_mate _ _ _).symm
    exact (congrArg _ (key e)).trans ((S.skeletonGraph_mate _).trans
      ((congrArg S.skeletonPorts hmate).trans ((key _).symm.trans
          (congrArg (fun z => M (joinPorts hac z)) hadd.symm))))
  -- exchanging the two points renames the two legs
  set τ := Equiv.swap a c
  set f : ∀ i, LeggedSpace R (Fin (m i)) := fun i => forest R n (m i)
  set f' := Function.update f x (mapLegsCls R
    (Equiv.swap ⟨p, Nat.lt_of_succ_lt hp⟩ ⟨p + 1, hp⟩) (f x))
  set g := Function.update f x (f x - f' x)
  have hτ : mapLegsCls R τ (circleForests R n m) = familyCls R (fun i => Fin (m i)) f' := by
    set π : ∀ i, Equiv.Perm (Fin (m i)) := Function.update (fun i => Equiv.refl (Fin (m i))) x
      (Equiv.swap ⟨p, Nat.lt_of_succ_lt hp⟩ ⟨p + 1, hp⟩)
    have hπ : f' = fun i => mapLegsCls R (π i) (f i) := funext fun i => by
      by_cases h : i = x
      · subst h; simp [f', π]
      · simp [f', π, h, mapLegsCls_refl]
    rw [hπ, circleForests, familyCls_mapLegsCls]
    refine congrArg (fun e => mapLegsCls R e _) (Equiv.ext ?_)
    rintro ⟨i, l⟩
    by_cases h : i = x
    · subst h
      simp only [τ, a, c, π, Equiv.sigmaCongrRight_apply, Function.update_self]
      exact (sigma_mk_injective (β := fun i => Fin (m i))).swap_apply _ _ l
    · simp only [τ, π, Equiv.sigmaCongrRight_apply, Function.update_of_ne h, Equiv.refl_apply]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => h (congrArg Sigma.fst e))
        (fun e => h (congrArg Sigma.fst e))
  have hsub : familyCls R (fun i => Fin (m i)) g = circleForests R n m -
      mapLegsCls R τ (circleForests R n m) := by
    rw [hτ, circleForests]
    exact familyCls_sub _ f f' g x (by simp [g]) (fun i h => by simp [g, h])
      fun i h => by simp [g, f', h]
  have hgraft : familyCls R (fun i => Fin (m i)) g = mapLegsCls R E₁
      (attachCls R ⟨x, (⟨p, hp'⟩ : Fin (m' x))⟩ (circleForests R n m')) := by
    refine familyCls_attach (fun i => Fin (m' i)) (fun i => Fin (m i)) _ g x _
      (insertPoint hx p (Nat.lt_of_succ_lt hp)) (fun i h => finCongr (hne i h)) E₁ ?_
      (fun i h => ?_) hEx (fun j => ?_) hEne
    · simpa [g, f', f] using forest_stu_insertPoint hx p hp
    · simpa [g, f, h] using forest_cast (hne i h)
    · rw [Subsingleton.elim j 0]; rfl
  have hUeq : joinForests R n q (T.swapPoints (.inl x) p hp) = TrivalentSpace.ofLegged
      (pairCls q (cls R T.skeletonGraph) (mapLegsCls R τ (circleForests R n m))) := by
    rw [joinForests, skeletonGraph_swapPoints]
    refine congrArg TrivalentSpace.ofLegged ?_
    refine Eq.trans ?_ (congrArg (pairCls q (cls R T.skeletonGraph))
      (congrArg (fun e => mapLegsCls R e (circleForests R n m)) (Equiv.symm_swap a c)))
    exact (congrArg (fun z => pairCls q z (circleForests R n m))
      (mapLegsCls_cls (R := R) τ T.skeletonGraph).symm).trans (pairCls_mapLegsCls_left _ τ _ _)
  have hSeq : joinForests R n q S = TrivalentSpace.ofLegged (pairCls q
      (cls R T.skeletonGraph) (familyCls R (fun i => Fin (m i)) g)) := by
    rw [joinForests]
    refine congrArg _ ?_
    suffices key : ∀ G : LeggedGraph (Fin (T.numVertices + 1)) (Σ i, Fin (m' i)),
        G = ((T.skeletonGraph.fuseLegs hac).mapLegs E₂.symm).mapVertices finSumFinEquiv →
          pairCls q (cls R G) (circleForests R n m') =
            pairCls q (cls R T.skeletonGraph) (familyCls R (fun i => Fin (m i)) g) from
      key _ hS
    rintro G rfl
    rw [cls_mapVertices, ← mapLegsCls_cls, ← fuseLegsCls_cls, pairCls_mapLegsCls_left,
      pairCls_fuseLegsCls, hgraft, Equiv.symm_symm]
    refine congrArg _ ?_
    have hc : (⟨c, hac.symm⟩ : {l // l ≠ a}) =
        E₂ ⟨x, (⟨p, hp'⟩ : Fin (m' x))⟩ := by
      refine Subtype.ext ?_
      show c = E (.inl _)
      rw [hEx]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [insertPoint]; rfl)))
    rw [hc, attachCls_mapLegs, mapLegsCls_trans]
    refine congrArg (fun e => mapLegsCls R e _) (Equiv.ext ?_)
    rintro (y | j)
    · rfl
    · rw [Subsingleton.elim j 0]; rfl
  rw [hSeq, hUeq, hsub, joinForests, map_sub, map_sub]
  abel

/-- The values on diagrams give zero on every relation. -/
theorem joinForests_relations
    (r : {_D : JacobiDiagram (Skeleton.circles k) Empty // True} →₀ R)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations R) :
    Finsupp.linearCombination R (fun D => joinForests R n q D.1) r = 0 := by
  have h : Finsupp.linearCombination R (joinForests R n q) (r.mapDomain Subtype.val) =
      Finsupp.linearCombination R (fun D => joinForests R n q D.1) r :=
    Finsupp.linearCombination_mapDomain R _ r
  rw [← h]
  rcases hr with ((⟨D, D', ⟨e⟩, hr⟩ | ⟨D, w, hr⟩) | ⟨D, u, i, w, j, huw, he, hr⟩) |
    ⟨T, x, p, hp, hr⟩ <;> rw [hr]
  · simp [joinForests_iso q e]
  · simpa using joinForests_flip q D w
  · simpa using joinForests_ihx q D u i w j huw he
  · rcases x with x | x
    · simpa using joinForests_stu q T x p hp
    · exact x.elim0

/-- The value of `ι_n` does not change under isomorphisms. -/
theorem iotaDiagram_iso {D D' : JacobiDiagram (Skeleton.circles k) Empty} (e : D.Iso D') :
    iotaDiagram R n D = iotaDiagram R n D' :=
  joinForests_iso _ e

/-- The value of `ι_n` respects AS. -/
theorem iotaDiagram_flip (D : JacobiDiagram (Skeleton.circles k) Empty)
    (w : Fin D.numVertices) : iotaDiagram R n D + iotaDiagram R n (D.flipVertex w) = 0 :=
  joinForests_flip _ D w

/-- The value of `ι_n` respects IHX. -/
theorem iotaDiagram_ihx (D : JacobiDiagram (Skeleton.circles k) Empty) (u : Fin D.numVertices)
    (i : Fin 3) (w : Fin D.numVertices) (j : Fin 3) (huw : u ≠ w)
    (he : D.mate (vertexEnd u i) = vertexEnd w j) :
    iotaDiagram R n D + iotaDiagram R n (D.rewire (D.ihxCycle u i w j)) +
      iotaDiagram R n (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0 :=
  joinForests_ihx _ D u i w j huw he

/-- The value of `ι_n` respects STU. -/
theorem iotaDiagram_stu (T : JacobiDiagram (Skeleton.circles k) Empty) (x : Fin k) (p : ℕ)
    (hp : p + 1 < T.numPoints (.inl x)) :
    iotaDiagram R n (T.mergePoints (.inl x) p hp) - iotaDiagram R n T +
      iotaDiagram R n (T.swapPoints (.inl x) p hp) = 0 :=
  joinForests_stu _ T x p hp

/-- The values of `ι_n` on diagrams give zero on every relation. -/
theorem iotaDiagram_relations
    (r : {_D : JacobiDiagram (Skeleton.circles k) Empty // True} →₀ R)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations R) :
    Finsupp.linearCombination R (fun D => iotaDiagram R n D.1) r = 0 :=
  joinForests_relations _ r hr

end LMO

end Canon.FiniteType
