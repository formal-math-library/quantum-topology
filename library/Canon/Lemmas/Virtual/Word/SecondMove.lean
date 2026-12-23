/-
The second moves of signed Gauss codes come from moves of virtual link diagrams.
-/
import Canon.Lemmas.SharedLemmas.Bridges.CodeRealisation
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.InsertBigon
import Canon.Lemmas.Virtual.Arrow.Neighbours
import Canon.Lemmas.Virtual.Word.Marked

/-!
# Second moves of codes come from diagrams

Let the crossings `x` and `y` bound a bigon of a signed Gauss code.  In a diagram with this code
they are made virtual, and beside `x` the two strands are pushed across each other.  This is a
second Reidemeister move, and the diagram after it has the code as well: the two new crossings have
taken the places of `x` and `y`.

## Main results

* `Virtual.exists_diagramCode_marked`: classical crossings that are made virtual leave the code.
* `Virtual.exists_cornerBigon`: two strands pushed across each other beside a crossing.
* `Virtual.exists_equivalent_of_isBigon`: the second moves of codes come from diagrams.
-/

open Diagram Reidemeister

namespace Virtual

variable {C : Type*} {P : PD} {o : P.Orientation} {V V₁ : P.Crossing → Bool}

/-- The code of a diagram with virtual crossings does not depend on the over strands there. -/
theorem embeds_diagramCode_marked :
    (Arrow.diagramCode (marked P o V)).Embeds ((gaussOfPD P o).classicalCode V) id := by
  refine embeds_classicalCode_of_erase (P := (marked P o V).code) (Q := P) (f := id)
    (r := fun _ => 0) (cs := []) (cs' := []) List.nodup_nil Function.injective_id
    (fun b => iff_of_false List.not_mem_nil fun h => h b rfl) rfl (fun x i => ?_) (fun _ => rfl)
    (fun x i hx => ?_) (fun x i => ?_) List.nodup_nil fun x => by simp
  · rw [add_zero, add_zero]
    rfl
  · rw [add_zero]
    exact (marked_isOver (D := P) (o := o) (V := V) hx i).symm
  · rw [add_zero]
    rfl

/-- Classical crossings that are made virtual are removed from the code. -/
theorem exists_diagramCode_marked {cs : List {c : P.Crossing // V c = false}} (hcs : cs.Nodup)
    (hV : ∀ c, V₁ c = true ↔ V c = true ∨ c ∈ cs.map Subtype.val) {A : GaussCode C}
    {g : C → {c : P.Crossing // V c = false}}
    (hA : A.Embeds (((gaussOfPD P o).classicalCode V).killList cs) g)
    (hg : ∀ c, c ∈ cs ↔ ∀ d, g d ≠ c) :
    ∃ e : C ≃ (marked P o V₁).ClassicalCrossing,
      Arrow.diagramCode (marked P o V₁) = A.map e := by
  have h2 := (embeds_diagramCode_marked (o := o) (V := V₁)).trans
    (GaussCode.classicalCode_embeds _ _)
  have h3 := hA.trans ((GaussCode.classicalCode_embeds (gaussOfPD P o) V).killList cs)
  have hnd : (cs.map Subtype.val ++ GaussCode.virtualList V).Nodup := by
    refine (hcs.map Subtype.val_injective).append (Finset.nodup_toList _) fun c h h' => ?_
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
    exact Bool.false_ne_true (d.2.symm.trans (GaussCode.mem_virtualList.1 h'))
  rw [← GaussCode.killList_append, (gaussOfPD P o).killList_perm
    ((List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun c => by
      rw [List.mem_append, GaussCode.mem_virtualList, or_comm, ← hV]
      exact GaussCode.mem_virtualList.symm) hnd] at h3
  refine h3.exists_eq_map h2 (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨d, rfl⟩
    refine ⟨⟨(g d).1, Bool.eq_false_iff.2 fun h => ?_⟩, rfl⟩
    rcases (hV _).1 h with h | h
    · exact Bool.false_ne_true ((g d).2.symm.trans h)
    · obtain ⟨b, hb, hbd⟩ := List.mem_map.1 h
      exact (hg b).1 hb d (Subtype.ext hbd.symm)
  · rintro ⟨⟨b, hb⟩, rfl⟩
    have hb' : V b = false := Bool.eq_false_iff.2 fun h =>
      Bool.false_ne_true (hb.symm.trans ((hV b).2 (Or.inl h)))
    by_contra h
    refine Bool.false_ne_true (hb.symm.trans ((hV b).2 (Or.inr (List.mem_map.2
      ⟨⟨b, hb'⟩, (hg _).2 fun d hd => h ⟨d, congrArg Subtype.val hd⟩, rfl⟩))))

/-- At every crossing there are two neighbouring darts with given directions on the two strands. -/
theorem exists_corner (P : PD) (o : P.Orientation) (v : P.Crossing) (s : Bool → Bool) :
    ∃ b : P.Dart, b.1 = v ∧ o.out b = s (P.isOver b) ∧
      o.out (P.rot b) = s (P.isOver (P.rot b)) := by
  have key : ∀ w x₀ x₁ s₀ s₁ : Bool, ∃ i : ZMod 4,
      localOut x₀ x₁ i = (if decide (i = 1 ∨ i = 3) == w then s₁ else s₀) ∧
        localOut x₀ x₁ (i + 1) = (if decide (i + 1 = 1 ∨ i + 1 = 3) == w then s₁ else s₀) := by
    decide
  obtain ⟨i, h1, h2⟩ := key (P.oddOver v) (o.out (v, 0)) (o.out (v, 1)) (s false) (s true)
  have hs : ∀ t : Bool, (if t then s true else s false) = s t := fun t => by cases t <;> rfl
  rw [hs, ← out_eq_localOut, ← P.isOver_eq] at h1 h2
  exact ⟨(v, i), rfl, h1, h2⟩

/-- The darts at a corner of a crossing lie on one face. -/
theorem corner_face (D : PD) (b : D.Dart) (g : D.Dart → ℚ)
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) : g (D.rot b) = g (D.edge b) := by
  rw [← hg (D.edge b), D.edge_edge]

/-- **The strands at a corner of a crossing pushed across each other.**  Each of them keeps its
level, and on both of them the two new crossings `p` and `q` come next to the old one, `q` being the
nearer one. -/
theorem exists_cornerBigon (D : PD) (o : D.Orientation) (b : D.Dart) :
    ∃ (E : PD) (o' : E.Orientation) (up : D.Crossing → E.Crossing) (p q : E.Crossing),
      E.ErasesVia [p, q] D up (fun _ => 0) ∧ (∀ c i, o'.out (up c, i + 0) = o.out (c, i)) ∧
      (∀ d, d = b ∨ d = D.rot b →
        if o.out d then (gaussOfPD E o').nxt (up b.1, D.isOver d) = (q, D.isOver d) ∧
          (gaussOfPD E o').nxt (q, D.isOver d) = (p, D.isOver d)
        else (gaussOfPD E o').nxt (q, D.isOver d) = (up b.1, D.isOver d) ∧
          (gaussOfPD E o').nxt (p, D.isOver d) = (q, D.isOver d)) ∧
      (gaussOfPD E o').sgn p = (gaussOfPD D o).sgn b.1 ∧
      (gaussOfPD E o').sgn q ≠ (gaussOfPD D o).sgn b.1 ∧
      ∃ i j : ZMod 4, E.edge (p, i + 1) = (q, j) ∧ E.edge (q, j + 1) = (p, i) ∧
        E.isOver (p, i) ≠ E.isOver (q, j) := by
  have hxy : D.rot b ≠ b := D.rot_ne b
  set ov := D.isOver (D.rot b) with hov
  have hb : D.isOver b = !ov := by
    rw [hov, show D.isOver (D.rot b) = !D.isOver b from D.isOver_rot b.1 b.2, Bool.not_not]
  set E := D.insertBigon (D.rot b) b ov hxy (corner_face D b) with hE
  set o' : E.Orientation := D.insertBigonOrientation _ _ _ _ _ o with ho'
  set q : E.Crossing := Fin.last (D.numCrossings + 1) with hq
  set p : E.Crossing := (Fin.last D.numCrossings).castSucc with hp
  have hdec : ∀ t : Bool, (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == t) = !t ∧
      (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == t) = t ∧
      (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == t) = !t := by decide
  have hsgn : ∀ s t : Bool, ((!s) == !t) = (s == t) := by decide
  have hsgn' : ∀ s t l : Bool, (((!s) == !t) != !l) ≠ ((t == s) != l) := by decide
  have hlast : ∀ i, E.isOver (q, i) = (decide (i = 1 ∨ i = 3) == !ov) :=
    PD.insertBigon_isOver_last _ _ _ _ _ _
  have hinner : ∀ i, E.isOver (p, i) = (decide (i = 1 ∨ i = 3) == ov) :=
    PD.insertBigon_isOver_inner _ _ _ _ _ _
  have hup : ∀ d : D.Dart, E.isOver (d.1.castSucc.castSucc, d.2) = D.isOver d :=
    PD.insertBigon_isOver_liftDart _ _ _ _ _ _
  have hout : ∀ d : D.Dart, o'.out (d.1.castSucc.castSucc, d.2) = o.out d :=
    PD.insertBigonOrientation_out o
  have key : ∀ (d : D.Dart) (z z' : ZMod 4), E.edge (d.1.castSucc.castSucc, d.2) = (q, z) →
      E.edge (q, z + 2) = (p, z') → E.isOver (q, z) = D.isOver d → E.isOver (p, z') = D.isOver d →
      if o.out d then (gaussOfPD E o').nxt (d.1.castSucc.castSucc, D.isOver d) = (q, D.isOver d) ∧
          (gaussOfPD E o').nxt (q, D.isOver d) = (p, D.isOver d)
        else (gaussOfPD E o').nxt (q, D.isOver d) = (d.1.castSucc.castSucc, D.isOver d) ∧
          (gaussOfPD E o').nxt (p, D.isOver d) = (q, D.isOver d) := by
    intro d z z' h1 h2 h3 h4
    have e1 := gaussOfPD_nxt_of_edge E o' h1
    have e2 := gaussOfPD_nxt_of_edge E o' h2
    have h5 : o'.out (q, z + 2) = o.out d := by
      rw [show o'.out (q, z + 2) = !o'.out (q, z) from o'.out_opp (q, z), ← h1, o'.out_edge, hout,
        Bool.not_not]
    have h6 : pdPassage E (q, z + 2) = (q, D.isOver d) :=
      (pdPassage_opp' E (q, z)).trans (Prod.ext rfl h3)
    rw [hout, show pdPassage E (d.1.castSucc.castSucc, d.2) =
        (d.1.castSucc.castSucc, D.isOver d) from Prod.ext rfl (hup d),
      show pdPassage E (q, z) = (q, D.isOver d) from Prod.ext rfl h3] at e1
    rw [h5, h6, show pdPassage E (p, z') = (p, D.isOver d) from Prod.ext rfl h4] at e2
    split_ifs at e1 e2 ⊢ with h
    · exact ⟨e1, e2⟩
    · exact ⟨e1, e2⟩
  refine ⟨E, o', fun c => c.castSucc.castSucc, p, q,
    PD.insertBigon_erasesVia (Or.inl rfl), fun c i => ?_, fun d hd => ?_, ?_, ?_, 0, 2,
    PD.insertBigon_edge_inner_one _ _ _ _ _ _, PD.insertBigon_edge_last_three _ _ _ _ _ _, ?_⟩
  · rw [add_zero]
    exact hout (c, i)
  · rcases hd with rfl | rfl
    · exact key d 1 0 (PD.insertBigon_edge_right _ _ _ _ _ _)
        (PD.insertBigon_edge_last_three _ _ _ _ _ _) ((hlast 1).trans ((hdec _).2.1.trans hb.symm))
        ((hinner 0).trans ((hdec _).1.trans hb.symm))
    · exact key _ 0 1 (PD.insertBigon_edge_left _ _ _ _ _ _)
        (PD.insertBigon_edge_last_two _ _ _ _ _ _)
        ((hlast 0).trans ((hdec _).1.trans (Bool.not_not _))) ((hinner 1).trans (hdec _).2.1)
  · have h0 : o'.out (p, 0) = !o.out b := PD.insertBigonOut_inner D (D.rot b) b o.out 0
    have h1 : o'.out (p, 1) = !o.out (D.rot b) := PD.insertBigonOut_inner D (D.rot b) b o.out 1
    rw [gaussOfPD_sgn_eq E o' p 0, gaussOfPD_sgn_eq D o b.1 b.2, zero_add, hinner 1, (hdec _).2.1,
      h0, h1]
    exact congrArg (· != ov) (hsgn _ _)
  · have h0 : o'.out (q, 0) = !o.out (D.rot b) := PD.insertBigonOut_last D (D.rot b) b o.out 0
    have h1 : o'.out (q, 1) = !o.out b := PD.insertBigonOut_last D (D.rot b) b o.out 1
    rw [gaussOfPD_sgn_eq E o' q 0, gaussOfPD_sgn_eq D o b.1 b.2, zero_add, hlast 1, (hdec _).2.1,
      h0, h1]
    exact hsgn' _ _ _
  · rw [hlast, hinner, (hdec _).1, (hdec _).2.2, Bool.not_not]
    exact Bool.not_ne_self _

/-- **Second moves of codes come from diagrams.**  If two crossings bound a bigon of a signed Gauss
code, then the code is that of a virtual link diagram from which a second Reidemeister move removes
two classical crossings, and the diagram without them has the code without the bigon. -/
theorem exists_equivalent_of_isBigon {C₀ : Type*} [Finite C] [DecidableEq C] {G : GaussCode C}
    {x y : C} (hx : G.IsBigon x y) {G₀ : GaussCode C₀} {f : C₀ → C}
    (h : G₀.Embeds ((G.kill y).kill x) f) (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) :
    ∃ (X Y : OrientedDiagram) (e : C ≃ X.ClassicalCrossing) (e₀ : C₀ ≃ Y.ClassicalCrossing),
      Arrow.diagramCode X = G.map e ∧ Arrow.diagramCode Y = G₀.map e₀ ∧ X.Equivalent Y := by
  obtain ⟨Z, e, he⟩ := SharedLemmas.CodeRealisation.exists_diagramCode_eq_map G
  obtain ⟨hxy, hsgn, htop, hbot⟩ := hx
  obtain ⟨s, hs⟩ : ∃ s : Bool → Bool, ∀ t,
      if s t then G.nxt (y, t) = (x, t) else G.nxt (x, t) = (y, t) := by
    rcases hbot with hbot | hbot
    · exact ⟨fun _ => false, fun t => by cases t <;> simpa⟩
    · exact ⟨not, fun t => by cases t <;> simpa⟩
  obtain ⟨b, hb, hb1, hb2⟩ := exists_corner Z.code Z.orientation (e x).1 s
  obtain ⟨E, o', up, p, q, hE, ho, hn, hsp, hsq, i, j, h1, h2, hlev⟩ :=
    exists_cornerBigon Z.code Z.orientation b
  set W : Z.code.Crossing → Bool := fun c => Z.isVirtual c || decide (c = (e x).1 ∨ c = (e y).1)
    with hW
  set V : E.Crossing → Bool := Function.extend up Z.isVirtual fun _ => false with hV
  have hVup : ∀ c, V (up c) = Z.isVirtual c := hE.2.1.extend_apply _ _
  have hpq : ∀ b, b = p ∨ b = q ↔ ∀ c, up c ≠ b := fun b => by
    simpa using hE.2.2.1 b
  have hVp : V p = false :=
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => (hpq p).1 (Or.inl rfl) c hc
  have hVq : V q = false :=
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => (hpq q).1 (Or.inr rfl) c hc
  have hne : p ≠ q := fun e' => hsq (e' ▸ hsp)
  set K := (gaussOfPD E o').classicalCode V with hK
  have hZ : (Arrow.diagramCode Z).Embeds (K.killList [⟨p, hVp⟩, ⟨q, hVq⟩])
      fun c => ⟨up c.1, (hVup c.1).trans c.2⟩ :=
    embeds_classicalCode_of_erase (cs := [p, q]) (by simp [hne]) hE.2.1 hE.2.2.1 hE.1 hE.2.2.2.1
      hVup (fun c i _ => hE.2.2.2.2 c i) ho (by simp [hne]) fun c => by simp [Subtype.ext_iff]
  rw [he] at hZ
  have hA := (Arrow.embeds_map G e).trans hZ
  have hsx : (gaussOfPD Z.code Z.orientation).sgn b.1 = G.sgn x := by
    rw [hb]
    exact (congrArg (fun A : GaussCode Z.ClassicalCrossing => A.sgn (e x)) he).trans (by simp)
  rw [hsx] at hsp hsq
  have hnxt : ∀ t, (G.nxt (x, t) = (y, t) ∧ K.nxt (⟨p, hVp⟩, t) = (⟨q, hVq⟩, t) ∧
        K.nxt (⟨q, hVq⟩, t) = (⟨up (e x).1, (hVup _).trans (e x).2⟩, t)) ∨
      (G.nxt (y, t) = (x, t) ∧ K.nxt (⟨q, hVq⟩, t) = (⟨p, hVp⟩, t) ∧
        K.nxt (⟨up (e x).1, (hVup _).trans (e x).2⟩, t) = (⟨q, hVq⟩, t)) := by
    intro t
    obtain ⟨d, hd, rfl, hdo⟩ : ∃ d, (d = b ∨ d = Z.code.rot b) ∧ Z.code.isOver d = t ∧
        Z.orientation.out d = s t := by
      have hr : Z.code.isOver (Z.code.rot b) = !Z.code.isOver b := Z.code.isOver_rot b.1 b.2
      by_cases ht : Z.code.isOver b = t
      · exact ⟨b, Or.inl rfl, ht, ht ▸ hb1⟩
      · have ht' : Z.code.isOver (Z.code.rot b) = t := by
          rw [hr]
          exact (Bool.eq_not.2 (Ne.symm ht)).symm
        exact ⟨_, Or.inr rfl, ht', ht' ▸ hb2⟩
    have h3 := hn d hd
    have h4 := hs (Z.code.isOver d)
    rw [hdo, hb] at h3
    split_ifs at h3 h4
    · exact Or.inr ⟨h4, GaussCode.classicalCode_nxt_of_nxt h3.2,
        GaussCode.classicalCode_nxt_of_nxt h3.1⟩
    · exact Or.inl ⟨h4, GaussCode.classicalCode_nxt_of_nxt h3.2,
        GaussCode.classicalCode_nxt_of_nxt h3.1⟩
  obtain ⟨ψ, hG, hψ⟩ := hA.kill_bigon (x := x) (y := y) (fun h' => hne (congrArg Subtype.val h'))
    (fun c => by
      simp only [Subtype.ext_iff, hpq c.1, ne_eq]
      refine ⟨fun h3 d => h3 _, fun h3 c' hc' => h3 (e.symm ⟨c', ?_⟩) ?_⟩
      · rw [← hVup, hc', c.2]
      · exact (congrArg (fun d : Z.ClassicalCrossing => up d.1) (e.apply_symm_apply _)).trans hc')
    hnxt hxy hsp ((Bool.eq_not.2 hsq).trans (Bool.eq_not.2 hsgn.symm).symm)
  set V₁ : E.Crossing → Bool := Function.extend up W fun _ => false with hV₁
  have hV₁up : ∀ c, V₁ (up c) = W c := hE.2.1.extend_apply _ _
  have hV₁p : V₁ p = false :=
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => (hpq p).1 (Or.inl rfl) c hc
  have hV₁q : V₁ q = false :=
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => (hpq q).1 (Or.inr rfl) c hc
  have hWe : ∀ c, W c = true ↔ Z.isVirtual c = true ∨ c ∈ [e x, e y].map Subtype.val := fun c => by
    simp [hW]
  have heq : ∀ c d, (⟨up (e c).1, (hVup _).trans (e c).2⟩ : {c // V c = false}) =
      ⟨up (e d).1, (hVup _).trans (e d).2⟩ ↔ c = d := fun c d => by
    simp [hE.2.1.eq_iff, ← Subtype.ext_iff]
  obtain ⟨e₁, he₁⟩ := exists_diagramCode_marked (o := o') (V₁ := V₁)
    (cs := [⟨up (e y).1, (hVup _).trans (e y).2⟩, ⟨up (e x).1, (hVup _).trans (e x).2⟩])
    (by simp [heq, hxy.symm]) (fun c => by
      by_cases hc : ∃ c', up c' = c
      · obtain ⟨c, rfl⟩ := hc
        rw [hV₁up, hVup, hWe]
        simp [hE.2.1.eq_iff, or_comm]
      · have h3 : V₁ c = false := Function.extend_apply' _ _ _ hc
        have h4 : V c = false := Function.extend_apply' _ _ _ hc
        simp only [h3, h4, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
          Bool.false_eq_true, false_or, false_iff, not_or]
        exact ⟨fun h' => hc ⟨_, h'.symm⟩, fun h' => hc ⟨_, h'.symm⟩⟩) hG fun c => by
      rw [List.mem_cons, List.mem_singleton, or_comm]
      exact hψ c
  obtain ⟨e₂, he₂⟩ := exists_diagramCode_marked (o := Z.orientation) (V₁ := W) (cs := [e x, e y])
    (by simp [hxy]) hWe (h.trans (he ▸ (Arrow.embeds_map G e).killList [x, y])) fun c => by
      have h3 := hf (e.symm c)
      simpa [Equiv.symm_apply_eq, Equiv.eq_symm_apply] using h3
  refine ⟨marked E o' V₁, marked Z.code Z.orientation W, e₁, e₂, he₁, he₂,
    .rel _ _ (Or.inr (Or.inr (Or.inl (Or.inr ⟨(p, i), (q, j), ⟨hne, h1, h2⟩, hV₁p, hV₁q, ?_,
      marked_erases hE hV₁up ho⟩))))⟩
  rw [marked_isOver hV₁p, marked_isOver hV₁q]
  exact hlev

end Virtual
