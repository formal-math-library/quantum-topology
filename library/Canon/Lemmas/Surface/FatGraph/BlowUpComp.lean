/-
The blow-up of a composite of fat maps is homotopic to the composite of the blow-ups.
-/
import Canon.Lemmas.Surface.FatGraph.CompositeStrands

/-!
# Blow-ups of composites

* `Surface.FatGraph.FatMap.blowUp_comp`: the blown up composite is homotopic to the composite of
  the blown up maps.
* `Surface.FatGraph.FatMap.blowUp_id`: the blown up identity is homotopic to the identity.
* `Surface.FatGraph.WalkMap.Homotopic.comp`: homotopy is compatible with composition.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

/-! ### Homotopy and composition -/

namespace WalkMap

variable {g g' : WalkMap H K} {f f' : WalkMap G H}

/-- Homotopic maps move an edge path by the paths of the homotopy at its ends. -/
theorem pathEquiv_wordImage_conj {c : H.Dart → List K.Dart} (hσ : ∀ d, c (H.σ d) = c d)
    (he : ∀ d, K.PathEquiv (g'.word d) (K.revWalk (c d) ++ g.word d ++ c (H.τ d)))
    {l : List H.Dart} {u v : H.Dart} (h : H.IsWalk u l v) :
    K.PathEquiv (g'.wordImage l) (K.revWalk (c u) ++ g.wordImage l ++ c v) := by
  have hc : ∀ {a b : H.Dart}, H.SameVertex a b → c a = c b := by
    intro a b hab
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
  induction l generalizing u with
  | nil =>
    rw [hc h, wordImage_nil, wordImage_nil, List.append_nil]
    exact (pathEquiv_revWalk_self _).symm
  | cons a l ih =>
    rw [hc h.1, wordImage_cons, wordImage_cons]
    refine ((he a).append (ih h.2)).trans ?_
    simpa [List.append_assoc] using pathEquiv_append_revWalk_append
      (K.revWalk (c a) ++ g.word a) (c (H.τ a)) (g.wordImage l ++ c v)

/-- Homotopy is compatible with composition. -/
theorem Homotopic.comp (hg : g.Homotopic g') (hf : f.Homotopic f') :
    (g.comp f).Homotopic (g'.comp f') := by
  obtain ⟨c, hc, hcσ, hce⟩ := hg
  obtain ⟨b, hb, hbσ, hbe⟩ := hf
  have h₁ : (g.comp f).Homotopic (g.comp f') := by
    refine ⟨fun d => g.wordImage (b d), fun d => g.isWalk_wordImage (hb d),
      fun d => by simp only [hbσ], fun d => (g.pathEquiv_wordImage (hbe d)).trans ?_⟩
    simp only [wordImage_append, wordImage_revWalk, comp_word]
    rfl
  refine h₁.trans ⟨fun d => c (f'.base d), fun d => hc _, fun d => ?_, fun d => ?_⟩
  · obtain ⟨n, hn⟩ := (f'.base_σ d).exists_nat_pow_eq
    simp only [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hcσ, ih]
  · simpa only [comp_word] using pathEquiv_wordImage_conj hcσ hce (f'.isWalk d)

end WalkMap

/-- Gluing three pieces of a path with the ends which their homotopies give them. -/
theorem pathEquiv_glue {A B C J J' P R₀ L₀ R₁ L₁ R₂ L₂ : List G.Dart}
    (hB : G.PathEquiv B (R₁ ++ P ++ L₂)) (hJ : G.PathEquiv (L₀ ++ A ++ R₁) J)
    (hJ' : G.PathEquiv (L₂ ++ C ++ R₂) J') (h₀ : G.PathEquiv (R₀ ++ L₀) [])
    (h₁ : G.PathEquiv (R₂ ++ L₁) []) :
    G.PathEquiv (A ++ B ++ C) (R₀ ++ (J ++ P ++ J') ++ L₁) := by
  have e₁ : G.PathEquiv ((R₀ ++ L₀) ++ (A ++ (R₁ ++ P ++ L₂) ++ C) ++ (R₂ ++ L₁))
      ([] ++ (A ++ B ++ C) ++ []) :=
    (h₀.append (((PathEquiv.refl A).append hB.symm).append (PathEquiv.refl C))).append h₁
  have e₂ : G.PathEquiv (R₀ ++ ((L₀ ++ A ++ R₁) ++ P ++ (L₂ ++ C ++ R₂)) ++ L₁)
      (R₀ ++ (J ++ P ++ J') ++ L₁) :=
    ((PathEquiv.refl R₀).append ((hJ.append (PathEquiv.refl P)).append hJ')).append
      (PathEquiv.refl L₁)
  simp only [List.append_assoc, List.nil_append, List.append_nil] at e₁ e₂ ⊢
  exact e₁.symm.trans e₂

namespace FatMap

/-- The only other strand at an interior point is the one across it. -/
theorem eq_strandCross (g : FatMap G H) {x y : g.Strands} (h : x.SameVertex y)
    (hne : x.1 ≠ y.1) (hy : (y.2 : ℕ) ≠ 0) : x = g.strandCross y hy := by
  rcases h with ⟨-, h', -⟩ | ⟨-, h | ⟨h₁, h₂⟩⟩
  · exact absurd h' hy
  · exact absurd (congrArg Sigma.fst h) hne
  · have hl := g.length_word_reverse x.1
    have he : (g.word y.1).length = (g.word x.1).length := by rw [h₁, hl]
    refine strand_ext ?_ ?_
    · simp only [strandCross, h₁, G.τ_τ]
    · simp only [strandCross]
      omega

theorem strandCross_eq_strandRev (g : FatMap G H) {d : G.Dart} {k : ℕ}
    (hk : k + 1 < (g.word d).length) :
    g.strandCross ⟨d, ⟨k + 1, hk⟩⟩ k.succ_ne_zero =
      g.strandRev ⟨d, ⟨k, k.lt_succ_self.trans hk⟩⟩ :=
  strand_ext rfl (show (g.word d).length - (k + 1) = (g.word d).length - 1 - k by omega)

variable {f : FatMap G H} {g : FatMap H K} {p : FatMap G K}

theorem isLexComp_comp (g : FatMap H K) (f : FatMap G H) : (g.comp f).IsLexComp g f := by
  refine ⟨fun d => rfl, fun s s' t t' x x' ht ht' hx hv hx' hv' => ?_⟩
  obtain ⟨o, i⟩ := g.outer_inner_eq f ht hx hv
  obtain ⟨o', i'⟩ := g.outer_inner_eq f ht' hx' hv'
  refine (comp_lt_iff x x').trans ?_
  rw [o, i, o', i']

namespace IsLexComp

variable {gb : WalkMap H.blowUp K.blowUp}

theorem base_apply (hp : p.IsLexComp g f) (d : G.Dart) : p.base d = g.base (f.base d) := by
  rw [← p.over_first]
  exact (congrArg Strand.over (lift_first (hp := hp) (ht := (f.over_first d).symm))).symm.trans
    ((over_lift (hp := hp)).trans (g.over_first _))

variable (hp : p.IsLexComp g f) (hgb : gb.word = g.blowUpWord)

include hp hgb

/-- A junction of `f` with the ends of the images of the darts at its two sides. -/
theorem pathEquiv_wordImage_junction {x y : f.Strands} (hxy : x.SameVertex y)
    (hu : ¬ x.IsMarked ∨ x = y) :
    K.blowUp.PathEquiv
      (g.junction (g.first x.over) (g.first (rep H x.over)) ++ gb.wordImage (f.junction x y) ++
        g.junction (g.first (rep H y.over)) (g.first y.over))
      (p.junction (hp.lift x (g.first x.over) rfl) (hp.lift y (g.first y.over) rfl)) := by
  by_cases hne : x = y
  · subst hne
    rw [junction_self, junction_self, WalkMap.wordImage_nil, List.append_nil,
      ← g.revWalk_junction_rep]
    exact pathEquiv_revWalk_self _
  have hu : ¬ x.IsMarked := hu.resolve_right hne
  have hv := f.sameVertex_over hxy
  by_cases hm : x.over ∈ H.marked
  · rw [rep_of_mem hm, rep_of_mem (hv.mem_marked.1 hm), junction_self, junction_self,
      List.nil_append, List.append_nil,
      wordImage_junction (hp := hp) (hx := rfl) (hy := rfl) hgb hxy hu hm]
  · rw [f.junction_of_notMem hxy hm, WalkMap.wordImage_nil, List.append_nil,
      rep_eq_rep hv hm]
    refine PathEquiv.trans ?_ (PathEquiv.of_eq (junction_lift (g.sameVertex_first hv)
      (fun h => hm h.2) (sameVertex_lift hxy rfl rfl)).symm)
    exact g.junction_trans (g.sameVertex_first ((sameVertex_rep y.over).trans hv.symm).symm)
      (g.sameVertex_first (sameVertex_rep y.over)) (fun h => hm h.2)

omit hgb in
/-- The places of the composite inside the image of one strand of `f`. -/
theorem innerWord_offset_add {d : G.Dart} {k : ℕ} (hk : k < (f.word d).length) :
    ∀ j, j < (g.word ((f.word d)[k])).length →
      p.innerWord d (g.offset f d k + (j + 1)) =
        p.innerWord d (g.offset f d k) ++ p.junctionAt d (g.offset f d k) ++
          g.innerWord ((f.word d)[k]) (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have hlt := hp.offset_add_lt ⟨d, ⟨k, hk⟩⟩ ⟨_, ⟨0, hj⟩⟩ rfl
    rw [p.innerWord_succ (by simpa using hlt), g.innerWord_succ hj, junctionAt_zero,
      ← List.append_assoc]
    congr 1
    exact congrArg (fun z => ([Sum.inl z] : List K.blowUp.Dart))
      (getElem_word hk hj hp (h := hlt))
  | succ j ih =>
    intro hj
    let s : f.Strands := ⟨d, ⟨k, hk⟩⟩
    let t : g.Strands := ⟨(f.word d)[k], ⟨j + 1, hj⟩⟩
    have hlt := hp.offset_add_lt s t rfl
    rw [show g.offset f d k + (j + 1 + 1) = g.offset f d k + (j + 1) + 1 by omega,
      p.innerWord_succ hlt, ih (by omega), g.innerWord_succ hj, List.getElem_of_eq rfl hlt,
      getElem_word hk hj hp]
    suffices h : p.junctionAt d (g.offset f d k + (j + 1)) =
        g.junctionAt ((f.word d)[k]) (j + 1) by
      rw [h]
      simp only [List.append_assoc]
    have he : (g.strandCross t j.succ_ne_zero).1 = (f.strandRev s).over :=
      (f.over_strandRev s).symm
    have hvv := sameVertex_lift_cross (hp := hp) (s := s) (t := t) (ht := rfl) j.succ_ne_zero he
    rw [p.junctionAt_of_pos (Nat.add_pos_right _ j.succ_pos) hlt,
      g.junctionAt_of_pos j.succ_pos hj]
    rw [show p.strandCross ⟨d, ⟨_, hlt⟩⟩ (Nat.add_pos_right _ j.succ_pos).ne' =
        hp.lift (f.strandRev s) (g.strandCross t j.succ_ne_zero) he from
      (p.eq_strandCross hvv (G.τ_ne d) _).symm]
    exact junction_lift (g.sameVertex_strandCross j.succ_ne_zero)
      (g.not_isMarked_of_ne_zero (by simp only [strandCross, t]; omega)) hvv

/-- The junction of the composite before the image of a strand of `f`. -/
theorem pathEquiv_junctionAt {d : G.Dart} {k : ℕ} (hk : k + 1 < (f.word d).length) :
    K.blowUp.PathEquiv
      (g.junction (g.first (H.τ ((f.word d)[k]))) (g.first (rep H (H.τ ((f.word d)[k])))) ++
        gb.wordImage (f.junctionAt d (k + 1)) ++
        g.junction (g.first (rep H ((f.word d)[k + 1]))) (g.first ((f.word d)[k + 1])))
      (p.junctionAt d (g.offset f d (k + 1))) := by
  let x : f.Strands := ⟨d, ⟨k + 1, hk⟩⟩
  let x' : f.Strands := f.strandCross x k.succ_ne_zero
  have hxx : x'.SameVertex x := f.sameVertex_strandCross _
  have hx' : x'.over = H.τ ((f.word d)[k]) := by
    show Strand.over (f.strandCross ⟨d, ⟨k + 1, hk⟩⟩ k.succ_ne_zero) = _
    rw [f.strandCross_eq_strandRev hk, f.over_strandRev]
    rfl
  have hpos := offset_pos (f := f) (g := g) (d := d) k.succ_pos hk.le
  have hlt : g.offset f d (k + 1) < (p.word d).length :=
    hp.offset_add_lt x (g.first x.over) rfl
  have hu : ¬ x'.IsMarked :=
    f.not_isMarked_of_ne_zero (by simp only [x', x, strandCross]; omega)
  have hJ := hp.pathEquiv_wordImage_junction hgb hxx (.inl hu)
  have hvv : (hp.lift x' (g.first x'.over) rfl).SameVertex (hp.lift x (g.first x.over) rfl) :=
    sameVertex_lift hxx rfl rfl
  rw [show hp.lift x' (g.first x'.over) rfl = p.strandCross ⟨d, ⟨_, hlt⟩⟩ hpos.ne' from
    p.eq_strandCross hvv (G.τ_ne d) _, hx'] at hJ
  rw [f.junctionAt_of_pos k.succ_pos hk, p.junctionAt_of_pos hpos hlt]
  exact hJ

/-- The image of the inner part of a word. -/
theorem pathEquiv_wordImage_innerWord (d : G.Dart) : ∀ k, (hk : k < (f.word d).length) →
    K.blowUp.PathEquiv (gb.wordImage (f.innerWord d (k + 1)))
      (g.junction (g.first (rep H (f.base d))) (g.first (f.base d)) ++
        p.innerWord d (g.offset f d (k + 1)) ++
        g.junction (g.first (H.τ ((f.word d)[k])))
          (g.first (rep H (H.τ ((f.word d)[k]))))) := by
  have hgw : ∀ h : H.Dart, gb.word (Sum.inl h) =
      g.junction (g.first (rep H h)) (g.first h) ++ g.innerWord h (g.word h).length ++
        g.junction (g.first (H.τ h)) (g.first (rep H (H.τ h))) := by
    intro h
    rw [hgb]
    exact g.edgeWord_eq h
  have hstep : ∀ k, (hk : k < (f.word d).length) → p.innerWord d (g.offset f d (k + 1)) =
      p.innerWord d (g.offset f d k) ++ p.junctionAt d (g.offset f d k) ++
        g.innerWord ((f.word d)[k]) (g.word ((f.word d)[k])).length := by
    intro k hk
    have hl := List.length_pos_of_ne_nil (g.word_ne_nil ((f.word d)[k]))
    have h := hp.innerWord_offset_add hk ((g.word ((f.word d)[k])).length - 1) (by omega)
    rw [Nat.sub_add_cancel hl] at h
    rw [offset_succ hk, h]
  intro k
  induction k with
  | zero =>
    intro hk
    rw [f.innerWord_succ hk, hstep 0 hk, offset_zero, junctionAt_zero, junctionAt_zero,
      ← f.over_first d]
    simp only [innerWord, List.nil_append]
    show K.blowUp.PathEquiv (gb.word (Sum.inl ((f.word d)[0])) ++ []) _
    rw [List.append_nil, hgw]
    exact PathEquiv.refl _
  | succ k ih =>
    intro hk
    rw [f.innerWord_succ hk, WalkMap.wordImage_append, WalkMap.wordImage_append, hstep _ hk]
    have h₁ : gb.wordImage ([Sum.inl ((f.word d)[k + 1])] : List H.blowUp.Dart) =
        gb.word (Sum.inl ((f.word d)[k + 1])) := List.append_nil _
    rw [h₁, hgw]
    have h₂ := (((PathEquiv.refl (g.junction (g.first (rep H (f.base d))) (g.first (f.base d)) ++
        p.innerWord d (g.offset f d (k + 1)))).append
      (hp.pathEquiv_junctionAt hgb hk)).append
      (PathEquiv.refl (g.innerWord ((f.word d)[k + 1]) (g.word ((f.word d)[k + 1])).length ++
        g.junction (g.first (H.τ ((f.word d)[k + 1])))
          (g.first (rep H (H.τ ((f.word d)[k + 1])))))))
    refine ((ih (by omega)).append (PathEquiv.refl _)).trans ?_
    simp only [List.append_assoc] at h₂ ⊢
    exact h₂

/-- The image of a blown up dart of `f`. -/
theorem pathEquiv_wordImage_edgeWord (d : G.Dart) :
    K.blowUp.PathEquiv (gb.wordImage (f.edgeWord d))
      (g.junction (g.first (rep H (f.base (rep G d)))) (g.first (f.base (rep G d))) ++
        p.edgeWord d ++
        g.junction (g.first (f.base (rep G (G.τ d))))
          (g.first (rep H (f.base (rep G (G.τ d)))))) := by
  have hlen := List.length_pos_of_ne_nil (f.word_ne_nil d)
  have hlift : ∀ e : G.Dart, hp.lift (f.first e) (g.first (f.first e).over) rfl = p.first e :=
    fun e => strand_ext rfl rfl
  have hends : ∀ a b : G.Dart, G.SameVertex a b → (a ∈ G.marked → a = b) →
      K.blowUp.PathEquiv
        (g.junction (g.first (f.base a)) (g.first (rep H (f.base a))) ++
          gb.wordImage (f.junction (f.first a) (f.first b)) ++
          g.junction (g.first (rep H (f.base b))) (g.first (f.base b)))
        (p.junction (p.first a) (p.first b)) := by
    intro a b hab hm
    have h := hp.pathEquiv_wordImage_junction hgb (f.sameVertex_first hab) (by
      by_cases ha : a ∈ G.marked
      · exact .inr (by rw [hm ha])
      · exact .inl fun h => ha h.2)
    rw [hlift, hlift, f.over_first, f.over_first] at h
    exact h
  have hlast : H.τ ((f.word d)[(f.word d).length - 1]'(by omega)) = f.base (G.τ d) := by
    rw [← f.over_first]
    simp [Strand.over, first, f.word_τ, revWalk]
  have hI := hp.pathEquiv_wordImage_innerWord hgb d ((f.word d).length - 1) (by omega)
  have hoff : g.offset f d ((f.word d).length - 1 + 1) = (p.word d).length := by
    rw [Nat.sub_add_cancel hlen, g.offset_length f, hp.word_eq]
    rfl
  rw [hoff, hlast, Nat.sub_add_cancel hlen] at hI
  rw [f.edgeWord_eq, p.edgeWord_eq, WalkMap.wordImage_append, WalkMap.wordImage_append]
  have hL := hends _ _ (sameVertex_rep d) fun h => rep_of_mem (rep_mem_marked.1 h)
  have hR := hends _ _ (sameVertex_rep (G.τ d)).symm fun h => (rep_of_mem h).symm
  have hc : ∀ a : H.Dart, K.blowUp.PathEquiv
      (g.junction (g.first (rep H a)) (g.first a) ++
        g.junction (g.first a) (g.first (rep H a))) [] := fun a => by
    rw [← g.revWalk_junction_rep]
    exact pathEquiv_self_revWalk _
  exact pathEquiv_glue hI hL hR (hc _) (hc _)

end IsLexComp

/-- **The blow-up of a composite is homotopic to the composite of the blow-ups.** -/
theorem IsLexComp.blowUp_homotopic (hp : p.IsLexComp g f) {pb : WalkMap G.blowUp K.blowUp}
    {gb : WalkMap H.blowUp K.blowUp} {fb : WalkMap G.blowUp H.blowUp}
    (hpw : pb.word = p.blowUpWord) (hpb : pb.base = p.blowUpBase)
    (hgw : gb.word = g.blowUpWord) (hgb : gb.base = g.blowUpBase)
    (hfw : fb.word = f.blowUpWord) (hfb : fb.base = f.blowUpBase) :
    pb.Homotopic (gb.comp fb) := by
  let c₀ : G.blowUp.Dart → H.Dart := fun x => match x with
    | .inl d => f.base (rep G d)
    | .inr (d, true) => f.base d.1
    | .inr (d, false) => f.base (G.σ d.1)
  have hc0 : ∀ {d : G.Dart}, d ∈ G.marked →
      g.junction (g.first (f.base d)) (g.first (rep H (f.base d))) = [] := fun hd => by
    rw [rep_of_mem (f.base_mem_marked _ hd), junction_self]
  refine ⟨fun x => g.junction (g.first (c₀ x)) (g.first (rep H (c₀ x))), fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · have hb : pb.base x = (Sum.inl (g.first (c₀ x)).over : K.blowUp.Dart) := by
      rw [hpb, g.over_first]
      rcases x with d | ⟨d, _ | _⟩ <;> exact congrArg Sum.inl (hp.base_apply _)
    have hq : (gb.comp fb).base x = (Sum.inl (g.first (rep H (c₀ x))).over : K.blowUp.Dart) := by
      rw [WalkMap.comp_base, hgb, hfb, g.over_first]
      rcases x with d | ⟨d, _ | _⟩ <;> rfl
    rw [hb, hq]
    exact g.isWalk_junction (g.sameVertex_over (g.sameVertex_first (sameVertex_rep _).symm))
  · rcases x with d | ⟨d, _ | _⟩
    · by_cases hd : d ∈ G.marked
      · simp only [G.blowUp_σ_inl hd, c₀, rep_of_mem hd]
      · simp only [show G.blowUp.σ (.inl d) = .inl (G.σ d) from dif_neg hd, c₀,
          rep_eq_rep (sameVertex_σ d) hd]
    · show g.junction (g.first (f.base (rep G (G.σ d.1))))
        (g.first (rep H (f.base (rep G (G.σ d.1))))) = _
      rw [rep_of_mem ((G.σ_mem_marked _).2 d.2)]
    · show g.junction (g.first (f.base (G.σ (G.σ⁻¹ d.1))))
        (g.first (rep H (f.base (G.σ (G.σ⁻¹ d.1))))) = _
      rw [show G.σ (G.σ⁻¹ d.1) = d.1 from G.σ.apply_symm_apply d.1]
  · rw [WalkMap.comp_word, hfw, hpw]
    have hv : ∀ d : {d // d ∈ G.marked},
        gb.wordImage (f.forwardArc (f.first d.1) (f.first (G.σ d.1))) =
          p.forwardArc (p.first d.1) (p.first (G.σ d.1)) := fun d => by
      rw [IsLexComp.wordImage_forwardArc (hp := hp) hgw (hx := rfl) (hy := rfl)
        (f.over_mem_marked (f.isMarked_first d.2))
        (f.sameVertex_over (f.sameVertex_first (sameVertex_σ d.1)))]
      exact congrArg₂ p.forwardArc (strand_ext rfl rfl) (strand_ext rfl rfl)
    rcases x with d | ⟨d, _ | _⟩
    · have h := hp.pathEquiv_wordImage_edgeWord hgw d
      have e := congrArg K.blowUp.revWalk (g.revWalk_junction_rep (f.base (rep G d)))
      rw [revWalk_revWalk] at e
      rw [e] at h
      exact h
    · show K.blowUp.PathEquiv (gb.wordImage
        (H.blowUp.revWalk (f.forwardArc (f.first d.1) (f.first (G.σ d.1)))))
        (K.blowUp.revWalk (g.junction (g.first (f.base (G.σ d.1)))
            (g.first (rep H (f.base (G.σ d.1))))) ++
          K.blowUp.revWalk (p.forwardArc (p.first d.1) (p.first (G.σ d.1))) ++
          g.junction (g.first (f.base d.1)) (g.first (rep H (f.base d.1))))
      rw [hc0 d.2, WalkMap.wordImage_revWalk, hv, hc0 ((G.σ_mem_marked _).2 d.2),
        revWalk_nil, List.nil_append, List.append_nil]
    · show K.blowUp.PathEquiv (gb.wordImage (f.forwardArc (f.first d.1) (f.first (G.σ d.1))))
        (K.blowUp.revWalk (g.junction (g.first (f.base d.1)) (g.first (rep H (f.base d.1)))) ++
          p.forwardArc (p.first d.1) (p.first (G.σ d.1)) ++
          g.junction (g.first (f.base (G.σ d.1))) (g.first (rep H (f.base (G.σ d.1)))))
      rw [hc0 ((G.σ_mem_marked _).2 d.2), hv, hc0 d.2, revWalk_nil, List.nil_append,
        List.append_nil]

/-- **The blow-up of a composite is homotopic to the composite of the blow-ups.** -/
theorem blowUp_comp (g : FatMap H K) (f : FatMap G H) {pb : WalkMap G.blowUp K.blowUp}
    {gb : WalkMap H.blowUp K.blowUp} {fb : WalkMap G.blowUp H.blowUp}
    (hpw : pb.word = (g.comp f).blowUpWord) (hpb : pb.base = (g.comp f).blowUpBase)
    (hgw : gb.word = g.blowUpWord) (hgb : gb.base = g.blowUpBase)
    (hfw : fb.word = f.blowUpWord) (hfb : fb.base = f.blowUpBase) :
    pb.Homotopic (gb.comp fb) :=
  (isLexComp_comp g f).blowUp_homotopic hpw hpb hgw hgb hfw hfb

/-- The blow-up of the identity is homotopic to the identity. -/
theorem blowUp_id {pb : WalkMap G.blowUp G.blowUp}
    (hpw : pb.word = (FatMap.id G).blowUpWord) (hpb : pb.base = (FatMap.id G).blowUpBase) :
    pb.Homotopic (WalkMap.id G.blowUp) := by
  have hover : ∀ a : G.Dart, ((FatMap.id G).first a).over = a := fun a => by
    rw [over_first]
    rfl
  refine ⟨fun _ => [], fun x => ?_, fun _ => rfl, fun x => ?_⟩
  · rw [hpb, WalkMap.id_base]
    rcases x with d | ⟨d, _ | _⟩
    · show G.blowUp.SameVertex (Sum.inl (rep G d)) (Sum.inl d)
      by_cases hd : d ∈ G.marked
      · rw [rep_of_mem hd]
        exact SameVertex.refl _ _
      · obtain ⟨n, hn⟩ := (sameVertex_rep d).symm.exists_nat_pow_eq
        rw [← hn]
        exact (blowUp_sameVertex_inl_pow hd n).symm
    · exact (blowUp_sameVertex_inr_inl d).symm
    · exact blowUp_sameVertex_inl_inr d.2
  · rw [hpw, WalkMap.id_word, revWalk_nil, List.nil_append, List.append_nil]
    have hj : ∀ a b : G.Dart, G.SameVertex a b → (a ∈ G.marked → a = b) →
        (FatMap.id G).junction ((FatMap.id G).first a) ((FatMap.id G).first b) = [] := by
      intro a b hab hm
      by_cases ha : a ∈ G.marked
      · rw [hm ha, junction_self]
      · exact junction_of_notMem _ (sameVertex_first _ hab) (by rwa [hover])
    have harc : ∀ d : {d // d ∈ G.marked}, (FatMap.id G).forwardArc
        ((FatMap.id G).first d.1) ((FatMap.id G).first (G.σ d.1)) =
          ([Sum.inr (d, true)] : List G.blowUp.Dart) := fun d => by
      rw [forwardArc_eq, arcLen_of_not_lt _ (fun h => h), hover, hover, steps_σ_self, circleArc,
        dif_pos d.2]
      rfl
    rcases x with d | ⟨d, _ | _⟩
    · show G.blowUp.PathEquiv _ ((FatMap.id G).edgeWord d)
      rw [edgeWord_eq, hj _ _ (sameVertex_rep d) (fun h => rep_of_mem (rep_mem_marked.1 h)),
        hj _ _ (sameVertex_rep (G.τ d)).symm (fun h => (rep_of_mem h).symm),
        show ((FatMap.id G).word d).length = 0 + 1 from rfl,
        innerWord_succ _ (by simp), junctionAt_zero]
      exact PathEquiv.refl _
    · show G.blowUp.PathEquiv _ (G.blowUp.revWalk _)
      rw [harc]
      exact PathEquiv.refl _
    · show G.blowUp.PathEquiv _ (FatMap.forwardArc _ _ _)
      rw [harc]

end FatMap

end FatGraph

end Surface

end
