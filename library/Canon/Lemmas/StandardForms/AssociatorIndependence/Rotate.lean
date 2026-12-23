import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.PullComp
import Canon.Topology.Knot.Kontsevich.Combinatorial

/-!
# The cut point of a circle may be moved

Diagrams on intervals and on circles are diagrams on lines in which the circles are cut open, up
to moving the end points one step round a circle (`ParenthesizedTangle.rotate`); only the
four-term relations are imposed besides.  Gluing pieces to lines does not see a cyclic shift of
the pieces of a circle, and stacking on the intervals respects the moves.

## Main results

* `StandardForms.AssociatorIndependence.ofRaw_sub_ofRaw_mem_rotationRel`: a cyclic shift of the
  points on the line of a circle.
* `StandardForms.AssociatorIndependence.glue_sub_glue_mem_rotationRel`: a cyclic shift of the
  pieces of a circle.
* `StandardForms.AssociatorIndependence.glue_mul_mem_rotationRel`: stacking respects the moves.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.Diagram ParenthesizedTangle

variable {R : Type*} [CommRing R] {a c : ℕ}

variable (R) in
/-- The span in degree `d` of the differences of a diagram and the diagram with the end points on
one circle moved one step round it. -/
noncomputable def rotationRel (a c d : ℕ) : Submodule R (ChordAlgebra R (Fin a ⊕ Fin c)) :=
  Submodule.span R {x | ∃ (D : Diagram (Fin a ⊕ Fin c)) (j : Fin c), D.degree = d ∧
    x = ChordAlgebra.of R _ D - ChordAlgebra.of R _ (rotate D j)}

section Raw

variable {ι : Type*} [DecidableEq ι]

/-- Rotating a circle on which a raw chord set has its highest end point `x`: that point goes to
the bottom and every other one moves up. -/
theorem rotate_ofRaw {U : Finset (Sym2 ((Fin a ⊕ Fin c) × ℕ))} (hU : Raw.IsValid U) {j : Fin c}
    {x : (Fin a ⊕ Fin c) × ℕ} (hx : x ∈ Raw.points U) (hxj : x.1 = .inr j)
    (hmax : ∀ y ∈ Raw.points U, y.1 = x.1 → y.2 ≤ x.2) :
    rotate (ofRaw U) j =
      ofRaw (U.image (Sym2.map fun w => if w = x then (w.1, 0) else (w.1, w.2 + 1))) := by
  classical
  set P := Raw.points U with hP
  set n := (P.filter fun y => y.1 = Sum.inr j).card with hn
  have hcard : ((Raw.points (ofRaw U).chords).filter fun y => y.1 = Sum.inr j).card = n := by
    rw [points_ofRaw hU, Finset.filter_image]
    exact Finset.card_image_of_injOn ((Raw.rank_injOn P).mono fun z hz =>
      Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1)
  have htop : (Raw.rank P x).2 + 1 = n := by
    have e : P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2) =
        (P.filter fun y => y.1 = Sum.inr j).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun h => ⟨fun e => lt_irrefl _ (e ▸ h.2.2), h.1, h.2.1.trans hxj⟩,
        fun ⟨hne, hy, hyj⟩ => ⟨hy, hyj.trans hxj.symm, ?_⟩⟩
      exact lt_of_le_of_ne (hmax y hy (hyj.trans hxj.symm))
        fun e => hne (Prod.ext (hyj.trans hxj.symm) e)
    have hmem : x ∈ P.filter fun y => y.1 = Sum.inr j := Finset.mem_filter.2 ⟨hx, hxj⟩
    show (P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2)).card + 1 = n
    rw [e, Finset.card_erase_add_one hmem]
  rw [rotate, hcard, chords_ofRaw_of_isValid hU, Raw.normalize, Raw.image_image_map]
  refine ofRaw_image_eq_of_order hU ?_ ?_ ?_
  · intro u _ v _ h
    simp only at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    all_goals
      obtain ⟨hs, ht⟩ := Prod.mk.inj h
      try omega
    exact Prod.ext hs (by omega)
  · intro u _
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  · intro u hu v hv hs hlt
    have hs' : u.1 = v.1 := by split_ifs at hs <;> exact hs
    have hvx : v ≠ x := by
      rintro rfl
      rw [if_pos rfl] at hlt
      omega
    rw [if_neg hvx] at hlt
    by_cases huj : u.1 = Sum.inr j
    · have hvj : v.1 = Sum.inr j := hs'.symm.trans huj
      have hvlt : v.2 < x.2 := lt_of_le_of_ne (hmax v hv (hvj.trans hxj.symm))
        fun e => hvx (Prod.ext (hvj.trans hxj.symm) e)
      have hv' : (Raw.rank P v).2 < (Raw.rank P x).2 :=
        Raw.rank_lt_rank hv (hvj.trans hxj.symm) hvlt
      simp only [← hP, Function.comp_apply, Raw.rank_fst, huj, hvj, if_true]
      rw [Nat.mod_eq_of_lt (show (Raw.rank P v).2 + 1 < n by omega)]
      by_cases hux : u = x
      · rw [hux, htop, Nat.mod_self]
        exact Nat.succ_pos _
      · rw [if_neg hux] at hlt
        have := Raw.rank_lt_rank hu hs' (Nat.lt_of_add_lt_add_right hlt)
        rw [hP] at *
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · have hux : u ≠ x := fun e => huj (e ▸ hxj)
      rw [if_neg hux] at hlt
      simp only [Function.comp_apply, Raw.rank_fst, hs' ▸ huj, huj, if_false]
      exact Raw.rank_lt_rank hu hs' (Nat.lt_of_add_lt_add_right hlt)

/-- **Cyclic shift on a circle.**  Two placings of the end points of a raw chord set on the lines
give the same diagram up to rotations if they agree in the order on each line, except that on
the line of a circle a set `S` of uppermost points is moved below all others. -/
theorem ofRaw_sub_ofRaw_mem_rotationRel {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {φ ψ : ι × ℕ → (Fin a ⊕ Fin c) × ℕ} (hφ : Set.InjOn φ (Raw.points T : Set (ι × ℕ)))
    {j : Fin c} (S : Finset (ι × ℕ))
    (hS : ∀ x ∈ S, x ∈ Raw.points T ∧ (φ x).1 = .inr j)
    (hup : ∀ x ∈ S, ∀ y ∈ Raw.points T, (φ y).1 = .inr j → (φ x).2 < (φ y).2 → y ∈ S)
    (hline : ∀ x ∈ Raw.points T, (ψ x).1 = (φ x).1)
    (hord : ∀ x ∈ Raw.points T, ∀ y ∈ Raw.points T, (φ x).1 = (φ y).1 → (φ x).2 < (φ y).2 →
      ((φ x).1 = .inr j → x ∉ S → y ∉ S) → (ψ x).2 < (ψ y).2)
    (hcross : ∀ x ∈ Raw.points T, ∀ y ∈ Raw.points T, (φ x).1 = .inr j → (φ y).1 = .inr j →
      x ∉ S → y ∈ S → (ψ y).2 < (ψ x).2) :
    ChordAlgebra.of R _ (ofRaw (T.image (Sym2.map φ))) -
        ChordAlgebra.of R _ (ofRaw (T.image (Sym2.map ψ))) ∈ rotationRel R a c T.card := by
  classical
  induction hn : S.card generalizing φ S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    rw [ofRaw_image_eq_of_order hT hφ hline
      fun x hx y hy h1 h2 => hord x hx y hy h1 h2 fun _ _ => Finset.notMem_empty y, sub_self]
    exact zero_mem _
  | succ m ih =>
    obtain ⟨x, hxS, hmax⟩ := S.exists_max_image (fun z => (φ z).2)
      (Finset.card_pos.1 (by omega))
    obtain ⟨hxP, hxj⟩ := hS x hxS
    have htop : ∀ y ∈ Raw.points T, (φ y).1 = Sum.inr j → (φ y).2 ≤ (φ x).2 := by
      intro y hy hyj
      by_contra h
      exact h (hmax y (hup x hxS y hy hyj (not_le.1 h)))
    set φ' : ι × ℕ → (Fin a ⊕ Fin c) × ℕ :=
      fun z => if z = x then ((φ z).1, 0) else ((φ z).1, (φ z).2 + 1) with hφ'
    have e1 : ∀ z, z ≠ x → (φ' z).2 = (φ z).2 + 1 := fun z hz => by rw [hφ']; simp [hz]
    have e0 : (φ' x).2 = 0 := by rw [hφ']; simp
    have eline : ∀ z, (φ' z).1 = (φ z).1 := fun z => by rw [hφ']; dsimp only; split_ifs <;> rfl
    have hinj : Set.InjOn φ' (Raw.points T : Set (ι × ℕ)) := by
      intro u hu v hv h
      have h1 : (φ u).1 = (φ v).1 := by rw [← eline u, ← eline v, h]
      have h2 : (φ' u).2 = (φ' v).2 := by rw [h]
      by_cases hux : u = x <;> by_cases hvx : v = x
      · rw [hux, hvx]
      · rw [hux, e0, e1 v hvx] at h2; omega
      · rw [hvx, e0, e1 u hux] at h2; omega
      · rw [e1 u hux, e1 v hvx] at h2
        exact hφ hu hv (Prod.ext h1 (by omega))
    have hrot : ofRaw (T.image (Sym2.map φ')) = rotate (ofRaw (T.image (Sym2.map φ))) j := by
      have hmem : φ x ∈ Raw.points (T.image (Sym2.map φ)) := by
        rw [Raw.points_image]
        exact Finset.mem_image_of_mem _ hxP
      rw [rotate_ofRaw (hT.image hφ) hmem hxj ?_, Raw.image_image_map]
      · refine congrArg ofRaw (Raw.image_map_congr fun z hz => ?_)
        rw [hφ']
        by_cases hzx : z = x
        · simp [hzx]
        · simp only [Function.comp_apply, if_neg hzx, if_neg (fun h => hzx (hφ hz hxP h))]
      · intro y hy hy1
        rw [Raw.points_image] at hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact htop z hz (hy1.trans hxj)
    have hstep : ChordAlgebra.of R _ (ofRaw (T.image (Sym2.map φ))) -
        ChordAlgebra.of R _ (ofRaw (T.image (Sym2.map φ'))) ∈ rotationRel R a c T.card := by
      refine Submodule.subset_span ⟨ofRaw (T.image (Sym2.map φ)), j, ?_, by rw [hrot]⟩
      rw [degree_ofRaw (hT.image hφ)]
      exact Finset.card_image_of_injOn (Raw.map_injOn hφ)
    refine (sub_add_sub_cancel _ (ChordAlgebra.of R _ (ofRaw (T.image (Sym2.map φ')))) _) ▸
      add_mem hstep (ih hinj (S.erase x) ?_ ?_ ?_ ?_ ?_ ?_)
    · intro z hz
      exact ⟨(hS z (Finset.mem_of_mem_erase hz)).1,
        (eline z).trans (hS z (Finset.mem_of_mem_erase hz)).2⟩
    · intro z hz y hy hyj hlt
      obtain ⟨hzx, hzS⟩ := Finset.mem_erase.1 hz
      rw [eline] at hyj
      have hyx : y ≠ x := fun e => by rw [e, e0] at hlt; omega
      rw [e1 z hzx, e1 y hyx] at hlt
      exact Finset.mem_erase.2 ⟨hyx, hup z hzS y hy hyj (by omega)⟩
    · intro z hz
      rw [eline, hline z hz]
    · intro u hu v hv hs hlt hside
      simp only [eline] at hs hside
      have hvx : v ≠ x := fun e => by rw [e, e0] at hlt; omega
      by_cases hux : u = x
      · subst hux
        exact hcross v hv u hu (hs ▸ hxj) hxj (fun hvS => hside hxj (Finset.notMem_erase u S)
          (Finset.mem_erase.2 ⟨hvx, hvS⟩)) hxS
      · rw [e1 u hux, e1 v hvx] at hlt
        refine hord u hu v hv hs (by omega) fun hj hu' hv' => ?_
        exact hside hj (fun h => hu' (Finset.mem_of_mem_erase h))
          (Finset.mem_erase.2 ⟨hvx, hv'⟩)
    · intro u hu v hv huj hvj huS hvS
      obtain ⟨hvx, hvS'⟩ := Finset.mem_erase.1 hvS
      rw [eline] at huj hvj
      by_cases hux : u = x
      · subst hux
        refine hord v hv u hu (hvj.trans huj.symm) ?_ fun _ h => absurd hvS' h
        exact lt_of_le_of_ne (hmax v hvS') fun e =>
          hvx (hφ hv hu (Prod.ext (hvj.trans huj.symm) e))
      · exact hcross u hu v hv huj hvj (fun h => huS (Finset.mem_erase.2 ⟨hux, h⟩)) hvS'
    · rw [Finset.card_erase_of_mem hxS]
      omega

end Raw

/-! ### Gluing -/

variable {ι : Type*} [DecidableEq ι]

/-- **Cyclic shift of the pieces of a circle**, for one diagram: two gluings that agree in the
order of the pieces on each line, except that on the line of a circle the uppermost pieces `top`
are moved below all others, differ by rotations. -/
theorem glue_of_sub_glue_of_mem_rotationRel {p p' : ι → (Fin a ⊕ Fin c) × ℕ}
    (hp : Function.Injective p) (hp' : Function.Injective p') (r : ι → Bool) {j : Fin c}
    (top : Set ι) (hup : ∀ s t, (p s).1 = .inr j → (p t).1 = .inr j → s ∈ top → t ∉ top →
      (p t).2 < (p s).2 ∧ (p' s).2 < (p' t).2)
    (hline : ∀ s, (p' s).1 = (p s).1)
    (hord : ∀ s t, (p s).1 = (p t).1 → (p s).2 < (p t).2 →
      ((p s).1 = .inr j → (s ∈ top ↔ t ∈ top)) → (p' s).2 < (p' t).2)
    (D : Diagram ι) :
    ChordAlgebra.glue R p r (ChordAlgebra.of R ι D) -
        ChordAlgebra.glue R p' r (ChordAlgebra.of R ι D) ∈ rotationRel R a c D.degree := by
  classical
  rw [ChordAlgebra.glue_of R hp, ChordAlgebra.glue_of R hp', ← zsmul_sub]
  refine zsmul_mem ?_ _
  set B := 2 * D.degree
  have hB : ∀ z ∈ Raw.points D.chords, z.2 < B := fun z hz => D.snd_lt_two_mul_degree hz
  rw [show D.glue p r = ofRaw (D.chords.image (Sym2.map (glueRaw p r B))) by
      conv_lhs => rw [← ofRaw_chords D, glue_ofRaw_of_lt D.isValid_chords hp r hB],
    show D.glue p' r = ofRaw (D.chords.image (Sym2.map (glueRaw p' r B))) by
      conv_lhs => rw [← ofRaw_chords D, glue_ofRaw_of_lt D.isValid_chords hp' r hB]]
  refine ofRaw_sub_ofRaw_mem_rotationRel D.isValid_chords
    (fun x hx y hy h => glueRaw_inj hp r (hB x hx) (hB y hy) h) (j := j)
    ((Raw.points D.chords).filter fun z => (p z.1).1 = .inr j ∧ z.1 ∈ top) ?_ ?_
    (fun x _ => hline x.1) ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2.1⟩
  · intro x hx y hy hyj hlt
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hy, hyj, ?_⟩
    by_contra hyt
    exact absurd hlt (glueRaw_lt_of_piece_lt p r (hB y hy) (hB x hx.1)
      (hup x.1 y.1 hx.2.1 hyj hx.2.2 hyt).1).not_gt
  · intro x hx y hy hs hlt hside
    rcases Nat.lt_trichotomy (p x.1).2 (p y.1).2 with hl | he | hg
    · refine glueRaw_lt_of_piece_lt p' r (hB x hx) (hB y hy) (hord x.1 y.1 hs hl fun hj => ?_)
      refine ⟨fun hxt => ?_, fun hyt => ?_⟩
      · by_contra hyt
        exact absurd hl (hup x.1 y.1 hj (hs.symm.trans hj) hxt hyt).1.not_gt
      · by_contra hxt
        exact hside hj (fun h => hxt (Finset.mem_filter.1 h).2.2)
          (Finset.mem_filter.2 ⟨hy, hs.symm.trans hj, hyt⟩)
    · have hxy : x.1 = y.1 := hp (Prod.ext hs he)
      unfold glueRaw at hlt ⊢
      simp only [hxy] at hlt ⊢
      omega
    · exact absurd hlt (glueRaw_lt_of_piece_lt p r (hB y hy) (hB x hx) hg).not_gt
  · intro x hx y hy hxj hyj hxS hyS
    rw [Finset.mem_filter] at hxS hyS
    refine glueRaw_lt_of_piece_lt p' r (hB y hy) (hB x hx)
      (hup y.1 x.1 hyj hxj hyS.2.2 fun h => hxS ⟨hx, hxj, h⟩).2

/-- **Cyclic shift of the pieces of a circle**, in each degree of a formal sum. -/
theorem glue_sub_glue_mem_rotationRel {p p' : ι → (Fin a ⊕ Fin c) × ℕ}
    (hp : Function.Injective p) (hp' : Function.Injective p') (r : ι → Bool) {j : Fin c}
    (top : Set ι) (hup : ∀ s t, (p s).1 = .inr j → (p t).1 = .inr j → s ∈ top → t ∉ top →
      (p t).2 < (p s).2 ∧ (p' s).2 < (p' t).2)
    (hline : ∀ s, (p' s).1 = (p s).1)
    (hord : ∀ s t, (p s).1 = (p t).1 → (p s).2 < (p t).2 →
      ((p s).1 = .inr j → (s ∈ top ↔ t ∈ top)) → (p' s).2 < (p' t).2)
    (X : CompletedChordAlgebra R ι) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin a ⊕ Fin c)) d
        (CompletedChordAlgebra.glue R p r X - CompletedChordAlgebra.glue R p' r X) ∈
      rotationRel R a c d := by
  rw [map_sub, CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_glue]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (GradedCompletion.component_mem d X)
  · rintro _ ⟨D, hD, rfl⟩
    exact hD ▸ glue_of_sub_glue_of_mem_rotationRel hp hp' r top hup hline hord D
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  · intro z x _ hx
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ z hx


/-! ### Stacking -/

variable {μ : Type*} [DecidableEq μ] {a' : ℕ}

/-- The chords of a diagram `E` on more strands put beside those of a diagram `D` on the lines. -/
private def beside (E : Diagram μ) (D : Diagram (Fin a ⊕ Fin c)) :
    Finset (Sym2 ((μ ⊕ (Fin a ⊕ Fin c)) × ℕ)) :=
  D.chords.image (Sym2.map (Prod.map Sum.inr id)) ∪
    E.chords.image (Sym2.map (Prod.map Sum.inl id))

/-- The chords of two diagrams side by side form a valid set, with as many chords as the two
diagrams, and the diagram of this set is the product of the two diagrams. -/
private theorem beside_spec [Fintype μ] (E : Diagram μ) (D : Diagram (Fin a ⊕ Fin c)) :
    Raw.IsValid (beside E D) ∧ (beside E D).card = E.degree + D.degree ∧
      ChordAlgebra.pull R Sum.getLeft? (ChordAlgebra.of R μ E) *
          ChordAlgebra.pull R Sum.getRight? (ChordAlgebra.of R _ D) =
        ChordAlgebra.of R _ (ofRaw (beside E D)) := by
  classical
  have hl : Function.Injective (Prod.map (Sum.inl : μ → μ ⊕ (Fin a ⊕ Fin c)) (id : ℕ → ℕ)) :=
    Sum.inl_injective.prodMap Function.injective_id
  have hr : Function.Injective
      (Prod.map (Sum.inr : Fin a ⊕ Fin c → μ ⊕ (Fin a ⊕ Fin c)) (id : ℕ → ℕ)) :=
    Sum.inr_injective.prodMap Function.injective_id
  have hA := E.isValid_chords.image hl.injOn
  have hB := D.isValid_chords.image hr.injOn
  have hdisj : Disjoint (Raw.points (D.chords.image (Sym2.map
      (Prod.map (Sum.inr : Fin a ⊕ Fin c → μ ⊕ (Fin a ⊕ Fin c)) id))))
      (Raw.points (E.chords.image (Sym2.map (Prod.map Sum.inl id)))) := by
    rw [Raw.points_image, Raw.points_image, Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h2
    exact Sum.inl_ne_inr (congrArg Prod.fst hv)
  refine ⟨hB.union hA hdisj, ?_, ?_⟩
  · rw [beside, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (Sym2.map.injective hr),
      Finset.card_image_of_injective _ (Sym2.map.injective hl)]
    · exact Nat.add_comm _ _
    · rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨u, hu⟩ : ∃ u, u ∈ z := z.ind fun u v => ⟨u, Sym2.mem_mk_left u v⟩
      exact Finset.disjoint_left.1 hdisj (Raw.mem_points.2 ⟨z, h1, hu⟩)
        (Raw.mem_points.2 ⟨z, h2, hu⟩)
  · have el : ChordAlgebra.pull R Sum.getLeft? (ChordAlgebra.of R μ E) = ChordAlgebra.of R
        (μ ⊕ (Fin a ⊕ Fin c)) (ofRaw (E.chords.image (Sym2.map (Prod.map Sum.inl id)))) := by
      rw [ChordAlgebra.pull_eq_glue_of_injective (e := Sum.inl) (fun k i => by
          cases k <;> simp [eq_comm]),
        ChordAlgebra.glue_of R (fun x y h => Sum.inl_injective (Prod.mk.inj h).1)]
      conv_lhs => rw [← ofRaw_chords E]
      rw [glueSign_ofRaw E.isValid_chords, glue_ofRaw E.isValid_chords
        (fun x y h => Sum.inl_injective (Prod.mk.inj h).1) (fun _ => false)
        (φ := Prod.map Sum.inl id)
        (fun _ _ => rfl) (fun _ _ _ _ _ h => absurd h (lt_irrefl _))
        (fun _ _ _ _ _ h => by simpa using h)]
      simp
    have er : ChordAlgebra.pull R Sum.getRight? (ChordAlgebra.of R _ D) = ChordAlgebra.of R
        (μ ⊕ (Fin a ⊕ Fin c)) (ofRaw (D.chords.image (Sym2.map (Prod.map Sum.inr id)))) := by
      rw [ChordAlgebra.pull_eq_glue_of_injective (e := Sum.inr) (fun k i => by
          cases k <;> simp [eq_comm]),
        ChordAlgebra.glue_of R (fun x y h => Sum.inr_injective (Prod.mk.inj h).1)]
      conv_lhs => rw [← ofRaw_chords D]
      rw [glueSign_ofRaw D.isValid_chords, glue_ofRaw D.isValid_chords
        (fun x y h => Sum.inr_injective (Prod.mk.inj h).1) (fun _ => false)
        (φ := Prod.map Sum.inr id)
        (fun _ _ => rfl) (fun _ _ _ _ _ h => absurd h (lt_irrefl _))
        (fun _ _ _ _ _ h => by simpa using h)]
      simp
    rw [el, er, ← map_mul,
      ← ofRaw_union_image_add hA hB (Sum.elim (fun _ => 0) fun s => D.count s) ?_]
    · refine congrArg (fun U => ChordAlgebra.of R _ (ofRaw (_ ∪ U))) ?_
      rw [Raw.image_image_map]
      exact Raw.image_map_congr fun z _ => rfl
    · intro z hz
      rw [Raw.points_image] at hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      exact (D.mem_points_iff u.1 u.2).1 hu

/-- **Stacking respects the moves**, for one diagram: strands that join only the lines of the
intervals are glued to a diagram on intervals and circles, and moving the end points of a circle
one step round it gives the same up to rotations. -/
theorem glue_of_mul_sub_mem_rotationRel [Fintype μ]
    {p : μ ⊕ (Fin a ⊕ Fin c) → (Fin a' ⊕ Fin c) × ℕ} (hp : Function.Injective p)
    {r : μ ⊕ (Fin a ⊕ Fin c) → Bool} (hcirc : ∀ j, (p (.inr (.inr j))).1 = .inr j)
    (honly : ∀ s j, (p s).1 = .inr j → s = .inr (.inr j))
    (hturn : ∀ j, r (.inr (.inr j)) = false) (E : Diagram μ) (D : Diagram (Fin a ⊕ Fin c))
    (j : Fin c) :
    ChordAlgebra.glue R p r (ChordAlgebra.pull R Sum.getLeft? (ChordAlgebra.of R μ E) *
        ChordAlgebra.pull R Sum.getRight?
          (ChordAlgebra.of R _ D - ChordAlgebra.of R _ (rotate D j)))
      ∈ rotationRel R a' c (E.degree + D.degree) := by
  classical
  set P := Raw.points D.chords with hP
  set n := (P.filter fun y => y.1 = Sum.inr j).card with hn
  set sh : (Fin a ⊕ Fin c) × ℕ → (Fin a ⊕ Fin c) × ℕ :=
    fun z => if z.1 = .inr j then (z.1, (z.2 + 1) % n) else z with hsh
  set Q := P.image sh with hQ
  set τ : (μ ⊕ (Fin a ⊕ Fin c)) × ℕ → (μ ⊕ (Fin a ⊕ Fin c)) × ℕ :=
    fun z => z.1.elim (fun m => (.inl m, z.2))
      fun s => Prod.map Sum.inr id (Raw.rank Q (sh (s, z.2))) with hτ
  have hn' : ∀ z ∈ P, z.1 = Sum.inr j → z.2 < n := fun z hz hzj => by
    have h := (D.mem_points_iff z.1 z.2).1 hz
    rwa [hzj] at h
  have hsh1 : ∀ z, (sh z).1 = z.1 := fun z => by rw [hsh]; dsimp only; split_ifs <;> rfl
  have hshj : ∀ z ∈ P, z.1 = Sum.inr j →
      (sh z).2 = if z.2 + 1 = n then 0 else z.2 + 1 := fun z hz hzj => by
    rw [hsh]
    simp only [hzj, if_true]
    have := hn' z hz hzj
    by_cases h : z.2 + 1 = n
    · rw [if_pos h, h, Nat.mod_self]
    · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]
  have hshinj : Set.InjOn sh (P : Set ((Fin a ⊕ Fin c) × ℕ)) := by
    intro u hu v hv h
    have h1 : u.1 = v.1 := by rw [← hsh1 u, ← hsh1 v, h]
    by_cases huj : u.1 = Sum.inr j
    · have h2 : (sh u).2 = (sh v).2 := by rw [h]
      rw [hshj u hu huj, hshj v hv (h1 ▸ huj)] at h2
      refine Prod.ext h1 ?_
      split_ifs at h2 <;> omega
    · rw [hsh] at h
      simpa [huj, h1 ▸ huj] using h
  have hrot : (rotate D j).chords = D.chords.image (Sym2.map (Raw.rank Q ∘ sh)) := by
    rw [rotate, chords_ofRaw_of_isValid (D.isValid_chords.image hshinj), Raw.normalize,
      Raw.points_image, Raw.image_image_map]
  have hbeside : beside E (rotate D j) = (beside E D).image (Sym2.map τ) := by
    rw [beside, beside, hrot, Finset.image_union, Raw.image_image_map, Raw.image_image_map,
      Raw.image_image_map]
    exact congrArg₂ (· ∪ ·) (Raw.image_map_congr fun _ _ => rfl)
      (Raw.image_map_congr fun _ _ => rfl)
  obtain ⟨hU, hcard, hprod⟩ := beside_spec (R := R) E D
  obtain ⟨hU', -, hprod'⟩ := beside_spec (R := R) E (rotate D j)
  rw [map_sub, mul_sub, map_sub, hprod, hprod', ChordAlgebra.glue_of R hp,
    ChordAlgebra.glue_of R hp]
  rw [hbeside] at hU' ⊢
  have hmem : ∀ z ∈ Raw.points (beside E D),
      ∀ s, z.1 = Sum.inr s → (s, z.2) ∈ P := by
    intro z hz s hzs
    rw [beside, Raw.points_union, Raw.points_image, Raw.points_image, Finset.mem_union] at hz
    rcases hz with hz | hz <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
    · obtain rfl : u.1 = s := Sum.inr_injective hzs
      exact hu
    · exact absurd hzs (by simp)
  have hτ1 : ∀ z, (τ z).1 = z.1 := by
    rintro ⟨m | s, h⟩
    · rfl
    · exact congrArg Sum.inr (hsh1 (s, h))
  have hτinj : Set.InjOn τ (Raw.points (beside E D) : Set ((μ ⊕ (Fin a ⊕ Fin c)) × ℕ)) := by
    rintro ⟨m | s, h⟩ hu ⟨m' | s', h'⟩ hv e
    · exact e
    · exact absurd (congrArg Prod.fst e) (by simp [hτ])
    · exact absurd (congrArg Prod.fst e) (by simp [hτ])
    · have h1 := Raw.rank_injOn Q (Finset.mem_image_of_mem sh (hmem _ hu s rfl))
        (Finset.mem_image_of_mem sh (hmem _ hv s' rfl))
        ((Sum.inr_injective.prodMap Function.injective_id) e)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hshinj (hmem _ hu s rfl) (hmem _ hv s' rfl) h1)
      rfl
  have hsign : glueSign r (ofRaw ((beside E D).image (Sym2.map τ))) =
      glueSign r (ofRaw (beside E D)) := by
    rw [glueSign_ofRaw hU', glueSign_ofRaw hU, Raw.points_image, Finset.filter_image,
      Finset.card_image_of_injOn (hτinj.mono fun z hz =>
        Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1)]
    congr 2
    exact Finset.filter_congr fun z _ => by rw [hτ1]
  rw [hsign, ← zsmul_sub, ← hcard]
  refine zsmul_mem ?_ _
  obtain ⟨B, hB⟩ := exists_forall_snd_lt (beside E D ∪ (beside E D).image (Sym2.map τ))
  have hB1 : ∀ z ∈ Raw.points (beside E D), z.2 < B := fun z hz =>
    hB z (by rw [Raw.points_union]; exact Finset.mem_union_left _ hz)
  have hB2 : ∀ z ∈ Raw.points ((beside E D).image (Sym2.map τ)), z.2 < B := fun z hz =>
    hB z (by rw [Raw.points_union]; exact Finset.mem_union_right _ hz)
  have hBτ : ∀ z ∈ Raw.points (beside E D), (τ z).2 < B := fun z hz =>
    hB2 _ (by rw [Raw.points_image]; exact Finset.mem_image_of_mem _ hz)
  rw [glue_ofRaw_of_lt hU hp r hB1, glue_ofRaw_of_lt hU' hp r hB2, Raw.image_image_map]
  refine ofRaw_sub_ofRaw_mem_rotationRel hU
    (fun x hx y hy h => glueRaw_inj hp r (hB1 x hx) (hB1 y hy) h) (j := j)
    ((Raw.points (beside E D)).filter fun z => z.1 = .inr (.inr j) ∧ z.2 + 1 = n) ?_ ?_
    (fun x _ => congrArg (fun s => (p s).1) (hτ1 x)) ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨hx.1, (congrArg (fun s => (p s).1) hx.2.1).trans (hcirc j)⟩
  · intro x hx y hy hyj hlt
    rw [Finset.mem_filter] at hx
    have hyj' := honly _ _ hyj
    have hlt' : (x.2 : ℕ) < y.2 := by
      simp only [glueRaw, hx.2.1, hyj', hturn] at hlt
      simpa using hlt
    have := hn' _ (hmem y hy _ hyj') rfl
    simp only at this
    omega
  · intro x hx y hy hs hlt hside
    show ((glueRaw p r B) (τ x)).2 < ((glueRaw p r B) (τ y)).2
    rcases Nat.lt_trichotomy (p x.1).2 (p y.1).2 with hl | he | hg
    · exact glueRaw_lt_of_piece_lt p r (hBτ x hx) (hBτ y hy) (by rwa [hτ1, hτ1])
    · have hxy : x.1 = y.1 := hp (Prod.ext hs he)
      have hlt' : if r x.1 then y.2 < x.2 else x.2 < y.2 := by
        have := hB1 x hx
        have := hB1 y hy
        simp only [glueRaw, ← hxy] at hlt
        split_ifs at hlt ⊢ <;> omega
      obtain ⟨sx, u⟩ := x
      obtain ⟨sy, v⟩ := y
      simp only at hxy hlt'
      subst hxy
      have mono : ∀ {u v : ℕ}, (sx, u) ∈ Raw.points (beside E D) →
          (sx, v) ∈ Raw.points (beside E D) → u < v →
          (sx = .inr (.inr j) → v + 1 ≠ n) → (τ (sx, u)).2 < (τ (sx, v)).2 := by
        intro u v hu hv huv htop
        rcases sx with m | s
        · exact huv
        · refine Raw.rank_lt_rank (Finset.mem_image_of_mem sh (hmem _ hu s rfl))
            (by rw [hsh1, hsh1]) ?_
          by_cases hsj : s = Sum.inr j
          · subst hsj
            have := hn' _ (hmem _ hv _ rfl) rfl
            have := htop rfl
            rw [hshj _ (hmem _ hu _ rfl) rfl, hshj _ (hmem _ hv _ rfl) rfl]
            simp only at *
            split_ifs <;> omega
          · simpa [hsh, hsj] using huv
      by_cases hr : r sx = true
      · rw [if_pos hr] at hlt'
        have := glueRaw_lt_of_lt p r (x := τ (sx, v)) (y := τ (sx, u)) (hBτ _ hx)
          (by rw [hτ1, hτ1]) (mono hy hx hlt' fun e => by simp [e, hturn] at hr)
        rwa [if_pos (show r (τ (sx, v)).1 = true by rw [hτ1]; exact hr)] at this
      · rw [if_neg hr] at hlt'
        have := glueRaw_lt_of_lt p r (x := τ (sx, u)) (y := τ (sx, v)) (hBτ _ hy)
          (by rw [hτ1, hτ1]) (mono hx hy hlt' fun e hv => by
            subst e
            exact hside (hcirc j) (fun h => by
              have := (Finset.mem_filter.1 h).2.2
              simp only at this
              omega) (Finset.mem_filter.2 ⟨hy, rfl, hv⟩))
        rwa [if_neg (show ¬r (τ (sx, u)).1 = true by rw [hτ1]; exact hr)] at this
    · exact absurd hlt (glueRaw_lt_of_piece_lt p r (hB1 y hy) (hB1 x hx) hg).not_gt
  · intro x hx y hy hxj hyj hxS hyS
    rw [Finset.mem_filter] at hxS hyS
    have hx' := honly _ _ hxj
    obtain ⟨sx, u⟩ := x
    obtain ⟨sy, v⟩ := y
    simp only at hx' hyS
    subst hx'
    obtain ⟨-, rfl, hv⟩ := hyS
    have hu : u + 1 ≠ n := fun h => hxS ⟨hx, rfl, h⟩
    have hlt : (τ (Sum.inr (Sum.inr j), v)).2 < (τ (Sum.inr (Sum.inr j), u)).2 := by
      refine Raw.rank_lt_rank (Finset.mem_image_of_mem sh (hmem _ hy _ rfl))
        (by rw [hsh1, hsh1]) ?_
      rw [hshj _ (hmem _ hy _ rfl) rfl, hshj _ (hmem _ hx _ rfl) rfl, if_pos hv, if_neg hu]
      exact Nat.succ_pos _
    have := glueRaw_lt_of_lt p r (x := τ (Sum.inr (Sum.inr j), v))
      (y := τ (Sum.inr (Sum.inr j), u)) (hBτ _ hx) (by rw [hτ1, hτ1]) hlt
    rwa [if_neg (show ¬r (τ (Sum.inr (Sum.inr j), v)).1 = true by simp [hτ1, hturn])] at this

/-- **Stacking respects the moves**: strands that join only the lines of the intervals carry a
relation to a relation, in each degree. -/
theorem glue_mul_mem_rotationRel [Fintype μ]
    {p : μ ⊕ (Fin a ⊕ Fin c) → (Fin a' ⊕ Fin c) × ℕ} (hp : Function.Injective p)
    {r : μ ⊕ (Fin a ⊕ Fin c) → Bool} (hcirc : ∀ j, (p (.inr (.inr j))).1 = .inr j)
    (honly : ∀ s j, (p s).1 = .inr j → s = .inr (.inr j))
    (hturn : ∀ j, r (.inr (.inr j)) = false) (x : CompletedChordAlgebra R μ)
    {X : CompletedChordAlgebra R (Fin a ⊕ Fin c)}
    (hX : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart R _) d X ∈ rotationRel R a c d)
    (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin a' ⊕ Fin c)) d
        (CompletedChordAlgebra.glue R p r (CompletedChordAlgebra.pull R Sum.getLeft? x *
          CompletedChordAlgebra.pull R Sum.getRight? X)) ∈ rotationRel R a' c d := by
  rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_mul, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    ← Finset.mem_antidiagonal.1 he]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (GradedCompletion.component_mem e.1 x)
  · rintro _ ⟨E, hE, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hX e.2)
    · rintro _ ⟨D, j, hD, rfl⟩
      rw [← hE, ← hD]
      exact glue_of_mul_sub_mem_rotationRel hp hcirc honly hturn E D j
    · simp
    · intro u v _ _ hu hv
      rw [map_add, mul_add, map_add]
      exact add_mem hu hv
    · intro z u _ hu
      rw [map_smul, mul_smul_comm, map_smul]
      exact Submodule.smul_mem _ z hu
  · simp
  · intro u v _ _ hu hv
    rw [map_add, add_mul, map_add]
    exact add_mem hu hv
  · intro z u _ hu
    rw [map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ z hu

end StandardForms.AssociatorIndependence
