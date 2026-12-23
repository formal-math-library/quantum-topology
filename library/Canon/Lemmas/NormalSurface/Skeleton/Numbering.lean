/-
The pieces of any configuration in a tetrahedron, numbered by their layers.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Trace
import Canon.Lemmas.NormalSurface.Skeleton.Arrangement
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs

/-!
# Numbering a configuration of pieces

The arcs at a corner of a face are numbered by the points nearer to the corner on an edge at it,
so this number depends on the edge and not on the face.  Hence the triangles at a corner come
first and in one order in all three faces, and the squares come in one order from either side.

## Main results

* `NormalSurface.exists_layered_numbering`: disjoint pieces of compatible numbers can be renumbered
  so that their arcs have the numbers `NormalSurface.pieceLayer`.
-/

open Set Function TetrahedralGluing

namespace NormalSurface

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- Across a crossed edge a square leaves its arc at the other end, and so does an octagon across
some edge. -/
theorem exists_arc_across : ∀ (k : Fin 10) (a b : Fin 4), 4 ≤ k.val → arcNumber k a b = 1 →
    ∃ c a', c ≠ a ∧ c ≠ b ∧ a' ≠ b ∧ a' ≠ c ∧ arcNumber k a' c = 1 ∧ arcNumber k a' b = 0 := by
  decide

/-- Across every edge at its arc a square leaves its arc at the other end. -/
theorem square_arc_across : ∀ (k : Fin 10) (a b c a' : Fin 4), 4 ≤ k.val → k.val < 7 →
    arcNumber k a b = 1 → c ≠ a → c ≠ b → a' ≠ a → a' ≠ b → a' ≠ c →
      arcNumber k a' c = 1 ∧ arcNumber k a' b = 0 ∧ arcNumber k a c = 0 := by
  decide

/-- The arcs of a triangle are at its corner, and it crosses an edge there once. -/
theorem triangle_arc : ∀ (k : Fin 10) (a b : Fin 4), k.val < 4 → arcNumber k a b = 1 →
    b.val = k.val ∧ ∀ c, c ≠ a → c ≠ b → arcNumber k a b + arcNumber k a c = 1 := by
  decide

/-- A middle type whose pieces occur makes up the arcs at a corner with the triangles there. -/
theorem arcSum_eq_add (hx : IsCompatible x) {t : τ} {k : Fin 10} (hk : IsMiddleType k)
    (hpos : x (t, k) ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    arcSum x (t, a) b = x (t, b.castLE (by norm_num)) + arcNumber k a b * x (t, k) := by
  classical
  have hne : b.castLE (by norm_num) ≠ k := fun e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castLE] at this
    unfold IsMiddleType at hk
    omega
  rw [arcSum, ← Finset.sum_subset (Finset.subset_univ {b.castLE (by norm_num), k})]
  · rw [Finset.sum_pair hne, arcNumber_corner hab, one_mul]
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    by_contra hl0
    have hl1 : arcNumber l a b = 1 :=
      le_antisymm (arcNumber_le_one _ _ _) (Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hl0))
    have hlm : IsMiddleType l :=
      (eq_or_isMiddleType_of_arcNumber hl1).resolve_left fun e => hl.1 (Fin.ext e)
    rcases hx t k l hk hlm (Ne.symm hl.2) with h | h
    exacts [hpos h, hl0 (by rw [h, mul_zero])]

open scoped Classical in
/-- **The pieces of a configuration can be numbered by their layers.** -/
theorem exists_layered_numbering (hx : IsCompatible x) (t : τ)
    (hoct : ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)))
    (hD : ∀ p, IsPieceOfType p.1 (D p)) (hd : Pairwise fun p q => Disjoint (D p) (D q)) :
    ∃ D' : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D' p)) ∧ Pairwise (fun p q => Disjoint (D' p) (D' q)) ∧
        (⋃ p, D' p) = ⋃ p, D p ∧
        ∀ a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
          layoutUnion (fun b => arcSum x (t, a) b) L = (⋃ p, D p) ∩ faceSet a ∧
          ∀ p : Σ k : Fin 10, Fin (x (t, k)), D' p ∩ faceSet a =
            ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i), L b i := by
  set U := ⋃ p, D p with hU
  choose A hA hA0 hAd hAU using fun p a => (hD p).exists_trace a
  have hsub : ∀ p a b, A p a b ⊆ D p := fun p a b y hy =>
    ((hAU p a).symm.subset (mem_iUnion.2 ⟨b, hy⟩)).1
  -- the layouts
  have hlayout : ∀ a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
      layoutUnion (fun b => arcSum x (t, a) b) L = U ∩ faceSet a ∧
        ∀ p b, arcNumber p.1 a b = 1 → ∃ i < arcSum x (t, a) b, L b i = A p a b := fun a => by
    obtain ⟨L, hL, hLU, hmem⟩ := exists_isArcLayout (a := a) (n := fun b => arcSum x (t, a) b)
      (ι := {q : (Σ k : Fin 10, Fin (x (t, k))) × Fin 4 // arcNumber q.1.1 a q.2 = 1})
      (fun q => q.1.2) (fun q => A q.1.1 a q.1.2) (fun q => hA _ _ _ q.2)
      (fun q r hqr => by
        dsimp only
        by_cases he : q.1.1 = r.1.1
        · rw [show A r.1.1 a = A q.1.1 a by rw [he]]
          exact hAd _ _ fun hb => hqr (Subtype.ext (Prod.ext he hb))
        · exact (hd he).mono (hsub _ _ _) (hsub _ _ _))
      (fun b => by
        rw [← Nat.card_coe_set_eq, Nat.card_congr (β := {p : Σ k : Fin 10, Fin (x (t, k)) //
          arcNumber p.1 a b = 1}) ⟨fun q => ⟨q.1.1.1, by
              have h : q.1.1.2 = b := q.2
              have hq := q.1.2
              rwa [h] at hq⟩, fun p => ⟨⟨(p.1, b), p.2⟩, rfl⟩,
            fun ⟨⟨⟨p, c⟩, hq⟩, hc⟩ => by subst hc; rfl, fun _ => rfl⟩,
          Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma,
          arcSum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := arcNumber_le_one k a b
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h])
    refine ⟨L, hL, ?_, fun p b hb => hmem ⟨(p, b), hb⟩⟩
    rw [hLU, hU, iUnion_inter]
    simp only [hAU]
    ext y
    simp only [mem_iUnion, Subtype.exists, exists_prop, Prod.exists]
    refine ⟨fun ⟨p, b, _, hy⟩ => ⟨p, b, hy⟩, fun ⟨p, b, hy⟩ => ⟨p, b, ?_, hy⟩⟩
    by_contra hb
    rw [hA0 p a b hb] at hy
    exact hy
  choose L hLay hLU hLA using hlayout
  choose pos hpos hLpos using hLA
  have hedge : ∀ {a b c}, a ≠ b → a ≠ c → layoutUnion (fun b => arcSum x (t, a) b) (L a) ∩
      edgeOf b c = U ∩ edgeOf b c := fun {a b c} hab hac => by
    rw [hLU, inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hab.symm hac.symm)]
  have hfin : ∀ {a b c}, a ≠ b → a ≠ c → c ≠ b → (U ∩ edgeOf b c).Finite :=
    fun {a b c} hab hac hcb =>
    hedge hab hac ▸ (hLay a).finite_inter_edgeOf hab.symm hac.symm hcb
  have hinj : ∀ p q a b h h', pos a p b h = pos a q b h' → p = q := fun p q a b h h' e => by
    by_contra hne
    obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
    obtain ⟨u, hu, -⟩ := (hA p a b h).existsUnique_end hca hcb
    have hAq : A p a b = A q a b := by rw [← hLpos a p b h, ← hLpos a q b h', e]
    exact Set.disjoint_left.1 (hd hne) (hsub p a b hu.1) (hsub q a b (hAq ▸ hu.1))
  -- the number of an arc as the number of nearer points
  have hnear : ∀ p a b c h, c ≠ a → c ≠ b → ∀ u ∈ A p a b ∩ edgeOf b c, pos a p b h =
      {y ∈ U ∩ edgeOf b c | (y : Fin 4 → ℝ) c < (u : Fin 4 → ℝ) c}.ncard := by
    intro p a b c h hca hcb u hu
    have := (hLay a).ncard_nearer hcb hca (hpos a p b h) (x := u)
      ⟨(hLpos a p b h).symm ▸ hu.1, hu.2⟩
    rw [hedge (ne_of_arcNumber h) hca.symm] at this
    exact this.symm
  -- an arc at the other end of an edge is beyond all arcs at this one
  have hacross : ∀ p a b c a' u, a' ≠ b → a' ≠ c → c ≠ b → arcNumber p.1 a' b = 0 →
      u ∈ A p a b ∩ edgeOf b c → arcNumber p.1 a' c = 1 → u ∈ A p a' c ∧
      x (t, b.castLE (by norm_num)) ≤
        {y ∈ U ∩ edgeOf b c | (y : Fin 4 → ℝ) c < (u : Fin 4 → ℝ) c}.ncard := by
    intro p a b c a' u hab hac hcb h0 hu h1
    obtain ⟨e, he⟩ := mem_iUnion.1 ((hAU p a').subset
      ⟨hsub p a b hu.1, edgeOf_subset_faceSet hab.symm hac.symm hu.2⟩)
    have he1 : arcNumber p.1 a' e = 1 := by
      by_contra hne
      rw [hA0 p a' e hne] at he
      exact he
    have hue : u ∈ A p a' c := by
      rcases eq_or_ne e c with rfl | hec
      · exact he
      have heb : b ≠ e := by
        rintro rfl
        omega
      exact absurd hu.2 ((hA p a' e he1).notMem_edgeOf heb hec.symm he)
    refine ⟨hue, ?_⟩
    have hle := (hLay a').le_ncard_nearer (b := b) hcb (hpos a' p c h1)
      ((hedge hab hac).symm ▸ hfin hab hac hcb) (x := u)
      ⟨(hLpos a' p c h1).symm ▸ hue, hu.2⟩
    rw [hedge hab hac] at hle
    refine le_trans ?_ hle
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => arcNumber k a' b * x (t, k))
      (fun k _ => Nat.zero_le _) (Finset.mem_univ (b.castLE (by norm_num))))
    rw [arcNumber_corner hab, one_mul]
  -- the middle pieces come after the triangles
  have hmid : ∀ p a b h, 4 ≤ p.1.val → x (t, b.castLE (by norm_num)) ≤ pos a p b h ∧
      pos a p b h < x (t, b.castLE (by norm_num)) + x (t, p.1) := by
    intro p a b h hk
    obtain ⟨c, a', hca, hcb, hab, hac, h1, h0⟩ := exists_arc_across p.1 a b hk h
    obtain ⟨u, hu, -⟩ := (hA p a b h).existsUnique_end hca hcb
    refine ⟨hnear p a b c h hca hcb u hu ▸ (hacross p a b c a' u hab hac hcb h0 hu h1).2, ?_⟩
    have hlt := hpos a p b h
    have hx0 : x (t, p.1) ≠ 0 := Nat.pos_iff_ne_zero.1 p.2.pos
    rwa [arcSum_eq_add hx hk hx0 (ne_of_arcNumber h), h, one_mul] at hlt
  -- so the triangles come first
  have htri : ∀ p a b h, p.1.val < 4 → pos a p b h < x (t, b.castLE (by norm_num)) := by
    intro p a b h hk
    by_contra hle
    push Not at hle
    have hlt := hpos a p b h
    obtain ⟨k, hkm, hk1, hk0⟩ : ∃ k, IsMiddleType k ∧ arcNumber k a b = 1 ∧ x (t, k) ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [arcSum, Finset.sum_eq_single (b.castLE (by norm_num)) (fun l _ hl => ?_) (by simp),
        arcNumber_corner (ne_of_arcNumber h), one_mul] at hlt
      · dsimp only at hlt
        omega
      · by_contra hl0
        have hl1 : arcNumber l a b = 1 := le_antisymm (arcNumber_le_one _ _ _)
          (Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hl0))
        exact right_ne_zero_of_mul hl0 (hno l
          ((eq_or_isMiddleType_of_arcNumber hl1).resolve_left fun e => hl (Fin.ext e)) hl1)
    rw [arcSum_eq_add hx hkm hk0 (ne_of_arcNumber h), hk1, one_mul] at hlt
    let f : Fin (x (t, k)) → Fin (x (t, k)) := fun j =>
      ⟨pos a ⟨k, j⟩ b hk1 - x (t, b.castLE (by norm_num)), by
        have := hmid ⟨k, j⟩ a b hk1 hkm
        dsimp only at this
        omega⟩
    have hf : Injective f := fun i j e => by
      have e' := congrArg Fin.val e
      have h1 := hmid ⟨k, i⟩ a b hk1 hkm
      have h2 := hmid ⟨k, j⟩ a b hk1 hkm
      simp only [f] at e'
      exact eq_of_heq (Sigma.mk.inj_iff.1 (hinj ⟨k, i⟩ ⟨k, j⟩ a b hk1 hk1 (by omega))).2
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hf)
      ⟨pos a p b h - x (t, b.castLE (by norm_num)), by omega⟩
    have h1 := hmid ⟨k, j⟩ a b hk1 hkm
    have e := congrArg Fin.val hj
    simp only [f] at e
    have := congrArg Sigma.fst (hinj ⟨k, j⟩ p a b hk1 h (by omega))
    unfold IsMiddleType at hkm
    simp only at this
    omega
  -- the layers
  have hex : ∀ p : Σ k : Fin 10, Fin (x (t, k)), ∃ j : Fin (x (t, p.1)),
      ∀ a b h, pos a p b h = pieceLayer x t p.1 j b := by
    intro p
    obtain ⟨a₀, b₀, h₀, hb₀⟩ : ∃ a₀ b₀, arcNumber p.1 a₀ b₀ = 1 ∧
        (4 ≤ p.1.val → p.1.val < 7 → b₀ = 0) :=
      (by decide : ∀ k : Fin 10, ∃ a₀ b₀, arcNumber k a₀ b₀ = 1 ∧
        (4 ≤ k.val → k.val < 7 → b₀ = (0 : Fin 4))) p.1
    rcases lt_or_ge p.1.val 4 with hk | hk
    · -- a triangle
      obtain ⟨hb, -⟩ := triangle_arc p.1 a₀ b₀ hk h₀
      have hpb : b₀.castLE (by norm_num) = p.1 := Fin.ext hb
      refine ⟨⟨pos a₀ p b₀ h₀, hpb ▸ htri p a₀ b₀ h₀ hk⟩, fun a b h => ?_⟩
      obtain ⟨hb', hone⟩ := triangle_arc p.1 a b hk h
      obtain rfl : b = b₀ := Fin.ext (hb'.trans hb.symm)
      rw [pieceLayer, if_pos hb'.symm]
      show pos a p b h = pos a₀ p b h₀
      rcases eq_or_ne a a₀ with rfl | hne
      · rfl
      obtain ⟨c, hca, hcb, hca₀⟩ :=
        (by decide : ∀ a b a₀ : Fin 4, ∃ c, c ≠ a ∧ c ≠ b ∧ c ≠ a₀) a b a₀
      obtain ⟨u, hu, -⟩ := (hA p a b h).existsUnique_end hca hcb
      obtain ⟨u₀, hu₀, -⟩ := (hA p a₀ b h₀).existsUnique_end hca₀ hcb
      rw [hnear p a b c h hca hcb u hu, hnear p a₀ b c h₀ hca₀ hcb u₀ hu₀]
      have hone' : (D p ∩ edgeOf b c).encard ≤ 1 := by
        rw [encard_inter_edgeOf (hD p) (ne_of_arcNumber h) hca.symm hcb.symm, hone c hca hcb]
        exact le_rfl
      rw [encard_le_one_iff_subsingleton.1 hone' ⟨hsub _ _ _ hu.1, hu.2⟩
        ⟨hsub _ _ _ hu₀.1, hu₀.2⟩]
    have hx0 : x (t, p.1) ≠ 0 := Nat.pos_iff_ne_zero.1 p.2.pos
    rcases lt_or_ge p.1.val 7 with hk7 | hk7
    · -- a square
      obtain rfl := hb₀ hk hk7
      have hm₀ := hmid p a₀ 0 h₀ hk
      refine ⟨⟨pos a₀ p 0 h₀ - x (t, (0 : Fin 4).castLE (by norm_num)), by omega⟩,
        fun a b h => ?_⟩
      have hadj : ∀ a b c a' h h', c ≠ a → c ≠ b → a' ≠ a → a' ≠ b → a' ≠ c →
          pos a p b h + pos a' p c h' + 1 =
            x (t, b.castLE (by norm_num)) + x (t, c.castLE (by norm_num)) + x (t, p.1) := by
        intro a b c a' h h' hca hcb hna hab hac
        obtain ⟨-, h0, hc0⟩ := square_arc_across p.1 a b c a' hk hk7 h hca hcb hna hab hac
        obtain ⟨u, hu, -⟩ := (hA p a b h).existsUnique_end hca hcb
        have huc := (hacross p a b c a' u hab hac hcb h0 hu h').1
        have hba := ne_of_arcNumber h
        have htot : (U ∩ edgeOf b c).ncard =
            x (t, b.castLE (by norm_num)) + x (t, c.castLE (by norm_num)) + x (t, p.1) := by
          rw [ncard_def, hU, iUnion_inter, encard_iUnion_of_finite fun q r hqr =>
            (hd hqr).mono inter_subset_left inter_subset_left, finsum_eq_sum_of_fintype,
            show x (t, b.castLE (by norm_num)) + x (t, c.castLE (by norm_num)) + x (t, p.1) =
              arcSum x (t, a) b + arcSum x (t, a) c by
              rw [arcSum_eq_add hx hk hx0 hba, arcSum_eq_add hx hk hx0 hca.symm, h, hc0]
              ring]
          simp only [encard_inter_edgeOf (hD _) hba hca.symm hcb.symm, ← Nat.cast_sum,
            ENat.toNat_natCast, arcSum, ← Finset.sum_add_distrib, Fintype.sum_sigma,
            Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hnear p a b c h hca hcb u hu,
          hnear p a' c b h' hab.symm hcb.symm u ⟨huc, edgeOf_comm b c ▸ hu.2⟩, ← htot,
          edgeOf_comm c b]
        have hf := hfin hba hca.symm hcb
        have huU : u ∈ U ∩ edgeOf b c := ⟨mem_iUnion.2 ⟨p, hsub _ _ _ hu.1⟩, hu.2⟩
        have hsum : ∀ y ∈ edgeOf b c, (y : Fin 4 → ℝ) b + (y : Fin 4 → ℝ) c = 1 :=
          fun y hy => add_eq_one_of_mem_edgeOf hcb.symm hy
        rw [← ncard_union_eq (Set.disjoint_left.2 fun y hy hy' => by
            linarith [hy.2, hy'.2, hsum y hy.1.2, hsum u hu.2])
          (hf.subset fun y hy => hy.1) (hf.subset fun y hy => hy.1),
          ← ncard_insert_of_notMem (a := u) (by rintro (⟨-, hy⟩ | ⟨-, hy⟩) <;> exact lt_irrefl _ hy)
            ((hf.subset fun y hy => hy.1).union (hf.subset fun y hy => hy.1))]
        congr 1
        ext y
        constructor
        · rintro (rfl | ⟨hy, -⟩ | ⟨hy, -⟩) <;> assumption
        · intro hy
          rcases lt_trichotomy ((y : Fin 4 → ℝ) c) ((u : Fin 4 → ℝ) c) with hl | hl | hl
          · exact Or.inr (Or.inl ⟨hy, hl⟩)
          · exact Or.inl (injOn_edge hcb.symm hy.2 hu.2 hl)
          · exact Or.inr (Or.inr ⟨hy, by linarith [hsum y hy.2, hsum u hu.2]⟩)
      -- the corners off the side of `0` count backwards
      have hflip : ∀ c a h, c ≠ 0 → c.val ≠ p.1.val - 3 → pos a p c h + pos a₀ p 0 h₀ + 1 =
          x (t, c.castLE (by norm_num)) + x (t, (0 : Fin 4).castLE (by norm_num)) +
            x (t, p.1) := by
        intro c a h hc0 hcm
        obtain ⟨h1, h2, h3⟩ := (by decide : ∀ (k : Fin 10) (a₀ a c : Fin 4), 4 ≤ k.val →
          k.val < 7 → arcNumber k a₀ 0 = 1 → arcNumber k a c = 1 → c ≠ 0 → c.val ≠ k.val - 3 →
            c ≠ a₀ ∧ a ≠ a₀ ∧ a ≠ 0) p.1 a₀ a c hk hk7 h₀ h hc0 hcm
        have := hadj a₀ 0 c a h₀ h h1 hc0 h2 h3 (ne_of_arcNumber h)
        omega
      have hk7' : ¬ p.1.val = b.val := by omega
      rw [pieceLayer, if_neg hk7']
      by_cases hside : b.val = 0 ∨ b.val = p.1.val - 3
      · rw [if_neg fun e => e.2 hside]
        rcases hside with hb | hb
        · obtain rfl : b = 0 := Fin.ext hb
          obtain rfl : a = a₀ := (by decide : ∀ (k : Fin 10) (a a₀ : Fin 4), 4 ≤ k.val →
            k.val < 7 → arcNumber k a 0 = 1 → arcNumber k a₀ 0 = 1 → a = a₀) p.1 a a₀ hk hk7 h h₀
          show pos a p 0 h = _ + (pos a p 0 h₀ - _)
          omega
        · obtain ⟨c, a', hca, hcb, hna, hab, hac, h', hc0, hcm⟩ := (by decide :
            ∀ (k : Fin 10) (a b : Fin 4), 4 ≤ k.val → k.val < 7 → arcNumber k a b = 1 →
              b.val = k.val - 3 → ∃ c a', c ≠ a ∧ c ≠ b ∧ a' ≠ a ∧ a' ≠ b ∧ a' ≠ c ∧
                arcNumber k a' c = 1 ∧ c ≠ (0 : Fin 4) ∧ c.val ≠ k.val - 3) p.1 a b hk hk7 h hb
          have e1 := hadj a b c a' h h' hca hcb hna hab hac
          have e2 := hflip c a' h' hc0 hcm
          show _ = _ + (pos a₀ p 0 h₀ - _)
          omega
      · rw [if_pos ⟨hk7, hside⟩]
        push Not at hside
        have e2 := hflip b a h (fun e => hside.1 (by rw [e]; rfl)) hside.2
        show _ = _ + (_ - 1 - (pos a₀ p 0 h₀ - _))
        omega
    · -- the octagon
      have hx1 : x (t, p.1) = 1 := by
        obtain ⟨o, ho⟩ : ∃ o : Fin 3, o.natAdd 7 = p.1 :=
          ⟨⟨p.1.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
        have := (Finset.single_le_sum (f := fun o : Fin 3 => x (t, o.natAdd 7))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans hoct
        rw [ho] at this
        omega
      refine ⟨⟨0, by omega⟩, fun a b h => ?_⟩
      have := hmid p a b h (by omega)
      rw [pieceLayer, if_neg (show ¬ p.1.val = b.val by omega), if_neg fun e => by omega]
      omega
  choose J hJ using hex
  let F : (Σ k : Fin 10, Fin (x (t, k))) → Σ k : Fin 10, Fin (x (t, k)) := fun p => ⟨p.1, J p⟩
  have hF : Injective F := fun p q e => by
    obtain ⟨a, b, h⟩ :=
      (by decide : ∀ k : Fin 10, ∃ a b, arcNumber k a b = 1) p.1
    have e0 : (F p).1 = (F q).1 := congrArg Sigma.fst e
    have e1 : p.1 = q.1 := e0
    have e2 : (J p : ℕ) = J q :=
      congrArg (fun r : Σ k : Fin 10, Fin (x (t, k)) => (r.2 : ℕ)) e
    exact hinj p q a b h (e1 ▸ h) (by rw [hJ p a b h, hJ q a b (e1 ▸ h), e2, e1])
  let E := Equiv.ofBijective F ⟨hF, Finite.injective_iff_surjective.1 hF⟩
  have hE : ∀ p, (E.symm p).1 = p.1 ∧ (J (E.symm p) : ℕ) = p.2 := fun p => by
    have e := E.apply_symm_apply p
    have e0 : (E (E.symm p)).1 = p.1 := congrArg Sigma.fst e
    exact ⟨e0,
      congrArg (fun r : Σ k : Fin 10, Fin (x (t, k)) => (r.2 : ℕ)) e⟩
  refine ⟨D ∘ E.symm, fun p => (hE p).1 ▸ hD _, fun p q hpq => hd (E.symm.injective.ne hpq),
    E.symm.surjective.iUnion_comp D, fun a => ⟨L a, hLay a, hLU a, fun p => ?_⟩⟩
  obtain ⟨hk, hj⟩ := hE p
  rw [Function.comp_apply, hAU]
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨b, hy⟩
    have hb : arcNumber (E.symm p).1 a b = 1 := by
      by_contra hb
      rw [hA0 _ a b hb] at hy
      exact hy
    have hbp : arcNumber p.1 a b = 1 := hk ▸ hb
    refine ⟨b, pos a _ b hb, ⟨p.2.2, hbp, ?_⟩, (hLpos a _ b hb).symm ▸ hy⟩
    rw [hJ _ a b hb, hj, hk]
  · rintro ⟨b, i, ⟨-, hb, hi⟩, hy⟩
    have hb' : arcNumber (E.symm p).1 a b = 1 := hk.symm ▸ hb
    refine ⟨b, ?_⟩
    rw [← hLpos a _ b hb', hJ _ a b hb', hj, hk]
    exact hi.symm ▸ hy

end NormalSurface
