import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Bigon

/-!
# Intersection numbers and complexity under erasing a bigon

Cycles of the smaller diagram keep their intersection numbers. With flat labels, and different
faces at the free corners, every cycle of the covering is a cycle of the smaller covering plus
flows along faces, so fitting pairings pass in both directions. When the two faces agree, either
the rank of the form drops or a piece splits, and the complexity drops.
-/

noncomputable section

open Function

namespace Canon

/-- A bilinear form has smaller rank on a subspace with a vector that is null there but not on
the whole space. -/
theorem finrank_range_compl₁₂_lt {A : Type*} [AddCommGroup A] [Module ℚ A]
    (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ) {U V : Submodule ℚ A} [FiniteDimensional ℚ V] (hle : U ≤ V) {u : A}
    (hu : u ∈ U) (hU : ∀ w ∈ U, B u w = 0) {z : A} (hz : z ∈ V) (hne : B u z ≠ 0) :
    Module.finrank ℚ (LinearMap.range (B.compl₁₂ U.subtype U.subtype)) <
      Module.finrank ℚ (LinearMap.range (B.compl₁₂ V.subtype V.subtype)) := by
  have : FiniteDimensional ℚ U := Submodule.finiteDimensional_of_le hle
  set W : Submodule ℚ V := U.comap V.subtype
  refine lt_of_le_of_lt ?_ (finrank_range_lt_of_subspace (B.compl₁₂ V.subtype V.subtype) W
    (u := ⟨u, hle hu⟩) hu (fun w hw => hU _ hw) fun e => hne (LinearMap.congr_fun e ⟨z, hz⟩))
  set g := W.subtype.dualMap ∘ₗ (B.compl₁₂ V.subtype V.subtype ∘ₗ W.subtype)
  refine finrank_range_le_of_factor B (B.compl₁₂ U.subtype U.subtype) g U.subtype
    (V.subtype.comp W.subtype) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨⟨a, hle a.2⟩, a.2⟩, rfl⟩

namespace PairedPoints

variable {P : Type*} {G : PairedPoints P} {τ : Equiv.Perm P} {X Y : P × Bool}

/-- The two points of an edge are neighbours. -/
lemma next_of_edgeEnd (τ : Equiv.Perm P) {s t : P × Bool} (e : edgeEnd τ s = t) :
    τ s.1 = t.1 ∨ τ t.1 = s.1 := by
  subst e
  obtain ⟨q, _ | _⟩ := s <;> simp

/-- Erasing a bigon only splits pieces. -/
lemma pieceSetoid_eraseBigon_le (G : PairedPoints P) {X Y : P × Bool} :
    (G.eraseBigon X Y).pieceSetoid τ ≤ G.pieceSetoid τ := by
  classical
  refine pieceSetoid_le _ τ (fun p => Relation.EqvGen.rel _ _ (Or.inl rfl)) fun p => ?_
  show Relation.EqvGen _ p ((G.keep _ _).mate p)
  rw [keep_mate]
  by_cases hp : G.IsBigonPoint X Y p
  · rw [if_neg (not_not.2 hp)]; exact Relation.EqvGen.refl _
  · rw [if_pos hp]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)

namespace IsBigonFace

variable (h : G.IsBigonFace τ X Y)

include h

/-- The deficit at a corner of a flow along faces. -/
lemma deficit_faceFlow {v : P × Bool →₀ ℚ} (hv : ∀ s, v (G.face τ s) = v s) :
    deficit τ (G.mate X.1) (Finsupp.linearCombination ℚ (edgeChain τ) v) =
      v (G.turn X) - v Y + (v (G.turn (X.1, !X.2)) - v X) := by
  have h4 := G.turn_four h.mate_left
  rw [G.turn_turn_of_ne h.mate_left] at h4
  have e := hv (edgeEnd τ (G.turn (X.1, !X.2)))
  rw [face_apply, edgeEnd_edgeEnd, h4] at e
  rw [← G.turn_fst X, deficit_eq_outflow_add, ← G.turn_opposite h.mate_left,
    outflow_linearCombination, outflow_linearCombination, h.edge_left, ← e]

/-- The defect of a flow along faces is its difference at the two free corners. -/
lemma bigonDefect_faceFlow {v : P × Bool →₀ ℚ} (hv : ∀ s, v (G.face τ s) = v s) :
    G.bigonDefect τ X Y (Finsupp.linearCombination ℚ (edgeChain τ) v) =
      v (G.turn (X.1, !X.2)) - v (G.turn (Y.1, !Y.2)) := by
  have e₁ := hv (edgeEnd τ (Y.1, !Y.2))
  rw [face_apply, edgeEnd_edgeEnd] at e₁
  have e₂ := hv X
  rw [h.symm.face_opposite] at e₂
  rw [bigonDefect, LinearMap.add_apply, h.deficit_faceFlow hv, deficit_eq_outflow_add τ Y,
    outflow_linearCombination, outflow_linearCombination, h.edge_left', ← e₁, e₂]
  ring

/-- The exchange of neighbouring visits of a bigon. -/
lemma exists_partner : ∃ π : Equiv.Perm P,
    (∀ q, G.mate (π q) = π (G.mate q)) ∧
    (∀ q, G.IsBigonPoint X Y (π q) ↔ G.IsBigonPoint X Y q) ∧
    ∀ q, G.IsBigonPoint X Y q → G.weight (π q) = -G.weight q ∧
      ∃ s : P × Bool, (s = G.turn X ∨ s = G.turn Y) ∧
        (q = s.1 ∧ π q = (edgeEnd τ s).1 ∨ π q = s.1 ∧ q = (edgeEnd τ s).1) := by
  classical
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  set π : Equiv.Perm P := Equiv.swap X.1 (G.mate Y.1) * Equiv.swap (G.mate X.1) Y.1
  have v₁ : π X.1 = G.mate Y.1 := by
    simp [π, Equiv.swap_apply_of_ne_of_ne x₁ x₂]
  have v₂ : π (G.mate Y.1) = X.1 := by
    simp [π, Equiv.swap_apply_of_ne_of_ne x₅.symm x₆.symm]
  have v₃ : π (G.mate X.1) = Y.1 := by
    simp [π, Equiv.swap_apply_of_ne_of_ne x₂.symm x₆]
  have v₄ : π Y.1 = G.mate X.1 := by
    simp [π, Equiv.swap_apply_of_ne_of_ne x₁.symm x₅]
  have v₅ : ∀ q, ¬ G.IsBigonPoint X Y q → π q = q := fun q hq => by
    simp only [IsBigonPoint, not_or] at hq
    simp [π, Equiv.swap_apply_of_ne_of_ne hq.2.1 hq.2.2.1,
      Equiv.swap_apply_of_ne_of_ne hq.1 hq.2.2.2]
  refine ⟨π, fun q => ?_, fun q => ?_, fun q hq => ?_⟩
  · by_cases hq : G.IsBigonPoint X Y q
    · rcases hq with rfl | rfl | rfl | rfl <;> simp only [v₁, v₂, v₃, v₄, G.mate_mate]
    · rw [v₅ q hq, v₅ _ ((G.eraseBigon_point X Y q).2 hq)]
  · by_cases hq : G.IsBigonPoint X Y q
    · refine iff_of_true ?_ hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [by rw [v₁]; exact Or.inr (Or.inr (Or.inr rfl)),
        by rw [v₃]; exact Or.inr (Or.inr (Or.inl rfl)),
        by rw [v₄]; exact Or.inr (Or.inl rfl), by rw [v₂]; exact Or.inl rfl]
    · rw [v₅ q hq]
  · have w : G.weight Y.1 = G.weight X.1 := by rw [weight, weight, h.flips_eq]
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by rw [v₁, G.weight_mate h.mate_right, w], G.turn Y, Or.inr rfl,
        Or.inr ⟨by rw [v₁, turn_fst], by rw [h.edge_right]⟩⟩
    · exact ⟨by rw [v₃, G.weight_mate h.mate_left, w, neg_neg], G.turn X, Or.inl rfl,
        Or.inl ⟨(G.turn_fst X).symm, by rw [v₃, h.edge_left]⟩⟩
    · exact ⟨by rw [v₄, G.weight_mate h.mate_left, w], G.turn X, Or.inl rfl,
        Or.inr ⟨by rw [v₄, turn_fst], by rw [h.edge_left]⟩⟩
    · exact ⟨by rw [v₂, G.weight_mate h.mate_right, w, neg_neg], G.turn Y, Or.inr rfl,
        Or.inl ⟨(G.turn_fst Y).symm, by rw [v₂, h.edge_right]⟩⟩

/-- Cycles of the diagram with the bigon erased keep their intersection numbers. -/
lemma inter_eraseBigon {a b : P →₀ ℚ} (ha : a ∈ (G.eraseBigon X Y).cycles τ)
    (hb : b ∈ (G.eraseBigon X Y).cycles τ) :
    G.inter τ a b = (G.eraseBigon X Y).inter τ a b := by
  classical
  obtain ⟨π, h₁, h₂, h₃⟩ := h.exists_partner
  refine inter_keep_of_partner _ h₁ (fun q => not_congr (h₂ q))
    (fun q hq => ⟨(h₃ q (not_not.1 hq)).1, ?_⟩) ha hb
  obtain ⟨s, -, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := (h₃ q (not_not.1 hq)).2
  · rw [e₂, e₁]; exact next_of_edgeEnd τ rfl
  · rw [e₁, e₂]; exact (next_of_edgeEnd τ rfl).symm

section Cover

variable {Γ Ω A : Type*} [Group Γ] [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A] {ℓ : P → Γ}
  (hX : endLabel τ ℓ (G.turn X) = 1) (hY : endLabel τ ℓ (G.turn Y) = 1)
  {Φ : Γ → Ω → A} {B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ}

include hX hY

/-- Over each element the covering has a bigon. -/
lemma lift_cover (ω : Ω) :
    (G.cover Ω).IsBigonFace (coverNext τ ℓ Ω) ((X.1, ω), X.2) ((Y.1, ω), Y.2) := by
  refine ⟨fun e => h.mate_left (congrArg Prod.fst e), fun e => h.mate_right (congrArg Prod.fst e),
    fun e => h.ne_left (congrArg Prod.fst e : _), fun e => h.ne_right (congrArg Prod.fst e : _), ?_, ?_⟩
  · rw [G.cover_turn X ω, edgeEnd_coverNext, h.edge_left, hX, one_smul]
  · rw [G.cover_turn Y ω, edgeEnd_coverNext, h.edge_right, hY, one_smul]

/-- Cycles of the covering of the smaller diagram keep their intersection numbers. -/
lemma inter_cover_eraseBigon {a b : P × Ω →₀ ℚ}
    (ha : a ∈ ((G.eraseBigon X Y).cover Ω).cycles (coverNext τ ℓ Ω))
    (hb : b ∈ ((G.eraseBigon X Y).cover Ω).cycles (coverNext τ ℓ Ω)) :
    (G.cover Ω).inter (coverNext τ ℓ Ω) a b =
      ((G.eraseBigon X Y).cover Ω).inter (coverNext τ ℓ Ω) a b := by
  classical
  obtain ⟨π, h₁, h₂, h₃⟩ := h.exists_partner
  rw [eraseBigon, cover_keep] at ha hb ⊢
  refine inter_keep_of_partner (Equiv.prodCongr _ (Equiv.refl Ω)) (fun x => ?_)
    (fun x => not_congr (h₂ x.1)) (fun x hx => ⟨?_, ?_⟩) ha hb
  · exact Prod.ext (h₁ x.1) rfl
  · exact (h₃ x.1 (not_not.1 hx)).1
  · obtain ⟨q, ω⟩ := x
    obtain ⟨s, hs, he⟩ := (h₃ q (not_not.1 hx)).2
    have hs : endLabel τ ℓ s = 1 := by rcases hs with rfl | rfl <;> assumption
    have := next_of_edgeEnd (coverNext τ ℓ Ω) (edgeEnd_coverNext τ ℓ s ω)
    rw [hs, one_smul] at this
    show coverNext τ ℓ Ω (q, ω) = (π q, ω) ∨ coverNext τ ℓ Ω (π q, ω) = (q, ω)
    rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁, ← e₁, e₂, e₁]; exact this
    · rw [e₁, e₂]; exact this.symm

/-- Pairings that fit the diagram fit it with the bigon erased. -/
theorem fits_erase (hf : G.Fits τ ℓ Φ B) : (G.eraseBigon X Y).Fits τ ℓ Φ B := fun a ha b hb => by
  classical
  rw [← h.inter_cover_eraseBigon hX hY ha hb]
  have ha' := ha
  have hb' := hb
  rw [eraseBigon, cover_keep] at ha' hb'
  exact hf a ((mem_cycles_keep _ _).1 ha').1 b ((mem_cycles_keep _ _).1 hb').1

/-- With flat labels and different faces at the free corners, every cycle of the covering is
equivalent to one of the smaller diagram. -/
lemma exists_equivalent_cycle [Finite P] (hflat : G.IsFlat τ ℓ) (hΦ : IsActionCocycle Φ)
    (hne : ¬ (G.face τ).SameCycle (G.turn (X.1, !X.2)) (G.turn (Y.1, !Y.2)))
    {z : P × Ω →₀ ℚ} (hz : z ∈ (G.cover Ω).cycles (coverNext τ ℓ Ω)) :
    ∃ w ∈ ((G.eraseBigon X Y).cover Ω).cycles (coverNext τ ℓ Ω),
      coverValue ℓ Φ w = coverValue ℓ Φ z ∧ ∀ y ∈ (G.cover Ω).cycles (coverNext τ ℓ Ω),
        (G.cover Ω).inter (coverNext τ ℓ Ω) w y = (G.cover Ω).inter (coverNext τ ℓ Ω) z y := by
  classical
  set T := coverNext τ ℓ Ω
  set D := G.cover Ω
  let N : Submodule ℚ (P × Ω →₀ ℚ) := D.cycles T ⊓ LinearMap.ker (coverValue ℓ Φ) ⊓
    ⨅ y : D.cycles T, LinearMap.ker ((D.inter T).flip y)
  have hN : ∀ v : (P × Ω) × Bool →₀ ℚ, (∀ s, v (D.face T s) = v s) →
      Finsupp.linearCombination ℚ (edgeChain T) v ∈ N := fun v hv => by
    obtain ⟨h₁, h₂⟩ := D.faceFlow_mem T hv
    exact ⟨⟨h₁, coverValue_faceFlow hflat hΦ hv⟩,
      Submodule.mem_iInf _ |>.2 fun y => h₂ y y.2⟩
  have key : ∀ (K : Submodule ℚ (P × Ω →₀ ℚ)) (L : Ω → (P × Ω →₀ ℚ) →ₗ[ℚ] ℚ),
      (∀ y, {ω | L ω y ≠ 0}.Finite) →
      (∀ ω, ∃ n ∈ K, ∀ ω', L ω' n = if ω' = ω then 1 else 0) → ∀ y,
      ∃ n ∈ K, ∀ ω', L ω' (y - n) = 0 := by
    intro K L hfin hF y
    choose F hF using hF
    let c : Ω →₀ ℚ := Finsupp.onFinset (hfin y).toFinset (fun ω => L ω y)
      fun ω hω => (hfin y).mem_toFinset.2 hω
    refine ⟨c.sum fun ω r => r • F ω,
      Submodule.sum_mem _ fun ω _ => K.smul_mem _ (hF ω).1, fun ω' => ?_⟩
    simp only [map_sub, Finsupp.sum, map_sum, map_smul, smul_eq_mul, (hF _).2, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finsupp.mem_support_iff, Finsupp.onFinset_apply, c]
    split_ifs with e
    · exact sub_self _
    · rw [not_not.1 e, sub_zero]
  have hfin : ∀ (q : P) y, {ω | deficit T (q, ω) y ≠ 0}.Finite := fun q y => by
    refine ((y.support ∪ y.support.image T).image Prod.snd).finite_toSet.subset fun ω hω => ?_
    by_contra hc
    refine hω ?_
    rw [deficit_apply]
    have h₁ : y (q, ω) = 0 := by
      by_contra e
      exact hc (Finset.mem_image.2 ⟨(q, ω), Finset.mem_union_left _
        (Finsupp.mem_support_iff.2 e), rfl⟩)
    have h₂ : y (T.symm (q, ω)) = 0 := by
      by_contra e
      exact hc (Finset.mem_image.2 ⟨(q, ω), Finset.mem_union_right _
        (Finset.mem_image.2 ⟨_, Finsupp.mem_support_iff.2 e, T.apply_symm_apply _⟩), rfl⟩)
    rw [h₁, h₂, sub_self]
  let Xω : Ω → (P × Ω) × Bool := fun ω => ((X.1, ω), X.2)
  let Yω : Ω → (P × Ω) × Bool := fun ω => ((Y.1, ω), Y.2)
  have hB : ∀ ω, D.IsBigonFace T (Xω ω) (Yω ω) := h.lift_cover hX hY
  have hturn : ∀ (s : P × Bool) ω, D.turn ((s.1, ω), s.2) = (((G.turn s).1, ω), (G.turn s).2) :=
    G.cover_turn
  let δ : Ω → (P × Ω →₀ ℚ) →ₗ[ℚ] ℚ := fun ω => D.bigonDefect T (Xω ω) (Yω ω)
  let u : Ω → (P × Ω →₀ ℚ) →ₗ[ℚ] ℚ := fun ω => deficit T (D.mate (Xω ω).1)
  obtain ⟨n, hn₁, hδ⟩ := key N δ
    (fun y => ((hfin (G.mate X.1) y).union (hfin Y.1 y)).subset fun ω hω => by
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hω (by
        show deficit T (D.mate (Xω ω).1) y + deficit T (Yω ω).1 y = 0
        rw [show deficit T (D.mate (Xω ω).1) y = 0 from hc.1, hc.2, add_zero]))
    (fun ω => by
      obtain ⟨v, hv, hv₀, hv₁⟩ := exists_faceFlow_lift hflat hne ω
      refine ⟨_, hN v hv, fun ω' => ?_⟩
      show D.bigonDefect T (Xω ω') (Yω ω') _ = _
      rw [(hB ω').bigonDefect_faceFlow hv]
      simp only [Xω, Yω]
      rw [hturn (X.1, !X.2), hturn (Y.1, !Y.2), hv₀, hv₁, sub_zero]) z
  set z₁ := z - n
  obtain ⟨n', hn₂, hu⟩ := key (N ⊓ ⨅ ω, LinearMap.ker (δ ω)) u (fun y => hfin (G.mate X.1) y) (fun ω => by
    let v : (P × Ω) × Bool →₀ ℚ :=
      Finsupp.single (D.turn (Xω ω)) 1 + Finsupp.single (D.turn (Yω ω)) 1
    have hv : ∀ s, v (D.face T s) = v s := fun s => by
      have e₁ : D.turn (Xω ω) = D.face T s ↔ D.turn (Yω ω) = s := by
        rw [← (hB ω).symm.face_left]; exact (D.face T).apply_eq_iff_eq
      have e₂ : D.turn (Yω ω) = D.face T s ↔ D.turn (Xω ω) = s := by
        rw [← (hB ω).face_left]; exact (D.face T).apply_eq_iff_eq
      simp only [v, Finsupp.add_apply, Finsupp.single_apply, e₁, e₂]
      ring
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
    have hout : ∀ ω' (s : P × Bool), s ≠ G.turn X → s ≠ G.turn Y →
        v ((s.1, ω'), s.2) = 0 := fun ω' s hs hs' => by
      simp only [v, Xω, Yω, hturn X, hturn Y, Finsupp.add_apply, Finsupp.single_apply,
        Prod.mk.injEq]
      rw [if_neg fun e => hs (Prod.ext e.1.1.symm e.2.symm),
        if_neg fun e => hs' (Prod.ext e.1.1.symm e.2.symm), add_zero]
    have hX₃ := h.outer_ne.1 (G.turn (X.1, !X.2)) (by simp)
    have hY₃ := h.symm.outer_ne.1 (G.turn (Y.1, !Y.2)) (by simp)
    refine ⟨_, ⟨hN v hv, (Submodule.mem_iInf _).2 fun ω' => LinearMap.mem_ker.2 ?_⟩,
      fun ω' => ?_⟩
    · show D.bigonDefect T (Xω ω') (Yω ω') _ = _
      rw [(hB ω').bigonDefect_faceFlow hv]
      simp only [Xω, Yω]
      rw [hturn (X.1, !X.2), hturn (Y.1, !Y.2), hout ω' _ hX₃.2.2.1 hX₃.2.2.2,
        hout ω' _ hY₃.2.2.2 hY₃.2.2.1, sub_zero]
    show deficit T (D.mate (Xω ω').1) _ = _
    rw [(hB ω').deficit_faceFlow hv]
    simp only [Xω, Yω]
    rw [hturn (X.1, !X.2), hturn X, hout ω' X (by simp [Prod.ext_iff, turn_fst, x₁])
      (by simp [Prod.ext_iff, turn_fst, x₃]),
      hout ω' Y (by simp [Prod.ext_iff, turn_fst, x₄.symm]) (by simp [Prod.ext_iff, turn_fst, x₆]),
      hout ω' _ hX₃.2.2.1 hX₃.2.2.2]
    have e : G.turn Y ≠ G.turn X := by simp [Prod.ext_iff, turn_fst, x₅.symm]
    simp only [v, Xω, Yω, hturn X, hturn Y, Finsupp.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, sub_zero, add_zero]
    rw [if_neg (fun e' : _ ∧ _ => e (Prod.ext e'.1.1 e'.2)), add_zero]
    simp [eq_comm]) z₁
  set z₂ := z₁ - n'
  have hn : z - z₂ ∈ N := by
    rw [show z - z₂ = n + n' by simp only [z₂, z₁]; abel]
    exact N.add_mem hn₁ hn₂.1
  have hz₂ : z₂ ∈ D.cycles T := by
    have := (D.cycles T).sub_mem hz hn.1.1
    rwa [sub_sub_cancel] at this
  have hδ₂ : ∀ ω, δ ω z₂ = 0 := fun ω => by
    rw [map_sub, hδ ω, LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hn₂.2 ω), sub_zero]
  refine ⟨z₂, ?_, ?_, fun y hy => ?_⟩
  · rw [eraseBigon, cover_keep]
    refine (mem_cycles_keep _ _).2 ⟨hz₂, fun x hx => ?_⟩
    obtain ⟨q, ω⟩ := x
    have hn₀ : ∀ x, deficit T x z₂ + deficit T (D.mate x) z₂ = 0 := fun x => by
      rw [← netFlow_eq_deficit]; exact (D.mem_cycles T).1 hz₂ x
    have hu' : deficit T (G.mate X.1, ω) z₂ = 0 := hu ω
    have hy' : deficit T (Y.1, ω) z₂ = 0 := by
      have : deficit T (G.mate X.1, ω) z₂ + deficit T (Y.1, ω) z₂ = 0 := hδ₂ ω
      linarith
    have hx' := hn₀ (X.1, ω)
    have hy'' := hn₀ (Y.1, ω)
    simp only [D, cover_mate] at hx' hy''
    rcases not_not.1 hx with e | e | e | e <;> simp only at e <;> subst e <;> linarith
  · have := LinearMap.mem_ker.1 hn.1.2
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · have := (Submodule.mem_iInf _).1 hn.2 ⟨y, hy⟩
    rw [LinearMap.mem_ker, LinearMap.flip_apply, map_sub, LinearMap.sub_apply,
      sub_eq_zero] at this
    exact this.symm

/-- With flat labels and different faces at the free corners, pairings that fit the diagram with
the bigon erased fit the diagram. -/
theorem fits_of_erase [Finite P] (hflat : G.IsFlat τ ℓ) (hΦ : IsActionCocycle Φ)
    (hne : ¬ (G.face τ).SameCycle (G.turn (X.1, !X.2)) (G.turn (Y.1, !Y.2)))
    (hf : (G.eraseBigon X Y).Fits τ ℓ Φ B) : G.Fits τ ℓ Φ B := fun a ha b hb => by
  classical
  obtain ⟨a', ha', va, ia⟩ := h.exists_equivalent_cycle hX hY hflat hΦ hne ha
  obtain ⟨b', hb', vb, ib⟩ := h.exists_equivalent_cycle hX hY hflat hΦ hne hb
  have ha'' := ha'
  rw [eraseBigon, cover_keep] at ha''
  replace ha'' := (mem_cycles_keep _ _).1 ha''
  rw [← ia b hb, inter_swap, ← ib a' ha''.1, ← inter_swap, h.inter_cover_eraseBigon hX hY ha' hb',
    hf a' ha' b' hb', va, vb]

end Cover

/-- The intersection of the boundary of a face of the smaller diagram with a flow, seen edge by
edge. -/
lemma inter_edgeChain_erase [DecidablePred (G.IsBigonPoint X Y)] (s : P × Bool) {z : P →₀ ℚ}
    (hz : z ∈ G.cycles τ) :
    let k := fun s => G.endTerm τ s z + 2 * outflow τ s z
    G.inter τ (edgeChain τ s) z = k s - k ((G.eraseBigon X Y).face τ s) -
      if G.IsBigonPoint X Y (edgeEnd τ s).1 then 4 * outflow τ (G.face τ s) z else 0 := by
  intro k
  have e₁ := G.endTerm_turn τ (edgeEnd τ s) hz
  have e₂ : outflow τ (edgeEnd τ s) z = -outflow τ s z := outflow_edgeEnd τ s z
  rw [inter_edgeChain]
  by_cases hs : G.IsBigonPoint X Y (edgeEnd τ s).1
  · rw [if_pos hs, (h.erase_face s).2 hs]
    have e₃ := G.endTerm_turn τ (G.face τ s) hz
    simp only [k, face_apply] at *
    linarith
  · rw [if_neg hs, (h.erase_face s).1 hs]
    simp only [k, face_apply] at *
    linarith

/-- When the faces at the free corners agree, some set of ends is kept by the faces of the smaller
diagram and holds one free corner but not the other. -/
lemma exists_separating [Finite P]
    (hsame : (G.face τ).SameCycle (G.turn (X.1, !X.2)) (G.turn (Y.1, !Y.2))) :
    ∃ O : Finset (P × Bool), (∀ s, (G.eraseBigon X Y).face τ s ∈ O ↔ s ∈ O) ∧
      G.turn (X.1, !X.2) ∈ O ∧ G.turn (Y.1, !Y.2) ∉ O := by
  classical
  set X₃ := G.turn (X.1, !X.2)
  set Y₃ := G.turn (Y.1, !Y.2)
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  have hX₃ := h.outer_ne.1 X₃ (by simp [X₃])
  have hY₃ := h.symm.outer_ne.1 Y₃ (by simp [Y₃])
  have hXY : X₃ ≠ Y₃ := by
    simp only [X₃, Y₃, G.turn_opposite h.mate_left, G.turn_opposite h.mate_right, ne_eq,
      Prod.ext_iff, turn_fst, x₅, false_and, not_false_eq_true]
  set f := G.face τ
  have hex : ∃ n : ℕ, f^[n] X₃ = Y₃ := by
    obtain ⟨n, -, hn⟩ := hsame.exists_pow_eq'
    exact ⟨n, by rwa [Equiv.Perm.coe_pow] at hn⟩
  set j := Nat.find hex
  have hj : f^[j] X₃ = Y₃ := Nat.find_spec hex
  have hmin : ∀ i < j, f^[i] X₃ ≠ Y₃ := fun i hi => Nat.find_min hex hi
  have hpair : ∀ i, f^[i] X₃ ≠ G.turn X ∧ f^[i] X₃ ≠ G.turn Y := fun i => by
    induction i with
    | zero => exact ⟨hX₃.2.2.1, hX₃.2.2.2⟩
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ⟨fun e => ih.2 (f.injective (e.trans h.symm.face_left.symm)),
        fun e => ih.1 (f.injective (e.trans h.face_left.symm))⟩
  have hstart : ∀ i < j, f^[i + 1] X₃ ≠ X₃ := fun i hi e => by
    refine hmin (j - (i + 1)) (by omega) ?_
    conv_lhs => rw [← e, ← iterate_add_apply, Nat.sub_add_cancel hi]
    exact hj
  let π : P × Bool → P × Bool := fun s => if s = X then G.turn X else if s = Y then G.turn Y else s
  let O : Finset (P × Bool) := insert Y ((Finset.range j).image fun i => π (f^[i] X₃))
  have hmem : ∀ i < j, π (f^[i] X₃) ∈ O := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
  have hπ : ∀ r, r ≠ X → r ≠ Y → π r = r := fun r a b => by simp [π, a, b]
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun e => hXY (by simpa [e] using hj)
  have hX₃O : X₃ ∈ O := by simpa [hπ X₃ hX₃.1 hX₃.2.1] using hmem 0 hj0
  have hnext : ∀ i < j, f^[i + 1] X₃ ≠ Y₃ → π (f^[i + 1] X₃) ∈ O := fun i hi e =>
    hmem _ (lt_of_le_of_ne hi fun e' : i + 1 = j => e (e' ▸ hj))
  obtain ⟨c₁, c₂, c₃, c₄⟩ := h.erase_face_corners
  obtain ⟨d₁, d₂, d₃, d₄⟩ := h.symm.erase_face_corners
  rw [G.eraseBigon_comm Y X] at d₁ d₂ d₃ d₄
  have hmap : ∀ s ∈ O, (G.eraseBigon X Y).face τ s ∈ O := by
    intro s hs
    simp only [O, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hs
    rcases hs with rfl | ⟨i, hi, rfl⟩
    · rw [c₂]; exact hX₃O
    set r := f^[i] X₃ with hr
    have hfr : f r = f^[i + 1] X₃ := (iterate_succ_apply' _ _ _).symm
    have hX₂ := h.outer_ne.1 (X.1, !X.2) (by simp)
    have hY₂ := h.symm.outer_ne.1 (Y.1, !Y.2) (by simp)
    by_cases hp : G.IsBigonPoint X Y (edgeEnd τ r).1
    · rcases h.slot_cases hp with (e | e | e | e) | (e | e | e | e)
      · exact absurd ((edgeEnd τ).injective (e.trans h.edge_right.symm)) (hpair i).2
      · have er : r = Y := (edgeEnd τ).injective (e.trans h.edge_left'.symm)
        have hf : f^[i + 1] X₃ = (X.1, !X.2) := by rw [← hfr, er]; exact h.face_opposite
        have hm := hnext i hi (hf ▸ fun e' => by
          have := congrArg Prod.fst e'
          simp [Y₃, turn_fst, x₃] at this)
        rw [hf, hπ _ hX₂.1 hX₂.2.1] at hm
        rwa [er, show π Y = G.turn Y by simp [π, h.ne_left, Prod.ext_iff], c₁]
      · have hf : f^[i + 1] X₃ = X₃ := by
          rw [← hfr]; show G.turn (edgeEnd τ r) = _; rw [e]
        exact absurd hf (hstart i hi)
      · have er : r = edgeEnd τ (G.turn (X.1, !X.2)) := by rw [← e, edgeEnd_edgeEnd]
        have hf : f^[i + 1] X₃ = X := by
          rw [← hfr]; show G.turn (edgeEnd τ r) = _
          rw [e, ← G.turn_turn_of_ne h.mate_left]; exact G.turn_four h.mate_left
        have hm := hnext i hi (hf ▸ fun e' => by
          have := congrArg Prod.fst e'
          simp [Y₃, turn_fst, x₃] at this)
        rw [hf, show π X = G.turn X by simp [π]] at hm
        obtain ⟨a, b, -, -⟩ := h.outer_ne.2 (G.turn (X.1, !X.2)) (by simp)
        rwa [hπ r (er ▸ a) (er ▸ b), er, c₄]
      · exact absurd ((edgeEnd τ).injective (e.trans h.symm.edge_right.symm)) (hpair i).1
      · have er : r = X := (edgeEnd τ).injective (e.trans h.symm.edge_left'.symm)
        have hf : f^[i + 1] X₃ = (Y.1, !Y.2) := by rw [← hfr, er]; exact h.symm.face_opposite
        have hm := hnext i hi (hf ▸ fun e' => by
          have := congrArg Prod.fst e'
          simp [Y₃, turn_fst, x₆] at this)
        rw [hf, hπ _ hY₂.2.1 hY₂.1] at hm
        rwa [er, show π X = G.turn X by simp [π], d₁]
      · have er : r = edgeEnd τ (Y.1, !Y.2) := by rw [← e, edgeEnd_edgeEnd]
        obtain ⟨a, b, -, -⟩ := h.symm.outer_ne.2 (Y.1, !Y.2) (by simp)
        rw [hπ r (er ▸ b) (er ▸ a), er, d₃]
        exact Finset.mem_insert_self _ _
      · have er : r = edgeEnd τ (G.turn (Y.1, !Y.2)) := by rw [← e, edgeEnd_edgeEnd]
        have hf : f^[i + 1] X₃ = Y := by
          rw [← hfr]; show G.turn (edgeEnd τ r) = _
          rw [e, ← G.turn_turn_of_ne h.mate_right]; exact G.turn_four h.mate_right
        have hm := hnext i hi (hf ▸ fun e' => by
          have := congrArg Prod.fst e'
          simp [Y₃, turn_fst, x₆] at this)
        rw [hf, show π Y = G.turn Y by simp [π, h.ne_left, Prod.ext_iff]] at hm
        obtain ⟨a, b, -, -⟩ := h.symm.outer_ne.2 (G.turn (Y.1, !Y.2)) (by simp)
        rwa [hπ r (er ▸ b) (er ▸ a), er, d₄]
    · obtain ⟨⟨a, b, -, -⟩, hp'⟩ := h.not_corner hp
      rw [hπ r a b, (h.erase_face r).1 hp]
      have hm := hnext i hi (by
        rw [← hfr]
        exact ne_of_point (by rw [turn_fst]; exact Or.inr (Or.inr (Or.inr rfl))) hp')
      rwa [← hfr, hπ _ (ne_of_point (Or.inl rfl) hp')
        (ne_of_point (Or.inr (Or.inr (Or.inl rfl))) hp')] at hm
  refine ⟨O, fun s => ⟨fun hs => ?_, hmap s⟩, hX₃O, fun hY => ?_⟩
  · have : O.image ((G.eraseBigon X Y).face τ) = O :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmap)
        (Finset.card_image_of_injective _ (Equiv.injective _)).ge
    rw [← this, Finset.mem_image] at hs
    obtain ⟨a, ha, e⟩ := hs
    rwa [← Equiv.injective _ e]
  · simp only [O, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hY
    rcases hY with e | ⟨i, hi, e⟩
    · exact hY₃.1 e
    · simp only [π] at e
      split_ifs at e with e₁ e₂
      · exact hY₃.2.2.2 e.symm
      · exact hY₃.2.2.1 e.symm
      · exact hmin i hi e

/-- Erasing a bigon does not raise the complexity. -/
theorem complexity_erase_le [Finite P] :
    (G.eraseBigon X Y).complexity τ ≤ G.complexity τ := by
  classical
  exact complexity_le_of_le (formRank_le_of_inter_eq (G.cycles_keep_le τ _ _)
    fun a ha b hb => h.inter_eraseBigon ha hb) (numPieces_le_of_le G.pieceSetoid_eraseBigon_le)

/-- Erasing a bigon whose free corners lie on one face lowers the complexity. -/
theorem complexity_erase_lt [Finite P]
    (hsame : (G.face τ).SameCycle (G.turn (X.1, !X.2)) (G.turn (Y.1, !Y.2))) :
    (G.eraseBigon X Y).complexity τ < G.complexity τ := by
  classical
  have hle : (G.eraseBigon X Y).cycles τ ≤ G.cycles τ := G.cycles_keep_le τ _ _
  have hr : (G.eraseBigon X Y).formRank τ ≤ G.formRank τ :=
    formRank_le_of_inter_eq hle fun a ha b hb => h.inter_eraseBigon ha hb
  obtain ⟨O, hO, hX₃, hY₃⟩ := h.exists_separating hsame
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  set u := ∑ s ∈ O, edgeChain τ s
  have hu : u ∈ (G.eraseBigon X Y).cycles τ ∧
      ∀ w ∈ (G.eraseBigon X Y).cycles τ, (G.eraseBigon X Y).inter τ u w = 0 := by
    have := (G.eraseBigon X Y).faceFlow_mem τ (v := Finsupp.indicator O fun _ _ => 1)
      (fun s => by simp only [Finsupp.indicator_apply, hO])
    rwa [show Finsupp.linearCombination ℚ (edgeChain τ) (Finsupp.indicator O fun _ _ => 1) = u by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finsupp.support_indicator_subset _ _) (fun i a => a • edgeChain τ i)
          fun _ _ => zero_smul ℚ _]
      exact Finset.sum_congr rfl fun s hs => by
        rw [Finsupp.indicator_of_mem hs, one_smul]] at this
  have hpair : ∀ z ∈ G.cycles τ, G.inter τ u z = 4 * G.bigonDefect τ X Y z := by
    intro z hz
    set k := fun s => G.endTerm τ s z + 2 * outflow τ s z
    have hk : ∑ s ∈ O, (k s - k ((G.eraseBigon X Y).face τ s)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      refine (Finset.sum_bij' (fun s _ => (G.eraseBigon X Y).face τ s)
        (fun s _ => ((G.eraseBigon X Y).face τ).symm s) (fun s hs => (hO s).2 hs)
        (fun s hs => (hO _).1 (by rwa [Equiv.apply_symm_apply])) ?_ ?_ ?_).symm
      all_goals intros; simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have e : G.inter τ u z = -∑ s ∈ O,
        if G.IsBigonPoint X Y (edgeEnd τ s).1 then 4 * outflow τ (G.face τ s) z else 0 := by
      simp only [u, map_sum, LinearMap.sum_apply, h.inter_edgeChain_erase _ hz,
        Finset.sum_sub_distrib]
      rw [← Finset.sum_sub_distrib, hk, zero_sub]
    set S : Finset P := {X.1, G.mate X.1, Y.1, G.mate Y.1}
    have e' : ∀ F : P × Bool → ℚ,
        (∑ s ∈ O, if G.IsBigonPoint X Y (edgeEnd τ s).1 then F (edgeEnd τ s) else 0) =
          ∑ q ∈ S, ∑ o : Bool, if edgeEnd τ (q, o) ∈ O then F (q, o) else 0 := by
      intro F
      rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij' (fun s _ => edgeEnd τ s) (fun r _ => edgeEnd τ r) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        simpa [S, IsBigonPoint, edgeEnd_edgeEnd, and_comm] using hs
      · intro r hr
        rw [Finset.mem_filter] at hr ⊢
        simpa [S, IsBigonPoint, edgeEnd_edgeEnd, and_comm] using hr
      all_goals intros; simp
    have hface : ∀ s, G.face τ s = G.turn (edgeEnd τ s) := fun s => rfl
    rw [e]
    simp only [hface]
    rw [e' fun r => 4 * outflow τ (G.turn r) z]
    have hbool : ∀ (a : Bool) (F : Bool → ℚ), ∑ o : Bool, F o = F a + F (!a) := fun a F => by
      cases a <;> simp [add_comm]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, x₁, x₂, x₃, x₄, x₅,
      x₆, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hbool X.2, hbool (G.turn X).2, hbool Y.2, hbool (G.turn Y).2]
    simp only [← G.turn_fst, Prod.mk.eta]
    simp only [← G.turn_opposite h.mate_left, ← G.turn_opposite h.mate_right]
    have h4 := G.turn_four h.mate_left
    rw [G.turn_turn_of_ne h.mate_left] at h4
    have h4' := G.turn_four h.mate_right
    rw [G.turn_turn_of_ne h.mate_right] at h4'
    rw [h4, h4', h.edge_left, h.edge_right, h.edge_left', h.symm.edge_left',
      G.turn_turn_of_ne h.mate_left, G.turn_turn_of_ne h.mate_right]
    obtain ⟨c₁, c₂, c₃, c₄⟩ := h.erase_face_corners
    obtain ⟨d₁, d₂, d₃, d₄⟩ := h.symm.erase_face_corners
    rw [G.eraseBigon_comm Y X] at d₁ d₂ d₃ d₄
    have a₁ : Y ∈ O := (hO Y).1 (by rwa [c₂])
    have a₂ : edgeEnd τ (Y.1, !Y.2) ∈ O := (hO _).1 (by rwa [d₃])
    have a₃ : X ∉ O := fun e => hY₃ (by rw [← d₂]; exact (hO X).2 e)
    have a₄ : edgeEnd τ (X.1, !X.2) ∉ O := fun e => a₃ (by rw [← c₃]; exact (hO _).2 e)
    have a₅ : edgeEnd τ (G.turn (X.1, !X.2)) ∈ O ↔ G.turn X ∈ O := by rw [← hO, c₄]
    have a₆ : edgeEnd τ (G.turn (Y.1, !Y.2)) ∈ O ↔ G.turn Y ∈ O := by rw [← hO, d₄]
    have o₁ : outflow τ X z = -outflow τ (G.turn Y) z := by
      rw [← h.edge_right, outflow_edgeEnd]
    have o₂ : outflow τ Y z = -outflow τ (G.turn X) z := by
      rw [← h.edge_left, outflow_edgeEnd]
    have nX := (G.mem_cycles τ).1 hz X.1
    have nY := (G.mem_cycles τ).1 hz Y.1
    rw [netFlow_eq_deficit] at nX nY
    have dX : deficit τ X.1 z = outflow τ X z + outflow τ (X.1, !X.2) z :=
      deficit_eq_outflow_add τ X z
    have dY : deficit τ (G.mate Y.1) z =
        outflow τ (G.turn Y) z + outflow τ (G.turn (Y.1, !Y.2)) z := by
      rw [← G.turn_fst Y, deficit_eq_outflow_add, ← G.turn_opposite h.mate_right]
    rw [bigonDefect, LinearMap.add_apply]
    simp only [a₁, a₂, a₃, a₄, a₅, a₆, if_true, if_false]
    split_ifs <;> linarith
  by_cases hδ : ∃ z ∈ G.cycles τ, G.bigonDefect τ X Y z ≠ 0
  · obtain ⟨z, hz, hne⟩ := hδ
    have hlt := finrank_range_compl₁₂_lt (G.inter τ) hle hu.1
      (fun w hw => (h.inter_eraseBigon hu.1 hw).trans (hu.2 _ hw)) hz
      (by rw [hpair z hz]; simpa using hne)
    have hform : (G.eraseBigon X Y).cycleForm τ = (G.inter τ).compl₁₂
        ((G.eraseBigon X Y).cycles τ).subtype ((G.eraseBigon X Y).cycles τ).subtype :=
      LinearMap.ext fun a => LinearMap.ext fun b => (h.inter_eraseBigon a.2 b.2).symm
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
    rw [formRank, hform]
    exact hlt
  · push Not at hδ
    obtain ⟨H, hH, hL⟩ := G.exists_potential_of_vanishing τ (G.bigonDefect τ X Y) hδ
    let ind : P → ℚ := fun q => (if q = G.mate X.1 then 1 else 0) + if q = Y.1 then 1 else 0
    have hind : ∀ x, G.bigonDefect τ X Y (Finsupp.single x 1) = ind x - ind (τ x) := fun x => by
      simp only [bigonDefect, LinearMap.add_apply, deficit_apply, Finsupp.single_apply, ind,
        Equiv.eq_symm_apply]
      ring
    let H' : P → ℚ := fun q => H q - ind q
    have hn : G.numPieces τ < (G.eraseBigon X Y).numPieces τ := by
      refine numPieces_lt_of_le G.pieceSetoid_eraseBigon_le (x := X.1) (y := G.mate X.1)
        (Relation.EqvGen.rel _ _ (Or.inr rfl)) fun e => ?_
      have hconst : H' X.1 = H' (G.mate X.1) := by
        refine pieceSetoid_le (r := Setoid.ker H') _ τ (fun p => ?_) (fun p => ?_) e
        · show H' p = H' (τ p)
          have := hL p
          rw [hind] at this
          simp only [H']
          linarith
        · show H' p = H' ((G.keep _ _).mate p)
          rw [keep_mate]
          by_cases hp : G.IsBigonPoint X Y p
          · rw [if_neg (not_not.2 hp)]
          · rw [if_pos hp]
            have hp' := (G.eraseBigon_point X Y p).2 hp
            simp only [IsBigonPoint, not_or] at hp hp'
            simp [H', ind, hH, hp, hp']
      simp [H', ind, hH, x₁, x₂, x₄] at hconst
      linarith
    have hc := (G.eraseBigon X Y).numPieces_le_card τ
    rcases hr.lt_or_eq with e | e
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl e)
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨e, show _ - _ < _ - _ by omega⟩)

/-- Erasing a bigon lowers the complexity only when its free corners lie on one face. -/
theorem complexity_erase_eq [Finite P]
    (hne : ¬ (G.face τ).SameCycle (G.turn (X.1, !X.2)) (G.turn (Y.1, !Y.2))) :
    (G.eraseBigon X Y).complexity τ = G.complexity τ := by
  classical
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  have hle : (G.eraseBigon X Y).pieceSetoid τ ≤ G.pieceSetoid τ := G.pieceSetoid_eraseBigon_le
  set r := (G.eraseBigon X Y).pieceSetoid τ
  have hedge : ∀ {s t : P × Bool}, edgeEnd τ s = t → r s.1 t.1 := fun e =>
    (next_of_edgeEnd τ e).elim (fun e => Relation.EqvGen.rel _ _ (Or.inl e))
      fun e => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl e))
  have hA : r (G.mate X.1) Y.1 := by simpa [turn_fst] using hedge h.edge_left
  have hB : r (G.mate Y.1) X.1 := by simpa [turn_fst] using hedge h.edge_right
  have hjoin : r X.1 (G.mate X.1) := by
    by_contra hsplit
    let ind : P → ℚ := fun q => (if q = G.mate X.1 then 1 else 0) + if q = Y.1 then 1 else 0
    let cls : P → ℚ := fun q => if r X.1 q then 1 else 0
    let H : P → ℚ := fun q => ind q + cls q
    have hcls : ∀ {p q}, r p q → cls p = cls q := fun hpq => by
      exact if_congr ⟨fun e => r.trans e hpq, fun e => r.trans e (r.symm hpq)⟩ rfl rfl
    have hzero : cls (G.mate X.1) = 0 ∧ cls Y.1 = 0 := by
      rw [← hcls hA]; exact ⟨if_neg hsplit, if_neg hsplit⟩
    have hone : cls X.1 = 1 ∧ cls (G.mate Y.1) = 1 := by
      rw [hcls hB]; exact ⟨if_pos (r.refl _), if_pos (r.refl _)⟩
    obtain ⟨v, hv, hX, hY⟩ : ∃ v : P × Bool →₀ ℚ, (∀ s, v (G.face τ s) = v s) ∧
        v (G.turn (X.1, !X.2)) = 1 ∧ v (G.turn (Y.1, !Y.2)) = 0 := by
      have := Fintype.ofFinite P
      refine ⟨Finsupp.equivFunOnFinite.symm fun s =>
        if (G.face τ).SameCycle (G.turn (X.1, !X.2)) s then 1 else 0, fun s => ?_,
        if_pos (Equiv.Perm.SameCycle.refl _ _), if_neg hne⟩
      exact if_congr Equiv.Perm.sameCycle_apply_right rfl rfl
    have h0 := G.vanishing_of_potential τ (G.bigonDefect τ X Y) H (fun q => ?_) (fun q => ?_)
      (G.faceFlow_mem τ hv).1
    · rw [h.bigonDefect_faceFlow hv, hX, hY] at h0
      norm_num at h0
    · by_cases hq : G.IsBigonPoint X Y q
      · rcases hq with rfl | rfl | rfl | rfl <;>
          simp [H, ind, hzero, hone, G.mate_mate, x₁, x₂, x₄, x₄.symm, x₅.symm,
            x₆.symm]
      · have hm : ¬ G.IsBigonPoint X Y (G.mate q) := (G.eraseBigon_point X Y q).2 hq
        have : r q (G.mate q) :=
          Relation.EqvGen.rel _ _ (Or.inr (by simp [eraseBigon, hq]))
        have hc := hcls this
        simp only [IsBigonPoint, not_or] at hq hm
        simp [H, ind, hq, hm, hc]
    · have : cls q = cls (τ q) := hcls (Relation.EqvGen.rel _ _ (Or.inl rfl))
      simp only [H, ind, this, bigonDefect, LinearMap.add_apply, deficit_apply,
        Finsupp.single_apply, Equiv.eq_symm_apply]
      ring
  have heq : G.pieceSetoid τ ≤ r := by
    refine pieceSetoid_le _ τ (fun p => Relation.EqvGen.rel _ _ (Or.inl rfl)) fun p => ?_
    by_cases hp : G.IsBigonPoint X Y p
    · rcases hp with rfl | rfl | rfl | rfl
      · exact hjoin
      · rw [G.mate_mate]; exact r.symm hjoin
      · exact r.trans (r.symm hA) (r.trans (r.symm hjoin) (r.symm hB))
      · rw [G.mate_mate]; exact r.trans hB (r.trans hjoin hA)
    · exact Relation.EqvGen.rel _ _ (Or.inr (by simp [eraseBigon, hp]))
  have hn : (G.eraseBigon X Y).numPieces τ = G.numPieces τ :=
    le_antisymm (numPieces_le_of_le heq) (numPieces_le_of_le hle)
  refine le_antisymm h.complexity_erase_le (complexity_le_of_le ?_ hn.le)
  have := Fintype.ofFinite P
  -- a face through one free corner and the bigon itself correct every cycle
  obtain ⟨v, hv, hvX, hvY⟩ : ∃ v : P × Bool →₀ ℚ, (∀ s, v (G.face τ s) = v s) ∧
      v (G.turn (X.1, !X.2)) = 1 ∧ v (G.turn (Y.1, !Y.2)) = 0 :=
    ⟨Finsupp.equivFunOnFinite.symm fun s =>
        if (G.face τ).SameCycle (G.turn (X.1, !X.2)) s then 1 else 0,
      fun _ => if_congr Equiv.Perm.sameCycle_apply_right rfl rfl,
      if_pos (Equiv.Perm.SameCycle.refl _ _), if_neg hne⟩
  set u := Finsupp.linearCombination ℚ (edgeChain τ) v
  let w : P × Bool →₀ ℚ := Finsupp.single (G.turn X) 1 + Finsupp.single (G.turn Y) 1
  have hw : ∀ s, w (G.face τ s) = w s := fun s => by
    have e₁ : G.turn X = G.face τ s ↔ G.turn Y = s := by
      rw [← h.symm.face_left]; exact (G.face τ).apply_eq_iff_eq
    have e₂ : G.turn Y = G.face τ s ↔ G.turn X = s := by
      rw [← h.face_left]; exact (G.face τ).apply_eq_iff_eq
    simp only [w, Finsupp.add_apply, Finsupp.single_apply, e₁, e₂]
    ring
  set b := Finsupp.linearCombination ℚ (edgeChain τ) w
  obtain ⟨hu, hu'⟩ := G.faceFlow_mem τ hv
  obtain ⟨hb, hb'⟩ := G.faceFlow_mem τ hw
  obtain ⟨hX₃, hY₃⟩ := And.intro (h.outer_ne.1 (G.turn (X.1, !X.2)) (by simp))
    (h.symm.outer_ne.1 (G.turn (Y.1, !Y.2)) (by simp))
  have hout : ∀ s : P × Bool, s ≠ G.turn X → s ≠ G.turn Y → w s = 0 := fun s a c => by
    simp [w, a.symm, c.symm]
  have wX : w X = 0 := hout X (by simp [Prod.ext_iff, turn_fst, x₁])
    (by simp [Prod.ext_iff, turn_fst, x₃])
  have wY : w Y = 0 := hout Y (by simp [Prod.ext_iff, turn_fst, x₄.symm])
    (by simp [Prod.ext_iff, turn_fst, x₆])
  have wX' : w (G.turn X) = 1 := by
    simp [w, Prod.ext_iff, turn_fst, x₅.symm]
  have du : G.bigonDefect τ X Y u = 1 := by rw [h.bigonDefect_faceFlow hv, hvX, hvY, sub_zero]
  have db : G.bigonDefect τ X Y b = 0 := by
    rw [h.bigonDefect_faceFlow hw, hout _ hX₃.2.2.1 hX₃.2.2.2, hout _ hY₃.2.2.2 hY₃.2.2.1,
      sub_self]
  have eb : deficit τ (G.mate X.1) b = 1 := by
    rw [h.deficit_faceFlow hw, wX', wY, hout _ hX₃.2.2.1 hX₃.2.2.2, wX]
    ring
  let φ₁ : (P →₀ ℚ) →ₗ[ℚ] (P →₀ ℚ) := LinearMap.id - (G.bigonDefect τ X Y).smulRight u
  let φ : (P →₀ ℚ) →ₗ[ℚ] (P →₀ ℚ) :=
    φ₁ - ((deficit τ (G.mate X.1)) ∘ₗ φ₁).smulRight b
  have hmem : ∀ z ∈ G.cycles τ, φ z ∈ (G.eraseBigon X Y).cycles τ := fun z hz => by
    have h₁ : φ₁ z ∈ G.cycles τ := by
      simpa [φ₁] using Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hu)
    have h₂ : φ z ∈ G.cycles τ := by
      simpa [φ] using Submodule.sub_mem _ h₁ (Submodule.smul_mem _ _ hb)
    refine (G.mem_cycles_keep τ).2 ⟨h₂, fun q hq => ?_⟩
    have d₁ : deficit τ (G.mate X.1) (φ z) = 0 := by simp [φ, eb]
    have d₂ : G.bigonDefect τ X Y (φ z) = 0 := by simp [φ, φ₁, du, db]
    rw [bigonDefect, LinearMap.add_apply, d₁, zero_add] at d₂
    have nX := (G.mem_cycles τ).1 h₂ X.1
    have nY := (G.mem_cycles τ).1 h₂ Y.1
    rw [netFlow_eq_deficit] at nX nY
    rcases not_not.1 hq with e | e | e | e <;> subst e <;> linarith
  refine finrank_range_le_of_factor (G.inter τ) (G.cycleForm τ)
    ((G.eraseBigon X Y).cycleForm τ) (φ ∘ₗ (G.cycles τ).subtype)
    ((G.eraseBigon X Y).cycles τ).subtype (fun a c => ?_)
    (fun a c => (h.inter_eraseBigon a.2 c.2).symm) ?_
  · have key : ∀ z y, y ∈ G.cycles τ → G.inter τ (φ z) y = G.inter τ z y := fun z y hy => by
      simp [φ, φ₁, u, b, hu' y hy, hb' y hy]
    show G.inter τ a c = G.inter τ (φ a) (φ c)
    rw [key _ _ (G.cycles_keep_le τ _ _ (hmem _ c.2)), inter_swap _ τ (φ c.1), key _ _ a.2,
      ← inter_swap]
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨φ z.1, hmem _ z.2⟩, rfl⟩

end IsBigonFace

end PairedPoints

end Canon
