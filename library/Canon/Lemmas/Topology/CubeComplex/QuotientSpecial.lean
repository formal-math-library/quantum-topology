/-
When the quotient of a cube complex by a free action is special.
-/
import Canon.Lemmas.Topology.CubeComplex.EndMap

/-!
# Special quotients

Let a group act freely on a nonpositively curved cube complex by cubical maps. Squares, parallel
edges and adjacent ends of the quotient complex lift to the complex through any lift of one of
their ends. Hence the quotient is nonpositively curved, and it is special when no translate of
an end lies in the hyperplane of another end at its vertex or in its own hyperplane reversed, and
hyperplanes through two ends at a vertex cross as soon as a translate of one crosses the other.
-/

universe u w

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type w} [Group G]
  [MulAction G X]

namespace IsCubicalAction

variable (hact : K.IsCubicalAction G)

/-- Translations of ends compose. -/
theorem mapEnd_mul (g g' : G) (a : K.End) :
    (hact (g * g')).mapEnd a = (hact g).mapEnd ((hact g').mapEnd a) :=
  (hact (g * g')).mapEnd_eq fun t => by
    simp only [mul_smul]
    rw [← (hact g).map_turn, ← (hact g').map_turn]

/-- The identity fixes every end. -/
theorem mapEnd_one (a : K.End) : (hact 1).mapEnd a = a :=
  (hact 1).mapEnd_eq fun _ => one_smul G _

/-- An element and its inverse undo each other on ends. -/
theorem mapEnd_inv_mapEnd (g : G) (a : K.End) :
    (hact g⁻¹).mapEnd ((hact g).mapEnd a) = a := by
  rw [← mapEnd_mul, inv_mul_cancel, mapEnd_one]

/-- Translation of ends is injective. -/
theorem mapEnd_injective (g : G) : Function.Injective (hact g).mapEnd :=
  Function.LeftInverse.injective (hact.mapEnd_inv_mapEnd g)

end IsCubicalAction

variable {L : CubeComplex (MulAction.orbitRel.Quotient G X)}

namespace IsQuotientComplex

variable (hL : K.IsQuotientComplex G L)

/-- A translate has the same image in the quotient. -/
theorem mapEnd_smul (hact : K.IsCubicalAction G) (g : G) (a : K.End) :
    hL.mapEnd ((hact g).mapEnd a) = hL.mapEnd a :=
  hL.mapEnd_eq fun t => (congrArg (Quotient.mk (MulAction.orbitRel G X))
    ((hact g).map_turn a t)).symm.trans
      ((Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩).trans (hL.map_turn a t))

/-- Two ends with one image in the quotient are translates. -/
theorem exists_smul_eq (hact : K.IsCubicalAction G) {a b : K.End}
    (h : hL.mapEnd a = hL.mapEnd b) : ∃ g : G, (hact g).mapEnd a = b := by
  let s : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  have hp := hL.map_turn a s
  rw [h, ← hL.map_turn b s] at hp
  obtain ⟨g, hg⟩ := Quotient.exact hp.symm
  refine ⟨g, ?_⟩
  have hint : ∀ d : Bool, IsInterior (n := 1) fun _ => turn d s := fun d _ =>
    turn_mem_Ioo d (by constructor <;> norm_num [s])
  have heq := K.eq_of_interior_eq (hint _) (hint _) (((hact g).map_turn a s).symm.trans hg)
  simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at heq
  refine Prod.ext heq.1 ?_
  have hv := congrArg Subtype.val (congrFun heq.2 0)
  revert hv
  cases ((hact g).mapEnd a).2 <;> cases b.2 <;> simp [coe_turn, s] <;> norm_num

/-- Two ends at one vertex with one image are equal, for a free action. -/
theorem mapEnd_inj [IsCancelSMul G X] (hact : K.IsCubicalAction G) {a b : K.End}
    (hab : a.origin = b.origin) (h : hL.mapEnd a = hL.mapEnd b) : a = b := by
  obtain ⟨g, rfl⟩ := hL.exists_smul_eq hact h
  rw [IsCombinatorialMap.origin_mapEnd] at hab
  rw [IsCancelSMul.eq_one_of_smul hab.symm, hact.mapEnd_one]

/-- A cube of the quotient lifts through a lift of any of its sides at a corner. -/
theorem exists_lift_corner (hact : K.IsCubicalAction G) {n : ℕ} (e' : L.cell n)
    (c' : Fin n → Bool) (i : Fin n) {a : K.End} (ha : hL.mapEnd a = L.side e' c' i) :
    ∃ (e : K.cell n) (σ : CubeIsometry n) (c : Fin n → Bool),
      (∀ x, Quotient.mk (MulAction.orbitRel G X) (K.map e x) = L.map e' (σ.apply x)) ∧
        σ.cornerImage c = c' ∧ K.side e c (σ.perm i) = a := by
  obtain ⟨e₀, σ₀, h₀⟩ := hL.exists_lift Quotient.mk_surjective e'
  have h : ∀ x, Quotient.mk (MulAction.orbitRel G X) (K.map e₀ x) =
      L.map e' (σ₀.symm.apply x) := fun x => by
    rw [← h₀, CubeIsometry.apply_symm]
  have hside := hL.mapEnd_side h (σ₀.symm.symm.cornerImage c') i
  rw [CubeIsometry.cornerImage_symm, ← ha] at hside
  obtain ⟨g, hg⟩ := hL.exists_smul_eq hact hside
  obtain ⟨e, τ, hτ⟩ := hact g n e₀
  refine ⟨e, σ₀.symm.comp τ.symm, τ.cornerImage (σ₀.symm.symm.cornerImage c'),
    fun x => ?_, ?_, ?_⟩
  · rw [CubeIsometry.comp_apply, ← h, ← τ.apply_symm x, ← hτ, CubeIsometry.symm_apply]
    exact Quotient.sound ⟨g, rfl⟩
  · funext j
    simp [CubeIsometry.cornerImage, CubeIsometry.comp, CubeIsometry.symm]
  · rw [← hg]
    have := (hact g).mapEnd_side hτ (σ₀.symm.symm.cornerImage c') (τ.perm.symm (σ₀.symm.perm i))
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

/-- Every end of the quotient lifts to each point over its vertex. -/
theorem exists_end_over (hact : K.IsCubicalAction G) (a' : L.End) {v : X}
    (hv : a'.origin = Quotient.mk (MulAction.orbitRel G X) v) :
    ∃ a : K.End, a.origin = v ∧ hL.mapEnd a = a' := by
  obtain ⟨e₀, σ₀, h₀⟩ := hL.exists_lift Quotient.mk_surjective a'.1
  have h : ∀ x, Quotient.mk (MulAction.orbitRel G X) (K.map e₀ x) =
      L.map a'.1 (σ₀.symm.apply x) := fun x => by
    rw [← h₀, CubeIsometry.apply_symm]
  let a₀ := K.side e₀ (σ₀.symm.symm.cornerImage fun _ => a'.2) (σ₀.symm.perm 0)
  have ha₀ : hL.mapEnd a₀ = a' := by
    rw [hL.mapEnd_side h, CubeIsometry.cornerImage_symm]
    refine (IsEdgeAt.eq_side fun t => ?_).symm
    congr 1
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  have ho := hL.origin_mapEnd a₀
  rw [ha₀, hv] at ho
  obtain ⟨g, hg⟩ := Quotient.exact ho
  exact ⟨(hact g).mapEnd a₀, ((hact g).origin_mapEnd a₀).trans hg,
    (hL.mapEnd_smul hact g a₀).trans ha₀⟩

/-- Opposite edges of the quotient lift through a lift of the first. -/
theorem exists_isOpposite (hact : K.IsCubicalAction G) {a' b' : L.End}
    (hab : L.IsOpposite a' b') {a : K.End} (ha : hL.mapEnd a = a') :
    ∃ b, hL.mapEnd b = b' ∧ K.IsOpposite a b := by
  obtain ⟨e', c', i, j, hij, hi, hj⟩ := hab
  obtain rfl := hi.eq_side
  obtain rfl := hj.eq_side
  obtain ⟨e, σ, c, h, rfl, rfl⟩ := hL.exists_lift_corner hact e' c' i ha
  refine ⟨K.side e (Function.update c (σ.perm j) (!c (σ.perm j))) (σ.perm i), ?_,
    e, c, σ.perm i, σ.perm j, σ.perm.injective.ne hij, K.isEdgeAt_side _ _ _,
    K.isEdgeAt_side _ _ _⟩
  rw [hL.mapEnd_side h, σ.cornerImage_update c j]

/-- Parallel edges of the quotient lift through a lift of either. -/
theorem exists_parallel (hact : K.IsCubicalAction G) {a' b' : L.End} (hab : L.Parallel a' b') :
    (∀ a, hL.mapEnd a = a' → ∃ b, hL.mapEnd b = b' ∧ K.Parallel a b) ∧
      ∀ b, hL.mapEnd b = b' → ∃ a, hL.mapEnd a = a' ∧ K.Parallel b a := by
  induction hab with
  | rel a' b' h =>
    exact ⟨fun a ha => (hL.exists_isOpposite hact h ha).imp fun b hb => ⟨hb.1, .rel _ _ hb.2⟩,
      fun b hb => (hL.exists_isOpposite hact h.symm hb).imp fun a ha => ⟨ha.1, .rel _ _ ha.2⟩⟩
  | refl a' => exact ⟨fun a ha => ⟨a, ha, .refl _⟩, fun a ha => ⟨a, ha, .refl _⟩⟩
  | symm a' b' _ ih => exact ih.symm
  | trans a' b' c' _ _ ih₁ ih₂ =>
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · obtain ⟨b, hb, hab⟩ := ih₁.1 a ha
      obtain ⟨c, hc, hbc⟩ := ih₂.1 b hb
      exact ⟨c, hc, hab.trans _ _ _ hbc⟩
    · obtain ⟨b, hb, hcb⟩ := ih₂.2 c hc
      obtain ⟨a, ha, hba⟩ := ih₁.2 b hb
      exact ⟨a, ha, hcb.trans _ _ _ hba⟩

/-- An edge of a hyperplane of the quotient lifts through a lift of another one. -/
theorem exists_sameHyperplane (hact : K.IsCubicalAction G) {a' b' : L.End}
    (hab : L.SameHyperplane a' b') {a : K.End} (ha : hL.mapEnd a = a') :
    ∃ b, hL.mapEnd b = b' ∧ K.SameHyperplane a b := by
  rcases hab with h | h
  · exact ((hL.exists_parallel hact h).1 a ha).imp fun b hb => ⟨hb.1, Or.inl hb.2⟩
  · obtain ⟨b, hb, hab⟩ := (hL.exists_parallel hact h).1 a ha
    exact ⟨b.reverse, by rw [hL.mapEnd_reverse, hb, End.reverse_reverse],
      Or.inr (by rwa [End.reverse_reverse])⟩

/-- Adjacent ends of the quotient lift through a lift of the first. -/
theorem exists_adjacent (hact : K.IsCubicalAction G) {a' b' : L.End} (hab : L.Adjacent a' b')
    {a : K.End} (ha : hL.mapEnd a = a') : ∃ b, hL.mapEnd b = b' ∧ K.Adjacent a b := by
  obtain ⟨hne, e', c', hc'⟩ := hab
  obtain ⟨i, hi⟩ : a' ∈ L.endsAt e' c' := hc' ▸ Set.mem_insert a' {b'}
  obtain ⟨j, hj⟩ : b' ∈ L.endsAt e' c' := hc' ▸ Set.mem_insert_of_mem a' rfl
  obtain rfl := hi.eq_side
  obtain rfl := hj.eq_side
  obtain ⟨e, σ, c, h, rfl, rfl⟩ := hL.exists_lift_corner hact e' c' i ha
  have hij : i ≠ j := fun h => hne (by rw [h])
  refine ⟨K.side e c (σ.perm j), hL.mapEnd_side h c j, fun h' => hne ?_, e, c, ?_⟩
  · rw [← hL.mapEnd_side h c i, h', hL.mapEnd_side h c j]
  · rw [endsAt_eq_range]
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk⟩ => ?_, by rintro (rfl | rfl) <;> exact ⟨_, rfl⟩⟩
    obtain ⟨l, rfl⟩ := σ.perm.surjective k
    rcases (show l = i ∨ l = j by omega) with rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm

include hL in
/-- The quotient of a nonpositively curved complex by a free action is nonpositively curved. -/
theorem isNonpositivelyCurved [IsCancelSMul G X] (hact : K.IsCubicalAction G)
    (hK : K.IsNonpositivelyCurved) : L.IsNonpositivelyCurved := by
  obtain ⟨hK₁, hK₂, hK₃⟩ := hK
  refine ⟨fun n e' c' i j a' hi hj => ?_, fun n e₁' e₂' c₁' c₂' heq => ?_, fun s hs hpair => ?_⟩
  · obtain rfl := hi.eq_side
    obtain ⟨a, -, ha⟩ := hL.exists_end_over hact (L.side e' c' i)
      (v := (L.side e' c' i).origin.out) (Quotient.out_eq _).symm
    obtain ⟨e, σ, c, h, rfl, -⟩ := hL.exists_lift_corner hact e' c' i ha
    refine σ.perm.injective (hK₁ n e c _ _ _ (K.isEdgeAt_side e c _) ?_)
    rw [hL.mapEnd_inj hact (a := K.side e c (σ.perm i)) (b := K.side e c (σ.perm j))
      (by rw [origin_side, origin_side]) (by rw [hL.mapEnd_side h, hL.mapEnd_side h, ← hj.eq_side])]
    exact K.isEdgeAt_side e c _
  · obtain ⟨a, -, ha⟩ := hL.exists_end_over hact (L.side e₁' c₁' 0)
      (v := (L.side e₁' c₁' 0).origin.out) (Quotient.out_eq _).symm
    obtain ⟨i, hi⟩ : L.side e₁' c₁' 0 ∈ L.endsAt e₂' c₂' :=
      heq ▸ ⟨0, L.isEdgeAt_side e₁' c₁' 0⟩
    obtain ⟨e₁, σ₁, c₁, h₁, rfl, rfl⟩ := hL.exists_lift_corner hact e₁' c₁' 0 ha
    obtain ⟨e₂, σ₂, c₂, h₂, rfl, he⟩ :=
      hL.exists_lift_corner hact e₂' c₂' i (ha.trans hi.eq_side)
    have ho : K.map e₂ (corner c₂) = K.map e₁ (corner c₁) := by
      rw [← origin_side, he, origin_side]
    have himage : hL.mapEnd '' K.endsAt e₁ c₁ = hL.mapEnd '' K.endsAt e₂ c₂ := by
      rw [hL.image_endsAt h₁, hL.image_endsAt h₂, heq]
    have hsub : ∀ {e e₀ : K.cell (n + 1)} {c c₀}, K.map e (corner c) = K.map e₀ (corner c₀) →
        hL.mapEnd '' K.endsAt e c ⊆ hL.mapEnd '' K.endsAt e₀ c₀ →
          K.endsAt e c ⊆ K.endsAt e₀ c₀ := by
      intro e e₀ c c₀ ho hsub x hx
      obtain ⟨y, hy, hxy⟩ := hsub ⟨x, hx, rfl⟩
      obtain ⟨k, rfl⟩ := (K.endsAt_eq_range e c ▸ hx :)
      obtain ⟨l, rfl⟩ := (K.endsAt_eq_range e₀ c₀ ▸ hy :)
      rw [← hL.mapEnd_inj hact (a := K.side e₀ c₀ l) (by rw [origin_side, origin_side, ho]) hxy]
      exact hy
    obtain ⟨rfl, rfl⟩ := hK₂ n e₁ e₂ c₁ c₂
      ((hsub ho.symm himage.subset).antisymm (hsub ho himage.superset))
    obtain ⟨rfl, hσ⟩ : e₁' = e₂' ∧ σ₁.cornerImage c₁ = σ₂.cornerImage c₁ := by
      let s : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
      have hint : IsInterior fun k => turn (c₁ k) s :=
        fun k => turn_mem_Ioo _ (by constructor <;> norm_num [s])
      have hpt : ∀ σ : CubeIsometry (n + 1), σ.apply (fun k => turn (c₁ k) s) =
          fun k => turn (σ.cornerImage c₁ k) s := fun σ => funext fun k => (turn_xor _ _ _).symm
      have heq' := L.eq_of_interior_eq (σ₁.isInterior_apply hint) (σ₂.isInterior_apply hint)
        ((h₁ _).symm.trans (h₂ _))
      simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq, hpt] at heq'
      refine ⟨heq'.1, funext fun k => ?_⟩
      have hv := congrArg Subtype.val (congrFun heq'.2 k)
      revert hv
      cases σ₁.cornerImage c₁ k <;> cases σ₂.cornerImage c₁ k <;> simp [coe_turn, s] <;> norm_num
    exact ⟨rfl, hσ⟩
  · obtain ⟨a₀, ha₀⟩ := hs
    obtain ⟨v, hv⟩ := Quotient.mk_surjective a₀.origin
    have hlift : ∀ a' : s, ∃ a : K.End, a.origin = v ∧ hL.mapEnd a = a'.1 := by
      intro a'
      refine hL.exists_end_over hact a'.1 ?_
      rcases eq_or_ne a'.1 a₀ with h | h
      · rw [h]; exact hv.symm
      · rw [(hpair a'.2 ha₀ h).origin_eq]; exact hv.symm
    choose lift ho hlift using hlift
    classical
    obtain ⟨n, e, c, hc⟩ := hK₃ (s.attach.image lift)
      (Finset.Nonempty.image ⟨⟨a₀, ha₀⟩, Finset.mem_attach _ _⟩ _) (by
        simp only [Set.Pairwise, Finset.coe_image, Set.mem_image, Finset.mem_coe,
          Finset.mem_attach, true_and]
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
        obtain ⟨b, hb, hab⟩ := hL.exists_adjacent hact
          (hpair x.2 y.2 fun h => hne (congrArg lift (Subtype.ext h))) (hlift x)
        have hbo : b.origin = (lift y).origin := by rw [← hab.origin_eq, ho x, ho y]
        rwa [← hL.mapEnd_inj hact hbo (hb.trans (hlift y).symm)])
    obtain ⟨e', σ, h⟩ := hL n e
    refine ⟨n, e', σ.cornerImage c, ?_⟩
    rw [← hL.image_endsAt h, hc, Finset.coe_image, ← Set.image_comp]
    ext x
    simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe, Finset.mem_attach, true_and]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (hlift y).symm ▸ y.2, fun hx => ⟨⟨x, hx⟩, hlift _⟩⟩

include hL in
/-- **The quotient is special** when the complex is nonpositively curved, no translate of an end
lies in the hyperplane of a different end at its vertex, none lies in the reversed class of the
end, and hyperplanes through two ends at a vertex cross, at that vertex, as soon as a translate
of one crosses the other. -/
theorem isSpecial [IsCancelSMul G X] (hact : K.IsCubicalAction G)
    (hK : K.IsNonpositivelyCurved)
    (hsame : ∀ (g : G) (a b : K.End), a.origin = b.origin →
      K.SameHyperplane ((hact g).mapEnd a) b → a = b)
    (hside : ∀ (g : G) (a : K.End), ¬K.Parallel ((hact g).mapEnd a) a.reverse)
    (hcross : ∀ (g : G) (a b a₂ b₂ : K.End), a.origin = b.origin → a ≠ b →
      K.Adjacent a₂ b₂ → K.SameHyperplane ((hact g).mapEnd a) a₂ → K.SameHyperplane b b₂ →
        K.Adjacent a b) : L.IsSpecial := by
  have over : ∀ a' : L.End, ∃ a : K.End, hL.mapEnd a = a' := fun a' =>
    (hL.exists_end_over hact a' (v := a'.origin.out) (Quotient.out_eq _).symm).imp fun _ h => h.2
  refine ⟨hL.isNonpositivelyCurved hact hK, fun a' h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := over a'
    obtain ⟨b, hb, hab⟩ := (hL.exists_parallel hact h).1 a rfl
    rw [← hL.mapEnd_reverse] at hb
    obtain ⟨g, hg⟩ := hL.exists_smul_eq hact hb.symm
    have hr := ((hact g).mapEnd_reverse a).symm.trans hg
    refine hside g a ?_
    rw [← End.reverse_reverse ((hact g).mapEnd a), hr]
    exact hab.reverse.symm
  · rintro ⟨a', b', hadj, hsh⟩
    obtain ⟨a, rfl⟩ := over a'
    obtain ⟨b, rfl, hab⟩ := hL.exists_adjacent hact hadj rfl
    obtain ⟨b₂, hb₂, hab₂⟩ := hL.exists_sameHyperplane hact hsh rfl
    obtain ⟨g, rfl⟩ := hL.exists_smul_eq hact hb₂.symm
    refine hadj.1 (congrArg _ (hsame g⁻¹ a b hab.origin_eq ?_))
    simpa only [hact.mapEnd_inv_mapEnd] using (hact g⁻¹).mapEnd_sameHyperplane hab₂
  · rintro ⟨a', b', hne, horig, hpar, -⟩
    obtain ⟨a, rfl⟩ := over a'
    obtain ⟨b, ho, rfl⟩ := hL.exists_end_over hact b'
      (v := a.origin) (horig.symm.trans (hL.origin_mapEnd a))
    obtain ⟨b₂, hb₂, hab₂⟩ := (hL.exists_parallel hact hpar).1 a rfl
    obtain ⟨g, rfl⟩ := hL.exists_smul_eq hact hb₂.symm
    refine hne (congrArg _ (hsame g⁻¹ a b ho.symm ?_))
    simpa only [hact.mapEnd_inv_mapEnd] using
      (hact g⁻¹).mapEnd_sameHyperplane (Or.inl hab₂ : K.SameHyperplane a _)
  · rintro ⟨a', b', a₂', b₂', hnsh, ⟨hadj, hsa, hsb⟩, horig, hnadj⟩
    obtain ⟨a, rfl⟩ := over a'
    obtain ⟨b, ho, rfl⟩ := hL.exists_end_over hact b'
      (v := a.origin) (horig.symm.trans (hL.origin_mapEnd a))
    obtain ⟨a₂, rfl, ha₂⟩ := hL.exists_sameHyperplane hact hsa rfl
    obtain ⟨b₂, rfl, hab₂⟩ := hL.exists_adjacent hact hadj rfl
    obtain ⟨b₃, hb₃, hbb₃⟩ := hL.exists_sameHyperplane hact hsb rfl
    obtain ⟨g, rfl⟩ := hL.exists_smul_eq hact hb₃.symm
    have hne : a ≠ b := fun h => hnsh (h ▸ Or.inl (.refl _))
    have hmap : hL.mapEnd a ≠ hL.mapEnd b := fun h => hne (hL.mapEnd_inj hact ho.symm h)
    have hadj₃ : K.Adjacent ((hact g).mapEnd a₂) ((hact g).mapEnd b₂) :=
      (hact g).mapEnd_adjacent hab₂ fun h => hab₂.1 (hact.mapEnd_injective g h)
    exact hnadj (hL.mapEnd_adjacent (hcross g a b _ _ ho.symm hne hadj₃
      ((hact g).mapEnd_sameHyperplane ha₂) hbb₃) hmap)

end IsQuotientComplex

end CubeComplex
