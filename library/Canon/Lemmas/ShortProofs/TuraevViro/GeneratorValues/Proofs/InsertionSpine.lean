/-
The spines of the bands of a banded surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.JoinedSpine
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandChain
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedStages

/-!
# Spines across the bands of circles

The band of a circle of a banded surface has its vertices on the two rims of the circle and its cut
between their marks.  So two spheres with spines that meet their rims at the marks alone give,
banded, a sphere with the joined spine.

## Main results

* `exists_sides_start`: a band has no vertices off its two rims.
* `exists_joinedSpine_stageBand`: **a band between stages.**
* `exists_joinedSpine_banded`: **the last band.**
* `spine_faces_or_cuts`: the edges of joined spines are old or cuts of the bands.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex Function Set StringNet
open ShortProofs.TuraevViro (IsDisjointUnion IsPart)
open ShortProofs.TuraevViroExtended.Pieces
open _root_.TuraevViro _root_.TuraevViro.Excision _root_.TuraevViro.Surfaces

/-- Every vertex of the band of a circle starts a side of the merged band. -/
theorem exists_sides_start {N : ℕ} {nxt : Equiv.Perm (Fin N)} {a : Fin N} {s : LadderShape}
    {o : Fin (s.period + s.period) → Fin (N + N)}
    (hsh : IsShapeOf s (minimalPeriod (⇑nxt) a) (bandX nxt a) (bandY nxt a) (bandTurn nxt a) o)
    (z : Fin (s.period + s.period)) : ∃ y ∈ s.sides, y.1.1 = z := by
  have hl : ∀ l, l % s.period < s.period := fun l => Nat.mod_lt _ s.period_pos
  have hx : ∀ l, o (s.fst (l % s.period)) = bandX nxt a l := fun l => by
    refine (congrFun hsh.fst_eq _).trans ?_
    rw [hsh.period_eq]
    exact congrArg (Fin.natAdd N)
      (IsPeriodicPt.iterate_mod_apply (period_spec nxt a).2.2 l)
  have hy : ∀ l, o (s.snd (l % s.period)) = bandY nxt a l := fun l => by
    refine (congrFun hsh.snd_eq _).trans ?_
    rw [hsh.period_eq]
    exact congrArg (Fin.castAdd N)
      (IsPeriodicPt.iterate_mod_apply (period_spec nxt a).2.1 l)
  have key : ∀ p ∈ s.sides.map (·.1), ∃ y ∈ s.sides, y.1.1 = p.1 := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    exact ⟨y, hy, rfl⟩
  rw [s.plan_spec.1] at key
  rcases hsh.mem_circles z with ⟨l, e⟩ | ⟨l, e⟩
  · obtain rfl := hsh.strictMono.injective (e.symm.trans (hx l).symm)
    exact key (s.fst (l % s.period), s.fst (l % s.period + 1))
      (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 (hl l), rfl⟩))
  · obtain rfl := hsh.strictMono.injective (e.symm.trans (hy l).symm)
    exact key (s.snd (l % s.period), s.snd (l % s.period + 1))
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨_, List.mem_range.2 (hl l), rfl⟩))))

section Stage

variable {n n₁ n₂ : ℕ} {ι₀ ι₅ ι ι₁ ι₂ α I X : Type} {word : I → List α} {L : List α}
  {Pl : MergePlan word L} {K₅ K : PreAbstractSimplicialComplex (Fin n)}
  {P₅ P : Set (Fin 3 → Fin n)} {v₅ : ι₅ → Fin n} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S₅ : DiscClosure K₅ P₅ v₅} {T : DiscClosure K P v} {U₁ : DiscClosure K₁ P₁ v₁}
  {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι₅}
  {j₂ : ι₂ → ι₅} {a₁ : ι₁} {b₂ : ι₂} {dU : ι₅ → ι₀} {dT : ι → ι₀} {left right : ι₀}
  {side : α → Fin n × Fin n} {cut : Fin n × Fin n} {Γ₁ : Set K₁.OrdEdge} {Γ₂ : Set K₂.OrdEdge}
  {f : Fin n → X} {e₁ : Fin n₁ → X} {e₂ : Fin n₂ → X}

/-- **A band between stages**: the joined spine, and another circle of the second part met as
before. -/
theorem exists_joinedSpine_stageBand [Finite ι₁] [Finite ι₂] [Finite ι]
    (A : StageBand Pl S₅ T dU dT left right side cut) (hd : Injective dU)
    (hU : IsDisjointUnion S₅ U₁ U₂ i₁ i₂ j₁ j₂) (ha : dU (j₁ a₁) = left)
    (hb : dU (j₂ b₂) = right) (hcut : cut = (i₁ (v₁ a₁), i₂ (v₂ b₂)))
    (hv : ∀ x, ∃ y ∈ L, (side y).1 = (side x).1) (hf : Injective f)
    (he₁ : ∀ y, f (i₁ y) = e₁ y) (he₂ : ∀ y, f (i₂ y) = e₂ y)
    (H₁ : IsHangingCircle U₁.toMap Γ₁ (Sum.inr a₁) (v₁ a₁))
    (H₂ : IsHangingCircle U₂.toMap Γ₂ (Sum.inr b₂) (v₂ b₂))
    (hf₁ : IsFullSpine U₁.toMap (range Sum.inl) Γ₁)
    (hf₂ : IsFullSpine U₂.toMap (range Sum.inl) Γ₂)
    (hs₁ : IsSphereSpine U₁.toMap (range Sum.inl) Γ₁)
    (hs₂ : IsSphereSpine U₂.toMap (range Sum.inl) Γ₂) :
    ∃ Γ, IsJoinedSpine T Γ f U₁ Γ₁ a₁ e₁ U₂ Γ₂ b₂ e₂ ∧ ∀ e e', e ≠ b₂ → dT e' = dU (j₂ e) →
      IsHangingCircle U₂.toMap Γ₂ (Sum.inr e) (v₂ e) →
        IsHangingCircle T.toMap Γ (Sum.inr e') (v e') := by
  obtain ⟨a, b, jD, emb, tri, c, h, hfa, hfb, hjd, hside, hc⟩ := A
  obtain rfl : a = j₁ a₁ := hd (hfa.trans ha.symm)
  obtain rfl : b = j₂ b₂ := hd (hfb.trans hb.symm)
  obtain ⟨Γ, hΓ⟩ := h.exists_joinedSpine hU (hc.trans hcut)
    (fun x => (hv x).imp fun y => And.imp_right fun e => by rwa [hside, hside]) hf he₁ he₂
    H₁ H₂ hf₁ hf₂ hs₁ hs₂
  refine ⟨Γ, hΓ, fun e e' hne he H => ?_⟩
  obtain he : jD e' = j₂ e := hd ((congrFun hjd e').trans he)
  have hff := hf.prodMap hf
  refine hΓ.symm.isHangingCircle hne H₂ H ?_ (fun x hx => ?_) fun x z hz hx => ?_
  · have hh := congrArg List.head? (h.disc_sides e')
    rw [List.head?_map, List.head?_map, head?_walk, head?_walk, he] at hh
    refine (congrArg f ?_).trans (he₂ _)
    exact (T.vert_discBase e').symm.trans ((congrArg Prod.fst (Option.some.inj hh)).trans
      ((S₅.vert_discBase _).trans (marked_of_part hU.right e)))
  · obtain ⟨y, hy, rfl⟩ := (h.face_disc_iff x).1 hx
    rw [he] at hy
    obtain ⟨z, hz, rfl⟩ := (face_part_disc_iff hU.right y).1 hy
    exact ⟨z, hz, Prod.ext (he₂ _) (he₂ _)⟩
  · refine (h.face_disc_iff x).2 ⟨hU.right.mapDart z, ?_, Subtype.ext (hff ?_)⟩
    · rw [he]
      exact (face_part_disc_iff hU.right _).2 ⟨z, hz, rfl⟩
    · exact (Prod.ext (he₂ _) (he₂ _) :
        Prod.map f f (i₂ z.1.1, i₂ z.1.2) = Prod.map e₂ e₂ z.1).trans hx.symm

end Stage

section Banded

variable {n n₁ n₂ N : ℕ} {J ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (hI : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {a₁ : ι₁} {b₂ : ι₂} {Γ₁ : Set K₁.OrdEdge} {Γ₂ : Set K₂.OrdEdge}

include hI hmk in
/-- **The last band**: the banded surface of two spheres has the joined spine. -/
theorem exists_joinedSpine_banded [Finite ι₁] [Finite ι₂] [Finite ι] {S : Set J} {j₀ : J}
    (hj₀ : j₀ ∉ S) (huniv : insert j₀ S = Set.univ) {sh : LadderShape}
    {o : Fin (sh.period + sh.period) → Fin (N + N)}
    (hsh : IsShapeOf sh (minimalPeriod (⇑nxt) (mk j₀)) (bandX nxt (mk j₀)) (bandY nxt (mk j₀))
      (bandTurn nxt (mk j₀)) o)
    {U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S)}
    {j₁ : ι₁ → ι ⊕ {j : J // j ∉ S} × Bool} {j₂ : ι₂ → ι ⊕ {j : J // j ∉ S} × Bool}
    (hU : IsDisjointUnion U U₁ U₂ i₁ i₂ j₁ j₂) (ha : circleDisc S (j₁ a₁) = rimDisc j₀ true)
    (hb : circleDisc S (j₂ b₂) = rimDisc j₀ false)
    (H₁ : IsHangingCircle U₁.toMap Γ₁ (Sum.inr a₁) (v₁ a₁))
    (H₂ : IsHangingCircle U₂.toMap Γ₂ (Sum.inr b₂) (v₂ b₂))
    (hf₁ : IsFullSpine U₁.toMap (range Sum.inl) Γ₁)
    (hf₂ : IsFullSpine U₂.toMap (range Sum.inl) Γ₂)
    (hs₁ : IsSphereSpine U₁.toMap (range Sum.inl) Γ₁)
    (hs₂ : IsSphereSpine U₂.toMap (range Sum.inl) Γ₂) :
    ∃ Γ, IsJoinedSpine T Γ id U₁ Γ₁ a₁ i₁ U₂ Γ₂ b₂ i₂ := by
  classical
  obtain ⟨L, Pl, hL, hnd, hall, -, hswap⟩ := exists_bandPlan nxt (mk j₀)
  have ha' : j₁ a₁ = Sum.inr (⟨j₀, hj₀⟩, true) := injective_circleDisc S ha
  have hb' : j₂ b₂ = Sum.inr (⟨j₀, hj₀⟩, false) := injective_circleDisc S hb
  obtain ⟨emb, tri, c, hemb, hc, -, hcl⟩ := hI.exists_isBandClosure hmk hj₀ hL hnd hall hswap U
    (K' := K) (P' := P) (by rw [huniv, hI.bandComplex_univ.1])
    (by rw [huniv, hI.bandComplex_univ.2]) T Sum.inl Sum.inl_injective (fun _ => rfl) fun x => by
      rcases x with x | ⟨⟨i, hi⟩, b⟩
      · exact ⟨fun _ => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩, fun _ => ⟨x, rfl⟩⟩
      · refine ⟨fun ⟨y, hy⟩ => absurd hy Sum.inl_ne_inr, fun hne => ?_⟩
        have hij : i = j₀ := (huniv.symm ▸ Set.mem_univ i : i ∈ insert j₀ S).resolve_right hi
        subst hij
        cases b
        exacts [absurd rfl hne.2, absurd rfl hne.1]
  obtain ⟨emb', tri', hemb', h⟩ := hsh.exists_isBandClosure hL hall hcl hemb
  have hmark₁ : gA (mk j₀) = i₁ (v₁ a₁) := by
    have h₁ := marked_of_part hU.left a₁
    rwa [ha'] at h₁
  have hmark₂ : gR (mk j₀) = i₂ (v₂ b₂) := by
    have h₁ := marked_of_part hU.right b₂
    rwa [hb'] at h₁
  rw [← ha', ← hb'] at h
  exact h.exists_joinedSpine hU (hc.trans (Prod.ext hmark₁ hmark₂))
    (fun x => (exists_sides_start hsh x.1.1).imp fun y => And.imp_right fun e => by
      rw [hemb', hemb', e]) injective_id (fun _ => rfl) (fun _ => rfl) H₁ H₂ hf₁ hf₂ hs₁ hs₂

end Banded

section Edges

variable {n n₁ n₂ m N : ℕ} {J ι ι₁ ι₂ ιm : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {K₀ : PreAbstractSimplicialComplex (Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {mk : J → Fin N} {v : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Fin n}
  {U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅) v}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {Km : PreAbstractSimplicialComplex (Fin m)} {Pm : Set (Fin 3 → Fin m)} {vm : ιm → Fin m}
  {T : DiscClosure Km Pm vm} {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂}
  {Γ : Set Km.OrdEdge} {Γ₁ : Set K₁.OrdEdge} {Γ₂ : Set K₂.OrdEdge} {f : Fin m → Fin n}
  {a₁ : ι₁} {b₂ : ι₂} {e₁ : Fin n₁ → Fin n} {e₂ : Fin n₂ → Fin n}

/-- The simplices of the part below the bands are simplices of the part. -/
theorem mem_faces_of_bandComplex_empty {s : Finset (Fin n)}
    (hs : s ∈ (bandComplex K K₀ gA gR col ∅).faces) : s ∈ K₀.faces :=
  hs.2.resolve_right fun ⟨_, hj, _⟩ => Set.notMem_empty _ hj

/-- **The edges of a joined spine** are edges below the bands or cuts, when those of the spines
of its parts are. -/
theorem spine_faces_or_cuts (h : IsJoinedSpine T Γ f U₁ Γ₁ a₁ e₁ U₂ Γ₂ b₂ e₂)
    {C : Fin n × Fin n → Prop} (hC : C (e₁ (v₁ a₁), e₂ (v₂ b₂)))
    (hC' : C (e₂ (v₂ b₂), e₁ (v₁ a₁)))
    (h₁ : ∀ z, U₁.toMap.edge z ∈ Γ₁ →
      ({e₁ z.1.1, e₁ z.1.2} : Finset (Fin n)) ∈ K₀.faces ∨ C (e₁ z.1.1, e₁ z.1.2))
    (h₂ : ∀ z, U₂.toMap.edge z ∈ Γ₂ →
      ({e₂ z.1.1, e₂ z.1.2} : Finset (Fin n)) ∈ K₀.faces ∨ C (e₂ z.1.1, e₂ z.1.2))
    (x : Km.Dart) (hx : T.toMap.edge x ∈ Γ) :
    ({f x.1.1, f x.1.2} : Finset (Fin n)) ∈ K₀.faces ∨ C (f x.1.1, f x.1.2) := by
  rcases h.mem_cases hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | e | e <;>
    obtain ⟨e₀, e₀'⟩ := Prod.ext_iff.1 e <;> dsimp only [Prod.map] at e₀ e₀' <;> rw [e₀, e₀']
  exacts [h₁ z hz, h₂ z hz, Or.inr hC, Or.inr hC']

/-- An edge of a part of the first stage lies below the bands. -/
theorem pair_mem_faces_of_part {j₁ : ι₁ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
    (hU : IsPart U U₁ e₁ j₁) (z : K₁.Dart) :
    ({e₁ z.1.1, e₁ z.1.2} : Finset (Fin n)) ∈ K₀.faces :=
  mem_faces_of_bandComplex_empty (hU.mapDart z).2.2

end Edges

end ShortProofs.TuraevViroExtended

end
