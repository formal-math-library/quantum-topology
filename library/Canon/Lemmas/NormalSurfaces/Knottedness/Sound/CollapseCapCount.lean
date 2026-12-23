/-
Counts on a complex and on the one with plates in place of caps in it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseCapPotentials
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Sectors
import Canon.Lemmas.NormalSurfaces.Knottedness.EndParts
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# Counts over plates

With plates in place of parts that are caps the Euler characteristic of the slit lakes stays, and
so do the numbers of marks at vertices where there are three, all others having two.

## Main results

* `PatternedComplex.CollapseSetting.slitEuler_old`: the Euler characteristic.
* `PatternedComplex.CollapseSetting.degree_old_iff`, `ncard_branches_old`: the marks at vertices.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

/-- With regular vertices the degree counts the marks round the turn. -/
theorem markDegree_eq_ncard_turn {X : PatternedComplex} (hX : X.HasRegularVertices)
    {d : Fin X.size} (hd : X.kind d ≠ .glued) :
    X.markDegree d = {e | X.IsLineDart e ∧ X.turn.SameCycle d e}.ncard :=
  congrArg Set.ncard (Set.ext fun e =>
    ⟨fun h => ⟨⟨h.2.1, h.1⟩, (vertexSetoid_iff_sameCycle hX hd (by rw [h.1]; exact nofun)).1 h.2.2⟩,
      fun h => ⟨h.1.2, h.1.1,
        (vertexSetoid_iff_sameCycle hX hd (by rw [h.1.2]; exact nofun)).2 h.2⟩⟩)

namespace CollapseSetting

open PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}

/-- One turn cycle with plates is over one. -/
theorem sameCycle_liftDart {e f : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued)
    (h : (C.plated D).turn.SameCycle e f) : C.turn.SameCycle (S.liftDart e) (S.liftDart f) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact Perm.SameCycle.refl _ _
  | succ i ih =>
    obtain ⟨n, -, e', -⟩ := S.turn_liftDart ((kind_turn_pow_ne_iff e i).2 he)
    rw [pow_succ', Perm.mul_apply, ← e']
    exact ih.trans ⟨n, by simp⟩

/-- A mark in the turn cycle over a dart is over one in its turn cycle. -/
theorem exists_liftDart_of_sameCycle {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) {d : Fin C.size} (hd : C.mark d = true)
    (h : C.turn.SameCycle (S.liftDart e) d) :
    ∃ f, (C.plated D).turn.SameCycle e f ∧ S.liftDart f = d := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i using Nat.strong_induction_on generalizing e with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨e, Perm.SameCycle.refl _ _, rfl⟩
    obtain ⟨n, hn, e', hfree⟩ := S.turn_liftDart he
    rcases Nat.lt_or_ge i n with hin | hin
    · rw [(hfree i hi hin).2] at hd
      exact nomatch hd
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
      rw [pow_add, Perm.mul_apply, e'] at hd ⊢
      obtain ⟨f, hf, ef⟩ := ih j (by omega) ((kind_turn_ne_iff e).2 he) hd
      exact ⟨f, Perm.SameCycle.trans ⟨1, by simp⟩ hf, ef⟩

/-- Marks with plates are apart over them. -/
theorem liftDart_inj {e f : Fin (C.plated D).size} (he : (C.plated D).IsLineDart e)
    (hf : (C.plated D).IsLineDart f) (h : S.liftDart e = S.liftDart f) : e = f := by
  have h₁ : S.image (S.liftDart e) = e := (S.contraction.lift_spec e he.1 he.2).2.2
  have h₂ : S.image (S.liftDart f) = f := (S.contraction.lift_spec f hf.1 hf.2).2.2
  rw [← h₁, h, h₂]

/-- A dart over a mark is one. -/
theorem isLineDart_liftDart_iff {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) :
    C.IsLineDart (S.liftDart e) ↔ (C.plated D).IsLineDart e := by
  rw [IsLineDart, IsLineDart, S.mark_liftDart he, S.kind_liftDart he]

/-- The first segments of two lines are apart. -/
theorem seg_ne {A B A' B' : Fin 4} (h : IsPlateLine (S.lakes k) A B)
    (h' : IsPlateLine (S.lakes k) A' B') (hne : A ≠ A') : S.seg k A B ≠ S.seg k A' B' := fun e =>
  hne (((S.shape k).seg_spec _ _ h).2.1.2.symm.trans
    ((congrArg (S.face k) e).trans ((S.shape k).seg_spec _ _ h').2.1.2))

/-- **The first segment of a line has no step.** -/
theorem not_isLineStep_seg {A B : Fin 4} (h : IsPlateLine (S.lakes k) A B)
    (y : Fin (S.part k).size) :
    ¬ (S.part k).IsLineStep (S.out k) (S.seg k A B) y := by
  rintro ⟨x, h₁, h₂, -, rfl, -, -, -, hy⟩
  have exit : ∀ {q}, (S.part k).Sector (S.seg k A B) ((S.part k).boundaryMate q) →
      q ∈ (S.part k).quadDarts (S.out k) → False := fun {q} hs hq => by
    rw [h₁.unique hs, boundaryMate_boundaryMate] at hy
    exact hy.2 hq
  have three : ∀ {A' B' A'' B''}, (S.part k).Sector (S.seg k A B) (S.seg k A' B') →
      (S.part k).Sector (S.seg k A' B') (S.seg k A'' B'') →
      IsPlateLine (S.lakes k) A'' B'' → A ≠ A'' → False :=
    fun hs hs' h'' hne => S.seg_ne h h'' hne ((h₁.unique hs ▸ h₂).unique hs')
  obtain ⟨hhead, hlast⟩ := S.head_last k
  set a := (S.out k)[0]'(S.length_pos k)
  set z := (S.out k)[(S.out k).length - 1]'(Nat.sub_one_lt_of_lt (S.length_pos k))
  have hl0 : S.lakes k ≠ 0 := by
    rcases isPlateLine_cases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
  obtain ⟨-, f₀, -, f₁⟩ := (S.shape k).first hl0 a hhead
  obtain ⟨-, l₀, -, l₁⟩ := (S.shape k).last hl0 z hlast
  have hza := List.mem_of_mem_getLast? hlast
  have hha := List.mem_of_mem_head? hhead
  have qa : a ∈ (S.part k).quadDarts (S.out k) := mem_quadDarts.2 ⟨a, hha, .inl rfl⟩
  have qa₁ : (S.part k).next a ∈ (S.part k).quadDarts (S.out k) :=
    mem_quadDarts.2 ⟨a, hha, .inr (.inl rfl)⟩
  have qz₂ : (S.part k).next ((S.part k).next z) ∈ (S.part k).quadDarts (S.out k) :=
    mem_quadDarts.2 ⟨z, hza, .inr (.inr (.inl rfl))⟩
  have qz₃ : (S.part k).next ((S.part k).next ((S.part k).next z)) ∈
      (S.part k).quadDarts (S.out k) := mem_quadDarts.2 ⟨z, hza, .inr (.inr (.inr rfl))⟩
  rcases isPlateLine_cases h with ⟨e, h'⟩ | ⟨e, h'⟩
  · have hfs : firstSide (S.lakes k) = 2 := by rw [e]; rfl
    rw [hfs] at f₀ f₁
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
        | exact exit f₀ qa
        | exact exit f₁ qa₁
        | exact exit l₀ qz₃
        | exact exit l₁ qz₂
  · have hfs : firstSide (S.lakes k) = 3 := by rw [e]; rfl
    rw [hfs] at f₀ f₁
    obtain ⟨⟨u₁, u₂, u₃⟩, v₁, v₂, v₃⟩ := (S.shape k).between e
    have hline : ∀ {A' B'}, IsPlateLine 2 A' B' → IsPlateLine (S.lakes k) A' B' :=
      fun hl => e.symm ▸ hl
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
        | exact exit f₀ qa
        | exact exit f₁ qa₁
        | exact exit l₀ qz₃
        | exact exit l₁ qz₂
        | exact three u₁ u₂ (hline (by unfold IsPlateLine; decide)) (by decide)
        | exact three u₂ u₃ (hline (by unfold IsPlateLine; decide)) (by decide)
        | exact three u₃ u₁ (hline (by unfold IsPlateLine; decide)) (by decide)
        | exact three v₁ v₂ (hline (by unfold IsPlateLine; decide)) (by decide)
        | exact three v₂ v₃ (hline (by unfold IsPlateLine; decide)) (by decide)
        | exact three v₃ v₁ (hline (by unfold IsPlateLine; decide)) (by decide)

/-- An inner mark that is no first segment has a step. -/
theorem exists_isLineStep {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x)
    (hm : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x))
    (hu : C.mark (S.emb k x) = true) :
    x = S.seg k (S.face k x) (S.face k ((S.part k).boundaryMate x)) ∨
      ∃ y, (S.part k).IsLineStep (S.out k) x y := by
  obtain ⟨hl, hline⟩ := S.isPlateLine_face hx hm hu
  set r := (S.part k).IsLineStep (S.out k)
  set s := S.seg k (S.face k x) (S.face k ((S.part k).boundaryMate x))
  have fwd : ∀ {a b}, r a b → (Relation.ReflTransGen r a s ↔ Relation.ReflTransGen r b s) := by
    intro a b hab
    refine ⟨fun ha => ?_, fun hb => Relation.ReflTransGen.head hab hb⟩
    rcases ha.cases_head with rfl | ⟨c, hac, hcs⟩
    · exact absurd hab (S.not_isLineStep_seg hl b)
    · obtain ⟨u, hu₁, -, -, rfl, -⟩ := hac
      obtain ⟨v, hv₁, -, -, rfl, -⟩ := hab
      rwa [hv₁.unique hu₁]
  have key : ∀ {a b}, Relation.EqvGen r a b →
      (Relation.ReflTransGen r a s ↔ Relation.ReflTransGen r b s) := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact fwd h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rcases ((key hline).2 Relation.ReflTransGen.refl).cases_head with h | ⟨c, hc, -⟩
  exacts [.inl h, .inr ⟨c, hc⟩]

variable (hreg : C.HasRegularVertices) (hreg' : (C.plated D).HasRegularVertices)
include hreg

/-- **A mark is over one with plates or has one other at its vertex.** -/
theorem exists_liftDart_or_two {d : Fin C.size} (hd : C.IsLineDart d) :
    (∃ e, (C.plated D).IsLineDart e ∧ S.liftDart e = d) ∨ C.markDegree d = 2 := by
  rcases S.isVisible_or_isInner hd.2 with hv | ⟨k, x, hx, hm, rfl⟩
  · exact .inl ⟨S.outside d, ⟨(S.mark_outside hv).trans hd.1, (S.kind_outside hv).trans hd.2⟩,
      S.liftDart_outside hv⟩
  obtain ⟨hl, -⟩ := S.isPlateLine_face hx hm hd.1
  rcases S.exists_isLineStep hx hm hd.1 with e | ⟨y, x', h₁, h₂, hne, rfl, -, -, hx', hy⟩
  · exact .inl ⟨S.lineDart k _ _, ⟨(S.lineDart_spec k hl).2.1, (S.lineDart_spec k hl).1⟩,
      (S.liftDart_lineDart hl).trans (congrArg (S.emb k) e.symm)⟩
  have hu' : C.mark (S.emb k x') = true := (S.mark_emb k x' hx' hy).symm.trans h₁.2.1
  obtain ⟨n, hn, en, fn⟩ := S.turn_path (S.turn_emb hx hm) hm h₁
  obtain ⟨m, hm', em, fm⟩ := S.turn_path (S.turn_emb hx' hy) hy h₂
  have s₁ : C.Sector (S.emb k x) (S.emb k x') :=
    ⟨hd.1, hu', n, hn, en, fun i h h' => (fn i h h').2⟩
  have s₂ : C.Sector (S.emb k x') (S.emb k x) :=
    ⟨hu', hd.1, m, hm', em, fun i h h' => (fm i h h').2⟩
  refine .inr ?_
  rw [markDegree_eq_ncard_turn hreg (by rw [hd.2]; exact nofun),
    show {e | C.IsLineDart e ∧ C.turn.SameCycle (S.emb k x) e} = {S.emb k x, S.emb k x'} from
      Set.ext fun e => ⟨fun he => s₁.eq_or_eq s₂ he.1.1 he.2, ?_⟩]
  · exact Set.ncard_pair fun e => hne (S.emb_injective k e)
  · rintro (rfl | rfl)
    · exact ⟨hd, Perm.SameCycle.refl _ _⟩
    · exact ⟨hd.of_sameCycle hu' s₁.sameCycle, s₁.sameCycle⟩

include hreg'

/-- **As many marks over a vertex as with plates.** -/
theorem markDegree_liftDart {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued) :
    C.markDegree (S.liftDart e) = (C.plated D).markDegree e := by
  rw [markDegree_eq_ncard_turn hreg' he,
    markDegree_eq_ncard_turn hreg (by rw [S.kind_liftDart he]; exact he),
    ← Set.InjOn.ncard_image (f := S.liftDart)
      (s := {f | (C.plated D).IsLineDart f ∧ (C.plated D).turn.SameCycle e f})
      fun f hf g hg => S.liftDart_inj hf.1 hg.1]
  refine congrArg Set.ncard (Set.ext fun d => ⟨fun hd => ?_, ?_⟩)
  · obtain ⟨f, hf, rfl⟩ := S.exists_liftDart_of_sameCycle he hd.1.1 hd.2
    obtain ⟨i, ei⟩ := hf.exists_nat_pow_eq
    exact ⟨f, ⟨(S.isLineDart_liftDart_iff (ei ▸ (kind_turn_pow_ne_iff e i).2 he)).1 hd.1, hf⟩, rfl⟩
  · rintro ⟨f, ⟨hf, hef⟩, rfl⟩
    exact ⟨(S.isLineDart_liftDart_iff (by rw [hf.2]; exact nofun)).2 hf,
      S.sameCycle_liftDart he hef⟩

include S

/-- **Marks branch at most in threes with plates just when they do so.** -/
theorem degree_old_iff :
    (∀ e, (C.plated D).kind e = .lake → (C.plated D).markDegree e ∈ ({0, 2, 3} : Finset ℕ)) ↔
      ∀ d, C.kind d = .lake → C.markDegree d ∈ ({0, 2, 3} : Finset ℕ) := by
  refine ⟨fun h d hd => ?_, fun h e he => ?_⟩
  · have hd' : C.kind d ≠ .glued := by rw [hd]; exact nofun
    rcases Set.eq_empty_or_nonempty {e | C.IsLineDart e ∧ C.turn.SameCycle d e} with h₀ | ⟨g, hg⟩
    · rw [markDegree_eq_ncard_turn hreg hd', h₀, Set.ncard_empty]
      decide
    have hgd : C.markDegree d = C.markDegree g := by
      rw [markDegree_eq_ncard_turn hreg hd', markDegree_eq_ncard_turn hreg hg.1.kind_ne]
      exact congrArg Set.ncard (Set.ext fun x =>
        and_congr_right fun _ => ⟨hg.2.symm.trans, hg.2.trans⟩)
    rw [hgd]
    rcases S.exists_liftDart_or_two hreg hg.1 with ⟨e, he, rfl⟩ | e
    · rw [S.markDegree_liftDart hreg hreg' he.kind_ne]
      exact h e he.2
    · rw [e]
      decide
  · have he' : (C.plated D).kind e ≠ .glued := by rw [he]; exact nofun
    rw [← S.markDegree_liftDart hreg hreg' he']
    exact h _ ((S.kind_liftDart he').trans he)

/-- **Marks branch as often with plates.** -/
theorem ncard_branches_old :
    {e | (C.plated D).kind e = .lake ∧ (C.plated D).mark e = true ∧
        (C.plated D).markDegree e = 3}.ncard =
      {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard := by
  rw [← Set.InjOn.ncard_image (f := S.liftDart) fun e he f hf =>
    S.liftDart_inj ⟨he.2.1, he.1⟩ ⟨hf.2.1, hf.1⟩]
  refine congrArg Set.ncard (Set.ext fun d => ⟨?_, fun hd => ?_⟩)
  · rintro ⟨e, ⟨hk, hm, h₃⟩, rfl⟩
    have he : (C.plated D).kind e ≠ .glued := by rw [hk]; exact nofun
    exact ⟨(S.kind_liftDart he).trans hk, (S.mark_liftDart he).trans hm,
      (S.markDegree_liftDart hreg hreg' he).trans h₃⟩
  · rcases S.exists_liftDart_or_two hreg ⟨hd.2.1, hd.1⟩ with ⟨e, he, rfl⟩ | e
    · exact ⟨e, ⟨he.2, he.1, (S.markDegree_liftDart hreg hreg' he.kind_ne).symm.trans hd.2.2⟩, rfl⟩
    · rw [hd.2.2] at e
      omega

omit hreg hreg'

variable {out : List (Fin C.size)} {lakes : Fin 3}

/-- **The Euler characteristic stays**, when the faces off a chain have potentials. -/
theorem slitEuler_old (hcap : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k))
    (hout : ∀ o ∈ out, o ∈ D.kept) (hch : C.IsOuterChain out (decide (lakes = 0)))
    (hml : ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake)
    (hfaces : ∀ a ∈ out.head?, ∀ z ∈ out.getLast?,
      (C.capFaces a z lakes).Pairwise (fun x y => ¬ C.faceSetoid x y) ∧
        (∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d) ∧
        (lakes = 1 → C.faceSetoid (C.boundaryMate (C.next a))
          (C.boundaryMate (C.next (C.next (C.next z))))))
    (hpot : C.HasFacePotentials out) : (C.plated D).slitEuler = C.slitEuler := by
  obtain ⟨a, l, he⟩ := List.exists_cons_of_ne_nil hch.ne_nil
  have ha : a ∈ out.head? := by simp [he]
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? := ⟨_, List.getLast?_eq_some_getLast hch.ne_nil⟩
  have hch' := (S.isOuterChain_old_iff hout).2 hch
  have hml' := S.forall_kind_mate_iff.2 hml
  have ha' : S.old a ∈ (out.map S.old).head? := by simp [List.head?_map, Option.mem_def.1 ha]
  have hz' : S.old z ∈ (out.map S.old).getLast? := by
    simp [List.getLast?_map, Option.mem_def.1 hz]
  have hf := hfaces a ha z hz
  have hf' := (S.faces_old_iff hcap hout hch.kind hml).2 hfaces _ ha' _ hz'
  have hoff := eulerChar_offChain_eq hch hml ha hz hf.1 hf.2.1 hpot
  have hoff' := eulerChar_offChain_eq hch' hml' ha' hz' hf'.1 hf'.2.1
    (S.hasFacePotentials_old hcap hout hpot)
  have hlen : ((C.plated D).capFaces (S.old a) (S.old z) lakes).tail.length =
      (C.capFaces a z lakes).tail.length := by
    rw [← (S.capFaces_old (lakes := lakes) hout hch.kind hml (List.mem_of_mem_head? ha)
      (List.mem_of_mem_getLast? hz)).1, ← List.map_tail, List.length_map]
  let K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  let K' : Set (C.plated D).LakeFlag :=
    {φ | φ.1.1 ∉ (C.plated D).quadDarts (out.map S.old)}
  let f : ↥(Kᶜ) → ↥(K'ᶜ) := fun φ =>
    ⟨(⟨S.old φ.1.1.1,
      (S.kind_old (mem_kept_of_mem_quadDarts hout (not_not.1 φ.2))).trans φ.1.1.2⟩, φ.1.2),
      not_not.2 ((S.mem_quadDarts_old hout).2 ⟨_, not_not.1 φ.2, rfl⟩)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun φ ψ e => ?_, fun ψ => ?_⟩
    · have e₁ := congrArg (fun u : ↥(K'ᶜ) => u.1.1.1) e
      have e₂ := congrArg (fun u : ↥(K'ᶜ) => u.1.2) e
      exact Subtype.ext (Prod.ext (Subtype.ext (S.old_inj
        (mem_kept_of_mem_quadDarts hout (not_not.1 φ.2))
        (mem_kept_of_mem_quadDarts hout (not_not.1 ψ.2)) e₁)) e₂)
    · obtain ⟨d, hd, e⟩ := (S.mem_quadDarts_old hout).1 (not_not.1 ψ.2)
      exact ⟨⟨(⟨d, hch.kind_of_mem_quadDarts hd⟩, ψ.1.2), not_not.2 hd⟩,
        Subtype.ext (Prod.ext (Subtype.ext e) rfl)⟩
  let F := Equiv.ofBijective f hbij
  have h₀ : ∀ φ, F (C.lakeEndPerm.subtypePerm
      (FlagMove.apply_mem_compl_iff (K := K) hch.apply_mem_iff.1) φ) =
      (C.plated D).lakeEndPerm.subtypePerm
        (FlagMove.apply_mem_compl_iff (K := K') hch'.apply_mem_iff.1) (F φ) :=
    fun φ => Subtype.ext rfl
  have h₁ : ∀ φ, F (C.lakeCornerPerm.subtypePerm
      (FlagMove.apply_mem_compl_iff (K := K) hch.apply_mem_iff.2.1) φ) =
      (C.plated D).lakeCornerPerm.subtypePerm
        (FlagMove.apply_mem_compl_iff (K := K') hch'.apply_mem_iff.2.1) (F φ) := by
    rintro ⟨⟨⟨d, hd⟩, b⟩, hq⟩
    have hk := not_not.1 hq
    cases b
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
      change S.old (C.next.symm d) = (C.plated D).next.symm (S.old d)
      have hk' : C.next.symm d ∈ C.quadDarts out := by
        rw [← hch.next_mem_quadDarts_iff, Equiv.apply_symm_apply]
        exact hk
      rw [Equiv.eq_symm_apply, S.next_old (mem_kept_of_mem_quadDarts hout hk'),
        Equiv.apply_symm_apply]
    · exact Subtype.ext (Prod.ext (Subtype.ext
        (S.next_old (mem_kept_of_mem_quadDarts hout hk)).symm) rfl)
  have h₂ : ∀ φ, F (C.slitMatePerm.subtypePerm
      (FlagMove.apply_mem_compl_iff (K := K) hch.apply_mem_iff.2.2) φ) =
      (C.plated D).slitMatePerm.subtypePerm
        (FlagMove.apply_mem_compl_iff (K := K') hch'.apply_mem_iff.2.2) (F φ) := by
    rintro ⟨⟨⟨d, hd⟩, b⟩, hq⟩
    have hk := mem_kept_of_mem_quadDarts hout (not_not.1 hq)
    refine Subtype.ext ?_
    cases hu : C.mark d
    · have hm := hml d hd
      have hk' := mem_kept_of_mem_quadDarts hout
        (hch.boundaryMate_mem_quadDarts (not_not.1 hq) hu)
      have e : (C.plated D).boundaryMate (S.old d) = S.old (C.boundaryMate d) :=
        (S.boundaryMate_old_eq_iff hk hk' (by rw [hd]; exact nofun)
          (by rw [hm]; exact nofun)).2 rfl
      simp only [F, f, Equiv.ofBijective_apply, Perm.subtypePerm_apply]
      rw [slitMatePerm_of_not_mark (φ := (⟨S.old d, (S.kind_old hk).trans hd⟩, b))
        ((S.mark_old hk).trans hu) (by rw [e, S.kind_old hk', hm])]
      simp only [slitMatePerm_of_not_mark (φ := (⟨d, hd⟩, b)) hu hm, e]
    · simp only [F, f, Equiv.ofBijective_apply, Perm.subtypePerm_apply]
      rw [slitMatePerm_of_mark (φ := (⟨S.old d, (S.kind_old hk).trans hd⟩, b))
        ((S.mark_old hk).trans hu)]
      simp only [slitMatePerm_of_mark (φ := (⟨d, hd⟩, b)) hu]
  refine (FlagMove.eulerChar_eq_add (K := K') hch'.apply_mem_iff.1 hch'.apply_mem_iff.2.1
    hch'.apply_mem_iff.2.2 : (C.plated D).slitEuler = _).trans (Eq.trans ?_
      (FlagMove.eulerChar_eq_add (K := K) hch.apply_mem_iff.1 hch.apply_mem_iff.2.1
        hch.apply_mem_iff.2.2).symm)
  refine congrArg₂ (· + ·) ?_ ?_
  · exact hoff'.trans ((congrArg Nat.cast hlen).trans hoff.symm)
  · simp only [eulerChar]
    rw [numCircles_congr F h₁ h₂, numCircles_congr F h₀ h₂, numCircles_congr F h₀ h₁]

end CollapseSetting

end NormalSurfaces.Knottedness.PatternedComplex
