import Canon.Lemmas.StatementNotions.PLBlobs.Cuts
import Canon.Lemmas.StatementNotions.PLBlobs.Parts

/-!
# Blobs of a part of a manifold

The blobs of a part `p : D → W` are blobs of `W`.  This keeps their order, and a field can
be restricted to such a blob, or replaced there, in `D`.  Configurations stay configurations under
gluings and disjoint unions.

## Main definitions

* `PLBlob.Blob.push hp b`: the blob `b` of the part `p : D → W`, as a blob of `W`.
* `PLBlob.Blob.sumEmb h`: the blobs of two summands, as blobs of the disjoint union.

## Main results

* `PLBlob.SystemOfFields.restrict_push`, `PLBlob.SystemOfFields.replace_push`: fields on such blobs.
* `PLBlob.SystemOfFields.IsCut.push`, `PLBlob.SystemOfFields.IsCut.sum`: configurations.
-/

open Set Function PLTopology

noncomputable section

namespace PLBlob

variable {k n : ℕ}

/-- The first stage of a gluing decomposition is a part. -/
theorem GluingSequence.isPart_proj {X W : Manifold k} (h : GluingSequence X W) : IsPart h.proj := by
  obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (X := X) isPL_id injective_id
    (by rw [range_id]; exact isClopen_univ)
  exact ⟨X, h, .first hj rfl⟩

/-- A summand is a part. -/
theorem Manifold.IsSum.isPart {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : IsSum i j) :
    IsPart i :=
  ⟨Z, .homeo (.refl _), .first h rfl⟩

namespace Blob

variable {D W : Manifold (k + 1)} {p : D → W} (hp : IsPart p)

/-- The blob `b` of the part `p : D → W`, as a blob of `W`. -/
def push (b : Blob D) : Blob W :=
  (⟦⟨⟨b.ball, p ∘ b.map⟩, b.isBall_ball, hp.comp b.isPart_map⟩⟧ : Quotient (BallIn.setoid W))

theorem exists_pushHomeo (b : Blob D) :
    ∃ e : b.ball.Homeo (push hp b).ball, (push hp b).map ∘ e = p ∘ b.map := by
  obtain ⟨e, he⟩ : ∃ e : (push hp b).ball.Homeo b.ball, (p ∘ b.map) ∘ e = (push hp b).map :=
    Quotient.mk_out (⟨⟨b.ball, p ∘ b.map⟩, b.isBall_ball, hp.comp b.isPart_map⟩ : BallIn W)
  refine ⟨e.symm, ?_⟩
  rw [← he]
  exact funext fun x => congrArg (p ∘ b.map) (e.apply_symm_apply x)

/-- The homeomorphism of the balls over `W`. -/
def pushHomeo (b : Blob D) : b.ball.Homeo (push hp b).ball := (exists_pushHomeo hp b).choose

theorem map_comp_pushHomeo (b : Blob D) : (push hp b).map ∘ pushHomeo hp b = p ∘ b.map :=
  (exists_pushHomeo hp b).choose_spec

theorem map_push (b : Blob D) : (push hp b).map = p ∘ b.map ∘ (pushHomeo hp b).symm := by
  rw [← comp_assoc, ← map_comp_pushHomeo hp]
  exact funext fun x => congrArg _ ((pushHomeo hp b).apply_symm_apply x).symm

theorem push_eq_iff {b : Blob D} {c : Blob W} :
    push hp b = c ↔ ∃ e : b.ball.Homeo c.ball, c.map ∘ e = p ∘ b.map := by
  constructor
  · rintro rfl
    exact exists_pushHomeo hp b
  · rintro ⟨e, he⟩
    rw [← Quotient.out_eq c]
    exact Quotient.sound ⟨e, he⟩

/-- The blobs of a part of a part. -/
theorem push_push {P : Manifold (k + 1)} {q : P → D} (hq : IsPart q) (b : Blob P) :
    push hp (push hq b) = push (hp.comp hq) b :=
  ((push_eq_iff (hp.comp hq)).2 ⟨(pushHomeo hq b).trans (pushHomeo hp (push hq b)), funext fun x =>
    (congrFun (map_comp_pushHomeo hp (push hq b)) _).trans
      (congrArg p (congrFun (map_comp_pushHomeo hq b) x))⟩).symm

theorem push_le_push_iff {a b : Blob D} : push hp a ≤ push hp b ↔ a ≤ b := by
  have he {X Y : Manifold (k + 1)} (e : X.Homeo Y) : IsPart e :=
    (GluingSequence.homeo e).isPart_proj
  constructor
  · rintro ⟨t, ht, h⟩
    have ht' := (he (pushHomeo hp b).symm).comp (ht.comp (he (pushHomeo hp a)))
    refine ⟨_, ht', (hp.eq_of_comp_eq a.isPart_map (b.isPart_map.comp ht').isPL.continuous ?_).symm⟩
    rw [← map_comp_pushHomeo, ← h, map_push hp b]
    rfl
  · rintro ⟨t, ht, h⟩
    refine ⟨_, (he (pushHomeo hp b)).comp (ht.comp (he (pushHomeo hp a).symm)), ?_⟩
    rw [map_push hp a, ← h, ← comp_assoc, map_comp_pushHomeo]
    rfl

/-- The blobs of a part, as blobs of the manifold. -/
def pushEmb : Blob D ↪o Blob W := OrderEmbedding.ofMapLEIff (push hp) fun _ _ => push_le_push_iff hp

theorem push_injective : Injective (push hp) := (pushEmb hp).injective

theorem push_lt_push_iff {a b : Blob D} : push hp a < push hp b ↔ a < b := (pushEmb hp).lt_iff_lt

/-- A blob that lies outside a part neither lies in a blob of the part nor contains one. -/
theorem not_le_push {a : Blob W} (h : range a.map ⊆ closure (range p)ᶜ) (b : Blob D) :
    ¬a ≤ push hp b ∧ ¬push hp b ≤ a := by
  rw [← not_or]
  refine fun h' => not_subset_closure h'.symm (h.trans (closure_mono (compl_subset_compl.2 ?_)))
  rw [map_push]
  exact range_comp_subset_range _ _

variable {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)

/-- A blob of one summand lies outside the other one. -/
theorem range_map_push_subset (b : Blob Y) :
    range (b.push (IsSum.symm h).isPart).map ⊆ closure (range i)ᶜ := by
  rw [map_push, h.isCompl_range.compl_eq]
  exact (range_comp_subset_range _ _).trans subset_closure

/-- The blobs of two summands, as blobs of their disjoint union. -/
def sumEmb : Blob X ⊕ Blob Y ↪ Blob Z :=
  ⟨Sum.elim (push h.isPart) (push (IsSum.symm h).isPart), (push_injective _).sumElim
    (push_injective _) fun a b hab => (not_le_push h.isPart (range_map_push_subset h b) a).1 hab.ge⟩

end Blob

namespace SystemOfFields

open Blob

theorem map_injective (S : SystemOfFields n) {X Y : Manifold k} (e : X.Homeo Y) :
    Injective (S.map e) := fun x y h =>
  S.restricts_unique (h ▸ S.restricts_map e x) (S.restricts_map e y)

variable {S : SystemOfFields n}

section

variable {D W : Manifold (k + 1)} {p : D → W} {x x' : S.Field D} {w w' : S.Field W}
  (hp : IsPart p) {Q : Finset (Blob D)} {b : Blob D}

theorem restricts_push_iff {f : S.Field b.ball} :
    S.Restricts (push hp b).map w (S.map (pushHomeo hp b) f) ↔ S.Restricts (p ∘ b.map) w f := by
  constructor
  · intro h
    rw [← map_comp_pushHomeo hp]
    exact S.restricts_comp h (S.restricts_map _ f)
  · intro h
    rw [map_push]
    exact S.restricts_comp (f := p ∘ b.map) h (S.restricts_map_symm _ f)

/-- The restriction to a blob of a part. -/
theorem restrict_push (hw : S.Restricts p w x) (hx : S.IsCut Q x) (hb : b ∈ Q) :
    S.restrict (push hp b) w = S.map (pushHomeo hp b) (S.restrict b x) :=
  restrict_eq ((restricts_push_iff hp).2 (S.restricts_comp hw (hx.restricts hb)))

/-- Replacing the field on a blob of a part. -/
theorem replace_push {R : Finset (Blob W)} (hx : S.IsCut Q x) (hb : Minimal (· ∈ Q) b)
    (e : S.Field b.ball) (hR : S.IsCut R w) (hbR : push hp b ∈ R) (h : S.SameOutside p w w')
    (hw : S.Restricts p w x) (hw' : S.Restricts p w' (S.replace b e x)) :
    S.replace (push hp b) (S.map (pushHomeo hp b) e) w = w' := by
  by_cases he : S.bd (S.restrict b x) = S.bd e
  · have := (hx.replace hb e).restricts hb.1
    rw [hx.restrict_replace_self hb he] at this
    refine replace_eq ?_ ((restricts_push_iff hp).2 (S.restricts_comp hw' this))
    rw [map_push]
    exact h.comp hw hw' ((hx.sameOutside_replace hb e).comp_homeo _)
  · rw [hx.replace_of_ne hb.1 he] at hw'
    obtain ⟨P, M, i, j, s, m, m', hij, hi, hm, hm', -, r, hr, hr'⟩ := id h
    rw [← SameOutside.eq ⟨P, M, i, j, s, m, m, hij, hi, hm, hm, rfl, r, hr, hr⟩ h hw hw',
      hR.replace_of_ne hbR]
    rw [restrict_push hp hw hx hb.1, S.bd_map, S.bd_map]
    exact fun h' => he (S.map_injective _ h')

end

section Glue

variable {X W : Manifold (k + 1)} {h : GluingSequence X W} {x x' : S.Field X} {w w' : S.Field W}

/-- Fields that are glued from fields with the same boundary value agree outside the first stage of
the gluing decomposition. -/
theorem Splits.sameOutside (hx : S.Splits h w x) (hx' : S.Splits h w' x') (hb : S.bd x = S.bd x') :
    S.SameOutside h.proj w w' := by
  obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (X := X) isPL_id injective_id
    (by rw [range_id]; exact isClopen_univ)
  obtain ⟨z, hz, hr⟩ := S.exists_sum hj x' (S.sumEquiv hj x).2
  exact ⟨R, X, id, j, h, x, x', hj, rfl, hx, hx', hb, _, S.restricts_right hj x,
    S.restricts_unique (S.restricts_id z) hz ▸ hr⟩

/-- Configurations stay configurations under gluing. -/
theorem IsCut.push {Q : Finset (Blob X)} (hQ : S.IsCut Q x) (hx : S.Splits h w x)
    {R : Finset (Blob W)} (hR : ∀ b ∈ R, ∃ a ∈ Q, a.push h.isPart_proj = b) : S.IsCut R w := by
  obtain ⟨O, j, hj⟩ := Manifold.exists_isSum (X := X) isPL_id injective_id
    (by rw [range_id]; exact isClopen_univ)
  obtain ⟨M, s, m, hm, hQ⟩ := hQ
  obtain ⟨N, a, b, t, -, -, -, hs, -, hS⟩ := exists_refinement s hj h
  obtain ⟨u, hu, -⟩ := hS S hx (S.restricts_id x) hm
  refine ⟨N, t, u, hu, fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hR b hb
  rw [map_push]
  exact hs _ (hasPart_comp_homeo (hQ a ha) _)

end Glue

/-- Configurations of two manifolds form a configuration of the disjoint union. -/
theorem IsCut.sum {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
    {x : S.Field X} {y : S.Field Y} {z : S.Field Z} {Q : Finset (Blob X)} {Q' : Finset (Blob Y)}
    (hQ : S.IsCut Q x) (hQ' : S.IsCut Q' y) (hx : S.Restricts i z x) (hy : S.Restricts j z y)
    {R : Finset (Blob Z)} (hR : ∀ b ∈ R, (∃ a ∈ Q, a.push h.isPart = b) ∨
      ∃ a ∈ Q', a.push (IsSum.symm h).isPart = b) : S.IsCut R z := by
  obtain ⟨M, s, m, hm, hQ⟩ := hQ
  obtain ⟨M', s', m', hm', hQ'⟩ := hQ'
  obtain ⟨N, a, b, t, hab, -, hb, hs, -, hS⟩ := exists_refinement s h (.homeo (.refl _))
  obtain ⟨u, hu, -, hub⟩ := hS S (S.restricts_id z) hx hm
  obtain ⟨N', a', b', t', -, -, -, hs', ht', hS'⟩ := exists_refinement s' (IsSum.symm hab) t
  obtain ⟨u', hu', -⟩ := hS' S hu (hub y hy) hm'
  refine ⟨N', t', u', hu', fun c hc => ?_⟩
  obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := hR c hc
  · rw [map_push]
    exact ht' _ (hs _ (hasPart_comp_homeo (hQ a ha) _))
  · rw [map_push]
    convert hs' _ (hasPart_comp_homeo (hQ' a ha) (pushHomeo (IsSum.symm h).isPart a).symm) using 1
    exact funext fun y => (hb _).symm

end SystemOfFields

end PLBlob

end
