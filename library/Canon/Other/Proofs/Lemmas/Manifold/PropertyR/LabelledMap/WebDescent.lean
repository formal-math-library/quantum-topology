import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.GreatWeb

/-!
# Descent to a great web

A web is a nonempty set of vertices of one sign with fewer exits than there are labels. Call some
sets of vertices failing, and suppose that a failing set with a vertex of sign other than that
of the ends of its exits holds a web such that the sets inside whose exits end in the web fail
again. From the set of all vertices descend to the vertices that a web cuts off from a fixed face,
as long as some of these differ from the web in sign. The last web together with the vertices it
cuts off is great.

## Main definitions

* `Canon.LabelledGraph.IsWeb`: a set of vertices of one sign with fewer exits than labels.

## Main results

* `Canon.LabelledGraph.exists_great_web`
* `Canon.LabelledGraph.exists_scharlemann_cycle_of_failing`
-/

open Relation Set

namespace Canon

namespace LabelledGraph

variable {W : Type*} {n : ℕ} {G : Type*}

/-- A nonempty set of vertices of one sign with fewer exits than there are labels. -/
structure IsWeb (Γ : LabelledGraph W n) (L : Set W) : Prop where
  nonempty : L.Nonempty
  sign_eq : ∀ v ∈ L, ∀ w ∈ L, Γ.sign v = Γ.sign w
  ncard_exits_lt : {d : GraphDart W n | d.1 ∈ L ∧ (Γ.edge d).1 ∉ L}.ncard < n

variable {Γ : LabelledGraph W n} {reg : GraphDart W n → G}

/-- The faces at a vertex are connected across the edges there. -/
private theorem reflTransGen_at [NeZero n] {A : Set (GraphDart W n)} {v : W}
    (hA : ∀ i, (v, i) ∈ A) (i j : ZMod n) :
    ReflTransGen (Γ.Cross reg A) (reg (v, i)) (reg (v, j)) := by
  have step : ∀ k, Γ.Cross reg A (reg (v, k)) (reg (v, k + 1)) := fun k => by
    refine ⟨(v, k + 1), hA _, ?_⟩
    cases hs : Γ.sign v <;> simp [after, before, hs]
  have : ∀ l : ℕ, ReflTransGen (Γ.Cross reg A) (reg (v, i)) (reg (v, i + l)) := fun l => by
    induction l with
    | zero => simpa using ReflTransGen.refl
    | succ l ih => simpa [add_assoc] using ih.tail (step (i + l))
  simpa using this (j - i).val

/-- A path of faces may be run backwards. -/
private theorem reflTransGen_symm {A : Set (GraphDart W n)} {a b : G}
    (h : ReflTransGen (Γ.Cross reg A) a b) : ReflTransGen (Γ.Cross reg A) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨d, hd, h⟩ := hs
    exact .head ⟨d, hd, h.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩)⟩ ih

/-- **Descent to a great web.** Let the set of all vertices fail, and let every failing set with
a vertex of sign other than that of the ends of its exits hold a web such that all its subsets
whose exits end in the web fail. Then some web is great. -/
theorem exists_great_web [Finite W] [NeZero n]
    (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
    (hconn : ∀ c c', ReflTransGen (Γ.Cross reg univ) (reg c) (reg c'))
    (Fails : Set W → Prop) (huniv : Fails univ)
    (hstep : ∀ (N : Set W) (s : Bool), Fails N →
      (∀ d : GraphDart W n, d.1 ∈ N → (Γ.edge d).1 ∉ N → Γ.sign (Γ.edge d).1 = s) →
      (∃ v ∈ N, Γ.sign v ≠ s) → ∃ L, L ⊆ N ∧ Γ.IsWeb L ∧ ∀ M, M ⊆ N → M.Nonempty →
        (∀ d : GraphDart W n, d.1 ∈ M → (Γ.edge d).1 ∉ M → (Γ.edge d).1 ∈ L) → Fails M)
    (hne : ∃ v w, Γ.sign v ≠ Γ.sign w) :
    ∃ L, Γ.IsWeb L ∧ ∀ c c' : GraphDart W n, c.1 ∉ L → c'.1 ∉ L →
      ReflTransGen (Γ.Cross reg {e | e.1 ∉ L ∨ (Γ.edge e).1 ∉ L}) (reg c) (reg c') := by
  obtain ⟨v₀, w₀, hvw⟩ := hne
  let A : Set W → Set (GraphDart W n) := fun L => {e | e.1 ∉ L ∨ (Γ.edge e).1 ∉ L}
  let r₀ := reg (v₀, 0)
  -- a least failing set whose outside can be reached from the fixed face
  obtain ⟨N, hN⟩ := exists_minimal_of_wellFoundedLT (fun N => Fails N ∧
      (∀ v ∉ N, ∃ i, ReflTransGen (Γ.Cross reg {e | e.1 ∉ N ∧ (Γ.edge e).1 ∉ N}) r₀ (reg (v, i))) ∧
      ∃ s, (∀ d : GraphDart W n, d.1 ∈ N → (Γ.edge d).1 ∉ N → Γ.sign (Γ.edge d).1 = s) ∧
        ∃ v ∈ N, Γ.sign v ≠ s)
    ⟨univ, huniv, fun v hv => absurd trivial hv, Γ.sign w₀, fun d _ h => absurd trivial h,
      v₀, trivial, hvw⟩
  obtain ⟨hfail, hreach, s, hexit, hmixed⟩ := hN.prop
  obtain ⟨L, hLN, hL, hnext⟩ := hstep N s hfail hexit hmixed
  obtain ⟨u, hu⟩ := hL.nonempty
  -- the vertices which the web cuts off
  set M : Set W := {v | ∀ i, ¬ ReflTransGen (Γ.Cross reg (A L)) r₀ (reg (v, i))}
  have hMN : M ⊆ N := fun v hv => by
    by_contra h
    obtain ⟨i, hi⟩ := hreach v h
    refine hv i (ReflTransGen.mono (fun _ _ ⟨e, he, hab⟩ =>
      ⟨e, .inl fun hm => he.1 (hLN hm), hab⟩) _ _ hi)
  have hat : ∀ v ∉ L, v ∉ M → ∀ i, ReflTransGen (Γ.Cross reg (A L)) r₀ (reg (v, i)) := by
    intro v hv hvM i
    obtain ⟨j, hj⟩ := not_forall_not.1 hvM
    exact hj.trans (reflTransGen_at (fun k => .inl hv) j i)
  have hout : ∀ e, ReflTransGen (Γ.Cross reg (A L)) r₀ (reg (Γ.after e)) →
      e.1 ∉ M ∧ (Γ.edge e).1 ∉ M := fun e he =>
    ⟨fun h => h _ he, fun h => h _ (by rwa [hreg] at he)⟩
  -- paths among the faces reached cross no edge at these vertices
  have hpath : ∀ r, ReflTransGen (Γ.Cross reg (A L)) r₀ r →
      ReflTransGen (Γ.Cross reg {e | e ∈ A L ∧ e.1 ∉ M ∧ (Γ.edge e).1 ∉ M}) r₀ r := fun r hr => by
    induction hr with
    | refl => exact .refl
    | tail hb hs ih =>
      obtain ⟨e, he, h⟩ := hs
      refine ih.tail ⟨e, ⟨he, ?_⟩, h⟩
      rcases h with ⟨rfl, -⟩ | ⟨h₁, rfl⟩
      · exact hout e hb
      · exact hout e (hb.tail ⟨e, he, .inr ⟨h₁, rfl⟩⟩)
  have hedge : ∀ d : GraphDart W n, d.1 ∈ M → (Γ.edge d).1 ∉ M → (Γ.edge d).1 ∈ L := by
    intro d hd hd'
    by_contra h
    have := hat _ h hd' (Γ.before (Γ.edge d)).2
    exact hd (Γ.after d).2 ((congrArg _ (hreg d)).mpr this)
  by_cases hsame : ∀ v ∈ M, Γ.sign v = Γ.sign u
  · -- the web and the vertices it cuts off
    refine ⟨L ∪ M, ⟨hL.nonempty.mono subset_union_left, fun v hv w hw => ?_, ?_⟩,
      fun c c' hc hc' => ?_⟩
    · have : ∀ v ∈ L ∪ M, Γ.sign v = Γ.sign u := fun v hv =>
        hv.elim (fun h => hL.sign_eq v h u hu) (hsame v)
      rw [this v hv, this w hw]
    · refine lt_of_le_of_lt (ncard_le_ncard ?_) hL.ncard_exits_lt
      rintro d ⟨hd | hd, hd'⟩
      · exact ⟨hd, fun h => hd' (.inl h)⟩
      · exact absurd (.inl (hedge d hd fun h => hd' (.inr h))) hd'
    · have key : ∀ c : GraphDart W n, c.1 ∉ L ∪ M →
          ReflTransGen (Γ.Cross reg (A (L ∪ M))) r₀ (reg c) := fun c hc =>
        ReflTransGen.mono (fun _ _ ⟨e, ⟨he, h₁, h₂⟩, hab⟩ =>
            ⟨e, he.elim (fun he => .inl fun hm => hm.elim he h₁)
              (fun he => .inr fun hm => hm.elim he h₂), hab⟩) _ _
          (hpath _ (hat c.1 (fun h => hc (.inl h)) (fun h => hc (.inr h)) c.2))
      exact (reflTransGen_symm (key c hc)).trans (key c' hc')
  · -- otherwise the descent goes on
    exfalso
    push Not at hsame
    obtain ⟨v, hv, hvu⟩ := hsame
    have hMeq : N ⊆ M := hN.le_of_le ⟨hnext M hMN ⟨v, hv⟩ hedge, fun w hw => ?_, Γ.sign u,
      fun d hd hd' => hL.sign_eq _ (hedge d hd hd') _ hu, v, hv, hvu⟩ hMN
    · -- some face at the web is reached
      have key : ∀ r, ReflTransGen (Γ.Cross reg univ) r₀ r →
          ReflTransGen (Γ.Cross reg (A L)) r₀ r := fun r hr => by
        induction hr with
        | refl => exact .refl
        | tail _ hs ih =>
          obtain ⟨e, -, h⟩ := hs
          by_cases he : e ∈ A L
          · exact ih.tail ⟨e, he, h⟩
          · exfalso
            simp only [A, mem_ofPred_eq, not_or, not_not] at he
            rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact (hout e ih).1 (hMeq (hLN he.1))
            · exact hMeq (hLN he.1) _ ih
      exact hv 0 (key _ (hconn _ _))
    · obtain ⟨i, hi⟩ := not_forall_not.1 hw
      exact ⟨i, ReflTransGen.mono (fun _ _ ⟨e, ⟨_, he⟩, hab⟩ => ⟨e, he, hab⟩) _ _ (hpath _ hi)⟩

/-- Failing sets with the webs of the descent give a Scharlemann cycle. -/
theorem exists_scharlemann_cycle_of_failing [Finite W] [Finite G] [NeZero n]
    (hsep : Γ.CyclesSeparate reg) (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
    (hconn : ∀ c c', ReflTransGen (Γ.Cross reg univ) (reg c) (reg c'))
    (Fails : Set W → Prop) (huniv : Fails univ)
    (hstep : ∀ (N : Set W) (s : Bool), Fails N →
      (∀ d : GraphDart W n, d.1 ∈ N → (Γ.edge d).1 ∉ N → Γ.sign (Γ.edge d).1 = s) →
      (∃ v ∈ N, Γ.sign v ≠ s) → ∃ L, L ⊆ N ∧ Γ.IsWeb L ∧ ∀ M, M ⊆ N → M.Nonempty →
        (∀ d : GraphDart W n, d.1 ∈ M → (Γ.edge d).1 ∉ M → (Γ.edge d).1 ∈ L) → Fails M)
    (hne : ∃ v w, Γ.sign v ≠ Γ.sign w) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → W) (i : ZMod n), Function.Injective v ∧
      (∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i) := by
  obtain ⟨L, hL, hgreat⟩ := exists_great_web hreg hconn Fails huniv hstep hne
  obtain ⟨p, hp, v, i, hv, -, h₁, h₂⟩ := exists_scharlemann_cycle hsep hreg hconn hL.nonempty
    hL.sign_eq hL.ncard_exits_lt hgreat
  exact ⟨p, hp, v, i, hv, h₁, h₂⟩

end LabelledGraph

end Canon
