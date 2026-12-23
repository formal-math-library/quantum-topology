/-
Spanning forests of a flag surface and of its dual.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseFlags
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finite.Sum
import Mathlib.Data.ZMod.Basic

/-!
# Forests of a flag surface

The faces of a cellular surface form a graph across the interior edges; a forest of shortest paths
to one face in each component takes each other face to its parent edge.  The edges off this forest
still join all vertices of a component: otherwise a deepest face at a crossing edge would have an
odd number of crossings.  So a second forest takes all vertices but one in each component to their
parent edges, and at most the Euler defect and two for each component are left.

## Main definitions and results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.componentOf`: the component of a flag.
* `LowDimensionalTopology.Tower.Bundle.FlagSurface.exists_forests`: the two forests.
-/

namespace LowDimensionalTopology.Tower.Bundle

open Function

/-- The points moved by an involution in a set it keeps are even in number. -/
theorem even_card_of_involution {Φ : Type*} (S : Finset Φ) (s : Φ → Φ) (hs : Involutive s)
    (hne : ∀ a, s a ≠ a) (hmem : ∀ a ∈ S, s a ∈ S) : Even S.card := by
  have h : ∑ _a ∈ S, (1 : ZMod 2) = 0 := Finset.sum_involution (fun a _ => s a)
    (fun _ _ => by decide) (fun a _ _ => hne a) hmem fun a _ => hs a
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

/-- Forests of shortest paths: each point but one of a class has a parent edge to a point of
smaller rank, and no edge is the parent of two points. -/
theorem exists_rankedForest {Φ V E : Type*} (vert : Φ → V) (edge : Φ → E) (s : Φ → Φ)
    (allowed : Φ → Prop) (hs : Involutive s) (hallow : ∀ φ, allowed φ → allowed (s φ))
    (hends : ∀ φ ψ, edge φ = edge ψ → vert ψ = vert φ ∨ vert ψ = vert (s φ)) :
    ∃ (rank : V → ℕ) (par : V → Option E),
      (∀ v e, par v = some e →
        ∃ φ, allowed φ ∧ vert φ = v ∧ edge φ = e ∧ rank (vert (s φ)) < rank v) ∧
      (∀ v w e, par v = some e → par w = some e → v = w) ∧
      ∀ v w, par v = none → par w = none →
        Relation.EqvGen (fun a b => ∃ φ, allowed φ ∧ vert φ = a ∧ vert (s φ) = b) v w → v = w := by
  classical
  let R : V → V → Prop := fun a b => ∃ φ, allowed φ ∧ vert φ = a ∧ vert (s φ) = b
  let G : SimpleGraph V := SimpleGraph.fromRel R
  let root : V → V := fun v => (G.connectedComponentMk v).out
  have hroot : ∀ v, G.Reachable v (root v) := fun v =>
    (SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).out_eq).symm
  let rank : V → ℕ := fun v => G.dist v (root v)
  have hpar : ∀ v, v ≠ root v →
      ∃ φ, allowed φ ∧ vert φ = v ∧ rank (vert (s φ)) < rank v := fun v hv => by
    obtain ⟨p, hp⟩ := (hroot v).exists_walk_length_eq_dist
    obtain ⟨w, hadj, q, rfl⟩ := p.exists_eq_cons_of_ne hv
    have hlt : rank w < rank v := by
      have hw : root w = root v :=
        congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable)
      have hq := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      show G.dist w (root w) < G.dist v (root v)
      rw [hw]
      omega
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj R v w).1 hadj
    · obtain ⟨φ, ha, hφ, rfl⟩ := h
      exact ⟨φ, ha, hφ, hlt⟩
    · obtain ⟨φ, ha, rfl, hφ⟩ := h
      exact ⟨s φ, hallow φ ha, hφ, by rwa [hs]⟩
  choose f hf using hpar
  let par : V → Option E := fun v => if h : v = root v then none else some (edge (f v h))
  have hsome : ∀ v e, par v = some e →
      ∃ φ, allowed φ ∧ vert φ = v ∧ edge φ = e ∧ rank (vert (s φ)) < rank v := fun v e he => by
    by_cases h : v = root v
    · simp [par, dif_pos h] at he
    · simp only [par, dif_neg h, Option.some.injEq] at he
      exact ⟨f v h, (hf v h).1, (hf v h).2.1, he, (hf v h).2.2⟩
  refine ⟨rank, par, hsome, fun v w e hv hw => ?_, fun v w hv hw h => ?_⟩
  · obtain ⟨φ, -, rfl, rfl, hlt⟩ := hsome v e hv
    obtain ⟨ψ, -, rfl, he, hlt'⟩ := hsome w _ hw
    rcases hends φ ψ he.symm with h | h
    · exact h.symm
    · rcases hends ψ φ he with h' | h'
      · exact h'
      · rw [← h] at hlt
        rw [← h'] at hlt'
        omega
  · have hreach : G.Reachable v w := by
      clear hv hw
      induction h with
      | rel a b h =>
        by_cases hab : a = b
        · subst hab; rfl
        · exact ((SimpleGraph.fromRel_adj R a b).2 ⟨hab, .inl h⟩).reachable
      | refl a => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hv' : v = root v := by by_contra h'; simp [par, dif_neg h'] at hv
    have hw' : w = root w := by by_contra h'; simp [par, dif_neg h'] at hw
    rw [hv', hw']
    exact congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hreach)

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ)

/-- The component of a flag. -/
def componentOf (φ : Φ) : B.Component :=
  Quotient.mk _ φ

variable {B} in
/-- Flags with a cell in common are in one component. -/
theorem componentOf_eq {k : Fin 3} {φ ψ : Φ} (h : B.cellOf k φ = B.cellOf k ψ) :
    B.componentOf φ = B.componentOf ψ :=
  Quotient.sound ((B.cellOf_eq_iff.1 h).mono fun _ _ e =>
    e.imp And.right fun e => e.imp And.right And.right)

theorem sf_sv (φ : Φ) : B.sf (B.sv φ) = B.sv (B.sf φ) :=
  (B.sv_sf φ).symm

theorem cellOf_sv {k : Fin 3} (hk : k ≠ 0) (φ : Φ) : B.cellOf k (B.sv φ) = B.cellOf k φ :=
  (B.cellOf_eq_iff.2 (.rel _ _ (.inl ⟨hk, rfl⟩))).symm

theorem cellOf_se {k : Fin 3} (hk : k ≠ 1) (φ : Φ) : B.cellOf k (B.se φ) = B.cellOf k φ :=
  (B.cellOf_eq_iff.2 (.rel _ _ (.inr (.inl ⟨hk, rfl⟩)))).symm

theorem cellOf_sf {k : Fin 3} (hk : k ≠ 2) (φ : Φ) : B.cellOf k (B.sf φ) = B.cellOf k φ :=
  (B.cellOf_eq_iff.2 (.rel _ _ (.inr (.inr ⟨hk, rfl⟩)))).symm

/-- An edge has at most four flags. -/
theorem flag_of_cellOf_one {φ ψ : Φ} (h : B.cellOf 1 φ = B.cellOf 1 ψ) :
    ψ = φ ∨ ψ = B.sv φ ∨ ψ = B.sf φ ∨ ψ = B.sv (B.sf φ) := by
  let P : Φ → Φ → Prop := fun a b => b = a ∨ b = B.sv a ∨ b = B.sf a ∨ b = B.sv (B.sf a)
  have hsymm : ∀ {a b}, P a b → P b a := fun {a b} h => by
    rcases h with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl (B.sv_sv a).symm)
    · exact .inr (.inr (.inl (B.sf_sf a).symm))
    · exact .inr (.inr (.inr (by rw [← B.sv_sf, B.sf_sf, B.sv_sv])))
  have htrans : ∀ {a b c}, P a b → P b c → P a c := fun {a b c} h h' => by
    rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;>
      simp [P, B.sf_sv, B.sv_sv, B.sf_sf]
  suffices ∀ {a b}, B.SameCell 1 a b → P a b from this (B.cellOf_eq_iff.1 h)
  intro a b h
  induction h with
  | rel a b h =>
    rcases h with ⟨-, rfl⟩ | ⟨hk, -⟩ | ⟨-, rfl⟩
    · exact .inr (.inl rfl)
    · exact absurd rfl hk
    · exact .inr (.inr (.inl rfl))
  | refl a => exact .inl rfl
  | symm _ _ _ ih => exact hsymm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact htrans ih₁ ih₂

/-- One flag of an edge is off the boundary exactly when all are. -/
theorem sf_ne_of_cellOf_one {φ ψ : Φ} (h : B.cellOf 1 φ = B.cellOf 1 ψ) (hφ : B.sf φ ≠ φ) :
    B.sf ψ ≠ ψ := by
  have hv : ∀ a, B.sf a ≠ a → B.sf (B.sv a) ≠ B.sv a := fun a ha h' =>
    ha ((Involutive.injective B.sv_sv) ((B.sv_sf a).trans h'))
  rcases B.flag_of_cellOf_one h with rfl | rfl | rfl | rfl
  · exact hφ
  · exact hv φ hφ
  · rw [B.sf_sf]; exact hφ.symm
  · exact hv _ (by rw [B.sf_sf]; exact hφ.symm)

/-- What the steps keep is kept in a component. -/
theorem of_componentOf_eq {X : Type*} {g : Φ → X} {r : X → X → Prop}
    (hsv : ∀ a, Relation.EqvGen r (g a) (g (B.sv a)))
    (hse : ∀ a, Relation.EqvGen r (g a) (g (B.se a)))
    (hsf : ∀ a, Relation.EqvGen r (g a) (g (B.sf a))) {φ ψ : Φ}
    (h : B.componentOf φ = B.componentOf ψ) : Relation.EqvGen r (g φ) (g ψ) := by
  have h' : Relation.EqvGen (fun a b : Φ => b = B.sv a ∨ b = B.se a ∨ b = B.sf a) φ ψ :=
    Quotient.exact h
  clear h
  induction h' with
  | rel a b h => rcases h with rfl | rfl | rfl; exacts [hsv a, hse a, hsf a]
  | refl a => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

variable [Finite Φ]

/-- The cells without parents are no more than the components. -/
theorem card_le_ncard_add_card_component {k : Fin 3} {par : B.Cell k → Option (B.Cell 1)}
    (hinj : ∀ a b e, par a = some e → par b = some e → a = b)
    (huniq : ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par (B.cellOf k φ) = none →
      par (B.cellOf k ψ) = none → B.cellOf k φ = B.cellOf k ψ) :
    Nat.card (B.Cell k) ≤ {e | ∃ a, par a = some e}.ncard + Nat.card B.Component := by
  choose rep hrep using B.cellOf_surjective k
  let code : B.Cell k → ↥{e | ∃ a, par a = some e} ⊕ B.Component := fun a =>
    if h : (par a).isSome then .inl ⟨(par a).get h, a, (Option.some_get h).symm⟩
    else .inr (B.componentOf (rep a))
  have hcode : ∀ a, (∃ (e : B.Cell 1) (he : ∃ b, par b = some e),
      par a = some e ∧ code a = .inl ⟨e, he⟩) ∨
      par a = none ∧ code a = .inr (B.componentOf (rep a)) := fun a => by
    by_cases h : (par a).isSome
    · exact .inl ⟨_, ⟨a, (Option.some_get h).symm⟩, (Option.some_get h).symm, dif_pos h⟩
    · exact .inr ⟨by simpa using h, dif_neg h⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_sum]
  refine Nat.card_le_card_of_injective code fun a b h => ?_
  rcases hcode a with ⟨e, _, hae, ha⟩ | ⟨hae, ha⟩ <;>
    rcases hcode b with ⟨e', _, hbe, hb⟩ | ⟨hbe, hb⟩ <;> rw [ha, hb] at h
  · simp only [Sum.inl.injEq, Subtype.mk.injEq] at h
    exact hinj a b e hae (h ▸ hbe)
  · simp at h
  · simp at h
  · rw [← hrep a, ← hrep b]
    exact huniq _ _ (Sum.inr_injective h) (by rwa [hrep]) (by rwa [hrep])

/-- **The forests.**  `T` consists of the parent edges of faces and lies inside, `F` of those of
vertices; parents have smaller rank, no edge is the parent of two cells, a component has at most
one face and one vertex without parent, and the other edges are few. -/
theorem exists_forests :
    ∃ (T F : Set (B.Cell 1)) (rank₂ : B.Cell 2 → ℕ) (rank₀ : B.Cell 0 → ℕ)
      (par₂ : B.Cell 2 → Option (B.Cell 1)) (par₀ : B.Cell 0 → Option (B.Cell 1)),
      Disjoint T F ∧ (∀ φ, B.cellOf 1 φ ∈ T → B.sf φ ≠ φ) ∧
      (∀ e, e ∈ T ↔ ∃ f, par₂ f = some e) ∧ (∀ e, e ∈ F ↔ ∃ v, par₀ v = some e) ∧
      (∀ f e, par₂ f = some e → ∃ φ, B.cellOf 2 φ = f ∧ B.cellOf 1 φ = e ∧
        rank₂ (B.cellOf 2 (B.sf φ)) < rank₂ f) ∧
      (∀ v e, par₀ v = some e → ∃ φ, B.cellOf 0 φ = v ∧ B.cellOf 1 φ = e ∧
        rank₀ (B.cellOf 0 (B.sv φ)) < rank₀ v) ∧
      (∀ f f' e, par₂ f = some e → par₂ f' = some e → f = f') ∧
      (∀ v v' e, par₀ v = some e → par₀ v' = some e → v = v') ∧
      (∀ φ ψ, B.componentOf φ = B.componentOf ψ → par₂ (B.cellOf 2 φ) = none →
        par₂ (B.cellOf 2 ψ) = none → B.cellOf 2 φ = B.cellOf 2 ψ) ∧
      (∀ φ ψ, B.componentOf φ = B.componentOf ψ → par₀ (B.cellOf 0 φ) = none →
        par₀ (B.cellOf 0 ψ) = none → B.cellOf 0 φ = B.cellOf 0 ψ) ∧
      (((T ∪ F)ᶜ.ncard : ℤ) ≤ B.eulerDefect + 2 * Nat.card B.Component) := by
  classical
  -- the forest of the faces
  obtain ⟨rank₂, par₂, hpar₂, hinj₂, hroot₂⟩ := exists_rankedForest (B.cellOf 2) (B.cellOf 1) B.sf
    (fun φ => B.sf φ ≠ φ) B.sf_sf (fun φ h => by rw [B.sf_sf]; exact h.symm) fun φ ψ h => by
      rcases B.flag_of_cellOf_one h with rfl | rfl | rfl | rfl <;>
        simp [B.cellOf_sv (k := 2) (by decide)]
  let T : Set (B.Cell 1) := {e | ∃ f, par₂ f = some e}
  have hroots₂ : ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par₂ (B.cellOf 2 φ) = none →
      par₂ (B.cellOf 2 ψ) = none → B.cellOf 2 φ = B.cellOf 2 ψ := fun φ ψ h h₁ h₂ =>
    hroot₂ _ _ h₁ h₂ (B.of_componentOf_eq (fun a => by rw [B.cellOf_sv (by decide)]; exact .refl _)
      (fun a => by rw [B.cellOf_se (by decide)]; exact .refl _) (fun a => by
        by_cases ha : B.sf a = a
        · rw [ha]; exact .refl _
        · exact .rel _ _ ⟨a, ha, rfl, rfl⟩) h)
  -- the forest of the vertices off it
  obtain ⟨rank₀, par₀, hpar₀, hinj₀, hroot₀⟩ := exists_rankedForest (B.cellOf 0) (B.cellOf 1) B.sv
    (fun φ => B.cellOf 1 φ ∉ T) B.sv_sv (fun φ h => by rwa [B.cellOf_sv (by decide)])
    fun φ ψ h => by
      rcases B.flag_of_cellOf_one h with rfl | rfl | rfl | rfl <;>
        simp [← B.sf_sv, B.cellOf_sf (k := 0) (by decide)]
  let R : B.Cell 0 → B.Cell 0 → Prop := fun a b =>
    ∃ φ, B.cellOf 1 φ ∉ T ∧ B.cellOf 0 φ = a ∧ B.cellOf 0 (B.sv φ) = b
  -- the edges off `T` join the vertices of a component
  have hclass : ∀ φ, Relation.EqvGen R (B.cellOf 0 φ) (B.cellOf 0 (B.sv φ)) := fun φ₀ => by
    by_contra hφ₀
    have := Fintype.ofFinite Φ
    let inA : Φ → Prop := fun φ => Relation.EqvGen R (B.cellOf 0 φ₀) (B.cellOf 0 φ)
    let cross : Φ → Prop := fun φ => inA φ ∧ ¬ inA (B.sv φ)
    have hT : ∀ φ, cross φ → B.cellOf 1 φ ∈ T := fun φ ⟨h₁, h₂⟩ => by
      by_contra h
      exact h₂ (h₁.trans _ _ _ (.rel _ _ ⟨φ, h, rfl, rfl⟩))
    let Q : Finset Φ := Finset.univ.filter fun φ =>
      cross φ ∧ par₂ (B.cellOf 2 φ) = some (B.cellOf 1 φ)
    have hcross_sf : ∀ {φ}, cross φ → cross (B.sf φ) := fun {φ} h => by
      simpa only [cross, inA, B.sv_sf, B.cellOf_sf (k := 0) (by decide)] using h
    -- a crossing at the parent edge of a face, on the side of the face
    have hQ : ∀ φ, cross φ → ∃ ψ ∈ Q, B.cellOf 1 ψ = B.cellOf 1 φ := fun φ hφ => by
      obtain ⟨f, hf⟩ := hT φ hφ
      obtain ⟨χ, -, rfl, he, -⟩ := hpar₂ _ _ hf
      rcases B.flag_of_cellOf_one he with rfl | rfl | rfl | rfl
      · exact ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ, hf⟩, rfl⟩
      · refine ⟨B.sv χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ, ?_⟩, rfl⟩
        rwa [B.cellOf_sv (by decide)]
      · refine ⟨χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, he⟩
        · have := hcross_sf hφ
          rwa [B.sf_sf] at this
        · rwa [he]
      · refine ⟨B.sv χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have := hcross_sf hφ
          rwa [← B.sv_sf, B.sf_sf] at this
        · rwa [B.cellOf_sv (by decide), B.cellOf_sv (by decide), he]
        · rw [B.cellOf_sv (by decide), he]
    have hne : Q.Nonempty := (hQ φ₀ ⟨.refl _, hφ₀⟩).imp fun _ h => h.1
    obtain ⟨ψ₀, hψ₀, hmax⟩ := Q.exists_max_image (fun φ => rank₂ (B.cellOf 2 φ)) hne
    obtain ⟨-, hc₀, hp₀⟩ := Finset.mem_filter.1 hψ₀
    obtain ⟨χ, hint, hχf, hχe, hlt⟩ := hpar₂ _ _ hp₀
    -- on that face only the one flag crosses
    have honly : ∀ φ, B.cellOf 2 φ = B.cellOf 2 ψ₀ → cross φ → φ = ψ₀ := fun φ hf hc => by
      obtain ⟨ψ, hψ, he⟩ := hQ φ hc
      obtain ⟨-, -, hp⟩ := Finset.mem_filter.1 hψ
      have hface : B.cellOf 2 ψ = B.cellOf 2 ψ₀ := by
        by_contra hne'
        obtain ⟨η, -, hηf, hηe, hηlt⟩ := hpar₂ _ _ hp
        rcases B.flag_of_cellOf_one (hηe.trans he) with rfl | rfl | rfl | rfl
        · exact hne' (hηf.symm.trans hf)
        · exact hne' (hηf.symm.trans ((B.cellOf_sv (by decide) η).symm.trans hf))
        · rw [hf] at hηlt
          exact absurd (hmax ψ hψ) (not_le.2 hηlt)
        · rw [B.cellOf_sv (by decide)] at hf
          rw [hf] at hηlt
          exact absurd (hmax ψ hψ) (not_le.2 hηlt)
      have he₀ : B.cellOf 1 φ = B.cellOf 1 ψ₀ := he.symm.trans (Option.some_inj.1
        (hp.symm.trans ((congrArg par₂ hface).trans hp₀)))
      have hoff : B.cellOf 2 (B.sf χ) ≠ B.cellOf 2 ψ₀ := fun h => by rw [h] at hlt; omega
      have hof : ∀ {a}, B.cellOf 1 a = B.cellOf 1 ψ₀ → B.cellOf 2 a = B.cellOf 2 ψ₀ →
          a = χ ∨ a = B.sv χ := fun {a} h1 h2 => by
        rcases B.flag_of_cellOf_one (hχe.trans h1.symm) with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd h2 hoff
        · rw [B.cellOf_sv (by decide)] at h2
          exact absurd h2 hoff
      rcases hof he₀ hf with rfl | rfl <;> rcases hof rfl rfl with h | h <;> rw [h] at hc₀ ⊢
      · exact absurd hc.1 (by have := hc₀.2; rwa [B.sv_sv] at this)
      · exact absurd hc₀.1 (by have := hc.2; rwa [B.sv_sv] at this)
    let S : Finset Φ := Finset.univ.filter fun φ => B.cellOf 2 φ = B.cellOf 2 ψ₀ ∧ inA φ
    have hS : Even S.card := even_card_of_involution S B.se B.se_se B.se_ne fun a ha => by
      simpa only [S, inA, Finset.mem_filter, Finset.mem_univ, true_and,
        B.cellOf_se (k := 0) (by decide), B.cellOf_se (k := 2) (by decide)] using ha
    have hkeep : Even (S.filter fun φ => inA (B.sv φ)).card :=
      even_card_of_involution _ B.sv B.sv_sv B.sv_ne fun a ha => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨⟨(B.cellOf_sv (by decide) a).trans ha.1.1, ha.2⟩, by rw [B.sv_sv]; exact ha.1.2⟩
    have hone : (S.filter fun φ => ¬ inA (B.sv φ)) = {ψ₀} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun φ hφ => ?_⟩
      · simp [S, hc₀.1, hc₀.2]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        exact honly φ hφ.1.1 ⟨hφ.1.2, hφ.2⟩
    have hsum := S.card_filter_add_card_filter_not (fun φ => inA (B.sv φ))
    rw [hone, Finset.card_singleton] at hsum
    obtain ⟨a, ha⟩ := hS
    obtain ⟨b, hb⟩ := hkeep
    omega
  have hroots₀ : ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par₀ (B.cellOf 0 φ) = none →
      par₀ (B.cellOf 0 ψ) = none → B.cellOf 0 φ = B.cellOf 0 ψ := fun φ ψ h h₁ h₂ =>
    hroot₀ _ _ h₁ h₂ (B.of_componentOf_eq hclass
      (fun a => by rw [B.cellOf_se (by decide)]; exact .refl _)
      (fun a => by rw [B.cellOf_sf (by decide)]; exact .refl _) h)
  let F : Set (B.Cell 1) := {e | ∃ v, par₀ v = some e}
  have hTF : Disjoint T F := Set.disjoint_left.2 fun e he ⟨v, hv⟩ => by
    obtain ⟨φ, hφ, -, rfl, -⟩ := hpar₀ v e hv
    exact hφ he
  refine ⟨T, F, rank₂, rank₀, par₂, par₀, hTF, fun φ ⟨f, hf⟩ => ?_, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun f e h => (hpar₂ f e h).imp fun _ h => h.2,
    fun v e h => (hpar₀ v e h).imp fun _ h => h.2, hinj₂, hinj₀, hroots₂, hroots₀, ?_⟩
  · obtain ⟨χ, hχ, -, he, -⟩ := hpar₂ _ _ hf
    exact B.sf_ne_of_cellOf_one he hχ
  · have h2 := B.card_le_ncard_add_card_component hinj₂ hroots₂
    have h0 := B.card_le_ncard_add_card_component hinj₀ hroots₀
    have hu := Set.ncard_add_ncard_compl (T ∪ F)
    rw [Set.ncard_union_eq hTF] at hu
    change _ ≤ T.ncard + _ at h2
    change _ ≤ F.ncard + _ at h0
    unfold eulerDefect
    omega

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
