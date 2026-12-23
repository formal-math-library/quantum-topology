/-
Bases of the homology of cables that are indexed by sets of parallels.
-/
import Canon.StatementNotions.StrandPermutation
import Canon.StatementNotions.PairInsertion
import Canon.Lemmas.Lasagna.PairStrands
import Canon.Models.StatementNotions.Shapes.Compose

/-!
# Bases indexed by sets of parallels

When the classes of dotted discs, one for each set of parallels, are a basis of the homology of
every cable of a knot, then so are the classes of undotted discs, scaled so that permutations of the
parallels permute them and a pair of parallels is inserted without a factor.

* `StatementNotions.exists_dotBasis`: from given dotted parallels to given undotted ones.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

namespace StatementNotions

universe v w

section Action

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The last exchange swaps the two new parallels. -/
theorem sigmaCongrRight_lastExchange (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    Equiv.sigmaCongrRight (lastExchange c i) =
      Equiv.swap (Strand.newPos c i) (Strand.newNeg c i) := by
  refine Equiv.ext fun ⟨j, a⟩ => ?_
  rcases eq_or_ne j i with rfl | hj
  · have h : lastExchange c j j = Equiv.swap _ _ := Pi.mulSingle_eq_same _ _
    exact (congrArg (fun e : Equiv.Perm _ => (⟨j, e a⟩ : Strand (addPair c j))) h).trans
      (sigma_mk_injective.swap_apply _ _ _).symm
  · have h : lastExchange c i j = 1 := Pi.mulSingle_eq_of_ne hj _
    exact (congrArg (fun e : Equiv.Perm _ => (⟨j, e a⟩ : Strand (addPair c i))) h).trans
      (Equiv.swap_apply_of_ne_of_ne (fun h => hj (congrArg Sigma.fst h))
        fun h => hj (congrArg Sigma.fst h)).symm

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {T : Knot.Tube L}

/-- If the braids and the exchanges of the last two parallels permute a family of classes that is
indexed by sets of parallels, then so do all permutations of the parallels. -/
theorem IsStrandPermutation.InTheory.lmap_eq
    {w : ∀ c : (Fin m → ℕ) × (Fin m → ℕ), Finset (Strand c) → ⨁ d, A.space (cable T c) d}
    (hb : ∀ c (b : CableBraid c) E, E.IsBraid T b → ∀ s,
      A.totalMap E (w c s) = w c (s.map b.perm.onStrands.toEmbedding))
    (he : ∀ c i E, IsCapCup T (k := c) i E → ∀ s, A.totalMap E (w (addPair c i) s) =
      w (addPair c i) s -
        w (addPair c i) (s.map (Equiv.swap (Strand.newPos c i) (Strand.newNeg c i)).toEmbedding))
    {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T c) d)}
    (hf : IsStrandPermutation.InTheory A T σ f) (s : Finset (Strand c)) :
    DirectSum.lmap f (w c s) = w c (s.map (Equiv.sigmaCongrRight σ).toEmbedding) := by
  have hact : ∀ {c} {E : Diagram (fun _ : Unit => cable T c) (cable T c)} {f},
      ActsBy A E f → DirectSum.lmap f = A.totalMap E := fun {c E f} h =>
    DirectSum.linearMap_ext R fun d => LinearMap.ext fun v =>
      (DirectSum.lmap_lof f d v).trans ((A.totalMap_of E d v).trans (h d v)).symm
  refine hf (fun c =>
    { carrier := {q | ∀ s, DirectSum.lmap q.2 (w c s) =
        w c (s.map (Equiv.sigmaCongrRight q.1).toEmbedding)}
      mul_mem' := fun {p q} hp hq s => ?_ }) (fun c b E f hE hf s => ?_)
    (fun c i E f hE hf s => ?_) s
  · have h : DirectSum.lmap (p * q).2 = DirectSum.lmap p.2 ∘ₗ DirectSum.lmap q.2 :=
      DirectSum.lmap_comp _ _
    rw [h, LinearMap.comp_apply, hq s, hp, Finset.map_map]
    rfl
  · exact (congrArg (· (w c s)) (hact hf)).trans (hb c b E hE s)
  · have h : DirectSum.lmap (1 - f) = LinearMap.id - DirectSum.lmap f :=
      DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => by
        simp
    show DirectSum.lmap (1 - f) _ = _
    rw [h, LinearMap.sub_apply, hact hf, he c i E hE, LinearMap.id_apply, sub_sub_cancel,
      sigmaCongrRight_lastExchange]

end Action

variable {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- Factors for the cables with one more pair of parallels each are quotients of one family. -/
theorem exists_scale {H : Type*} [CommMonoid H] (μ : (Fin 1 → ℕ) × (Fin 1 → ℕ) → Hˣ) :
    ∃ τ : (Fin 1 → ℕ) × (Fin 1 → ℕ) → Hˣ, ∀ c, τ (addPair c 0) = τ c * μ c := by
  refine ⟨fun c => ∏ t ∈ Finset.range (min (c.1 0) (c.2 0)),
    μ (fun _ => c.1 0 - 1 - t, fun _ => c.2 0 - 1 - t), fun c => ?_⟩
  have h : ∀ c : (Fin 1 → ℕ) × (Fin 1 → ℕ), (fun _ => c.1 0, fun _ => c.2 0) = c := fun c =>
    Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
      (funext fun i => by rw [Fin.fin_one_eq_zero i])
  simp only [addPair, Pi.add_apply, Pi.single_eq_same, Nat.add_min_add_right]
  rw [Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun t _ => congrArg μ (Prod.ext (funext fun _ => ?_)
      (funext fun _ => ?_)) <;> simp <;> omega
  · exact congrArg μ (h c)

/-- What is not an old parallel without a dot is a new one or an old one with a dot. -/
theorem compl_map_old (u : Finset (Strand c)) :
    (u.map ⟨Strand.old 0, Strand.old_injective⟩)ᶜ = insert (Strand.newPos c 0)
      (insert (Strand.newNeg c 0) (uᶜ.map ⟨Strand.old 0, Strand.old_injective⟩)) := by
  ext a
  rcases Strand.old_or_new c 0 a with ⟨b, rfl⟩ | rfl | rfl
  · simp [Strand.old_ne_born]
  · simp [Strand.old_ne_born]
  · simp [Strand.old_ne_born]

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}

attribute [local instance] optionOrder

/-- From the classes with given dotted parallels to those with given undotted ones, scaled so that
the dotted annulus has no factor. -/
theorem exists_dotBasis
    (w : ∀ c : (Fin 1 → ℕ) × (Fin 1 → ℕ), Finset (Strand c) → ⨁ d, A.space (cable T c) d)
    (hi : ∀ c, LinearIndependent k (w c)) (hs : ∀ c, ⊤ ≤ Submodule.span k (Set.range (w c)))
    (hd : ∀ c s, ∃ v, w c s = DirectSum.of (fun d => A.space (cable T c) d)
      (0, 2 * s.card - (Fintype.card (Strand c) : ℤ)) v)
    (hb : ∀ c (b : CableBraid c) E, E.IsBraid T b → ∀ s,
      A.totalMap E (w c s) = w c (s.map b.perm.onStrands.toEmbedding))
    (he : ∀ c i E, IsCapCup T (k := c) i E → ∀ s, A.totalMap E (w (addPair c i) s) =
      w (addPair c i) s -
        w (addPair c i) (s.map (Equiv.swap (Strand.newPos c i) (Strand.newNeg c i)).toEmbedding))
    (ha : ∀ c, ∃ μ : kˣ, ∀ E x, A.IsDot x ∧ Diagram.IsDottedAnnulus T (k := c) 0 E →
      ∀ s d v, w c s = DirectSum.of (fun d => A.space (cable T c) d) d v →
        DirectSum.of (fun p => A.space (cable T (addPair c 0)) p)
          (E.surface.degree 2 fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
          (A.evaluate E (fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
            fun b => match b with
            | none => x
            | some () => v) =
        μ • w (addPair c 0) (insert (Strand.newPos c 0) (insert (Strand.newNeg c 0)
          (s.map ⟨Strand.old 0, Strand.old_injective⟩)))) :
    ∃ w : ∀ c : (Fin 1 → ℕ) × (Fin 1 → ℕ),
        Module.Basis (Finset (Strand c)) k (⨁ d, A.space (cable T c) d),
      (∀ c u, ∃ v, w c u = DirectSum.of (fun d => A.space (cable T c) d)
        (0, (Fintype.card (Strand c) : ℤ) - 2 * u.card) v) ∧
      (∀ c σ f, IsStrandPermutation.InTheory A T (c := c) σ f → ∀ u,
        DirectSum.lmap f (w c u) = w c (u.map (Equiv.sigmaCongrRight σ).toEmbedding)) ∧
      ∀ c φ, IsPairInsertion.InTheory A T (c := c) 0 φ → ∀ u d v,
        w c u = DirectSum.of (fun d => A.space (cable T c) d) d v →
        DirectSum.of (fun d => A.space (cable T (addPair c 0)) d) (d + (0, 2)) (φ d v) =
          w (addPair c 0) (u.map ⟨Strand.old 0, Strand.old_injective⟩) := by
  choose μ hμ using ha
  obtain ⟨τ, hτ⟩ := exists_scale μ
  let b (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : Module.Basis (Finset (Strand c)) k _ :=
    ((Module.Basis.mk (hi c) (hs c)).reindex
      (compl_involutive (α := Finset (Strand c))).toPerm).unitsSMul fun _ => τ c
  have hbw : ∀ c u, b c u = τ c • w c uᶜ := fun c u => by
    simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rfl
  refine ⟨b, fun c u => ?_, fun c σ f hf u => ?_, fun c φ hφ u d v hv => ?_⟩
  · obtain ⟨v, hv⟩ := hd c uᶜ
    have h : 2 * (uᶜ.card : ℤ) - Fintype.card (Strand c) =
        Fintype.card (Strand c) - 2 * u.card := by
      have := Finset.card_add_card_compl u
      omega
    rw [← h]
    exact ⟨(τ c : k) • v, (hbw c u).trans ((congrArg (τ c • ·) hv).trans
      (DirectSum.of_smul (M := fun d => A.space (cable T c) d) k _ (τ c : k) v).symm)⟩
  · have h : (u.map (Equiv.sigmaCongrRight σ).toEmbedding)ᶜ =
        uᶜ.map (Equiv.sigmaCongrRight σ).toEmbedding := by
      ext a
      simp
    rw [hbw, hbw, h, ← hf.lmap_eq hb he]
    exact map_smul (DirectSum.lmap f) (τ c : k) _
  · obtain ⟨E, x, hE, h⟩ := hφ
    have hw : w c uᶜ = DirectSum.of (fun d => A.space (cable T c) d) d ((↑(τ c)⁻¹ : k) • v) := by
      rw [DirectSum.of_smul (M := fun d => A.space (cable T c) d) k, ← hv, hbw]
      exact (inv_smul_smul (τ c) (w c uᶜ)).symm
    have hφ := (h d _).symm.trans (hμ c E x hE uᶜ d _ hw)
    rw [hbw, compl_map_old, hτ, mul_smul]
    refine Eq.trans ?_ (congrArg (τ c • ·) hφ)
    refine Eq.trans ?_ (DirectSum.of_smul (M := fun d => A.space (cable T (addPair c 0)) d) k _
      (τ c : k) _)
    exact congrArg (DirectSum.of (fun d => A.space (cable T (addPair c 0)) d) (d + (0, 2)))
      ((congrArg (φ d) (smul_inv_smul (τ c) v)).symm.trans (map_smul (φ d) (τ c : k) _))

end StatementNotions
