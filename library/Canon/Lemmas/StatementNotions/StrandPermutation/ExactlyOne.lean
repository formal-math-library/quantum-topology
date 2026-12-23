/-
Every permutation of the parallels of a cable acts by exactly one map.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SymmetricAction
import Canon.Lemmas.StatementNotions.CapCup.Map
import Canon.Lemmas.StatementNotions.StrandExchange.Coxeter
import Canon.Lemmas.StatementNotions.StrandPermutation.Basic
import Canon.Lemmas.StatementNotions.StrandPermutation.Generation

/-!
# The permutations of the parallels of a cable act by exactly one map

The braids of a cable act through the permutations that keep the directions, and two parallels of
opposite directions are exchanged by `id - ⌣ ∘ ⌢`.  If these maps satisfy the Coxeter relations,
then every permutation of the parallels of the components acts by exactly one map.

## Main results

* `StatementNotions.ExchangeRelations A T`: the relations.
* `StatementNotions.ExchangeRelations.existsUnique_inTheory`: the theorem.
-/

open scoped Manifold DirectSum
open Lasagna Metric Equiv

noncomputable section

namespace StatementNotions

open IsStrandPermutation

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {R : Type w} [CommRing R] {N : ℕ}

/-- A diagram of a link to itself that keeps bidegrees acts by one map of every bidegree. -/
theorem exists_actsBy (A : Theory.{v} R N) {S : SphereLink} (E : Diagram (fun _ : Unit => S) S)
    (h : ∀ d, (E.surface.degree N fun _ : Unit => d) = d) : ∃ f, ActsBy A E f := by
  have key : ∀ d d' : ℤ × ℤ, d' = d → ∀ F : A.space S d →ₗ[R] A.space S d',
      ∃ f : Module.End R (A.space S d), ∀ v, DirectSum.of (fun p => A.space S p) d' (F v) =
        DirectSum.of (fun p => A.space S p) d (f v) := by
    rintro d _ rfl F
    exact ⟨F, fun _ => rfl⟩
  choose f hf using fun d => key d _ (h d)
    ((A.evaluate E fun _ => d).toLinearMap (fun _ => 0) ())
  refine ⟨f, fun d v => ?_⟩
  rw [← hf, MultilinearMap.toLinearMap_apply,
    show Function.update (fun _ : Unit => (0 : A.space S d)) () v = fun _ => v from
      funext fun u => by simp]

/-- Two diagrams with equal values act by equal maps. -/
theorem ActsBy.unique {A : Theory.{v} R N} {S : SphereLink}
    {E E' : Diagram (fun _ : Unit => S) S} {f f' : ∀ d, Module.End R (A.space S d)}
    (hf : ActsBy A E f) (hf' : ActsBy A E' f')
    (h : ∀ d (x : A.space S d), DirectSum.of (fun p => A.space S p) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => x) =
      DirectSum.of (fun p => A.space S p) (E'.surface.degree N fun _ => d)
        (A.evaluate E' (fun _ => d) fun _ => x)) : f = f' :=
  funext fun d => LinearMap.ext fun x =>
    DirectSum.of_injective (β := fun p => A.space S p) d ((hf d x).symm.trans
      ((h d x).trans (hf' d x)))

/-- The maps `f` of a cable are those of the cobordism `⌣ ∘ ⌢` of the last two parallels of opposite
directions of the `i`-th component. -/
inductive IsCapCupMap (A : Theory.{v} R N) (T : Knot.Tube L) (i : Fin m) :
    ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)}, (∀ d, Module.End R (A.space (cable T c) d)) → Prop
  | intro {c} (E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))) (f) :
      IsCapCup T i E → ActsBy A E f → IsCapCupMap A T i f

/-- The maps `g` of a cable are those of a braid with the permutation `σ`. -/
def IsBraidMap (A : Theory.{v} R N) (T : Knot.Tube L) {c : (Fin m → ℕ) × (Fin m → ℕ)}
    (σ : CablePerm c) (g : ∀ d, Module.End R (A.space (cable T c) d)) : Prop :=
  ∃ (b : CableBraid c) (E : Diagram (fun _ : Unit => cable T c) (cable T c)),
    b.perm = σ ∧ E.IsBraid T b ∧ ActsBy A E g

/-- **The Coxeter relations of the exchanges** `1 - f`, where `f` is the map of `⌣ ∘ ⌢` for the last
two parallels of opposite directions of a component, and of the braids. -/
structure ExchangeRelations (A : Theory.{v} R N) (T : Knot.Tube L) : Prop where
  /-- A closed annulus has the value `2`. -/
  mul_self {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {f : ∀ d, Module.End R (A.space (cable T c) d)} : IsCapCupMap A T i f → f * f = f + f
  /-- Braids that keep the two parallels commute with the map. -/
  braid_comm {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {σ : CablePerm c}
    {f g : ∀ d, Module.End R (A.space (cable T c) d)} (a : Fin (c.1 i)) (b : Fin (c.2 i)) :
    (a : ℕ) + 1 = c.1 i → (b : ℕ) + 1 = c.2 i → (σ i).1 a = a → (σ i).2 b = b →
      IsCapCupMap A T i f → IsBraidMap A T σ g → g * f = f * g
  /-- The maps of different components commute. -/
  comm {c : (Fin m → ℕ) × (Fin m → ℕ)} {i j : Fin m}
    {f g : ∀ d, Module.End R (A.space (cable T c) d)} :
    i ≠ j → IsCapCupMap A T i f → IsCapCupMap A T j g → f * g = g * f
  /-- The braid relation with the exchange of the last two parallels directed like the component. -/
  braid_fst {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {f g : ∀ d, Module.End R (A.space (cable T c) d)} (a b : Fin (c.1 i)) :
    (a : ℕ) + 1 = b → (b : ℕ) + 1 = c.1 i → IsCapCupMap A T i f →
      IsBraidMap A T (Pi.mulSingle i (swap a b, 1)) g →
        g * (1 - f) * g = (1 - f) * g * (1 - f)
  /-- The braid relation with the exchange of the last two parallels directed against it. -/
  braid_snd {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {f g : ∀ d, Module.End R (A.space (cable T c) d)} (a b : Fin (c.2 i)) :
    (a : ℕ) + 1 = b → (b : ℕ) + 1 = c.2 i → IsCapCupMap A T i f →
      IsBraidMap A T (Pi.mulSingle i (1, swap a b)) g →
        g * (1 - f) * g = (1 - f) * g * (1 - f)

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- A further pair of parallels determines the numbers before it. -/
theorem addPair_injective (i : Fin m) :
    Function.Injective fun c : (Fin m → ℕ) × (Fin m → ℕ) => addPair c i := fun _ _ h =>
  Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))

/-- A cable with parallels of either direction of the `i`-th component has a last pair of them. -/
theorem exists_addPair_eq {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} (h₁ : 0 < c.1 i)
    (h₂ : 0 < c.2 i) : ∃ c', addPair c' i = c := by
  refine ⟨(c.1 - Pi.single i 1, c.2 - Pi.single i 1), Prod.ext ?_ ?_⟩ <;> funext j <;>
    rcases eq_or_ne j i with rfl | hj <;> simp [addPair, *] <;> omega

/-- The maps of the cobordism `⌣ ∘ ⌢` are unique. -/
theorem IsCapCupMap.unique {i : Fin m} {c : (Fin m → ℕ) × (Fin m → ℕ)}
    {f f' : ∀ d, Module.End R (A.space (cable T c) d)} (h : IsCapCupMap A T i f)
    (h' : IsCapCupMap A T i f') : f = f' := by
  have key : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} {f : ∀ d, Module.End R (A.space (cable T c) d)},
      IsCapCupMap A T i f → ∀ c', addPair c' i = c →
        ∃ (E : Diagram (fun _ : Unit => cable T (addPair c' i)) (cable T (addPair c' i)))
          (g : ∀ d, Module.End R (A.space (cable T (addPair c' i)) d)),
          IsCapCup T i E ∧ ActsBy A E g ∧ HEq f g := by
    rintro _ _ ⟨E, f, hE, hf⟩ c' e
    obtain rfl := addPair_injective i e
    exact ⟨E, f, hE, hf, HEq.rfl⟩
  obtain ⟨E, f, hE, hf⟩ := h
  obtain ⟨E', g, hE', hg, e⟩ := key h' _ rfl
  rw [eq_of_heq e]
  exact hf.unique hg fun d x => hE.of_evaluate_eq A hE' d x

/-- Every permutation that keeps the directions is that of a braid, and acts by its maps. -/
theorem exists_isBraidMap (A : Theory.{v} R N) (T : Knot.Tube L) {c : (Fin m → ℕ) × (Fin m → ℕ)}
    (σ : CablePerm c) : ∃ g, IsBraidMap A T σ g := by
  obtain ⟨p⟩ := nonempty_path_conf σ
  obtain ⟨γ, hγ, -⟩ := exists_isBraidPath_mk_eq (Path.Homotopic.Quotient.mk p)
  obtain ⟨E, hE⟩ := hγ.exists_isBraidDiagram T
  obtain ⟨g, hg⟩ := exists_actsBy A E fun d => hE.degree_eq hγ N d
  exact ⟨g, ⟨σ, γ, hγ⟩, E, rfl, hE.isBraid, hg⟩

/-- **The action of all permutations.**  If the exchanges satisfy the Coxeter relations, then all
permutations of the parallels of a cable act, the braids and the exchanges by their maps. -/
theorem ExchangeRelations.exists_hom (h : ExchangeRelations A T) {c : (Fin m → ℕ) × (Fin m → ℕ)}
    (hA : A.FactorsThroughSymmetricGroups T c)
    (hE : ∀ i, 0 < c.1 i → 0 < c.2 i →
      ∃ f : ∀ d, Module.End R (A.space (cable T c) d), IsCapCupMap A T i f) :
    ∃ ψ : (∀ i, Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) →* ∀ d, Module.End R (A.space (cable T c) d),
      (∀ (σ : CablePerm c) g, IsBraidMap A T σ g → ψ (fun i => (σ i).1.sumCongr (σ i).2) = g) ∧
      ∀ i (a : Fin (c.1 i)) (b : Fin (c.2 i)) f, (a : ℕ) + 1 = c.1 i → (b : ℕ) + 1 = c.2 i →
        IsCapCupMap A T i f → ψ (Pi.mulSingle i (swap (.inl a) (.inr b))) = 1 - f := by
  obtain ⟨act, hact⟩ := hA
  let ρ₀ : CablePerm c →* ∀ d, Module.End R (A.space (cable T c) d) :=
    { toFun := fun σ d => (act σ d).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun σ τ => by rw [map_mul]; rfl }
  have hρ : ∀ {σ : CablePerm c} {g}, IsBraidMap A T σ g → ρ₀ σ = g := by
    rintro _ g ⟨b, E, rfl, hE, hg⟩
    exact funext fun d => LinearMap.ext fun v =>
      DirectSum.of_injective (β := fun p => A.space (cable T c) p) d
        ((hact b E hE d v).symm.trans (hg d v))
  have hex : ∀ i, ∃ t : (∀ d, Module.End R (A.space (cable T c) d))ˣ,
      ∀ f, IsCapCupMap A T i f → (t : ∀ d, Module.End R (A.space (cable T c) d)) = 1 - f := by
    intro i
    by_cases hf : ∃ f : ∀ d, Module.End R (A.space (cable T c) d), IsCapCupMap A T i f
    · obtain ⟨f, hf⟩ := hf
      have e : (1 - f) * (1 - f) = 1 := by
        simp only [mul_sub, sub_mul, h.mul_self hf, mul_one, one_mul]
        abel
      exact ⟨⟨1 - f, 1 - f, e, e⟩, fun f' hf' => congrArg (1 - ·) (hf.unique hf')⟩
    · exact ⟨1, fun f hf' => (hf ⟨f, hf'⟩).elim⟩
  choose t ht using hex
  refine (exists_hom_of_exchanges ρ₀.toHomUnits t ?_ ?_ ?_ ?_ ?_).elim fun ψ ⟨h₁, h₂⟩ => ?_
  · intro i hp hq
    obtain ⟨f, hf⟩ := hE i hp hq
    refine Units.ext ?_
    simp only [Units.val_mul, ht i f hf, mul_sub, sub_mul, h.mul_self hf, mul_one, one_mul,
      Units.val_one]
    abel
  · intro i a b ha hb σ hσ hσ'
    obtain ⟨f, hf⟩ := hE i (by omega) (by omega)
    obtain ⟨g, hg⟩ := exists_isBraidMap A T σ
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, ht i f hf, MonoidHom.coe_toHomUnits, hρ hg, mul_sub, sub_mul,
      h.braid_comm a b ha hb hσ hσ' hf hg, mul_one, one_mul]
  · intro i j hij hp hq hp' hq'
    obtain ⟨f, hf⟩ := hE i hp hq
    obtain ⟨g, hg⟩ := hE j hp' hq'
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, ht i f hf, ht j g hg]
    have := h.comm hij hf hg
    simp only [mul_sub, sub_mul, mul_one, one_mul, this]
    abel
  · intro i a b hab hb hq
    obtain ⟨f, hf⟩ := hE i (by omega) hq
    obtain ⟨g, hg⟩ := exists_isBraidMap A T (c := c) (Pi.mulSingle i (swap a b, 1))
    refine Units.ext ?_
    simp only [Units.val_mul, ht i f hf, MonoidHom.coe_toHomUnits, hρ hg]
    exact h.braid_fst a b hab hb hf hg
  · intro i a b hab hb hp
    obtain ⟨f, hf⟩ := hE i hp (by omega)
    obtain ⟨g, hg⟩ := exists_isBraidMap A T (c := c) (Pi.mulSingle i (1, swap a b))
    refine Units.ext ?_
    simp only [Units.val_mul, ht i f hf, MonoidHom.coe_toHomUnits, hρ hg]
    exact h.braid_snd a b hab hb hf hg
  · refine ⟨(Units.coeHom _).comp ψ, fun σ g hg => ?_, fun i a b f ha hb hf => ?_⟩
    · rw [← hρ hg]
      exact congrArg Units.val (h₁ σ)
    · rw [← ht i f hf]
      exact congrArg Units.val (h₂ i a b ha hb)

/-- **Every permutation of the parallels of a cable acts by exactly one map**, if the braids act
through permutations, the cobordisms `⌣ ∘ ⌢` exist, and the exchanges satisfy the Coxeter
relations. -/
theorem ExchangeRelations.existsUnique_inTheory (h : ExchangeRelations A T)
    (hA : ∀ c, A.FactorsThroughSymmetricGroups T c)
    (hE : ∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m),
      ∃ E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i)),
        IsCapCup T i E)
    {c : (Fin m → ℕ) × (Fin m → ℕ)} (σ : ∀ i, Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) :
    ∃! f, InTheory A T σ f := by
  have hE' : ∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m),
      ∃ f : ∀ d, Module.End R (A.space (cable T (addPair c i)) d), IsCapCupMap A T i f := by
    intro c i
    obtain ⟨E, hE⟩ := hE c i
    obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.degree_eq N d
    exact ⟨f, E, f, hE, hf⟩
  choose ψ h₁ h₂ using fun c => h.exists_hom (hA c) fun i hp hq => by
    obtain ⟨c', rfl⟩ := exists_addPair_eq hp hq
    exact hE' c' i
  refine existsUnique_of_exists_of_unique ?_ fun f f' hf hf' => ?_
  · refine permutation_induction (P := fun c σ => ∃ f, InTheory A T (c := c) σ f)
      (fun c τ => ?_) (fun c i => ?_) (fun _ _ _ ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f * g, hf.mul hg⟩) c σ
    · obtain ⟨g, b, E, rfl, hE, hg⟩ := exists_isBraidMap A T τ
      exact ⟨g, .braid hE hg⟩
    · obtain ⟨E, hE⟩ := hE c i
      obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.degree_eq N d
      exact ⟨1 - f, .exchange hE hf⟩
  · have unique : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
        {f : ∀ d, Module.End R (A.space (cable T c) d)}, InTheory A T σ f →
        f = ψ c σ := by
      intro c σ f hf
      induction hf using InTheory.induction with
      | braid b E f hE hf => exact (h₁ _ _ _ ⟨b, E, rfl, hE, hf⟩).symm
      | exchange i E f hE hf => exact (h₂ _ i _ _ f (by simp [addPair]) (by simp [addPair])
          ⟨E, f, hE, hf⟩).symm
      | mul _ _ ih ih' => rw [map_mul, ← ih, ← ih']
    rw [unique hf, unique hf']

end StatementNotions

end
