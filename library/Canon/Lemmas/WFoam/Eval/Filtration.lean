import Canon.Lemmas.WFoam.Eval.Leading
import Canon.Lemmas.WFoam.Symbol.SingularSpan

/-!
# The value respects the filtrations

A map `Φ` of classes of foam diagrams into sequences of arrow diagrams that is given on every
diagram by a value (`WFoamB.ArrowSpace.value`) whose boxes start with `1` sends the power `Iᵐ`
of the augmentation ideal to sequences that vanish below degree `m`, and the combination of
foams that an arrow diagram with `m` arrows stands for to that diagram in degree `m`. These are
the two last conditions of an expansion (`AlgStructure.IsExpansion`).

## Main results

* `WFoamB.ArrowSpace.linearCombination_eq_zero_of_mem_augPart`,
  `WFoamB.ArrowSpace.linearCombination_altClass`.
* `WFoamB.ArrowSpace.extend_eq_zero_of_augPow`, `WFoamB.ArrowSpace.extend_resolution`.
-/

namespace WFoamB

open Diagram AlgStructure

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] {o : Bool} {κ γ : Type}
  {M : Diagram Bool → Diagram Bool → Prop} {u : κ → Diagram Bool → Diagram Bool}
  {G : γ → Diagram Bool} {A : Diagram Bool → Prop}

variable (Φ : FoamClass M u → ℕ → Raw K o)

/-- A combination of classes with at least `m` singular crossings, so every member of `Iᵐ`,
goes to zero in the degrees below `m`. -/
theorem linearCombination_eq_zero_of_mem_augPart (h : IsFoamData M u G A)
    (hΦ : ∀ d : Diagram Bool, d.Valid → A d → ∃ X : BoxValues K,
      (∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1) ∧
        ∀ S, Φ (classOf M u (d.kept S)) = value K o X (d.kept S))
    {m j : ℕ} (hj : j < m) {p : FoamClass M u →₀ K} (hp : p ∈ augPart K M u G m) :
    Finsupp.linearCombination K (fun x => Φ x j) p = 0 := by
  rw [h.augPart_eq_singPart] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, hA, hm, rfl⟩ := hx
    obtain ⟨X, hX, hS⟩ := hΦ d hd hA
    rw [altClass, map_altSum, ← altSum_value_of_lt o X hd hX (hj.trans_le hm)]
    refine altSum_congr fun S _ => ?_
    rw [keptClass, Finsupp.linearCombination_single, one_smul, hS]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- The combination of foams of a diagram with positive crossings goes to the arrow diagram with
an arrow for every crossing, in the degree of their number. -/
theorem linearCombination_altClass {d : Diagram Bool} (hd : d.Valid)
    (hpos : ∀ s ∈ d.chords, s = true) (X : BoxValues K)
    (h0 : GradedCompletion.component (degreePart K 2) 0 (X.crossing true) = 1)
    (h1 : GradedCompletion.component (degreePart K 2) 1 (X.crossing true) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    (hV : ∀ v t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hC : ∀ w, GradedCompletion.component (degreePart K 1) 0 (X.cap w) = 1)
    (hS : ∀ S, Φ (classOf M u (d.kept S)) = value K o X (d.kept S)) :
    Finsupp.linearCombination K (fun x => Φ x d.chords.length) (altClass K M u d) =
      of K o (d.mapChords fun _ => ()) := by
  rw [altClass, map_altSum, ← altSum_value_top o X hd hpos h0 h1 hV hC]
  refine altSum_congr fun S _ => ?_
  rw [keptClass, Finsupp.linearCombination_single, one_smul, hS]

variable {P : ℕ → (presentedSig M u G).Kind → Submodule K (Raw K o)}
  (Z : ∀ α, (presented M u G).Obj α → ∀ m, P m α)

/-- The linear extension of a family of maps given by `Φ`, as a combination of classes. -/
theorem coe_extend (hZ : ∀ α a m, (Z α a m).1 = Φ a.1 m) (α : (presentedSig M u G).Kind)
    (f : (presented M u G).Obj α →₀ K) (m : ℕ) :
    (extend (presented M u G) K (A := fun m α => P m α) Z α f m).1 =
      Finsupp.linearCombination K (fun x => Φ x m) (Finsupp.mapDomain Subtype.val f) := by
  erw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
  unfold extend Finsupp.sum
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Submodule.coe_smul, hZ]
  rfl

/-- The linear extension maps `Iᵐ` to sequences that vanish below degree `m`. -/
theorem extend_eq_zero_of_augPow (h : IsFoamData M u G A)
    (hΦ : ∀ d : Diagram Bool, d.Valid → A d → ∃ X : BoxValues K,
      (∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1) ∧
        ∀ S, Φ (classOf M u (d.kept S)) = value K o X (d.kept S))
    (hZ : ∀ α a m, (Z α a m).1 = Φ a.1 m) {m : ℕ} {α : (presentedSig M u G).Kind}
    {f : (presented M u G).Obj α →₀ K} (hf : AugPow (presented M u G) K m α f) {j : ℕ}
    (hj : j < m) : extend (presented M u G) K (A := fun m α => P m α) Z α f j = 0 :=
  Subtype.ext ((coe_extend Φ Z hZ α f j).trans
    (linearCombination_eq_zero_of_mem_augPart Φ h hΦ hj (mapDomain_mem_augPart hf)))

/-- The term of degree `m` of the value on the combination of foams of an arrow diagram with `m`
arrows is that diagram. -/
theorem extend_resolution (hZ : ∀ α a m, (Z α a m).1 = Φ a.1 m) {m : ℕ}
    {α : (presentedSig M u G).Kind} (g : IsHomomorphicExpansion.ArrowGen M u G m α.1)
    (X : BoxValues K)
    (h0 : GradedCompletion.component (degreePart K 2) 0 (X.crossing true) = 1)
    (h1 : GradedCompletion.component (degreePart K 2) 1 (X.crossing true) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    (hV : ∀ v t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hC : ∀ w, GradedCompletion.component (degreePart K 1) 0 (X.cap w) = 1)
    (hS : ∀ S, Φ (classOf M u ((g.1.mapChords fun _ => true).kept S)) =
      value K o X ((g.1.mapChords fun _ => true).kept S)) :
    (extend (presented M u G) K (A := fun m α => P m α) Z α
      (IsHomomorphicExpansion.resolution M u G K m α.1 g) m).1 = of K o g.1 := by
  have hd : (g.1.mapChords fun _ => true).Valid := by
    refine ⟨g.2.1.1, ?_⟩
    have hl : (g.1.mapChords fun _ => true).chords.length = g.1.chords.length := List.length_map _
    rw [hl]
    exact g.2.1.2
  refine (coe_extend Φ Z hZ α (IsHomomorphicExpansion.resolution M u G K m α.1 g) m).trans ?_
  erw [mapDomain_resolution_eq_altClass g hd]
  have hm : (g.1.mapChords fun _ => true).chords.length = m :=
    (List.length_map _).trans g.2.2.1
  have hg : ((g.1.mapChords fun _ => true).mapChords fun _ => ()) = g.1 :=
    Diagram.ext_of rfl rfl rfl rfl rfl (eq_of_length_eq_unit ((List.length_map _).trans
      (List.length_map _)))
  have key := linearCombination_altClass Φ hd (fun s hs => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
    rfl) X h0 h1 hV hC hS
  rw [hm, hg] at key
  exact key

end ArrowSpace

end WFoamB
