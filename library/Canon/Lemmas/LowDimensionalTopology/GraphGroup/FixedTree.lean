/-
The fixed tree of an element, with an automorphism that fixes it.
-/
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# The tree fixed by a reflection

In an action on a tree without inversions the vertices fixed by an element `r` span a subtree,
which the even elements commuting with `r` preserve.  An automorphism that carries `r` to a
conjugate, with a compatible map of the tree, gives after that conjugation an automorphism of
those elements with a map of the subtree.  Where the map of the tree is a translation that gives
the automorphism on the stabiliser of an edge, so is the map of the subtree, by an element that
is even and commutes with `r`, when `r` is an odd involution.  The automorphism need not keep
the parity.

## Main definitions

* `LowDimensionalTopology.GraphGroup.fixedVertices`, `LowDimensionalTopology.GraphGroup.parityFix`.

## Main results

* `LowDimensionalTopology.GraphGroup.isTree_fixedVertices`, `LowDimensionalTopology.GraphGroup.exists_fixedTreeMap`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

open SimpleGraph

variable {O X : Type*} [_root_.Group O] [MulAction O X] {T : SimpleGraph X}

/-- The even elements that commute with an element. -/
def evenCentralizer (χ : O →* Multiplicative (ZMod 2)) (r : O) : Subgroup O :=
  Subgroup.centralizer {r} ⊓ χ.ker

/-- An element is in the even centraliser when it commutes and is even. -/
theorem mem_evenCentralizer {χ : O →* Multiplicative (ZMod 2)} {r g : O} :
    g ∈ evenCentralizer χ r ↔ g * r = r * g ∧ χ g = 1 := by
  rw [evenCentralizer, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, MonoidHom.mem_ker]
  simp [eq_comm]

/-- The vertices fixed by an element, with the action of its even centraliser. -/
def fixedVertices (χ : O →* Multiplicative (ZMod 2)) (r : O) :
    SubMulAction ↥(evenCentralizer χ r) X where
  carrier := {x | r • x = x}
  smul_mem' g x hx := by
    change r • (g : O) • x = (g : O) • x
    rw [← mul_smul, ← (mem_evenCentralizer.1 g.2).1, mul_smul, hx]

variable (χ : O →* Multiplicative (ZMod 2))

/-- The graph on the fixed vertices. -/
abbrev fixedGraph (T : SimpleGraph X) (r : O) :
    SimpleGraph ↥(fixedVertices χ r : SubMulAction ↥(evenCentralizer χ r) X) :=
  T.comap Subtype.val

/-- **The fixed vertices span a tree.** -/
theorem isTree_fixedVertices (hT : T.IsTree)
    (hadj : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y)) {r : O} {x₀ : X}
    (hx₀ : r • x₀ = x₀) : (fixedGraph χ T r).IsTree := by
  refine ⟨(connected_iff _).2 ⟨fun a b => ?_, ⟨⟨x₀, hx₀⟩⟩⟩, hT.isAcyclic.comap ⟨Subtype.val, id⟩
    Subtype.val_injective⟩
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path a.1 b.1
  let f : T →g T := ⟨fun x => r • x, fun h => hadj r h⟩
  have hfa : f a.1 = a.1 := a.2
  have hfb : f b.1 = b.1 := b.2
  have hpr : ((p.map f).copy hfa hfb).IsPath := by
    rw [Walk.isPath_copy]
    exact hp.map (MulAction.injective r)
  have he := (hT.existsUnique_path a.1 b.1).unique hpr hp
  have hall : ∀ x ∈ p.support, r • x = x := by
    intro x hx
    have h1 : List.map f p.support = p.support := by
      have := congrArg Walk.support he
      rwa [Walk.support_copy, Walk.support_map] at this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h2 := List.getElem_of_eq h1 (i := i) (by simpa using hi)
    simpa [f] using h2
  suffices ∀ {x y : X} (q : T.Walk x y) (hq : ∀ z ∈ q.support, r • z = z),
      (fixedGraph χ T r).Reachable ⟨x, hq x q.start_mem_support⟩ ⟨y, hq y q.end_mem_support⟩ from
    this p hall
  intro x y q
  induction q with
  | nil => exact fun _ => Reachable.rfl
  | @cons x y z h q ih =>
    intro hq
    have hq' : ∀ w ∈ q.support, r • w = w := fun w hw => hq w (List.mem_cons_of_mem _ hw)
    have hstep : (fixedGraph χ T r).Adj
        ⟨x, hq x (Walk.start_mem_support _)⟩ ⟨y, hq' y q.start_mem_support⟩ := h
    exact hstep.reachable.trans (ih hq')

/-- The even centraliser keeps adjacency. -/
theorem fixedGraph_adj_smul (hadj : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y))
    {r : O} (g : ↥(evenCentralizer χ r))
    {x y : ↥(fixedVertices χ r : SubMulAction ↥(evenCentralizer χ r) X)}
    (h : (fixedGraph χ T r).Adj x y) : (fixedGraph χ T r).Adj (g • x) (g • y) :=
  hadj (g : O) h

/-- The correction that makes an element even: nothing, or an odd element. -/
def parityFix (r g : O) : O := if χ g = 1 then 1 else r

/-- Corrected by an odd involution, an element is even. -/
theorem map_mul_parityFix {r : O} (hr : χ r = Multiplicative.ofAdd 1) (g : O) :
    χ (g * parityFix χ r g) = 1 := by
  have hcases : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 :=
    show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide
  unfold parityFix
  split
  · rwa [mul_one]
  · rename_i h
    rw [map_mul, hr, (hcases (χ g)).resolve_left h]
    decide

/-- **An automorphism that carries a reflection to a conjugate, on its fixed tree.**  The
automorphism need not keep the parity: the reflection, central in its centraliser, restores it. -/
theorem exists_fixedTreeMap
    (hinv : ∀ (g : O) ⦃x y : X⦄, T.Adj x y → g • x = y → g • y ≠ x) (α : O ≃* O) (σ : X → X)
    (hσ : ∀ g x, σ (g • x) = α g • σ x) {r z : O} (hr : χ r = Multiplicative.ofAdd 1)
    (hr2 : r * r = 1) (hz : α r = z * r * z⁻¹) :
    ∃ (β : ↥(evenCentralizer χ r) ≃* ↥(evenCentralizer χ r))
      (τ : ↥(fixedVertices χ r : SubMulAction ↥(evenCentralizer χ r) X) →
        ↥(fixedVertices χ r : SubMulAction ↥(evenCentralizer χ r) X)),
      (∀ g, (β g : O) = z⁻¹ * α g * z * parityFix χ r (z⁻¹ * α g * z)) ∧
      (∀ x, (τ x : X) = z⁻¹ • σ x) ∧ (∀ g x, τ (g • x) = β g • τ x) ∧
      ∀ x y, (fixedGraph χ T r).Adj x y →
        (∃ k : O, σ x = k • (x : X) ∧ σ y = k • (y : X) ∧
          ∀ g : O, g • (x : X) = x → g • (y : X) = y → α g = k * g * k⁻¹) →
        ∃ k : ↥(evenCentralizer χ r), τ x = k • x ∧ τ y = k • y ∧
          ∀ g : ↥(evenCentralizer χ r), s(g • x, g • y) = s(x, y) → β g = k * g * k⁻¹ := by
  let γ : O ≃* O := α.trans (MulAut.conj z⁻¹)
  have hγ : ∀ g, γ g = z⁻¹ * α g * z := fun g => by simp [γ]
  have hγr : γ r = r := by rw [hγ, hz]; group
  have hγr' : γ.symm r = r := by rw [γ.symm_apply_eq, hγr]
  have hfix : ∀ g, parityFix χ r g = 1 ∨ parityFix χ r g = r := fun g => by
    unfold parityFix
    split
    exacts [Or.inl rfl, Or.inr rfl]
  have hcomm : ∀ g, g * r = r * g → ∀ h, parityFix χ r h * g = g * parityFix χ r h :=
    fun g hg h => by
      rcases hfix h with e | e <;> rw [e]
      · rw [one_mul, mul_one]
      · exact hg.symm
  -- a corrected image lies in the even centraliser
  have hmem : ∀ (δ : O ≃* O), δ r = r → ∀ g ∈ evenCentralizer χ r,
      δ g * parityFix χ r (δ g) ∈ evenCentralizer χ r := fun δ hδ g hg => by
    refine mem_evenCentralizer.2 ⟨?_, map_mul_parityFix χ hr _⟩
    have h1 : δ g * r = r * δ g := by
      conv_lhs => rw [← hδ, ← map_mul, (mem_evenCentralizer.1 hg).1, map_mul, hδ]
    rw [mul_assoc, hcomm r rfl, ← mul_assoc, h1, mul_assoc]
  have hone : ∀ g : O, χ g = 1 → parityFix χ r g = 1 := fun g hg => if_pos hg
  have hinverse : ∀ (δ ε : O ≃* O), δ r = r → (∀ g, δ (ε g) = g) → ∀ g ∈ evenCentralizer χ r,
      δ (ε g * parityFix χ r (ε g)) * parityFix χ r (δ (ε g * parityFix χ r (ε g))) = g :=
    fun δ ε hδ hδε g hg => by
      have hd : δ (parityFix χ r (ε g)) = parityFix χ r (ε g) := by
        rcases hfix (ε g) with e | e <;> rw [e]
        exacts [map_one _, hδ]
      rw [map_mul, hδε, hd]
      have hχg := (mem_evenCentralizer.1 hg).2
      rcases hfix (ε g) with e | e <;> rw [e]
      · rw [mul_one, hone g hχg, mul_one]
      · have hodd : parityFix χ r (g * r) = r := by
          refine if_neg ?_
          rw [map_mul, hχg, one_mul, hr]
          decide
        rw [hodd, mul_assoc, hr2, mul_one]
  have hmul : ∀ g ∈ evenCentralizer χ r, ∀ h ∈ evenCentralizer χ r,
      γ (g * h) * parityFix χ r (γ (g * h)) =
        γ g * parityFix χ r (γ g) * (γ h * parityFix χ r (γ h)) := fun g hg h hh => by
    have hγh : γ h * r = r * γ h := by
      conv_lhs => rw [← hγr, ← map_mul, (mem_evenCentralizer.1 hh).1, map_mul, hγr]
    rw [show γ g * parityFix χ r (γ g) * (γ h * parityFix χ r (γ h)) =
      γ g * (parityFix χ r (γ g) * γ h) * parityFix χ r (γ h) by group, hcomm _ hγh,
      map_mul, show γ g * (γ h * parityFix χ r (γ g)) * parityFix χ r (γ h) =
      γ g * γ h * (parityFix χ r (γ g) * parityFix χ r (γ h)) by group]
    congr 1
    have hcases : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 :=
      show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    have h01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    unfold parityFix
    rcases hcases (χ (γ g)) with hg' | hg' <;> rcases hcases (χ (γ h)) with hh' | hh' <;>
      simp [map_mul, hg', hh', h11, h01, hr2]
  let β : ↥(evenCentralizer χ r) ≃* ↥(evenCentralizer χ r) :=
    { toFun := fun g => ⟨γ g * parityFix χ r (γ g), hmem γ hγr g g.2⟩
      invFun := fun g => ⟨γ.symm g * parityFix χ r (γ.symm g), hmem γ.symm hγr' g g.2⟩
      left_inv := fun g => Subtype.ext (hinverse γ.symm γ hγr' γ.symm_apply_apply g g.2)
      right_inv := fun g => Subtype.ext (hinverse γ γ.symm hγr γ.apply_symm_apply g g.2)
      map_mul' := fun g h => Subtype.ext (hmul g g.2 h h.2) }
  have hτ : ∀ x : X, r • x = x → r • z⁻¹ • σ x = z⁻¹ • σ x := fun x hx => by
    conv_rhs => rw [← hx, hσ, hz]
    simp [mul_smul]
  refine ⟨β, fun x => ⟨z⁻¹ • σ x, hτ x x.2⟩, fun g => ?_, fun x => rfl, fun g x => ?_,
    fun x y hxy ⟨k₀, hx, hy, hk⟩ => ?_⟩
  · rw [← hγ]; rfl
  · apply Subtype.ext
    change z⁻¹ • σ ((g : O) • (x : X)) = (γ g * parityFix χ r (γ g)) • z⁻¹ • σ x
    rw [mul_smul (γ g), hσ, hγ]
    rcases hfix (z⁻¹ * α g * z) with e | e <;> rw [e]
    · simp [mul_smul]
    · rw [hτ x x.2]; simp [mul_smul]
  -- the translation, made to commute with the reflection and to be even
  set k₁ := z⁻¹ * k₀ with hk₁
  have hk₁r : k₁ * r = r * k₁ := by
    have h1 := hk r x.2 y.2
    rw [hz] at h1
    calc k₁ * r = z⁻¹ * (k₀ * r * k₀⁻¹) * k₀ := by rw [hk₁]; group
      _ = r * k₁ := by rw [← h1, hk₁]; group
  set c := parityFix χ r k₁
  have hc : k₁ * c ∈ evenCentralizer χ r := by
    refine mem_evenCentralizer.2 ⟨?_, map_mul_parityFix χ hr k₁⟩
    rw [mul_assoc, hcomm r rfl, ← mul_assoc, hk₁r, mul_assoc]
  have hcfix : ∀ w : X, r • w = w → c • w = w := fun w hw => by
    rcases hfix k₁ with e | e <;> simp only [c, e]
    exacts [one_smul _ _, hw]
  refine ⟨⟨k₁ * c, hc⟩, Subtype.ext ?_, Subtype.ext ?_, fun g hg => Subtype.ext ?_⟩
  · change z⁻¹ • σ x = (k₁ * c) • (x : X)
    rw [mul_smul, hcfix x x.2, hx, hk₁, mul_smul]
  · change z⁻¹ • σ y = (k₁ * c) • (y : X)
    rw [mul_smul, hcfix y y.2, hy, hk₁, mul_smul]
  · have hgfix : (g : O) • (x : X) = x ∧ (g : O) • (y : X) = y := by
      rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact absurd (congrArg Subtype.val h2)
          (hinv (g : O) hxy (congrArg Subtype.val h1))
    obtain ⟨hgr, hgχ⟩ := mem_evenCentralizer.1 g.2
    change γ g * parityFix χ r (γ g) = k₁ * c * g * (k₁ * c)⁻¹
    have hγg : γ g = k₁ * g * k₁⁻¹ := by rw [hγ, hk g hgfix.1 hgfix.2, hk₁]; group
    rw [hγg, hone _ (by rw [map_mul, map_mul, hgχ, mul_one, map_inv, mul_inv_cancel]), mul_one,
      show k₁ * c * (g : O) * (k₁ * c)⁻¹ = k₁ * (c * g) * c⁻¹ * k₁⁻¹ by group, hcomm _ hgr]
    simp only [c]
    group

end LowDimensionalTopology.GraphGroup
