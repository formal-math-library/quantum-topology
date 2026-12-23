import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.VertexBox
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.FreeStrands
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.TrivalentVertex
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableIdempotent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralNet

/-!
# Forks and merges are trivalent vertices

Some proofs compute with trivalent vertices in an algebra of strands, `Canon.StrandShift`, where
they are called forks and merges.  Official Temperley–Lieb morphisms have values in every algebra of
strands: composites go to products, a strand on the left to the shift, the cup to the cup and the
cap to the cap.  The values of the official trivalent vertices are the forks, and those of the
vertices upside down are the merges.

## Main definitions

* `Published3.Links.FreeStrands.value`: the value of an official morphism.

## Main results

* `value_comp`, `value_tensorHom`, `value_cup`, `value_cap`: the rules that determine the values.
* `value_vertex`, `value_covertex`: the values of the vertices.
* `value_vertex_of_isAdmissible`: the same in terms of the colours of the legs.
-/

noncomputable section

open CategoryTheory Canon Canon.TL

namespace Published3.Links.FreeStrands

variable {K : Type*} [Field K] (q : Kˣ) {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A)

/-- Jones–Wenzl idempotents go to Jones–Wenzl idempotents. -/
theorem eval_projection (n : ℕ) :
    eval S ((stableStrands δ).projection q n) = S.projection q n := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [StrandShift.projection_succ', StrandShift.projection_succ', map_add, map_smul, map_mul,
      map_mul, map_mul, eval_sh_cup, eval_sh_cap, ih]

/-- Nested cups go to nested cups. -/
theorem eval_arcCup (n : ℕ) : eval S ((stableStrands δ).arcCup n) = S.arcCup n := by
  induction n with
  | zero => exact map_one _
  | succ n ih => rw [StrandShift.arcCup_succ, StrandShift.arcCup_succ, map_mul, eval_sh_cup, ih]

/-- Nested caps go to nested caps. -/
theorem eval_arcCap (n : ℕ) : eval S ((stableStrands δ).arcCap n) = S.arcCap n := by
  induction n with
  | zero => exact map_one _
  | succ n ih => rw [StrandShift.arcCap_succ, StrandShift.arcCap_succ, map_mul, eval_sh_cap, ih]

/-- Forks go to forks. -/
theorem eval_fork (x y z : ℕ) : eval S ((stableStrands δ).fork q x y z) = S.fork q x y z := by
  simp only [StrandShift.fork, map_mul, eval_sh, eval_projection, eval_arcCup]

/-- Merges go to merges. -/
theorem eval_merge (x y z : ℕ) : eval S ((stableStrands δ).merge q x y z) = S.merge q x y z := by
  simp only [StrandShift.merge, map_mul, eval_sh, eval_projection, eval_arcCap]

section Stable

variable {k : Type*} [CommRing k] {δ : k} {n m n' m' : ℕ}

/-- The right one of two morphisms side by side, shifted past the bottom of the left one. -/
theorem stableOf_tensorHom (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    stableOf (tensorHom δ f g) = stableOf f * (stableStrands δ).sh n (stableOf g) := by
  rw [sh_stableOf, ← stableOf_padRight (k := m') rfl rfl f, stableOf_mul, padRight_apply,
    castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]

/-- The right one of two morphisms side by side, shifted past the top of the left one. -/
theorem stableOf_tensorHom' (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    stableOf (tensorHom δ f g) = (stableStrands δ).sh m (stableOf g) * stableOf f := by
  rw [sh_stableOf, ← stableOf_padRight (k := n') rfl rfl f, stableOf_mul, padRight_apply,
    castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]

/-- Morphisms commute past shifted stable tangles. -/
theorem isHom_stableOf (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    (stableStrands δ).IsHom n m (stableOf f) := fun g => by
  induction g using stable_induction with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]
  | of n' m' g => rw [← stableOf_tensorHom, stableOf_tensorHom']

/-- Nested caps of stable tangles are the stable tangle of the nested caps. -/
theorem arcCap_stableStrands (x : ℕ) :
    (stableStrands δ).arcCap x = stableOf (diagram δ (PlanarMatching.nestedCap x)) := by
  set P := stableOf (diagram δ (PlanarMatching.nestedCap x))
  have zig : P * (stableStrands δ).sh x ((stableStrands δ).arcCup x) = 1 := by
    obtain ⟨h, hl⟩ := PlanarMatching.id_tensor_nestedCup_comp x
    rw [arcCup_stableStrands, sh_stableOf, stableTangle_mul_def,
      stableMul_stableOf (k := 0) (l := x) (add_zero _) (show x + x + x = x + (x + x) by omega)
        (add_zero _) (rfl : 0 + x = _), padRight_zero, padRight_apply, tensorHom_id_diagram,
      tensorHom_diagram_id, castHom_diagram, diagram_comp, hl, h, pow_zero, one_smul,
      ← castHom_diagram, diagram_id, stableOf_castHom, stableOf_id]
  have zag : (stableStrands δ).sh x ((stableStrands δ).arcCap x) * (stableStrands δ).arcCup x = 1 :=
    by simpa using (stableStrands δ).sh_arcCap_add_mul_arcCup x 0
  have h1 : P * (stableStrands δ).sh x ((stableStrands δ).sh x ((stableStrands δ).arcCap x) *
      (stableStrands δ).arcCup x) = P := by rw [zag, map_one, mul_one]
  rw [← h1, map_mul, (stableStrands δ).sh_sh rfl, ← mul_assoc, isHom_stableOf, mul_assoc, zig,
    mul_one]
  rfl

/-- The diagram of a vertex is a shifted sequence of nested cups. -/
theorem stableOf_vertexMatching (x y z : ℕ) {a b c : ℕ} (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) :
    stableOf (diagram δ (PlanarMatching.vertexMatching x y z ha hb hc)) =
      (stableStrands δ).sh x ((stableStrands δ).arcCup y) := by
  rw [PlanarMatching.vertexMatching, ← castHom_diagram, stableOf_castHom, ← tensorHom_diagram,
    ← tensorHom_diagram, diagram_id, diagram_id, stableOf_tensorHom, stableOf_tensorHom,
    arcCup_stableStrands, stableOf_id, stableOf_id, map_one, mul_one, one_mul]

/-- The diagram of a vertex upside down is a shifted sequence of nested caps. -/
theorem stableOf_vertexMatching_reflect (x y z : ℕ) {a b c : ℕ} (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) :
    stableOf (diagram δ (PlanarMatching.vertexMatching x y z ha hb hc).reflect) =
      (stableStrands δ).sh x ((stableStrands δ).arcCap y) := by
  rw [PlanarMatching.vertexMatching, PlanarMatching.reflect_cast, PlanarMatching.reflect_tensor,
    PlanarMatching.reflect_tensor, PlanarMatching.reflect_id, PlanarMatching.reflect_id,
    ← castHom_diagram, stableOf_castHom, ← tensorHom_diagram, ← tensorHom_diagram, diagram_id,
    diagram_id, stableOf_tensorHom, stableOf_tensorHom, arcCap_stableStrands, stableOf_id,
    stableOf_id, map_one, mul_one, one_mul]
  rfl

end Stable

section Value

variable {k : Type*} [CommRing k] {δ : k} {A : Type*} [Ring A] [Algebra k A] (S : StrandShift δ A)
  {n m p n' m' : ℕ}

/-- The value in an algebra of strands of an official morphism from `n` to `m` points. -/
def value (n m : ℕ) :
    (TemperleyLiebB.TLCat.obj k δ n ⟶ TemperleyLiebB.TLCat.obj k δ m) →ₗ[k] A :=
  (eval S).toLinearMap ∘ₗ stableOf ∘ₗ (TemperleyLieb.homEquiv δ n m).toLinearMap

/-- Composites go to products. -/
theorem value_comp (f : TemperleyLiebB.TLCat.obj k δ n ⟶ TemperleyLiebB.TLCat.obj k δ m)
    (g : TemperleyLiebB.TLCat.obj k δ m ⟶ TemperleyLiebB.TLCat.obj k δ p) :
    value S n p (f ≫ g) = value S m p g * value S n m f :=
  (congrArg (fun h => eval S (stableOf h)) (TemperleyLieb.homEquiv_comp δ f g)).trans
    ((congrArg (eval S) (stableOf_mul _ _).symm).trans (map_mul _ _ _))

/-- Juxtapositions go to products with the right factor shifted past the left one. -/
theorem value_tensorHom (f : TemperleyLiebB.TLCat.obj k δ n ⟶ TemperleyLiebB.TLCat.obj k δ m)
    (g : TemperleyLiebB.TLCat.obj k δ n' ⟶ TemperleyLiebB.TLCat.obj k δ m') :
    value S (n + n') (m + m') (TemperleyLiebB.tensorHom f g) =
      value S n m f * S.sh n (value S n' m' g) := by
  have h : TemperleyLieb.homEquiv δ (n + n') (m + m') (TemperleyLiebB.tensorHom f g) =
      tensorHom δ (TemperleyLieb.homEquiv δ n m f) (TemperleyLieb.homEquiv δ n' m' g) :=
    TemperleyLieb.homEquiv_tensorLin δ f g
  change eval S (stableOf (TemperleyLieb.homEquiv δ _ _ _)) = _
  rw [h, stableOf_tensorHom, map_mul, eval_sh]
  rfl

/-- Two points are joined in one way. -/
theorem eq_of_zero_two (D E : PlanarMatching 0 2) : D = E := by
  have h (D : PlanarMatching 0 2) (i : Fin 2) : D.partner (Sum.inr i) = Sum.inr i.rev := by
    rcases hj : D.partner (Sum.inr i) with j | j
    · exact j.elim0
    · have hne : j ≠ i := fun e => D.partner_ne (Sum.inr i) (hj.trans (congrArg Sum.inr e))
      refine congrArg Sum.inr ?_
      fin_cases i <;> fin_cases j <;> simp_all
  refine PlanarMatching.ext (funext fun z => ?_)
  rcases z with i | i
  · exact i.elim0
  · rw [h, h]

/-- The diagram without bottom points and with two top points goes to the cup. -/
theorem value_cup (D : TemperleyLiebB.Diagram 0 2) : value S 0 2 (Finsupp.single D 1) = S.cup := by
  have hD : TemperleyLiebB.Diagram.toMatching D = PlanarMatching.nestedCup 1 :=
    eq_of_zero_two _ _
  refine (congrArg (fun h => eval S (stableOf h)) (TemperleyLieb.homEquiv_diagram δ D)).trans ?_
  rw [hD]
  exact eval_sh_cup S 0

/-- The diagram with two bottom points and without top points goes to the cap. -/
theorem value_cap (D : TemperleyLiebB.Diagram 2 0) : value S 2 0 (Finsupp.single D 1) = S.cap := by
  have hD : TemperleyLiebB.Diagram.toMatching D = PlanarMatching.nestedCap 1 := by
    rw [← PlanarMatching.reflect_reflect (TemperleyLiebB.Diagram.toMatching D)]
    exact congrArg PlanarMatching.reflect (eq_of_zero_two _ _)
  refine (congrArg (fun h => eval S (stableOf h)) (TemperleyLieb.homEquiv_diagram δ D)).trans ?_
  rw [hD]
  exact eval_sh_cap S 0

end Value

variable {q} (hδ : δ = -qInt q 2) {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b)
  (hc : x + z = c)
include hδ

/-- The stable tangle of a vertex is a fork. -/
theorem stableOf_vertexUp :
    stableOf (vertexUp δ x y z ha hb hc) = (stableStrands δ).fork q x y z := by
  rw [vertexUp, ← stableOf_mul, ← stableOf_mul, stableOf_tensorHom, stableOf_vertexMatching,
    StrandShift.fork_eq q _ ha hb hc, projection_stableStrands q hδ, projection_stableStrands q hδ,
    projection_stableStrands q hδ]

/-- The stable tangle of a vertex upside down is a merge. -/
theorem stableOf_vertexDown :
    stableOf (vertexDown δ x y z ha hb hc) = (stableStrands δ).merge q x y z := by
  rw [vertexDown, ← stableOf_mul, ← stableOf_mul, stableOf_tensorHom,
    stableOf_vertexMatching_reflect, StrandShift.merge_eq q _ ha hb hc,
    projection_stableStrands q hδ, projection_stableStrands q hδ, projection_stableStrands q hδ]

include ha hb hc

/-- **Forks are trivalent vertices**: at loop value `-[2]`, the value of the official vertex whose
legs are joined by `x`, `y` and `z` strands is the fork for these numbers. -/
theorem value_vertex : value S c (a + b) (Recoupling.vertex K δ a b c) = S.fork q x y z := by
  refine (congrArg (fun h => eval S (stableOf h))
    (TemperleyLieb.homEquiv_vertex x y z ha hb hc δ)).trans ?_
  rw [stableOf_vertexUp hδ, eval_fork]

/-- **Merges are trivalent vertices upside down**: at loop value `-[2]`, the value of the official
reflected vertex whose legs are joined by `x`, `y` and `z` strands is the merge for these
numbers. -/
theorem value_covertex : value S (a + b) c (Recoupling.covertex K δ a b c) = S.merge q x y z := by
  refine (congrArg (fun h => eval S (stableOf h))
    (TemperleyLieb.homEquiv_covertex x y z ha hb hc δ)).trans ?_
  rw [stableOf_vertexDown hδ, eval_merge]

omit ha hb hc in
/-- **Forks are trivalent vertices**, in terms of their colours: at loop value `-[2]`, the value of
the official vertex for an admissible triple of colours is the fork of these colours. -/
theorem value_vertex_of_isAdmissible (h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c]) :
    value S c (a + b) (Recoupling.vertex K δ a b c) = S.forkOf q a b c := by
  obtain ⟨h1, h2, h3⟩ := Recoupling.strands_of_isAdmissible h
  exact value_vertex S hδ (by omega) (by omega) (by omega)

end Published3.Links.FreeStrands
