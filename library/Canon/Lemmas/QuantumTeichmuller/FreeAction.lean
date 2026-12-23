/-
The mapping classes act freely on the ideal triangulations of every surface but the torus with
one puncture.
-/
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding
import Canon.Lemmas.FareySet.CornerInduction
import Canon.Lemmas.QuantumTrace.Bridge.Transport

/-!
# The mapping classes that fix an ideal triangulation

A symmetry of the Farey set of a surface that fixes an ideal triangulation with its indexed edges
carries a lift of an edge to another lift of the same edge.  After a deck transformation it
therefore fixes this lift, and either fixes its two ends or exchanges them.  In the first case it
is the identity, since every face is reached from every other across common sides.  In the second
case the two faces along the lift have the same three sides in the same cyclic order, and the
surface consists of these two faces: it is the torus with one puncture, whose triangulations have
three edges, and the symmetry is a lift of its elliptic involution.

## Main results

* `FareySet.IdealTriangulation.eq_one_of_smul_eq_of_apply_eq`: a symmetry that fixes a
  triangulation and the two ends of a lifted edge is the identity.
* `FareySet.IdealTriangulation.eq_of_smul_eq_of_ne_one`,
  `FareySet.IdealTriangulation.commute_of_smul_eq`: at most one mapping class other than the
  identity fixes a triangulation, and it commutes with all mapping classes.
* `FareySet.IdealTriangulation.mem_deckSymmetries_or_of_smul_eq`: a symmetry that fixes a
  triangulation is a lift of the trivial mapping class, or the triangulation has three edges and the
  surface one puncture.
* `FareySet.IdealTriangulation.IsModularHom.unique_of_not_torus`: on every surface but the torus
  with one puncture, a pair of triangulations has one class in the modular groupoid.
-/

open CategoryTheory

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}

/-! ### Symmetries that fix an edge -/

/-- A symmetry that fixes a triangulation preserves the index of a pair of cusps. -/
theorem label_apply_of_smul_eq {φ : orderNormalizer G C} (h : φ • T = T) (a b : C) :
    T.label s((φ : Equiv.Perm C) a, (φ : Equiv.Perm C) b) = T.label s(a, b) := by
  have h1 := smul_label_map φ T s(a, b)
  rwa [h, Sym2.map_mk] at h1

/-- A symmetry that fixes a triangulation carries its corners to corners. -/
theorem isCorner_apply_of_smul_eq {φ : orderNormalizer G C} (h : φ • T = T) {v x y : C}
    (hv : IsCorner T.label v x y) :
    IsCorner T.label ((φ : Equiv.Perm C) v) ((φ : Equiv.Perm C) x) ((φ : Equiv.Perm C) y) := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨(orderNormalizer.sbtw_apply_iff φ).mpr h1, ?_, ?_, ?_⟩
  · rwa [label_apply_of_smul_eq h]
  · rwa [label_apply_of_smul_eq h]
  · rwa [label_apply_of_smul_eq h]

/-- A symmetry that fixes a triangulation and the two ends of a lift of an edge is the
identity. -/
theorem eq_one_of_smul_eq_of_apply_eq {φ : orderNormalizer G C} (h : φ • T = T) {v x : C}
    (he : T.IsEdge s(v, x)) (hv : (φ : Equiv.Perm C) v = v) (hx : (φ : Equiv.Perm C) x = x) :
    φ = 1 := by
  have h1 : ((φ : Equiv.Perm C) : C → C) = fun z => z :=
    T.isLabelling.eq_of_forall_isCorner T.isLabelling
      (fun _ _ _ hc => isCorner_apply_of_smul_eq h hc) (fun _ _ _ hc => hc) he hv hx
  exact Subtype.ext (Equiv.ext fun z => congrFun h1 z)

/-! ### Two faces with the same sides in the same order -/

/-- The third vertex of a face is determined by its first side. -/
theorem IsCorner.eq_thd {v x y y' : C} (h : IsCorner T.label v x y)
    (h' : IsCorner T.label v x y') : y = y' :=
  T.face_unique (sbtw_cyclic_left h.1) (sbtw_cyclic_left h'.1) h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2

variable {v x y z : C} {g₁ g₂ : G}

/-- Let `v x y` and `x v z` be the two faces along the lift `v x` of an edge, and let the side
`x y` of the first be carried to the side `z v` of the second and the side `y v` of the first to
the side `x z` of the second by elements of the group.  Then every corner of the lifted
triangulation is a translate of a corner of one of these two faces. -/
theorem exists_smul_eq_corner (hA : IsCorner T.label v x y) (hB : IsCorner T.label x v z)
    (h1x : g₁ • x = z) (h1y : g₁ • y = v) (h2y : g₂ • y = x) (h2v : g₂ • v = z) {a b c : C}
    (h : IsCorner T.label a b c) :
    ∃ g : G, (g • v = a ∧ g • x = b ∧ g • y = c) ∨ (g • x = a ∧ g • y = b ∧ g • v = c) ∨
      (g • y = a ∧ g • v = b ∧ g • x = c) ∨ (g • x = a ∧ g • v = b ∧ g • z = c) ∨
      (g • v = a ∧ g • z = b ∧ g • x = c) ∨ (g • z = a ∧ g • x = b ∧ g • v = c) := by
  have := T.isFareyAction
  -- a corner over the same first side as a translate of a corner is that translate
  have key : ∀ {q r s b a d : C} (k : G), IsCorner T.label q r s → IsCorner T.label b a d →
      k • q = b → k • r = a → k • s = d := by
    rintro q r s b a d k hq hb rfl rfl
    exact (isCorner_smul T.label_smul k hq).eq_thd hb
  refine T.forall_isCorner hA (P := fun a b c => ∃ g : G,
    (g • v = a ∧ g • x = b ∧ g • y = c) ∨ (g • x = a ∧ g • y = b ∧ g • v = c) ∨
      (g • y = a ∧ g • v = b ∧ g • x = c) ∨ (g • x = a ∧ g • v = b ∧ g • z = c) ∨
      (g • v = a ∧ g • z = b ∧ g • x = c) ∨ (g • z = a ∧ g • x = b ∧ g • v = c))
    ⟨1, Or.inl ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩⟩ ?_ ?_ h
  · rintro a b c - ⟨g, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩
    · exact ⟨g, Or.inr (Or.inl ⟨e2, e3, e1⟩)⟩
    · exact ⟨g, Or.inr (Or.inr (Or.inl ⟨e2, e3, e1⟩))⟩
    · exact ⟨g, Or.inl ⟨e2, e3, e1⟩⟩
    · exact ⟨g, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e2, e3, e1⟩))))⟩
    · exact ⟨g, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e2, e3, e1⟩))))⟩
    · exact ⟨g, Or.inr (Or.inr (Or.inr (Or.inl ⟨e2, e3, e1⟩)))⟩
  · rintro a b c d - hd ⟨g, hg⟩
    rcases hg with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ |
      ⟨e1, e2, -⟩
    · exact ⟨g, Or.inr (Or.inr (Or.inr (Or.inl ⟨e2, e1, key g hB hd e2 e1⟩)))⟩
    · have f1 : (g * g₁⁻¹) • v = b := by rw [mul_smul, ← h1y, inv_smul_smul, e2]
      have f2 : (g * g₁⁻¹) • z = a := by rw [mul_smul, ← h1x, inv_smul_smul, e1]
      exact ⟨g * g₁⁻¹, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨f1, f2, key _ hB.rotate hd f1 f2⟩))))⟩
    · have f1 : (g * g₂⁻¹) • z = b := by rw [mul_smul, ← h2v, inv_smul_smul, e2]
      have f2 : (g * g₂⁻¹) • x = a := by rw [mul_smul, ← h2y, inv_smul_smul, e1]
      exact ⟨g * g₂⁻¹, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨f1, f2, key _ hB.rotate.rotate hd f1 f2⟩))))⟩
    · exact ⟨g, Or.inl ⟨e2, e1, key g hA hd e2 e1⟩⟩
    · have f1 : (g * g₁) • x = b := by rw [mul_smul, h1x, e2]
      have f2 : (g * g₁) • y = a := by rw [mul_smul, h1y, e1]
      exact ⟨g * g₁, Or.inr (Or.inl ⟨f1, f2, key _ hA.rotate hd f1 f2⟩)⟩
    · have f1 : (g * g₂) • y = b := by rw [mul_smul, h2y, e2]
      have f2 : (g * g₂) • v = a := by rw [mul_smul, h2v, e1]
      exact ⟨g * g₂, Or.inr (Or.inr (Or.inl ⟨f1, f2, key _ hA.rotate.rotate hd f1 f2⟩))⟩

/-- In this situation all cusps are lifts of one puncture. -/
theorem isPretransitive_of_corner (hA : IsCorner T.label v x y) (hB : IsCorner T.label x v z)
    (h1x : g₁ • x = z) (h1y : g₁ • y = v) (h2y : g₂ • y = x) (h2v : g₂ • v = z) :
    MulAction.IsPretransitive G C := by
  -- every cusp is a translate of `v`
  have hv : ∀ c : C, ∃ g : G, g • v = c := by
    have hy : ∀ g : G, g • y = (g * g₁⁻¹) • v := fun g => by
      rw [mul_smul, ← h1y, inv_smul_smul]
    have hx : ∀ g : G, g • x = (g * g₂ * g₁⁻¹) • v := fun g => by
      rw [← hy (g * g₂), mul_smul, h2y]
    have hz : ∀ g : G, g • z = (g * g₂) • v := fun g => by rw [mul_smul, h2v]
    intro c
    obtain ⟨a, b, d, hc, e⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three c
    obtain ⟨g, hg⟩ := exists_smul_eq_corner hA hB h1x h1y h2y h2v hc
    rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases e with rfl | rfl | rfl <;>
      first
      | exact ⟨_, rfl⟩
      | exact ⟨_, (hx g).symm⟩
      | exact ⟨_, (hy g).symm⟩
      | exact ⟨_, (hz g).symm⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, rfl⟩ := hv a
  obtain ⟨h, rfl⟩ := hv b
  exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- In this situation the first two sides of the face `v x y` are lifts of different edges. -/
theorem label_fst_ne_snd (hA : IsCorner T.label v x y) (hB : IsCorner T.label x v z)
    (h1x : g₁ • x = z) (h1y : g₁ • y = v) : T.label s(v, x) ≠ T.label s(x, y) := by
  have := T.isFareyAction
  intro h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hA.2.1
  have hxy : T.label s(x, y) = some i := h ▸ hi
  obtain ⟨g, ⟨gv, gx⟩ | ⟨gv, gx⟩⟩ := T.exists_smul_eq_mk hi hxy
  · have gy : g • y = v := by
      have h1 := isCorner_smul T.label_smul g hA
      rw [gv, gx] at h1
      exact h1.eq_thd hA.rotate
    exact hA.ne_fst_snd (eq_of_smul_cycle gv gx gy)
  · -- the element fixes `x` and carries the face `x v z` to the face `x y v`
    have gz : g • z = v := by
      have h1 := isCorner_smul T.label_smul g hB
      rw [gv, gx] at h1
      exact h1.eq_thd hA.rotate
    have hvz : T.label s(v, z) = some i := by
      rw [← hxy, ← T.label_smul_mk g₁ x y, h1x, h1y, Sym2.eq_swap]
    have hyv : T.label s(y, v) = some i := by
      rw [← hvz, ← T.label_smul_mk g v z, gv, gz]
    exact T.not_label_three_sides hA.1 hi hxy hyv

/-- In this situation the triangulation has three edges, the sides of the face `v x y`. -/
theorem card_eq_three_of_corner (hA : IsCorner T.label v x y) (hB : IsCorner T.label x v z)
    (h1x : g₁ • x = z) (h1y : g₁ • y = v) (h2y : g₂ • y = x) (h2v : g₂ • v = z) :
    Nat.card ι = 3 := by
  have := T.isFareyAction
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hA.2.1
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hA.2.2.1
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hA.2.2.2
  -- the faces across the other two sides of `v x y`
  have hB₁ : IsCorner T.label y x (g₁⁻¹ • x) := by
    have h := isCorner_smul T.label_smul g₁⁻¹ hB.rotate
    rwa [← h1x, ← h1y, inv_smul_smul, inv_smul_smul] at h
  have hB₂ : IsCorner T.label v y (g₂⁻¹ • v) := by
    have h := isCorner_smul T.label_smul g₂⁻¹ hB.rotate.rotate
    rwa [← h2v, ← h2y, inv_smul_smul, inv_smul_smul] at h
  have hij : i ≠ j := fun h => label_fst_ne_snd hA hB h1x h1y (by rw [hi, hj, h])
  have hjk : j ≠ k := fun h => label_fst_ne_snd (g₁ := g₁⁻¹ * g₂) hA.rotate hB₁
    (by rw [mul_smul, h2y]) (by rw [mul_smul, h2v, ← h1x, inv_smul_smul]) (by rw [hj, hk, h])
  have hki : k ≠ i := fun h => label_fst_ne_snd (g₁ := g₂⁻¹) hA.rotate.rotate hB₂ rfl
    (by rw [← h2y, inv_smul_smul]) (by rw [hk, hi, h])
  -- every edge is one of the three sides
  have hall : ∀ m : ι, m = i ∨ m = j ∨ m = k := by
    have hj' : T.label s(v, z) = some j := by
      rw [← hj, ← T.label_smul_mk g₁ x y, h1x, h1y, Sym2.eq_swap]
    have hk' : T.label s(z, x) = some k := by
      rw [← hk, ← T.label_smul_mk g₂ y v, h2y, h2v, Sym2.eq_swap]
    have hi' : T.label s(x, v) = some i := by rw [Sym2.eq_swap, hi]
    have hcor : ∀ a b c : C, IsCorner T.label a b c →
        T.label s(a, b) = some i ∨ T.label s(a, b) = some j ∨ T.label s(a, b) = some k := by
      intro a b c hc
      obtain ⟨g, hg⟩ := exists_smul_eq_corner hA hB h1x h1y h2y h2v hc
      rcases hg with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
        ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rw [T.label_smul_mk]
      · exact Or.inl hi
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hk)
      · exact Or.inl hi'
      · exact Or.inr (Or.inl hj')
      · exact Or.inr (Or.inr hk')
    intro m
    obtain ⟨s, hs⟩ := T.exists_label_eq m
    induction s using Sym2.ind with
    | _ a b =>
      obtain ⟨c, hc | hc⟩ := T.isLabelling.exists_isCorner_of_isSome (a := a) (b := b)
        (by rw [hs]; rfl)
      · have h := hcor a b c hc
        rw [hs] at h
        simpa only [Option.some.injEq] using h
      · have h := hcor b a c hc
        rw [Sym2.eq_swap, hs] at h
        simpa only [Option.some.injEq] using h
  have hbij : Function.Bijective ![i, j, k] := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd hab hij
        | exact absurd hab hij.symm
        | exact absurd hab hjk
        | exact absurd hab hjk.symm
        | exact absurd hab hki
        | exact absurd hab hki.symm
    · intro m
      rcases hall m with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-! ### The mapping classes that fix a triangulation -/

/-- A symmetry of the Farey set that fixes a triangulation and is not a lift of the trivial mapping
class exchanges the two ends of any lifted edge, after an element of the fundamental group. -/
theorem exists_apply_eq_of_smul_eq {φ : orderNormalizer G C} (h : φ • T = T)
    (hφ : φ ∉ deckSymmetries G C) {v x : C} (he : T.IsEdge s(v, x)) :
    ∃ ψ : orderNormalizer G C, (ψ : MappingClassGroup G C) = φ ∧ ψ • T = T ∧
      (ψ : Equiv.Perm C) v = x ∧ (ψ : Equiv.Perm C) x = v := by
  have := T.isFareyAction
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨g, hg⟩ := T.exists_smul_eq_mk hi ((label_apply_of_smul_eq h v x).trans hi)
  have hd : (smulPerm g : orderNormalizer G C) ∈ deckSymmetries G C :=
    mem_deckSymmetries.2 ⟨g, fun _ => rfl⟩
  have hψ : ((smulPerm g : orderNormalizer G C)⁻¹ * φ) • T = T := by
    rw [mul_smul, h, inv_smul_eq_iff, smulPerm_smul]
  have happ : ∀ c : C, (((smulPerm g : orderNormalizer G C)⁻¹ * φ : orderNormalizer G C) :
      Equiv.Perm C) c = g⁻¹ • (φ : Equiv.Perm C) c := fun c => rfl
  rcases hg with ⟨gv, gx⟩ | ⟨gv, gx⟩
  · have h1 := eq_one_of_smul_eq_of_apply_eq hψ he (by rw [happ, ← gv, inv_smul_smul])
      (by rw [happ, ← gx, inv_smul_smul])
    exact absurd (inv_mul_eq_one.1 h1 ▸ hd) hφ
  · refine ⟨_, ?_, hψ, by rw [happ, ← gx, inv_smul_smul], by rw [happ, ← gv, inv_smul_smul]⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff _).2 hd, inv_one,
      one_mul]

/-- At most one mapping class other than the identity fixes a triangulation. -/
theorem eq_of_smul_eq_of_ne_one {φ χ : MappingClassGroup G C} (hφ : φ • T = T) (hχ : χ • T = T)
    (h1 : φ ≠ 1) (h2 : χ ≠ 1) : φ = χ := by
  induction φ using QuotientGroup.induction_on with
  | _ φ =>
    induction χ using QuotientGroup.induction_on with
    | _ χ =>
      obtain ⟨v, x, y, hA⟩ := T.isLabelling.exists_isCorner
      obtain ⟨α, ha, hα, av, ax⟩ := exists_apply_eq_of_smul_eq hφ
        (fun h => h1 ((QuotientGroup.eq_one_iff _).2 h)) hA.2.1
      obtain ⟨β, hb, hβ, bv, bx⟩ := exists_apply_eq_of_smul_eq hχ
        (fun h => h2 ((QuotientGroup.eq_one_iff _).2 h)) hA.2.1
      have h : α⁻¹ * β = 1 := by
        refine eq_one_of_smul_eq_of_apply_eq ?_ hA.2.1 ?_ ?_
        · rw [mul_smul, hβ, inv_smul_eq_iff, hα]
        · change (α : Equiv.Perm C).symm ((β : Equiv.Perm C) v) = v
          rw [bv, ← av, Equiv.symm_apply_apply]
        · change (α : Equiv.Perm C).symm ((β : Equiv.Perm C) x) = x
          rw [bx, ← ax, Equiv.symm_apply_apply]
      rw [← ha, ← hb, inv_mul_eq_one.1 h]

/-- The mapping classes that fix a triangulation commute with all mapping classes. -/
theorem commute_of_smul_eq {φ : MappingClassGroup G C} (h : φ • T = T)
    (ψ : MappingClassGroup G C) : Commute φ ψ := by
  by_cases h1 : φ = 1
  · rw [h1]
    exact Commute.one_left ψ
  have h2 : (ψ * φ * ψ⁻¹) • T = T := by
    induction φ using QuotientGroup.induction_on with
    | _ φ =>
      have h3 : (φ : MappingClassGroup G C) • ψ⁻¹ • T = ψ⁻¹ • T :=
        (smul_eq_iff_smul_eq T (ψ⁻¹ • T) φ).1 h
      rw [mul_smul, mul_smul, h3, smul_inv_smul]
  have h3 := eq_of_smul_eq_of_ne_one h h2 h1 fun h => h1 (by simpa using h)
  exact eq_mul_inv_iff_mul_eq.1 h3

/-- **The mapping classes act freely on the ideal triangulations of every surface but the torus
with one puncture.**  A symmetry of the Farey set that fixes an ideal triangulation with its
indexed edges is a lift of the trivial mapping class, or the triangulation has three edges and all
cusps are lifts of one puncture. -/
theorem mem_deckSymmetries_or_of_smul_eq {φ : orderNormalizer G C} (h : φ • T = T) :
    φ ∈ deckSymmetries G C ∨ Nat.card ι = 3 ∧ MulAction.IsPretransitive G C := by
  have := T.isFareyAction
  refine or_iff_not_imp_left.2 fun hφ => ?_
  obtain ⟨v, x, y, hA⟩ := T.isLabelling.exists_isCorner
  obtain ⟨ψ, -, hψ, hv, hx⟩ := exists_apply_eq_of_smul_eq h hφ hA.2.1
  have hB := isCorner_apply_of_smul_eq hψ hA
  rw [hv, hx] at hB
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hA.2.2.1
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hA.2.2.2
  have hj' := label_apply_of_smul_eq hψ x y
  have hk' := label_apply_of_smul_eq hψ y v
  rw [hx, hj] at hj'
  rw [hv, hk] at hk'
  -- no element of the group exchanges `v` and `x`
  have hne : ∀ k : G, k • v = x → k • x = v → False := fun k h1 h2 =>
    hA.ne_fst_snd (eq_of_smul_eq_of_smul_eq h1 h2)
  obtain ⟨g₁, ⟨g1x, g1y⟩ | ⟨g1x, g1y⟩⟩ := T.exists_smul_eq_mk hj hj'
  · have h2 := isCorner_smul T.label_smul g₁ hA.rotate
    rw [g1x, g1y] at h2
    exact (hne g₁ (h2.eq_thd hB.rotate) g1x).elim
  obtain ⟨g₂, ⟨g2y, g2v⟩ | ⟨g2y, g2v⟩⟩ := T.exists_smul_eq_mk hk hk'
  · have h2 := isCorner_smul T.label_smul g₂ hA.rotate.rotate
    rw [g2y, g2v] at h2
    exact (hne g₂ g2v (h2.eq_thd hB.rotate.rotate)).elim
  exact ⟨card_eq_three_of_corner hA hB g1x g1y g2y g2v,
    isPretransitive_of_corner hA hB g1x g1y g2y g2v⟩

/-- On every surface but the torus with one puncture, a pair of triangulations has at most one class
between two given objects of the modular groupoid. -/
theorem IsModularHom.unique_of_not_torus {T' : IdealTriangulation G p cusp ι}
    (h : ¬ (Nat.card ι = 3 ∧ MulAction.IsPretransitive G C)) {a b : modularGroupoid G p cusp ι}
    {f f' : a ⟶ b} (hf : T.IsModularHom T' f) (hf' : T.IsModularHom T' f') : f = f' :=
  hf.unique (fun _ hφ => (mem_deckSymmetries_or_of_smul_eq hφ).resolve_right h) hf'

end IdealTriangulation

/-- The class of a marked embedding and its composite with a mapping class depends only on the image
of the embedding and on the mapping class. -/
theorem MarkedEmbedding.hom_smul_eq_of_image_eq {S : Type*} [TopologicalSpace S] {G : Type*}
    {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E]
    [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {ι : Type*}
    {a : ModularClass G p cusp ι} {e e' : MarkedEmbedding a} (h : e.image = e'.image)
    (φ : MappingClassGroup G C) : e.hom (φ • e) = e'.hom (φ • e') := by
  obtain ⟨ψ, rfl⟩ := e.exists_smul_eq e'
  have hψ : ψ • e.image = e.image := h.symm
  rw [← mul_smul, ← (IdealTriangulation.commute_of_smul_eq hψ φ).eq, mul_smul, smul_hom_smul]

end FareySet
