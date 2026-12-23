/-
Inverting a section of a sheaf of rings is a local property.
-/
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Inverting a section is local

The restriction from an open set `U` to an open subset `W` inverts a section `c` and nothing else
as soon as it does so on the members of a finite cover of `U`, and kills nothing more on their
pairwise intersections.

## Main results

* `ShortProofs.QuiverSheaf.inverts_of_cover`: the local criterion.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace ShortProofs.QuiverSheaf

variable {X : TopCat.{u}} (F : TopCat.Sheaf RingCat.{u} X)

/-- The restriction of sections, as a ring homomorphism. -/
abbrev res {U V : Opens X} (h : V ≤ U) :
    F.presheaf.obj (op U) →+* F.presheaf.obj (op V) :=
  (F.presheaf.map (homOfLE h).op).hom

/-- Restricting twice is restricting once. -/
theorem res_res {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) (a : F.presheaf.obj (op U)) :
    res F h' (res F h a) = res F (h'.trans h) a :=
  (ConcreteCategory.congr_hom (F.presheaf.map_comp (homOfLE h).op (homOfLE h').op) a).symm

/-- The restriction from `U` to `W` inverts `c` and nothing else. -/
def Inverts {U W : Opens X} (h : W ≤ U) (c : F.presheaf.obj (op U)) : Prop :=
  IsUnit (res F h c) ∧ (∀ y, ∃ (a : F.presheaf.obj (op U)) (n : ℕ),
    res F h a = res F h (c ^ n) * y) ∧ ∀ a, res F h a = 0 → ∃ n : ℕ, c ^ n * a = 0

variable {F}

/-- Sections that agree on the members of a cover are equal. -/
theorem eq_of_res_eq {κ : Type*} {V : κ → Opens X} {U : Opens X} (hV : ∀ i, V i ≤ U)
    (hcover : U ≤ ⨆ i, V i) {a b : F.presheaf.obj (op U)}
    (e : ∀ i, res F (hV i) a = res F (hV i) b) : a = b :=
  F.eq_of_locally_eq' V U (fun i => homOfLE (hV i)) hcover a b e

/-- Sections on the members of a cover that agree on the intersections come from one section. -/
theorem exists_res_eq {κ : Type*} {V : κ → Opens X} {U : Opens X} (hV : ∀ i, V i ≤ U)
    (hcover : U ≤ ⨆ i, V i) (s : ∀ i, F.presheaf.obj (op (V i)))
    (e : ∀ i j, res F (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
      res F (inf_le_right : V i ⊓ V j ≤ V j) (s j)) :
    ∃ a : F.presheaf.obj (op U), ∀ i, res F (hV i) a = s i :=
  (F.existsUnique_gluing' V U (fun i => homOfLE (hV i)) hcover s e).exists

/-- A section is invertible as soon as it is so on the members of a cover. -/
theorem isUnit_of_cover {κ : Type*} {V : κ → Opens X} {U : Opens X} (hV : ∀ i, V i ≤ U)
    (hcover : U ≤ ⨆ i, V i) {c : F.presheaf.obj (op U)}
    (h : ∀ i, IsUnit (res F (hV i) c)) : IsUnit c := by
  choose b hb hb' using fun i => isUnit_iff_exists.1 (h i)
  obtain ⟨d, hd⟩ := exists_res_eq hV hcover b fun i j => by
    refine left_inv_eq_right_inv (a := res F ((inf_le_left : V i ⊓ V j ≤ V i).trans (hV i)) c) ?_ ?_
    · rw [← res_res F (hV i) inf_le_left, ← map_mul, hb', map_one]
    · rw [← res_res F (hV j) (inf_le_right : V i ⊓ V j ≤ V j), ← map_mul, hb, map_one]
  exact isUnit_iff_exists.2 ⟨d,
    eq_of_res_eq hV hcover fun i => by rw [map_mul, hd, hb, map_one],
    eq_of_res_eq hV hcover fun i => by rw [map_mul, hd, hb', map_one]⟩

/-- **Inverting a section is local** on a finite cover. -/
theorem inverts_of_cover {κ : Type*} [Finite κ] {V : κ → Opens X} {U W : Opens X} (hW : W ≤ U)
    (c : F.presheaf.obj (op U)) (hV : ∀ i, V i ≤ U) (hcover : U ≤ ⨆ i, V i)
    (hi : ∀ i, Inverts F (inf_le_left : V i ⊓ W ≤ V i) (res F (hV i) c))
    (hij : ∀ i j (a : F.presheaf.obj (op (V i ⊓ V j))),
      res F (inf_le_left : V i ⊓ V j ⊓ W ≤ V i ⊓ V j) a = 0 →
        ∃ n : ℕ, res F (inf_le_left.trans (hV i)) c ^ n * a = 0) :
    Inverts F hW c := by
  classical
  have := Fintype.ofFinite κ
  have hWV : ∀ i, V i ⊓ W ≤ W := fun i => inf_le_right
  have hWcover : W ≤ ⨆ i, V i ⊓ W := fun x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (hW hx))
    exact Opens.mem_iSup.2 ⟨i, hi, hx⟩
  refine ⟨?_, fun y => ?_, fun a ha => ?_⟩
  · refine isUnit_of_cover hWV hWcover fun i => ?_
    have := (hi i).1
    rwa [res_res] at this ⊢
  · choose a n ha using fun i => (hi i).2.1 (res F (hWV i) y)
    obtain ⟨N, hN⟩ : ∃ N, ∀ i, n i ≤ N :=
      ⟨Finset.univ.sup n, fun i => Finset.le_sup (Finset.mem_univ i)⟩
    let a' : ∀ i, F.presheaf.obj (op (V i)) := fun i => res F (hV i) c ^ (N - n i) * a i
    have ha' : ∀ i, res F (inf_le_left : V i ⊓ W ≤ V i) (a' i) =
        res F ((hWV i).trans hW) (c ^ N) * res F (hWV i) y := fun i => by
      simp only [a']
      rw [map_mul, ha i, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel (hN i), ← map_pow,
        res_res]
    have hM : ∀ i j, ∃ m : ℕ, res F (inf_le_left.trans (hV i)) c ^ m *
        (res F (inf_le_left : V i ⊓ V j ≤ V i) (a' i) -
          res F (inf_le_right : V i ⊓ V j ≤ V j) (a' j)) = 0 := fun i j => by
      refine hij i j _ ?_
      have e := congrArg (res F (show V i ⊓ V j ⊓ W ≤ V i ⊓ W from
        inf_le_inf_right W inf_le_left)) (ha' i)
      have e' := congrArg (res F (show V i ⊓ V j ⊓ W ≤ V j ⊓ W from
        inf_le_inf_right W inf_le_right)) (ha' j)
      simp only [map_mul, res_res] at e e'
      rw [map_sub, res_res, res_res, sub_eq_zero]
      exact e.trans e'.symm
    choose m hm using hM
    obtain ⟨M, hM⟩ : ∃ M, ∀ i j, m i j ≤ M :=
      ⟨Finset.univ.sup fun p : κ × κ => m p.1 p.2, fun i j =>
        Finset.le_sup (f := fun p : κ × κ => m p.1 p.2) (Finset.mem_univ (i, j))⟩
    obtain ⟨b, hb⟩ := exists_res_eq hV hcover (fun i => res F (hV i) c ^ M * a' i) fun i j => by
      simp only [map_mul, map_pow, res_res]
      rw [← sub_eq_zero, ← mul_sub, ← Nat.sub_add_cancel (hM i j), pow_add, mul_assoc, hm, mul_zero]
    refine ⟨b, M + N, eq_of_res_eq hWV hWcover fun i => ?_⟩
    have e := congrArg (res F (inf_le_left : V i ⊓ W ≤ V i)) (hb i)
    rw [map_mul, ha', map_pow, res_res, res_res] at e
    rw [map_mul, res_res, res_res, e, ← mul_assoc, ← map_pow, ← map_mul, ← pow_add]
  · have hz : ∀ i, ∃ n : ℕ, res F (hV i) c ^ n * res F (hV i) a = 0 := fun i => by
      refine (hi i).2.2 _ ?_
      rw [res_res, ← res_res F hW (hWV i), ha, map_zero]
    choose n hn using hz
    refine ⟨Finset.univ.sup n, eq_of_res_eq hV hcover fun i => ?_⟩
    rw [map_mul, map_pow, map_zero,
      ← Nat.sub_add_cancel (Finset.le_sup (f := n) (Finset.mem_univ i)), pow_add, mul_assoc, hn,
      mul_zero]

end ShortProofs.QuiverSheaf

end
