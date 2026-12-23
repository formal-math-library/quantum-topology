/-
Disc links of the vertices of a patterned complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

/-!
# Disc links

The link of a vertex of a patterned complex has a point for every edge end, a side for every
corner of a region and a triangle for every cell vertex there. If each link has a free side and
the points less the sides plus the triangles of all links are the vertices, then the links are
discs as seen by homology mod 2: a closed cochain on the sides has a potential on the points.

## Main definitions

* `PatternedComplex.endSetoid`, `PatternedComplex.cornerSetoid`: the darts giving one end of an
  edge at their tails, and one corner at their tails.
* `PatternedComplex.HasDiscLinks`: the count saying that the links are discs.

## Main results

* `PatternedComplex.HasDiscLinks.exists_potential`: closed cochains of the links are exact.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- The darts whose tails are one end of an edge of the complex. -/
def endSetoid : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e => C.kind d = .glued ∧ e = C.flip (C.glue d)

/-- The darts that follow one corner of a region of the complex. -/
def cornerSetoid : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e => C.kind d = .glued ∧ e = C.next (C.glue d)

/-- The links of the vertices are discs: each meets the boundary, and the ends of edges less the
corners plus the cell vertices are as many as the vertices. -/
structure HasDiscLinks : Prop where
  /-- Every vertex is on the boundary. -/
  exists_free : ∀ d, ∃ e, C.vertexSetoid d e ∧ C.kind e ≠ .glued
  /-- The Euler characteristics of the links add up to the number of the vertices. -/
  card_eq : Nat.card (Quotient C.endSetoid) + Nat.card (Quotient (Perm.SameCycle.setoid C.rot)) =
    Nat.card (Quotient C.vertexSetoid) + Nat.card (Quotient C.cornerSetoid)

variable {C}

/-- The mate of a corner along a glued region is glued. -/
theorem kind_next_glue {d : Fin C.size} (h : C.kind d = .glued) :
    C.kind (C.next (C.glue d)) = .glued := by
  rw [next_apply, C.kind_next, C.kind_glue, h]

/-- Taking the mate of a corner twice returns. -/
theorem next_glue_next_glue {d : Fin C.size} (h : C.kind d = .glued) :
    C.next (C.glue (C.next (C.glue d))) = d := by
  have := C.next_glue_next (C.glue d) (by rw [C.kind_glue, h])
  rwa [C.glue_glue] at this

/-- The end before a corner, seen from the other side. -/
theorem flip_glue_next_glue {d : Fin C.size} (h : C.kind d = .glued) :
    C.flip (C.glue (C.next (C.glue d))) = C.rot⁻¹ d := by
  rw [eq_comm, Perm.inv_eq_iff_eq]
  exact (next_glue_next_glue h).symm

/-- A glued dart and the mate of its corner differ. -/
theorem next_glue_ne {d : Fin C.size} (h : C.kind d = .glued) : C.next (C.glue d) ≠ d :=
  fun e => C.glue_not_sameCycle d h
    (Perm.SameCycle.symm ⟨1, by simpa [next] using e⟩)

/-- A corner has at most two darts. -/
theorem cornerSetoid_iff {d e : Fin C.size} :
    C.cornerSetoid d e ↔ e = d ∨ (C.kind d = .glued ∧ e = C.next (C.glue d)) := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨hk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨kind_next_glue hk, (next_glue_next_glue hk).symm⟩
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | ⟨hk, rfl⟩
      · exact ih'
      · rcases ih' with rfl | ⟨_, rfl⟩
        · exact Or.inr ⟨hk, rfl⟩
        · exact Or.inl (next_glue_next_glue hk)
  · rintro (rfl | h)
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ h

/-- The three darts at a corner of a cell. -/
theorem sameCycle_rot_iff {d e : Fin C.size} :
    C.rot.SameCycle d e ↔ e = d ∨ e = C.rot d ∨ e = C.rot (C.rot d) := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with e | e | e <;> simp [e, C.rot_rot_rot]
  · rintro (rfl | rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rw [zpow_ofNat, pow_two]; rfl⟩

/-- The inverse of the rotation is its square. -/
theorem rot_inv_apply (d : Fin C.size) : C.rot⁻¹ d = C.rot (C.rot d) := by
  rw [Perm.inv_eq_iff_eq, C.rot_rot_rot]

/-- The coboundary from the edge ends to the corners. -/
noncomputable def endCoboundary :
    (Quotient C.endSetoid → ZMod 2) →ₗ[ZMod 2] (Quotient C.cornerSetoid → ZMod 2) where
  toFun g := Quotient.lift (fun d => g ⟦d⟧ + g ⟦C.rot⁻¹ d⟧) fun d e (h : C.cornerSetoid d e) => by
    rcases cornerSetoid_iff.1 h with rfl | ⟨hk, rfl⟩
    · rfl
    · have h1 : (⟦C.next (C.glue d)⟧ : Quotient C.endSetoid) = ⟦C.rot⁻¹ d⟧ := by
        rw [← flip_glue_next_glue hk]
        exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨kind_next_glue hk, rfl⟩)
      have h2 : (⟦C.rot⁻¹ (C.next (C.glue d))⟧ : Quotient C.endSetoid) = ⟦d⟧ := by
        rw [next_apply, Perm.inv_def, Equiv.symm_apply_apply]
        exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩)).symm
      rw [h1, h2, add_comm]
  map_add' g g' := by
    funext q
    induction q using Quotient.ind with
    | _ d => simp only [Pi.add_apply, Quotient.lift_mk]; ring
  map_smul' a g := by
    funext q
    induction q using Quotient.ind with
    | _ d => simp only [Pi.smul_apply, Quotient.lift_mk, smul_eq_mul, RingHom.id_apply]; ring

/-- The coboundary from the corners to the cell vertices. -/
noncomputable def cornerCoboundary :
    (Quotient C.cornerSetoid → ZMod 2) →ₗ[ZMod 2]
      (Quotient (Perm.SameCycle.setoid C.rot) → ZMod 2) where
  toFun z := Quotient.lift
    (fun d => z ⟦d⟧ + z ⟦C.rot d⟧ + z ⟦C.rot (C.rot d)⟧) fun d e (h : C.rot.SameCycle d e) => by
    rcases sameCycle_rot_iff.1 h with rfl | rfl | rfl <;> simp only [C.rot_rot_rot] <;> ring
  map_add' z z' := by
    funext q
    induction q using Quotient.ind with
    | _ d => simp only [Pi.add_apply, Quotient.lift_mk]; ring
  map_smul' a z := by
    funext q
    induction q using Quotient.ind with
    | _ d => simp only [Pi.smul_apply, Quotient.lift_mk, smul_eq_mul, RingHom.id_apply]; ring

/-- **The coboundary to the cell vertices is onto**, as every vertex is on the boundary. -/
theorem range_cornerCoboundary (hC : ∀ d, ∃ e, C.vertexSetoid d e ∧ C.kind e ≠ .glued) :
    LinearMap.range (cornerCoboundary (C := C)) = ⊤ := by
  classical
  have : Fintype (Quotient (Perm.SameCycle.setoid C.rot)) := Fintype.ofFinite _
  let ind : Fin C.size → (Quotient (Perm.SameCycle.setoid C.rot) → ZMod 2) := fun d =>
    Pi.single ⟦d⟧ 1
  let U : Fin C.size → Prop := fun d => ind d ∈ LinearMap.range (cornerCoboundary (C := C))
  have himg : ∀ d x, cornerCoboundary (Pi.single (⟦d⟧ : Quotient C.cornerSetoid) 1) ⟦x⟧ =
      ind d ⟦x⟧ + if C.kind d = .glued then ind (C.next (C.glue d)) ⟦x⟧ else 0 := by
    intro d x
    have hsingle : ∀ y, (Pi.single (M := fun _ : Quotient C.cornerSetoid => ZMod 2) ⟦d⟧ 1) ⟦y⟧ =
        (if y = d then (1 : ZMod 2) else 0) +
          if C.kind d = .glued ∧ y = C.next (C.glue d) then 1 else 0 := by
      intro y
      rw [Pi.single_apply]
      have hiff : (⟦y⟧ : Quotient C.cornerSetoid) = ⟦d⟧ ↔
          y = d ∨ (C.kind d = .glued ∧ y = C.next (C.glue d)) :=
        ⟨fun h => cornerSetoid_iff.1 (Setoid.symm' _ (Quotient.exact h)),
          fun h => Quotient.sound (Setoid.symm' _ (cornerSetoid_iff.2 h))⟩
      by_cases h1 : y = d
      · rw [if_pos (hiff.2 (Or.inl h1)), if_pos h1,
          if_neg fun h => next_glue_ne h.1 (h.2.symm.trans h1), add_zero]
      · simp only [hiff, h1, false_or, if_false, zero_add]
    have hsum : ∀ c : Fin C.size, ind c ⟦x⟧ = (if x = c then (1 : ZMod 2) else 0) +
        (if C.rot x = c then 1 else 0) + if C.rot (C.rot x) = c then 1 else 0 := by
      intro c
      simp only [ind, Pi.single_apply]
      have hiff : (⟦x⟧ : Quotient (Perm.SameCycle.setoid C.rot)) = ⟦c⟧ ↔
          x = c ∨ C.rot x = c ∨ C.rot (C.rot x) = c := by
        rw [Quotient.eq]
        show C.rot.SameCycle x c ↔ _
        rw [sameCycle_rot_iff]
        simp only [eq_comm (a := c)]
      have h1 : C.rot x ≠ x := C.rot_ne x
      have h2 : C.rot (C.rot x) ≠ x := fun e => by
        have := congrArg C.rot e
        rw [C.rot_rot_rot] at this
        exact h1 this.symm
      have h3 : C.rot (C.rot x) ≠ C.rot x := C.rot_ne _
      simp only [hiff]
      by_cases a : x = c
      · subst a; simp [h1, h2]
      by_cases b : C.rot x = c
      · subst b; simp [h3, Ne.symm h1]
      simp [a, b]
    simp only [cornerCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Quotient.lift_mk]
    rw [hsingle, hsingle, hsingle, hsum]
    by_cases hk : C.kind d = .glued
    · rw [if_pos hk, hsum]
      simp only [hk, true_and]
      ring
    · simp only [hk, false_and, if_false]
      ring
  have hfree : ∀ d, C.kind d ≠ .glued → U d := by
    intro d hd
    refine ⟨Pi.single ⟦d⟧ 1, funext fun q => ?_⟩
    induction q using Quotient.ind with
    | _ x => rw [himg, if_neg hd, add_zero]
  have hglue : ∀ d, C.kind d = .glued → (U d ↔ U (C.next (C.glue d))) := by
    intro d hd
    have hsum : ind d + ind (C.next (C.glue d)) ∈ LinearMap.range (cornerCoboundary (C := C)) :=
      ⟨Pi.single ⟦d⟧ 1, funext fun q => by
        induction q using Quotient.ind with
        | _ x => rw [himg, if_pos hd]; rfl⟩
    exact ⟨fun h => (Submodule.add_mem_iff_right _ h).1 hsum,
      fun h => (Submodule.add_mem_iff_left _ h).1 hsum⟩
  have hrot : ∀ d, ind (C.rot d) = ind d := fun d => by
    simp only [ind]
    rw [show (⟦C.rot d⟧ : Quotient (Perm.SameCycle.setoid C.rot)) = ⟦d⟧ from
      Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)]
  have hU : ∀ d e, C.vertexSetoid d e → (U d ↔ U e) := by
    intro d e h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | ⟨hk, rfl⟩
      · simp only [U, hrot]
      · exact hglue a hk
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine Submodule.eq_top_iff'.2 fun f => ?_
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun q _ => ?_
  induction q using Quotient.ind with
  | _ d =>
    obtain ⟨e, hde, he⟩ := hC d
    have h1 : ind d ∈ LinearMap.range (cornerCoboundary (C := C)) := (hU d e hde).2 (hfree e he)
    have : (Pi.single ⟦d⟧ (f ⟦d⟧) : Quotient (Perm.SameCycle.setoid C.rot) → ZMod 2) =
        f ⟦d⟧ • ind d := by
      simp only [ind, ← Pi.single_smul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ h1

/-- A cochain on the edge ends without coboundary is one on the vertices. -/
theorem finrank_ker_endCoboundary_le :
    Module.finrank (ZMod 2) (LinearMap.ker (endCoboundary (C := C))) ≤
      Nat.card (Quotient C.vertexSetoid) := by
  classical
  have : Fintype (Quotient C.vertexSetoid) := Fintype.ofFinite _
  have hinv : ∀ g : LinearMap.ker (endCoboundary (C := C)), ∀ d e, C.vertexSetoid d e →
      g.1 ⟦d⟧ = g.1 ⟦e⟧ := by
    intro g d e h
    have h0 : ∀ x, g.1 ⟦x⟧ = g.1 ⟦C.rot⁻¹ x⟧ := fun x => by
      have := congrFun (LinearMap.mem_ker.1 g.2) ⟦x⟧
      exact CharTwo.add_eq_zero.1 this
    induction h with
    | rel a b hab =>
      rcases hab with rfl | ⟨hk, rfl⟩
      · rw [h0 (C.rot a), Perm.inv_def, Equiv.symm_apply_apply]
      · rw [h0 (C.next (C.glue a)), next_apply, Perm.inv_def, Equiv.symm_apply_apply]
        exact congrArg g.1 (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let φ : LinearMap.ker (endCoboundary (C := C)) →ₗ[ZMod 2]
      (Quotient C.vertexSetoid → ZMod 2) :=
    { toFun := fun g => Quotient.lift (fun d => g.1 ⟦d⟧) (hinv g)
      map_add' := fun g g' => funext fun q => by induction q using Quotient.ind with | _ d => rfl
      map_smul' := fun a g => funext fun q => by induction q using Quotient.ind with | _ d => rfl }
  refine (LinearMap.finrank_le_finrank_of_injective (f := φ) fun g g' h =>
    Subtype.ext (funext fun q => ?_)).trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card])
  induction q using Quotient.ind with
  | _ d => exact congrFun h ⟦d⟧

/-- **Closed cochains of disc links are exact.** -/
theorem HasDiscLinks.exists_potential (hC : C.HasDiscLinks) {z : Fin C.size → ZMod 2}
    (hz : ∀ d, C.kind d = .glued → z (C.next (C.glue d)) = z d)
    (hcl : ∀ d, z d + z (C.rot d) + z (C.rot (C.rot d)) = 0) :
    ∃ g : Fin C.size → ZMod 2, (∀ d, C.kind d = .glued → g (C.flip (C.glue d)) = g d) ∧
      ∀ d, z d = g d + g (C.rot⁻¹ d) := by
  classical
  have : Fintype (Quotient C.endSetoid) := Fintype.ofFinite _
  have : Fintype (Quotient C.cornerSetoid) := Fintype.ofFinite _
  have : Fintype (Quotient (Perm.SameCycle.setoid C.rot)) := Fintype.ofFinite _
  have hle : LinearMap.range (endCoboundary (C := C)) ≤
      LinearMap.ker (cornerCoboundary (C := C)) := by
    rintro _ ⟨g, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun q => ?_)
    induction q using Quotient.ind with
    | _ d =>
      show (g ⟦d⟧ + g ⟦C.rot⁻¹ d⟧) + (g ⟦C.rot d⟧ + g ⟦C.rot⁻¹ (C.rot d)⟧) +
        (g ⟦C.rot (C.rot d)⟧ + g ⟦C.rot⁻¹ (C.rot (C.rot d))⟧) = 0
      simp only [rot_inv_apply, C.rot_rot_rot]
      generalize g ⟦d⟧ = a, g ⟦C.rot d⟧ = b, g ⟦C.rot (C.rot d)⟧ = c
      revert a b c
      decide
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker (cornerCoboundary (C := C))) ≤
      Module.finrank (ZMod 2) (LinearMap.range (endCoboundary (C := C))) := by
    have h0 := LinearMap.finrank_range_add_finrank_ker (endCoboundary (C := C))
    have h1 := LinearMap.finrank_range_add_finrank_ker (cornerCoboundary (C := C))
    rw [range_cornerCoboundary hC.exists_free, finrank_top] at h1
    simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h0 h1
    have := finrank_ker_endCoboundary_le (C := C)
    have := hC.card_eq
    omega
  let z' : Quotient C.cornerSetoid → ZMod 2 :=
    Quotient.lift z fun d e (h : C.cornerSetoid d e) => by
      rcases cornerSetoid_iff.1 h with rfl | ⟨hk, rfl⟩
      · rfl
      · exact (hz d hk).symm
  have hz' : z' ∈ LinearMap.ker (cornerCoboundary (C := C)) :=
    LinearMap.mem_ker.2 (funext fun q => by
      induction q using Quotient.ind with | _ d => exact hcl d)
  rw [← Submodule.eq_of_le_of_finrank_le hle hdim] at hz'
  obtain ⟨g, hg⟩ := hz'
  exact ⟨fun d => g ⟦d⟧,
    fun d hd => congrArg g (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hd, rfl⟩)).symm,
    fun d => (congrFun hg ⟦d⟧).symm⟩

end NormalSurfaces.Knottedness.PatternedComplex
