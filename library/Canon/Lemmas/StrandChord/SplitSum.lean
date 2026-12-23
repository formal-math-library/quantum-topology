/-
Sums over the ways of splitting the chords of a chord diagram on strands into two parts.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.RingTheory.TensorProduct.Basic
import Canon.Lemmas.StrandChord.Erase
import Canon.Lemmas.StrandChord.Sliding

/-!
# Splitting the chords of a diagram into two parts

A splitting of a chord diagram is a set `C` of its chords together with the set of the other
chords; each part is a chord diagram on the same strands.  For a function `F` of two diagrams,
the sum of `F` over the splittings of a diagram is computed

* for the diagram of a valid raw chord set, as the sum over the splittings of the raw chord set
  (`Diagram.sum_powerset_chords_ofRaw`);
* for a stacked diagram, as the double sum over the splittings of the two factors
  (`Diagram.sum_powerset_chords_mul`);
* for the four diagrams of a four-term relation, where it satisfies the four-term relation as
  soon as `F` does in each of its two arguments (`Diagram.sum_powerset_chords_isFourTermQuad`):
  when the moving chord and the fixed chord fall into different parts, the moving end slides
  past the end point of the fixed chord without meeting anything, and otherwise the part that
  holds both carries a four-term relation.

The last section applies this to the tensor of the classes of the two parts in the algebra of
chord diagrams, and gives the linear form on the tensor square that counts the terms of a sum of
such tensors.
-/

namespace StrandChord

namespace Raw

variable {α M : Type*} [DecidableEq α] [AddCommMonoid M]

/-- A sum over the splittings of the union of two disjoint finite sets is the double sum over
the splittings of the two sets. -/
theorem sum_powerset_union_sdiff {U V : Finset α} (h : Disjoint U V)
    (G : Finset α → Finset α → M) :
    ∑ C ∈ (U ∪ V).powerset, G C ((U ∪ V) \ C) =
      ∑ A ∈ V.powerset, ∑ B ∈ U.powerset, G (B ∪ A) (U \ B ∪ V \ A) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun C => (C ∩ V, C ∩ U)) (fun p => p.2 ∪ p.1) ?_ ?_ ?_ ?_ ?_
  · intro C _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp h2) (Finset.mem_powerset.mp h1))
  · intro C hC
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hC)
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_powerset] at h1 h2
    have e1 : p.2 ∩ V = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left h2)
    have e2 : p.1 ∩ U = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left h1)
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, e1, e2,
      Finset.empty_union, Finset.union_empty, Finset.inter_eq_left.mpr h1,
      Finset.inter_eq_left.mpr h2]
  · intro C hC
    rw [Finset.mem_powerset] at hC
    have e1 : C ∩ U ∪ C ∩ V = C := by
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr hC
    have e2 : U \ (C ∩ U) ∪ V \ (C ∩ V) = (U ∪ V) \ C := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [e1, e2]

/-- A sum over the splittings of a finite set with one more element: the new element goes to
the second part or to the first. -/
theorem sum_powerset_insert_sdiff {S : Finset α} {c : α} (hc : c ∉ S)
    (G : Finset α → Finset α → M) :
    ∑ C ∈ (insert c S).powerset, G C (insert c S \ C) =
      ∑ C ∈ S.powerset, (G C (insert c (S \ C)) + G (insert c C) (S \ C)) := by
  rw [Finset.sum_powerset_insert hc, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.insert_sdiff_of_notMem _ fun h => hc (Finset.mem_powerset.mp hC h)]
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hc]

end Raw

namespace Diagram

variable {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommMonoid M]

/-- Renumbering a part of a valid raw chord set by the ranks of the whole set does not change
its diagram. -/
theorem ofRaw_image_rank {T C : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (hC : C ⊆ T) :
    ofRaw (C.image (Sym2.map (Raw.rank (Raw.points T)))) = ofRaw C :=
  ofRaw_image (hT.subset hC) (fun _ _ => rfl)
    (fun _ hx _ _ h1 h2 => Raw.rank_lt_rank (Raw.points_subset hC hx) h1 h2)

/-- A sum over the splittings of the chords of the diagram of a valid raw chord set is the sum
over the splittings of the raw chord set. -/
theorem sum_powerset_chords_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    (F : Diagram ι → Diagram ι → M) :
    ∑ C ∈ (ofRaw T).chords.powerset, F (ofRaw C) (ofRaw ((ofRaw T).chords \ C)) =
      ∑ C ∈ T.powerset, F (ofRaw C) (ofRaw (T \ C)) := by
  have hinj : Set.InjOn (Sym2.map (Raw.rank (Raw.points T))) (T : Set (Sym2 (ι × ℕ))) :=
    Raw.map_injOn (Raw.rank_injOn _)
  rw [chords_ofRaw_of_isValid hT, Raw.normalize, Finset.powerset_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_powerset] at hC
    rw [← Finset.image_sdiff_of_injOn hinj hC, ofRaw_image_rank hT hC,
      ofRaw_image_rank hT Finset.sdiff_subset]
  · intro C hC C' hC' h
    rw [Finset.mem_coe, Finset.mem_powerset] at hC hC'
    apply Finset.coe_injective
    have h' := congrArg (fun X : Finset (Sym2 (ι × ℕ)) => (X : Set (Sym2 (ι × ℕ)))) h
    simp only [Finset.coe_image] at h'
    exact (hinj.image_eq_image_iff (Finset.coe_subset.mpr hC) (Finset.coe_subset.mpr hC')).mp h'

/-- A sum over the splittings of the chords of a stacked diagram is the double sum over the
splittings of the two factors: the parts are the stackings of the parts. -/
theorem sum_powerset_chords_mul (D E : Diagram ι) (F : Diagram ι → Diagram ι → M) :
    ∑ C ∈ (D * E).chords.powerset, F (ofRaw C) (ofRaw ((D * E).chords \ C)) =
      ∑ A ∈ D.chords.powerset, ∑ B ∈ E.chords.powerset,
        F (ofRaw A * ofRaw B) (ofRaw (D.chords \ A) * ofRaw (E.chords \ B)) := by
  have hσ : Function.Injective (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + E.count x.1))) := by
    apply Sym2.map.injective
    intro x y hxy
    have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
    have h2 : x.2 + E.count x.1 = y.2 + E.count y.1 := (Prod.mk.inj hxy).2
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  have hdisj : Disjoint E.chords
      (D.chords.image (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)))) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc'
    induction d using Sym2.ind with
    | _ x y =>
      have hx : (x.1, x.2 + E.count x.1) ∈ Raw.points E.chords :=
        Raw.mem_points.mpr ⟨_, hc, by rw [Sym2.map_mk]; exact Sym2.mem_mk_left _ _⟩
      have := (E.mem_points_iff _ _).mp hx
      omega
  have hlt : ∀ B ⊆ E.chords, ∀ z ∈ Raw.points B, z.2 < E.count z.1 := fun B hB z hz =>
    (E.mem_points_iff z.1 z.2).mp (Raw.points_subset hB hz)
  rw [chords_mul, Raw.sum_powerset_union_sdiff hdisj (fun X Y => F (ofRaw X) (ofRaw Y)),
    Finset.powerset_image, Finset.sum_image (Finset.image_injective hσ).injOn]
  refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mem_powerset] at hA hB
  rw [← Finset.image_sdiff _ _ hσ,
    ofRaw_union_image_add (D.isValid_chords.subset hA) (E.isValid_chords.subset hB) E.count
      (hlt B hB),
    ofRaw_union_image_add (D.isValid_chords.subset Finset.sdiff_subset)
      (E.isValid_chords.subset Finset.sdiff_subset) E.count (hlt _ Finset.sdiff_subset)]

/-- A new chord from a point `X` to the place just below a height that is not in use on its
strand gives the same diagram as the chord from `X` to the place just above it.  Here the
heights of the given end points are `2` modulo `4`, and so is the height of `P`, which is not
one of them; the height of `X` is divisible by `4`. -/
theorem ofRaw_insert_pred_eq_succ {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (hmod : ∀ z ∈ Raw.points S, z.2 % 4 = 2) {X P : ι × ℕ} (hX : X.2 % 4 = 0)
    (hP2 : P.2 % 4 = 2) (hP : P ∉ Raw.points S) :
    ofRaw (insert s(X, (P.1, P.2 - 1)) S) = ofRaw (insert s(X, (P.1, P.2 + 1)) S) := by
  have h := ofRaw_insert_move hS hmod X.1 P.1 (H := X.2) (m := P.2 - 1) hX (by omega)
    (by rwa [show P.2 - 1 + 1 = P.2 by omega])
  rwa [show P.2 - 1 + 2 = P.2 + 1 by omega] at h

/-- The sums over the splittings of the four diagrams of a four-term quadruple satisfy the
four-term relation, for a function `F` of two diagrams that satisfies the four-term relations
in each of its two arguments. -/
theorem sum_powerset_chords_isFourTermQuad (F : Diagram ι → Diagram ι → M)
    (h1 : ∀ T : Fin 4 → Diagram ι, IsFourTermQuad T → ∀ Y : Diagram ι,
      F (T 0) Y + F (T 2) Y = F (T 1) Y + F (T 3) Y)
    (h2 : ∀ T : Fin 4 → Diagram ι, IsFourTermQuad T → ∀ Y : Diagram ι,
      F Y (T 0) + F Y (T 2) = F Y (T 1) + F Y (T 3))
    {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    ∑ C ∈ (T 0).chords.powerset, F (ofRaw C) (ofRaw ((T 0).chords \ C)) +
        ∑ C ∈ (T 2).chords.powerset, F (ofRaw C) (ofRaw ((T 2).chords \ C)) =
      ∑ C ∈ (T 1).chords.powerset, F (ofRaw C) (ofRaw ((T 1).chords \ C)) +
        ∑ C ∈ (T 3).chords.powerset, F (ofRaw C) (ofRaw ((T 3).chords \ C)) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP2 : P.2 % 4 = 2 := hmod P (Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩)
  have hQ2 : Q.2 % 4 = 2 := hmod Q (Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩)
  have key : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      ∑ C ∈ (ofRaw (insert s(X, Y) S)).chords.powerset,
          F (ofRaw C) (ofRaw ((ofRaw (insert s(X, Y) S)).chords \ C)) =
        ∑ C ∈ S.powerset, (F (ofRaw C) (ofRaw (insert s(X, Y) (S \ C))) +
          F (ofRaw (insert s(X, Y) C)) (ofRaw (S \ C))) := by
    intro Y hY
    have hXS : s(X, Y) ∉ S := by
      intro h
      have := hmod X (Raw.mem_points.mpr ⟨_, h, Sym2.mem_mk_left X Y⟩)
      omega
    rw [sum_powerset_chords_ofRaw (isValid_insert_of_mod hS hmod hX hY),
      Raw.sum_powerset_insert_sdiff hXS (fun A B => F (ofRaw A) (ofRaw B))]
  have hnot : ∀ C ⊆ S, s(P, Q) ∉ C → P ∉ Raw.points C ∧ Q ∉ Raw.points C := by
    intro C hC hPQC
    constructor
    · intro h
      obtain ⟨c, hc, hPc⟩ := Raw.mem_points.mp h
      exact hPQC (hS.eq_of_mem (hC hc) hPQ hPc (Sym2.mem_mk_left P Q) ▸ hc)
    · intro h
      obtain ⟨c, hc, hQc⟩ := Raw.mem_points.mp h
      exact hPQC (hS.eq_of_mem (hC hc) hPQ hQc (Sym2.mem_mk_right P Q) ▸ hc)
  have e0 : rawFourTerm S P Q X 0 = ofRaw (insert s(X, (P.1, P.2 - 1)) S) := rfl
  have e1 : rawFourTerm S P Q X 1 = ofRaw (insert s(X, (P.1, P.2 + 1)) S) := rfl
  have e2 : rawFourTerm S P Q X 2 = ofRaw (insert s(X, (Q.1, Q.2 - 1)) S) := rfl
  have e3 : rawFourTerm S P Q X 3 = ofRaw (insert s(X, (Q.1, Q.2 + 1)) S) := rfl
  rw [e0, e1, e2, e3, key _ (by simp only; omega), key _ (by simp only; omega),
    key _ (by simp only; omega), key _ (by simp only; omega), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_powerset] at hC
  have hmodC : ∀ C' ⊆ S, ∀ z ∈ Raw.points C', z.2 % 4 = 2 := fun C' hC' z hz =>
    hmod z (Raw.points_subset hC' hz)
  by_cases hPQC : s(P, Q) ∈ C
  · obtain ⟨hP, hQ⟩ := hnot (S \ C) Finset.sdiff_subset
      fun h => (Finset.mem_sdiff.mp h).2 hPQC
    have hv := hS.subset (Finset.sdiff_subset (s := S) (t := C))
    have hm := hmodC (S \ C) Finset.sdiff_subset
    have hq := h1 (rawFourTerm C P Q X)
      ⟨C, P, Q, X, hS.subset hC, hmodC C hC, hPQC, hX, rfl⟩ (ofRaw (S \ C))
    rw [ofRaw_insert_pred_eq_succ hv hm hX hP2 hP, ofRaw_insert_pred_eq_succ hv hm hX hQ2 hQ]
    exact (add_add_add_comm _ _ _ _).trans
      ((congrArg (_ + ·) hq).trans (add_add_add_comm _ _ _ _))
  · obtain ⟨hP, hQ⟩ := hnot C hC hPQC
    have hv := hS.subset hC
    have hm := hmodC C hC
    have hq := h2 (rawFourTerm (S \ C) P Q X)
      ⟨S \ C, P, Q, X, hS.subset Finset.sdiff_subset, hmodC (S \ C) Finset.sdiff_subset,
        Finset.mem_sdiff.mpr ⟨hPQ, hPQC⟩, hX, rfl⟩ (ofRaw C)
    rw [ofRaw_insert_pred_eq_succ hv hm hX hP2 hP, ofRaw_insert_pred_eq_succ hv hm hX hQ2 hQ]
    exact (add_add_add_comm _ _ _ _).trans
      ((congrArg (· + _) hq).trans (add_add_add_comm _ _ _ _))

end Diagram

namespace ChordAlgebra

open Diagram TensorProduct

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The tensors of the classes of the two parts, summed over the splittings of each of the four
diagrams of a four-term quadruple, satisfy the four-term relation in the tensor square of the
algebra of chord diagrams. -/
theorem sum_tmul_of_isFourTermQuad {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    ∑ C ∈ (T 0).chords.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw ((T 0).chords \ C)) +
        ∑ C ∈ (T 2).chords.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw ((T 2).chords \ C)) =
      ∑ C ∈ (T 1).chords.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw ((T 1).chords \ C)) +
        ∑ C ∈ (T 3).chords.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw ((T 3).chords \ C)) :=
  sum_powerset_chords_isFourTermQuad (fun X Y => of R ι X ⊗ₜ[R] of R ι Y)
    (fun _ hU Y => by rw [← add_tmul, ← add_tmul, of_isFourTermQuad R hU])
    (fun _ hU Y => by rw [← tmul_add, ← tmul_add, of_isFourTermQuad R hU]) hT

variable (ι) in
/-- The algebra map from the tensor square of the algebra of chord diagrams to the scalars
that sends the tensor of the classes of two diagrams to `1`. -/
noncomputable def augmentationSq : ChordAlgebra R ι ⊗[R] ChordAlgebra R ι →ₐ[R] R :=
  (Algebra.TensorProduct.lmul' R).comp
    (Algebra.TensorProduct.map (augmentation R ι) (augmentation R ι))

/-- The value of `augmentationSq` on the tensor of the classes of two diagrams. -/
theorem augmentationSq_tmul_of (D E : Diagram ι) :
    augmentationSq R ι (of R ι D ⊗ₜ[R] of R ι E) = 1 := by
  show Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map (augmentation R ι)
    (augmentation R ι) (of R ι D ⊗ₜ[R] of R ι E)) = 1
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, augmentation_of,
    augmentation_of, mul_one]

end ChordAlgebra

end StrandChord
