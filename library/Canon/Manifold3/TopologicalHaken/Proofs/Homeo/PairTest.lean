/-
A computable test of certificates for homeomorphisms that carry one pattern onto another.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoSound

/-!
# Certificates of homeomorphisms of patterned spaces

A pattern in a listed complex of tetrahedra is a list of faces, given by their labels; its space
is `Manifold3.tetrahedraSpace (c.1, Γ)`.  A certificate of a homeomorphism carries one pattern onto
another if, for any four corners of one of its simplices, the points of the corners lie in a face
of the first pattern exactly when those of the other side lie in a face of the second.

## Main definitions and results

* `NormalSurfaces.Haken.keepsPattern`, `NormalSurfaces.Haken.pairTest`.
* `NormalSurfaces.Haken.primrec_pairTest`: the test is primitive recursive.
* `NormalSurfaces.Haken.exists_homeomorph_of_pairTest`: a passing certificate gives a
  homeomorphism that carries one pattern onto the other.
-/

open Set Function NormalSurface Manifold3 AbstractSimplicialComplex

namespace NormalSurfaces.Haken

/-- Any four corners of a simplex, repetitions allowed, lie in one face of the first pattern
exactly when they lie in one face of the second. -/
def keepsPattern (n n' : ℕ) (P P' Γ Δ L : List (List ℕ)) : Bool :=
  L.all fun l => l.all fun i => l.all fun j => l.all fun k => l.all fun o =>
    decide ((Γ.any fun e => liesIn n P e [i, j, k, o]) =
      Δ.any fun e => liesIn n' P' e [i, j, k, o])

/-- **The test of a certificate of a homeomorphism of patterned spaces**: a certificate of a
homeomorphism that keeps the patterns. -/
def pairTest (p q : (ℕ × List (List ℕ)) × List (List ℕ))
    (a : List (List ℕ) × List (List ℕ) × List (List ℕ) ×
      List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) : Bool :=
  homeoTest p.1 q.1 a && keepsPattern p.1.1 q.1.1 a.1 a.2.1 p.2 q.2 a.2.2.1

section Computability

open Primrec

variable {α : Type*} [Primcodable α] {n n' : α → ℕ} {P P' Γ Δ L : α → List (List ℕ)}

/-- Whether a face of a pattern holds four given points is primitive recursive. -/
theorem primrec_any_liesIn {i j k o : α → ℕ} (hn : Primrec n) (hP : Primrec P) (hΓ : Primrec Γ)
    (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) (ho : Primrec o) :
    Primrec fun x => (Γ x).any fun e => liesIn (n x) (P x) e [i x, j x, k x, o x] := by
  have hS : Primrec fun x => [i x, j x, k x, o x] :=
    list_cons.comp hi (list_cons.comp hj (list_cons.comp hk (list_cons.comp ho (const []))))
  exact primrec_list_any hΓ (primrec_liesIn (hn.comp fst) (hP.comp fst) snd (hS.comp fst)).to₂

/-- Keeping the patterns is primitive recursive. -/
theorem primrec_keepsPattern (hn : Primrec n) (hn' : Primrec n') (hP : Primrec P)
    (hP' : Primrec P') (hΓ : Primrec Γ) (hΔ : Primrec Δ) (hL : Primrec L) :
    Primrec fun x => keepsPattern (n x) (n' x) (P x) (P' x) (Γ x) (Δ x) (L x) := by
  have hx : Primrec fun z : ((((α × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp (fst.comp fst)))
  have hi : Primrec fun z : ((((α × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hj : Primrec fun z : ((((α × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2 :=
    snd.comp (fst.comp fst)
  have hk : Primrec fun z : ((((α × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hl : Primrec fun z : ((((α × List ℕ) × ℕ) × ℕ) × ℕ) => z.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have h4 := primrec_list_all hl (Primrec.eq.comp
    (primrec_any_liesIn (hn.comp hx) (hP.comp hx) (hΓ.comp hx) hi hj hk snd)
    (primrec_any_liesIn (hn'.comp hx) (hP'.comp hx) (hΔ.comp hx) hi hj hk snd)).decide.to₂
  have h3 := primrec_list_all (snd.comp (fst.comp fst) :
    Primrec fun z : (((α × List ℕ) × ℕ) × ℕ) => z.1.1.2) h4.to₂
  have h2 := primrec_list_all (snd.comp fst : Primrec fun z : ((α × List ℕ) × ℕ) => z.1.2) h3.to₂
  have h1 := primrec_list_all (snd : Primrec fun z : α × List ℕ => z.2) h2.to₂
  exact primrec_list_all hL h1.to₂

/-- **The test of patterned spaces is primitive recursive.** -/
theorem primrec_pairTest :
    Primrec fun x : (((ℕ × List (List ℕ)) × List (List ℕ)) ×
      ((ℕ × List (List ℕ)) × List (List ℕ))) × (List (List ℕ) × List (List ℕ) × List (List ℕ) ×
        List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) => pairTest x.1.1 x.1.2 x.2 :=
  Primrec.and.comp
    (primrec_homeoTest.comp (pair (pair (fst.comp (fst.comp fst)) (fst.comp (snd.comp fst))) snd))
    (primrec_keepsPattern (fst.comp (fst.comp (fst.comp fst))) (fst.comp (fst.comp (snd.comp fst)))
      (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (fst.comp fst))
      (snd.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp snd))))

end Computability

section Soundness

variable {n N : ℕ} {P : List (List ℕ)}

/-- A point with nonnegative weights lies in the face of some labels exactly when the points with
positive weight do. -/
theorem pointMap_eq_zero_outside_iff {x : Fin (N + 1) → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hT : ∀ j, x j ≠ 0 → 0 < totalNat P j) {S : List ℕ}
    (hS : ∀ j : ℕ, j ∈ S ↔ ∃ i, x i ≠ 0 ∧ (i : ℕ) = j) (e : List ℕ) :
    (∀ v : Fin (n + 1), (v : ℕ) ∉ e → pointMap n P N x v = 0) ↔ liesIn n P e S = true := by
  simp only [liesIn, List.all_eq_true, allBelow_iff, Bool.or_eq_true, decide_eq_true_iff,
    List.idxOf_lt_length_iff, pointMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hnn : ∀ (v : Fin (n + 1)) j, 0 ≤ x j * PLEncoding.point n P j v := fun v j =>
    mul_nonneg (hx j) (show 0 ≤ (entryNat P j v : ℝ) / totalNat P j by positivity)
  constructor
  · intro h j hj v hv
    refine or_iff_not_imp_left.2 fun hve => ?_
    obtain ⟨i, hi, rfl⟩ := (hS j).1 hj
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn ⟨v, hv⟩ k).1 (h ⟨v, hv⟩ hve) i
      (Finset.mem_univ i)
    have h0 : (entryNat P i v : ℝ) / totalNat P i = 0 := (mul_eq_zero.1 this).resolve_left hi
    exact_mod_cast (div_eq_zero_iff.1 h0).resolve_right (Nat.cast_pos.2 (hT i hi)).ne'
  · intro h v hve
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne (x i) 0 with hi | hi
    · rw [hi, zero_mul]
    · have h0 := (h i ((hS i).2 ⟨i, hi, rfl⟩) v v.isLt).resolve_left hve
      show x i * ((entryNat P i v : ℝ) / totalNat P i) = 0
      rw [h0, Nat.cast_zero, zero_div, mul_zero]

variable {c : ℕ × List (List ℕ)} {L : List (List ℕ)} {W : List (List ℕ × List ℕ)}

/-- A point of the simplices goes into the space of a pattern exactly when some face of the
pattern holds the points of its corners. -/
theorem pointMap_mem_pattern_iff (h : isSubdivisionCert c P L W = true) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ tetrahedraSpace (N, L)) {S : List ℕ}
    (hS : ∀ j : ℕ, j ∈ S ↔ ∃ i, x i ≠ 0 ∧ (i : ℕ) = j) (Γ : List (List ℕ)) :
    pointMap c.1 P N x ∈ tetrahedraSpace (c.1, Γ) ↔
      (Γ.any fun e => liesIn c.1 P e S) = true := by
  have hstd : pointMap c.1 P N x ∈ stdSimplex ℝ (Fin (c.1 + 1)) :=
    (mem_tetrahedraSpace_list.1 (mapsTo_pointMap h hx)).1
  obtain ⟨hx1, l, hl, hxl⟩ := mem_tetrahedraSpace_list.1 hx
  rw [mem_tetrahedraSpace_list, List.any_eq_true]
  simp only [hstd, true_and]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  rw [← pointMap_eq_zero_outside_iff hx1.1 (fun j hj => Nat.cast_pos.1
    (total_pos_and_sum_point h (((of_isSubdivisionCert h).2.1 l hl).2.1 j (hxl j hj))).1) hS]
  exact forall_congr' fun v => not_imp_comm

/-- **A passing certificate gives a homeomorphism that carries one pattern onto the other.** -/
theorem exists_homeomorph_of_pairTest {p q : (ℕ × List (List ℕ)) × List (List ℕ)}
    (hp : IsTetrahedronList p.1) (hq : IsTetrahedronList q.1)
    {a : List (List ℕ) × List (List ℕ) × List (List ℕ) ×
      List (List ℕ × List ℕ) × List (List ℕ × List ℕ)} (h : pairTest p q a = true) :
    ∃ e : tetrahedraSpace p.1 ≃ₜ tetrahedraSpace q.1, ∀ z : tetrahedraSpace p.1,
      (e z : Fin (q.1.1 + 1) → ℝ) ∈ tetrahedraSpace (q.1.1, q.2) ↔
        (z : Fin (p.1.1 + 1) → ℝ) ∈ tetrahedraSpace (p.1.1, p.2) := by
  simp only [pairTest, homeoTest, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hkeep⟩ := h
  set N := a.1.length
  have hN : ∀ l ∈ a.2.2.1, ∀ j ∈ l, j ≤ N := fun l hl j hj =>
    (((of_isSubdivisionCert h1).2.1 l hl).2.1 j hj).le
  obtain ⟨f, hf⟩ := exists_homeomorph_pointMap hp hN h1
  obtain ⟨f', hf'⟩ := exists_homeomorph_pointMap hq hN h2
  refine ⟨f.symm.trans f', fun z => ?_⟩
  obtain ⟨x, rfl⟩ := f.surjective z
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hf, hf']
  obtain ⟨hx1, l, hl, hxl⟩ := mem_tetrahedraSpace_list.1 x.2
  obtain ⟨s₀, hs₀⟩ : ∃ i, x.1 i ≠ 0 := by
    by_contra! h0
    exact one_ne_zero (hx1.2.symm.trans (Finset.sum_eq_zero fun i _ => h0 i))
  classical
  let g : ℕ → ℕ := fun j => if ∃ i, x.1 i ≠ 0 ∧ (i : ℕ) = j then j else s₀
  have hg : ∀ j ∈ l, g j ∈ l ∧ ∃ i, x.1 i ≠ 0 ∧ (i : ℕ) = g j := fun j hj => by
    simp only [g]
    split_ifs with hjs
    exacts [⟨hj, hjs⟩, ⟨hxl _ hs₀, s₀, hs₀, rfl⟩]
  have hlen := ((of_isSubdivisionCert h1).2.1 l hl).1
  match l, hlen with
  | [i, j, k, o], _ =>
    have hS : ∀ w : ℕ, w ∈ [g i, g j, g k, g o] ↔ ∃ v, x.1 v ≠ 0 ∧ (v : ℕ) = w := by
      intro w
      refine ⟨fun hw => ?_, fun ⟨v, hv, hvw⟩ => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show w ∈ [i, j, k, o].map g from hw)
        exact (hg u hu).2
      · refine List.mem_map.2 ⟨w, hvw ▸ hxl v hv, ?_⟩
        simp only [g, if_pos (show ∃ i, x.1 i ≠ 0 ∧ (i : ℕ) = w from ⟨v, hv, hvw⟩)]
    rw [pointMap_mem_pattern_iff h1 x.2 hS, pointMap_mem_pattern_iff h2 x.2 hS]
    simp only [keepsPattern, List.all_eq_true, decide_eq_true_iff] at hkeep
    rw [hkeep _ hl (g i) (hg i (by simp)).1 (g j) (hg j (by simp)).1 (g k) (hg k (by simp)).1
      (g o) (hg o (by simp)).1]

end Soundness

end NormalSurfaces.Haken
