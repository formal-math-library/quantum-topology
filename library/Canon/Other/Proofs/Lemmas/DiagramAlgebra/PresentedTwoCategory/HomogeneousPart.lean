import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams

/-!
# Homogeneous parts of combinations of diagrams

Taking the part of one degree is linear. It preserves the relations of a presentation all of whose
relations are homogeneous, so a homogeneous combination that lies in a span of homogeneous
combinations modulo the relations lies in the span of those of its own degree.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

open MonoidAlgebra

namespace GradedTwoQuiver

variable (Q : GradedTwoQuiver.{w} L X Γ) (k)

open scoped Classical in
/-- The part of degree `n` of a combination of diagrams, with `lam` as rightmost object. -/
def homogeneousPart (lam : X) (n : Γ) : Q.DiagramAlgebra k →ₗ[k] Q.DiagramAlgebra k :=
  (MonoidAlgebra.basis (FreeMonoid Q.Slice) k).constr k fun p =>
    if diagramDegree lam (FreeMonoid.toList p) = n then single p 1 else 0

variable {Q k} {lam : X} {x y : List L} {m n : Γ} {a : Q.DiagramAlgebra k}

open scoped Classical in
lemma homogeneousPart_single (p : FreeMonoid Q.Slice) :
    Q.homogeneousPart k lam n (single p 1) =
      if diagramDegree lam (FreeMonoid.toList p) = n then single p 1 else 0 := by
  rw [← MonoidAlgebra.basis_apply]
  exact (MonoidAlgebra.basis (FreeMonoid Q.Slice) k).constr_basis k _ p

open scoped Classical in
lemma homogeneousPart_of_mem (ha : a ∈ Q.homogeneousDiagrams k lam x y m) :
    Q.homogeneousPart k lam n a = if m = n then a else 0 := by
  rw [homogeneousDiagrams, supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    rw [homogeneousPart_single, hp.2]
  | zero => simp
  | add e e' _ _ h h' => rw [map_add, h, h']; split <;> simp
  | smul c e _ h => rw [map_smul, h]; split <;> simp

lemma homogeneousPart_mem (ha : a ∈ Q.diagrams k x y) :
    Q.homogeneousPart k lam n a ∈ Q.homogeneousDiagrams k lam x y n := by
  classical
  rw [diagrams, supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    rw [homogeneousPart_single]
    split
    case isTrue h =>
      rw [homogeneousDiagrams, supported_eq_span_single]
      exact Submodule.subset_span ⟨p, ⟨hp, h⟩, rfl⟩
    case isFalse => exact zero_mem _
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- A homogeneous factor on top shifts the degree. -/
lemma homogeneousPart_mul {z : List L} {b : Q.DiagramAlgebra k} (ha : a ∈ Q.diagrams k x y)
    (hb : b ∈ Q.homogeneousDiagrams k lam y z m) :
    Q.homogeneousPart k lam n (a * b) = Q.homogeneousPart k lam (n - m) a * b := by
  classical
  rw [diagrams, supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    have hp' : single p (1 : k) ∈ Q.homogeneousDiagrams k lam x y
        (diagramDegree lam (FreeMonoid.toList p)) := by
      rw [homogeneousDiagrams, supported_eq_span_single]
      exact Submodule.subset_span ⟨p, ⟨hp, rfl⟩, rfl⟩
    rw [homogeneousPart_of_mem hp', homogeneousPart_of_mem
      (mul_mem_homogeneousDiagrams hp' hb rfl)]
    by_cases h : diagramDegree lam (FreeMonoid.toList p) = n - m
    · rw [if_pos h, if_pos (by simp [h])]
    · rw [if_neg h, if_neg (by simpa [eq_sub_iff_add_eq] using h), zero_mul]
  | zero => simp
  | add e e' _ _ h h' => rw [add_mul, map_add, h, h', map_add, add_mul]
  | smul c e _ h => rw [smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc]

end GradedTwoQuiver

namespace TwoPresentation

open GradedTwoQuiver

variable {S : TwoPresentation.{w} k L X Γ}
  (hS : ∀ x s t r, S.relation x s t r →
    ∃ n, r ∈ S.quiver.homogeneousDiagrams k x s t n)
include hS

lemma LocalRelation.exists_homogeneous {x : X} {s t : List L} {r : S.quiver.DiagramAlgebra k}
    (h : S.LocalRelation x s t r) : ∃ n, r ∈ S.quiver.homogeneousDiagrams k x s t n := by
  induction h with
  | interchange g g' v =>
    refine ⟨S.quiver.degree (x + S.quiver.pathWeight (v ++ S.quiver.source g')) g +
      S.quiver.degree x g', sub_mem ?_ ?_⟩
    · exact mul_mem_homogeneousDiagrams
        (slice_mem_homogeneousDiagrams [] g _ (by simp) rfl rfl)
        (slice_mem_homogeneousDiagrams (n := S.quiver.degree x g') _ g' [] (by simp) (by simp)
          (by simp)) rfl
    · refine mul_mem_homogeneousDiagrams (y := S.quiver.source g ++ v ++ S.quiver.target g')
        (slice_mem_homogeneousDiagrams (n := S.quiver.degree x g') _ g' [] (by simp) (by simp)
          (by simp))
        (slice_mem_homogeneousDiagrams [] g _ (by simp) (by simp) rfl) ?_
      simp [GradedTwoQuiver.pathWeight, S.quiver.weight_target, add_comm]
  | given h => exact hS _ _ _ _ h

/-- The relations are homogeneous. -/
lemma homogeneousPart_mem_relations {lam : X} {x y : List L} (n : Γ)
    {a : S.quiver.DiagramAlgebra k} (ha : a ∈ S.relations lam x y) :
    S.quiver.homogeneousPart k lam n a ∈ S.relations lam x y := by
  classical
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    obtain ⟨d, hd⟩ := LocalRelation.exists_homogeneous hS hr
    rw [GradedTwoQuiver.diagrams, supported_eq_span_single] at hp hq
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨p', hp', rfl⟩ := hp
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨q', hq', rfl⟩ := hq
        have h₁ : single p' (1 : k) ∈ S.quiver.homogeneousDiagrams k lam x (u ++ s ++ v)
            (diagramDegree lam (FreeMonoid.toList p')) := by
          rw [GradedTwoQuiver.homogeneousDiagrams, supported_eq_span_single]
          exact Submodule.subset_span ⟨p', ⟨hp', rfl⟩, rfl⟩
        have h₂ : single q' (1 : k) ∈ S.quiver.homogeneousDiagrams k lam (u ++ t ++ v) y
            (diagramDegree lam (FreeMonoid.toList q')) := by
          rw [GradedTwoQuiver.homogeneousDiagrams, supported_eq_span_single]
          exact Submodule.subset_span ⟨q', ⟨hq', rfl⟩, rfl⟩
        rw [homogeneousPart_of_mem (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams h₁
          (whisker_mem_homogeneousDiagrams u v rfl hd) rfl) h₂ rfl)]
        split
        case isTrue =>
          exact Submodule.subset_span ⟨u, v, s, t, r, _, _, hr, homogeneousDiagrams_le _ _ _ _ h₁,
            homogeneousDiagrams_le _ _ _ _ h₂, rfl⟩
        case isFalse => exact zero_mem _
      | zero => simp
      | add q q' _ _ h h' => rw [mul_add, map_add]; exact add_mem h h'
      | smul c q _ h => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ c h
    | zero => simp
    | add p p' _ _ h h' => rw [add_mul, add_mul, map_add]; exact add_mem h h'
    | smul c p _ h =>
      rw [smul_mul_assoc, smul_mul_assoc, map_smul]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- A homogeneous combination in a sum of a submodule and the relations lies already in the
sum of the part of its degree of that submodule and the relations. -/
lemma mem_map_homogeneousPart_sup_relations {lam : X} {x y : List L} {n : Γ}
    {a : S.quiver.DiagramAlgebra k} (M : Submodule k (S.quiver.DiagramAlgebra k))
    (ha : a ∈ S.quiver.homogeneousDiagrams k lam x y n) (h : a ∈ M ⊔ S.relations lam x y) :
    a ∈ M.map (S.quiver.homogeneousPart k lam n) ⊔ S.relations lam x y := by
  classical
  obtain ⟨b, hb, r, hr, rfl⟩ := Submodule.mem_sup.1 h
  have e := homogeneousPart_of_mem (n := n) ha
  rw [if_pos rfl, map_add] at e
  rw [← e]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hb)
    (homogeneousPart_mem_relations hS n hr)

end TwoPresentation

end Canon
