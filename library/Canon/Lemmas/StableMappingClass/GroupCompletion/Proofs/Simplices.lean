import Canon.CobordismProgram.Descent.Proofs.Sharp
import Canon.Lemmas.StableMappingClass.GroupCompletion.Attaching
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The part of a map over the horns of the simplices of its base

When a class of inclusions closed under attaching contains, for every simplex of the base, the
inclusion of the part over each vertex into the part over the simplex, it contains the inclusion of
the part over each horn.

## Main definitions

* `StableMappingClass.GroupCompletion.over`: the part of a base change over a subcomplex.
* `StableMappingClass.GroupCompletion.VertexTrivial`: the hypothesis on all simplices.

## Main results

* `StableMappingClass.GroupCompletion.VertexTrivial.horn`: the part over a horn.
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet (baseChange.complex)
open CobordismProgram.Descent

namespace StableMappingClass.GroupCompletion

variable {A B E : SSet.{u}}

/-- The part of the base change over a subcomplex of the new base. -/
def over (p : E ⟶ B) (a : A ⟶ B) (S : A.Subcomplex) :
    (baseChange.complex a p : SSet.{u}).Subcomplex :=
  S.preimage (toBase a p)

variable (R : ∀ {K : SSet.{u}}, K.Subcomplex → K.Subcomplex → Prop)

/-- For every simplex of the base the part over each vertex is in the class in the part over it. -/
def VertexTrivial (p : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (σ : Δ[n] ⟶ B) (v : Fin (n + 1)),
    R (over p σ (SSet.stdSimplex.face {v})) ⊤

variable {R}

/-- The part over a face is in the class over each of its vertices, when the vertex parts over the
simplices of the dimension of the face are. -/
theorem vertexTrivial_face_of_card (hR : AttachingStable R) {p : E ⟶ B} {n s : ℕ}
    (h : ∀ (τ : Δ[s] ⟶ B) w, R (over p τ (SSet.stdSimplex.face {w})) ⊤)
    (σ : Δ[n] ⟶ B) {S : Finset (Fin (n + 1))} (hs : S.card = s + 1) {v : Fin (n + 1)}
    (hv : v ∈ S) :
    R (over p σ (SSet.stdSimplex.face {v})) (over p σ (SSet.stdSimplex.face S)) := by
  classical
  let e := S.orderEmbOfFin hs
  let g : (Δ[s] : SSet.{u}) ⟶ Δ[n] := SSet.stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom)
  obtain ⟨w, hw⟩ : ∃ w, e w = v :=
    ⟨(S.orderIsoOfFin hs).symm ⟨v, hv⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hs).apply_symm_apply ⟨v, hv⟩)⟩
  refine hR.attach (ι := PUnit) (Q := fun _ => (baseChange.complex (g ≫ σ) p : SSet.{u}))
    (fun l z hz => ?_) (fun _ => reindex g rfl p) ?_ ?_ ?_ fun _ => ?_
  · obtain ⟨⟨a⟩, rfl⟩ : ∃ j : SimplexCategory, l = op j := ⟨l.unop, rfl⟩
    refine (SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_
    rw [Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 hz i)]
    exact hv
  · rintro - ⟨⟨a⟩⟩ z
    exact (SSet.stdSimplex.mem_face_iff _ _).2 fun i => S.orderEmbOfFin_mem hs _
  · rintro ⟨⟨a⟩⟩ z hz
    have ht := (SSet.stdSimplex.mem_face_iff _ _).1 hz
    let t := (toBase σ p).app _ z
    let t' : (Δ[s] : SSet.{u}) _⦋a⦌ := SSet.stdSimplex.objMk
      ⟨fun i => (S.orderIsoOfFin hs).symm ⟨t i, ht i⟩, fun i i' hii =>
        (S.orderIsoOfFin hs).symm.monotone
          (SSet.stdSimplex.monotone_apply t hii : (⟨t i, ht i⟩ : S) ≤ ⟨t i', ht i'⟩)⟩
    have hg : g.app _ t' = t := SSet.stdSimplex.ext _ _ fun i =>
      congrArg Subtype.val ((S.orderIsoOfFin hs).apply_symm_apply ⟨t i, ht i⟩)
    exact Or.inr ⟨PUnit.unit, ⟨(z.1.1, t'), (z.2.trans (congrArg (σ.app _) hg).symm :)⟩,
      Subtype.ext (Prod.ext rfl hg)⟩
  · rintro ⟨⟨a⟩⟩ - z - z' - he
    have he' := congrArg Subtype.val he
    exact congrArg (Sigma.mk _) (Subtype.ext (Prod.ext (congrArg Prod.fst he' :)
      (SSet.stdSimplex.ext _ _ fun i => e.injective
        (congrArg (fun w => SSet.stdSimplex.asOrderHom w i) (congrArg Prod.snd he') :))))
  · convert h (g ≫ σ) w using 1
    ext ⟨⟨a⟩⟩ z
    refine (SSet.stdSimplex.mem_face_iff _ _).trans
      (Iff.trans (forall_congr' fun i => ?_) (SSet.stdSimplex.mem_face_iff _ _).symm)
    rw [Finset.mem_singleton, Finset.mem_singleton, ← hw]
    exact e.injective.eq_iff

/-- The part over a face is in the class over each of its vertices. -/
theorem VertexTrivial.face (hR : AttachingStable R) {p : E ⟶ B} (h : VertexTrivial R p) {n : ℕ}
    (σ : Δ[n] ⟶ B) {S : Finset (Fin (n + 1))} {v : Fin (n + 1)} (hv : v ∈ S) :
    R (over p σ (SSet.stdSimplex.face {v})) (over p σ (SSet.stdSimplex.face S)) :=
  vertexTrivial_face_of_card hR (h (S.card - 1)) σ
    (Nat.sub_add_cancel (Finset.card_pos.2 ⟨v, hv⟩)).symm hv

/-- **The part over a horn** is in the class in the part over the simplex. -/
theorem VertexTrivial.horn (hR : AttachingStable R) {p : E ⟶ B} (h : VertexTrivial R p) {n : ℕ}
    (σ : Δ[n + 1] ⟶ B) (j : Fin (n + 2)) :
    R (over p σ Λ[n + 1, j]) ⊤ := by
  classical
  let piece := fun S => over p σ (SSet.stdSimplex.face.{u} (S : Finset (Fin (n + 2))))
  let L := (Finset.univ.erase j).toList.map fun i => ({i}ᶜ : Finset (Fin (n + 2)))
  have hne : L ≠ [] := by
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 2), i ≠ j := exists_ne j
    exact List.ne_nil_of_mem (a := ({i}ᶜ : Finset (Fin (n + 2))))
      (List.mem_map.2 ⟨i, by simp [hi], rfl⟩)
  have hU := hR.unions_le piece
    (fun S T => by simp only [piece, over, ← SSet.stdSimplex.face_inter_face]; rfl)
    (fun S => j ∈ S) (fun S T hS hT => Finset.mem_inter.2 ⟨hS, hT⟩) (piece {j})
    (fun S hS => h.face hR σ hS) L hne
    (by
      simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_erase]
      rintro _ ⟨i, ⟨hi, -⟩, rfl⟩
      simpa using hi.symm)
  have hfold : L.foldr (fun S U => piece S ⊔ U) ⊥ = over p σ Λ[n + 1, j] := by
    have mem : ∀ (M : List (Finset (Fin (n + 2)))) l z,
        z ∈ (M.foldr (fun S U => piece S ⊔ U) ⊥).obj l ↔ ∃ S ∈ M, z ∈ (piece S).obj l := by
      intro M l z
      induction M with
      | nil => simp
      | cons S M ih =>
        simp only [List.mem_cons, exists_eq_or_imp, ← ih]
        rfl
    ext l z
    rw [mem]
    simp only [piece, L, over, SSet.horn_eq_iSup, List.mem_map, Finset.mem_toList,
      Finset.mem_erase, Finset.mem_univ, and_true]
    simp
  rw [hfold] at hU
  refine hR.of_left hU ?_ le_top
  convert h.face hR σ (Finset.mem_univ j) using 1
  rw [over, SSet.stdSimplex.face_univ]
  rfl

end StableMappingClass.GroupCompletion
