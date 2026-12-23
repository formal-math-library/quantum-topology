import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialNerveOfFunctor
import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps

/-!
# Edges of coherent nerves and vertices of mapping spaces

A vertex of a mapping space of a simplicial category is an edge of its coherent nerve, and is
recovered from it.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {C : Type u} [EnrichedCategory SSet.{0} C] {A B : C}

/-- The edge of the coherent nerve given by a vertex of a mapping space. -/
noncomputable def coherentEdge (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋1⦌) :=
  simplexOfChain ((show ULift.{0} (Fin 2) ⥤ Fin 2 from
    { obj := ULift.down, map := fun h ↦ homOfLE h.le }) ⋙
    ComposableArrows.mk₁ (X₀ := ForgetEnrichment.of SSet.{0} A)
      (X₁ := ForgetEnrichment.of SSet.{0} B)
      ((eHomEquiv SSet.{0}).symm ((A ⟶[SSet.{0}] B).unitHomEquiv.symm a)))

/-- The vertex of the mapping space under an edge of the coherent nerve. -/
noncomputable def edgeMap
    (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋1⦌)) :
    (ForgetEnrichment.to SSet.{0} (σ.obj ⟨⟨0⟩⟩) ⟶[SSet.{0}]
      ForgetEnrichment.to SSet.{0} (σ.obj ⟨⟨1⟩⟩)).obj (op ⦋0⦌) :=
  let x : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
  let y : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨1⟩⟩
  (σ.map x y).app (op ⦋0⦌) (ComposableArrows.mk₀
    (CoherentProjection.twoPointPath x y (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)))

/-- The edge of a vertex gives that vertex back. -/
theorem edgeMap_coherentEdge (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) :
    edgeMap (coherentEdge a) = a :=
by
  let f : ForgetEnrichment.of SSet.{0} A ⟶ ForgetEnrichment.of SSet.{0} B :=
    (eHomEquiv SSet.{0}).symm ((A ⟶[SSet.{0}] B).unitHomEquiv.symm a)
  show (A ⟶[SSet.{0}] B).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (SimplicialCategory.homEquiv' (ForgetEnrichment.of SSet.{0} A)
      (ForgetEnrichment.of SSet.{0} B) f) = a
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  refine ((A ⟶[SSet.{0}] B).map_id_apply _ _).trans ?_
  exact (A ⟶[SSet.{0}] B).unitHomEquiv.apply_symm_apply a

/-- A path in a linear order with two elements is the only one with its ends. -/
theorem path_two_subsingleton (x y : SimplicialThickening (ULift.{0} (Fin 2))) :
    Subsingleton (x ⟶ y) := by
  refine ⟨fun p q ↦ SimplicialThickening.Path.ext (Set.ext fun t ↦ ?_)⟩
  have key : ∀ r : x ⟶ y, t ∈ r.I ↔ t = x.as ∨ t = y.as := fun r ↦ by
    refine ⟨fun ht ↦ ?_, ?_⟩
    · have h₁ := ULift.down_le.2 (r.left_le t ht)
      have h₂ := ULift.down_le.2 (r.le_right t ht)
      have : t.down = x.as.down ∨ t.down = y.as.down := by omega
      exact this.imp (ULift.ext _ _) (ULift.ext _ _)
    · rintro (rfl | rfl)
      exacts [r.left, r.right]
  rw [key, key]

/-- An edge of a coherent nerve is determined by its ends and its map. -/
theorem edge_ext {σ τ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋1⦌)}
    (h₀ : σ.obj ⟨⟨0⟩⟩ = τ.obj ⟨⟨0⟩⟩) (h₁ : σ.obj ⟨⟨1⟩⟩ = τ.obj ⟨⟨1⟩⟩)
    (h : HEq (edgeMap σ) (edgeMap τ)) : σ = τ := by
  obtain ⟨o, m, hid, hcomp⟩ := σ
  obtain ⟨o', m', hid', hcomp'⟩ := τ
  obtain rfl : o = o' := funext fun ⟨⟨i⟩⟩ ↦ by fin_cases i <;> assumption
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  have := path_two_subsingleton x y
  have : ∀ a b : x ⟶ y, Subsingleton (a ⟶ b) := fun a b ↦
    ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ ↦ rfl⟩
  let c : (nerve (x ⟶ y)).obj (op ⦋0⦌) := ComposableArrows.mk₀ (p.obj 0)
  have hp : p = (nerve (x ⟶ y)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op c :=
    CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) fun _ _ _ ↦
      Subsingleton.helim (congrArg₂ (· ⟶ ·) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) _ _
  rw [hp]
  refine (NatTrans.naturality_apply (m x y) _ c).trans
    (Eq.trans (congrArg _ ?_) (NatTrans.naturality_apply (m' x y) _ c).symm)
  obtain ⟨⟨i⟩⟩ := x
  obtain ⟨⟨j⟩⟩ := y
  have hc : ∀ r : (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{0} (Fin 2))) ⟶ ⟨⟨j⟩⟩,
      c = ComposableArrows.mk₀ r := fun r ↦ congrArg ComposableArrows.mk₀ (Subsingleton.elim _ _)
  have hij : i ≤ j := ULift.down_le.2 (SimplicialThickening.Path.le (p.obj 0))
  fin_cases i <;> fin_cases j
  · rw [hc (𝟙 _)]
    exact (congrArg (fun u ↦ u.app (op ⦋0⦌) PUnit.unit) (hid ⟨⟨0⟩⟩)).trans
      (congrArg (fun u ↦ u.app (op ⦋0⦌) PUnit.unit) (hid' ⟨⟨0⟩⟩)).symm
  · rw [hc (CoherentProjection.twoPointPath _ _ (Fin.zero_le _))]
    exact eq_of_heq h
  · exact absurd hij (by decide)
  · rw [hc (𝟙 _)]
    exact (congrArg (fun u ↦ u.app (op ⦋0⦌) PUnit.unit) (hid ⟨⟨1⟩⟩)).trans
      (congrArg (fun u ↦ u.app (op ⦋0⦌) PUnit.unit) (hid' ⟨⟨1⟩⟩)).symm

/-- A vertex of a coherent nerve is its object. -/
theorem coherentNerve.vertex_ext {σ τ : (SimplicialNerve (ForgetEnrichment
    SSet.{0} C)).obj (op ⦋0⦌)}
    (h : σ.obj ⟨⟨0⟩⟩ = τ.obj ⟨⟨0⟩⟩) : σ = τ := by
  obtain ⟨o, m, hid, hcomp⟩ := σ
  obtain ⟨o', m', hid', hcomp'⟩ := τ
  obtain rfl : o = o' := funext fun ⟨⟨i⟩⟩ ↦ by fin_cases i; exact h
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  obtain rfl : x = y := by
    obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have : Subsingleton (x ⟶ x) := ⟨fun p q ↦ SimplicialThickening.Path.ext (Set.ext fun t ↦ by
    have key : ∀ r : x ⟶ x, t ∈ r.I := fun r ↦ by
      rw [show t = x.as from ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)]
      exact r.left
    exact iff_of_true (key p) (key q))⟩
  have : ∀ a b : x ⟶ x, Subsingleton (a ⟶ b) := fun a b ↦
    ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ ↦ rfl⟩
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  have hp : p = (Functor.const _).obj (𝟙 x) :=
    CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) fun _ _ _ ↦
      Subsingleton.helim (congrArg₂ (· ⟶ ·) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) _ _
  rw [hp]
  exact (congrArg (fun u ↦ u.app L PUnit.unit) (hid x)).trans
    (congrArg (fun u ↦ u.app L PUnit.unit) (hid' x)).symm

/-- An enriched functor sends the edge of a vertex to the edge of its image. -/
theorem coherentEdge_comp {D : Type u} [EnrichedCategory SSet.{0} D]
    (F : EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} C) (ForgetEnrichment SSet.{0} D))
    (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) :
    (coherentEdge a).comp SSet.{0} F =
      coherentEdge (C := D) ((F.map (ForgetEnrichment.of SSet.{0} A)
        (ForgetEnrichment.of SSet.{0} B)).app (op ⦋0⦌) a) := by
  refine edge_ext rfl rfl (heq_of_eq ?_)
  refine Eq.trans ?_ (edgeMap_coherentEdge _).symm
  exact congrArg ((F.map (ForgetEnrichment.of SSet.{0} A)
    (ForgetEnrichment.of SSet.{0} B)).app (op ⦋0⦌)) (edgeMap_coherentEdge a)

end Canon
