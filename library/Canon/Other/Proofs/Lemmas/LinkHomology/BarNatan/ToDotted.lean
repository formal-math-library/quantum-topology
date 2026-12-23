import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FullyFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted

/-!
# Relations that follow from others

A local picture that is a combination of gluings of the relations `R` stays one after it is glued
into a larger cobordism, so relations that follow from `R` among local pictures follow from `R`
everywhere. The relations S, T and 4Tu follow from those of dotted cobordisms.
-/

namespace Canon.BarNatan

open ComponentData Sum

namespace Cobordism

variable {n : ℕ} {S T : Smoothing n} {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D]

/-- A product cobordism with a cobordism between extra circles beside it. -/
def idBeside (T : Smoothing n)
    (Y : Cobordism (Smoothing.ofCircles C) (Smoothing.empty.addCircles D)) :
    Cobordism (T.addCircles C) (T.addCircles D) where
  components := (idComponents T).map (ComponentData.map (atomMap inl inl id)) +
    Y.components.map (ComponentData.map (atomMap inr (Sum.elim Fin.elim0 inr) Fin.elim0))
  countP_eq_one a := by
    have hβ : Function.Injective
        (Sum.elim Fin.elim0 inr : Fin 0 ⊕ D → (T.addCircles D).Circle) := by
      rintro (x | x) (y | y) h
      · exact x.elim0
      · exact x.elim0
      · exact y.elim0
      · simpa using h
    rw [Multiset.countP_add]
    rcases a with (c | c) | (c | c) | i
    · rw [countP_map_atomMap_eq_zero Y.components]
      · exact countP_map_atomMap (S := T.addCircles C) (T := T.addCircles D) inl_injective
          inl_injective Function.injective_id (Cobordism.id T) (inl c)
      · rintro (x | (x | x) | x) <;> first | exact x.elim0 | simp [atomMap]
    · rw [countP_map_atomMap_eq_zero (idComponents T), zero_add]
      · exact countP_map_atomMap (S := T.addCircles C) (T := T.addCircles D) inr_injective
          hβ (by exact fun x => x.elim0) Y (inl c)
      · rintro (x | x | x) <;> simp [atomMap]
    · rw [countP_map_atomMap_eq_zero Y.components]
      · exact countP_map_atomMap (S := T.addCircles C) (T := T.addCircles D) inl_injective
          inl_injective Function.injective_id (Cobordism.id T) (inr (inl c))
      · rintro (x | (x | x) | x) <;> first | exact x.elim0 | simp [atomMap]
    · rw [countP_map_atomMap_eq_zero (idComponents T), zero_add]
      · exact countP_map_atomMap (S := T.addCircles C) (T := T.addCircles D) inr_injective
          hβ (by exact fun x => x.elim0) Y (inr (inl (inr c)))
      · rintro (x | x | x) <;> simp [atomMap]
    · rw [countP_map_atomMap_eq_zero Y.components]
      · exact countP_map_atomMap (S := T.addCircles C) (T := T.addCircles D) inl_injective
          inl_injective Function.injective_id (Cobordism.id T) (inr (inr i))
      · rintro (x | (x | x) | x) <;> first | exact x.elim0 | simp [atomMap]
  isSurface p hp := by
    rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (isSurface_idComponents hq).map inl_injective inl_injective Function.injective_id
        (fun _ => rfl) fun _ => rfl
    · refine (Y.isSurface q hq).map inr_injective ?_ (by exact fun x => x.elim0)
        (fun x => x.elim0) fun x => x.elim0
      rintro (x | x) (y | y) h
      · exact x.elim0
      · exact x.elim0
      · exact y.elim0
      · simpa using h

/-- A picture glued into a picture beside a product cobordism is glued beside it. -/
theorem idBeside_comp_sideBySide (T : Smoothing n)
    (Y : Cobordism (Smoothing.ofCircles C) (Smoothing.empty.addCircles D))
    (Q : Cobordism (Smoothing.ofCircles D) Smoothing.empty) :
    (idBeside T Y).comp (sideBySide (Cobordism.id T) Q) =
      sideBySide (Cobordism.id T) (Y.comp (sideBySide (Cobordism.id Smoothing.empty) Q)) := by
  have hβ : Function.Injective (Sum.elim Fin.elim0 inr : Fin 0 ⊕ D → (T.addCircles D).Circle) := by
    rintro (x | x) (y | y) h
    · exact x.elim0
    · exact x.elim0
    · exact y.elim0
    · simpa using h
  have h₀ : (Cobordism.id Smoothing.empty).components = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun p hp => ?_
    simp only [id_components, idComponents, Multiset.mem_add, Multiset.mem_map] at hp
    rcases hp with ⟨c, -, -⟩ | ⟨c, -, -⟩ <;> exact c.elim0
  have hQ : Q.components.map (ComponentData.map (atomMap (S := T.addCircles D) (T := T) inr
      Fin.elim0 Fin.elim0)) =
      (sideBySide (Cobordism.id Smoothing.empty) Q).components.map (ComponentData.map
        (atomMap (S := T.addCircles D) (T := T) (Sum.elim Fin.elim0 inr) Fin.elim0 Fin.elim0)) := by
    simp only [sideBySide, h₀, Multiset.map_zero, zero_add, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with a | a | a <;> rfl
  apply Cobordism.ext
  rw [comp_components]
  show compComponents ((idComponents T).map _ + Y.components.map _)
    ((Cobordism.id T).components.map _ + Q.components.map _) = _
  rw [hQ, compComponents_add, id_components, compComponents_map inl_injective inl_injective
      Function.injective_id Function.injective_id,
    compComponents_map inr_injective hβ (by exact fun x => x.elim0) (by exact fun x => x.elim0)]
  · rw [← id_components, ← comp_components, ← comp_components, Cobordism.id_comp]
    rfl
  · rintro (x | x | x | x) (y | (y | y) | y | y) <;> first | exact y.elim0 | simp [stackMap]

end Cobordism

variable {k : Type*} [CommRing k] {n : ℕ} {S T : Smoothing n} {R : Set (LocalPicture k)}

/-- A combination of local pictures that lies among the gluings of `R` lies there after gluing. -/
theorem glueLocal_mem_of_mem {m : ℕ} {r : Cobordism (Smoothing.ofCircles (Fin m))
    Smoothing.empty →₀ k}
    (hr : r ∈ localSubmodule R (Smoothing.ofCircles (Fin m)) Smoothing.empty)
    (X : Cobordism S (T.addCircles (Fin m))) : glueLocal X r ∈ localSubmodule R S T := by
  refine (Submodule.map_le_iff_le_comap.1 ?_ :
    localSubmodule R (Smoothing.ofCircles (Fin m)) Smoothing.empty ≤
      (localSubmodule R S T).comap (Finsupp.lmapDomain k k fun P =>
        X.comp (Cobordism.sideBySide (Cobordism.id T) P))) hr
  rw [localSubmodule, Submodule.map_span_le]
  rintro _ ⟨q, hq, Y, rfl⟩
  rw [Finsupp.lmapDomain_apply, glueLocal, ← Finsupp.mapDomain_comp]
  convert glueLocal_mem hq (X.comp (Cobordism.idBeside T Y)) using 1
  refine congr_arg (fun φ => q.2.mapDomain φ) (funext fun P => ?_)
  rw [Function.comp_apply, Cobordism.assoc, Cobordism.idBeside_comp_sideBySide]

/-- If each relation of `R'` follows from `R` among local pictures, everything killed by `R'` is
killed by `R`. -/
theorem localSubmodule_le {R' : Set (LocalPicture k)}
    (h : ∀ r ∈ R', r.2 ∈ localSubmodule R (Smoothing.ofCircles (Fin r.1)) Smoothing.empty) :
    localSubmodule R' S T ≤ localSubmodule R S T :=
  Submodule.span_le.2 fun _ ⟨r, hr, X, hx⟩ => hx ▸ glueLocal_mem_of_mem (h r hr) X

/-- The relations S, T and 4Tu follow from those of dotted cobordisms: Khovanov's TQFT gives them
the value zero and is faithful there. -/
theorem localRelations_follow {r : LocalPicture k} (hr : r ∈ localRelations k) :
    r.2 ∈ localSubmodule (dottedRelations k) (Smoothing.ofCircles (Fin r.1)) Smoothing.empty := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine dottedHomMap_injective ?_
  rw [map_zero]
  refine LinearMap.ext fun v => funext fun y => ?_
  have h : ∀ l, (r.2.sum fun P c => c * cobordismCoeff k P l y) = 0 := fun l => by
    rw [Subsingleton.elim y Fin.elim0]; exact localRelations_eval hr l
  simp only [dottedHomMap, Submodule.liftQ_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, cobordismMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, LinearMap.zero_apply, Pi.zero_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl := h l
  rw [Finsupp.sum] at hl
  simp only [← mul_assoc, ← Finset.sum_mul, hl, zero_mul]

/-- What S, T and 4Tu kill is killed by the relations of dotted cobordisms. -/
theorem localSubmodule_localRelations_le (S T : Smoothing n) :
    localSubmodule (localRelations k) S T ≤ localSubmodule (dottedRelations k) S T :=
  localSubmodule_le fun _ => localRelations_follow

end Canon.BarNatan
