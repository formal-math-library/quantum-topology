import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sort

/-!
# Enumerations of simplices and cofaces of triangles in singular 3-manifolds

Each simplex of an ordered complex has one increasing enumeration; each triangle of an oriented
singular 3-manifold is the positive face of one tetrahedron and the negative face of one.
-/

namespace Canon

namespace OrderedSimplicialComplex

variable {V : Type*} [DecidableEq V] {K : OrderedSimplicialComplex V}

theorem rel_asymm {v w : V} (h : K.rel v w) : ¬ K.rel w v := fun h' =>
  K.rel_irrefl v (K.rel_trans (K.mem_of_rel h) v (by simp) w (by simp) v (by simp) h h')

namespace Simplex

variable {n : ℕ}

theorem card_vertices (s : K.Simplex n) : s.vertices.card = n + 1 := by
  rw [vertices, Finset.card_image_of_injective _ s.injective, Finset.card_univ, Fintype.card_fin]

theorem eq_of_vertices_eq {s s' : K.Simplex n} (h : s.vertices = s'.vertices) : s = s' := by
  have mem : ∀ i, ∃ j, s'.1 j = s.1 i := fun i => by
    have : s.1 i ∈ s'.vertices := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  choose g hg using mem
  have hmono : StrictMono g := fun i j hij => by
    rcases lt_trichotomy (g i) (g j) with hlt | heq | hgt
    · exact hlt
    · exact absurd (s.injective (by rw [← hg i, ← hg j, heq])) hij.ne
    · exact absurd (hg i ▸ hg j ▸ s'.2.1 _ _ hgt) (rel_asymm (s.2.1 i j hij))
  have hid : g = id := funext fun i => by
    refine congrFun ((hmono.range_inj (g := id) strictMono_id).1 ?_) i
    rw [Set.range_id]
    exact (Finite.injective_iff_surjective.1 hmono.injective).range_eq
  exact Subtype.ext (funext fun i => by rw [← hg i, hid]; rfl)

theorem vertices_face (t : K.Simplex (n + 1)) (i : Fin (n + 2)) :
    (t.face i).vertices = t.vertices.erase (t.1 i) := by
  ext v
  simp only [vertices, face, restrict, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne i j (t.injective h), i.succAbove j, rfl⟩
  · rintro ⟨hne, j, rfl⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (fun h => hne (by rw [h]))
    exact ⟨l, rfl⟩

end Simplex

/-- Every face with `n + 1` vertices is the vertex set of an increasing simplex. -/
theorem exists_simplex {n : ℕ} {s : Finset V} (hs : s ∈ K.faces) (hn : s.card = n + 1) :
    ∃ t : K.Simplex n, t.vertices = s := by
  classical
  let _ : LinearOrder s :=
    { le := fun a b => a = b ∨ K.rel a b
      lt := fun a b => K.rel a b
      le_refl := fun a => Or.inl rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with rfl | hab
        · exact hbc
        rcases hbc with rfl | hbc
        · exact Or.inr hab
        exact Or.inr (K.rel_trans hs _ a.2 _ b.2 _ c.2 hab hbc)
      le_antisymm := fun a b hab hba => by
        rcases hab with rfl | hab
        · rfl
        rcases hba with hba | hba
        · exact hba.symm
        exact absurd hba (rel_asymm hab)
      le_total := fun a b => by
        by_cases h : a = b
        · exact Or.inl (Or.inl h)
        · exact (K.rel_or_rel hs _ a.2 _ b.2 (fun e => h (Subtype.ext e))).imp Or.inr Or.inr
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · exact K.rel_irrefl _ h
          · exact rel_asymm h h'
        · rintro ⟨rfl | h, hne⟩
          · exact absurd (Or.inl rfl) hne
          · exact h
      toDecidableLE := Classical.decRel _ }
  let e : Fin (n + 1) ≃o s := Fintype.orderIsoFinOfCardEq s (by simp [hn])
  have himg : Finset.univ.image (fun i => (e i).1) = s := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
  exact ⟨⟨fun i => (e i).1, fun i j h => e.strictMono h, himg.symm ▸ hs⟩, himg⟩

end OrderedSimplicialComplex

namespace OrientedSingularManifold

variable {V : Type*} [DecidableEq V] [Finite V] (M : OrientedSingularManifold V)

open OrderedSimplicialComplex

/-- The sign with which a tetrahedron induces an orientation on its face omitting vertex `i`. -/
def inducedSign (p : M.Simplex 3 × Fin 4) : ℤˣ :=
  M.sign p.1 * (-1) ^ (p.2 : ℕ)

/-- A triangle is induced with each sign by exactly one tetrahedron and face. -/
theorem existsUnique_coface (s : M.Simplex 2) (ε : ℤˣ) :
    ∃! p : M.Simplex 3 × Fin 4, p.1.face p.2 = s ∧ M.inducedSign p = ε := by
  obtain ⟨a, b, hab, hlink⟩ :=
    Set.ncard_eq_two.1 (M.isSingularManifold.triangle_link s.vertices s.2.2 s.card_vertices)
  have build : ∀ v ∈ SimplicialComplex.linkVertices M.toAbstractSimplicialComplex s.vertices,
      ∃ p : M.Simplex 3 × Fin 4, p.1.face p.2 = s ∧ p.1.vertices = insert v s.vertices := by
    rintro v ⟨hv, hf⟩
    obtain ⟨t, ht⟩ := exists_simplex (K := M.toOrderedSimplicialComplex) (n := 3) hf
      (by rw [Finset.card_insert_of_notMem hv, s.card_vertices])
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (show v ∈ t.vertices from ht ▸ Finset.mem_insert_self v _)
    exact ⟨(t, i), Simplex.eq_of_vertices_eq
      (by rw [Simplex.vertices_face, hi, ht, Finset.erase_insert hv]), ht⟩
  have other : ∀ p : M.Simplex 3 × Fin 4, p.1.face p.2 = s →
      p.1.1 p.2 ∈ SimplicialComplex.linkVertices M.toAbstractSimplicialComplex s.vertices ∧
        p.1.vertices = insert (p.1.1 p.2) s.vertices := by
    rintro ⟨t, i⟩ rfl
    have he := Finset.insert_erase
      (show t.1 i ∈ t.vertices from Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨⟨by simp [Simplex.vertices_face],
      by rw [Simplex.vertices_face, he]; exact t.2.2⟩, by rw [Simplex.vertices_face, he]⟩
  have uniq : ∀ p q : M.Simplex 3 × Fin 4, p.1.face p.2 = s → q.1.face q.2 = s →
      p.1.vertices = q.1.vertices → p = q := by
    intro p q hp hq h
    obtain ⟨t, i⟩ := p
    obtain ⟨t', i'⟩ := q
    obtain rfl : t = t' := Simplex.eq_of_vertices_eq h
    refine Prod.ext rfl (t.injective ?_)
    obtain ⟨⟨hi, -⟩, hvi⟩ := other (t, i) hp
    obtain ⟨⟨hi', -⟩, hvi'⟩ := other (t, i') hq
    have hmem : t.1 i ∈ insert (t.1 i') s.vertices := by
      rw [← show t.vertices = insert (t.1 i') s.vertices from hvi']
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Finset.mem_insert.1 hmem).resolve_right hi
  obtain ⟨pa, hpa, hva⟩ := build a (hlink.symm ▸ Set.mem_insert a _)
  obtain ⟨pb, hpb, hvb⟩ := build b (hlink.symm ▸ Set.mem_insert_of_mem a rfl)
  have hne : pa.1 ≠ pb.1 := fun h => by
    have ha : a ∈ insert b s.vertices := by
      rw [← hvb, ← h, hva]; exact Finset.mem_insert_self a _
    exact hab ((Finset.mem_insert.1 ha).resolve_right
      (hlink.symm ▸ Set.mem_insert a _ : a ∈ SimplicialComplex.linkVertices _ _).1)
  have hopp : M.inducedSign pb = -M.inducedSign pa :=
    M.sign_coherent pa.1 pb.1 pa.2 pb.2 hne (hpa.trans hpb.symm)
  have cases' : ∀ q : M.Simplex 3 × Fin 4, q.1.face q.2 = s → q = pa ∨ q = pb := by
    intro q hq
    obtain ⟨hl, hv⟩ := other q hq
    rw [hlink] at hl
    rcases hl with h | h
    · exact Or.inl (uniq q pa hq hpa (by rw [hv, h, hva]))
    · exact Or.inr (uniq q pb hq hpb (by rw [hv, Set.mem_singleton_iff.1 h, hvb]))
  rcases Int.units_eq_one_or (M.inducedSign pa * ε) with h | h
  · have hea : M.inducedSign pa = ε := by
      rcases Int.units_eq_one_or (M.inducedSign pa) with e | e <;>
        rcases Int.units_eq_one_or ε with e' | e' <;> simp [e, e'] at h ⊢
    refine ⟨pa, ⟨hpa, hea⟩, fun q ⟨hq, hs⟩ => (cases' q hq).resolve_right ?_⟩
    rintro rfl
    rw [hopp, hea] at hs
    exact absurd hs (by rcases Int.units_eq_one_or ε with e' | e' <;> simp [e'])
  · have heb : M.inducedSign pb = ε := by
      rcases Int.units_eq_one_or (M.inducedSign pa) with e | e <;>
        rcases Int.units_eq_one_or ε with e' | e' <;> simp [hopp, e, e'] at h ⊢
    refine ⟨pb, ⟨hpb, heb⟩, fun q ⟨hq, hs⟩ => (cases' q hq).resolve_left ?_⟩
    rintro rfl
    rw [hopp, hs] at heb
    exact absurd heb (by rcases Int.units_eq_one_or ε with e' | e' <;> simp [e'])

end OrientedSingularManifold

end Canon
