/-
The states of a colouring for other auxiliary data.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.Data
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives

/-!
# The states for other auxiliary data

Two directions of the edges differ on some of them. For other directions and other representatives
every state has one state with isomorphic colours, or colours isomorphic to the duals on the
reversed edges. An even renumbering of the vertices relabels the graph of a tetrahedron.

## Main definitions

* `TuraevViro.HTriangulation.edgeReversed`: whether two directions differ on an edge.

## Main results

* `TuraevViro.HTriangulation.exists_stateChange`: the states for other data.
* `TuraevViro.HTriangulation.labelling_eq_relabel`: the graph of a tetrahedron after a renumbering.
-/

open CategoryTheory MonoidalCategory

universe w₁ w v u

namespace TuraevViro.HTriangulation

open PivotalCategoryB RelativeModular

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}

/-- An edge does not depend on the order of its two vertices. -/
theorem edgeBetween_comm (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    H.edgeBetween t b a h.symm = H.edgeBetween t a b h := by
  simp only [edgeBetween, Finset.pair_comm b a]

/-- A renumbering relabels the graph. -/
theorem labelling_eq_relabel {C : Type u} {c : H.tri.Edge → C} {ε : H.EdgeDirection}
    {π π' : H.tri.Tet → Equiv.Perm (Fin 4)} {σ : H.tri.Tet → alternatingGroup (Fin 4)}
    (hσ : ∀ t, π' t = π t * (σ t).1) (t : H.tri.Tet) :
    H.labelling c ε t (π' t) = (H.labelling c ε t (π t)).relabel (σ t) := by
  have hopp : ∀ (σ : alternatingGroup (Fin 4)) (a b : Fin 4),
      oppositeEdge (σ.1 a) (σ.1 b) = (σ.1 (oppositeEdge a b).1, σ.1 (oppositeEdge a b).2) := by
    decide +kernel
  simp only [labelling, TetrahedralLabelling.relabel, TetrahedralLabelling.mk.injEq]
  funext a b h
  simp [hσ, hopp]

/-- Whether two directions differ on an edge of a tetrahedron. -/
def tetEdgeReversed (ε ε' : H.EdgeDirection) (p : H.tri.Tet × TetEdge) : Bool :=
  decide (∃ a b, a ∈ p.2.1 ∧ b ∈ p.2.1 ∧ ε.forward p.1 a b ≠ ε'.forward p.1 a b)

/-- Whether two directions differ on an edge, read at any of its two vertices. -/
theorem tetEdgeReversed_eq (ε ε' : H.EdgeDirection) (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    tetEdgeReversed ε ε' (t, ⟨{a, b}, Finset.card_pair h⟩) =
      xor (ε.forward t a b) (ε'.forward t a b) := by
  have h₁ := ε.forward_swap t a b h
  have h₂ := ε'.forward_swap t a b h
  have s₁ := ε.forward_self t
  have s₂ := ε'.forward_self t
  simp only [tetEdgeReversed, Finset.mem_insert, Finset.mem_singleton]
  cases e₁ : ε.forward t a b <;> cases e₂ : ε'.forward t a b <;> rw [e₁] at h₁ <;> rw [e₂] at h₂
  · refine decide_eq_false ?_
    rintro ⟨x, y, rfl | rfl, rfl | rfl, hne⟩ <;> simp_all
  · exact decide_eq_true ⟨a, b, Or.inl rfl, Or.inr rfl, by simp [e₁, e₂]⟩
  · exact decide_eq_true ⟨a, b, Or.inl rfl, Or.inr rfl, by simp [e₁, e₂]⟩
  · refine decide_eq_false ?_
    rintro ⟨x, y, rfl | rfl, rfl | rfl, hne⟩ <;> simp_all

/-- Whether two directions differ on an edge of the triangulation. -/
def edgeReversed (ε ε' : H.EdgeDirection) : H.tri.Edge → Bool :=
  Quot.lift (tetEdgeReversed ε ε') fun x y ⟨f, hx, hs, hy, hxy⟩ => by
    obtain ⟨t, s, hs2⟩ := x
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    obtain rfl : t = (H.tri.side (f, false)).1 := hx
    obtain rfl : y = ((H.tri.side (f, true)).1,
        ⟨{H.tri.perm f a, H.tri.perm f b}, Finset.card_pair ((H.tri.perm f).injective.ne hab)⟩) :=
      Prod.ext hy (Subtype.ext (hxy.trans (by simp [Finset.image_insert, Finset.image_singleton])))
    rw [tetEdgeReversed_eq ε ε' _ hab, tetEdgeReversed_eq ε ε' _ ((H.tri.perm f).injective.ne hab),
      ε.forward_perm f a b (Ne.symm hs.1) (Ne.symm hs.2),
      ε'.forward_perm f a b (Ne.symm hs.1) (Ne.symm hs.2)]

/-- The second directions from the first. -/
theorem forward_eq_xor_edgeReversed (ε ε' : H.EdgeDirection) (t : H.tri.Tet) (a b : Fin 4)
    (h : a ≠ b) :
    ε'.forward t a b = xor (ε.forward t a b) (edgeReversed ε ε' (H.edgeBetween t a b h)) := by
  change ε'.forward t a b = xor _ (tetEdgeReversed ε ε' (t, ⟨{a, b}, Finset.card_pair h⟩))
  rw [tetEdgeReversed_eq ε ε' t h]
  simp

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k} {Φ : H.Colouring G} {ε ε' : H.EdgeDirection}
  {A A' : RepresentativeSystem k 𝒞 X}

/-- A state of an admissible colouring colours every edge by a generic simple object. -/
theorem isGenericSimple_of_mem_states (hΦ : Φ.IsAdmissible X) {c : H.tri.Edge → C}
    (hc : c ∈ H.states Φ ε A) (e : H.tri.Edge) : IsGenericSimple k 𝒞 X (c e) := by
  obtain ⟨t, a, b, h, hf, rfl⟩ := H.exists_forward ε e
  obtain ⟨hm, hs⟩ := A.mem _ _ (hc t a b h hf)
  exact ⟨hs, _, hΦ t a b h, hm⟩

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An object with scalar endomorphisms has only one degree. -/
theorem _root_.RelativeModular.IsGrading.eq_of_isSimple (h : IsGrading 𝒞) {V : C}
    (hV : ModifiedTrace.IsSimple k V) {g g' : G} (hg : 𝒞 g V) (hg' : 𝒞 g' V) : g = g' :=
  by_contra fun hne => hV.id_ne_zero (h.eq_zero_of_ne hg hg' hne (𝟙 V))

/-- Every state has a state for the other data with isomorphic colours. -/
theorem exists_stateChange (hC : IsRelativeSpherical k 𝒞 X d) (hΦ : Φ.IsAdmissible X)
    {c : H.tri.Edge → C} (hc : c ∈ H.states Φ ε A) :
    ∃ c' ∈ H.states Φ ε' A', ∀ e,
      Nonempty ((bif edgeReversed ε ε' e then ((c e)ᘁ : C) else c e) ≅ c' e) := by
  have hgen := fun e => isGenericSimple_of_mem_states hΦ hc e
  choose g hg hm using fun e => (hgen e).2
  let g' := fun e => bif edgeReversed ε ε' e then -g e else g e
  have hW : ∀ e, ∃ W ∈ A'.reps (g' e),
      Nonempty ((bif edgeReversed ε ε' e then ((c e)ᘁ : C) else c e) ≅ W) := by
    intro e
    simp only [g']
    cases edgeReversed ε ε' e
    · exact A'.exists_iso _ (hg e) _ (hm e) (hgen e).1
    · exact A'.exists_iso _ (hC.small.neg_notMem (hg e)) _ (hC.grading.rightDual_mem (hm e))
        (isSimple_rightDual_of_isSimple (hgen e).1)
  choose c' hc' hi using hW
  refine ⟨c', fun t a b h hf => ?_, hi⟩
  have he := forward_eq_xor_edgeReversed ε ε' t a b h
  rw [hf] at he
  have hmem := hc' (H.edgeBetween t a b h)
  cases hr : edgeReversed ε ε' (H.edgeBetween t a b h) <;> simp only [g', hr] at hmem he
  · obtain ⟨hd, hs⟩ := A.mem _ _ (hc t a b h (by simpa using he.symm))
    rwa [cond_false, hC.grading.eq_of_isSimple hs (hm _) hd] at hmem
  · have hf' : ε.forward t b a = true := by
      rw [ε.forward_swap t a b h]
      simpa using he.symm
    obtain ⟨hd, hs⟩ := A.mem _ _ (hc t b a h.symm hf')
    rw [edgeBetween_comm t h] at hd hs
    rwa [cond_true, hC.grading.eq_of_isSimple hs (hm _) hd, ← Φ.value_swap] at hmem

/-- A state is determined by the classes of its colours. -/
theorem eq_of_mem_states {c₁ c₂ : H.tri.Edge → C} (h₁ : c₁ ∈ H.states Φ ε A)
    (h₂ : c₂ ∈ H.states Φ ε A) (h : ∀ e, Nonempty (c₁ e ≅ c₂ e)) : c₁ = c₂ := by
  funext e
  obtain ⟨t, a, b, hab, hf, rfl⟩ := H.exists_forward ε e
  exact A.eq_of_iso _ _ (h₁ t a b hab hf) _ (h₂ t a b hab hf) (h _).some

end TuraevViro.HTriangulation
