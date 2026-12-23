import Canon.Lemmas.SharedLemmasB.StrandFourTerm.Vertex
import Canon.Lemmas.StrandChord.FourTerm

/-!
# The four-term relations of chord diagrams on lines

Chord diagrams on `n` vertical lines occur twice. `StrandChord.ChordAlgebra` is spanned by the
diagrams on `n` strands modulo the relations `StrandChord.FourTermRel`, where one end of a chord
moves past the two ends of a fixed chord. `TangleSkeleton.ChordModule` is spanned by the Jacobi
diagrams without trivalent vertices, up to isomorphism, modulo the relations
`JacobiDiagram.IsFourTerm`, where a trivalent vertex is resolved at two of its feet. The relations
are the same, and so are the two modules in every degree.

## Main results

* `SharedLemmasB.StrandFourTerm.fourTermRel_of_isFourTerm`,
  `SharedLemmasB.StrandFourTerm.exists_isFourTerm_of_fourTermRel`: the two relations are the same.
* `SharedLemmasB.StrandFourTerm.exists_linearEquiv`: so are the two modules.
-/

namespace SharedLemmasB.StrandFourTerm

open StrandChord StrandChord.Diagram TangleSkeleton

variable {n : ℕ} (R : Type*) [CommRing R]

/-- The diagram on `n` strands of a chord diagram on `n` lines, in the monoid algebra. -/
noncomputable def term (D : JacobiDiagram (linesCircles n 0) Empty) :
    MonoidAlgebra R (Diagram (Fin n)) :=
  MonoidAlgebra.of R _ (ofRaw (chords D))

/-- **The four-term relations of Jacobi diagrams.** For the four diagrams of a four-term relation of
chord diagrams on lines, the sum of the first and the last is equal to the sum of the others or
related to it by a four-term relation of the algebra of chord diagrams. -/
theorem fourTermRel_of_isFourTerm {D₁ D₂ D₃ D₄ : JacobiDiagram (linesCircles n 0) Empty}
    (h : D₁.IsFourTerm D₂ D₃ D₄) : term R D₁ + term R D₄ = term R D₂ + term R D₃ ∨
      FourTermRel R (Fin n) (term R D₁ + term R D₄) (term R D₂ + term R D₃) ∨
      FourTermRel R (Fin n) (term R D₂ + term R D₃) (term R D₁ + term R D₄) := by
  obtain ⟨h₁, h₂, h₃, h₄, S, S', hSS, hS, hS'⟩ := h
  obtain ⟨v, hv, ⟨a, ha⟩, hS⟩ := exists_of_isSTU hS h₁
  obtain ⟨v', hv', ⟨a', ha'⟩, hS'⟩ := exists_of_isSTU hS' h₃
  obtain ⟨σ, φ, hσ, hin, hf, h1, h2, h3⟩ := exists_relabel hSS
  obtain ⟨w, r, hw⟩ := hin v
  have hpair : ∀ k, S'.pair (.inner w (k + r)) = σ (S.pair (.inner v k)) := fun k => by
    rw [← hw, hσ]
  obtain rfl : w = v' := hv' w (0 + r) (mem_ends_of_pair_eq (hpair 0) (by
    rw [← hw, ha]
    exact σ.injective.ne (by simp [foot])))
  rcases hS with ⟨h4, h5⟩ | ⟨a, b, c, hF, h4, h5⟩
  · rcases hS' with ⟨-, h6⟩ | ⟨a, b, c, hF, -⟩
    · exact .inl (by rw [term, term, term, term, h5, h6])
    · have := hpair 1
      rw [h4, hw] at this
      obtain ⟨x, hx⟩ := hF.exists_pair_eq (1 + r)
      exact absurd (hx.symm.trans this) (by simp [foot])
  have hTr := hF.isTripod
  obtain ⟨hma, hmb, hmc⟩ := hF.mem_ends
  have hf0 := hpair 0
  have hf1 := hpair 1
  have hf2 := hpair 2
  rw [hF.pair_zero, hf] at hf0
  rw [hF.pair_one, hf] at hf1
  rw [hF.pair_two, hf] at hf2
  rcases hS' with ⟨h6, -⟩ | ⟨a', b', c', hF', h6, h7⟩
  · have hfoot : ∀ k, ∃ x, S'.pair (.inner w (k + r)) = foot x := by
      intro k
      fin_cases k
      exacts [⟨_, hf0⟩, ⟨_, hf1⟩, ⟨_, hf2⟩]
    obtain ⟨x, hx⟩ := hfoot (1 - r)
    rw [sub_add_cancel, h6] at hx
    exact absurd hx (by simp [foot])
  have hφ : ∀ {a b c}, IsTripod (chords S) a b c → foot a ∈ S.ends → foot b ∈ S.ends →
      foot c ∈ S.ends → resolve (chords S') (φ a) (φ b) (φ c) = resolve (chords S) a b c := by
    intro a b c h ha hb hc
    rw [h3]
    have hm : ∀ {z}, z = a ∨ z = b ∨ z = c ∨ z ∈ Raw.points (chords S) → foot z ∈ S.ends := by
      rintro z (rfl | rfl | rfl | hz)
      exacts [ha, hb, hc, mem_ends_of_mem_points hz]
    exact h.resolve_image h1 fun z w hz hw => h2 z w (hm hz) (hm hw)
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  · obtain rfl := foot_injective (hf0.symm.trans hF'.pair_zero)
    obtain rfl := foot_injective (hf1.symm.trans hF'.pair_one)
    obtain rfl := foot_injective (hf2.symm.trans hF'.pair_two)
    rw [hφ hTr hma hmb hmc] at h6
    rw [hφ hTr.swap hma hmc hmb] at h7
    exact .inl (by rw [term, term, term, term, h4, h5, h6, h7, add_comm])
  · obtain rfl := foot_injective (hf0.symm.trans hF'.pair_one)
    obtain rfl := foot_injective (hf1.symm.trans hF'.pair_two)
    obtain rfl := foot_injective (hf2.symm.trans hF'.pair_zero)
    rw [hφ hTr.rotate.rotate hmc hma hmb] at h6
    rw [hφ hTr.rotate.rotate.swap hmc hmb hma] at h7
    obtain ⟨D, p, q, r, hpq, t0, t1, t2, t3⟩ := hTr.rotate.rotate.exists_fourTerm
    refine .inr (.inr ⟨D, p, q, r, hpq, ?_, ?_⟩)
    · rw [t0, t2, term, term, h5, h6, add_comm]
    · rw [t1, t3, term, term, h4, h7, add_comm]
  · obtain rfl := foot_injective (hf0.symm.trans hF'.pair_two)
    obtain rfl := foot_injective (hf1.symm.trans hF'.pair_zero)
    obtain rfl := foot_injective (hf2.symm.trans hF'.pair_one)
    rw [hφ hTr.rotate hmb hmc hma] at h6
    rw [hφ hTr.rotate.swap hmb hma hmc] at h7
    obtain ⟨D, p, q, r, hpq, t0, t1, t2, t3⟩ := hTr.exists_fourTerm
    refine .inr (.inl ⟨D, p, q, r, hpq, ?_, ?_⟩)
    · rw [t0, t2, term, term, h4, h7]
    · rw [t1, t3, term, term, h5, h6]

/-! ### The two modules -/

/-- A chord diagram has as many chords as its degree says. -/
theorem degree_ofRaw_chords {D : JacobiDiagram (linesCircles n 0) Empty} (hD : D.IsChordDiagram) :
    (ofRaw (chords D)).degree = D.degree := by
  have h1 : D.ends = (Raw.points (chords D)).map ⟨foot, foot_injective⟩ := by
    ext e
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro he
      obtain ⟨j, t, rfl⟩ := hD e he
      obtain ⟨x, hx⟩ := exists_foot_eq j t
      rw [hx] at he ⊢
      exact ⟨x, (mem_points_chords hD).2 he, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_ends_of_mem_points hx
  have h2 : (Raw.points (chords D)).card = 2 * (chords D).card := by
    have h := isValid_chords D
    rw [Raw.points, Finset.card_biUnion fun c hc c' hc' hne => h.2 c hc c' hc' hne,
      Finset.sum_congr rfl fun c hc => Sym2.card_toFinset_of_not_isDiag c (h.1 c hc),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hin : ∀ e ∈ D.ends, e.isInner = false := fun e he => by
    obtain ⟨j, t, rfl⟩ := hD e he
    rfl
  have h3 : D.ends.filter (·.isInner) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he => by simp [hin e he]
  have h4 : D.ends.filter (!·.isInner) = D.ends :=
    Finset.filter_true_of_mem fun e he => by simp [hin e he]
  rw [JacobiDiagram.degree, h3, h4, h1, Finset.card_map, h2, degree_ofRaw (isValid_chords D)]
  simp

/-- **The four-term relations of the algebra of chord diagrams** come from those of Jacobi
diagrams. -/
theorem exists_isFourTerm_of_fourTermRel {x y : MonoidAlgebra R (Diagram (Fin n))}
    (h : FourTermRel R (Fin n) x y) : ∃ D₁ D₂ D₃ D₄ : JacobiDiagram (linesCircles n 0) Empty,
      D₁.IsFourTerm D₂ D₃ D₄ ∧ x = term R D₁ + term R D₄ ∧ y = term R D₂ + term R D₃ := by
  obtain ⟨D, p, q, r, hpq, rfl, rfl⟩ := h
  obtain ⟨C, a, b, c, h, h0, h1, h2, h3⟩ := exists_isTripod (isFourTermQuad_fourTerm hpq r)
  refine ⟨_, _, _, _, h.isFourTerm, ?_, ?_⟩
  · rw [term, term, chords_ofChords, chords_ofChords, h0, h2]
    rfl
  · rw [term, term, chords_ofChords, chords_ofChords, h1, h3]
    rfl

variable (m : ℕ)

/-- The class of the chords of a chord diagram on lines respects isomorphisms and the four-term
relations. -/
theorem chordRelations_le_ker : chordRelations R (linesCircles n 0) m ≤ LinearMap.ker
    (Finsupp.linearCombination R fun D : (linesCircles n 0).ChordGenerator m =>
      ChordAlgebra.of R (Fin n) (ofRaw (chords D.1))) := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩)
  · simp [ofRaw_chords_eq D.2.1 h]
  · have key : ChordAlgebra.mk R (Fin n) (term R (D 0).1 + term R (D 3).1) =
        ChordAlgebra.mk R (Fin n) (term R (D 1).1 + term R (D 2).1) := by
      rcases fourTermRel_of_isFourTerm R h with h | h | h
      · rw [h]
      · exact RingQuot.mkAlgHom_rel R h
      · exact (RingQuot.mkAlgHom_rel R h).symm
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub,
      Finsupp.linearCombination_single, one_smul]
    rw [map_add, map_add, ← sub_eq_zero] at key
    refine Eq.trans ?_ key
    show ChordAlgebra.mk R (Fin n) (term R _) - ChordAlgebra.mk R (Fin n) (term R _) -
      ChordAlgebra.mk R (Fin n) (term R _) + ChordAlgebra.mk R (Fin n) (term R _) = _
    abel

/-- The linear map from the module of chord diagrams with `m` chords on `n` lines to the algebra of
chord diagrams on `n` strands. -/
noncomputable def toAlgebra : ChordModule R (linesCircles n 0) m →ₗ[R] ChordAlgebra R (Fin n) :=
  Submodule.liftQ _ _ (chordRelations_le_ker R m)

/-- The value of this map on the class of a diagram is the class of its chords. -/
theorem toAlgebra_mk (D : (linesCircles n 0).ChordGenerator m) :
    toAlgebra R m (Submodule.Quotient.mk (.single D 1)) =
      ChordAlgebra.of R (Fin n) (ofRaw (chords D.1)) :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)

variable {m} in
/-- The chord diagram on `n` lines of a diagram on `n` strands. -/
noncomputable def generator (D : Diagram (Fin n)) (hD : D.degree = m) :
    (linesCircles n 0).ChordGenerator m :=
  ⟨ofChords D.chords D.isValid_chords, isChordDiagram_ofChords _, by
    rw [← degree_ofRaw_chords (isChordDiagram_ofChords _), chords_ofChords, ofRaw_chords, hD]⟩

open Classical in
/-- The class of a diagram on `n` strands in the module of chord diagrams with `m` chords on `n`
lines; it is zero if the diagram has another number of chords. -/
noncomputable def classOf (D : Diagram (Fin n)) : ChordModule R (linesCircles n 0) m :=
  if hD : D.degree = m then Submodule.Quotient.mk (.single (generator D hD) 1) else 0

variable {m} in
/-- The class of a chord diagram on lines is the class of the diagram of its chords. -/
theorem classOf_ofRaw_chords (D : (linesCircles n 0).ChordGenerator m) :
    classOf R m (ofRaw (chords D.1)) = Submodule.Quotient.mk (.single D 1) := by
  have hd : (ofRaw (chords D.1)).degree = m := (degree_ofRaw_chords D.2.1).trans D.2.2
  rw [classOf, dif_pos hd]
  symm
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span (.inl ⟨D, _, ?_, rfl⟩)
  have hv := isValid_chords D.1
  refine isIso_of_image D.2.1 (generator _ hd).2.1 (φ := Raw.rank (Raw.points (chords D.1)))
    (fun _ _ => rfl) (fun x hx y _ => Raw.rank_lt_rank hx) ?_
  rw [generator, chords_ofChords, chords_ofRaw_of_isValid hv]
  rfl

/-- The classes of the diagrams of a four-term relation. -/
theorem classOf_of_isFourTermQuad {T : Fin 4 → Diagram (Fin n)} (hT : IsFourTermQuad T) :
    classOf R m (T 0) + classOf R m (T 2) = classOf R m (T 1) + classOf R m (T 3) := by
  obtain ⟨C, a, b, c, h, h0, h1, h2, h3⟩ := exists_isTripod hT
  have hd : ∀ {a b c}, IsTripod C a b c → (resolve C a b c).degree = C.card + 2 :=
    fun h => h.degree_resolve
  by_cases hm : C.card + 2 = m
  · have hG : ∀ {a b c} (h : IsTripod C a b c), ∃ G : (linesCircles n 0).ChordGenerator m,
        G.1 = ofChords _ h.isValid_resolveChords ∧
          classOf R m (resolve C a b c) = Submodule.Quotient.mk (.single G 1) := by
      intro a b c h
      have hc := isChordDiagram_ofChords h.isValid_resolveChords
      refine ⟨⟨_, hc, ?_⟩, rfl, ?_⟩
      · rw [← degree_ofRaw_chords hc, chords_ofChords]
        exact (hd h).trans hm
      · rw [← classOf_ofRaw_chords, chords_ofChords]
        rfl
    obtain ⟨G₁, e1, g1⟩ := hG h
    obtain ⟨G₂, e2, g2⟩ := hG h.swap
    obtain ⟨G₃, e3, g3⟩ := hG h.rotate
    obtain ⟨G₄, e4, g4⟩ := hG h.rotate.swap
    have hrel : Finsupp.single G₁ (1 : R) - .single G₂ 1 - .single G₃ 1 + .single G₄ 1 ∈
        chordRelations R (linesCircles n 0) m := by
      refine Submodule.subset_span (.inr ⟨![G₁, G₂, G₃, G₄], ?_, rfl⟩)
      show G₁.1.IsFourTerm G₂.1 G₃.1 G₄.1
      rw [e1, e2, e3, e4]
      exact h.isFourTerm
    rw [h0, h1, h2, h3, g1, g2, g3, g4, ← sub_eq_zero]
    rw [← Submodule.Quotient.mk_eq_zero] at hrel
    rw [← hrel]
    simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub]
    abel
  · have hz : ∀ {a b c}, IsTripod C a b c → classOf R m (resolve C a b c) = 0 := fun h =>
      dif_neg (by rwa [hd h])
    rw [h0, h1, h2, h3, hz h, hz h.swap, hz h.rotate, hz h.rotate.swap]

/-- **The module of chord diagrams on lines.** The module of chord diagrams with `m` chords on `n`
lines is the part of degree `m` of the algebra of chord diagrams on `n` strands: the class of a
diagram corresponds to the class of its chords. -/
theorem exists_linearEquiv : ∃ e : ChordModule R (linesCircles n 0) m ≃ₗ[R]
    ChordAlgebra.degreePart R (Fin n) m, ∀ D : (linesCircles n 0).ChordGenerator m,
      (e (Submodule.Quotient.mk (.single D 1)) : ChordAlgebra R (Fin n)) =
        ChordAlgebra.of R (Fin n) (ofRaw (chords D.1)) := by
  let g := ChordAlgebra.liftLinear R (classOf R m (n := n)) fun T => classOf_of_isFourTermQuad R m
  have hcomp : g ∘ₗ toAlgebra R m = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
    show g (toAlgebra R m (Submodule.Quotient.mk (.single D 1))) = _
    rw [toAlgebra_mk, ChordAlgebra.liftLinear_of, classOf_ofRaw_chords]
    rfl
  have hinj : Function.Injective (toAlgebra R m (n := n)) :=
    Function.LeftInverse.injective (g := g) fun x => LinearMap.congr_fun hcomp x
  have hrange : LinearMap.range (toAlgebra R m (n := n)) = ChordAlgebra.degreePart R (Fin n) m := by
    rw [toAlgebra, Submodule.range_liftQ, Finsupp.range_linearCombination, ChordAlgebra.degreePart]
    congr 1
    ext x
    constructor
    · rintro ⟨D, rfl⟩
      exact ⟨_, (degree_ofRaw_chords D.2.1).trans D.2.2, rfl⟩
    · rintro ⟨E, hE, rfl⟩
      refine ⟨generator E hE, ?_⟩
      show ChordAlgebra.of R (Fin n) (ofRaw (chords (ofChords E.chords E.isValid_chords))) = _
      rw [chords_ofChords, ofRaw_chords]
  exact ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange),
    fun D => toAlgebra_mk R m D⟩

end SharedLemmasB.StrandFourTerm
