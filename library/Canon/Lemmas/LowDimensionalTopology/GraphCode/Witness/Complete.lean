/-
An isomorphism of the graphs in a choice has a passing witness.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Graph

/-!
# Completeness of witnesses

An isomorphism of two presented graphs in a choice gives at each vertex a certificate and
conjugators with which it acts exactly by its matrices.  These make an isomorphism of the graphs
with the same vertices, darts and matrices, and the isomorphism of the groups of that one, with
derivations, is a passing witness.

## Main results

* `LowDimensionalTopology.GraphData.exists_witnessTest`.

This file contains auxiliary lemmas only.
-/

open NormalSurfaces.Conjugacy (GenWord)
open LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology.GraphData

variable {K K' : Type} [Group K] [Group K'] {n n' : ℕ} {D D' : Type}
  {Γ : GraphGroup K (Fin n) D} {Γ' : GraphGroup K' (Fin n') D'} {A A' : GraphData}
  {X : MarkedGraph Γ fun v : Fin n => listedGroup (A.pres v)}
  {X' : MarkedGraph Γ' fun v : Fin n' => listedGroup (A'.pres v)}
  {ι : listedGroup A.whole ≃* Γ.Group} {ι' : listedGroup A'.whole ≃* Γ'.Group}
  {dartAt : Fin A.glues.length ≃ D} {dartAt' : Fin A'.glues.length ≃ D'}

variable (h : IsPresented A X ι dartAt) (h' : IsPresented A' X' ι' dartAt')

include h h'

/-- An isomorphism of two vertices with exact actions at the darts of the first has a witness. -/
theorem exists_vertexWitness {v : Fin n} {w : Fin n'}
    {ψ : listedGroup (A.pres v) ≃* listedGroup (A'.pres w)}
    (hpar : KeepsParity (X.vertex v) (X'.vertex w) ψ) {b : Bool} {k : Member}
    {o : Option (List GenWord)} {σ : D → D'} {M : D → Matrix (Fin 2) (Fin 2) ℤ}
    (hact : ∀ d, Γ.src d = v → X'.num (σ d) ∈ (X'.vertex w).ends ∧
      ((X.vertex v).mark (X.num d)).ActsBy ψ.toMonoidHom ((X'.vertex w).mark (X'.num (σ d))) (M d))
    (hb : b = false → wordLies o ψ ∧ (∀ a ∈ k.1.2, a.1.1 ∈ (X.vertex v).ends) ∧ ∃ σ₀ N,
      InMember (X.vertex v) (X'.vertex w) k ψ σ₀ N ∧
        ∀ d, Γ.src d = v → σ₀ (X.num d) = X'.num (σ d) ∧ N (X.num d) = M d) :
    ∃ (c : IsoCert) (x : List ℤ) (Es : List EndWitness) (Ms : List (ℕ × GenWord × Derivation))
      (q : GenWord × List Derivation),
      (∀ u, ψ (listedVal _ u) = listedVal _ (substitute c.1.1.1 u)) ∧
      ∀ p, vertexTest A A' v w ((c, x), Es, Ms, q, p) = true ∧
        (b || memberTest A A' v w ((c, x), Es, Ms, q, p) k o) = true ∧
        ∀ d, Γ.src d = v → ∀ i < (A.ends v).length, (A.endAt v i).1 = X.num d →
          vertexEndTest A A' v w ((c, x), Es, Ms, q, p) i = true ∧
          (A'.endAt w (VertexWitness.endWitness ((c, x), Es, Ms, q, p) i).1.1).1 = X'.num (σ d) ∧
          const (VertexWitness.endWitness ((c, x), Es, Ms, q, p) i).1.2 = M d := by
  classical
  cases b with
  | false =>
    obtain ⟨hlies, hmem, σ₀, N, hin, hsame⟩ := hb rfl
    obtain ⟨c, x, Es, Ms, q, hψ, hc, hW⟩ := exists_memberTest h h' hin hlies hmem
    refine ⟨c, x, Es, Ms, q, hψ, fun p => ⟨vertexTest_of_keepsParity h h' hψ hc hpar,
      (hW p).1, fun d hd i hi he => ?_⟩⟩
    obtain ⟨e1, e2⟩ := (hW p).2 (X.num d) (hd ▸ X.num_mem d)
    obtain ⟨f1, f2⟩ := endImage_endAt h (A' := A') (w := w) (W := ((c, x), Es, Ms, q, p)) hi
    rw [he] at f1 f2
    refine ⟨?_, f1.symm.trans (e1.trans (hsame d hd).1), f2.symm.trans (e2.trans (hsame d hd).2)⟩
    simp only [vertexEndTest, Bool.and_eq_true, decide_eq_true_eq]
    exact (memberTest_iff.1 (hW p).1).1 i hi
  | true =>
    obtain ⟨c, hc, hψ⟩ := exists_isoTest ψ
    have hE : ∀ i, ∃ E : EndWitness, ∀ d, Γ.src d = v → i < (A.ends v).length →
        (A.endAt v i).1 = X.num d → E.1.1 < (A'.ends w).length ∧
          (A'.endAt w E.1.1).1 = X'.num (σ d) ∧ const E.1.2 = M d ∧
          endTest (A'.pres w) c.1.1.1 E.1.2 (A.endAt v i).2 (A'.endAt w E.1.1).2 E.2 = true :=
      fun i => by
        by_cases hd : ∃ d, Γ.src d = v ∧ i < (A.ends v).length ∧ (A.endAt v i).1 = X.num d
        · obtain ⟨d, hd, hi, he⟩ := hd
          obtain ⟨E, hE⟩ := exists_endWitness h h' (ψ := ψ.toMonoidHom) hψ hi (hact d hd).1
            (he.symm ▸ (hact d hd).2)
          exact ⟨E, fun d' _ _ he' => X.num_injective (he.symm.trans he') ▸ hE⟩
        · exact ⟨((0, (0, 0), (0, 0)), [], []), fun d hd' hi he =>
            absurd ⟨d, hd', hi, he⟩ hd⟩
    choose E hE using hE
    refine ⟨c, [], (List.range (A.ends v).length).map E, [], ([], []), hψ, fun p =>
      ⟨vertexTest_of_keepsParity h h' hψ hc hpar, rfl, fun d hd i hi he => ?_⟩⟩
    have hget : VertexWitness.endWitness ((c, []), (List.range (A.ends v).length).map E, [],
        ([], []), p) i = E i := by
      simp [VertexWitness.endWitness, hi]
    obtain ⟨h1, h2, h3, h4⟩ := hE i d hd hi he
    simp only [vertexEndTest, hget, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h4⟩, h2, h3⟩

variable {T T' : EndsCode} {table : MemberTable} {L : LiesTable} {c : Choice}
  (hX : X.HasNumbers T)
  (htable : MarkedGraph.IsTable X X' T T' table fun v w i => wordsLie L (v : ℕ) w i)

include hX htable

/-- **An isomorphism of the graphs in a choice has a passing witness.** -/
theorem exists_witnessTest (hc : c ∈ choices T T' table) {I : GraphGroup.Iso Γ Γ'}
    (hI : MarkedGraph.InChoice X X' T table (fun v w i => wordsLie L (v : ℕ) w i) c I) :
    ∃ W, witnessTest A A' T table L c W = true := by
  classical
  obtain ⟨-, -, hpos, -, -, habs, -⟩ := mem_choices.1 hc
  have hkept := (MarkedGraph.family_spec hX htable hpos habs hI.vertex).2.2.1
  obtain ⟨M, hM, heq, hdata⟩ := hI.exists_data
  choose cv x Es Ms q hψ hW using fun v : Fin n => exists_vertexWitness h h'
    (hI.parity v) (b := isAbsorbing T v) (k := memberAt table c v) (o := liesAt L c v)
    (σ := I.dartEquiv) (M := M)
    (fun d hd => by
      subst hd
      exact ⟨I.src_eq d ▸ X'.num_mem _, hM d⟩)
    (fun hb => by
      have hv : (v : ℕ) ∉ T.2.1 := by rwa [← isAbsorbing_iff, Bool.not_eq_true]
      obtain ⟨hlies, σ₀, N, hin, hsame⟩ := hdata v hv
      obtain ⟨hmem, hw, -⟩ := hkept v hv
      refine ⟨?_, fun a ha => ((htable.members _ _ hv hw).mem_ends _
        (List.mem_of_getElem? hmem) _).1 ⟨a, ha, rfl⟩, σ₀, N, hin, hsame⟩
      simp only [liesAt, hI.vertex v]
      exact hlies)
  choose j hj hnum using fun d => h.exists_endAt (X.num_mem d)
  let V₀ : Fin n → VertexWitness := fun v => ((cv v, x v), Es v, Ms v, q v, ([], []))
  have hend := fun d => (hW (Γ.src d) ([], [])).2.2 d rfl (j d) (hj d) (hnum d)
  have hψ' : ∀ v u, X.vertexMap X' I v (listedVal _ u) =
      listedVal _ (substitute (V₀ v).images u) := hψ
  -- the isomorphism with the exact conjugators
  obtain ⟨cc, hcc⟩ : ∃ cc : ∀ d, listedGroup (A'.pres (I.vertexEquiv (Γ.src d))), ∀ d,
      cc d = listedVal _ ((V₀ (Γ.src d)).endWitness (j d)).2.1 := ⟨_, fun _ => rfl⟩
  have hact : ∀ d, MarkedEnd.ActsExactly (X.vertexMap X' I (Γ.src d)).toMonoidHom (cc d)
      ((X.vertex _).mark (X.num d)) ((X'.vertex _).mark (X'.num (I.dartEquiv d))) (M d) :=
    fun d => by
      obtain ⟨ht, e1, e2⟩ := hend d
      obtain ⟨-, ha⟩ := actsExactly_of_vertexEndTest h h'
        (ψ := (X.vertexMap X' I _).toMonoidHom) (hψ' _) (hj d) ht
      rw [hcc, ← hnum d, ← e1, ← e2]
      exact ha
  let J := MarkedGraph.isoOfExact (X := X) (X' := X') (π := I.vertexEquiv) (σ := I.dartEquiv)
    I.src_eq I.rev_eq (X.vertexMap X' I) M cc hact heq
  obtain ⟨Φ, p, -, hΦv, hΦd⟩ := J.exists_mulEquiv
  obtain ⟨ce, hce, he⟩ := exists_isoTest ((ι.trans Φ).trans ι'.symm)
  choose P hP using fun v => exists_listedVal_eq (ι'.symm (p v))
  have hds : ∀ v : Fin n, ∃ ds, conjImagesTest A'.whole
      ((List.range (A.pres v).1).map fun k =>
        substitute (A'.inclWords (I.vertexEquiv v)) ((V₀ v).images.getD k []))
      ((List.range (A.pres v).1).map fun k => substitute ce.1.1.1 ((A.inclWords v).getD k []))
      (P v, ds) = true := fun v => by
    refine exists_conjImagesTest (P v) (by simp) fun k hk => ?_
    rw [List.length_map, List.length_range] at hk
    have hget : ∀ f : ℕ → GenWord, ((List.range (A.pres v).1).map f).getD k [] = f k :=
      fun f => by simp [hk]
    rw [hget, hget, ← he, ← listedVal_substitute_single (A.inclWords v), hP]
    simp only [MulEquiv.trans_apply, h.incl]
    have hJ : J.grpEquiv v (X.equiv v (listedVal _ [(k, true)])) =
        X'.equiv _ (listedVal _ ((V₀ v).images.getD k [])) := by
      show X'.equiv _ (X.vertexMap X' I v ((X.equiv v).symm (X.equiv v _))) = _
      rw [MulEquiv.symm_apply_apply, hψ', listedVal_substitute_single]
      rfl
    rw [hΦv, hJ, map_mul, map_mul, map_inv]
    erw [← h'.incl, MulEquiv.symm_apply_apply]
    rfl
  choose ds hds using hds
  let Wv : Fin n → VertexWitness := fun v => ((cv v, x v), Es v, Ms v, q v, (P v, ds v))
  -- the derivation of a glue
  let place : D → ℕ × ℕ := fun d => ((Γ.src d : ℕ), j d)
  let im : Fin A.glues.length → ℕ := fun i => (dartAt'.symm (I.dartEquiv (dartAt i))).val
  have hrel : ∀ i : Fin A.glues.length, ∃ dv, isTrivialWord A'.whole
      (substitute ce.1.1.1 (A.glueAt i).2 ++ FreeGroup.invRev
        ((P (Γ.src (dartAt i)) ++ substitute (A'.inclWords (I.vertexEquiv (Γ.src (dartAt i))))
            ((V₀ (Γ.src (dartAt i))).endWitness (j (dartAt i))).2.1) ++
          (A'.glueAt (im i)).2 ++
          FreeGroup.invRev (P (Γ.src (Γ.rev (dartAt i))) ++
            substitute (A'.inclWords (I.vertexEquiv (Γ.src (Γ.rev (dartAt i)))))
              ((V₀ (Γ.src (Γ.rev (dartAt i)))).endWitness (j (Γ.rev (dartAt i)))).2.1))) dv =
        true := fun i => by
    refine exists_isTrivialWord ?_
    simp only [listedVal_append, listedVal_invRev, mul_inv_eq_one, ← he, hP]
    simp only [MulEquiv.trans_apply, h.dart]
    rw [hΦd, map_mul, map_mul, map_inv]
    show _ * ι'.symm (Γ'.vert (I.vertexEquiv (Γ.src (dartAt i))) (X'.equiv _ (cc _)) *
      Γ'.dart (I.dartEquiv (dartAt i)) *
      (Γ'.vert (I.vertexEquiv (Γ.src (Γ.rev (dartAt i))))
        (X'.equiv _ (cc (Γ.rev (dartAt i)))))⁻¹) * _ = _
    rw [hcc, hcc, ← h'.incl, ← h'.incl,
      show Γ'.dart (I.dartEquiv (dartAt i)) =
        Γ'.dart (dartAt' (dartAt'.symm (I.dartEquiv (dartAt i)))) by rw [Equiv.apply_symm_apply],
      ← h'.dart, map_mul, map_mul, map_inv]
    simp only [MulEquiv.symm_apply_apply, GraphGroup.tgt, mul_inv_rev, im, mul_assoc]
  choose dv hdv using hrel
  let G : Fin A.glues.length → GlueWitness := fun i =>
    ((place (dartAt i), place (Γ.rev (dartAt i)), im i), dv i)
  obtain ⟨W, hW₀⟩ : ∃ W : GraphWitness, W = (ce, List.ofFn Wv, List.ofFn G) := ⟨_, rfl⟩
  have hget : ∀ i : Fin A.glues.length, W.glueWitness i = G i := fun i => by
    simp [hW₀, GraphWitness.glueWitness]
  have hVget : ∀ v : Fin n, W.vertexAt v = Wv v := fun v => by
    simp [hW₀, GraphWitness.vertexAt]
  have hwords : W.words = ce.1.1.1 := by rw [hW₀]; rfl
  have hglue : ∀ d, glueEndTest A A' T c W (place d) (X.num d) = true ∧
      imageNumber A' c W (place d) = X'.num (I.dartEquiv d) ∧
      const (placeConstants W (place d)) = M d := fun d => by
    obtain ⟨t1, t2, t3⟩ := (hW (Γ.src d) (P _, ds _)).2.2 d rfl (j d) (hj d) (hnum d)
    simp only [glueEndTest, imageNumber, placeConstants, place, hVget, hI.vertex,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hX.length_eq.symm ▸ (Γ.src d).2, hj d⟩, hnum d⟩, t1⟩, t2, t3⟩
  refine ⟨W, witnessTest_iff.2 ⟨by rw [hW₀]; exact hce, ?_, fun v hv => ?_,
    fun i hi => ?_, fun i hi k hk hik => ?_⟩⟩
  · have : Finite D := Finite.of_equiv _ dartAt
    simpa [Nat.card_congr dartAt.symm, Nat.card_congr dartAt'.symm] using
      Nat.card_congr I.dartEquiv
  · obtain ⟨v, rfl⟩ : ∃ u : Fin n, (u : ℕ) = v := ⟨⟨v, hX.length_eq ▸ hv⟩, rfl⟩
    obtain ⟨t1, t2, -⟩ := hW v (P v, ds v)
    simp only [vertexPartTest, hVget, hI.vertex v, hwords, Bool.and_eq_true]
    exact ⟨⟨t1, t2⟩, hds v⟩
  · obtain ⟨i, rfl⟩ : ∃ k : Fin A.glues.length, (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨g1, g2, g3⟩ := h.glueAt_fst i
    obtain ⟨f1, f2, f3⟩ := h'.glueAt_fst (dartAt'.symm (I.dartEquiv (dartAt i)))
    rw [Equiv.apply_symm_apply] at f1 f2 f3
    rw [I.rev_eq] at f2
    refine gluePartTest_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [glueRelator, hget, g1, g2, g3, G, im]
    · exact (hglue _).1
    · exact (hglue _).1
    · exact (dartAt'.symm _).2
    · rw [(hglue _).2.1, (hglue _).2.1]
      exact Prod.ext f1 f2
    · rw [f3, (hglue _).2.2, (hglue _).2.2]
      exact heq _
    · simp only [placeWord, place, hVget, hI.vertex, hwords]
      exact hdv i
  · obtain ⟨i, rfl⟩ : ∃ u : Fin A.glues.length, (u : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ u : Fin A.glues.length, (u : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    simp only [hget, G, im] at hik
    exact congrArg Fin.val
      (dartAt.injective (I.dartEquiv.injective (dartAt'.symm.injective (Fin.ext hik))))

end LowDimensionalTopology.GraphData
