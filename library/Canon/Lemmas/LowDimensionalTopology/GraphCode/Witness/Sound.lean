/-
A passing witness gives an isomorphism of the graphs in the choice.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Graph

/-!
# Soundness of witnesses

A passing witness gives an isomorphism of the graphs in the choice, with exact actions at the
darts, and its word map is the isomorphism of the groups of the graphs that has the formulas of
this isomorphism on the vertices and the darts.

## Main results

* `LowDimensionalTopology.GraphData.exists_inChoice_of_witnessTest`.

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
  {T T' : EndsCode} {table : MemberTable} {L : LiesTable} {c : Choice} {W : GraphWitness}

variable (h : IsPresented A X ι dartAt) (h' : IsPresented A' X' ι' dartAt')
  (hX : X.HasNumbers T) (hX' : X'.HasNumbers T')

include hX hX'

/-- The vertices of a choice are moved by a bijection. -/
theorem exists_vertexEquiv (hc : c ∈ choices T T' table) :
    ∃ π : Fin n ≃ Fin n', ∀ v : Fin n, c.1.getD v 0 = π v := by
  obtain ⟨⟨π₀, hπ₀⟩, -, -, hnn, -⟩ := mem_choices.1 hc
  exact ⟨(finCongr hX.length_eq.symm).trans (π₀.trans (finCongr (hnn.trans hX'.length_eq))),
    fun v => by simp [hπ₀, hX.length_eq]⟩

omit hX' in
include h in
/-- A passing end of a glue is at the start of the dart. -/
theorem glueEndTest_spec {p : ℕ × ℕ} {d : D} {j : ℕ} (hj : j < (A.ends (Γ.src d)).length)
    (he : (A.endAt (Γ.src d) j).1 = X.num d)
    (ht : glueEndTest A A' T c W p (X.num d) = true) :
    p = ((Γ.src d : ℕ), j) ∧
      vertexEndTest A A' (Γ.src d) (c.1.getD (Γ.src d) 0) (W.vertexAt (Γ.src d)) j = true := by
  simp only [glueEndTest, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ht
  obtain ⟨hv, hi, hnum, hend⟩ := ht
  obtain ⟨v, i⟩ := p
  obtain ⟨v, rfl⟩ : ∃ u : Fin n, (u : ℕ) = v := ⟨⟨v, hX.length_eq ▸ hv⟩, rfl⟩
  obtain rfl : v = Γ.src d :=
    hX.disjoint _ _ _ (hnum ▸ (h.endAt_spec hi).1) (X.num_mem d)
  obtain rfl : i = j := h.endAt_injective hi hj (hnum.trans he.symm)
  exact ⟨rfl, hend⟩

include h h'

/-- **A passing witness gives an isomorphism of the graphs in the choice**, and its word map is
the isomorphism of the groups with the formulas of this isomorphism. -/
theorem exists_inChoice_of_witnessTest (hc : c ∈ choices T T' table)
    (ht : witnessTest A A' T table L c W = true) :
    ∃ (I : GraphGroup.Iso Γ Γ') (Ψ : Γ.Group ≃* Γ'.Group) (p : Fin n → Γ'.Group),
      MarkedGraph.InChoice X X' T table (fun v w i => wordsLie L (v : ℕ) w i) c I ∧
      (∀ v a, Ψ (Γ.vert v a) = p v * Γ'.vert _ (I.grpEquiv v a) * (p v)⁻¹) ∧
      (∀ d, Ψ (Γ.dart d) = p (Γ.src d) * I.dartValue d * (p (Γ.tgt d))⁻¹) ∧
      ∀ u, ι'.symm (Ψ (ι (listedVal _ u))) = listedVal _ (substitute W.words u) := by
  classical
  obtain ⟨hiso, hlen, hverts, hglues, hinj⟩ := witnessTest_iff.1 ht
  obtain ⟨π, hπ⟩ := exists_vertexEquiv hX hX' hc
  obtain ⟨e, he⟩ := exists_mulEquiv_of_isoTest hiso
  replace he : ∀ u, e (listedVal _ u) = listedVal _ (substitute W.words u) := he
  simp only [vertexPartTest, Bool.and_eq_true, and_assoc] at hverts
  have hv : ∀ v : Fin n, (v : ℕ) < T.1.length := fun v => hX.length_eq.symm ▸ v.2
  choose ψ hψ hpar using fun v : Fin n =>
    exists_of_vertexTest h h' (w := π v) (hπ v ▸ (hverts v (hv v)).1)
  choose j hj hnum using fun d => h.exists_endAt (X.num_mem d)
  -- the glue of a dart and its image
  have hdart : ∀ d, (A.glueAt (dartAt.symm d)).1.1.1 = X.num d ∧
      (A.glueAt (dartAt.symm d)).1.1.2 = X.num (Γ.rev d) ∧
      const (A.glueAt (dartAt.symm d)).1.2 = X.mat d := fun d => by
    simpa using h.glueAt_fst (dartAt.symm d)
  have hglue := fun d => gluePartTest_iff.1 (hglues (dartAt.symm d) (dartAt.symm d).2)
  have hp : ∀ d, (W.glueWitness (dartAt.symm d)).1.1 = ((Γ.src d : ℕ), j d) ∧
      (W.glueWitness (dartAt.symm d)).1.2.1 = ((Γ.src (Γ.rev d) : ℕ), j (Γ.rev d)) ∧
      vertexEndTest A A' (Γ.src d) (π (Γ.src d)) (W.vertexAt (Γ.src d)) (j d) = true := fun d => by
    obtain ⟨h1, h2, -⟩ := hglue d
    rw [(hdart d).1] at h1
    rw [(hdart d).2.1] at h2
    obtain ⟨e1, e1'⟩ := glueEndTest_spec h hX (hj d) (hnum d) h1
    exact ⟨e1, (glueEndTest_spec h hX (hj _) (hnum _) h2).1, hπ (Γ.src d) ▸ e1'⟩
  choose img himg using fun d => (⟨dartAt' ⟨_, (hglue d).2.2.1⟩, by simp⟩ :
    ∃ e : D', (dartAt'.symm e : ℕ) = (W.glueWitness (dartAt.symm d)).1.2.2)
  have himgnum : ∀ d, X'.num (img d) =
        (A'.endAt (π (Γ.src d)) ((W.vertexAt (Γ.src d)).endWitness (j d)).1.1).1 ∧
      X'.num (Γ'.rev (img d)) = (A'.endAt (π (Γ.src (Γ.rev d)))
        ((W.vertexAt (Γ.src (Γ.rev d))).endWitness (j (Γ.rev d))).1.1).1 ∧
      const (A'.glueAt (W.glueWitness (dartAt.symm d)).1.2.2).1.2 = X'.mat (img d) := fun d => by
    obtain ⟨h1, h2, h3⟩ := h'.glueAt_fst (dartAt'.symm (img d))
    rw [Equiv.apply_symm_apply, himg d] at h1 h2 h3
    have hpair := (hglue d).2.2.2.1
    simp only [(hp d).1, (hp d).2.1, imageNumber, hπ, Prod.ext_iff] at hpair
    exact ⟨h1.symm.trans hpair.1, h2.symm.trans hpair.2, h3⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ∀ d, listedGroup (A'.pres (π (Γ.src d))), ∀ d,
      cc d = listedVal _ ((W.vertexAt (Γ.src d)).endWitness (j d)).2.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : D → Matrix (Fin 2) (Fin 2) ℤ,
      ∀ d, M d = const ((W.vertexAt (Γ.src d)).endWitness (j d)).1.2 := ⟨_, fun _ => rfl⟩
  have hact : ∀ d, MarkedEnd.ActsExactly (ψ (Γ.src d)).toMonoidHom (cc d)
      ((X.vertex _).mark (X.num d)) ((X'.vertex (π (Γ.src d))).mark (X'.num (img d)))
      (M d) := fun d => by
    rw [← hnum d, (himgnum d).1, hcc, hM]
    exact (actsExactly_of_vertexEndTest h h' (ψ := (ψ _).toMonoidHom) (hψ _) (hj d)
      (hp d).2.2).2
  have hsrc : ∀ d, Γ'.src (img d) = π (Γ.src d) := fun d =>
    hX'.disjoint _ _ _ (X'.num_mem _) ((himgnum d).1 ▸ (h'.endAt_spec
      (actsExactly_of_vertexEndTest h h' (ψ := (ψ _).toMonoidHom) (hψ _) (hj d)
        (hp d).2.2).1).1)
  have hrev : ∀ d, Γ'.rev (img d) = img (Γ.rev d) := fun d =>
    X'.num_injective ((himgnum d).2.1.trans (himgnum (Γ.rev d)).1.symm)
  have himginj : Function.Injective img := fun d d' hdd => by
    exact dartAt.symm.injective (Fin.ext (hinj _ (dartAt.symm d).2 _ (dartAt.symm d').2
      ((himg d).symm.trans (hdd ▸ himg d'))))
  have : Finite D := Finite.of_equiv _ dartAt
  have : Finite D' := Finite.of_equiv _ dartAt'
  obtain ⟨σ, hσ⟩ : ∃ σ : D ≃ D', ∀ d, σ d = img d := ⟨Equiv.ofBijective img
    ((Nat.bijective_iff_injective_and_card img).2
    ⟨himginj, by rw [← Nat.card_congr dartAt, ← Nat.card_congr dartAt', Nat.card_fin,
      Nat.card_fin, hlen]⟩), fun _ => rfl⟩
  obtain rfl : img = σ := funext fun d => (hσ d).symm
  have heq : ∀ d, X'.mat (σ d) * M d = M (Γ.rev d) * X.mat d := fun d => by
    have := (hglue d).2.2.2.2.1
    rw [(himgnum d).2.2, (hdart d).2.2, (hp d).1, (hp d).2.1] at this
    rw [hM, hM]
    exact this
  let I := MarkedGraph.isoOfExact (X := X) (X' := X') (π := π) (σ := σ) hsrc hrev ψ M cc hact heq
  have hmap :=
    MarkedGraph.vertexMap_isoOfExact hsrc hrev ψ M cc hact heq
  let P : Fin n → GenWord := fun v => (W.vertexAt v).2.2.2.2.1
  refine ⟨I, (ι.symm.trans e).trans ι', fun v => ι' (listedVal _ (P v)),
    ⟨hπ, fun v => hmap v ▸ hpar v, M, fun d => hmap _ ▸ (hact d).actsAt.actsBy, heq,
      fun v hvT => ?_⟩, fun v a => ?_, fun d => ?_,
    fun u => by simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, he]⟩
  · have hmem : memberTest A A' v (π v) (W.vertexAt v) (memberAt table c v) (liesAt L c v) =
        true := by
      have := (hverts v (hv v)).2.1
      rw [Bool.or_eq_true, isAbsorbing_iff, hπ v] at this
      exact this.resolve_left hvT
    obtain ⟨hlies, hin⟩ := inMember_of_memberTest h h' (hψ v) hmem
    refine ⟨hmap v ▸ ?_, _, _, hmap v ▸ hin, fun d hd => ?_⟩
    · simp only [liesAt, hπ v] at hlies
      exact hlies
    · subst hd
      obtain ⟨e1, e2⟩ := endImage_endAt h (A' := A') (w := π (Γ.src d))
        (W := W.vertexAt (Γ.src d)) (hj d)
      rw [← hnum d]
      exact ⟨e1.trans (himgnum d).1.symm, e2.trans (hM d).symm⟩
  · obtain ⟨y, rfl⟩ := (X.equiv v).surjective a
    refine DFunLike.congr_fun (listedHom_ext
      (φ := ((ι.symm.trans e).trans ι').toMonoidHom.comp
        ((Γ.vert v).comp (X.equiv v).toMonoidHom))
      (ψ := (MulAut.conj (ι' (listedVal _ (P v)))).toMonoidHom.comp
        ((Γ'.vert _).comp ((X'.equiv (π v)).toMonoidHom.comp (ψ v).toMonoidHom)))
      fun k hk => ?_) y |>.trans ?_
    · have hconj := (hverts v (hv v)).2.2
      have := listedVal_of_conjImagesTest hconj (i := k) (by simpa using hk)
      have hget : ∀ f : ℕ → GenWord, ((List.range (A.pres v).1).map f).getD k [] = f k :=
        fun f => by simp [hk]
      rw [hget, hget, hπ v] at this
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        MulAut.conj_apply, ← h.incl, MulEquiv.symm_apply_apply, hψ, ← h'.incl,
        listedVal_substitute_single, he]
      rw [this, map_mul, map_mul, map_inv]
    · show _ * Γ'.vert (π v) (X'.equiv (π v) (ψ v y)) * _ = _ *
        Γ'.vert (π v) (X'.equiv (π v) (ψ v ((X.equiv v).symm (X.equiv v y)))) * _
      rw [MulEquiv.symm_apply_apply]
  · have hrel := eq_one_of_isTrivialWord (hglue d).2.2.2.2.2
    simp only [glueRelator, listedVal_append, listedVal_invRev, mul_inv_eq_one, (hp d).1,
      (hp d).2.1, placeWord, hπ] at hrel
    have hd : ι.symm (Γ.dart d) = listedVal _ (A.glueAt (dartAt.symm d)).2 := by
      rw [MulEquiv.symm_apply_eq, h.dart, Equiv.apply_symm_apply]
    simp only [MulEquiv.trans_apply, hd, he, hrel, map_mul, map_inv]
    rw [GraphGroup.Iso.dartValue, h'.incl, h'.incl,
      show (A'.glueAt (W.glueWitness (dartAt.symm d)).1.2.2) = A'.glueAt (dartAt'.symm (σ d))
        by rw [himg], h'.dart, Equiv.apply_symm_apply]
    show _ = _ * (Γ'.vert (π (Γ.src d)) (X'.equiv _ (cc d)) * Γ'.dart (σ d) *
      (Γ'.vert (π (Γ.src (Γ.rev d))) (X'.equiv _ (cc (Γ.rev d))))⁻¹) *
      (ι' (listedVal _ (P (Γ.src (Γ.rev d)))))⁻¹
    rw [hcc, hcc]
    group
    rfl

end LowDimensionalTopology.GraphData
