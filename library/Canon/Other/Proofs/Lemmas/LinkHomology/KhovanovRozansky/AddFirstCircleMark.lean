import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AddCircleMark
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MonomialRowSplitting
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowPlacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StrictExclusion

/-!
# The first mark on a circle

A mark on a markless circle gives a loop with the row `((n + 1) xⁿ, 0)`. The factor `L` of this
loop is up to homotopy the factor `A⟨1⟩` of the markless circle, so the complex does not change.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace PairMap

variable {N K : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

/-- A row outside the pairs only labels the sets on which the map at a pair acts. -/
lemma map_insert (c : Fin N) {r : Fin (N * 2 + K)} (hr : ∀ t, row c t ≠ r)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) R) (v : Finset (Fin (N * 2 + K)) → R)
    (S : Finset (Fin (N * 2 + K))) :
    map c U v (insert r S) = map c U (fun W => v (insert r W)) S := by
  have hl : localSet c (insert r S) = localSet c S := by
    ext t
    simp [mem_localSet, hr t]
  have hs : ∀ T, replaceSet c (insert r S) T = insert r (replaceSet c S T) := fun T => by
    ext y
    by_cases hy : y = r
    · subst hy
      simp [mem_replaceSet, hr]
    · simp [mem_replaceSet, hy]
  simp only [map_apply, hl, hs]

/-- An additive map that is semilinear for a map of rings carries maps at a pair into each other. -/
lemma map_semilinear (L : R →+ R') (g : R' →+* R) (hL : ∀ x u, L (g x * u) = x * L u) (c : Fin N)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) R') (v : Finset (Fin (N * 2 + K)) → R)
    (S : Finset (Fin (N * 2 + K))) :
    L (map c (fun q => (U q).map g) v S) = map c U (fun T => L (v T)) S := by
  simp only [map_apply, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← hL]
  simp [localEntry, apply_ite g]

/-- The sign of a row after all pairs does not see a change at a pair. -/
lemma map_sign_mul (c : Fin N) {r : Fin (N * 2 + K)} (hr : N * 2 ≤ (r : ℕ))
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) R) (v : Finset (Fin (N * 2 + K)) → R)
    (S : Finset (Fin (N * 2 + K))) :
    map c U (fun T => koszulSign T r * v T) S = koszulSign S r * map c U v S := by
  simp only [map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hne : ∀ t, row c t ≠ r := fun t h => by
    have h' := congrArg Fin.val h
    rw [row_val] at h'
    omega
  have hlt : ¬ (r : ℕ) < 2 * (c : ℕ) := by omega
  have h : (koszulSign (replaceSet c S T) r : R) = koszulSign S r := by
    conv_rhs => rw [← replaceSet_localSet c S]
    rw [koszulSign_replaceSet c S hne, koszulSign_replaceSet c S hne, if_neg hlt, if_neg hlt]
  rw [h]
  ring

end PairMap

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (f : Fin D.numFreeCircles)

/-- The old marks as variables. -/
abbrev circleRename : μ.Ring →ₐ[MvPolynomial (Fin b) ℚ] (μ.addCircleMark f).Ring :=
  rename fun i => μ.circleMarkEquiv f (some i)

lemma circleRename_X (i : μ.InternalMark) :
    μ.circleRename f (X i) = X (μ.circleMarkEmbedding f i) :=
  rename_X _ i

lemma map_edgePoints_circleRename (z : DiagramEdge D) :
    (μ.edgePoints z).map (μ.circleRename f) = (μ.addCircleMark f).edgePoints z := by
  have hend : ∀ y, (μ.endPoint y).map (μ.circleRename f) =
      (μ.addCircleMark f).endPoint y := by
    rintro (y | i)
    · rfl
    · simp [endPoint]
  simp only [edgePoints, List.map_append, hend, List.map_ofFn]
  exact congrArg (· ++ _) (congrArg _ (congrArg List.ofFn
    (funext fun k => μ.circleRename_X f (.inl ⟨z, k⟩))))

lemma slotVariable_circleRename (y : Fin D.numCrossings × Fin 4) :
    μ.circleRename f (μ.slotVariable y) = (μ.addCircleMark f).slotVariable y := by
  unfold slotVariable
  by_cases h : isSource D (.inl y) = true
  · rw [dif_pos h, dif_pos h]
    refine Option.some.inj ?_
    rw [← List.head?_eq_some_head, ← μ.map_edgePoints_circleRename f, List.head?_map,
      List.head?_eq_some_head]
    rfl
  · rw [dif_neg h, dif_neg h]
    refine Option.some.inj ?_
    rw [← List.getLast?_eq_some_getLast, ← μ.map_edgePoints_circleRename f, List.getLast?_map,
      List.getLast?_eq_some_getLast]
    rfl

lemma cornerVariable_circleRename (c : Fin D.numCrossings) (k : Fin 4) :
    μ.circleRename f (μ.cornerVariable c k) = (μ.addCircleMark f).cornerVariable c k :=
  μ.slotVariable_circleRename f _

variable (hf : μ.circleMarks f = 0)

include hf

lemma exists_arcs_split : ∃ U V, (μ.addCircleMark f).arcs =
      U ++ (X (μ.newCircleMark f), X (μ.newCircleMark f)) :: V ∧
    μ.arcs.map (Prod.map (μ.circleRename f) (μ.circleRename f)) = U ++ V := by
  have hn : (μ.addCircleMark f).circleMarks f = 1 := by simp [addCircleMark, hf]
  have hold : μ.circleArcs f = [] := by simp [circleArcs, circlePoints, hf]
  have hnew : (μ.addCircleMark f).circleArcs f =
      [(X (μ.newCircleMark f), X (μ.newCircleMark f))] := by
    have hpts : (μ.addCircleMark f).circlePoints f = [X (μ.newCircleMark f)] := by
      refine List.ext_getElem (by simp [circlePoints, hn]) fun i h₁ h₂ => ?_
      have hi : i = 0 := by simpa using h₂
      subst hi
      simp [circlePoints, newCircleMark, hf]
    simp [circleArcs, hpts]
  obtain ⟨U, V, hU, hV⟩ := exists_flatMap_split (List.nodup_finRange _) (List.mem_finRange f)
    μ.circleArcs (μ.addCircleMark f).circleArcs
    (Prod.map (μ.circleRename f) (μ.circleRename f)) fun g hg => by
      have hn : (μ.addCircleMark f).circleMarks g = μ.circleMarks g := by simp [addCircleMark, hg]
      have hpts : (μ.circlePoints g).map (μ.circleRename f) =
          (μ.addCircleMark f).circlePoints g := by
        refine List.ext_getElem (by simp [circlePoints, hn]) fun i h₁ h₂ => ?_
        simp only [circlePoints, List.getElem_map, List.getElem_ofFn]
        exact μ.circleRename_X f (.inr ⟨g, ⟨i, by simpa [circlePoints] using h₁⟩⟩)
      rw [circleArcs, circleArcs, ← hpts, ← List.map_rotate, List.zip_map]
  have hedge : ∀ z, (μ.edgeArcs z).map
      (Prod.map (μ.circleRename f) (μ.circleRename f)) = (μ.addCircleMark f).edgeArcs z :=
    fun z => by
    rw [edgeArcs, edgeArcs, ← μ.map_edgePoints_circleRename f z]
    exact map_consecutivePairs _ _
  refine ⟨(edgeList D).flatMap (μ.addCircleMark f).edgeArcs ++
      U.map (Prod.map (μ.circleRename f) (μ.circleRename f)),
    V.map (Prod.map (μ.circleRename f) (μ.circleRename f)), ?_, ?_⟩
  · simp [arcs, hV, hnew]
  · simp [arcs, hU, hold, List.map_flatMap, hedge]

/-- The markless circles before are those after and `f`. -/
lemma bijective_markless : Function.Bijective fun o : Option (μ.addCircleMark f).MarklessCircle =>
    (o.elim ⟨f, hf⟩ fun g => ⟨g.1, Nat.eq_zero_of_add_eq_zero_right g.2⟩ : μ.MarklessCircle) := by
  have hne : ∀ g : (μ.addCircleMark f).MarklessCircle, g.1 ≠ f := fun g h => by
    have := g.2
    simp [addCircleMark, h] at this
  constructor
  · rintro (_ | g) (_ | g') h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (hne g')
    · exact absurd (congrArg Subtype.val h) (hne g)
    · exact congrArg some (Subtype.ext (congrArg Subtype.val h :))
  · rintro ⟨g, hg⟩
    by_cases h : g = f
    · exact ⟨none, Subtype.ext h.symm⟩
    · exact ⟨some ⟨g, by simp [addCircleMark, h, hg]⟩, rfl⟩

variable (n : ℕ) {ε : Fin b → Bool} (hε : D.isInward = ε)

lemma exists_koszulPart_splitting : ∃ (r : Fin (μ.addCircleMark f).numRows)
    (j : Fin μ.numRows ↪ Fin (μ.addCircleMark f).numRows),
    D.numCrossings * 2 ≤ (r : ℕ) ∧
    (∀ c t, j (PairMap.row c t) = PairMap.row c t) ∧
    ∀ s, ∃ S : MatrixFactorization.OddSplitting ((μ.addCircleMark f).koszulPart n hε s)
        (μ.koszulPart n hε s),
      ∀ l v T, S.proj l v T = koszulSign (T.map j) r *
        substitution (μ.circleMarkEquiv f) 0
          (((substitutionSection (μ.circleMarkEquiv f) 0).quot ^ (l : ℕ))
            (v (insert r (T.map j)))) := by
  obtain ⟨U, V, hU, hV⟩ := μ.exists_arcs_split f hf
  have hlen : μ.arcs.length = (U ++ V).length := by simp [← hV]
  have hrows : D.numCrossings * 2 + (μ.addCircleMark f).arcs.length =
      D.numCrossings * 2 + μ.arcs.length + 1 := by
    rw [hlen, hU]; simp; omega
  have hrow : D.numCrossings * 2 ≤ D.numCrossings * 2 + U.length := Nat.le_add_right _ _
  let r : Fin (μ.addCircleMark f).numRows := Fin.natAdd _ ⟨U.length, by rw [hU]; simp⟩
  refine ⟨r, ⟨skipRow hrows (D.numCrossings * 2 + U.length),
      (strictMono_skipRow hrows _).injective⟩, by simp [r],
    fun c t => skipRow_row _ hrows hrow c t, fun s => ?_⟩
  set φ := (μ.circleRename f).toRingHom
  have hnat : ∀ q : Fin μ.arcs.length, ∃ u : Fin (μ.addCircleMark f).arcs.length,
      skipRow hrows (D.numCrossings * 2 + U.length) (Fin.natAdd _ q) = Fin.natAdd _ u ∧
        (μ.addCircleMark f).arcs.get u = Prod.map φ φ (μ.arcs.get q) := fun q => by
    obtain ⟨u, hu, hget⟩ := exists_skipRow_natAdd hrows hU rfl hlen q
    refine ⟨u, hu, ?_⟩
    simp only [List.get_eq_getElem, hget, ← hV, List.getElem_map]
    rfl
  refine exists_oddSplitting _ (strictMono_skipRow hrows _) r
    (fun x => mem_range_skipRow hrows _ (by simp [r]) x) ?_ ?_ ?_ (fun i => ?_) (fun i => ?_)
    fun i => ?_
  · simp only [r, first, Fin.append_right, List.get_eq_getElem]
    simp only [hU, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
      arcPolynomial_self]
    rfl
  · simp only [r, second, Fin.append_right, List.get_eq_getElem]
    simp [hU]
  · simp only [r, rowDegree]
    exact Fin.append_right _ _ _
  · induction i using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        skipRow_row _ hrows hrow, first_row, first_row]
      exact (map_crossingFirst φ n (μ.cornerVariable_circleRename f c) t).symm
    | right q =>
      obtain ⟨u, hu, hget⟩ := hnat q
      rw [hu]
      simp only [first, Fin.append_right, hget, Prod.map_fst, Prod.map_snd]
      exact (map_arcPolynomial φ n _ _).symm
  · induction i using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        skipRow_row _ hrows hrow, second_row, second_row]
      exact (map_crossingSecond φ (μ.cornerVariable_circleRename f c) t).symm
    | right q =>
      obtain ⟨u, hu, hget⟩ := hnat q
      rw [hu]
      simp only [second, Fin.append_right, hget, Prod.map_fst, Prod.map_snd]
      exact (map_sub φ _ _).symm
  · induction i using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        skipRow_row _ hrows hrow, rowDegree_row, rowDegree_row]
    | right q =>
      obtain ⟨u, hu, -⟩ := hnat q
      rw [hu]
      simp [rowDegree]

/-- The first mark on a circle does not change the complex. -/
theorem nonempty_tangleComplex_iso_addCircleMark :
    Nonempty ((μ.addCircleMark f).tangleComplex n hε ≅ μ.tangleComplex n hε) := by
  classical
  obtain ⟨r, j, hr, hrow, hsplit⟩ := μ.exists_koszulPart_splitting f hf n hε
  choose S hS using hsplit
  let E := Equiv.ofBijective _ (μ.bijective_markless f hf)
  let ψ : μ.CircleBasis n ≃ (μ.addCircleMark f).CircleBasis n × Fin n :=
    ((E.symm.arrowCongr (Equiv.refl (Fin n))).trans
      (Equiv.piOptionEquivProd (β := fun _ => Fin n))).trans (Equiv.prodComm _ _)
  refine nonempty_tangleComplex_iso_of_oddSplitting S ψ (fun e => ?_) ?_ fun s c l v _ => ?_
  · rw [circleDegree, circleDegree, ← E.sum_comp, Fintype.sum_option, add_comm]
    rfl
  · rw [← Fintype.card_congr E, Fintype.card_option]
  · funext T
    let sub := substitution (μ.circleMarkEquiv f) (0 : μ.Ring)
    let sec := substitutionSection (μ.circleMarkEquiv f) (0 : μ.Ring)
    let L : (μ.addCircleMark f).Ring →+ μ.Ring :=
      (sub.toLinearMap ∘ₗ (sec.quot ^ (l : ℕ))).toAddMonoidHom
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) μ.Ring := if c ∈ s then
      chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)
      else chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)
    have hU : (μ.addCircleMark f).neighbourMap n s c =
        PairMap.map c fun q => (U q).map (μ.circleRename f).toRingHom := by
      refine congrArg (PairMap.map c) (funext fun q => ?_)
      by_cases hc : c ∈ s
      all_goals
        ext i k
        simp only [U, hc, if_true, if_false]
        fin_cases q <;> fin_cases i <;> fin_cases k <;>
          simp [chiZero, chiOne, map_crossCoeff, cornerVariable_circleRename]
    have hL : ∀ x u, L ((μ.circleRename f).toRingHom x * u) = x * L u := fun x u => by
      show sub ((sec.quot ^ (l : ℕ)) (μ.circleRename f x * u)) = x * sub ((sec.quot ^ (l : ℕ)) u)
      rw [sec.quot_pow_section_mul _ (substitutionSection_lift _ _), map_mul, substitution_rename]
    have hne : ∀ t, PairMap.row c t ≠ r := fun t h => by
      have h' := congrArg Fin.val h
      rw [PairMap.row_val] at h'
      omega
    have hσ : ∀ W : Finset (Fin (μ.addCircleMark f).numRows),
        (koszulSign W r : μ.Ring) * PairMap.map c U (fun W' => L (v (insert r W'))) W =
          PairMap.map c U (fun W' => koszulSign W' r * L (v (insert r W'))) W :=
      fun W => (PairMap.map_sign_mul c hr U _ W).symm
    have key : ∀ g : Finset (Fin (μ.addCircleMark f).numRows) → μ.Ring,
        PairMap.map c U g (T.map j) = PairMap.map c U (fun W => g (W.map j)) T := fun g => by
      simpa using PairMap.map_map_embedding (RingHom.id μ.Ring) j hrow c (U := U) (U' := U)
        (fun q => by simp) g T
    refine (hS s l _ T).trans ?_
    rw [hU]
    show koszulSign (T.map j) r * L (PairMap.map c _ v (insert r (T.map j))) = _
    rw [PairMap.map_insert c hne, PairMap.map_semilinear L _ hL, hσ]
    rw [key]
    exact congrArg (fun w => PairMap.map c U w T)
      (funext fun W => (hS (symmDiff s {c}) l v W).symm)

end Marking

end Canon.LinkHomology.KhovanovRozansky
