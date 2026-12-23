import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferMorse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Transport
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepParity

/-!
# The maps of births, deaths and saddles on all their replacements

The values that make a map a unit, a trace or the map of a saddle go along marks added outside
and along renamings. So whichever replacement made by a birth, death or saddle is taken, the maps
of the step in homology are those induced by such maps of it.

## Main results

* `DiagramMatching.IsUnitMap.exists_of_isMadeBy`,
  `DiagramMatching.IsCounitMap.exists_of_isMadeBy`,
  `DiagramMatching.IsSaddleMap.exists_of_isMadeBy`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open DiagramMatching (halfTripleSum)

variable {D D' : LinkDiagram}

/-- Renaming variables keeps the half sums of monomials. -/
lemma rename_halfTripleSum {σ τ : Type*} (g : σ → τ) (n : ℕ)
    (u v w : MvPolynomial σ (MvPolynomial (Fin 0) ℚ)) :
    rename g (halfTripleSum n u v w) =
      halfTripleSum n (rename g u) (rename g v) (rename g w) := by
  rw [halfTripleSum_eq, halfTripleSum_eq]
  let φ : MvPolynomial σ (MvPolynomial (Fin 0) ℚ) →ₐ[MvPolynomial (Fin 0) ℚ]
      MvPolynomial τ (MvPolynomial (Fin 0) ℚ) := rename g
  exact (map_rat_smul φ.toRingHom.toAddMonoidHom _ _).trans
    (congrArg _ (map_tripleSum φ.toRingHom n u v w))

namespace DiagramMatching

variable {n : ℕ}

namespace Refinement

variable {E : LinkDiagram}

/-- The extension of a unit is one. -/
theorem isUnitMap_up {L M : DiagramMatching E E.addCircle} (R : L.Refinement M)
    (hM : M.IsMadeBy (.birth E)) {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsUnitMap f) {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
    (hg : M.IsOutsideLinear 1 0 g) (he : R.Extends g f) : M.IsUnitMap g := by
  obtain ⟨-, -, j, hj, hbase⟩ := hf
  refine ⟨hM, hg, R.right.arc j, R.arc_eq_none' j hj, ?_⟩
  rw [← R.left.lift_baseChain, he _ baseChain_mem_outerFree, hbase,
    R.right.lift_addArc, R.right.lift_baseChain]

/-- The extension of a trace is one. -/
theorem isCounitMap_up {L M : DiagramMatching E.addCircle E} (R : L.Refinement M)
    (hM : M.IsMadeBy (.death E)) {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {ζ : ℚ} (hf : L.IsCounitMap n ζ f) {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
    (hg : M.IsOutsideLinear 1 0 g) (he : R.Extends g f) : M.IsCounitMap n ζ g := by
  obtain ⟨-, -, hζ, j, m, hj, hm, hval⟩ := hf
  refine ⟨hM, hg, hζ, R.left.arc j, R.left.mark m, R.arc_eq_none j hj,
    R.insideComparison.marks_eq_none.2 hm, fun k => ?_⟩
  obtain ⟨h₁, h₂⟩ := hval k
  have hx : (X (R.left.mark m) : M.marking.Ring) ^ k = rename R.left.mark (X m ^ k) := by
    rw [map_pow, rename_X]
  refine ⟨?_, ?_⟩
  · rw [hx, ← R.left.lift_baseChain, ← R.left.lift_smul,
      he _ (L.outerFree.smul_mem _ baseChain_mem_outerFree), h₁, map_zero]
  · rw [hx, ← R.left.lift_baseChain, ← R.left.lift_addArc, ← R.left.lift_smul,
      he _ (L.outerFree.smul_mem _ (addArc_mem_outerFree hj baseChain_mem_outerFree)), h₂]
    split
    · rw [map_smul, R.right.lift_baseChain]
    · exact map_zero _

/-- The extension of a map of a saddle is one. -/
theorem isSaddleMap_up {b : D.SaddleBand} {L M : DiagramMatching D (D.saddle b)}
    (R : L.Refinement M) (hM : M.IsMadeBy (.saddle D b))
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsSaddleMap n f)
    {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} (hg : M.IsOutsideLinear 1 0 g)
    (he : R.Extends g f) : M.IsSaddleMap n g := by
  obtain ⟨-, -, j₁, j₂, j₁', j₂', x, y, a, ha, hj₁, hj₂, hj₁', hj₂', hxy, e₁, e₂, e₁', e₂',
    f₀, f₁₂, f₁, f₂⟩ := hf
  have hget : ∀ {j : Fin L.marking.arcs.length} {m l : L.marking.InternalMark},
      L.arcs j = none → L.marking.arcs.get j = (X m, X l) →
      M.marking.arcs.get (R.left.arc j) = (X (R.left.mark m), X (R.left.mark l)) :=
    fun hj e => by rw [R.arcs_get_mark _ hj, e, Prod.map_apply, rename_X, rename_X]
  have hget' : ∀ {j : Fin L.marking'.arcs.length} {m l : L.marking'.InternalMark},
      L.arcs.symm j = none → L.marking'.arcs.get j = (X m, X l) →
      M.marking'.arcs.get (R.right.arc j) = (X (R.right.mark m), X (R.right.mark l)) :=
    fun hj e => by rw [R.arcs_get_mark' _ hj, e, Prod.map_apply, rename_X, rename_X]
  refine ⟨hM, hg, R.left.arc j₁, R.left.arc j₂, R.right.arc j₁', R.right.arc j₂',
    R.left.mark ∘ x, R.right.mark ∘ y, a, ha, R.arc_eq_none _ hj₁, R.arc_eq_none _ hj₂,
    R.arc_eq_none' _ hj₁', R.arc_eq_none' _ hj₂', fun i => R.mark_mem _ _ (hxy i),
    hget hj₁ e₁, hget hj₂ e₂, hget' hj₁' e₁', hget' hj₂' e₂', ?_⟩
  have hb : L.marking.baseChain ∈ L.outerFree := baseChain_mem_outerFree
  intro e v w w₁ w₂ w₁₂
  simp only [e, v, w, w₁, w₂, w₁₂, ← R.left.lift_baseChain, ← R.left.lift_addArc,
    he _ hb, he _ (addArc_mem_outerFree hj₂ (addArc_mem_outerFree hj₁ hb)),
    he _ (addArc_mem_outerFree hj₁ hb), he _ (addArc_mem_outerFree hj₂ hb), f₀, f₁₂, f₁, f₂,
    map_smul, map_neg, map_add, map_sub, R.right.lift_smul, R.right.lift_addArc,
    R.right.lift_baseChain, rename_halfTripleSum, rename_X, Function.comp_apply, and_self]

end Refinement

namespace Renamed

open LinkMarking (renameChains renameChains_baseChain renameChains_addArc renameChains_smul)

variable {E : LinkDiagram}

/-- Of two maps that are the same up to the renamings one is a unit exactly when the other is. -/
theorem isUnitMap_iff {L L' : DiagramMatching E E.addCircle} (Q : L.Renamed L')
    (hL : L.IsMadeBy (.birth E)) {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain} (hf : L.IsOutsideLinear 1 0 f)
    (hg : L'.IsOutsideLinear 1 0 g)
    (he : ∀ v, g (renameChains Q.left v) = renameChains Q.right (f v)) :
    L'.IsUnitMap g ↔ L.IsUnitMap f := by
  constructor
  · rintro ⟨-, -, j', hj, hbase⟩
    obtain ⟨j, rfl⟩ := Q.right.arc.surjective j'
    refine ⟨hL, hf, j, (Q.arcs_symm_eq_none_iff j).1 hj,
      (renameChains Q.right).injective ?_⟩
    rw [← he, renameChains_baseChain, hbase, renameChains_addArc,
      renameChains_baseChain]
  · rintro ⟨-, -, j, hj, hbase⟩
    refine ⟨Q.isMadeBy hL, hg, Q.right.arc j, (Q.arcs_symm_eq_none_iff j).2 hj, ?_⟩
    rw [← renameChains_baseChain Q.left, he, hbase, renameChains_addArc,
      renameChains_baseChain]

lemma marks_eq_none_iff {L L' : DiagramMatching D D'} (Q : L.Renamed L')
    (m : L.marking.InternalMark) : L'.marks (Q.left.mark m) = none ↔ L.marks m = none := by
  simp only [Option.eq_none_iff_forall_not_mem]
  exact ⟨fun h m' hm => h _ ((Q.mark_mem m m').2 hm), fun h k hk => by
    obtain ⟨m', rfl⟩ := Q.right.mark.surjective k
    exact h m' ((Q.mark_mem m m').1 hk)⟩

/-- Of two maps that are the same up to the renamings one is a trace exactly when the other
is. -/
theorem isCounitMap_iff {L L' : DiagramMatching E.addCircle E} (Q : L.Renamed L')
    (hL : L.IsMadeBy (.death E)) {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain} (hf : L.IsOutsideLinear 1 0 f)
    (hg : L'.IsOutsideLinear 1 0 g)
    (he : ∀ v, g (renameChains Q.left v) = renameChains Q.right (f v)) {ζ : ℚ} :
    L'.IsCounitMap n ζ g ↔ L.IsCounitMap n ζ f := by
  have hx : ∀ (m : L.marking.InternalMark) (k : ℕ),
      (X (Q.left.mark m) : L'.marking.Ring) ^ k = rename Q.left.mark (X m ^ k) := fun m k => by
    rw [map_pow, rename_X]
  constructor
  · rintro ⟨-, -, hζ, j', m', hj, hm, hval⟩
    obtain ⟨j, rfl⟩ := Q.left.arc.surjective j'
    obtain ⟨m, rfl⟩ := Q.left.mark.surjective m'
    refine ⟨hL, hf, hζ, j, m, (Q.arcs_eq_none_iff j).1 hj, (Q.marks_eq_none_iff m).1 hm,
      fun k => ⟨(renameChains Q.right).injective ?_, (renameChains Q.right).injective ?_⟩⟩
    · rw [← he, renameChains_smul, ← hx, renameChains_baseChain, (hval k).1, map_zero]
    · rw [← he, renameChains_smul, ← hx, renameChains_addArc, renameChains_baseChain, (hval k).2]
      split
      · rw [map_smul, renameChains_baseChain]
      · exact (map_zero _).symm
  · rintro ⟨-, -, hζ, j, m, hj, hm, hval⟩
    refine ⟨Q.isMadeBy hL, hg, hζ, Q.left.arc j, Q.left.mark m, (Q.arcs_eq_none_iff j).2 hj,
      (Q.marks_eq_none_iff m).2 hm, fun k => ⟨?_, ?_⟩⟩
    · rw [hx, ← renameChains_baseChain Q.left, ← renameChains_smul, he, (hval k).1, map_zero]
    · rw [hx, ← renameChains_baseChain Q.left, ← renameChains_addArc, ← renameChains_smul, he,
        (hval k).2]
      split
      · rw [map_smul, renameChains_baseChain]
      · exact map_zero _

/-- Of two maps that are the same up to the renamings one is a map of a saddle exactly when the
other is. -/
theorem isSaddleMap_iff {b : D.SaddleBand} {L L' : DiagramMatching D (D.saddle b)}
    (Q : L.Renamed L') (hL : L.IsMadeBy (.saddle D b))
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain} (hf : L.IsOutsideLinear 1 0 f)
    (hg : L'.IsOutsideLinear 1 0 g)
    (he : ∀ v, g (renameChains Q.left v) = renameChains Q.right (f v)) :
    L'.IsSaddleMap n g ↔ L.IsSaddleMap n f := by
  have hget : ∀ {E : LinkDiagram} {μ μ' : LinkMarking E} (R : Marking.Relabelling μ μ')
      (j : Fin μ.arcs.length)
      (m l : μ.InternalMark), μ'.arcs.get (R.arc j) = (X (R.mark m), X (R.mark l)) ↔
        μ.arcs.get j = (X m, X l) := fun R j m l => by
    rw [R.get_arc, ← rename_X R.mark m, ← rename_X R.mark l]
    exact ((rename_injective _ R.mark.injective).prodMap
      (rename_injective _ R.mark.injective)).eq_iff' rfl
  constructor
  · rintro ⟨-, -, j₁, j₂, j₁', j₂', x, y, a, ha, hj₁, hj₂, hj₁', hj₂', hxy, e₁, e₂, e₁', e₂',
      hval⟩
    obtain ⟨j₁, rfl⟩ := Q.left.arc.surjective j₁
    obtain ⟨j₂, rfl⟩ := Q.left.arc.surjective j₂
    obtain ⟨j₁', rfl⟩ := Q.right.arc.surjective j₁'
    obtain ⟨j₂', rfl⟩ := Q.right.arc.surjective j₂'
    obtain ⟨x, rfl⟩ : ∃ x₀, x = Q.left.mark ∘ x₀ :=
      ⟨Q.left.mark.symm ∘ x, funext fun i => (Q.left.mark.apply_symm_apply _).symm⟩
    obtain ⟨y, rfl⟩ : ∃ y₀, y = Q.right.mark ∘ y₀ :=
      ⟨Q.right.mark.symm ∘ y, funext fun i => (Q.right.mark.apply_symm_apply _).symm⟩
    refine ⟨hL, hf, j₁, j₂, j₁', j₂', x, y, a, ha, (Q.arcs_eq_none_iff _).1 hj₁,
      (Q.arcs_eq_none_iff _).1 hj₂, (Q.arcs_symm_eq_none_iff _).1 hj₁',
      (Q.arcs_symm_eq_none_iff _).1 hj₂', fun i => (Q.mark_mem _ _).1 (hxy i),
      (hget _ _ _ _).1 e₁, (hget _ _ _ _).1 e₂, (hget _ _ _ _).1 e₁', (hget _ _ _ _).1 e₂', ?_⟩
    intro e v w w₁ w₂ w₁₂
    obtain ⟨f₀, f₁₂, f₁, f₂⟩ := hval
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (renameChains Q.right).injective ?_ <;> rw [← he] <;>
      simp only [e, v, w, w₁, w₂, w₁₂, map_smul, map_neg, map_add, map_sub,
        renameChains_smul, renameChains_addArc, renameChains_baseChain, rename_halfTripleSum,
        rename_X, f₀, f₁₂, f₁, f₂, Function.comp_apply]
  · rintro ⟨-, -, j₁, j₂, j₁', j₂', x, y, a, ha, hj₁, hj₂, hj₁', hj₂', hxy, e₁, e₂, e₁', e₂',
      f₀, f₁₂, f₁, f₂⟩
    refine ⟨Q.isMadeBy hL, hg, Q.left.arc j₁, Q.left.arc j₂, Q.right.arc j₁', Q.right.arc j₂',
      Q.left.mark ∘ x, Q.right.mark ∘ y, a, ha, (Q.arcs_eq_none_iff _).2 hj₁,
      (Q.arcs_eq_none_iff _).2 hj₂, (Q.arcs_symm_eq_none_iff _).2 hj₁',
      (Q.arcs_symm_eq_none_iff _).2 hj₂', fun i => (Q.mark_mem _ _).2 (hxy i),
      (hget _ _ _ _).2 e₁, (hget _ _ _ _).2 e₂, (hget _ _ _ _).2 e₁', (hget _ _ _ _).2 e₂', ?_⟩
    intro e v w w₁ w₂ w₁₂
    simp only [e, v, w, w₁, w₂, w₁₂, ← renameChains_baseChain Q.left,
      ← renameChains_addArc Q.left, he, f₀, f₁₂, f₁, f₂, map_smul, map_neg, map_add, map_sub,
      renameChains_smul, renameChains_addArc Q.right, renameChains_baseChain Q.right,
      rename_halfTripleSum, rename_X,
      Function.comp_apply, and_self]

end Renamed

variable {E : LinkDiagram}

/-- A map in homology induced by the unit of one replacement made by a birth is induced by that
of every other. -/
theorem IsUnitMap.exists_of_isMadeBy {L M : DiagramMatching E E.addCircle}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsUnitMap f)
    (hM : M.IsMadeBy (.birth E)) {φ : GradedMap n E E.addCircle}
    (hφ : L.Induces n ((1 - (n : ℤ)) * (MovieStep.birth E).degree) f φ) :
    ∃ g, M.IsUnitMap g ∧ M.Induces n ((1 - (n : ℤ)) * (MovieStep.birth E).degree) g φ := by
  have hp := (resolutionParity_addCircle E).symm
  refine hf.1.transfer hM (fun X => ∃ g, X.IsUnitMap g ∧ X.Induces n _ g φ)
    (fun L₁ L₂ R h₂ ⟨g, hg, hind⟩ => ⟨R.down g, R.isUnitMap_down (R.isMadeBy h₂) hg,
      R.induces_down hg.2.1 hind⟩)
    (fun L₁ L₂ R h₂ ⟨g, hg, hind⟩ => ?_) (fun L₁ L₂ Q h₁ => ⟨?_, ?_⟩) ⟨f, hf, hφ⟩
  · obtain ⟨g', hg', he⟩ := R.exists_isChainMap_extends hg.isChainMap
    exact ⟨g', R.isUnitMap_up h₂ hg hg'.1 he, (he.induces_iff hg' hg.isChainMap hp).2 hind⟩
  · rintro ⟨g, hg, hind⟩
    obtain ⟨g', hg', he, hind', -⟩ := Q.exists_pull_apply hg.isChainMap hp
    exact ⟨g', (Q.isUnitMap_iff h₁ hg'.1 hg.2.1 he).1 hg, hind' φ hind⟩
  · rintro ⟨g, hg, hind⟩
    obtain ⟨g', hg', he, hind', -⟩ := Q.exists_push_apply hg.isChainMap hp
    exact ⟨g', (Q.isUnitMap_iff h₁ hg.2.1 hg'.1 he).2 hg, hind' φ hind⟩

/-- A map in homology induced by the trace of one replacement made by a death is induced by that
of every other. -/
theorem IsCounitMap.exists_of_isMadeBy {L M : DiagramMatching E.addCircle E}
    {ζ : ℚ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsCounitMap n ζ f)
    (hM : M.IsMadeBy (.death E)) {φ : GradedMap n E.addCircle E}
    (hφ : L.Induces n ((1 - (n : ℤ)) * (MovieStep.death E).degree) f φ) :
    ∃ g, M.IsCounitMap n ζ g ∧ M.Induces n ((1 - (n : ℤ)) * (MovieStep.death E).degree) g φ := by
  have hp : resolutionParity E.addCircle + 1 = resolutionParity E := by
    rw [resolutionParity_addCircle, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine hf.1.transfer hM (fun X => ∃ g, X.IsCounitMap n ζ g ∧ X.Induces n _ g φ)
    (fun L₁ L₂ R h₂ ⟨g, hg, hind⟩ => ⟨R.down g, R.isCounitMap_down (R.isMadeBy h₂) hg,
      R.induces_down hg.2.1 hind⟩)
    (fun L₁ L₂ R h₂ ⟨g, hg, hind⟩ => ?_) (fun L₁ L₂ Q h₁ => ⟨?_, ?_⟩) ⟨f, hf, hφ⟩
  · obtain ⟨g', hg', he⟩ := R.exists_isChainMap_extends hg.isChainMap
    exact ⟨g', R.isCounitMap_up h₂ hg hg'.1 he, (he.induces_iff hg' hg.isChainMap hp).2 hind⟩
  · rintro ⟨g, hg, hind⟩
    obtain ⟨g', hg', he, hind', -⟩ := Q.exists_pull_apply hg.isChainMap hp
    exact ⟨g', (Q.isCounitMap_iff h₁ hg'.1 hg.2.1 he).1 hg, hind' φ hind⟩
  · rintro ⟨g, hg, hind⟩
    obtain ⟨g', hg', he, hind', -⟩ := Q.exists_push_apply hg.isChainMap hp
    exact ⟨g', (Q.isCounitMap_iff h₁ hg.2.1 hg'.1 he).2 hg, hind' φ hind⟩

/-- A map in homology induced by the map of one replacement made by a saddle is induced by that
of every other. -/
theorem IsSaddleMap.exists_of_isMadeBy {b : D.SaddleBand} {L M : DiagramMatching D (D.saddle b)}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsSaddleMap n f)
    (hM : M.IsMadeBy (.saddle D b)) {φ : GradedMap n D (D.saddle b)}
    (hφ : L.Induces n ((1 - (n : ℤ)) * (MovieStep.saddle D b).degree) f φ) :
    ∃ g, M.IsSaddleMap n g ∧
      M.Induces n ((1 - (n : ℤ)) * (MovieStep.saddle D b).degree) g φ := by
  have hp := (resolutionParity_saddle D b).symm
  refine hf.1.transfer hM (fun X => ∃ g, X.IsSaddleMap n g ∧ X.Induces n _ g φ)
    (fun L₁ L₂ R h₂ ⟨g, hg, hind⟩ => ⟨R.down g, R.isSaddleMap_down (R.isMadeBy h₂) hg,
      R.induces_down hg.2.1 hind⟩)
    (fun L₁ L₂ R h₂ ⟨g, hg, hind⟩ => ?_) (fun L₁ L₂ Q h₁ => ⟨?_, ?_⟩) ⟨f, hf, hφ⟩
  · obtain ⟨g', hg', he⟩ := R.exists_isChainMap_extends hg.isChainMap
    exact ⟨g', R.isSaddleMap_up h₂ hg hg'.1 he, (he.induces_iff hg' hg.isChainMap hp).2 hind⟩
  · rintro ⟨g, hg, hind⟩
    obtain ⟨g', hg', he, hind', -⟩ := Q.exists_pull_apply hg.isChainMap hp
    exact ⟨g', (Q.isSaddleMap_iff h₁ hg'.1 hg.2.1 he).1 hg, hind' φ hind⟩
  · rintro ⟨g, hg, hind⟩
    obtain ⟨g', hg', he, hind', -⟩ := Q.exists_push_apply hg.isChainMap hp
    exact ⟨g', (Q.isSaddleMap_iff h₁ hg.2.1 hg'.1 he).2 hg, hind' φ hind⟩

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
