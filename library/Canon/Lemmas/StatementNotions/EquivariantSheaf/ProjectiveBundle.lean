/-
The projective line bundle of chains of length `n + 1` over chains of length `n`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Coordinates
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StepCharts
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover.Ratios

/-!
# `Y_{n+1}` is a bundle of projective lines over `Y_n`

Forgetting the last member of a chain is an equivariant morphism `Y_{n+1} ⟶ Y_n`.  Over the chart
of a word its source is covered by the two charts of the words with one letter more.  Each of them
is a line over the chart of the word, and their coordinates are inverse to each other.  So the
chart of a word of length `n` is an affine space of dimension `n`.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.projection`: the morphism.
* `FurtherTheory.EquivariantSheaf.bijective_eval₂_wordRatio`: the two charts are lines.
* `FurtherTheory.EquivariantSheaf.wordRatio_otherWord_mul`: their coordinates are inverse.
* `FurtherTheory.EquivariantSheaf.exists_isFramedBy_snoc`: they cover.
* `FurtherTheory.EquivariantSheaf.wordRatio_otherWord_mem_piece`: the weight of the coordinate.
* `FurtherTheory.EquivariantSheaf.nonempty_chartOverlap_equiv`: the dimension.
-/

noncomputable section

namespace FurtherTheory.EquivariantSheaf

open AlgebraicGeometry CautisKamnitzer Chain Matrix Submodule

section Step

variable {A : Type} [CommRing A] {N n : ℕ} {w : ℕ → Fin 2} {hn : n < N}

/-- The coordinate of a step is the entry of its frame matrix on top of the other stack. -/
theorem step_apply {L : Chain A N n} {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    {K : Matrix (Fin 2 × Fin N) (Fin (n + 1)) A}
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) (t : A)
    (hK : ((L.step (hn := hn) hM t).space (Fin.last (n + 1))).IsFrameMatrix
      (stack w (Nat.succ_le_of_lt hn)) K) :
    K (top (isStack_stack w hn) (1 - w n)) (Fin.last n) = t := by
  have hE := isFrameMatrix_step (w := w) (hn := hn) hM t
  rw [← step_space_last _ hM] at hE
  rw [hK.unique hE, extendMatrix, Matrix.of_apply, Fin.snoc_last, stepVector,
    lift_top (isStack_stack w hn) hM, stepValues, if_neg (by omega)]

/-- A chain framed by the stacks of a word is the step over its truncation with this coordinate. -/
theorem eq_step {L : Chain A N (n + 1)} {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    {K : Matrix (Fin 2 × Fin N) (Fin (n + 1)) A}
    (hM : (L.truncate.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M)
    (hK : (L.space (Fin.last (n + 1))).IsFrameMatrix (stack w (Nat.succ_le_of_lt hn)) K) :
    L = L.truncate.step (hn := hn) hM (K (top (isStack_stack w hn) (1 - w n)) (Fin.last n)) := by
  obtain ⟨t, ht⟩ := exists_space_last_eq (w := w) (hn := hn) hM ⟨K, hK⟩
  have h1 : L = L.truncate.step (hn := hn) hM t :=
    ext_truncate (truncate_step _ hM _).symm (ht.trans (step_space_last _ hM _).symm)
  have hK' : ((L.truncate.step (hn := hn) hM t).space (Fin.last (n + 1))).IsFrameMatrix
      (stack w (Nat.succ_le_of_lt hn)) K := by rwa [← h1]
  rwa [step_apply hM t hK']

end Step

section Line

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] {N n : ℕ}
  {w : ℕ → Fin 2}

open Polynomial in
/-- The chart of a word with one letter more is a line over the chart of the word. -/
theorem bijective_eval₂ {hn : n < N} {U : Chain R N n} {U' : Chain R' N (n + 1)}
    (hU : U.IsUniversalFor {stackFrame w hn.le})
    (hU' : U'.IsUniversalFor {stackFrame w (Nat.succ_le_of_lt hn)}) {π : R →ₐ[ℂ] R'}
    (hπ : U.map π.toRingHom = U'.truncate) {K : Matrix (Fin 2 × Fin N) (Fin (n + 1)) R'}
    (hK : (U'.space (Fin.last (n + 1))).IsFrameMatrix (stack w (Nat.succ_le_of_lt hn)) K) :
    Function.Bijective (eval₂RingHom π.toRingHom
      (K (top (isStack_stack w hn) (1 - w n)) (Fin.last n))) := by
  set x := K (top (isStack_stack w hn) (1 - w n)) (Fin.last n)
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) R,
      (U.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M :=
    hU.1 _ (Finset.mem_singleton_self _) (Fin.last n)
  obtain ⟨ι, hι⟩ : ∃ ι : R →ₐ[ℂ] R[X], ∀ r, ι r = C r := ⟨CAlgHom, fun _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : R[X] →ₐ[ℂ] R', ∀ p, ε p = eval₂RingHom π.toRingHom x p :=
    ⟨eval₂AlgHom π x fun _ => Commute.all _ _, fun _ => rfl⟩
  have hει : ε.toRingHom.comp ι.toRingHom = π.toRingHom := RingHom.ext fun r => by
    show ε (ι r) = π r
    rw [hι, hε]
    exact eval₂_C π.toRingHom x
  have hεX : ε X = x := (hε X).trans (eval₂_X π.toRingHom x)
  -- the step over the polynomials whose coordinate is the variable
  let L : Chain R[X] N (n + 1) := (U.map ι.toRingHom).step (w := w) (hn := hn)
    (hM.coordMap ι.toRingHom) X
  have hL : L.truncate = U.map ι.toRingHom := truncate_step _ (hM.coordMap ι.toRingHom) _
  have hLf : L.IsFramedBy (stackFrame w (Nat.succ_le_of_lt hn)) := by
    refine (isFramedBy_stackFrame_succ w hn L).2 ⟨?_, ?_⟩
    · rw [hL]
      exact (hU.1 _ (Finset.mem_singleton_self _)).map _
    · rw [step_space_last _ (hM.coordMap ι.toRingHom)]
      exact ⟨_, isFrameMatrix_step (hn := hn) (hM.coordMap ι.toRingHom) _⟩
  obtain ⟨ψ, hψ, -⟩ := hU'.2 _ L fun s hs => by rwa [Finset.mem_singleton.1 hs]
  have h1 : ψ.comp π = ι := hU.algHom_ext <| by
    show U.map (ψ.toRingHom.comp π.toRingHom) = _
    rw [← Chain.map_map, hπ, ← truncate_map, hψ, hL]
  have h2 : ψ x = X := by
    have h := hK.coordMap ψ.toRingHom
    rw [← show L.space (Fin.last (n + 1)) = coordMap ψ.toRingHom (U'.space (Fin.last (n + 1))) from
      congrArg (fun K : Chain _ N (n + 1) => K.space (Fin.last (n + 1))) hψ.symm] at h
    exact step_apply (hM.coordMap ι.toRingHom) X h
  have h3 : ε.comp ψ = AlgHom.id ℂ R' := hU'.algHom_ext <| by
    show U'.map (ε.toRingHom.comp ψ.toRingHom) = U'.map (RingHom.id R')
    have h : (U.map ι.toRingHom).map ε.toRingHom = U'.truncate := by
      rw [Chain.map_map, hει, hπ]
    have hM' : (U'.truncate.space (Fin.last n)).IsFrameMatrix (stack w hn.le)
        ((M.map ι.toRingHom).map ε.toRingHom) := by
      rw [← h]
      exact (hM.coordMap ι.toRingHom).coordMap ε.toRingHom
    rw [← Chain.map_map, hψ, Chain.map_id]
    exact (step_map ε.toRingHom (hM.coordMap ι.toRingHom) X).trans
      ((step_congr _ hM' h rfl hεX).trans (eq_step hM' hK).symm)
  have h4 (p : R[X]) : ψ (ε p) = p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial k r =>
      have h : ψ (ε (C r)) = C r := by
        rw [← hι r]
        exact (congrArg ψ (DFunLike.congr_fun hει r)).trans (DFunLike.congr_fun h1 r)
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, h, hεX, h2]
  have h5 : Function.Bijective ε :=
    ⟨Function.LeftInverse.injective h4, fun r => ⟨ψ r, DFunLike.congr_fun h3 r⟩⟩
  exact (funext hε : ⇑ε = _) ▸ h5

/-- The minor of two words that differ in the last letter only is the coordinate of the line. -/
theorem frameMinor_stackFrame_succ {w' : ℕ → Fin 2} (hn : n < N) (h : ∀ l < n, w' l = w l)
    (hlast : w' n = 1 - w n) :
    frameMinor (stackFrame w (Nat.succ_le_of_lt hn)) (stackFrame w' (Nat.succ_le_of_lt hn)) =
      chartMatrix (stackFrame w (Nat.succ_le_of_lt hn)) (Fin.last (n + 1))
        (top (isStack_stack w hn) (1 - w n)) (Fin.last n) := by
  set s := stackFrame w (Nat.succ_le_of_lt hn)
  have hfr (i : Fin (n + 1)) : stackFrame w' (Nat.succ_le_of_lt hn) i.castSucc = s i.castSucc :=
    stack_congr _ fun l hl => h l (lt_of_lt_of_le hl (Nat.le_of_lt_succ i.2))
  rw [frameMinor, Fin.prod_univ_castSucc, Finset.prod_eq_one fun i _ => by
    rw [hfr i, (isFrameMatrix_universalChain s i.castSucc).1, Matrix.det_one], one_mul]
  have hst : stackFrame w' (Nat.succ_le_of_lt hn) (Fin.last (n + 1)) =
      Fin.snoc (stack w hn.le) (top (isStack_stack w hn) (1 - w n)) := by
    refine (stack_succ w' hn).trans ?_
    have hh (c : Fin 2) : height w' n c = height w n c :=
      congrArg Finset.card (Finset.filter_congr fun l hl => by rw [h l (Finset.mem_range.1 hl)])
    exact congrArg₂ (Fin.snoc (α := fun _ => Fin 2 × Fin N)) (stack_congr hn.le h)
      (Prod.ext hlast (Fin.ext ((hh _).trans (congrArg _ hlast))))
  have hK (r : Fin n) (b : Fin (n + 1)) :
      chartMatrix s (Fin.last (n + 1)) (stack w hn.le r) b = if r.castSucc = b then 1 else 0 := by
    have := congrFun (congrFun (isFrameMatrix_universalChain s (Fin.last (n + 1))).1 r.castSucc) b
    rwa [Matrix.one_apply] at this
  rw [hst, Matrix.det_of_isLowerTriangular]
  · refine (Fin.prod_univ_castSucc _).trans ?_
    rw [Finset.prod_eq_one fun r _ => ?_, one_mul]
    · simp
    · simp only [submatrix_apply, Fin.snoc_castSucc, id_eq]
      rw [hK, if_pos rfl]
  · intro r b hrb
    have hrb : r < b := hrb
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 (hrb.trans_le (Fin.le_last b)).ne
    simp only [submatrix_apply, Fin.snoc_castSucc, id_eq]
    rw [hK, if_neg hrb.ne]

/-- A universal chain is universal for an equal set of frames. -/
theorem isUniversalFor_of_eq {S T : Finset (Frame N n)} (h : S = T) {U : Chain R N n}
    (hU : U.IsUniversalFor S) : U.IsUniversalFor T :=
  h ▸ hU

end Line

variable {N n : ℕ}

/-- **The charts are affine spaces of dimension `n`.** -/
theorem nonempty_chartOverlap_equiv (hn : n ≤ N) (v : Fin n → Fin 2) :
    Nonempty (chartOverlap (N := N) hn ⟨{v}, Finset.singleton_nonempty v⟩ ≃ₐ[ℂ]
      MvPolynomial (Fin n) ℂ) := by
  obtain ⟨L, hL⟩ := exists_universal_stackFrame (N := N)
    (fun k => if h : k < n then v ⟨k, h⟩ else 0) hn
  have h1 : L.IsUniversalFor {wordFrame hn v} :=
    ⟨fun s hs => by rw [Finset.mem_singleton.1 hs]; exact hL.1,
      fun A _ _ L' hL' => hL.2 A L' (hL' _ (Finset.mem_singleton_self _))⟩
  have h2 : chartFrames (N := N) hn ⟨{v}, Finset.singleton_nonempty v⟩ = {wordFrame hn v} :=
    Finset.image_singleton _ _
  obtain ⟨e, -⟩ :=
    (isUniversalFor_of_eq h2 (isUniversalFor_chartChain (N := N) hn _)).exists_algEquiv h1
  exact ⟨e⟩

variable (hn : n + 1 ≤ N)

/-- The letters of a word, followed by zeros. -/
abbrev letters {n : ℕ} (v : Fin n → Fin 2) (k : ℕ) : Fin 2 := if h : k < n then v ⟨k, h⟩ else 0

/-- The frame of a word without its last letter. -/
theorem wordFrame_castSucc (u : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) :
    wordFrame (N := N) (Nat.le_of_succ_le hn) (fun k => u k.castSucc) i =
      wordFrame hn u i.castSucc :=
  stack_congr (w := letters fun k => u k.castSucc) (w' := letters u)
    ((Nat.le_of_lt_succ i.2).trans (Nat.le_of_succ_le hn)) fun l hl => by
      have h : l < n := lt_of_lt_of_le hl (Nat.le_of_lt_succ i.2)
      rw [letters, letters, dif_pos h, dif_pos (h.trans n.lt_succ_self)]
      rfl

/-- The charts of the words without their last letters. -/
def initCharts (U : ChartSet (n + 1)) : ChartSet n :=
  ⟨U.1.image fun u k => u k.castSucc, U.2.image _⟩

theorem initCharts_mono {U V : ChartSet (n + 1)} (h : U ≤ V) : initCharts U ≤ initCharts V :=
  Finset.image_subset_image h

/-- The universal chain without its last member lies in these charts. -/
theorem exists_map_chartChain_eq_truncate (U : ChartSet (n + 1)) :
    ∃ π : chartOverlap (N := N) (Nat.le_of_succ_le hn) (initCharts U) →ₐ[ℂ] chartOverlap hn U,
      (chartChain (Nat.le_of_succ_le hn) (initCharts U)).map π.toRingHom =
        (chartChain hn U).truncate :=
  ((isUniversalFor_chartChain (Nat.le_of_succ_le hn) (initCharts U)).2 _ _ fun s hs => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    intro i
    rw [wordFrame_castSucc hn u i]
    exact (isUniversalFor_chartChain hn U).1 _ (Finset.mem_image_of_mem _ hu) i.castSucc).exists

/-- The pullback of functions along the map that forgets the last member of a chain. -/
def projectionHom (U : ChartSet (n + 1)) :
    chartOverlap (N := N) (Nat.le_of_succ_le hn) (initCharts U) →ₐ[ℂ] chartOverlap hn U :=
  (exists_map_chartChain_eq_truncate hn U).choose

theorem map_projectionHom (U : ChartSet (n + 1)) :
    (chartChain (Nat.le_of_succ_le hn) (initCharts U)).map (projectionHom hn U).toRingHom =
      (chartChain hn U).truncate :=
  (exists_map_chartChain_eq_truncate hn U).choose_spec

/-- **The projection of `Y_{n+1}` to `Y_n`**, which forgets the last member of a chain. -/
def projection (d : ℤ) (w : Fin 2 → ℤ) :
    GradedRingDiagram.Map (chartDiagram hn d w) (chartDiagram (Nat.le_of_succ_le hn) d w) where
  base := initCharts
  base_monotone _ _ h := initCharts_mono h
  app := projectionHom hn
  natural {U V} h f := by
    refine DFunLike.congr_fun ((isUniversalFor_chartChain _ (initCharts U)).algHom_ext
      (φ := (chartRes hn h).comp (projectionHom hn U))
      (ψ := (projectionHom hn V).comp (chartRes _ (initCharts_mono h))) ?_) f
    show Chain.map ((chartRes hn h).toRingHom.comp (projectionHom hn U).toRingHom) _ =
      Chain.map ((projectionHom hn V).toRingHom.comp (chartRes _ (initCharts_mono h)).toRingHom) _
    rw [← Chain.map_map, ← Chain.map_map, map_projectionHom, map_chartRes, map_projectionHom,
      ← truncate_map, map_chartRes]
  equivariant U f :=
    (isUniversalFor_chartChain _ (initCharts U)).coaction_natural (isWeight_neg_torusWeight d w)
      (map_projectionHom hn U) (chartCoaction_spec _ d w (initCharts U)).1
      (congrArg truncate (chartCoaction_spec hn d w U).1) f

/-- The frame matrices of a chart on an intersection of charts. -/
theorem isFrameMatrix_map_wordHom {n : ℕ} (hn : n ≤ N) {U : ChartSet n} {u : Fin n → Fin 2}
    (hu : u ∈ U.1) (i : Fin (n + 1)) :
    ((chartChain hn U).space i).IsFrameMatrix (wordFrame hn u i)
      ((chartMatrix (wordFrame hn u) i).map (wordHom hn hu)) := by
  have := (isFrameMatrix_universalChain (wordFrame hn u) i).coordMap (wordHom hn hu).toRingHom
  rw [← map_wordHom hn hu]
  exact this

/-- The word with the other last letter. -/
def otherWord (u : Fin (n + 1) → Fin 2) : Fin (n + 1) → Fin 2 :=
  Function.update u (Fin.last n) (1 - u (Fin.last n))

/-- The ratio of the coordinates of two words with different last letters is an entry of the frame
matrix. -/
theorem wordRatio_otherWord {U : ChartSet (n + 1)} {u : Fin (n + 1) → Fin 2} (hu : u ∈ U.1) :
    wordRatio (N := N) hn hu (otherWord u) =
      (chartMatrix (wordFrame hn u) (Fin.last (n + 1))).map (wordHom hn hu)
        (top (isStack_stack (letters u) hn) (1 - letters u n)) (Fin.last n) :=
  congrArg (wordHom hn hu) (frameMinor_stackFrame_succ (w := letters u)
    (w' := letters (otherWord u)) hn
    (fun k hk => by
      have h : k < n + 1 := hk.trans n.lt_succ_self
      rw [letters, letters, dif_pos h, dif_pos h]
      exact Function.update_of_ne (fun e => hk.ne (congrArg Fin.val e)) _ _)
    (by
      rw [letters, letters, dif_pos n.lt_succ_self, dif_pos n.lt_succ_self]
      exact Function.update_self _ _ _))

/-- **The chart of a word is a line over the chart of the word without its last letter**: its
functions are the polynomials in the ratio of the coordinates. -/
theorem bijective_eval₂_wordRatio (u : Fin (n + 1) → Fin 2) (d : ℤ) (w : Fin 2 → ℤ) :
    Function.Bijective (Polynomial.eval₂RingHom
      ((projection (N := N) hn d w).app ⟨{u}, Finset.singleton_nonempty u⟩).toRingHom
      (wordRatio hn (Finset.mem_singleton_self u) (otherWord u))) := by
  have h1 : chartFrames (N := N) (Nat.le_of_succ_le hn)
      (initCharts ⟨{u}, Finset.singleton_nonempty u⟩) =
        {stackFrame (letters u) (Nat.le_of_succ_le hn)} := by
    rw [← show wordFrame (N := N) (Nat.le_of_succ_le hn) (fun k => u k.castSucc) =
      stackFrame (letters u) (Nat.le_of_succ_le hn) from funext fun i => wordFrame_castSucc hn u i]
    simp [chartFrames, initCharts]
  have h2 : chartFrames (N := N) hn ⟨{u}, Finset.singleton_nonempty u⟩ =
      {stackFrame (letters u) hn} := Finset.image_singleton _ _
  rw [wordRatio_otherWord]
  exact bijective_eval₂ (hn := hn)
    (isUniversalFor_of_eq h1 (isUniversalFor_chartChain (N := N) _ _))
    (isUniversalFor_of_eq h2 (isUniversalFor_chartChain (N := N) hn _)) (map_projectionHom hn _)
    (isFrameMatrix_map_wordHom hn (Finset.mem_singleton_self u) (Fin.last (n + 1)))

/-- The coordinates of the two lines are inverse to each other on their intersection. -/
theorem wordRatio_otherWord_mul {U : ChartSet (n + 1)} {u : Fin (n + 1) → Fin 2} (hu : u ∈ U.1)
    (hu' : otherWord u ∈ U.1) :
    wordRatio (N := N) hn hu (otherWord u) * wordRatio hn hu' u = 1 :=
  (wordRatio_mul hn hu hu' u).trans (wordRatio_self hn hu)

/-- **The two lines cover**: a chain which without its last member lies in the chart of a word lies
in the chart of that word with a letter added. -/
theorem exists_isFramedBy_snoc {K : Type} [Field K] {v : Fin n → Fin 2} {L : Chain K N (n + 1)}
    (hL : L.truncate.IsFramedBy (wordFrame (Nat.le_of_succ_le hn) v)) :
    ∃ c : Fin 2, L.IsFramedBy (wordFrame hn (Fin.snoc (α := fun _ => Fin 2) v c)) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) K, (L.truncate.space
      (Fin.last n)).IsFrameMatrix (stack (letters v) (Nat.le_of_succ_le hn)) M := hL (Fin.last n)
  obtain ⟨c, t, ht⟩ := exists_eq_step (hn := hn) hM
  have hc (k : ℕ) (hk : k < n) : Function.update (letters v) n c k = letters v k :=
    Function.update_of_ne hk.ne _ _
  refine ⟨c, ?_⟩
  have h1 : L.IsFramedBy (stackFrame (Function.update (letters v) n c) hn) := by
    refine (isFramedBy_stackFrame_succ _ hn L).2 ⟨IsFramedBy.congr (hn := hn) hc hL, ?_⟩
    rw [ht, step_space_last]
    exact ⟨_, isFrameMatrix_step (hn := hn) (isFrameMatrix_congr (hn := hn) hc hM) t⟩
  rwa [show wordFrame hn (Fin.snoc (α := fun _ => Fin 2) v c) =
    stackFrame (Function.update (letters v) n c) hn from funext fun i =>
      stack_congr (w := letters (Fin.snoc (α := fun _ => Fin 2) v c))
        (w' := Function.update (letters v) n c) ((Nat.le_of_lt_succ i.2).trans hn) fun k hk => by
          have h : k < n + 1 := hk.trans_le (Nat.le_of_lt_succ i.2)
          rw [letters, dif_pos h]
          rcases (Nat.le_of_lt_succ h).lt_or_eq with h' | rfl
          · rw [hc k h', letters, dif_pos h']
            exact Fin.snoc_castSucc (α := fun _ => Fin 2) c v ⟨k, h'⟩
          · rw [Function.update_self]
            exact Fin.snoc_last (α := fun _ => Fin 2) c v]

/-- **The weight of the coordinate of the line**: the difference of the weights of the basis vectors
on top of the two stacks. -/
theorem wordRatio_otherWord_mem_piece {U : ChartSet (n + 1)} {u : Fin (n + 1) → Fin 2}
    (hu : u ∈ U.1) (d : ℤ) (w : Fin 2 → ℤ) :
    wordRatio hn hu (otherWord u) ∈ (chartDiagram hn d w).piece U
      (w (u (Fin.last n)) - w (1 - u (Fin.last n)) +
        d * ((Finset.univ.filter fun k : Fin n => u k.castSucc = u (Fin.last n)).card -
          (Finset.univ.filter fun k : Fin n => u k.castSucc = 1 - u (Fin.last n)).card)) := by
  have hcard (c : Fin 2) : height (letters u) n c =
      (Finset.univ.filter fun k : Fin n => u k.castSucc = c).card := by
    rw [height, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    refine ⟨fun ⟨hk, h⟩ => ⟨⟨k, hk⟩, ?_, rfl⟩, ?_⟩
    · rwa [letters, dif_pos (hk.trans n.lt_succ_self)] at h
    · rintro ⟨k, h, rfl⟩
      refine ⟨k.2, ?_⟩
      rw [letters, dif_pos (k.2.trans n.lt_succ_self)]
      exact h
  have hlast : letters u n = u (Fin.last n) := dif_pos n.lt_succ_self
  have h := frameMatrix_mem_piece (isWeight_neg_torusWeight d w) (chartCoaction_spec hn d w U).1
    (isFrameMatrix_map_wordHom hn hu (Fin.last (n + 1)))
    (top (isStack_stack (letters u) hn) (1 - letters u n)) (Fin.last n)
  rw [← wordRatio_otherWord] at h
  refine (congrArg (wordRatio hn hu (otherWord u) ∈ (chartDiagram hn d w).piece U ·) ?_).mpr h
  show _ = -(w (1 - letters u n) + d * (height (letters u) n (1 - letters u n) : ℕ)) -
    -(w (letters u n) + d * (height (letters u) n (letters u n) : ℕ))
  rw [hcard, hcard, hlast]
  ring

end FurtherTheory.EquivariantSheaf

end
