/-
Webs made of upward framed arcs at separated heights.
-/
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Skein.SLn.Stated

/-!
# Arcs at separated heights

Arcs of a surface, each simple and running from the boundary to the boundary, are lifted with
given heights and upward framing.  When two arcs which meet lie wholly above one another and ends
on one wall have different heights, this is an `n`-web without vertices.  It only depends up to
isotopy on the relations of the heights, and an arc above all others is a factor of its class.

## Main statements

* `Skein.RiseArcs.isWebParam`: lifts which differ in height where they meet form a web.
* `Skein.RiseArcs.isotopic_of_apart`: such webs with the same relations are isotopic.
* `Skein.RiseArcs.isotopic_riseWeb`: the web depends only on the relations of the heights.
* `Skein.RiseArcs.mk_riseWeb_eq_mul`: an arc above all the others is a left factor.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RiseArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {m n : ℕ}

/-- Regular simple arcs which meet the boundary exactly at their ends. -/
structure IsArcs (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    (γ : Fin m → ℝ → S) : Prop where
  /-- The arcs are smooth. -/
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (Icc 0 1)
  /-- The arcs are regular. -/
  velocity_ne_zero : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0
  /-- Each arc is simple. -/
  injOn : ∀ j, InjOn (γ j) (Icc 0 1)
  /-- The ends, and only they, lie on the boundary. -/
  mem_boundary_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ I.boundary S ↔ t = 0 ∨ t = 1)

/-- The heights `η` separate the arcs `γ` along `above`. -/
structure IsSeparated (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ)
    (above : Fin m → Fin m → Prop) : Prop where
  /-- The heights are smooth. -/
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)
  /-- Two arcs which meet are comparable. -/
  above_or_above : ∀ j j', j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    γ j t = γ j' t' → above j j' ∨ above j' j
  /-- An arc above another is wholly higher. -/
  lt_of_above : ∀ j j', above j j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, η j' t' < η j t
  /-- Two ends on one wall have different heights. -/
  end_ne : ∀ p q : Fin m × Bool, p ≠ q →
    connectedComponentIn (I.boundary S) (γ p.1 (endTime p.2)) =
      connectedComponentIn (I.boundary S) (γ q.1 (endTime q.2)) →
    η p.1 (endTime p.2) ≠ η q.1 (endTime q.2)

/-- The heights `η` are apart along `above`: where two arcs meet, the one above is higher. -/
structure IsApart (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ)
    (above : Fin m → Fin m → Prop) : Prop where
  /-- The heights are smooth. -/
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)
  /-- Two arcs which meet are comparable. -/
  above_or_above : ∀ j j', j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    γ j t = γ j' t' → above j j' ∨ above j' j
  /-- Where two arcs meet, the one above is higher. -/
  lt_of_eq : ∀ j j', j ≠ j' → above j j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    γ j t = γ j' t' → η j' t' < η j t
  /-- Two ends on one wall have different heights. -/
  end_ne : ∀ p q : Fin m × Bool, p ≠ q →
    connectedComponentIn (I.boundary S) (γ p.1 (endTime p.2)) =
      connectedComponentIn (I.boundary S) (γ q.1 (endTime q.2)) →
    η p.1 (endTime p.2) ≠ η q.1 (endTime q.2)

/-- The times of the ends lie in the unit interval. -/
theorem endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

variable {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop}

omit [IsManifold I ∞ S] in
/-- Separated heights are apart. -/
theorem IsSeparated.isApart (h : IsSeparated I γ η above) : IsApart I γ η above :=
  ⟨h.contDiffOn, h.above_or_above,
    fun j j' _ hab t ht t' ht' _ => h.lt_of_above j j' hab t ht t' ht', h.end_ne⟩

/-- **Lifts at heights which are apart form a web.** -/
theorem isWebParam (hγ : IsArcs I γ) (h : IsApart I γ η above) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      fun j => verticalCurve I (γ j) (η j) := by
  have hint : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → t ≠ 1 → γ j t ∈ I.interior S :=
    fun j t ht h0 h1 => by
      rw [← I.compl_boundary]
      exact fun hb => ((hγ.mem_boundary_iff j t ht).1 hb).elim h0 h1
  refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩, fun i => i.elim0,
    fun i => i.elim0, fun j j' t ht t' ht' hp => Or.inl ?_, fun _ _ => ⟨1, one_pos, rfl⟩,
    fun x y _ _ hcomp hh => ?_, fun x hx => ?_⟩
  · exact (hγ.contMDiffOn j).prodMk (h.contDiffOn j).contMDiffOn
  · exact (SLnCut.continuous_verticalField (I := I) (S := S)).comp_continuousOn
      ((hγ.contMDiffOn j).continuousOn.prodMk (h.contDiffOn j).continuousOn)
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc_zero_one t ht)
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hv : mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => (γ j s, η j s)) (Icc 0 1) t =
        (mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t).prod
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (η j) (Icc 0 1) t) :=
      mfderivWithin_prodMk ((hγ.contMDiffOn j t ht).mdifferentiableWithinAt (by simp))
        (((h.contDiffOn j).contMDiffOn t ht).mdifferentiableWithinAt (by simp)) hu
    have h1 := congrArg Prod.fst hab
    simp only [curveVelocity] at h1
    erw [hv] at h1
    have h1' : @HAdd.hAdd E E E _
        (a • (show E from mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t (1 : ℝ))) (b • (0 : E)) = 0 :=
      h1
    rw [smul_zero, add_zero] at h1'
    have ha : a = 0 := by
      refine (smul_eq_zero.1 h1').resolve_right fun h0 => hγ.velocity_ne_zero j t ht ?_
      exact ContinuousLinearMap.ext_ring h0
    subst ha
    refine ⟨rfl, ?_⟩
    rw [zero_smul, zero_add] at hab
    have h2 : b • (1 : ℝ) = 0 := congrArg Prod.snd hab
    simpa using h2
  · exact hint j t (Ioo_subset_Icc_self ht) ht.1.ne' ht.2.ne
  · have h1 : γ j t = γ j' t' := congrArg Prod.fst hp
    have h2 : η j t = η j' t' := congrArg Prod.snd hp
    by_cases hj : j = j'
    · subst hj
      exact ⟨rfl, hγ.injOn j ht ht' h1⟩
    · rcases h.above_or_above j j' hj t ht t' ht' h1 with hab | hab
      · exact absurd h2 (h.lt_of_eq j j' hj hab t ht t' ht' h1).ne'
      · exact absurd h2 (h.lt_of_eq j' j (Ne.symm hj) hab t' ht' t ht h1.symm).ne
  · by_contra hne
    exact h.end_ne x y hne hcomp hh
  · have hb : γ x.1 (endTime x.2) ∈ I.boundary S :=
      (hγ.mem_boundary_iff x.1 _ (endTime_mem x.2)).2 (by cases x.2 <;> simp [endTime])
    rw [← I.compl_boundary] at hx
    exact absurd hb hx

/-- The stated web of separated lifts. -/
def riseWeb (hγ : IsArcs I γ) (h : IsSeparated I γ η above) (s : Fin m → Bool → Fin n) :
    FramedWeb I S n where
  frames := webFrames (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    fun j => verticalCurve I (γ j) (η j)
  vertices := webVertices (fun j => verticalCurve I (γ j) (η j))
  states := webStates (fun j => verticalCurve I (γ j) (η j)) s
  exists_param := ⟨0, m, _, _, s, isWebParam hγ h.isApart, rfl, rfl, rfl⟩

omit [IsManifold I ∞ S] in
/-- Heights between two families which are apart with the same relations are apart. -/
theorem IsApart.convex (h : IsApart I γ η above) (h' : IsApart I γ η' above)
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn (I.boundary S) (γ p.1 (endTime p.2)) =
        connectedComponentIn (I.boundary S) (γ q.1 (endTime q.2)) →
      (η p.1 (endTime p.2) < η q.1 (endTime q.2) ↔
        η' p.1 (endTime p.2) < η' q.1 (endTime q.2)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsApart I γ (fun j t => (1 - u) * η j t + u * η' j t) above := by
  have key : ∀ {a b a' b' : ℝ}, a < b → a' < b' →
      (1 - u) * a + u * a' < (1 - u) * b + u * b' := fun {a b a' b'} h1 h2 => by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using h1
    · nlinarith [hu.2]
  refine ⟨fun j => (contDiffOn_const.mul (h.contDiffOn j)).add
      (contDiffOn_const.mul (h'.contDiffOn j)), h.above_or_above,
    fun j j' hne hab t ht t' ht' he => key (h.lt_of_eq j j' hne hab t ht t' ht' he)
      (h'.lt_of_eq j j' hne hab t ht t' ht' he), fun p q hpq e => ?_⟩
  rcases lt_or_gt_of_ne (h.end_ne p q hpq e) with hlt | hlt
  · exact (key hlt ((hord p q e).1 hlt)).ne
  · exact (key hlt ((hord q p e.symm).1 hlt)).ne'

/-- **Webs of lifts which are apart with the same relations are isotopic.** -/
theorem isotopic_of_apart (hγ : IsArcs I γ) (h : IsApart I γ η above) (h' : IsApart I γ η' above)
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn (I.boundary S) (γ p.1 (endTime p.2)) =
        connectedComponentIn (I.boundary S) (γ q.1 (endTime q.2)) →
      (η p.1 (endTime p.2) < η q.1 (endTime q.2) ↔
        η' p.1 (endTime p.2) < η' q.1 (endTime q.2)))
    (s : Fin m → Bool → Fin n) {W W' : FramedWeb I S n}
    (hfr : W.frames = webFrames (Fin.elim0 : Fin 0 → _) fun j => verticalCurve I (γ j) (η j))
    (hvx : W.vertices = webVertices fun j => verticalCurve I (γ j) (η j))
    (hst : W.states = webStates (fun j => verticalCurve I (γ j) (η j)) s)
    (hfr' : W'.frames = webFrames (Fin.elim0 : Fin 0 → _) fun j => verticalCurve I (γ j) (η' j))
    (hvx' : W'.vertices = webVertices fun j => verticalCurve I (γ j) (η' j))
    (hst' : W'.states = webStates (fun j => verticalCurve I (γ j) (η' j)) s) :
    W.Isotopic W' := by
  have hsub : (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ (fun p : ℝ × ℝ => p.2) ⁻¹' Icc (0 : ℝ) 1 :=
    fun p hp => hp.2
  refine .rel _ _ ⟨0, m, fun _ i => i.elim0,
    fun u j => verticalCurve I (γ j) (fun t => (1 - u) * η j t + u * η' j t), s, fun i => i.elim0,
    fun j => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => γ j p.2) (univ ×ˢ Icc 0 1) :=
      (hγ.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn hsub
    have hht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (1 - p.1) * η j p.2 + p.1 * η' j p.2)
        (univ ×ˢ Icc 0 1) :=
      ((contDiff_const.sub contDiff_fst).contDiffOn.mul
        ((h.contDiffOn j).comp contDiff_snd.contDiffOn hsub)).add
        (contDiff_fst.contDiffOn.mul ((h'.contDiffOn j).comp contDiff_snd.contDiffOn hsub))
    exact ⟨hpos.prodMk hht.contMDiffOn,
      (SLnCut.continuous_verticalField (I := I) (S := S)).comp_continuousOn
        (hpos.continuousOn.prodMk hht.continuousOn)⟩
  · convert isWebParam (n := n) hγ (h.convex h' hord hu)
  all_goals simp [hfr, hvx, hst, hfr', hvx', hst',
    Subsingleton.elim (fun i : Fin 0 => i.elim0) Fin.elim0]

/-- **The web depends only on the relations of the heights.** -/
theorem isotopic_riseWeb (hγ : IsArcs I γ) (h : IsSeparated I γ η above)
    (h' : IsSeparated I γ η' above)
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn (I.boundary S) (γ p.1 (endTime p.2)) =
        connectedComponentIn (I.boundary S) (γ q.1 (endTime q.2)) →
      (η p.1 (endTime p.2) < η q.1 (endTime q.2) ↔
        η' p.1 (endTime p.2) < η' q.1 (endTime q.2)))
    (s : Fin m → Bool → Fin n) : (riseWeb hγ h s).Isotopic (riseWeb hγ h' s) :=
  isotopic_of_apart hγ h.isApart h'.isApart hord s rfl rfl rfl rfl rfl rfl

section Split

variable {γ : Fin (m + 1) → ℝ → S} {η : Fin (m + 1) → ℝ → ℝ}
  {above : Fin (m + 1) → Fin (m + 1) → Prop}

omit [IsManifold I ∞ S] in
/-- A subfamily of arcs. -/
theorem IsArcs.comp {k l : ℕ} {δ : Fin l → ℝ → S} (h : IsArcs I δ) (e : Fin k → Fin l) :
    IsArcs I fun i => δ (e i) :=
  ⟨fun _ => h.contMDiffOn _, fun _ => h.velocity_ne_zero _, fun _ => h.injOn _,
    fun _ => h.mem_boundary_iff _⟩

omit [IsManifold I ∞ S] in
/-- A subfamily of separated lifts, without repetition, is separated. -/
theorem IsSeparated.comp {k l : ℕ} {δ : Fin l → ℝ → S} {θ : Fin l → ℝ → ℝ}
    {ab : Fin l → Fin l → Prop} (h : IsSeparated I δ θ ab) {e : Fin k → Fin l}
    (he : Function.Injective e) :
    IsSeparated I (fun i => δ (e i)) (fun i => θ (e i)) fun i i' => ab (e i) (e i') where
  contDiffOn _ := h.contDiffOn _
  above_or_above i i' hne := h.above_or_above (e i) (e i') (he.ne hne)
  lt_of_above i i' := h.lt_of_above (e i) (e i')
  end_ne p q hpq := h.end_ne (e p.1, p.2) (e q.1, q.2) fun e' =>
    hpq (Prod.ext (he (Prod.ext_iff.1 e').1) (Prod.ext_iff.1 e').2)

/-- The data of a web over a family are those of one member and of the others. -/
theorem riseWeb_union (hγ : IsArcs I γ) (h : IsSeparated I γ η above)
    (s : Fin (m + 1) → Bool → Fin n) (j₀ : Fin (m + 1)) :
    (riseWeb hγ h s).frames =
        (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
            (h.comp (Function.injective_of_subsingleton _)) fun _ => s j₀).frames ∪
          (riseWeb (hγ.comp j₀.succAbove) (h.comp Fin.succAbove_right_injective)
            fun i => s (j₀.succAbove i)).frames ∧
      (riseWeb hγ h s).vertices =
        (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
            (h.comp (Function.injective_of_subsingleton _)) fun _ => s j₀).vertices ∪
          (riseWeb (hγ.comp j₀.succAbove) (h.comp Fin.succAbove_right_injective)
            fun i => s (j₀.succAbove i)).vertices ∧
      ∀ k, (riseWeb hγ h s).states k =
        (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
            (h.comp (Function.injective_of_subsingleton _)) fun _ => s j₀).states k ∪
          (riseWeb (hγ.comp j₀.succAbove) (h.comp Fin.succAbove_right_injective)
            fun i => s (j₀.succAbove i)).states k := by
  refine ⟨?_, ?_, fun k => ?_⟩ <;> ext p <;>
    simp only [riseWeb, webFrames, webVertices, webStates, mem_union, mem_iUnion, mem_ofPred_eq,
      endFrame, Prod.exists, Fin.exists_iff_succAbove j₀, Fin.exists_fin_one, IsEmpty.exists_iff,
      false_or]
  all_goals exact and_or_left

variable [FiniteDimensional ℝ E]

/-- **An arc above all the others is a left factor.** -/
theorem mk_riseWeb_eq_mul (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (v : Rˣ)
    (hγ : IsArcs I γ) (h : IsSeparated I γ η above) (s : Fin (m + 1) → Bool → Fin n)
    (j₀ : Fin (m + 1))
    (htop : ∀ j, j ≠ j₀ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, η j t' < η j₀ t) :
    StatedSLnSkein.mk o R v (riseWeb hγ h s) =
      StatedSLnSkein.mk o R v (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
          (h.comp (Function.injective_of_subsingleton _)) fun _ => s j₀) *
        StatedSLnSkein.mk o R v (riseWeb (hγ.comp j₀.succAbove)
          (h.comp Fin.succAbove_right_injective) fun i => s (j₀.succAbove i)) := by
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    (h.contDiffOn j₀).continuousOn
  choose tM htM hmax using fun i : Fin m =>
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
      (h.contDiffOn (j₀.succAbove i)).continuousOn
  obtain ⟨b, hbt, hbo⟩ : ∃ b, b < η j₀ tm ∧ ∀ i, η (j₀.succAbove i) (tM i) < b := by
    rcases isEmpty_or_nonempty (Fin m) with he | he
    · exact ⟨η j₀ tm - 1, by linarith, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => η (j₀.succAbove i) (tM i)
      have := htop _ (Fin.succAbove_ne j₀ i₀) tm htm (tM i₀) (htM i₀)
      exact ⟨(η (j₀.succAbove i₀) (tM i₀) + η j₀ tm) / 2, by linarith,
        fun i => by linarith [hi₀ i]⟩
  have h' : IsSeparated I γ (fun j t => η j t - b) above :=
    ⟨fun j => (h.contDiffOn j).sub contDiffOn_const, h.above_or_above,
      fun j j' hab t ht t' ht' => sub_lt_sub_right (h.lt_of_above j j' hab t ht t' ht') b,
      fun p q hpq e he => h.end_ne p q hpq e (sub_left_injective he)⟩
  have hord : ∀ p q : ℝ, p < q ↔ p - b < q - b := fun p q => (sub_lt_sub_iff_right b).symm
  have hstack : FramedWeb.IsStack
      (riseWeb (hγ.comp fun _ : Fin 1 => j₀) (h.comp (Function.injective_of_subsingleton _))
        fun _ => s j₀)
      (riseWeb (hγ.comp j₀.succAbove) (h.comp Fin.succAbove_right_injective)
        fun i => s (j₀.succAbove i))
      (riseWeb hγ h' s) := by
    refine ⟨_, _, isotopic_riseWeb _ _ (h'.comp (Function.injective_of_subsingleton _))
        (fun p q _ => hord _ _) _,
      isotopic_riseWeb _ _ (h'.comp Fin.succAbove_right_injective) (fun p q _ => hord _ _) _,
      ?_, ?_, riseWeb_union hγ h' s j₀⟩
    · rintro z ⟨x, hx, rfl⟩
      simp only [riseWeb, webFrames, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or] at hx
      obtain ⟨-, t, ht, a, c, d, -, -, rfl⟩ := hx
      show 0 < η j₀ t - b
      have := isMinOn_iff.1 hmin t ht
      linarith
    · rintro z ⟨x, hx, rfl⟩
      simp only [riseWeb, webFrames, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or] at hx
      obtain ⟨i, t, ht, a, c, d, -, -, rfl⟩ := hx
      show η (j₀.succAbove i) t - b < 0
      have := isMaxOn_iff.1 (hmax i) t ht
      linarith [hbo i]
  rw [StatedSLnSkein.mk, RingQuot.mkAlgHom_rel R (.inl ⟨_, _,
      isotopic_riseWeb hγ h h' (fun p q _ => hord _ _) s, rfl, rfl⟩),
    StatedSLnSkein.mk, StatedSLnSkein.mk, ← map_mul]
  exact (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr ⟨_, _, _, hstack, rfl, rfl⟩)))).symm

end Split

end Skein.RiseArcs
