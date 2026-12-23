/-
Attaching links in a four-manifold and the nodes of the proof which show them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Down
import Canon.Lemmas.Links5.Proofs.Cerf.ClosedTubes
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Attaching links and the nodes of the proof

An attaching link consists of closed solid tori in a level of a four-manifold; a regular node of the
proof has open tubes in the place of these.  It shows the attaching link if the parts below the
levels, the levels and the closed tubes of radius one agree.  Every attaching link is shown by a
regular node of the proof, which is unique up to an isotopy of the tubes in the level.  Conversely a
regular node of the proof shows an attaching link if the part below its level is that of one: the
proof does not ask that this part consists of handles of index at most one.

## Main definitions

* `Links5.Cerf.Shows A N`: the regular node `A` of the proof shows the attaching link `N`.
* `Links5.Cerf.withTube`: other solid tori in the level of an attaching link.

## Main results

* `Links5.Cerf.exists_shows`: every attaching link is shown by a regular node of the proof.
* `Links5.Cerf.exists_shows_of_image`: the regular nodes of the proof which show attaching links.
* `Links5.Cerf.Shows.isTubeIsotopy`: the node of the proof is unique up to isotopy.
* `Links5.Cerf.eqvGen_iff_of_correspondence`: corresponding relations generate corresponding
  equivalences.
-/

open Set Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Real

noncomputable section

namespace Links5.Cerf

section Relation

variable {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} {C : β → α → Prop}

open Relation

/-- Two relations on sets in correspondence generate corresponding equivalences if the members in
correspondence with one and the same member are equivalent, and each relation between two members
is carried over between some members which correspond to them. -/
theorem eqvGen_iff_of_correspondence (hC : ∀ a, ∃ b, C b a)
    (hS : ∀ a b b', C b a → C b' a → EqvGen S b b')
    (hR : ∀ b a a', C b a → C b a' → EqvGen R a a')
    (hRS : ∀ a a', R a a' → ∃ b b', C b a ∧ C b' a' ∧ EqvGen S b b')
    (hSR : ∀ a b b', C b a → S b b' → ∃ a', C b' a' ∧ EqvGen R a a')
    (hSR' : ∀ a' b b', C b' a' → S b b' → ∃ a, C b a) {a a' : α} {b b' : β}
    (h : C b a) (h' : C b' a') : EqvGen R a a' ↔ EqvGen S b b' := by
  constructor
  · intro H
    induction H generalizing b b' with
    | rel a a' H =>
      obtain ⟨c, c', hc, hc', H⟩ := hRS a a' H
      exact .trans _ _ _ (hS a b c h hc) (.trans _ _ _ H (hS a' c' b' hc' h'))
    | refl a => exact hS a b b' h h'
    | symm a a' _ ih => exact (ih h' h).symm
    | trans a c a' _ _ ih ih' =>
      obtain ⟨d, hd⟩ := hC c
      exact .trans _ _ _ (ih h hd) (ih' hd h')
  · intro H
    have key : ∀ b b', EqvGen S b b' → ((∃ a, C b a) ↔ ∃ a, C b' a) := fun b b' H => by
      induction H with
      | rel b b' H =>
        exact ⟨fun ⟨a, ha⟩ => (hSR a b b' ha H).imp fun _ h => h.1,
          fun ⟨a', ha'⟩ => hSR' a' b b' ha' H⟩
      | refl b => rfl
      | symm b b' _ ih => exact ih.symm
      | trans b c b' _ _ ih ih' => exact ih.trans ih'
    induction H generalizing a a' with
    | rel b b' H =>
      obtain ⟨c', hc', H⟩ := hSR a b b' h H
      exact .trans _ _ _ H (hR b' c' a' hc' h')
    | refl b => exact hR b a a' h h'
    | symm b b' _ ih => exact (ih h' h).symm
    | trans b c b' H _ ih ih' =>
      obtain ⟨d, hd⟩ := (key b c H).1 ⟨a, h⟩
      exact .trans _ _ _ (ih h hd) (ih' hd h')

end Relation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {A B : Node M} {N N' : Published5.Cerf.AttachingLink M}

/-- The regular node `A` of the proof *shows* the attaching link `N`: both have the same part below
the level and the same level, and up to the numbering the same tubes over the closed unit disc. -/
structure Shows (A : Node M) (N : Published5.Cerf.AttachingLink M) : Prop where
  /-- The node of the proof is regular. -/
  isRegular : A.IsRegular
  /-- The parts below the levels agree. -/
  low_eq : A.low = {x | N.cut x < 0}
  /-- The levels agree. -/
  level_eq : A.level = {x | N.cut x = 0}
  /-- The closed tubes agree. -/
  exists_equiv : ∃ e : Fin N.numTubes ≃ Fin A.count, ∀ i t w, ‖w‖ ≤ 1 →
    A.tube (e i) (t, w) = N.tube i (t, w)

/-- Every attaching link is shown by a regular node of the proof with the same function. -/
theorem exists_shows (N : Published5.Cerf.AttachingLink M) :
    ∃ A : Node M, Shows A N ∧ A.cut = N.cut := by
  obtain ⟨ψ, -, hψ, hT⟩ := exists_squeeze (F := fun _ => N.tube)
    (fun i => (N.isTubeFamily.contMDiff i).comp contMDiff_snd) fun _ => N.isTubeFamily
  refine ⟨⟨N.cut, N.numTubes, fun i p => N.tube i (p.1, ψ p.2)⟩, ⟨⟨N.contMDiff_cut,
    fun x hx h0 => ?_, hT 0 (left_mem_Icc.2 zero_le_one)⟩, rfl, rfl, Equiv.refl _,
    fun i t w hw => congrArg (fun w => N.tube i (t, w)) (hψ w hw)⟩, rfl⟩
  obtain ⟨v, hv⟩ := (N.isRegularValue_cut x hx).2 (1 : ℝ)
  exact one_ne_zero (α := ℝ) (hv.symm.trans (DFunLike.congr_fun h0 v))

/-- The attaching link with the function of `N` and other solid tori in its level. -/
def withTube (N : Published5.Cerf.AttachingLink M) {n : ℕ} {T : Fin n → ℝ × ℂ → M}
    (hT : Published5.Cerf.IsTubeFamily N.cut T) : Published5.Cerf.AttachingLink M :=
  { N with numTubes := n, tube := T, isTubeFamily := hT }

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Tubes of the proof are solid tori. -/
theorem isTubeFamily_of_isTubeSystem {h : M → ℝ} {n : ℕ} {T : Fin n → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) : Published5.Cerf.IsTubeFamily h T :=
  ⟨hT.contMDiff, hT.periodic, hT.mem, fun i t w _ => hT.mfderiv_injective i (t, w),
    fun i j s t w w' _ _ => hT.injective i j s t w w'⟩

/-- A regular node of the proof shows an attaching link if a diffeomorphism carries the part below
the level of an attaching link and this level to those of the node of the proof. -/
theorem exists_shows_of_image (hB : B.IsRegular) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M)
    (hlow : ψ '' {x | N.cut x < 0} = B.low) (hlev : ψ '' {x | N.cut x = 0} = B.level) :
    ∃ N' : Published5.Cerf.AttachingLink M, Shows B N' ∧ N'.cut = N.cut ∘ ψ.symm := by
  have hψ : ∀ x, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ψ.symm x := ψ.symm.isLocalDiffeomorph
  have hN : ∀ x, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ N.cut x := N.contMDiff_cut
  have hpre : ∀ {s : Set ℝ}, ψ '' {x | N.cut x ∈ s} = {x | (N.cut ∘ ψ.symm) x ∈ s} := fun {s} =>
    Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => by
      rw [← e]
      simpa using hy, fun hx => ⟨ψ.symm x, hx, ψ.apply_symm_apply x⟩⟩
  have hcrit : ∀ x, IsCriticalPoint (𝓡 4) (N.cut ∘ ψ.symm) x →
      IsCriticalPoint (𝓡 4) N.cut (ψ.symm x) := fun x =>
    (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hψ x)
      ((hN _).mdifferentiableAt (by simp))).1
  have hlow' : B.low = {x | (N.cut ∘ ψ.symm) x < 0} := hlow ▸ hpre (s := Iio 0)
  have hlev' : B.level = {x | (N.cut ∘ ψ.symm) x = 0} := hlev ▸ hpre (s := {0})
  exact ⟨{
    cut := N.cut ∘ ψ.symm
    contMDiff_cut := N.contMDiff_cut.comp ψ.symm.contMDiff
    isRegularValue_cut := fun x hx => by
      refine ⟨(hN _).mdifferentiableAt (by simp) |>.comp x ((hψ x).mdifferentiableAt (by simp)), ?_⟩
      rw [mfderiv_comp x ((hN _).mdifferentiableAt (by simp))
        ((hψ x).mdifferentiableAt (by simp))]
      exact (N.isRegularValue_cut _ hx).2.comp
        ((hψ x).mfderivToContinuousLinearEquiv (by simp)).surjective
    isCompact_nonpos := hpre (s := Iic 0) ▸ N.isCompact_nonpos.image ψ.continuous
    isNondegenerate_of_neg := fun x hx h0 =>
      (isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hψ x) (.of_forall hN)
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint).2
          (N.isNondegenerate_of_neg _ (hcrit x hx) h0)
    index_le_one_of_neg := fun x hx h0 => by
      rw [morseIndex_comp_of_isLocalDiffeomorphAt (hψ x) (hN _) (hcrit x hx)
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint]
      exact N.index_le_one_of_neg _ (hcrit x hx) h0
    numTubes := B.count
    tube := B.tube
    isTubeFamily := isTubeFamily_of_isTubeSystem (hlev' ▸ hB.isTubeSystem) },
    ⟨hB, hlow', hlev', Equiv.refl _, fun _ _ _ _ => rfl⟩, rfl⟩

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Systems of tubes which agree over the closed unit disc are isotopic. -/
theorem areIsotopicTubes_of_eq {m : ℕ} {S : Set M} {T T' : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem S T) (hT' : IsTubeSystem S T')
    (h : ∀ i t w, ‖w‖ ≤ 1 → T i (t, w) = T' i (t, w)) : AreIsotopicTubes S T T' := by
  have hl : ∀ _ : Fin m, (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := fun _ => by norm_num
  have e : shrinkTubes (fun _ => 1 / 2) T = shrinkTubes (fun _ => 1 / 2) T' :=
    funext fun i => funext fun p => h i p.1 _
      ((norm_shrinkDisc_le (by norm_num) le_rfl p.2).trans (by norm_num))
  exact (hT.areIsotopicTubes_shrinkTubes hl).trans
    (e ▸ (hT'.areIsotopicTubes_shrinkTubes hl).symm)

/-- Nodes of the proof which show one attaching link differ by an isotopy of the tubes in the
level. -/
theorem Shows.isTubeIsotopy (hA : Shows A N) (hB : Shows B N) : A.IsTubeIsotopy B := by
  obtain ⟨e, he⟩ := hA.exists_equiv
  obtain ⟨e', he'⟩ := hB.exists_equiv
  have hv : B.level = A.level := hB.level_eq.trans hA.level_eq.symm
  obtain ⟨H, hs, hH, h0, h1⟩ := areIsotopicTubes_of_eq hA.isRegular.isTubeSystem
    (hv ▸ hB.isRegular.isTubeSystem.reindex (e.symm.trans e')) fun i t w hw => by
      obtain ⟨i, rfl⟩ := e.surjective i
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [he i t w hw, he' i t w hw]
  exact ⟨hB.low_eq.trans hA.low_eq.symm, hv, e.symm.trans e', H, hs, hH, h0,
    fun i => congrFun h1 i⟩

end Links5.Cerf
