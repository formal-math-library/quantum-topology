import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InsideWords
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Chains

/-!
# Maps that are pure over a larger tangle

A map that carries the empty chain into the chains of a tangle and each operator of a first tangle
to a multiple of one of that tangle is pure. So is a map that is pure over a part of two tangles
and carries the operators of the rest of the first to those of the second: the restriction of a
pure map to a larger disc is pure, and so is a renaming.

## Main results

* `TangleEmbedding.exists_extend_eq`: chains of a part are chains of the whole;
* `TangleEmbedding.isPure_of_apply_baseChain`, `TangleEmbedding.IsPure.of_le`;
* `InnerTangle.isPure_of_le`: maps linear over more than all outside.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' : LinkDiagram} {b b' d d' : ℕ} {T : VirtualTangleDiagram b}
  {T' : VirtualTangleDiagram b'} {U : VirtualTangleDiagram d} {U' : VirtualTangleDiagram d'}
  {μ : LinkMarking D} {μ' : LinkMarking D'} {ν : Marking T} {ν' : Marking T'}
  {τ : Marking U} {τ' : Marking U'}

namespace TangleEmbedding

/-- The polynomial of a mark or boundary point of a tangle. -/
lemma exists_eval_eq_X (ι : TangleEmbedding μ ν) (m : ν.InternalMark ⊕ Fin b) :
    ∃ P, ι.eval P = X (ι.mark m) := by
  rcases m with m | j
  exacts [⟨X m, ι.eval_X m⟩, ⟨C (X j), ι.eval_C_X j⟩]

/-- What is kept by sums, rational multiples and the marks of a tangle is kept by its
polynomials. -/
lemma eval_smul_induction (ι : TangleEmbedding μ ν) {motive : μ.Chain → Prop}
    (add : ∀ u v, motive u → motive v → motive (u + v))
    (rat : ∀ (q : ℚ) v, motive v → motive (q • v))
    (mark : ∀ m v, motive v → motive ((X (ι.mark m) : μ.Ring) • v))
    (P : ν.Ring) (v : μ.Chain) (hv : motive v) : motive (ι.eval P • v) := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C Q =>
    induction Q using MvPolynomial.induction_on generalizing v with
    | C q =>
      rw [show ι.eval (C (C q)) = algebraMap ℚ μ.Ring q by simp [eval, Marking.evalMarks],
        algebraMap_smul]
      exact rat q v hv
    | add P Q hP hQ => rw [C_add, map_add, add_smul]; exact add _ _ (hP v hv) (hQ v hv)
    | mul_X P j hP => rw [C_mul, map_mul, eval_C_X, mul_smul]; exact hP _ (mark _ v hv)
  | add P Q hP hQ => rw [map_add, add_smul]; exact add _ _ (hP v hv) (hQ v hv)
  | mul_X P m hP => rw [map_mul, eval_X, mul_smul]; exact hP _ (mark _ v hv)

/-- What holds of the empty chain and is kept by sums, rational multiples, the marks and the
operators of a tangle holds of each of its chains. -/
lemma extend_induction (ι : TangleEmbedding μ ν) {motive : μ.Chain → Prop}
    (vac : motive μ.baseChain) (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u + v))
    (rat : ∀ (q : ℚ) v, motive v → motive (q • v))
    (mark : ∀ m v, motive v → motive ((X (ι.mark m) : μ.Ring) • v))
    (row : ∀ r v, motive v → motive (μ.rowUp (ι.row r) v))
    (wide : ∀ x v, motive v → motive (μ.wideUp (ι.crossing x) v)) (w : ν.StateChain) :
    motive (ι.extend w) := by
  classical
  rw [← Marking.sum_single w]
  have hadd : ∀ u v : ν.StateChain, motive (ι.extend u) → motive (ι.extend v) →
      motive (ι.extend (u + v)) := fun u v hu hv =>
    (map_add ι.extend u v).symm ▸ add _ _ hu hv
  have hzero : motive (ι.extend (0 : ν.StateChain)) := (map_zero ι.extend).symm ▸ zero
  refine Finset.sum_induction _ (fun u => motive (ι.extend u)) hadd hzero fun t _ =>
    Finset.sum_induction _ (fun u => motive (ι.extend u)) hadd hzero fun S _ => ?_
  exact Marking.induction_single (motive := fun _ _ u => motive (ι.extend u))
    (ι.extend_vacuum.symm ▸ vac)
    (fun P _ _ u hu => (ι.extend_smul P u).symm ▸ ι.eval_smul_induction add rat mark P _ hu)
    (fun r _ _ u hu => ι.rowUp_extend r u ▸ row r _ hu)
    (fun x _ _ u hu => ι.wideUp_extend x u ▸ wide x _ hu) t S _

variable {ι : TangleEmbedding μ ν} {ι' : TangleEmbedding μ' ν'} {κ : TangleEmbedding μ τ}
  {κ' : TangleEmbedding μ' τ'} {f : μ.Chain →ₗ[ℚ] μ'.Chain}

/-- The chains of a part of a tangle are chains of the tangle. -/
theorem exists_extend_eq (κ' : TangleEmbedding μ' τ') (ι' : TangleEmbedding μ' ν')
    (hmark : ∀ m, κ'.mark m ∈ Set.range ι'.mark) (hrow : ∀ r, κ'.row r ∈ Set.range ι'.row)
    (hwide : ∀ x, κ'.crossing x ∈ Set.range ι'.crossing) (u : τ'.StateChain) :
    ∃ w, κ'.extend u = ι'.extend w := by
  refine κ'.extend_induction (motive := fun v => ∃ w, v = ι'.extend w)
    ⟨_, ι'.extend_vacuum.symm⟩ ⟨0, (map_zero ι'.extend).symm⟩ ?_ ?_ ?_ ?_ ?_ u
  · rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    exact ⟨_, (map_add ι'.extend w₁ w₂).symm⟩
  · rintro q _ ⟨w, rfl⟩
    exact ⟨_, (map_rat_smul ι'.extend q w).symm⟩
  · rintro m _ ⟨w, rfl⟩
    obtain ⟨m', hm'⟩ := hmark m
    obtain ⟨P, hP⟩ := ι'.exists_eval_eq_X m'
    exact ⟨P • w, by rw [← hm', ← hP]; exact (ι'.extend_smul P w).symm⟩
  · rintro r _ ⟨w, rfl⟩
    obtain ⟨r', hr'⟩ := hrow r
    exact ⟨_, hr' ▸ ι'.rowUp_extend r' w⟩
  · rintro x _ ⟨w, rfl⟩
    obtain ⟨x', hx'⟩ := hwide x
    exact ⟨_, hx' ▸ ι'.wideUp_extend x' w⟩

/-- The map carries the chain to one of the second tangle. -/
private def MapsInto (ι' : TangleEmbedding μ' ν') (f : μ.Chain →ₗ[ℚ] μ'.Chain) (v : μ.Chain) :
    Prop :=
  ∃ w, f v = ι'.extend w

private lemma MapsInto.add {u v : μ.Chain} (hu : MapsInto ι' f u) (hv : MapsInto ι' f v) :
    MapsInto ι' f (u + v) := by
  obtain ⟨w₁, h₁⟩ := hu
  obtain ⟨w₂, h₂⟩ := hv
  exact ⟨w₁ + w₂, by rw [map_add, h₁, h₂]; exact (map_add ι'.extend w₁ w₂).symm⟩

private lemma MapsInto.smul {v : μ.Chain} (hv : MapsInto ι' f v) (q : ℚ) :
    MapsInto ι' f (q • v) := by
  obtain ⟨w, h⟩ := hv
  exact ⟨q • w, by rw [map_smul, h]; exact (map_rat_smul ι'.extend q w).symm⟩

private lemma MapsInto.mark {v u : μ.Chain} (hv : MapsInto ι' f v) {m : ν'.InternalMark ⊕ Fin b'}
    (h : f u = (X (ι'.mark m) : μ'.Ring) • f v) : MapsInto ι' f u := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨P, hP⟩ := ι'.exists_eval_eq_X m
  exact ⟨P • w, by rw [h, hw, ← hP]; exact (ι'.extend_smul P w).symm⟩

private lemma MapsInto.row {v u : μ.Chain} (hv : MapsInto ι' f v) {r : Fin ν'.numRows} {q : ℚ}
    (h : f u = q • μ'.rowUp (ι'.row r) (f v)) : MapsInto ι' f u := by
  obtain ⟨w, hw⟩ := hv
  exact ⟨q • ν'.stateRowUp r w, by
    rw [h, hw, ι'.rowUp_extend]; exact (map_rat_smul ι'.extend q _).symm⟩

private lemma MapsInto.wide {v u : μ.Chain} (hv : MapsInto ι' f v) {x : Fin T'.numCrossings}
    {q : ℚ} (h : f u = q • μ'.wideUp (ι'.crossing x) (f v)) : MapsInto ι' f u := by
  obtain ⟨w, hw⟩ := hv
  exact ⟨q • ν'.stateWideUp x w, by
    rw [h, hw, ι'.wideUp_extend]; exact (map_rat_smul ι'.extend q _).symm⟩

/-- **A map that carries the empty chain into a tangle and the operators of a first tangle to
multiples of those of that tangle is pure.** -/
theorem isPure_of_apply_baseChain (hvac : ∃ w, f μ.baseChain = ι'.extend w)
    (hmark : ∀ m, ∃ m', ∀ v, f ((X (ι.mark m) : μ.Ring) • v) = (X (ι'.mark m') : μ'.Ring) • f v)
    (hrow : ∀ r, ∃ r', ∃ q : ℚ, ∀ v, f (μ.rowUp (ι.row r) v) = q • μ'.rowUp (ι'.row r') (f v))
    (hwide : ∀ x, ∃ x', ∃ q : ℚ, ∀ v,
      f (μ.wideUp (ι.crossing x) v) = q • μ'.wideUp (ι'.crossing x') (f v)) :
    ι.IsPure ι' f := by
  refine fun w => ι.extend_induction (motive := MapsInto ι' f) hvac
    ⟨0, by rw [map_zero]; exact (map_zero ι'.extend).symm⟩ (fun _ _ => MapsInto.add)
    (fun q _ h => h.smul q) (fun m v h => ?_) (fun r v h => ?_) (fun x v h => ?_) w
  · obtain ⟨m', hm'⟩ := hmark m
    exact h.mark (hm' v)
  · obtain ⟨r', q, hr'⟩ := hrow r
    exact h.row (hr' v)
  · obtain ⟨x', q, hx'⟩ := hwide x
    exact h.wide (hx' v)

/-- **A pure map is pure over larger tangles** whose operators off the smaller it carries to
multiples of operators of the second. -/
theorem IsPure.of_le (hf : κ.IsPure κ' f) (hle : ∀ u, ∃ w, κ'.extend u = ι'.extend w)
    (hmark : ∀ m, ι.mark m ∈ Set.range κ.mark ∨
      ∃ m', ∀ v, f ((X (ι.mark m) : μ.Ring) • v) = (X (ι'.mark m') : μ'.Ring) • f v)
    (hrow : ∀ r, ι.row r ∈ Set.range κ.row ∨
      ∃ r', ∃ q : ℚ, ∀ v, f (μ.rowUp (ι.row r) v) = q • μ'.rowUp (ι'.row r') (f v))
    (hwide : ∀ x, ι.crossing x ∈ Set.range κ.crossing ∨
      ∃ x', ∃ q : ℚ, ∀ v, f (μ.wideUp (ι.crossing x) v) = q • μ'.wideUp (ι'.crossing x') (f v)) :
    ι.IsPure ι' f := by
  intro w
  refine ι.extend_induction (motive := fun v => ∀ a c u A A', InsideWord κ κ a c u A A' →
    MapsInto ι' f (A v)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ w 0 0 _ _ _ .one
  · intro a c u A A' hA
    obtain ⟨u', hu'⟩ := hf u
    obtain ⟨w', hw'⟩ := hle u'
    exact ⟨w', by rw [hA.apply_vacuum.1, hu', hw']⟩
  · intro a c u A A' _
    exact ⟨0, by rw [map_zero, map_zero]; exact (map_zero ι'.extend).symm⟩
  · intro u v hu hv a c x A A' hA
    rw [map_add]
    exact (hu a c x A A' hA).add (hv a c x A A' hA)
  · intro q v hv a c u A A' hA
    rw [map_smul]
    exact (hv a c u A A' hA).smul q
  · intro m v hv a c u A A' hA
    rcases hmark m with ⟨m₀, hm₀⟩ | ⟨m', hm'⟩
    · obtain ⟨P, hP⟩ := κ.exists_eval_eq_X m₀
      rw [hA.apply_smul, ← hm₀, ← hP]
      exact hv _ _ _ _ _ (hA.scale P)
    · rw [hA.apply_smul]
      exact (hv a c u A A' hA).mark (hm' _)
  · intro r v hv a c u A A' hA
    rw [hA.apply_rowUp]
    refine MapsInto.smul ?_ _
    rcases hrow r with ⟨r₀, hr₀⟩ | ⟨r', q, hr'⟩
    · rw [← hr₀]
      exact hv _ _ _ _ _ (hA.row r₀)
    · exact (hv a c u A A' hA).row (hr' _)
  · intro x v hv a c u A A' hA
    rw [hA.apply_wideUp]
    refine MapsInto.smul ?_ _
    rcases hwide x with ⟨x₀, hx₀⟩ | ⟨x', q, hx'⟩
    · rw [← hx₀]
      exact hv _ _ _ _ _ (hA.wide x₀)
    · exact (hv a c u A A' hA).wide (hx' _)

end TangleEmbedding

namespace InnerTangle

variable {T₂ : VirtualTangleDiagram b} {L : DiagramMatching D D'} {ν₁ : Marking T}
  {ν₂ : Marking T₂}

/-- What a partial bijection above one does not match there, it matches to what that does not
match. -/
private lemma exists_mem_symm_eq_none {α β : Type*} {σ τ : α ≃. β} (h : σ ≤ τ)
    {a : α} (ha : σ a = none) (hτ : τ a ≠ none) : ∃ b, b ∈ τ a ∧ σ.symm b = none := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hτ
  refine ⟨b, hb, ?_⟩
  by_contra hne
  obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 hne
  have h₁ : b ∈ σ a' := (PEquiv.mem_iff_mem σ).1 ha'
  obtain rfl := τ.inj hb (h a' b h₁)
  exact Option.not_mem_none b (ha ▸ h₁)

/-- A map that is linear, up to the parities `p` and `h`, over a matching that extends the outside
to every crossing, arc and mark of the first inside, and carries the empty chain into the second
inside, is pure. -/
theorem isPure_of_le (I : InnerTangle L ν₁ ν₂)
    {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
    {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
    {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}
    (hσ' : L.crossings ≤ σ) (hτ' : L.marks ≤ τ) (hα' : L.arcs ≤ α)
    (hσall : ∀ x, σ x ≠ none) (hτall : ∀ m, τ m ≠ none) (hαall : ∀ j, α j ≠ none)
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {p h : ZMod 2}
    (hf : DiagramMatching.IsOutsideLinear (D := D) (D' := D')
      ⟨L.marking, L.marking', L.circleMarks_pos, L.circleMarks_pos', σ, τ, α, hσ, hslot, harc⟩
      p h f)
    (hvac : ∃ w, f L.marking.baseChain = I.target.extend w) :
    I.source.IsPure I.target f := by
  have hmark : ∀ m, ∃ m', I.target.mark m' ∈ τ (I.source.mark m) := by
    rintro (i | j)
    · obtain ⟨m', hm', hn⟩ := exists_mem_symm_eq_none hτ'
        ((I.marks_eq_none_iff _).2 ⟨i, rfl⟩) (hτall _)
      obtain ⟨i', hi'⟩ := (I.marks_symm_eq_none_iff m').1 hn
      exact ⟨.inl i', by rwa [← hi'] at hm'⟩
    · exact ⟨.inr j, hτ' _ _ (I.boundary_mem j)⟩
  have hcross : ∀ x, ∃ x', I.target.crossing x' ∈ σ (I.source.crossing x) := by
    intro x
    obtain ⟨c', hc', hn⟩ := exists_mem_symm_eq_none hσ'
      ((I.crossings_eq_none_iff _).2 ⟨x, rfl⟩) (hσall _)
    obtain ⟨x', rfl⟩ := (I.crossings_symm_eq_none_iff c').1 hn
    exact ⟨x', hc'⟩
  refine TangleEmbedding.isPure_of_apply_baseChain hvac (fun m => ?_) (fun r => ?_) (fun x => ?_)
  · obtain ⟨m', hm'⟩ := hmark m
    exact ⟨m', hf.1 _ _ hm'⟩
  · suffices ∃ r', DiagramMatching.RowsMatch (D := D) (D' := D')
        ⟨L.marking, L.marking', L.circleMarks_pos, L.circleMarks_pos', σ, τ, α, hσ, hslot, harc⟩
        (I.source.row r) (I.target.row r') by
      obtain ⟨r', hr'⟩ := this
      exact ⟨r', _, fun v => LinearMap.congr_fun (hf.2.1 _ _ hr').1 v⟩
    induction r using Fin.addCases with
    | left u =>
      obtain ⟨⟨x, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨x', hx'⟩ := hcross x
      exact ⟨Fin.castAdd _ (finProdFinEquiv (x', t)), .inl ⟨_, _, t, hx',
        I.source.row_crossing x t, I.target.row_crossing x' t⟩⟩
    | right j =>
      obtain ⟨a', ha', hn⟩ := exists_mem_symm_eq_none hα'
        ((I.arcs_eq_none_iff _).2 ⟨j, rfl⟩) (hαall (I.source.arc j))
      obtain ⟨j', rfl⟩ := (I.arcs_symm_eq_none_iff a').1 hn
      exact ⟨Fin.natAdd _ j', .inr ⟨_, _, ha', I.source.row_arc j, I.target.row_arc j'⟩⟩
  · obtain ⟨x', hx'⟩ := hcross x
    exact ⟨x', _, fun v => LinearMap.congr_fun (hf.2.2 _ _ hx').1 v⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
