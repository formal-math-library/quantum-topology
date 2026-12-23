/-
Homotopies of loops of diffeomorphisms relative to a set of fixed points.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Move

/-!
# Loops of diffeomorphisms relative to fixed points

Homotopies of loops of diffeomorphisms through loops that fix the points of a given set, and their
behaviour under conjugation. If the diffeomorphisms `ψ s` carry `K` into `K` and begin with the
identity, then every loop that fixes `K` is homotopic, relative to `K`, to its conjugate by `ψ 1`.

## Main definitions and results

* `StatementNotions.OpenModuli.HomotopicRel`.
* `StatementNotions.OpenModuli.HomotopicRel.trans`, `StatementNotions.OpenModuli.HomotopicRel.conj`,
  `StatementNotions.OpenModuli.homotopicRel_conj`.
-/

open Set Function
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Homotopy of loops through loops that fix the points of a set. -/
def HomotopicRel (A : Set M) (f g : Move I P M) : Prop :=
  ∃ F : Move I (ℝ × P) M, (∀ p x, F.toFun ((0, p), x) = f.toFun (p, x)) ∧
    (∀ p x, F.toFun ((1, p), x) = g.toFun (p, x)) ∧
    (∃ R : ℝ, ∀ t p x, R ≤ ‖p‖ → F.toFun ((t, p), x) = x) ∧
    ∀ t p, ∀ x ∈ A, F.toFun ((t, p), x) = x

/-- The points fixed by a family of diffeomorphisms are fixed by their inverses. -/
theorem invFun_eq_of_toFun_eq (f : Move I P M) {p : P} {x : M} (h : f.toFun (p, x) = x) :
    f.invFun (p, x) = x := by
  conv_lhs => rw [← h]
  exact f.left_inv p x

namespace HomotopicRel

variable {A B : Set M} {f g k : Move I P M}

/-- A homotopy relative to a set is one relative to each part of it. -/
theorem mono (h : HomotopicRel A f g) (hBA : B ⊆ A) : HomotopicRel B f g := by
  obtain ⟨F, h0, h1, hR, hA⟩ := h
  exact ⟨F, h0, h1, hR, fun t p x hx => hA t p x (hBA hx)⟩

/-- The last loop of a homotopy relative to a set fixes its points. -/
theorem right_eq (h : HomotopicRel A f g) (p : P) {x : M} (hx : x ∈ A) : g.toFun (p, x) = x := by
  obtain ⟨F, -, h1, -, hA⟩ := h
  exact (h1 p x).symm.trans (hA 1 p x hx)

/-- The last member of a homotopy of loops is a loop. -/
theorem isLoop_right (h : HomotopicRel A f g) : g.IsLoop := by
  obtain ⟨F, -, h1, ⟨R, hR⟩, -⟩ := h
  exact ⟨R, fun p x hp => (h1 p x).symm.trans (hR 1 p x hp)⟩

/-- A loop that fixes the points of a set is homotopic to itself. -/
theorem refl (hf : f.IsLoop) (hA : ∀ p, ∀ x ∈ A, f.toFun (p, x) = x) : HomotopicRel A f f := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨f.comap Prod.snd contDiff_snd, fun _ _ => rfl, fun _ _ => rfl,
    ⟨R, fun _ p x hp => hR p x hp⟩, fun _ p x hx => hA p x hx⟩

/-- The last member matters only through its values. -/
theorem congr_right (h : HomotopicRel A f g) (hk : ∀ p x, k.toFun (p, x) = g.toFun (p, x)) :
    HomotopicRel A f k := by
  obtain ⟨F, h0, h1, hR, hA⟩ := h
  exact ⟨F, h0, fun p x => (h1 p x).trans (hk p x).symm, hR, hA⟩

/-- Homotopies can be concatenated. -/
theorem trans (h : HomotopicRel A f g) (h' : HomotopicRel A g k) : HomotopicRel A f k := by
  have hg := fun p x (hx : x ∈ A) => invFun_eq_of_toFun_eq g (h.right_eq p hx)
  obtain ⟨F, hF0, hF1, ⟨R, hR⟩, hFA⟩ := h
  obtain ⟨G, hG0, hG1, ⟨R', hR'⟩, hGA⟩ := h'
  set a : ℝ × P → ℝ × P := fun q => (Real.smoothTransition (2 * q.1), q.2)
  set b : ℝ × P → ℝ × P := fun q => (Real.smoothTransition (2 * q.1 - 1), q.2)
  have ha : ContDiff ℝ ∞ a :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hb : ContDiff ℝ ∞ b := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
  refine ⟨((G.comap b hb).mul (g.comap Prod.snd contDiff_snd).symm).mul (F.comap a ha),
    fun p x => ?_, fun p x => ?_, ⟨max R R', fun t p x hp => ?_⟩, fun t p x hx => ?_⟩
  · change G.toFun ((Real.smoothTransition (2 * 0 - 1), p), g.invFun (p,
      F.toFun ((Real.smoothTransition (2 * 0), p), x))) = f.toFun (p, x)
    simp [Real.smoothTransition.zero_of_nonpos, hF0, hG0, g.right_inv]
  · change G.toFun ((Real.smoothTransition (2 * 1 - 1), p), g.invFun (p,
      F.toFun ((Real.smoothTransition (2 * 1), p), x))) = k.toFun (p, x)
    norm_num [Real.smoothTransition.one_of_one_le, hF1, hG1, g.left_inv]
  · change G.toFun ((Real.smoothTransition (2 * t - 1), p), g.invFun (p,
      F.toFun ((Real.smoothTransition (2 * t), p), x))) = x
    rw [hR _ _ _ (le_of_max_le_left hp), invFun_eq_of_toFun_eq g
      ((hF1 p x).symm.trans (hR 1 p x (le_of_max_le_left hp)))]
    exact hR' _ _ _ (le_of_max_le_right hp)
  · change G.toFun ((Real.smoothTransition (2 * t - 1), p), g.invFun (p,
      F.toFun ((Real.smoothTransition (2 * t), p), x))) = x
    rw [hFA _ _ x hx, hg p x hx]
    exact hGA _ _ x hx

end HomotopicRel

/-- The conjugate of a family of diffeomorphisms by one member of another. -/
def conj {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (ψ : Move I Q M) (q : Q)
    (f : Move I P M) : Move I P M :=
  ((ψ.comap (fun _ : P => q) contDiff_const).symm.mul f).mul
    (ψ.comap (fun _ : P => q) contDiff_const)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The members of the conjugate family. -/
theorem conj_toFun (ψ : Move I Q M) (q : Q) (f : Move I P M) (p : P) (x : M) :
    (conj ψ q f).toFun (p, x) = ψ.invFun (q, f.toFun (p, ψ.toFun (q, x))) := rfl

/-- Homotopic loops have homotopic conjugates. -/
theorem HomotopicRel.conj {A : Set M} {f g : Move I P M} (h : HomotopicRel A f g) (ψ : Move I Q M)
    (q : Q) : HomotopicRel {x | ψ.toFun (q, x) ∈ A} (conj ψ q f) (conj ψ q g) := by
  obtain ⟨F, h0, h1, ⟨R, hR⟩, hA⟩ := h
  refine ⟨OpenModuli.conj ψ q F, fun p x => ?_, fun p x => ?_, ⟨R, fun t p x hp => ?_⟩,
    fun t p x hx => ?_⟩
  · rw [conj_toFun, conj_toFun, h0]
  · rw [conj_toFun, conj_toFun, h1]
  · rw [conj_toFun, hR t p _ hp, ψ.left_inv]
  · rw [conj_toFun, hA t p _ hx, ψ.left_inv]

/-- **Squeezing.** Diffeomorphisms that begin with the identity and carry `K` into `K` conjugate a
loop that fixes `K` to loops homotopic to it relative to `K`. -/
theorem homotopicRel_conj {K : Set M} {f : Move I P M} (hf : f.IsLoop)
    (hK : ∀ p, ∀ x ∈ K, f.toFun (p, x) = x) (ψ : Move I ℝ M) (h0 : ∀ x, ψ.toFun (0, x) = x)
    (hψ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ψ.toFun (s, x) ∈ K) : HomotopicRel K f (conj ψ 1 f) := by
  obtain ⟨R, hR⟩ := hf
  set ψ' : Move I (ℝ × P) M := ψ.comap (fun q : ℝ × P => Real.smoothTransition q.1)
    (Real.smoothTransition.contDiff.comp contDiff_fst) with hψ'
  have hval : ∀ s p x, ((ψ'.symm.mul (f.comap Prod.snd contDiff_snd)).mul ψ').toFun ((s, p), x) =
      ψ.invFun (Real.smoothTransition s, f.toFun (p, ψ.toFun (Real.smoothTransition s, x))) :=
    fun _ _ _ => rfl
  refine ⟨(ψ'.symm.mul (f.comap Prod.snd contDiff_snd)).mul ψ', fun p x => ?_, fun p x => ?_,
    ⟨R, fun t p x hp => ?_⟩, fun t p x hx => ?_⟩
  · rw [hval, Real.smoothTransition.zero, h0, invFun_eq_of_toFun_eq ψ (h0 _)]
  · rw [hval, Real.smoothTransition.one, conj_toFun]
  · rw [hval, hR p _ hp, ψ.left_inv]
  · rw [hval, hK p _ (hψ _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ x hx),
      ψ.left_inv]

end StatementNotions.OpenModuli
