/-
The value of a system of core curves under a linear form on the skein module at `A = -1`.
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.Reparam

/-!
# Core systems in the skein module at `A = -1`

At `A = -1` a twist of the framing does not change the class of a framed link in the Kauffman
bracket skein module of an oriented three-manifold, so the class depends only on the cores of the
bands.  Other linear maps `T` on the skein module are *unframed* for simpler reasons.  For an
unframed linear map this file defines a relation between systems of core curves
(`Skein.Fibred.IsCoreSystem`): two core systems are *skein equivalent* when all framed links with
the cores of the first have the same value as all framed links with the cores of the second.

## Main definitions and results

* `Skein.Homotopy.IsFraming I L c`: the framed link `L` is swept out by bands with the cores `c`.
* `Skein.Homotopy.IsUnframed T`: two framings of the same cores have the same value under `T`.
* `Skein.Homotopy.SkeinEq T c c'`: the core systems `c` and `c'` are skein equivalent under `T`.
* `Skein.Homotopy.SkeinEq.symm`, `SkeinEq.trans`: skein equivalence is an equivalence relation on
  core systems.
* `Skein.Homotopy.IsUnframed.skeinEq_of_eq`: one pair of framings with equal values suffices.
* `Skein.Homotopy.IsUnframed.skeinEq_of_isCoreFamily`: the two ends of a smooth family of core
  systems are skein equivalent.
* `Skein.Homotopy.IsUnframed.skeinEq_of_iUnion_range_eq`: core systems with the same core points
  are skein equivalent.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The framed link `L` is a framing of the curves `c`: it is swept out by a family of bands
whose centre lines are the curves `c i`. -/
def IsFraming (I : ModelWithCorners ℝ E H) {n : ℕ} (L : FramedLink I M) (c : Fin n → ℝ → M) :
    Prop :=
  ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ (L : Set M) = bandSet b ∧ ∀ i s, b i (s, 0) = c i s

variable {o : Manifold.Orientation I M} {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  {T : SkeinModule o R (-1) →ₗ[R] N}

/-- The linear map `T` on the skein module at `A = -1` is **unframed**: two framings of the same
curves have the same value. -/
def IsUnframed (T : SkeinModule o R (-1) →ₗ[R] N) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃c : Fin n → ℝ → M⦄ ⦃L L' : FramedLink I M⦄, IsFraming I L c → IsFraming I L' c →
    T (.mk o R (-1) L) = T (.mk o R (-1) L')

/-- The curves `c` and `c'` are **skein equivalent** under the linear map `T` on the skein module at
`A = -1`: every framing of `c` and every framing of `c'` have the same value. -/
def SkeinEq (T : SkeinModule o R (-1) →ₗ[R] N) {n n' : ℕ} (c : Fin n → ℝ → M)
    (c' : Fin n' → ℝ → M) : Prop :=
  ∀ L L' : FramedLink I M, IsFraming I L c → IsFraming I L' c' →
    T (.mk o R (-1) L) = T (.mk o R (-1) L')

omit [IsManifold I ∞ M] in
/-- A framed link is a framing of the cores of any family of bands sweeping it out. -/
theorem isFraming_of_bandSet {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) : IsFraming I L fun i s => b i (s, 0) :=
  ⟨b, hb, hL, fun _ _ => rfl⟩

omit [IsManifold I ∞ M] in
/-- The curves which have a framing form a core system. -/
theorem IsFraming.isCoreSystem {n : ℕ} {L : FramedLink I M} {c : Fin n → ℝ → M}
    (h : IsFraming I L c) : IsCoreSystem I c := by
  obtain ⟨b, hb, -, hbc⟩ := h
  have h1 := isCoreSystem_of_isBandFamily hb
  have h2 : (fun i s => b i (s, 0)) = c := by
    funext i s
    exact hbc i s
  rwa [h2] at h1

/-- Every core system of a three-manifold has a framing. -/
theorem exists_isFraming [T2Space M] (hE : Module.finrank ℝ E = 3) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) : ∃ L : FramedLink I M, IsFraming I L c := by
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE
  exact ⟨⟨bandSet b, n, b, hb, rfl⟩, b, hb, rfl, hbc⟩

/-- Skein equivalence is symmetric. -/
theorem SkeinEq.symm {n n' : ℕ} {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M} (h : SkeinEq T c c') :
    SkeinEq T c' c :=
  fun L L' hL hL' => (h L' L hL' hL).symm

/-- Skein equivalence is transitive, when the middle curves form a core system of a
three-manifold. -/
theorem SkeinEq.trans [T2Space M] (hE : Module.finrank ℝ E = 3) {n n' n'' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} {c'' : Fin n'' → ℝ → M} (hc' : IsCoreSystem I c') (h : SkeinEq T c c')
    (h' : SkeinEq T c' c'') : SkeinEq T c c'' := by
  intro L L'' hL hL''
  obtain ⟨L', hL'⟩ := exists_isFraming hE hc'
  exact (h L L' hL hL').trans (h' L' L'' hL' hL'')

/-- If one framing of `c` and one framing of `c'` have the same value under an unframed linear map,
then `c` and `c'` are skein equivalent. -/
theorem IsUnframed.skeinEq_of_eq (hT : IsUnframed T) {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} {L₀ L₀' : FramedLink I M} (h₀ : IsFraming I L₀ c)
    (h₀' : IsFraming I L₀' c') (h : T (.mk o R (-1) L₀) = T (.mk o R (-1) L₀')) : SkeinEq T c c' :=
  fun _ _ hL hL' => (hT hL h₀).trans (h.trans (hT h₀' hL'))

/-- **Isotopic cores are skein equivalent.**  The two ends of a smooth family of core systems of
a three-manifold are skein equivalent. -/
theorem IsUnframed.skeinEq_of_isCoreFamily [T2Space M] (hT : IsUnframed T)
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) :
    SkeinEq T (C 0) (C 1) := by
  obtain ⟨L, b, hb, hL, hbc⟩ := exists_isFraming hE (hC.2 0 (Set.left_mem_Icc.2 zero_le_one))
  obtain ⟨b', L', hb', hL', hbc', hiso, -⟩ := (coresCarried_of_isCoreFamily hC).1 b L hb hL hbc
  exact hT.skeinEq_of_eq ⟨b, hb, hL, hbc⟩ ⟨b', hb', hL', hbc'⟩
    (congrArg T (SkeinModule.mk_eq_of_isotopic o R (-1) hiso))

/-- **Core systems with the same core points are skein equivalent.**  The numbering, the
directions and the parametrisations of the curves of a core system do not matter. -/
theorem IsUnframed.skeinEq_of_iUnion_range_eq [T2Space M] (hT : IsUnframed T)
    (hE : Module.finrank ℝ E = 3) {n n' : ℕ} {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M}
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (h : (⋃ i, Set.range (c i)) = ⋃ j, Set.range (c' j)) : SkeinEq T c c' := by
  obtain ⟨L, b, hb, hL, hbc⟩ := exists_isFraming hE hc
  -- the framed link `L` itself is a framing of `c'`, after a change of parameters
  obtain ⟨τ, θ, hθ, hθ', hcomp, hsub⟩ := hc.exists_reparam hc' h
  have hcP : ∀ i (k : ℤ) s, c i (s + k) = c i s := fun i k s => by
    have hP : Function.Periodic (c i) 1 := hc.2.1 i
    simpa using (hP.int_mul k) s
  have hper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k := fun j s =>
    (hc.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1)) (by rw [← hcomp, ← hcomp, hc'.2.1])).2
  have hinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k := by
    rintro j s s' ⟨k, hk⟩
    refine (hc'.2.2.2.1 j j s s' ?_).2
    rw [hcomp, hcomp, hk, hcP]
  have hsurj : ∀ j u, ∃ s, ∃ k : ℤ, θ j s = u + k := fun j u => by
    obtain ⟨s, hs⟩ := hsub j (Set.mem_range_self u)
    rw [hcomp] at hs
    exact ⟨s, (hc.2.2.2.1 (τ j) (τ j) u (θ j s) hs.symm).2⟩
  have hL2 : IsFraming I L c' := by
    refine ⟨fun j (p : ℝ × ℝ) => b (τ j) (θ j p.1, p.2),
      isBandFamily_reparam hb τ hθ hθ' hper hinj, ?_, fun j s => ?_⟩
    · rw [hL, bandSet_reparam hb.2.1 τ hsurj]
    · change b (τ j) (θ j s, 0) = c' j s
      rw [hbc, hcomp]
  exact hT.skeinEq_of_eq ⟨b, hb, hL, hbc⟩ hL2 rfl

end Skein.Homotopy
