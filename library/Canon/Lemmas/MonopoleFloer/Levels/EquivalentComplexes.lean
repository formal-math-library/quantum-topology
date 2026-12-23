/-
Complexes with levels that are equivalent in low degrees are close there.
-/
import Canon.Lemmas.MonopoleFloer.Complex.HomotopyInverse
import Canon.Lemmas.MonopoleFloer.Levels.Chains

/-!
# Complexes that are equivalent in low degrees

Graded complexes become complexes with levels once levels are chosen.  If two of them are equivalent
in low degrees, and their levels are bounded, then they are close there.

## Main definition

* `MonopoleFloer.IsGradedComplex.levelComplex`: a graded complex with levels.

## Main results

* `MonopoleFloer.LevelComplex.isClose_of_isEquivalenceBelow`: **equivalent complexes are close**.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R : Type*} [CommRing R]

/-- A graded complex with levels. -/
@[simps]
def IsGradedComplex.levelComplex {G : Type} {deg : G → ℤ} {δ V : Module.End R (G →₀ R)}
    (h : IsGradedComplex deg δ V) (level : G → ℤ → ℝ) : LevelComplex 0 R where
  Generator := G
  degree := deg
  level := level
  differential := δ
  action := V
  differential_mem := h.hasDegree_differential
  action_mem := h.hasDegree_action
  differential_differential := h.differential_apply_differential
  action_differential := LinearMap.congr_fun h.commute.eq

namespace LevelComplex

/-- The degrees of the generators, if they are integers. -/
abbrev intDegree (K : LevelComplex 0 R) (x : K.Generator) : ℤ := K.degree x

variable {K K' : LevelComplex 0 R} {S : Set ℤ} {N : ℤ} {B : ℝ}
  {f : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)}

/-- Maps between chains with bounded levels. -/
private theorem mem_chainsBelow_of_forall {k l : ℤ} (hB : ∀ x, K.degree x = k → |K.level x k| ≤ B)
    (hB' : ∀ x, K'.degree x = l → |K'.level x l| ≤ B) {η a : ℝ} (hη : 2 * B ≤ η)
    (hf : ∀ x ∈ K.chains k, f x ∈ K'.chains l) {x} (hx : x ∈ K.chainsBelow k a) :
    f x ∈ K'.chainsBelow l (a + η) := by
  suffices K.chainsBelow k a ≤ (K'.chainsBelow l (a + η)).comap f from this hx
  rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨y, ⟨hy, hya⟩, rfl⟩ z hz
  have h1 := hf _ (single_mem_supported R (1 : R) hy) hz
  exact ⟨h1, by linarith [(abs_le.1 (hB y hy)).1, (abs_le.1 (hB' z h1)).2]⟩

/-- Chains of low degree. -/
private theorem mem_supported_lt {k : ℤ} (hk : k < N) {x : K.Generator →₀ R} (hx : x ∈ K.chains k) :
    x ∈ supported R R {x | K.intDegree x < N} :=
  supported_mono (fun a (ha : K.intDegree a = k) => show K.intDegree a < N from ha ▸ hk) hx

/-- An equivalence in low degrees is a chain map there. -/
private theorem isChainMap_of_isEquivalenceBelow (hf : IsEquivalenceBelow N K.intDegree
      K.differential K.action K'.intDegree K'.differential K'.action f) (hS : ∀ k ∈ S, k < N)
    (hB : ∀ k ∈ S, ∀ x, K.degree x = k → |K.level x k| ≤ B)
    (hB' : ∀ k ∈ S, ∀ x, K'.degree x = k → |K'.level x k| ≤ B) (c : ℝ) :
    IsChainMap K K' S c (2 * B) f where
  mem_chains hk x hx := hf.hasDegree.apply_mem_eq (add_zero _) hx
  map_differential {k} hk _ x hx := hf.map_differential x (supported_mono
    (fun a (ha : K.intDegree a < N) => ha.le) (mem_supported_lt (hS k hk) hx))
  map_action {k} hk hk' hk'' x hx := by
    obtain ⟨y, hy⟩ := hf.map_action x (mem_supported_lt (hS k hk) hx.2) hx.1
    have h1 : f (K.action x) - K'.action (f x) ∈ K'.chains (k - 2) :=
      sub_mem (hf.hasDegree.apply_mem_eq (add_zero _) (action_mem_chains hx.2))
        (action_mem_chains (hf.hasDegree.apply_mem_eq (add_zero _) hx.2))
    obtain ⟨z, hz, h2⟩ := exists_mem_chains_of_mem_range h1 ⟨y, hy⟩
    exact ⟨z, by rwa [show k - 2 + 1 = k - 1 by ring] at hz, h2.symm⟩
  mem_chainsBelow hk a _ x hx := mem_chainsBelow_of_forall (hB _ hk) (hB' _ hk) le_rfl
    (fun x hx => hf.hasDegree.apply_mem_eq (add_zero _) hx) hx

/-- The homotopies of an equivalence in low degrees. -/
private theorem isHomotopy_of_forall {T s : Module.End R (K.Generator →₀ R)} (hB0 : 0 ≤ B)
    (hs : HasDegree K.intDegree K.intDegree 1 s) (hS : ∀ k ∈ S, k < N)
    (hB : ∀ k ∈ S, ∀ x, K.degree x = k → |K.level x k| ≤ B)
    (H : ∀ x ∈ supported R R {x | K.intDegree x < N},
      T x - x = K.differential (s x) + s (K.differential x)) (c : ℝ) :
    IsHomotopy K S c (2 * (2 * B)) T s where
  mem_chains _ _ _ hx := hs.apply_mem_eq rfl hx
  sub_eq {k} hk _ _ x hx := H x (mem_supported_lt (hS k hk) hx)
  mem_chainsBelow hk hk' _ _ _ hx := mem_chainsBelow_of_forall (hB _ hk) (hB _ hk') (by linarith)
    (fun _ hx => hs.apply_mem_eq rfl hx) hx

/-- **Equivalent complexes** with bounded levels are close. -/
theorem isClose_of_isEquivalenceBelow (h : IsGradedComplex K.intDegree K.differential K.action)
    (h' : IsGradedComplex K'.intDegree K'.differential K'.action) (hf : IsEquivalenceBelow N
      K.intDegree K.differential K.action K'.intDegree K'.differential K'.action f)
    (hS : ∀ k ∈ S, k < N - 1) (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ S, ∀ x, K.degree x = k → |K.level x k| ≤ B)
    (hB' : ∀ k ∈ S, ∀ x, K'.degree x = k → |K'.level x k| ≤ B) (c : ℝ) :
    IsClose S c (2 * B) K K' := by
  obtain ⟨g, s, s', hg, hs, hs', H, H'⟩ := hf.exists_inverse h h'
  exact ⟨f, g, s, s', isChainMap_of_isEquivalenceBelow hf (fun k hk => by linarith [hS k hk])
    hB hB' c, isChainMap_of_isEquivalenceBelow hg hS hB' hB c,
    isHomotopy_of_forall hB0 hs hS hB H c, isHomotopy_of_forall hB0 hs' hS hB' H' c⟩

end LevelComplex

end MonopoleFloer
