/-
Finite generation of the skein algebra of a surface: the induction on a complexity of systems of
curves.
-/
import Canon.Lemmas.Skein.FiniteGeneration.StackProduct
import Canon.Lemmas.Skein.ModuleLift
import Mathlib.RingTheory.FiniteType

/-!
# The induction behind finite generation of a skein algebra

Let `F` be an oriented surface.  Framed links of the thickened surface `F × ℝ` are followed
through their cores, and `Skein.Fibred.coreSpan` is the span, in the skein algebra of `F`, of the
classes of the framed links with given cores.  This file carries out the induction of Bullock's
proof that the skein algebra is finitely generated, for a class of core systems in general
position with respect to a cut system of the surface and a complexity, the number of points in
which their shadows meet the cut system.  Both enter only through four properties:

* every core system in the class can be replaced, without leaving any given submodule that
  contains the spans of the replacements, by core systems in the class whose shadows have no
  crossings and whose complexity is not larger (the crossings are resolved away from the cut
  system);
* the single curves of a core system in the class without crossings are in the class, with
  complexity not larger;
* the span of a single curve in the class without crossings lies in a given subalgebra `S`, or
  in the product of the spans of two core systems in the class plus the span of a third, all of
  smaller complexity (a short curve is one of finitely many; a long curve crosses some edge of
  the cut system twice in the same direction and is cut there);
* every core system can be moved into the class without making its span smaller.

Then `S` contains the classes of all framed links, and the skein algebra is finitely generated as
soon as `S` is.

## Main results

* `Skein.Fibred.coreSpan_le_toSubmodule_of_complexity`: the induction on the complexity.
* `Skein.SkeinAlgebra.eq_top_of_forall_coreSpan_le`: a subalgebra containing the spans of all
  core systems is the whole skein algebra.
* `Skein.SkeinAlgebra.finiteType_of_complexity`: finite generation of the skein algebra from the
  four properties.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein.Fibred

section Crossings

variable {M : Type*} {F : Type*}

/-- A single curve of a system of curves whose shadows have no crossings has a shadow without
crossings. -/
theorem crossingSet_single_eq_empty {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
    (h : crossingSet p c = ∅) (i : Fin n) : crossingSet p (fun _ : Fin 1 => c i) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro y ⟨a, b, s, s', hs, hs', hne⟩
  have hy : y ∈ crossingSet p c :=
    ⟨i, i, s, s', hs, hs', fun hk => hne ⟨Subsingleton.elim a b, hk.2⟩⟩
  rw [h] at hy
  exact hy

/-- If the shadows of a system of curves have no crossings, points of two different curves have
different shadows. -/
theorem ne_of_crossingSet_eq_empty {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
    (h : crossingSet p c = ∅) {i j : Fin n} (hij : i ≠ j) (s s' : ℝ) :
    p (c i s) ≠ p (c j s') := by
  intro hss
  have hy : p (c i s) ∈ crossingSet p c := ⟨i, j, s, s', rfl, hss.symm, fun hk => hij hk.1⟩
  rw [h] at hy
  exact hy

end Crossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- **The induction on the complexity.**  Let `S` be a subalgebra of the skein algebra of the
oriented surface `F`, let `Good` be a class of core systems of the thickened surface `F × ℝ` and
`l` a complexity, a natural number attached to every system of curves.  Suppose that

* `hres`: a submodule which contains the spans of all core systems in the class without
  crossings of complexity at most that of a core system `c` in the class contains the span of
  `c`;
* `hsingle`: every single curve of a core system in the class without crossings is in the class,
  with complexity not larger;
* `hstep`: the span of a single curve in the class without crossings lies in `S`, or in the
  product of the spans of two core systems in the class plus the span of a third one, all three
  of smaller complexity.

Then `S` contains the span of every core system in the class. -/
theorem coreSpan_le_toSubmodule_of_complexity [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (S : Subalgebra R (SkeinModule (thickenedOrientation o) R A))
    (Good : ∀ n : ℕ, (Fin n → ℝ → F × ℝ) → Prop) (l : ∀ n : ℕ, (Fin n → ℝ → F × ℝ) → ℕ)
    (hcore : ∀ n c, Good n c → IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c)
    (hres : ∀ n c, Good n c →
      ∀ T : Submodule R (SkeinModule (thickenedOrientation o) R A),
        (∀ n' c', Good n' c' → crossingSet Prod.fst c' = ∅ → l n' c' ≤ l n c →
          coreSpan (thickenedOrientation o) R A c' ≤ T) →
        coreSpan (thickenedOrientation o) R A c ≤ T)
    (hsingle : ∀ n c, Good n c → crossingSet Prod.fst c = ∅ → ∀ i,
      Good 1 (fun _ => c i) ∧ l 1 (fun _ => c i) ≤ l n c)
    (hstep : ∀ K : Fin 1 → ℝ → F × ℝ, Good 1 K → crossingSet Prod.fst K = ∅ →
      coreSpan (thickenedOrientation o) R A K ≤ Subalgebra.toSubmodule S ∨
        ∃ (n₁ : ℕ) (K₁ : Fin n₁ → ℝ → F × ℝ) (n₂ : ℕ) (K₂ : Fin n₂ → ℝ → F × ℝ) (n₃ : ℕ)
          (K₃ : Fin n₃ → ℝ → F × ℝ), Good n₁ K₁ ∧ Good n₂ K₂ ∧ Good n₃ K₃ ∧
          l n₁ K₁ < l 1 K ∧ l n₂ K₂ < l 1 K ∧ l n₃ K₃ < l 1 K ∧
          coreSpan (thickenedOrientation o) R A K ≤
            coreSpan (thickenedOrientation o) R A K₁ * coreSpan (thickenedOrientation o) R A K₂ ⊔
              coreSpan (thickenedOrientation o) R A K₃)
    {n : ℕ} {c : Fin n → ℝ → F × ℝ} (hc : Good n c) :
    coreSpan (thickenedOrientation o) R A c ≤ Subalgebra.toSubmodule S := by
  -- induction on the complexity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, l n c = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing n c with
  | _ N ih =>
    refine hres n c hc _ fun n' c' hc' hcross hle => ?_
    -- a system without crossings: one curve at a time
    refine coreSpan_le_toSubmodule_of_forall_single hE o R A S (hcore n' c' hc')
      (fun i j s s' hij => ne_of_crossingSet_eq_empty hcross hij s s') fun i => ?_
    obtain ⟨hgood, hli⟩ := hsingle n' c' hc' hcross i
    rcases hstep _ hgood (crossingSet_single_eq_empty hcross i) with h | h
    · exact h
    · obtain ⟨n₁, K₁, n₂, K₂, n₃, K₃, hK₁, hK₂, hK₃, hl₁, hl₂, hl₃, hle'⟩ := h
      have hlt : l 1 (fun _ => c' i) ≤ N := hN ▸ hli.trans hle
      have h₁ := ih _ (hl₁.trans_le hlt) hK₁ rfl
      have h₂ := ih _ (hl₂.trans_le hlt) hK₂ rfl
      have h₃ := ih _ (hl₃.trans_le hlt) hK₃ rfl
      refine hle'.trans (sup_le (Submodule.mul_le.2 fun x hx y hy => ?_) h₃)
      exact S.mul_mem (h₁ hx) (h₂ hy)

end Skein.Fibred

namespace Skein.SkeinAlgebra

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- A subalgebra of the skein algebra of a surface which contains the classes of the framed links
with cores `c`, for every core system `c` of the thickened surface, is the whole skein algebra:
every framed link has cores. -/
theorem eq_top_of_forall_coreSpan_le [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R] (A : Rˣ) (S : Subalgebra R (SkeinAlgebra o R A))
    (hS : ∀ (n : ℕ) (c : Fin n → ℝ → F × ℝ), IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c →
      coreSpan (thickenedOrientation o) R A c ≤ Subalgebra.toSubmodule S) :
    S = ⊤ := by
  refine Subalgebra.toSubmodule_injective ?_
  rw [Algebra.top_toSubmodule, eq_top_iff, ← SkeinModule.span_range_mk]
  refine Submodule.span_le.2 ?_
  rintro x ⟨L, rfl⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact hS n _ (isCoreSystem_of_isBandFamily hb)
    (mk_mem_coreSpan (thickenedOrientation o) R A hb hL)

/-- **Finite generation of a skein algebra from a complexity of core systems.**  Let `S` be a
finitely generated subalgebra of the skein algebra of the oriented surface `F`, let `Good` be a
class of core systems of the thickened surface `F × ℝ` and `l` a complexity, a natural number
attached to every system of curves.  Suppose that

* `hmove`: for every core system there is a core system in the class whose span contains the
  span of the first;
* `hres`: a submodule which contains the spans of all core systems in the class without
  crossings of complexity at most that of a core system `c` in the class contains the span of
  `c`;
* `hsingle`: every single curve of a core system in the class without crossings is in the class,
  with complexity not larger;
* `hstep`: the span of a single curve in the class without crossings lies in `S`, or in the
  product of the spans of two core systems in the class plus the span of a third one, all three
  of smaller complexity.

Then `S` is the whole skein algebra, which is therefore finitely generated. -/
theorem finiteType_of_complexity [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (S : Subalgebra R (SkeinAlgebra o R A)) (hS : S.FG)
    (Good : ∀ n : ℕ, (Fin n → ℝ → F × ℝ) → Prop) (l : ∀ n : ℕ, (Fin n → ℝ → F × ℝ) → ℕ)
    (hcore : ∀ n c, Good n c → IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c)
    (hmove : ∀ (n : ℕ) (c : Fin n → ℝ → F × ℝ), IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c →
      ∃ (n' : ℕ) (c' : Fin n' → ℝ → F × ℝ), Good n' c' ∧
        coreSpan (thickenedOrientation o) R A c ≤ coreSpan (thickenedOrientation o) R A c')
    (hres : ∀ n c, Good n c →
      ∀ T : Submodule R (SkeinModule (thickenedOrientation o) R A),
        (∀ n' c', Good n' c' → crossingSet Prod.fst c' = ∅ → l n' c' ≤ l n c →
          coreSpan (thickenedOrientation o) R A c' ≤ T) →
        coreSpan (thickenedOrientation o) R A c ≤ T)
    (hsingle : ∀ n c, Good n c → crossingSet Prod.fst c = ∅ → ∀ i,
      Good 1 (fun _ => c i) ∧ l 1 (fun _ => c i) ≤ l n c)
    (hstep : ∀ K : Fin 1 → ℝ → F × ℝ, Good 1 K → crossingSet Prod.fst K = ∅ →
      coreSpan (thickenedOrientation o) R A K ≤ Subalgebra.toSubmodule S ∨
        ∃ (n₁ : ℕ) (K₁ : Fin n₁ → ℝ → F × ℝ) (n₂ : ℕ) (K₂ : Fin n₂ → ℝ → F × ℝ) (n₃ : ℕ)
          (K₃ : Fin n₃ → ℝ → F × ℝ), Good n₁ K₁ ∧ Good n₂ K₂ ∧ Good n₃ K₃ ∧
          l n₁ K₁ < l 1 K ∧ l n₂ K₂ < l 1 K ∧ l n₃ K₃ < l 1 K ∧
          coreSpan (thickenedOrientation o) R A K ≤
            coreSpan (thickenedOrientation o) R A K₁ * coreSpan (thickenedOrientation o) R A K₂ ⊔
              coreSpan (thickenedOrientation o) R A K₃) :
    Algebra.FiniteType R (SkeinAlgebra o R A) := by
  have htop : S = ⊤ := eq_top_of_forall_coreSpan_le o R A S fun n c hc => by
    obtain ⟨n', c', hc', hle⟩ := hmove n c hc
    exact hle.trans
      (coreSpan_le_toSubmodule_of_complexity hE o R A S Good l hcore hres hsingle hstep hc')
  exact ⟨htop ▸ hS⟩

end Skein.SkeinAlgebra
