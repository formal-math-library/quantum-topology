/-
Diagonal sequences of solutions for fields of a Heegaard plug with thinner and thinner handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OffSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideStrip

/-!
# Diagonal sequences

For each field in a sequence of plugs with thinner and thinner handles, let a sequence of solutions
for large multiples of this field be near a holomorphic disc, more and more closely in some sense.
Members of these sequences form a sequence for the plug, which is near the disc at all times. So all
that holds for these limits holds for large multiples of fields with thin handles.

## Main definition

* `SeibergWitten.HeegaardPlug.HasDiagonals`: members of given sequences form sequences that are near
  a disc.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isStripSequence`: members of sequences of exact paths.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

section

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {D : ℝ}
  {P : PathSequence o} (hPF : ∀ i, P.field i = F.toExactField)
  (hP : ∀ᶠ i in atTop, ∀ s, LargeField.IsPathOn (P.field i).isFrame
    (fun x => (P.field i).vector (P.direction x) x) (P.field i).field 0 (P.strength i) D s Aᶜ
      (P.path i)) (hA : IsClosed A) (hAF : F.handles ⊆ A)
include hPF hP hA hAF

omit [CompactSpace M] in
/-- Exact paths for one field are steady at the points at which the field does not move. -/
theorem PathSequence.isSteadyAt_of_notMem {z : M} (hz : z ∉ A) : P.IsSteadyAt D z := by
  have h1 := hA.isOpen_compl.mem_nhds hz
  refine ⟨⟨0, ?_⟩, Aᶜ, h1, fun R => hP.mono fun i hi => hi R⟩
  filter_upwards [h1] with y hy n _
  rw [hPF, hPF]
  exact ⟨fun _ => rfl, rfl, F.dotProduct_self y fun h1 => hy (hAF h1)⟩

/-- Exact paths for one field, with moved times, are steady at the points at which the field does
not move. -/
theorem PathSequence.isSteadyAt_shift (s : ℕ → ℝ) {z : M} (hz : z ∉ A) :
    (P.shift s).IsSteadyAt D z :=
  isSteadyAt_of_notMem (P := P.shift s) hPF (eventually_isPathOn_shift hP strictMono_id s) hA hAF hz

end

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  [T2Space M] [RiemannSurface S] [CompactSpace S]

/-- Sequences `P` with `G m n P` are near the disc `u`, for the field `n`, with the accuracy `m`. If
the accuracy grows, members of such sequences, chosen in given infinite sets `B m`, form a sequence
that is near the disc at all times, without other zeros on the pages at the times `U` outside the
plug. -/
structure HasDiagonals (F : ∀ n, PlugField o ι a b c (thin n) T L) (A : ℕ → Set M) (D ε : ℝ)
    (U : Set ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (x y : SymmetricProductSpace S g × ℕ) (G : ℕ → ℕ → PathSequence o → Prop) : Prop where
  mono {m m' n : ℕ} {P : PathSequence o} (h : m ≤ m') (hP : G m' n P) : G m n P
  comp {m n : ℕ} {P : PathSequence o} (hP : G m n P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    G m n (P.comp hφ)
  isSteadyAt {m n : ℕ} {P : PathSequence o} (hP : G m n P) (s : ℕ → ℝ) {z : M} (hz : z ∉ A n) :
    (P.shift s).IsSteadyAt D z
  exists_isNearDisc (φ : ℕ → ℕ) (P : ℕ → PathSequence o) (B : ℕ → ℕ → Prop) (hφ : StrictMono φ)
    (hP : ∀ m, G m (φ m) (P m)) (hB : ∀ m, ∃ᶠ i in atTop, B m i) :
    ∃ (ψ k : ℕ → ℕ) (Q : PathSequence o), StrictMono ψ ∧ (∀ m, B (ψ m) (k m) ∧
      Q.smallSet m = (P (ψ m)).smallSet (k m) ∧ Q.form m = (P (ψ m)).form (k m)) ∧
      (∀ m, 0 < Q.strength m) ∧
      IsPlugSequence (fun m => F (φ (ψ m))) (fun m => A (φ (ψ m))) D Q ∧
      IsNearDisc Q (F 0) ε U u x y

/-- **Members of sequences** of exact paths form a sequence for the plug, whose limits have only
whole pages outside the strip. -/
theorem exists_isStripSequence (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {ε : ℝ} (hε : (F 0).IsFine ε) (D : ℝ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {P : ℕ → PathSequence o}
    (hPF : ∀ m i, (P m).field i = (F (φ m)).toExactField) (hPd : ∀ m, (P m).direction = d)
    (hP : ∀ m, ∀ᶠ i in atTop, ∀ s, LargeField.IsPathOn ((P m).field i).isFrame
      (fun x => ((P m).field i).vector ((P m).direction x) x) ((P m).field i).field 0
        ((P m).strength i) D s (A (φ m))ᶜ ((P m).path i))
    {B : ℕ → ℕ → Prop} (hB : ∀ m, ∃ᶠ i in atTop, B m i) (R : ℕ → ℝ) :
    ∃ (k : ℕ → ℕ) (Q : PathSequence o), Q.direction = d ∧ (∀ m, B m (k m) ∧
      Q.strength m = (P m).strength (k m) ∧ Q.path m = (P m).path (k m) ∧
      (Q.smallSet m = (P m).smallSet (k m) ∧ Q.form m = (P m).form (k m)) ∧ R m ≤ Q.strength m) ∧
      IsStripSequence (fun m => F (φ m)) (fun m => A (φ m)) D ε Q := by
  obtain ⟨R', hR'⟩ := exists_forall_eq_zero_or_eq_top hD hF hA.isClosed
    (fun n => (hA.handles_subset n).trans interior_subset) hA.eventually_time hd hd1 D
  have h1 (m : ℕ) := ((hB m).and_eventually (((P m).tendsto_strength.eventually
    (eventually_ge_atTop (max (max (R m) (R' (φ m))) (m + 1)))).and (hP m))).exists
  choose k hkB hk hkP using h1
  have h2 (m : ℕ) := max_le_iff.1 (hk m)
  let Q : PathSequence o :=
    { field := fun m => (P m).field (k m)
      direction := d
      strength := fun m => (P m).strength (k m)
      path := fun m => (P m).path (k m)
      form := fun m => (P m).form (k m)
      contMDiff_direction := hd
      direction_self := hd1
      tendsto_strength := tendsto_atTop_mono (fun m => (by simp : (m : ℝ) ≤ m + 1).trans (h2 m).2)
        tendsto_natCast_atTop_atTop
      isWindingForm := fun m => hPd m ▸ (P m).isWindingForm (k m) }
  refine ⟨k, Q, rfl, fun m => ⟨hkB m, rfl, rfl, ⟨?_, rfl⟩, (max_le_iff.1 (h2 m).1).1⟩, ?_, ?_, ?_,
    fun ψ hψ s x l N B E h hL ζ p hp hζ => ?_⟩
  · rw [PathSequence.smallSet, PathSequence.smallSet, hPd]
  · refine hA.isPlugSequence hF hφ (fun m => hPF m _) fun m S => ?_
    have h3 := hkP m S
    rwa [hPd] at h3
  · exact (hF.isFine_iff _).2 hε
  · exact fun m => by linarith [(h2 m).2, m.cast_nonneg (α := ℝ)]
  · exact hR' _ (hφ.comp hψ) ((Q.comp hψ).shift s) ε x l N B E rfl
      (fun n => (max_le_iff.1 (h2 (ψ n)).1).2) h ((hF.hasLimit_iff _).2 ((hF.hasLimit_iff _).1 hL))
        ζ p (by rwa [hF.page_eq] at hp) hζ

end SeibergWitten.HeegaardPlug
