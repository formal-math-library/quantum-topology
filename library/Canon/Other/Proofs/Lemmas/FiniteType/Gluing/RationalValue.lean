import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Classification
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.RationalDescent
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TwistClosure

/-!
# Glued braid values of associators are rational

A rational associator gives every braid closed by nested cups a rational series. All associators
differ by twists, which the glued value does not see, so it is rational for every one of them.

## Main results

* `Canon.FiniteType.CupTree.glue_component_braidValue_kzAssociator_mem_span`.
-/

noncomputable section

namespace Canon.FiniteType

open ChordSeries Gluing

variable {K : Type*} {N k n j : ℕ}

namespace FramedChordSpace

variable [CommRing K] [Algebra ℚ K] {m : ℕ} {p : Fin k → List (Fin m × Bool)}

theorem glue_mem_span (hp : IsGluing p) {x : FramedChordSpace K (Skeleton.strands m) j}
    (hx : x ∈ Submodule.span ℚ (Set.range (ofDiagram K))) :
    glue hp x ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  refine map_mem_span _ (fun D => ?_) hx
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  let W : ChordWord (Skeleton.circles k) (Fin j) :=
    ⟨glueWord p w.word, fun a => by rw [count_glueWord hp, w.count_eq_two]⟩
  rw [glue_ofDiagram_mk]
  exact zsmul_mem (Submodule.subset_span
    (show ChordWord.classOf K j (glueWord p w.word) ∈ Set.range (ofDiagram K) from
      ⟨_, (ChordWord.classOf_word_fin W).symm⟩)) _

end FramedChordSpace

namespace ChordSeries

variable [CommRing K] [Algebra ℚ K]

theorem isRational_one : IsRational (1 : ChordSeries K N) :=
  isRational_iff.2 fun _ => component_one_mem_span

theorem IsRational.mul {x y : ChordSeries K N} (hx : IsRational x) (hy : IsRational y) :
    IsRational (x * y) :=
  isRational_iff.2 fun _ =>
    component_mul_mem_span (fun i _ => isRational_iff.1 hx i) fun i _ => isRational_iff.1 hy i

theorem IsRational.extendStrands (ι : Fin n ↪ Fin N) {x : ChordSeries K n} (hx : IsRational x) :
    IsRational (ChordSeries.extendStrands ι x) :=
  isRational_iff.2 fun i => by
    rw [component_extendStrands]
    exact FramedChordSpace.extendStrands_mem_span ι (isRational_iff.1 hx i)

theorem IsRational.onClusters (f : Fin N → Fin (n + 1)) {x : ChordSeries K n} (hx : IsRational x) :
    IsRational (ChordSeries.onClusters f x) :=
  isRational_iff.2 fun i => by
    rw [ChordSeries.onClusters, AlgHom.comp_apply, component_pullStrands, component_extendStrands]
    exact FramedChordSpace.pullStrands_mem_span f
      (FramedChordSpace.extendStrands_mem_span _ (isRational_iff.1 hx i))

end ChordSeries

namespace CupTree

section

variable [CommRing K] [Algebra ℚ K] {Φ : ChordSeries K 3}

theorem isRational_letterValue (hΦ : IsRational Φ) (b : Bool) :
    ∀ {n : ℕ} (i : Fin (n - 1)), IsRational (letterValue Φ i b)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => by
    induction i using Fin.cases with
    | zero =>
      refine ((((hΦ.onClusters _).mul (hΦ.onClusters _)).mul ?_).mul (hΦ.onClusters _)).mul
        (hΦ.onClusters _)
      cases b
      · exact isRational_iff.2 fun i => component_expNegHalfChord_mem_span _ _ i
      · exact isRational_iff.2 fun i => component_expHalfChord_mem_span _ _ i
    | succ i => exact (isRational_letterValue hΦ b (n := m + 1) i).extendStrands _

theorem isRational_braidValue (hΦ : IsRational Φ) :
    ∀ w : List (Fin (n - 1) × Bool), IsRational (braidValue Φ w)
  | [] => isRational_one
  | _ :: w => ((isRational_braidValue hΦ w).extendStrands _).mul (isRational_letterValue hΦ _ _)

end

/-- The glued value of a braid closed by nested cups is rational for the KZ associator. -/
theorem glue_component_braidValue_kzAssociator_mem_span (w : List (Fin (n - 1) × Bool))
    {x : Fin k → Fin n}
    (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x)) (m : ℕ) :
    FramedChordSpace.glue hp (component ℂ (n + n) m (braidValue kzAssociator w)) ∈
      Submodule.span ℚ (Set.range (FramedChordSpace.ofDiagram ℂ)) := by
  have hkz : IsAssociator kzAssociator := kzAssociator_eq ▸ isDrinfeldSeries_kzSeries.isAssociator
  obtain ⟨Φ, hΦ, hrat⟩ := hkz.exists_isRational
  obtain ⟨F, hs, hd, e⟩ := hΦ.exists_twist_eq hkz
  rw [e, glue_component_braidValue_twist F hs (hd 0) hΦ.2.1 w hp m]
  exact FramedChordSpace.glue_mem_span hp (isRational_iff.1 (isRational_braidValue hrat w) m)

/-- The unframed class of the glued value is rational as well. -/
theorem ofFramed_glue_component_braidValue_kzAssociator_mem_span
    (w : List (Fin (n - 1) × Bool)) {x : Fin k → Fin n}
    (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x)) (m : ℕ) :
    ChordSpace.ofFramed ℂ (FramedChordSpace.glue hp (component ℂ (n + n) m
        (braidValue kzAssociator w))) ∈
      Submodule.span ℚ (Set.range (ChordSpace.ofDiagram ℂ)) := by
  refine (Submodule.span_le (p := (Submodule.span ℚ _).comap
    ((ChordSpace.ofFramed ℂ).restrictScalars ℚ))).2 ?_
    (glue_component_braidValue_kzAssociator_mem_span w hp m)
  rintro _ ⟨D, rfl⟩
  exact Submodule.subset_span ⟨D, rfl⟩

end CupTree

end Canon.FiniteType
