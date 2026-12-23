import Canon.Other.Proofs.Lemmas.FiniteType.Associator.InverseHexagon
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.TwistInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ClusterSlide

/-!
# Calculus of series on clusters of strands

Series placed on clusters compose with pull-backs and added strands, and two of them commute when
all clusters of one lie inside one cluster of the other.
-/

noncomputable section

namespace Canon.FiniteType.ChordSeries

open FramedChordSpace (clusterList)

variable {R : Type*} [CommRing R] {N M k l n : ℕ}

theorem component_onClusters (f : Fin N → Fin (k + 1)) (x : ChordSeries R k) (n : ℕ) :
    component R N n (onClusters f x) =
      FramedChordSpace.substStrands (clusterList f) (component R k n x) := by
  rw [onClusters, AlgHom.comp_apply, component_pullStrands, component_extendStrands,
    FramedChordSpace.pullStrands_extendStrands_castSucc]

/-- A pull-back placed on clusters is the placing on the joined clusters. -/
theorem onClusters_pullStrands (f : Fin N → Fin (k + 1)) (g : Fin k → Fin l)
    (φ : Fin (k + 1) → Fin (l + 1)) (h : ∀ a, φ a.castSucc = (g a).castSucc)
    (h' : φ (Fin.last k) = Fin.last l) (x : ChordSeries R l) :
    onClusters f (pullStrands g x) = onClusters (φ ∘ f) x := by
  refine ext fun n => ?_
  rw [component_onClusters, component_pullStrands, component_onClusters,
    FramedChordSpace.pullStrands_eq_subst, FramedChordSpace.substStrands_comp]
  refine congrArg (fun σ => FramedChordSpace.substStrands σ _) (funext fun s => ?_)
  simp only [clusterList, Function.comp_apply]
  rcases Fin.eq_castSucc_or_eq_last (f s) with ⟨b, hb⟩ | hb
  · have e : ∀ {j : ℕ} (c : Fin j),
        ((List.finRange j).filter fun t => decide (Fin.castSuccEmb t = c.castSucc)) = [c] :=
      fun c => filter_finRange_eq_singleton fun t => (Fin.castSucc_injective _).eq_iff
    simp only [hb, h, e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · simp [hb, h', Fin.castSucc_ne_last]

/-- Added bare strands placed on clusters are left out of the clusters. -/
theorem onClusters_extendStrands (f : Fin N → Fin (k + 1)) (ι : Fin l ↪ Fin k)
    (φ : Fin (k + 1) → Fin (l + 1)) (h : ∀ a, φ (ι a).castSucc = a.castSucc)
    (h' : ∀ a, a ∉ Set.range ι → φ a.castSucc = Fin.last l) (h'' : φ (Fin.last k) = Fin.last l)
    (x : ChordSeries R l) :
    onClusters f (extendStrands ι x) = onClusters (φ ∘ f) x := by
  refine ext fun n => ?_
  rw [component_onClusters, component_extendStrands, component_onClusters,
    FramedChordSpace.extendStrands_eq_filter, FramedChordSpace.substStrands_comp]
  refine congrArg (fun σ => FramedChordSpace.substStrands σ _) (funext fun s => ?_)
  simp only [clusterList, Function.comp_apply]
  rcases Fin.eq_castSucc_or_eq_last (f s) with ⟨b, hb⟩ | hb
  · have e : ∀ {j : ℕ} (c : Fin j),
        ((List.finRange j).filter fun t => decide (Fin.castSuccEmb t = c.castSucc)) = [c] :=
      fun c => filter_finRange_eq_singleton fun t => (Fin.castSucc_injective _).eq_iff
    simp only [hb, e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hι : b ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hι
      simp only [h, e]
      exact filter_finRange_eq_singleton fun t => ι.injective.eq_iff
    · simp only [h' b hι]
      rw [List.filter_eq_nil_iff.2 fun t _ => by simpa using fun ht => hι ⟨t, ht⟩,
        List.filter_eq_nil_iff.2 fun t _ => by simp [Fin.castSucc_ne_last]]
  · simp [hb, h'', Fin.castSucc_ne_last]

/-- Bare strands added to a series on clusters belong to no cluster. -/
theorem extendStrands_onClusters (κ : Fin N ↪ Fin M) (f : Fin N → Fin (k + 1))
    (f' : Fin M → Fin (k + 1)) (h : ∀ s, f' (κ s) = f s)
    (h' : ∀ s, s ∉ Set.range κ → f' s = Fin.last k) (x : ChordSeries R k) :
    extendStrands κ (onClusters f x) = onClusters f' x := by
  refine ext fun n => ?_
  rw [component_extendStrands, component_onClusters, component_onClusters,
    FramedChordSpace.extendStrands_eq_filter, FramedChordSpace.substStrands_comp]
  refine congrArg (fun σ => FramedChordSpace.substStrands σ _) (funext fun s => ?_)
  by_cases hs : s ∈ Set.range κ
  · obtain ⟨t, rfl⟩ := hs
    rw [filter_finRange_eq_singleton fun u => κ.injective.eq_iff]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, clusterList]
    exact List.filter_congr fun a _ => decide_eq_decide.2 (by rw [h])
  · rw [List.filter_eq_nil_iff.2 fun t _ => by simpa using fun ht => hs ⟨t, ht⟩]
    simp [clusterList, h' s hs, Fin.castSucc_ne_last]

/-- Permuting the strands permutes the clusters. -/
theorem permuteStrands_onClusters (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin (k + 1))
    (x : ChordSeries R k) :
    permuteStrands σ (onClusters f x) = onClusters (f ∘ σ.symm) x :=
  extendStrands_onClusters _ f _ (fun s => by simp)
    (fun s hs => absurd ⟨σ.symm s, σ.apply_symm_apply s⟩ hs) x

/-- Series on clusters commute if all clusters of one lie inside one cluster, or no cluster, of
the other. -/
theorem commute_onClusters (g : Fin N → Fin (l + 1)) (f : Fin N → Fin (k + 1)) (a : Fin (k + 1))
    (h : ∀ s, g s ≠ Fin.last l → f s = a) (y : ChordSeries R l) (x : ChordSeries R k) :
    Commute (onClusters g y) (onClusters f x) := by
  let S : Finset (Fin N) := Finset.univ.filter fun s => g s ≠ Fin.last l
  let ι : Fin S.card ↪ Fin N := (S.orderEmbOfFin rfl).toEmbedding
  have hι : ∀ t, g (ι t) ≠ Fin.last l := fun t =>
    (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl t)).2
  rw [← extendStrands_onClusters ι (g ∘ ι) g (fun _ => rfl) (fun s hs => by
    by_contra hg
    exact hs (by rw [show Set.range ι = ↑S from S.range_orderEmbOfFin rfl]; simp [S, hg])) y]
  exact commute_extendStrands_pullStrands f ι a (fun t => h _ (hι t)) _ _

/-- Series on clusters along which one series on the clusters commutes with another. -/
theorem onClusters_commute (f : Fin N → Fin (k + 1)) {x y : ChordSeries R k} (h : Commute x y) :
    Commute (onClusters f x) (onClusters f y) :=
  h.map _

variable [Algebra ℚ R]

/-- Placed on two single strands, half a chord is the half chord between them. -/
theorem onClusters_expHalfChord (f : Fin N → Fin 3) (i j : Fin N) (hi : f i = 0) (hj : f j = 1)
    (h : ∀ s, s ≠ i → s ≠ j → f s = 2) :
    onClusters f (expHalfChord (R := R) 0 1) = expHalfChord i j := by
  have hij : i ≠ j := fun e => by simp [e, hj] at hi
  let ι : Fin 2 ↪ Fin N := ⟨![i, j], fun a b => by
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]⟩
  rw [← extendStrands_onClusters ι ![0, 1] f (fun t => by
      fin_cases t <;> [exact hi; exact hj])
    (fun s hs => h s (fun e => hs ⟨0, e.symm⟩) (fun e => hs ⟨1, e.symm⟩))]
  refine Eq.trans (congrArg _ ?_) (extendStrands_expHalfChord ι)
  refine ext fun n => ?_
  rw [component_onClusters]
  refine Eq.trans (congrArg (fun σ => FramedChordSpace.substStrands σ _) (funext fun s => ?_))
    (FramedChordSpace.substStrands_id _)
  fin_cases s <;> rfl

end Canon.FiniteType.ChordSeries
