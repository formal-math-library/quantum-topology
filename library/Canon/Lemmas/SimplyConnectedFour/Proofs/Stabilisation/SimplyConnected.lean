/-
Simple connectivity of a manifold obtained by a simultaneous surgery.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Stable.SumSimplyConnected
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Complement

/-!
# Simple connectivity after a simultaneous surgery

The complement of all spheres of a simultaneous surgery in a simply connected bordism is simply
connected.  Each tube is, and meets it in a path-connected set, so tubes may be put back: the
complement of any of the cores is simply connected, in particular the whole manifold.

## Main results

* `SimplyConnectedFour.isSimplyConnected_union_tubes`: putting tubes back.
* `SimplyConnectedFour.IsSurgerySystem.isSimplyConnected_compl_subfamily`: some of the cores.
* `SimplyConnectedFour.IsSurgerySystem.simplyConnectedSpace`: the whole manifold.
* `SimplyConnectedFour.IsSurgerySystem.isSimplyConnected_compl_core`: one core.
-/

open Set Function Metric
open HandleCalculus.Wall (CircleModel SphereModel)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- **Tubes may be put back**: if the complement of finitely many cores of disjoint sphere tubes is
simply connected, so is the complement of any of them. -/
theorem isSimplyConnected_union_tubes {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {G : Fin n → SphereModel → X} (hG : ∀ i, Topology.IsOpenEmbedding (G i))
    (hd : Pairwise fun i j => Disjoint (range (G i)) (range (G j)))
    (h : IsSimplyConnected (sphereCores G)ᶜ) (s : Set (Fin n)) :
    IsSimplyConnected (⋃ i ∈ s, range fun p => G i (p, (0 : R2)))ᶜ := by
  classical
  let C : Fin n → Set X := fun i => range fun p => G i (p, (0 : R2))
  have hC : ∀ i, IsClosed (C i) := fun i =>
    (isCompact_range ((hG i).continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace R2 := SimplyConnectedSpace.ofContractible _
  have : SimplyConnectedSpace SphereModel := SimplyConnectedSpace.prod
  suffices H : ∀ t : Finset (Fin n), IsSimplyConnected (⋃ i ∈ ((↑t : Set (Fin n))ᶜ), C i)ᶜ by
    simpa [C] using H (Finset.univ.filter (· ∉ s))
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [C, sphereCores] using h
  | @insert j t hj ih =>
    let A : Set X := (⋃ i ∈ ((↑t : Set (Fin n))ᶜ), C i)ᶜ
    have hA : IsOpen A := ((toFinite _).isClosed_biUnion fun i _ => hC i).isOpen_compl
    have hGj : IsSimplyConnected (range (G j)) := by
      rw [← image_univ, (hG j).isEmbedding.isSimplyConnected_image]
      exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
    have hoff : ∀ p i, G j p ∈ C i → i = j ∧ p.2 = 0 := by
      rintro p i ⟨q, hq⟩
      by_cases hij : i = j
      · subst hij
        exact ⟨rfl, (congrArg Prod.snd ((hG i).injective hq)).symm⟩
      · exact absurd (mem_range_self p) (disjoint_left.1 (hd hij) ⟨_, hq⟩)
    have hmeet : A ∩ range (G j) = G j '' ((univ : Set S2) ×ˢ ({0}ᶜ : Set R2)) := by
      ext x
      constructor
      · rintro ⟨hx, p, rfl⟩
        exact ⟨p, ⟨trivial, fun h0 => hx (mem_iUnion₂.2 ⟨j, fun hjt => hj hjt, p.1,
          congrArg (G j) (Prod.ext rfl (show p.2 = 0 from h0).symm)⟩)⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨fun hx => ?_, mem_range_self p⟩
        obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hx
        exact hp.2 (hoff p i hi).2
    have hpc : IsPathConnected (A ∩ range (G j)) := by
      rw [hmeet]
      exact (isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)).image
        (hG j).continuous
    have hu : A ∪ range (G j) = (⋃ i ∈ ((↑(insert j t) : Set (Fin n))ᶜ), C i)ᶜ := by
      ext x
      simp only [A, mem_union, mem_compl_iff, mem_iUnion, Finset.coe_insert, mem_insert_iff,
        not_exists, not_or]
      constructor
      · rintro (hx | ⟨p, rfl⟩) i hi
        · exact hx i hi.2
        · exact fun hc => hi.1 (hoff p i hc).1
      · intro hx
        by_cases hxj : x ∈ range (G j)
        · exact Or.inr hxj
        · refine Or.inl fun i hi hc => ?_
          rcases eq_or_ne i j with rfl | hij
          · obtain ⟨q, rfl⟩ := hc
            exact hxj (mem_range_self _)
          · exact hx i ⟨hij, hi⟩ hc
    rw [← hu]
    exact isSimplyConnected_union hA (hG j).isOpen_range ih hGj hpc

variable {A B : BordismB.ClosedOrientedManifold 3} {n : ℕ} {Z W : BordismB A B}
  {U : Fin n → CircleModel → Z.carrier} {G : Fin n → SphereModel → W.carrier}
  {K : Z.carrier → W.carrier}

/-- The complement of some of the spheres of a simultaneous surgery in a simply connected bordism
is simply connected. -/
theorem IsSurgerySystem.isSimplyConnected_compl_subfamily [SimplyConnectedSpace Z.carrier]
    (h : IsSurgerySystem Z W U G K) (s : Set (Fin n)) :
    IsSimplyConnected (⋃ i ∈ s, range fun p => G i (p, (0 : R2)))ᶜ :=
  isSimplyConnected_union_tubes (fun i => (h.sphereTube i).isOpenEmbedding) h.disjoint_spheres
    h.isSimplyConnected_compl_sphereCores s

/-- **A simultaneous surgery on circles in a simply connected bordism gives a simply connected
one.** -/
theorem IsSurgerySystem.simplyConnectedSpace [SimplyConnectedSpace Z.carrier]
    (h : IsSurgerySystem Z W U G K) : SimplyConnectedSpace W.carrier := by
  have h' : SimplyConnectedSpace ↥((⋃ i ∈ (∅ : Set (Fin n)),
      range fun p => G i (p, (0 : R2)))ᶜ) := h.isSimplyConnected_compl_subfamily ∅
  let e : ↥((⋃ i ∈ (∅ : Set (Fin n)), range fun p => G i (p, (0 : R2)))ᶜ) ≃ₜ W.carrier :=
    (Homeomorph.setCongr (by rw [biUnion_empty, compl_empty])).trans
      (Homeomorph.Set.univ W.carrier)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The complement of one sphere of a simultaneous surgery in a simply connected bordism is
simply connected. -/
theorem IsSurgerySystem.isSimplyConnected_compl_core [SimplyConnectedSpace Z.carrier]
    (h : IsSurgerySystem Z W U G K) (i : Fin n) :
    IsSimplyConnected (range fun p => G i (p, (0 : R2)))ᶜ := by
  simpa using h.isSimplyConnected_compl_subfamily {i}

end SimplyConnectedFour

end
