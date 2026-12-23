/-
The components of the regular levels of the height.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Euler
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.MiddleConnected

/-!
# The part of a regular level met by a set

A level between the saddles is connected, a level below them is a torus and one above them two
tori. So the components that meet a given set of a regular level make up a part of Euler
characteristic at least `-2`, and less than zero only between the saddles.

## Main results

* `Manifold3.SeifertBlocks.IsSweep.isConnected_middle`
* `Manifold3.SeifertBlocks.IsSweep.euler_level_middle`
* `Manifold3.SeifertBlocks.IsSweep.exists_level_part`
-/

open Set Function Filter Topology AlgebraicTopology Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The part met by a set of a level that is made of round tori. -/
theorem exists_part_round_tori {h : M → ℝ} {t r : ℝ} (hr : 0 < r) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    {S : Set (Fin 3)}
    (hΦ : ∀ x, h (Φ x) = t ↔ ∃ i ∈ S, ∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (s, w) = x)
    (A : Set {y : M // h y = t}) :
    ∃ K : Set {y : M // h y = t}, IsClopen K ∧ A ⊆ K ∧
      (∀ x ∈ K, ∃ y ∈ connectedComponent x, y ∈ A) ∧
      ∃ N, IsHomologyFinite ↥K N ∧ eulerCharacteristic ↥K = 0 := by
  classical
  let G : Fin 3 → Circle × Circle → M := fun i p => B.openTorus i ((r : ℂ) * (p.1 : ℂ), p.2)
  have hG : ∀ i, Continuous (G i) := fun i => (B.isOpenEmbedding_openTorus i).continuous.comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hmem : ∀ i x, (∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (s, w) = x) ↔ x ∈ range (G i) := by
    intro i x
    constructor
    · rintro ⟨s, w, hw, rfl⟩
      refine ⟨(Jordan.dir w, Circle.exp s), ?_⟩
      show B.openTorus i ((r : ℂ) * (Jordan.dir w : ℂ), Circle.exp s) = _
      rw [← hw, Jordan.norm_mul_dir (norm_pos_iff.1 (hw ▸ hr)), B.openTorus_exp]
    · rintro ⟨⟨c, u⟩, rfl⟩
      refine ⟨arg (u : ℂ), (r : ℂ) * (c : ℂ), by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le], ?_⟩
      rw [← B.openTorus_exp, Circle.exp_arg]
  set g : {y : M // h y = t} → M := fun y => Φ.symm y
  have hg : Continuous g := Φ.symm.continuous.comp continuous_subtype_val
  let T : Fin 3 → Set {y : M // h y = t} := fun i => g ⁻¹' range (G i)
  have hTc : ∀ i, IsClosed (T i) := fun i => (isCompact_range (hG i)).isClosed.preimage hg
  have hTp : ∀ i ∈ S, IsPreconnected (T i) := fun i hi => by
    have hlev : ∀ p, h (Φ (G i p)) = t := fun p =>
      (hΦ _).2 ⟨i, hi, (hmem i _).2 (mem_range_self p)⟩
    have : T i = range fun p => (⟨Φ (G i p), hlev p⟩ : {y : M // h y = t}) := by
      ext y
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p, Subtype.ext (by simp [hp, g])⟩
      · rintro ⟨p, rfl⟩
        exact ⟨p, by simp [g]⟩
    rw [this]
    exact isPreconnected_range ((Φ.continuous.comp (hG i)).subtype_mk _)
  have hcov : ∀ y, ∃ i ∈ S, y ∈ T i := fun y => by
    obtain ⟨i, hi, hx⟩ := (hΦ (Φ.symm y)).1 (by simpa using y.2)
    exact ⟨i, hi, (hmem i _).1 hx⟩
  have huniq : ∀ i j y, y ∈ T i → y ∈ T j → i = j := fun i j y hi hj => by
    obtain ⟨s, w, -, h1⟩ := (hmem i (g y)).2 hi
    obtain ⟨s', w', -, h2⟩ := (hmem j (g y)).2 hj
    exact ((B.torus_eq_iff _ _ _ _ _ _).1 (h1.trans h2.symm)).1
  set S' : Set (Fin 3) := {i | i ∈ S ∧ (T i ∩ A).Nonempty}
  set K : Set {y : M // h y = t} := ⋃ i ∈ S', T i
  have hKc : IsClosed K := (toFinite S').isClosed_biUnion fun i _ => hTc i
  have hKo : IsOpen K := by
    rw [← isClosed_compl_iff, show Kᶜ = ⋃ i ∈ S \ S', T i by
      ext y
      simp only [K, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      refine ⟨fun hy => ?_, fun ⟨i, hi, hy⟩ j hj hyj => hi.2 (huniq i j y hy hyj ▸ hj)⟩
      obtain ⟨i, hi, hiy⟩ := hcov y
      exact ⟨i, ⟨hi, fun hi' => hy i hi' hiy⟩, hiy⟩]
    exact (toFinite (S \ S')).isClosed_biUnion fun i _ => hTc i
  refine ⟨K, ⟨hKc, hKo⟩, fun y hy => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi, hiy⟩ := hcov y
    exact mem_biUnion (show i ∈ S' from ⟨hi, y, hiy, hy⟩) hiy
  · obtain ⟨i, ⟨hi, y, hyT, hyA⟩, hxT⟩ := mem_iUnion₂.1 hx
    exact ⟨y, (hTp i hi).subset_connectedComponent hxT hyT, hyA⟩
  set L : Set M := {x | ∃ i ∈ S', ∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (s, w) = x}
  obtain ⟨N, hN, hN0⟩ := B.euler_round_tori S' hr (L := L) fun x => Iff.rfl
  have hL : ∀ x ∈ L, h (Φ x) = t := fun x ⟨i, hi, hx⟩ => (hΦ x).2 ⟨i, hi.1, hx⟩
  have hLK : ∀ y, y ∈ K ↔ g y ∈ L := fun y => by
    simp only [K, T, L, mem_iUnion, exists_prop, mem_preimage, mem_ofPred_eq, hmem]
  let e : L ≃ₜ ↥K :=
    { toFun := fun x => ⟨⟨Φ x, hL x x.2⟩, (hLK _).2 (by simp [g])⟩
      invFun := fun y => ⟨g y, (hLK _).1 y.2⟩
      left_inv := fun x => Subtype.ext (by simp [g])
      right_inv := fun y => Subtype.ext (Subtype.ext (by simp [g]))
      continuous_toFun := ((Φ.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := (hg.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨N, hN.of_homeomorph e, by rw [← eulerCharacteristic_eq_of_homeomorph e, hN0]⟩

namespace IsSweep

variable [CompactSpace M] {B} {ε t : ℝ} (hB : B.IsSweep ε) (h8 : ε ≤ 1 / 8)
  (hg : IsSaddleProfile (Sweep.profile ε))
  (ht : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε))
include hB h8 hg ht

/-- A middle level is homeomorphic to the saddle surface. -/
theorem nonempty_homeomorph_middle :
    Nonempty (saddleSurface (Sweep.profile ε) ≃ₜ {x : M | B.height ε x = t}) := by
  obtain ⟨e, -⟩ := B.exists_homeomorph_middle hB.pos.le h8 hg
  obtain ⟨Φ, -, hΦ, -⟩ := hB.exists_middle_eq ht
  exact ⟨e.trans (Φ.toHomeomorph.subtype fun x => (hΦ x).2.symm)⟩

/-- A middle level is connected. -/
theorem isConnected_middle : IsConnected {x : M | B.height ε x = t} := by
  obtain ⟨e⟩ := hB.nonempty_homeomorph_middle h8 hg ht
  have := Subtype.connectedSpace (s := saddleSurface (Sweep.profile ε))
    ⟨⟨_, hg.sheet_mem (Or.inl rfl) (q := (0, 0)) (by simp)⟩, hg.isPreconnected_saddleSurface⟩
  exact isConnected_iff_connectedSpace.2 (e.surjective.connectedSpace e.continuous)

/-- A middle level has Euler characteristic `-2`. -/
theorem euler_level_middle :
    ∃ N, IsHomologyFinite {x : M // B.height ε x = t} N ∧
      eulerCharacteristic {x : M // B.height ε x = t} = -2 := by
  obtain ⟨e⟩ := hB.nonempty_homeomorph_middle h8 hg ht
  obtain ⟨N, hN, hχ⟩ := hg.euler_saddleSurface
  exact ⟨N, hN.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm.trans hχ⟩

end IsSweep

/-- **The part of a regular level met by a set**, for a sweep-out with a saddle profile. -/
theorem IsSweep.exists_level_part [CompactSpace M] {B : SeifertBlocks o α β a b} {ε : ℝ}
    (hB : B.IsSweep ε) (h8 : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) {t : ℝ}
    (ht : t ∈ Ioo (-6 : ℝ) 6) (hl : t ≠ Sweep.lowSaddle ε) (hh : t ≠ Sweep.highSaddle ε)
    {A : Set {y : M // B.height ε y = t}} (hA : A.Nonempty) :
    ∃ K : Set {y : M // B.height ε y = t}, IsClopen K ∧ A ⊆ K ∧
      (∀ x ∈ K, ∃ y ∈ connectedComponent x, y ∈ A) ∧
      ∃ N, IsHomologyFinite ↥K N ∧ -2 ≤ eulerCharacteristic ↥K ∧
        (eulerCharacteristic ↥K < 0 →
          t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε)) := by
  have outer : ∀ {r : ℝ}, 0 < r → ∀ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (S : Set (Fin 3)),
      (∀ x, B.height ε (Φ x) = t ↔ ∃ i ∈ S, ∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (s, w) = x) →
      ∃ K : Set {y : M // B.height ε y = t}, IsClopen K ∧ A ⊆ K ∧
        (∀ x ∈ K, ∃ y ∈ connectedComponent x, y ∈ A) ∧
        ∃ N, IsHomologyFinite ↥K N ∧ -2 ≤ eulerCharacteristic ↥K ∧
          (eulerCharacteristic ↥K < 0 →
            t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε)) := fun hr Φ S hΦ => by
    obtain ⟨K, hK, hAK, hmeet, N, hN, h0⟩ := B.exists_part_round_tori hr Φ hΦ A
    exact ⟨K, hK, hAK, hmeet, N, hN, by omega, fun hn => absurd h0 hn.ne⟩
  rcases lt_or_gt_of_ne hl with h | h
  · obtain ⟨r, hr, -, Φ, -, hΦ⟩ := hB.exists_sublevel_eq ⟨ht.1, h⟩
    exact outer hr Φ {0} fun x => (hΦ x).2.trans (by simp)
  rcases lt_or_gt_of_ne hh with h' | h'
  · -- between the saddles the level is connected
    have : PreconnectedSpace {y : M // B.height ε y = t} :=
      Subtype.preconnectedSpace (hB.isConnected_middle h8 hg ⟨h, h'⟩).isPreconnected
    obtain ⟨N, hN, h2⟩ := hB.euler_level_middle h8 hg ⟨h, h'⟩
    refine ⟨univ, isClopen_univ, subset_univ _, fun x _ => ?_, N,
      hN.of_homeomorph (Homeomorph.Set.univ _).symm, ?_, fun _ => ⟨h, h'⟩⟩
    · obtain ⟨y, hy⟩ := hA
      exact ⟨y, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hy⟩
    · rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _), h2]
  · obtain ⟨r, hr, -, Φ, -, hΦ⟩ := hB.exists_superlevel_eq ⟨h', ht.2⟩
    exact outer hr Φ {1, 2} fun x => (hΦ x).2

end Manifold3.SeifertBlocks

end
