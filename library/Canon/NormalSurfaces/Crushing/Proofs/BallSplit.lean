/-
A ball split by slabs with given bands in its sphere as rims.
-/
import Canon.Lemmas.Topology.BallCuts
import Canon.NormalSurfaces.BallJoins.Proofs.Union
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.InsertSlab

/-!
# Balls split by slabs

Disjoint bands in the sphere of a ball are the rims of disjoint slabs of the ball, and the rest of
the ball consists of finitely many balls, whose spheres lie in the sphere and in the faces of the
slabs.

## Main results

* `NormalSurfaces.exists_split_of_bands`.
-/

open Set Metric Function Topology Canon

noncomputable section

namespace NormalSurfaces

/-- The circle times the interval, on which bands are given. -/
abbrev bandDomain : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1

/-- A slab reads a band at half height on its rim. -/
theorem half_mem_band {w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1)}
    (hw : ‖(w.1 : (EuclideanSpace ℝ (Fin 2)))‖ = 1) : ((w.1 : (EuclideanSpace ℝ (Fin 2))), (w.2 : ℝ)
        / 2) ∈ bandDomain :=
  ⟨mem_sphere_zero_iff_norm.2 hw, by constructor <;> linarith [w.2.2.1, w.2.2.2]⟩

/-- Disjoint bands in the unit sphere span slabs which cut the unit ball into balls. -/
theorem exists_slabs_closedBall : ∀ (m : ℕ) (θ : Fin m → (EuclideanSpace ℝ (Fin 2)) × ℝ →
    (EuclideanSpace ℝ (Fin 3))),
    (∀ i, ContinuousOn (θ i) bandDomain) → (∀ i, InjOn (θ i) bandDomain) →
    (∀ i, MapsTo (θ i) bandDomain (sphere 0 1)) →
    (∀ i j, i ≠ j → Disjoint (θ i '' bandDomain) (θ j '' bandDomain)) →
    ∃ s : Fin m → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) →
        (EuclideanSpace ℝ (Fin 3)), SlabsInBody s (closedBall 0 1) (sphere 0 1) ∧
      (∀ i (w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1)),
          ‖(w.1 : (EuclideanSpace ℝ (Fin 2)))‖ = 1 → s i w = θ i
              ((w.1 : (EuclideanSpace ℝ (Fin 2))), (w.2 : ℝ) / 2)) ∧
      ∀ z ∈ slabComplement s (closedBall 0 1),
        Nonempty (connectedComponentIn (slabComplement s (closedBall 0 1)) z ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  | 0, _, _, _, _, _ => by
    refine ⟨Fin.elim0, ⟨isTopologicalManifoldWithBoundary_closedBall, isCompact_closedBall 0 1,
      ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun z hz => ?_⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_sphere_zero_iff_norm.2 (mem_manifoldBoundary_closedBall_iff.1 hy)
      · intro hx
        exact ⟨⟨x, sphere_subset_closedBall hx⟩,
          mem_manifoldBoundary_closedBall_iff.2 (mem_sphere_zero_iff_norm.1 hx), rfl⟩
    · have hC : slabComplement (Fin.elim0 : Fin 0 → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Icc (-1 : ℝ) 1) → (EuclideanSpace ℝ (Fin 3))) (closedBall 0 1) =
          closedBall 0 1 := by simp [slabComplement]
      rw [hC] at hz ⊢
      rw [(convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected.connectedComponentIn
          hz]
      exact ⟨Homeomorph.refl _⟩
  | m + 1, θ, hc, hi, hS, hd => by
    obtain ⟨e, he, heθ, hball⟩ := exists_slabs_closedBall m (fun i => θ i.succ) (fun i => hc _)
      (fun i => hi _) (fun i => hS _) fun i j h => hd _ _ fun h' => h (Fin.succ_injective _ h')
    obtain ⟨s, hs, hsθ, hball'⟩ := he.exists_insert hball (hc 0) (hi 0) (hS 0)
      fun q hq l w hw h => disjoint_left.1 (hd 0 l.succ (Fin.succ_ne_zero l).symm)
        (mem_image_of_mem _ hq) ⟨_, half_mem_band hw, (heθ l w hw).symm.trans h.symm⟩
    refine ⟨Fin.cons s e, hs, Fin.cases (fun w hw => ?_) (fun i w hw => ?_), hball'⟩
    · simpa using hsθ w hw
    · simpa using heθ i w hw

/-- A component of the complement of slabs with no face on it has the whole sphere. -/
theorem surface_subset_component {m : ℕ} {e : Fin m → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Icc (-1 : ℝ) 1) → (EuclideanSpace ℝ (Fin 3))}
    (h : SlabsInBody e (closedBall 0 1) (sphere 0 1)) {z : (EuclideanSpace ℝ (Fin 3))}
    (ψ : connectedComponentIn (slabComplement e (closedBall 0 1)) z ≃ₜ closedBall
        (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hno : ∀ p, ¬range (slabFace e p) ⊆
      connectedComponentIn (slabComplement e (closedBall 0 1)) z) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ connectedComponentIn
        (slabComplement e (closedBall 0 1)) z := by
  set C := slabComplement e (closedBall 0 1)
  have hface : ∀ x ∈ connectedComponentIn C z, ∀ p, x ∉ range (slabFace e p) := by
    intro x hx p hp
    refine hno p ?_
    rw [connectedComponentIn_eq hx]
    refine (h.isPreconnected_range_slabFace p).subset_connectedComponentIn hp ?_
    rintro _ ⟨w, rfl⟩
    exact slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint p w
  let j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v
      =>
    ⟨ψ.symm ⟨v, sphere_subset_closedBall v.2⟩, ((h.norm_apply_eq_one_iff ψ _).1 (by
      simp [mem_sphere_zero_iff_norm.1 v.2])).resolve_right fun ⟨p, hp⟩ =>
        hface _ (ψ.symm _).2 p hp⟩
  intro y hy
  obtain ⟨v, hv⟩ := surjective_of_injective_sphere2 (j := j)
    ((continuous_subtype_val.comp (ψ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _)
    (fun a b hab => Subtype.ext (congrArg Subtype.val
      (ψ.symm.injective (Subtype.ext (congrArg Subtype.val hab :))) :)) ⟨y, hy⟩
  have h1 : (j v : (EuclideanSpace ℝ (Fin 3))) = y := congrArg Subtype.val hv
  rw [← h1]
  exact (ψ.symm _).2

/-- Only finitely many balls are left beside the slabs. -/
theorem finite_components {m : ℕ} {e : Fin m → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc
    (-1 : ℝ) 1) → (EuclideanSpace ℝ (Fin 3))}
    (h : SlabsInBody e (closedBall 0 1) (sphere 0 1))
    (hball : ∀ z ∈ slabComplement e (closedBall 0 1),
      Nonempty (connectedComponentIn (slabComplement e (closedBall 0 1)) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (connectedComponentIn (slabComplement e (closedBall 0 1)) ''
      slabComplement e (closedBall 0 1)).Finite := by
  set C := slabComplement e (closedBall 0 1)
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := (EuclideanSpace ℝ (Fin 3))) (x := 0)).2
      (zero_le_one (α := ℝ))
  refine ((finite_range fun p : Fin m × Bool => connectedComponentIn C
    (slabFace e p ⟨0, mem_closedBall_self zero_le_one⟩)).insert
      (connectedComponentIn C u)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  by_cases hp : ∃ p, range (slabFace e p) ⊆ connectedComponentIn C z
  · obtain ⟨p, hp⟩ := hp
    exact .inr ⟨p, (connectedComponentIn_eq (hp (mem_range_self _))).symm⟩
  · push Not at hp
    obtain ⟨ψ⟩ := hball z hz
    exact .inl (connectedComponentIn_eq (surface_subset_component h ψ hp hu))

/-- A chart of a ball pair reads its sphere as the unit sphere. -/
theorem apply_mem_iff_norm_eq_one {X : Type*} [TopologicalSpace X] {B R : Set X}
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hφ : IsEmbedding φ)
    (hφB : range φ = B) (hφR : φ '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = B ∩ R)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    φ y ∈ R ↔ ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  refine ⟨fun h => ?_, fun h => (hφR.subset ⟨y, h, rfl⟩).2⟩
  obtain ⟨z, hz, e⟩ := hφR.superset ⟨hφB ▸ mem_range_self _, h⟩
  obtain rfl := hφ.injective e
  exact hz

/-- Slabs and their complement are carried along by an injective chart of the ball. -/
theorem image_slabComplement {X : Type*} {B : Set X} {m : ℕ}
    {e : Fin m → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) →
      EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → X}
    (hg : InjOn g (closedBall 0 1)) (hmem : ∀ i w, e i w ∈ closedBall 0 1)
    (hgB : g '' closedBall 0 1 = B) :
    g '' slabComplement e (closedBall 0 1) = slabComplement (fun i w => g (e i w)) B := by
  simp only [slabComplement, slabInterior]
  rw [hg.image_sdiff_subset (iUnion_subset fun i => image_subset_iff.2 fun w _ => hmem i w), hgB,
    image_iUnion]
  simp only [image_image]

/-- A ball left beside slabs, read through a chart of the ball, has its sphere in the sphere and in
the faces. -/
theorem isBallPair_image_component {X : Type*} [TopologicalSpace X] {R : Set X} {m : ℕ}
    {e : Fin m → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) →
      EuclideanSpace ℝ (Fin 3)} {φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X}
    {g : EuclideanSpace ℝ (Fin 3) → X} (hφ : IsEmbedding φ)
    (hgφ : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g y = φ y)
    (hgR : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g y ∈ R ↔ ‖y‖ = 1)
    (he : SlabsInBody e (closedBall 0 1) (sphere 0 1)) {z : EuclideanSpace ℝ (Fin 3)}
    (ψ : connectedComponentIn (slabComplement e (closedBall 0 1)) z ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3))
      (g '' connectedComponentIn (slabComplement e (closedBall 0 1)) z)
      (R ∪ ⋃ p, range (slabFace (fun i w => g (e i w)) p)) := by
  set C := slabComplement e (closedBall 0 1)
  set K := connectedComponentIn C z
  have hKsub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  suffices h : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (g '' K)
      (g '' K ∩ (R ∪ ⋃ p, range (slabFace (fun i w => g (e i w)) p))) by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, fun x => (iff_of_eq (by simp [x.2])).trans (ha x)⟩
  refine isBallPair_of_isEmbedding (φ := fun y => φ ⟨ψ.symm y, hKsub (ψ.symm y).2⟩)
    (hφ.comp ((IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding).codRestrict _ _)) ?_ ?_
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (ψ.symm y).2, hgφ ⟨_, hKsub (ψ.symm y).2⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ψ ⟨y, hy⟩, by simp [hgφ ⟨y, hKsub hy⟩]⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      set q := ψ.symm y
      have hq := hKsub q.2
      refine ⟨⟨q, q.2, hgφ ⟨_, hq⟩⟩, ?_⟩
      show φ ⟨(q : (EuclideanSpace ℝ (Fin 3))), hq⟩ ∈ _
      rw [← hgφ ⟨_, hq⟩]
      rcases (he.norm_apply_eq_one_iff ψ q).1 (by simpa [q] using hy) with h | ⟨p, w, hw⟩
      · exact .inl ((hgR _ hq).2 (mem_sphere_zero_iff_norm.1 h))
      · exact .inr (mem_iUnion.2 ⟨p, w, congrArg g hw⟩)
    · rintro ⟨⟨y, hy, rfl⟩, hyT⟩
      refine ⟨ψ ⟨y, hy⟩, (he.norm_apply_eq_one_iff ψ ⟨y, hy⟩).2 ?_,
        by simp [hgφ ⟨y, hKsub hy⟩]⟩
      rcases hyT with hyR | hyT
      · exact .inl (mem_sphere_zero_iff_norm.2 ((hgR y (hKsub hy)).1 hyR))
      · obtain ⟨⟨i, b⟩, w, hw⟩ := mem_iUnion.1 hyT
        have h1 := hgφ ⟨y, hKsub hy⟩
        have h2 := hgφ ⟨_, he.range_subset i (mem_range_self (w, faceLevel b))⟩
        exact .inr ⟨(i, b), w, congrArg Subtype.val
          (hφ.injective (h2.symm.trans (hw.trans h1)))⟩

/-- **A ball split by slabs.**  Disjoint bands in the sphere of a ball, read at half height, are
the rims of disjoint slabs in the ball which meet its sphere there only; the rest of the ball is
finitely many disjoint balls, the sphere of each being its part in the sphere and in the faces. -/
theorem exists_split_of_bands {X : Type*} [TopologicalSpace X] [T2Space X] {B R : Set X}
    (hB : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) B R) {m : ℕ}
        (θ : Fin m → (EuclideanSpace ℝ (Fin 2)) × ℝ → X)
    (hc : ∀ i, ContinuousOn (θ i) bandDomain) (hi : ∀ i, InjOn (θ i) bandDomain)
    (hR : ∀ i, MapsTo (θ i) bandDomain (B ∩ R))
    (hd : ∀ i j, i ≠ j → Disjoint (θ i '' bandDomain) (θ j '' bandDomain)) :
    ∃ (s : Fin m → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) → X) (κ : Type)
        (_ : Finite κ) (Q : κ → Set X),
      (∀ i, IsEmbedding (s i)) ∧ (∀ i, range (s i) ⊆ B) ∧
      (∀ i j, i ≠ j → Disjoint (range (s i)) (range (s j))) ∧
      (∀ i w, s i w ∈ R ↔ ‖(w.1 : (EuclideanSpace ℝ (Fin 2)))‖ = 1) ∧
      (∀ i (w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1)),
          ‖(w.1 : (EuclideanSpace ℝ (Fin 2)))‖ = 1 → s i w = θ i
              ((w.1 : (EuclideanSpace ℝ (Fin 2))), (w.2 : ℝ) / 2)) ∧
      (∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (Q k) (R ∪ ⋃ p, range (slabFace s p))) ∧
      (∀ k l, k ≠ l → Disjoint (Q k) (Q l)) ∧
      ⋃ k, Q k = slabComplement s B := by
  classical
  obtain ⟨φ, hφ, hφB, hφR⟩ := exists_isEmbedding_of_isBallPair hB
  let g : (EuclideanSpace ℝ (Fin 3)) → X :=
    extend Subtype.val φ fun _ => φ ⟨0, mem_closedBall_self zero_le_one⟩
  have hgφ : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g y = φ y :=
    Subtype.val_injective.extend_apply _ _
  have hginj : InjOn g (closedBall 0 1) := fun a ha b hb h => by
    have e1 := hgφ ⟨a, ha⟩
    have e2 := hgφ ⟨b, hb⟩
    exact congrArg Subtype.val (hφ.injective (e1.symm.trans (h.trans e2)))
  have hgR : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g y ∈ R ↔ ‖y‖ = 1 := fun y hy =>
    hgφ ⟨y, hy⟩ ▸ apply_mem_iff_norm_eq_one hφ hφB hφR ⟨y, hy⟩
  -- the bands read in the unit ball
  let k : X → (EuclideanSpace ℝ (Fin 3)) := fun x => if h : x ∈ range φ then
      (hφ.toHomeomorph.symm ⟨x, h⟩ : (EuclideanSpace ℝ (Fin 3))) else 0
  have hk : ∀ y, k (φ y) = y := fun y => by
    simp only [k, dif_pos (mem_range_self y), hφ.toHomeomorph_symm_apply]
  have hkc : ContinuousOn k (range φ) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (range φ).domRestrict k = Subtype.val ∘ hφ.toHomeomorph.symm from
        funext fun x => dif_pos x.2]
    exact continuous_subtype_val.comp (Homeomorph.continuous _)
  have hmaps : ∀ i, MapsTo (θ i) bandDomain (range φ) := fun i q hq => hφB.superset (hR i hq).1
  obtain ⟨e, he, heθ, hball⟩ := exists_slabs_closedBall m (fun i => k ∘ θ i)
    (fun i => hkc.comp (hc i) (hmaps i))
    (fun i a ha b hb h => by
      obtain ⟨a', ha'⟩ := hmaps i ha
      obtain ⟨b', hb'⟩ := hmaps i hb
      simp only [comp_apply, ← ha', ← hb', hk] at h
      exact hi i ha hb (by rw [← ha', ← hb', Subtype.ext h]))
    (fun i q hq => by
      obtain ⟨y, hy, hyq⟩ := hφR.superset (hR i hq)
      simpa [← hyq, hk] using hy)
    (fun i j hij => disjoint_left.2 <| by
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
      obtain ⟨a', ha'⟩ := hmaps i ha
      obtain ⟨b', hb'⟩ := hmaps j hb
      simp only [comp_apply, ← ha', ← hb', hk] at h
      exact disjoint_left.1 (hd i j hij) (mem_image_of_mem _ ha)
        ⟨b, hb, by rw [← ha', ← hb', Subtype.ext h]⟩)
  set C := slabComplement e (closedBall 0 1)
  have hmem : ∀ i w, e i w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun i w =>
      he.range_subset i (mem_range_self w)
  have hfin := finite_components he hball
  refine ⟨fun i w => g (e i w), hfin.toFinset, inferInstance, fun K => g '' K.1,
    fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i w => ?_, fun i w hw => ?_, fun K => ?_,
    fun K L hKL => ?_, ?_⟩
  · show IsEmbedding fun w => g (e i w)
    have : (fun w => g (e i w)) = φ ∘ fun w => ⟨e i w, hmem i w⟩ :=
      funext fun w => hgφ ⟨_, hmem i w⟩
    rw [this]
    exact hφ.comp ((he.isEmbedding i).codRestrict _ (hmem i))
  · exact range_subset_iff.2 fun w => hφB ▸ ⟨⟨e i w, hmem i w⟩, (hgφ ⟨e i w, hmem i w⟩).symm⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ ⟨w', h⟩
    exact disjoint_left.1 (he.disjoint hij) (mem_range_self w)
      ⟨w', hginj (hmem j w') (hmem i w) h⟩
  · rw [hgR _ (hmem i w), ← mem_sphere_zero_iff_norm]
    exact he.mem_iff i w
  · obtain ⟨y, hy⟩ := hmaps i (half_mem_band hw)
    dsimp only
    rw [heθ i w hw, comp_apply, ← hy, hk, hgφ]
  · obtain ⟨z, hz, hzK⟩ := hfin.mem_toFinset.1 K.2
    obtain ⟨ψ⟩ := hball z hz
    show BallCut.IsBallPair _ (g '' K.1) _
    rw [← hzK]
    exact isBallPair_image_component hφ hgφ hgR he ψ
  · obtain ⟨z, hz, hzK⟩ := hfin.mem_toFinset.1 K.2
    obtain ⟨z', hz', hzL⟩ := hfin.mem_toFinset.1 L.2
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    rw [← hzK] at ha
    rw [← hzL] at hb
    obtain rfl := hginj (sdiff_subset (connectedComponentIn_subset _ _ hb))
      (sdiff_subset (connectedComponentIn_subset _ _ ha)) h
    exact hKL (Subtype.ext (by
      rw [← hzK, ← hzL, connectedComponentIn_eq ha, connectedComponentIn_eq hb]))
  · rw [iUnion_subtype, ← image_iUnion₂, ← image_slabComplement hginj hmem]
    · simp only [Set.Finite.mem_toFinset, biUnion_image]
      exact congrArg (g '' ·) ((iUnion₂_subset fun y _ => connectedComponentIn_subset C y).antisymm
        fun y hy => mem_iUnion₂.2 ⟨y, hy, mem_connectedComponentIn hy⟩)
    · rw [← hφB, image_eq_range]
      exact congrArg range (funext hgφ)

end NormalSurfaces
