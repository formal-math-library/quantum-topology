/-
A stabilisation as one surgery on several circles.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeComm
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Tubes

/-!
# A stabilisation as one surgery on several circles

A connected bordism and its sum with `n` copies of `S² × S²` agree, by one map fixing the ends,
off the cores of `n` disjoint circle tubes in the first and of `n` disjoint sphere tubes in the
second, and the map exchanges the meridians.

## Main definitions

* `SimplyConnectedFour.IsSurgerySystem`: simultaneous surgery on several tubes, fixing the ends.

## Main results

* `SimplyConnectedFour.IsSurgerySystem.thin`: thinner tubes.
* `SimplyConnectedFour.IsSurgerySystem.exists_cons`: one more surgery.
* `SimplyConnectedFour.exists_surgerySystem`: a stabilisation is a simultaneous surgery.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (CircleModel SphereModel squash thinCircle thinSphere)
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {A B : BordismB.ClosedOrientedManifold 3} {n : ℕ} {X V W : BordismB A B}

/-- The cores of several circle tubes. -/
def circleCores {α : Type*} (U : Fin n → CircleModel → α) : Set α :=
  ⋃ i, range fun θ => U i ((0 : EuclideanSpace ℝ (Fin 3)), θ)

/-- The cores of several sphere tubes. -/
def sphereCores {α : Type*} (G : Fin n → SphereModel → α) : Set α :=
  ⋃ i, range fun s => G i (s, (0 : EuclideanSpace ℝ (Fin 2)))

/-- The map `K` is a simultaneous surgery of `X` on the circle tubes `U`, with the sphere tubes
`G` in `W` in their place: off the cores it is a positive diffeomorphism which exchanges the
meridians, and it fixes the ends. -/
structure IsSurgerySystem (X W : BordismB A B) (U : Fin n → CircleModel → X.carrier)
    (G : Fin n → SphereModel → W.carrier) (K : X.carrier → W.carrier) : Prop where
  circleTube : ∀ i, IsCircleTubeIn X (U i)
  sphereTube : ∀ i, IsSphereTubeIn W (G i)
  disjoint_circles : Pairwise fun i j => Disjoint (range (U i)) (range (U j))
  disjoint_spheres : Pairwise fun i j => Disjoint (range (G i)) (range (G j))
  isLocalDiffeomorphAt : ∀ x ∉ circleCores U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ K x
  preservesAt : ∀ x ∉ circleCores U, X.orientation.PreservesAt W.orientation K x
  injOn : InjOn K (circleCores U)ᶜ
  image_eq : K '' (circleCores U)ᶜ = (sphereCores G)ᶜ
  map_tube : ∀ i, ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
    K (U i (a, θ)) = G i (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)
  map_inEnd : ∀ a, K (X.inEnd a) = W.inEnd a
  map_outEnd : ∀ b, K (X.outEnd b) = W.outEnd b

/-- A point of a thinner circle tube with nonzero normal part is off all cores. -/
theorem IsSurgerySystem.notMem_circleCores {U : Fin n → CircleModel → X.carrier}
    {G : Fin n → SphereModel → W.carrier} {K : X.carrier → W.carrier}
    (h : IsSurgerySystem X W U G K) (i : Fin n) {p : CircleModel} (hp : p.1 ≠ 0) :
    U i p ∉ circleCores U := by
  intro hc
  obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hc
  by_cases hij : j = i
  · subst hij
    exact hp (congrArg Prod.fst ((h.circleTube j).injective hθ)).symm
  · exact disjoint_left.1 (h.disjoint_circles hij) ⟨_, hθ⟩ (mem_range_self p)

/-- The map of a surgery goes off the cores of the spheres. -/
theorem IsSurgerySystem.apply_notMem {U : Fin n → CircleModel → X.carrier}
    {G : Fin n → SphereModel → W.carrier} {K : X.carrier → W.carrier}
    (h : IsSurgerySystem X W U G K) {x : X.carrier} (hx : x ∉ circleCores U) :
    K x ∉ sphereCores G :=
  h.image_eq.subset ⟨x, hx, rfl⟩

/-- The cores of thinner circle tubes. -/
theorem circleCores_thin {α : Type*} (U : Fin n → CircleModel → α) (r : Fin n → ℝ) :
    circleCores (fun i => thinCircle (r i) (U i)) = circleCores U := by
  simp [circleCores, thinCircle, HandleCalculus.Wall.squash_zero]

/-- The cores of thinner sphere tubes. -/
theorem sphereCores_thin {α : Type*} (G : Fin n → SphereModel → α) (r : Fin n → ℝ) :
    sphereCores (fun i => thinSphere (r i) (G i)) = sphereCores G := by
  simp [sphereCores, thinSphere, HandleCalculus.Wall.squash_zero]

/-- A thinner circle tube lies in the tube. -/
theorem range_thinCircle_subset {α : Type*} (r : ℝ) (T : CircleModel → α) :
    range (thinCircle r T) ⊆ range T :=
  range_subset_iff.2 fun _ => mem_range_self _

/-- A thinner sphere tube lies in the tube. -/
theorem range_thinSphere_subset {α : Type*} (r : ℝ) (F : SphereModel → α) :
    range (thinSphere r F) ⊆ range F :=
  range_subset_iff.2 fun _ => mem_range_self _

/-- Thinning commutes with the exchange of meridians. -/
theorem meridian_squash {r : ℝ} (hr : 0 < r) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0)
    (θ : Circle) :
    ((Schoenflies.sphereRetraction 2 (squash r a), ‖squash r a‖ • circleVector θ) : SphereModel) =
      (Schoenflies.sphereRetraction 2 a, squash r (‖a‖ • circleVector θ)) := by
  refine Prod.ext ?_ ?_
  · exact Manifold.CircleSurgery.retraction_smul
      (HandleCalculus.Wall.squashFactor_pos hr a) ha
  · have : ‖‖a‖ • circleVector θ‖ = ‖a‖ := by
      rw [norm_smul, norm_norm, norm_circleVector, mul_one]
    show ‖squash r a‖ • circleVector θ = squash r (‖a‖ • circleVector θ)
    rw [HandleCalculus.Wall.norm_squash hr, squash, this, smul_smul]

/-- **Thinner tubes** are exchanged by the same map. -/
theorem IsSurgerySystem.thin {U : Fin n → CircleModel → X.carrier}
    {G : Fin n → SphereModel → W.carrier} {K : X.carrier → W.carrier}
    (h : IsSurgerySystem X W U G K) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    IsSurgerySystem X W (fun i => thinCircle (r i) (U i)) (fun i => thinSphere (r i) (G i)) K where
  circleTube i := (h.circleTube i).thin (hr i)
  sphereTube i := (h.sphereTube i).thin (hr i)
  disjoint_circles _ _ hij :=
    (h.disjoint_circles hij).mono (range_thinCircle_subset _ _) (range_thinCircle_subset _ _)
  disjoint_spheres _ _ hij :=
    (h.disjoint_spheres hij).mono (range_thinSphere_subset _ _) (range_thinSphere_subset _ _)
  isLocalDiffeomorphAt := circleCores_thin U r ▸ h.isLocalDiffeomorphAt
  preservesAt := circleCores_thin U r ▸ h.preservesAt
  injOn := circleCores_thin U r ▸ h.injOn
  image_eq := by rw [circleCores_thin, sphereCores_thin, h.image_eq]
  map_tube i a ha θ := by
    show K (U i (squash (r i) a, θ)) = G i (_, squash (r i) (‖a‖ • circleVector θ))
    rw [h.map_tube i _ (mt (HandleCalculus.Wall.squash_eq_zero_iff (hr i)).1 ha) θ,
      meridian_squash (hr i) ha]
  map_inEnd := h.map_inEnd
  map_outEnd := h.map_outEnd

/-- The inverse of the map of a surgery off the cores of the spheres. -/
theorem IsSurgerySystem.exists_inverse [Nonempty X.carrier]
    {U : Fin n → CircleModel → X.carrier} {G : Fin n → SphereModel → W.carrier}
    {K : X.carrier → W.carrier} (h : IsSurgerySystem X W U G K) :
    ∃ k : W.carrier → X.carrier, ∀ y ∉ sphereCores G, k y ∉ circleCores U ∧ K (k y) = y ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k y ∧
      W.orientation.PreservesAt X.orientation k y := by
  let k := invFunOn K (circleCores U)ᶜ
  refine ⟨k, fun y hy => ?_⟩
  have hy' : y ∈ K '' (circleCores U)ᶜ := by rwa [h.image_eq]
  have h1 : k y ∉ circleCores U := invFunOn_mem hy'
  have h2 : K (k y) = y := invFunOn_eq hy'
  have hclosed : IsClosed (circleCores U) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((h.circleTube i).isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed
  have hd := h.isLocalDiffeomorphAt _ h1
  have hev : k ∘ K =ᶠ[𝓝 (k y)] id :=
    eventually_of_mem (hclosed.isOpen_compl.mem_nhds h1) fun x hx =>
      h.injOn.leftInvOn_invFunOn hx
  have hkd : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k y := by
    have := Manifold.isLocalDiffeomorphAt_of_comp_right hd
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) X.carrier ∞).isLocalDiffeomorph (k y)) hev.symm)
    rwa [h2] at this
  refine ⟨h1, h2, hkd, ?_⟩
  have := Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt _ h1)
    ((X.orientation.preservesAt_id (k y)).congr_of_eventuallyEq hev.symm)
    (by rw [h2]; exact hkd.contMDiffAt.mdifferentiableAt (by simp))
    (hd.contMDiffAt.mdifferentiableAt (by simp))
  rwa [h2] at this

/-- **One more surgery.**  A further surgery on a circle tube apart from the sphere tubes of a
simultaneous one gives a simultaneous one with one tube more, the new tube being the preimage. -/
theorem IsSurgerySystem.exists_cons {U : Fin n → CircleModel → X.carrier}
    {G : Fin n → SphereModel → V.carrier} {K : X.carrier → V.carrier}
    (h : IsSurgerySystem X V U G K) {T : CircleModel → V.carrier} {F : SphereModel → W.carrier}
    {k : V.carrier → W.carrier} (hT : IsCircleTubeIn V T) (hF : IsSphereTubeIn W F)
    (hloc : ∀ y, (∀ θ, T (0, θ) ≠ y) → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k y ∧
      V.orientation.PreservesAt W.orientation k y)
    (hinj : InjOn k (range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ))ᶜ)
    (himg : k '' (range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ))ᶜ =
      (range fun s => F (s, (0 : EuclideanSpace ℝ (Fin 2))))ᶜ)
    (htube : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      k (T (a, θ)) = F (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ))
    (hin : ∀ a, k (V.inEnd a) = W.inEnd a) (hout : ∀ b, k (V.outEnd b) = W.outEnd b)
    (hTG : ∀ i, Disjoint (range T) (range (G i))) :
    ∃ T' : CircleModel → X.carrier, (∀ p, T' p ∉ circleCores U ∧ K (T' p) = T p) ∧
      IsSurgerySystem X W (Fin.cons T' U) (Fin.cons F fun i => k ∘ G i) (k ∘ K) := by
  have hXne : Nonempty X.carrier := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hy : T (0, 1) ∈ K '' (circleCores U)ᶜ := by
      rw [h.image_eq]
      intro hc
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
      exact disjoint_left.1 (hTG i) (mem_range_self _) ⟨_, hs⟩
    obtain ⟨x, -, -⟩ := hy
    exact hne.false x
  obtain ⟨k', hk'⟩ := h.exists_inverse
  have hTc : ∀ p, T p ∉ sphereCores G := fun p hp => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (hTG i) (mem_range_self p) ⟨_, hs⟩
  have hk'T : IsCircleTubeIn X (k' ∘ T) := hT.comp (fun p => (hk' _ (hTc p)).2.2.1)
    (fun p => (hk' _ (hTc p)).2.2.2) (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
      rw [← (hk' _ (hTc p)).2.1, e, (hk' _ (hTc q)).2.1])
  -- the old spheres avoid the new circle
  have hGT : ∀ i q θ, T (0, θ) ≠ G i q := fun i q θ e =>
    disjoint_left.1 (hTG i) (mem_range_self _) ⟨q, e.symm⟩
  have hkG : ∀ i, IsSphereTubeIn W (k ∘ G i) := fun i => (h.sphereTube i).comp
    (fun q => (hloc _ fun θ => hGT i q θ).1) (fun q => (hloc _ fun θ => hGT i q θ).2)
    (hinj.mono (range_subset_iff.2 fun q => by
      rintro ⟨θ, hθ⟩
      exact hGT i q θ hθ))
  let U' : Fin (n + 1) → CircleModel → X.carrier := Fin.cons (k' ∘ T) U
  let G' : Fin (n + 1) → SphereModel → W.carrier := Fin.cons F fun i => k ∘ G i
  -- a new and an old circle tube are apart
  have hdisjU : ∀ i, Disjoint (range (k' ∘ T)) (range (U i)) := fun i => disjoint_left.2 (by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨h1, h2, -⟩ := hk' _ (hTc p)
    rcases eq_or_ne q.1 0 with hq0 | hq0
    · refine h1 (mem_iUnion.2 ⟨i, q.2, ?_⟩)
      show U i (0, q.2) = k' (T p)
      rw [← hq0]
      exact hq
    · have h3 := h.map_tube i q.1 hq0 q.2
      rw [Prod.mk.eta, hq, show (k' ∘ T) p = k' (T p) from rfl, h2] at h3
      exact disjoint_left.1 (hTG i) (mem_range_self p) ⟨_, h3.symm⟩)
  have hdisjG : ∀ i, Disjoint (range F) (range (k ∘ G i)) := fun i => disjoint_left.2 (by
    rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
    have hnot : G i q' ∉ range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ) := by
      rintro ⟨θ, hθ⟩
      exact hGT i q' θ hθ
    rcases eq_or_ne q.2 0 with hq0 | hq0
    · refine himg.subset ⟨_, hnot, hq'⟩ ⟨q.1, ?_⟩
      show F (q.1, 0) = F q
      rw [← hq0]
    · obtain ⟨a, ha, θ, hθ⟩ := HandleCalculus.Wall.exists_meridian_coords hq0
      rw [← hθ, ← htube a ha θ] at hq'
      have hTa : T (a, θ) ∉ range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ) := by
        rintro ⟨φ, hφ⟩
        exact ha (congrArg Prod.fst (hT.injective hφ)).symm
      exact disjoint_left.1 (hTG i) (mem_range_self _) ⟨q', hinj hnot hTa hq'⟩)
  have hsplit : ∀ x, x ∉ circleCores U' → x ∉ circleCores U ∧
      ∀ θ, T (0, θ) ≠ K x := by
    intro x hx
    have hxU : x ∉ circleCores U := fun hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      exact hx (mem_iUnion.2 ⟨i.succ, by simpa [U'] using hi⟩)
    refine ⟨hxU, fun θ e => hx (mem_iUnion.2 ⟨0, θ, ?_⟩)⟩
    show k' (T (0, θ)) = x
    obtain ⟨h1, h2, -⟩ := hk' _ (hTc (0, θ))
    exact h.injOn h1 hxU (h2.trans e)
  refine ⟨k' ∘ T, fun p => ⟨(hk' _ (hTc p)).1, (hk' _ (hTc p)).2.1⟩,
    show IsSurgerySystem X W U' G' (k ∘ K) from
    { circleTube := Fin.cases hk'T h.circleTube
      sphereTube := Fin.cases hF hkG
      disjoint_circles := ?_
      disjoint_spheres := ?_
      isLocalDiffeomorphAt := fun x hx => IsLocalDiffeomorphAt.comp _ _
        (h.isLocalDiffeomorphAt x (hsplit x hx).1) (hloc _ (hsplit x hx).2).1
      preservesAt := fun x hx => Manifold.Orientation.PreservesAt.comp
        (hloc _ (hsplit x hx).2).2 (h.preservesAt x (hsplit x hx).1)
        ((hloc _ (hsplit x hx).2).1.contMDiffAt.mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorphAt x (hsplit x hx).1).contMDiffAt.mdifferentiableAt (by simp))
      injOn := fun x hx y hy e => h.injOn (hsplit x hx).1 (hsplit y hy).1 (hinj
        (fun hc => by obtain ⟨θ, hθ⟩ := hc; exact (hsplit x hx).2 θ hθ)
        (fun hc => by obtain ⟨θ, hθ⟩ := hc; exact (hsplit y hy).2 θ hθ) e)
      image_eq := ?_
      map_tube := ?_
      map_inEnd := fun a => by
        show k (K (X.inEnd a)) = _
        rw [h.map_inEnd, hin]
      map_outEnd := fun b => by
        show k (K (X.outEnd b)) = _
        rw [h.map_outEnd, hout] }⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa [U'] using hdisjU j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [U'] using (hdisjU i).symm
      | succ j => simpa [U'] using h.disjoint_circles fun e => hij (congrArg Fin.succ e)
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa [G'] using hdisjG j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [G'] using (hdisjG i).symm
      | succ j =>
        simp only [G', Fin.cons_succ]
        refine disjoint_left.2 ?_
        rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
        refine disjoint_left.1 (h.disjoint_spheres fun e => hij (congrArg Fin.succ e))
          (mem_range_self q) ⟨q', hinj ?_ ?_ hq'⟩
        · rintro ⟨θ, hθ⟩
          exact hGT j q' θ hθ
        · rintro ⟨θ, hθ⟩
          exact hGT i q θ hθ
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩ hz
      obtain ⟨hxU, hxT⟩ := hsplit x hx
      have hKx : K x ∉ range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ) := by
        rintro ⟨θ, hθ⟩
        exact hxT θ hθ
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hz
      induction i using Fin.cases with
      | zero => exact himg.subset ⟨K x, hKx, rfl⟩ ⟨s, by simpa [G'] using hs⟩
      | succ i =>
        simp only [G', Fin.cons_succ, Function.comp_apply] at hs
        refine h.apply_notMem hxU (mem_iUnion.2 ⟨i, s, hinj ?_ hKx hs⟩)
        rintro ⟨θ, hθ⟩
        exact hGT i _ θ hθ
    · intro hz
      obtain ⟨y, hy, rfl⟩ := himg.symm.subset
        (show z ∈ (range fun s => F (s, (0 : EuclideanSpace ℝ (Fin 2))))ᶜ from fun hc => by
          obtain ⟨s, hs⟩ := hc
          exact hz (mem_iUnion.2 ⟨0, s, by simpa [G'] using hs⟩))
      have hyG : y ∉ sphereCores G := fun hc => by
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
        exact hz (mem_iUnion.2 ⟨i.succ, s, by simpa [G'] using congrArg k hs⟩)
      obtain ⟨h1, h2, -⟩ := hk' _ hyG
      refine ⟨k' y, fun hc => ?_, congrArg k h2⟩
      obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hc
      induction i using Fin.cases with
      | zero =>
        simp only [U', Fin.cons_zero, Function.comp_apply] at hθ
        refine hy ⟨θ, ?_⟩
        have e := congrArg K hθ
        rwa [(hk' _ (hTc _)).2.1, h2] at e
      | succ i => exact h1 (mem_iUnion.2 ⟨i, θ, by simpa [U'] using hθ⟩)
  · intro i a ha θ
    induction i using Fin.cases with
    | zero =>
      show k (K (k' (T (a, θ)))) = F _
      rw [(hk' _ (hTc _)).2.1, htube a ha θ]
    | succ i => exact congrArg k (h.map_tube i a ha θ)

/-- A move carries the cores of disjoint sphere tubes off a smooth closed curve. -/
theorem exists_move_avoiding : ∀ {n : ℕ} {G : Fin n → SphereModel → W.carrier},
    (∀ i, IsSphereTubeIn W (G i)) → (Pairwise fun i j => Disjoint (range (G i)) (range (G j))) →
    ∀ {γ : Circle → W.carrier}, ContMDiff (𝓡 1) (𝓡∂ 4) ∞ γ →
    ∃ φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier, W.IsMove φ ∧
      (∀ i s, φ (G i (s, 0)) ∉ range γ) ∧ ∀ y, (∀ i, y ∉ range (G i)) → φ y = y := by
  intro n
  induction n with
  | zero =>
    intro G _ _ γ _
    exact ⟨Diffeomorph.refl (𝓡∂ 4) W.carrier ∞, ⟨fun x => W.orientation.preservesAt_id x,
      fun x _ => rfl⟩, fun i => i.elim0, fun y _ => rfl⟩
  | succ n ih =>
    intro G hG hd γ hγ
    obtain ⟨φ', hφ', havoid, hfix⟩ := ih (G := fun i => G i.succ) (fun i => hG i.succ)
      (fun i j hij => hd fun e => hij (Fin.succ_injective _ e)) hγ
    obtain ⟨δ, hδ, htr⟩ := (hG 0).exists_translate
    obtain ⟨v, hv, hvγ⟩ := (hG 0).exists_parallel_avoiding hγ hδ
    obtain ⟨φ₀, hφ₀, hφ₀c, hφ₀fix⟩ := htr v hv
    have h0 : ∀ i : Fin n, ∀ y ∈ range (G i.succ), φ₀ y = y := fun i y hy => hφ₀fix y fun hc =>
      disjoint_left.1 (hd (Fin.succ_ne_zero i)) hy (image_subset_range _ _ hc)
    refine ⟨φ₀.trans φ', hφ₀.trans hφ', ?_, fun y hy => ?_⟩
    · refine Fin.cases (fun s => ?_) fun i s => ?_
      · show φ' (φ₀ (G 0 (s, 0))) ∉ range γ
        rw [hφ₀c, hfix _ fun i hc => disjoint_left.1 (hd (Fin.succ_ne_zero i)) hc
          (mem_range_self _)]
        exact hvγ s
      · show φ' (φ₀ (G i.succ (s, 0))) ∉ range γ
        rw [h0 i _ (mem_range_self _)]
        exact havoid i s
    · show φ' (φ₀ y) = y
      rw [hφ₀fix y fun hc => hy 0 (image_subset_range _ _ hc), hfix y fun i => hy i.succ]

/-- **Thinning apart**: sphere tubes and a circle tube with cores apart have thinner tubes with
ranges apart. -/
theorem exists_thin_apart {G : Fin n → SphereModel → W.carrier} (hG : ∀ i, IsSphereTubeIn W (G i))
    {T : CircleModel → W.carrier} (hT : IsCircleTubeIn W T)
    (h : ∀ i s θ, G i (s, 0) ≠ T (0, θ)) :
    ∃ (r : Fin n → ℝ) (c : ℝ), (∀ i, 0 < r i) ∧ 0 < c ∧
      ∀ i, Disjoint (range (thinCircle c T)) (range (thinSphere (r i) (G i))) := by
  have hcc : IsCompact (range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ)) :=
    isCompact_range (hT.isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id))
  choose r hr hdisj using fun i => (hG i).exists_thin_disjoint hcc
    (fun s ⟨θ, hθ⟩ => h i s θ hθ.symm)
  let C : Set W.carrier := ⋃ i,
    G i '' ((univ : Set S2) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r i / 2))
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_univ.prod (isCompact_closedBall _ _)).image
      (hG i).isOpenEmbedding.continuous
  obtain ⟨c, hc, hcC⟩ := hT.exists_thin_disjoint hC (fun θ hθ => by
    obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, hq⟩ := mem_iUnion.1 hθ
    refine disjoint_left.1 (hdisj i) ?_ ⟨θ, rfl⟩
    have hw' : ‖w‖ < r i := (mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self (hr i))
    show T (0, θ) ∈ _
    rw [← hq]
    obtain ⟨u, hu⟩ : ∃ u, squash (r i) u = w :=
      ⟨(OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) (r i)).symm w, by
        rw [← HandleCalculus.Wall.univBall_eq_squash (hr i)]
        exact OpenPartialHomeomorph.right_inv _ (by
          rw [OpenPartialHomeomorph.univBall_target _ (hr i)]
          exact mem_ball_zero_iff.2 hw')⟩
    exact ⟨(s, u), by simp [thinSphere, hu]⟩)
  have hr2 : ∀ i, 0 < r i / 2 := fun i => half_pos (hr i)
  exact ⟨fun i => r i / 2, c, hr2, hc,
    fun i => hcC.mono_right (range_subset_iff.2 fun q => mem_iUnion.2 ⟨i,
      mem_image_of_mem (G i) (show (q.1, squash (r i / 2) q.2) ∈
        (univ : Set S2) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r i / 2) from
        ⟨mem_univ _, mem_closedBall_zero_iff.2
          (HandleCalculus.Wall.norm_squash_lt (hr2 i) q.2).le⟩)⟩)⟩

/-- **A stabilisation is a simultaneous surgery on circles.** -/
theorem exists_surgerySystem [ConnectedSpace X.carrier] :
    ∀ {n : ℕ} {W : BordismB A B}, BordismB.IsStabilisation n X W →
      ∃ (U : Fin n → CircleModel → X.carrier) (G : Fin n → SphereModel → W.carrier)
        (K : X.carrier → W.carrier), IsSurgerySystem X W U G K := by
  intro n
  induction n with
  | zero =>
    intro W hW
    obtain ⟨φ, hφ, hin, hout⟩ := BordismB.exists_boundary_fix (show X.Equiv W from hW)
    exact ⟨fun i => i.elim0, fun i => i.elim0, φ,
      { circleTube := fun i => i.elim0
        sphereTube := fun i => i.elim0
        disjoint_circles := fun i => i.elim0
        disjoint_spheres := fun i => i.elim0
        isLocalDiffeomorphAt := fun x _ => φ.isLocalDiffeomorph x
        preservesAt := fun x _ => hφ x
        injOn := φ.injective.injOn
        image_eq := by simp [circleCores, sphereCores]
        map_tube := fun i => i.elim0
        map_inEnd := hin
        map_outEnd := hout }⟩
  | succ n ih =>
    rintro W ⟨V, hV, hs⟩
    obtain ⟨U, G, K, hK⟩ := ih hV
    obtain ⟨T, F, k, hT, hF, hloc, hinj, himg, htube, hin, hout⟩ := hs.exists_surgeryMap
    have hTt : IsCircleTubeIn V T := ⟨hT.1, hT.2.1, hT.2.2⟩
    have hFt : IsSphereTubeIn W F := ⟨hF.1, hF.2.1, hF.2.2⟩
    have hcore : T '' {p | p.1 = 0} = range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ) := by
      ext y
      constructor
      · rintro ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
        exact ⟨θ, rfl⟩
      · rintro ⟨θ, rfl⟩
        exact ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, rfl⟩
    have hcoreF : F '' {q | q.2 = 0} = range fun s => F (s, (0 : EuclideanSpace ℝ (Fin 2))) := by
      ext y
      constructor
      · rintro ⟨⟨s, v⟩, rfl : v = 0, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨(s, (0 : EuclideanSpace ℝ (Fin 2))), rfl, rfl⟩
    rw [hcore] at hinj himg hloc
    rw [hcoreF] at himg
    -- the cores of the spheres are moved off the circle
    obtain ⟨φ, hφ, havoid, -⟩ := exists_move_avoiding hK.sphereTube hK.disjoint_spheres
      (γ := fun θ => T (0, θ)) (hT.1.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have hφs : ∀ y, V.orientation.PreservesAt V.orientation φ.symm y := hφ.1.diffeomorph_symm
    let T₁ : CircleModel → V.carrier := φ.symm ∘ T
    have hT₁ : IsCircleTubeIn V T₁ := hTt.comp (fun p => φ.symm.isLocalDiffeomorph _)
      (fun p => hφs _) φ.symm.injective.injOn
    have havoid₁ : ∀ i s θ, G i (s, 0) ≠ T₁ (0, θ) := fun i s θ e =>
      havoid i s ⟨θ, by
        show T (0, θ) = φ (G i (s, 0))
        rw [e]
        exact (φ.apply_symm_apply _).symm⟩
    -- thin the tubes
    obtain ⟨r, c, hr, hc, hTG⟩ := exists_thin_apart hK.sphereTube hT₁ havoid₁
    have hK₂ := hK.thin hr
    have hcore₁ : ∀ y, (∀ θ, thinCircle c T₁ (0, θ) ≠ y) → ∀ θ, T (0, θ) ≠ φ y := by
      intro y hy θ e
      refine hy θ ?_
      show φ.symm (T (squash c (0 : EuclideanSpace ℝ (Fin 3)), θ)) = y
      rw [HandleCalculus.Wall.squash_zero, e, φ.symm_apply_apply]
    refine (fun ⟨_, _, h'⟩ => ⟨_, _, _, h'⟩) (hK₂.exists_cons (hT₁.thin hc) (hFt.thin hc)
      (k := k ∘ φ) (fun y hy => ?_) ?_ ?_ ?_ (fun a => ?_) (fun b => ?_) hTG)
    · have h1 : φ y ∉ range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ) := by
        rintro ⟨θ, hθ⟩
        exact hcore₁ y hy θ hθ
      exact ⟨IsLocalDiffeomorphAt.comp _ _ (φ.isLocalDiffeomorph y) (hloc _ h1).1,
        Manifold.Orientation.PreservesAt.comp (hloc _ h1).2 (hφ.1 y)
          ((hloc _ h1).1.contMDiffAt.mdifferentiableAt (by simp))
          (φ.contMDiff.mdifferentiableAt (by simp))⟩
    · intro y hy z hz e
      refine φ.injective (hinj ?_ ?_ e)
      · rintro ⟨θ, hθ⟩
        exact hcore₁ y (fun θ' h' => hy ⟨θ', h'⟩) θ hθ
      · rintro ⟨θ, hθ⟩
        exact hcore₁ z (fun θ' h' => hz ⟨θ', h'⟩) θ hθ
    · have e1 : (range fun θ => thinCircle c T₁ ((0 : EuclideanSpace ℝ (Fin 3)), θ)) =
          φ.symm '' range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ) := by
        rw [← range_comp]
        refine congrArg range (funext fun θ => ?_)
        simp [thinCircle, T₁, HandleCalculus.Wall.squash_zero]
      have e2 : (range fun s => thinSphere c F (s, (0 : EuclideanSpace ℝ (Fin 2)))) =
          range fun s => F (s, (0 : EuclideanSpace ℝ (Fin 2))) := by
        simp [thinSphere, HandleCalculus.Wall.squash_zero]
      have e3 : (φ.symm '' range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ))ᶜ =
          φ.symm '' (range fun θ => T ((0 : EuclideanSpace ℝ (Fin 3)), θ))ᶜ :=
        (image_compl_eq φ.symm.bijective).symm
      rw [e1, e2, e3, ← himg, image_comp, ← image_comp φ φ.symm]
      simp
    · intro a ha θ
      show k (φ (φ.symm (T (squash c a, θ)))) = F (_, squash c (‖a‖ • circleVector θ))
      rw [φ.apply_symm_apply,
        htube _ (mt (HandleCalculus.Wall.squash_eq_zero_iff hc).1 ha) θ, meridian_squash hc ha]
    · show k (φ (V.inEnd a)) = _
      rw [hφ.2 _ (BordismB.inEnd_mem_boundary V a), hin]
    · show k (φ (V.outEnd b)) = _
      rw [hφ.2 _ (BordismB.outEnd_mem_boundary V b), hout]

end SimplyConnectedFour

end
