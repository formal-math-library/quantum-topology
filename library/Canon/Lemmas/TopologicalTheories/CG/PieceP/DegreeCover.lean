/-
The cyclic cover of an integral cocycle, with the cocycle of the degree upstairs.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.CoverHomology
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CyclicDeck
import Canon.Lemmas.TopologicalTheories.CG.Seam.Cocycle

/-!
# The cyclic cover of a degree

For an integral cocycle `a` of degree one on `X` the cover with `n` sheets of `a` modulo `n`
carries an integral cocycle, the degree, of which `n` times is the pull-back of `a` up to the
increase of a value.  Loops of `X` along which `a` is `n k` lift to loops of degree `k`, and a
loop along which `a` is one joins every point over it to its translate.

## Main definitions

* `FarTopology.CG.DegreeCover a n`: such a cover with its deck transformation, value and degree.

## Main results

* `FarTopology.CG.nonempty_degreeCover`: existence.
* `FarTopology.CG.DegreeCover.pathConnectedSpace`: connectedness.
* `FarTopology.CG.DegreeCover.exists_lift_loop`: loops of degree `k` upstairs.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Function Topology
open Knot.CassonGordon

noncomputable section

namespace FarTopology.CG

/-- The image of a cocycle under a homomorphism of the coefficients is a cocycle. -/
theorem hom_mem_singularCocycles {Y A B : Type} [TopologicalSpace Y] [AddCommGroup A]
    [AddCommGroup B] (h : A →+ B) {k : ℕ} {φ : singularCochain Y A k}
    (hφ : φ ∈ singularCocyclesB ℤ Y A k) : (fun e => h (φ e)) ∈ singularCocyclesB ℤ Y B k := by
  refine mem_singularCocycles_iff.2 (funext fun τ => ?_)
  have h1 := congrArg h (congrFun (mem_singularCocycles_iff.1 hφ) τ)
  rw [singularCoboundary_apply_eq_sum, map_sum, Pi.zero_apply, map_zero] at h1
  rw [singularCoboundary_apply_eq_sum, Pi.zero_apply, ← h1]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul h _ _).symm

variable {X : Type} [TopologicalSpace X] {a : singularCochain X ℤ 1} {n : ℕ}

/-- The cover with `n` sheets of an integral cocycle, with the degree upstairs. -/
structure DegreeCover (a : singularCochain X ℤ 1) (n : ℕ) where
  /-- The covering space. -/
  E : Type
  /-- Its topology. -/
  [topE : TopologicalSpace E]
  /-- The projection. -/
  proj : C(E, X)
  /-- The deck transformation. -/
  deck : E ≃ₜ E
  /-- The value, which tells the sheets apart modulo `n`. -/
  value : E → ℤ
  /-- The degree upstairs. -/
  degree : singularCochain E ℤ 1
  isCoveringMap : IsCoveringMap proj
  isCocycleCover : IsCocycleCover (fun e => (a e : ZMod n)) proj fun y => (value y : ZMod n)
  proj_deck : ∀ y, proj (deck y) = proj y
  value_deck : ∀ y, (value (deck y) : ZMod n) = value y + 1
  degree_mem : degree ∈ singularCocyclesB ℤ E ℤ 1
  degree_eq : ∀ e, a (singularSimplexMap 1 proj e) = n * degree e +
    (value (toMap e (stdSimplex.vertex 1)) - value (toMap e (stdSimplex.vertex 0)))

/-- The topology of the covering space. -/
instance (C : DegreeCover a n) : TopologicalSpace C.E := C.topE

/-- **The cover exists.** -/
theorem nonempty_degreeCover {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
    (ha : a ∈ singularCocyclesB ℤ X ℤ 1) [NeZero n] : Nonempty (DegreeCover a n) := by
  have := locallyPathConnectedSpace_of_convexModel hX
  have han : (fun e => (a e : ZMod n)) ∈ singularCocyclesB ℤ X (ZMod n) 1 :=
    hom_mem_singularCocycles (Y := X) (h := Int.castAddHom (ZMod n)) ha
  obtain ⟨E, _, _, p, b, hq, hb, hbt⟩ := exists_isCocycleCover han (exists_primitive_near hX han)
  have : ContinuousConstVAdd (ZMod n) E := ⟨hq.continuous_const_vadd⟩
  let c : E → ℤ := fun y => ((b y).val : ℤ)
  have hc : ∀ y, (c y : ZMod n) = b y := fun y => by
    show (((b y).val : ℤ) : ZMod n) = b y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd : ∀ e, (n : ℤ) ∣ a (singularSimplexMap 1 p e) -
      (c (toMap e (stdSimplex.vertex 1)) - c (toMap e (stdSimplex.vertex 0))) := fun e => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc, hc, ← hb.edge e]
    ring
  let d : singularCochain E ℤ 1 := fun e => (a (singularSimplexMap 1 p e) -
    (c (toMap e (stdSimplex.vertex 1)) - c (toMap e (stdSimplex.vertex 0)))) / n
  have hd' : ∀ e, a (singularSimplexMap 1 p e) = n * d e +
      (c (toMap e (stdSimplex.vertex 1)) - c (toMap e (stdSimplex.vertex 0))) := fun e => by
    show _ = (n : ℤ) * (_ / _) + _
    rw [Int.mul_ediv_cancel' (hd e)]
    ring
  refine ⟨⟨E, p, Homeomorph.vadd (1 : ZMod n), c, d, hq.isCoveringMap, ?_, fun y =>
    hq.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩, fun y => ?_, ?_, hd'⟩⟩
  · simp only [hc]
    exact hb
  · rw [hc, hc]
    exact (hbt 1 y).trans (add_comm _ _)
  · have h1 := add_increase_mem_singularCocycles (singularCocycleMap ℤ ℤ 1 p ⟨a, ha⟩).2
      fun y => -c y
    have h2 : ((n : ℤ) • d) ∈ singularCocyclesB ℤ E ℤ 1 := by
      convert h1 using 1
      funext e
      show (n : ℤ) • d e = a (singularSimplexMap 1 p e) + (-c _ - -c _)
      rw [smul_eq_mul, hd' e]
      ring
    rw [mem_singularCocycles_iff, map_smul, smul_eq_zero] at h2
    exact mem_singularCocycles_iff.2 (h2.resolve_left (Int.natCast_ne_zero.2 (NeZero.ne n)))

namespace DegreeCover

variable (C : DegreeCover a n)

/-- The powers of the deck transformation lie over the identity. -/
theorem proj_zpow (k : ℤ) (y : C.E) : C.proj ((C.deck ^ k) y) = C.proj y :=
  apply_zpow_of_comp_eq C.proj_deck k y

/-- The powers of the deck transformation shift the value. -/
theorem value_zpow (k : ℤ) (y : C.E) : (C.value ((C.deck ^ k) y) : ZMod n) = C.value y + k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, C.value_deck]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih]
    have h := C.value_deck (C.deck⁻¹ y)
    rw [show C.deck (C.deck⁻¹ y) = y from C.deck.apply_symm_apply y] at h
    rw [h]
    push_cast
    ring

/-- The powers of the deck transformation are transitive on the fibres. -/
theorem exists_zpow_deck_eq (y y' : C.E) (h : C.proj y = C.proj y') :
    ∃ k : ℤ, (C.deck ^ k) y = y' :=
  ⟨C.value y' - C.value y, C.isCocycleCover.eq_of_eq ((C.proj_zpow _ _).trans h) (by
    rw [C.value_zpow]
    push_cast
    ring)⟩

/-- There are `n` sheets. -/
theorem card_fiber (x : X) : Nat.card (C.proj ⁻¹' {x}) = n := by
  refine (Nat.card_eq_of_bijective (fun y : ↥(C.proj ⁻¹' {x}) => (C.value y : ZMod n))
    ⟨fun y y' h => Subtype.ext (C.isCocycleCover.eq_of_eq (y.2.trans y'.2.symm) h),
      fun k => ?_⟩).trans (Nat.card_zmod n)
  obtain ⟨y, hy, hk⟩ := C.isCocycleCover.exists_point x k
  exact ⟨⟨y, hy⟩, hk⟩

/-- The value of the cocycle along the image of a path. -/
theorem apply_map_path {y y' : C.E} (Γ : Path y y') :
    a (ofPath (Γ.map C.proj.continuous)) = n * C.degree (ofPath Γ) + (C.value y' - C.value y) := by
  have h := C.degree_eq (ofPath Γ)
  rw [toMap_ofPath_vertex_zero, toMap_ofPath_vertex_one] at h
  rw [← h]
  exact congrArg a (ext_toMap fun s => by
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    rfl)

/-- **Connectedness.** -/
theorem pathConnectedSpace [PathConnectedSpace X] (ha : a ∈ singularCocyclesB ℤ X ℤ 1) {x : X}
    (γ : Path x x) (hγ : a (ofPath γ) = 1) : PathConnectedSpace C.E :=
  C.isCocycleCover.pathConnectedSpace C.isCoveringMap
    (hom_mem_singularCocycles (Y := X) (h := Int.castAddHom (ZMod n)) ha) x fun g => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective g
      obtain ⟨δ, hδ⟩ := exists_loop_apply_eq ha γ k
      exact ⟨δ, congrArg Int.cast (hδ.trans (by rw [hγ, mul_one]))⟩

/-- **One turn.**  Along a loop on which the cocycle is one every point over its base point is
joined to its translate. -/
theorem joinedIn_deck {B : Set X} {x : X} (γ : Path x x) (hγ : a (ofPath γ) = 1)
    (hB : ∀ t, γ t ∈ B) {y : C.E} (hy : C.proj y = x) :
    JoinedIn (C.proj ⁻¹' B) y (C.deck y) := by
  subst hy
  obtain ⟨y', hy', hv, Γ, hΓ⟩ := C.isCocycleCover.exists_pathLift C.isCoveringMap y γ
  have e : y' = C.deck y := C.isCocycleCover.eq_of_eq (hy'.trans (C.proj_deck y).symm) (by
    rw [hv, C.value_deck]
    show _ + ((a (ofPath γ) : ℤ) : ZMod n) = _
    rw [hγ, Int.cast_one])
  exact e ▸ ⟨Γ, fun t => by rw [mem_preimage, hΓ]; exact hB t⟩

/-- **Loops upstairs.**  A loop on which the cocycle is `n k` lifts to loops of degree `k`. -/
theorem exists_lift_loop [NeZero n] {x : X} (γ : Path x x) {k : ℤ} (hγ : a (ofPath γ) = n * k)
    {y : C.E} (hy : C.proj y = x) :
    ∃ Γ : Path y y, (∀ t, C.proj (Γ t) = γ t) ∧ C.degree (ofPath Γ) = k := by
  subst hy
  obtain ⟨y', hy', hv, Γ, hΓ⟩ := C.isCocycleCover.exists_pathLift C.isCoveringMap y γ
  obtain rfl : y' = y := C.isCocycleCover.eq_of_eq hy' (by
    rw [hv]
    show _ + ((a (ofPath γ) : ℤ) : ZMod n) = _
    rw [hγ]
    simp)
  refine ⟨Γ, hΓ, ?_⟩
  have h := C.apply_map_path Γ
  rw [sub_self, add_zero, show Γ.map C.proj.continuous = γ from Path.ext (funext hΓ), hγ] at h
  exact (mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) h).symm

end DegreeCover

end FarTopology.CG
