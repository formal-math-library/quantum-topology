/-
Tests for generalised spin structures.
-/
import Canon.Manifold.GeneralisedSpinStructure
import Canon.Manifold.SpinStructure.Sanity
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.PuncturedTorusLoop
import Canon.Lemmas.Links2.OrientedFrames.FullRotation
import Canon.Lemmas.Manifold.GeneralisedSpin.CirclePullback
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Manifold.Orientation.Euclidean.Sanity

/-!
# Tests for generalised spin structures

* For the group `{1, -1}` and `c = -1` they are exactly the spin structures.
* For `c = 1` they are the homomorphisms that are trivial on rotation loops, such as those
  pulled back from the manifold; so the trivial homomorphism is one exactly then, in dimension at
  least two.
* The products of classes, the images under homomorphisms of the coefficients and the twists by
  `H¹(M; G)` are classes with the product, the image and the same value of `c`.  Two structures with
  the same value of `c` differ by exactly one such twist.
* In dimension at least two, as on the plane, `c * c = 1`: a frame turned backwards has the same
  value.
* The three-sphere has exactly one `(G, c)`-structure if `c * c = 1` and none otherwise.
* A `C¹` orientation-preserving map, such as a translation of space, pulls every structure back;
  the pull-back by the identity is equality and matches the trivial classes at different base
  frames; the image of a loop of frames under the identity is the loop; pull-backs compose.
* The double covering of the circle pulls every structure back to the one with value `1` on the
  tangent loop, so the structure with value `-1` is its own pull-back by the identity and a
  pull-back of none by the covering; a reflection of space in odd dimension pulls nothing back.
-/

noncomputable section

namespace Manifold.GeneralisedSpinStructure

open scoped Manifold
open Module

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Orientation I M} {p₀ : OrientedFrameBundle o} {G : Type*} [CommGroup G] {c : G}

/-- A class for the group `{1, -1}` and `c = -1` is a spin class, and conversely. -/
theorem isGeneralisedSpinClass_neg_one_iff
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) :
    IsGeneralisedSpinClass (-1) ξ ↔ IsSpinClass ξ :=
  Iff.rfl

/-- The generalised spin structures for the group `{1, -1}` and `c = -1` are the spin
structures. -/
theorem eq_spinStructureB :
    GeneralisedSpinStructure o p₀ (-1 : ℤˣ) = SpinStructureB o p₀ :=
  rfl

/-- The classes pulled back from the manifold have the value `1` on rotation loops. -/
theorem isGeneralisedSpinClass_comp_proj
    (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* G) :
    IsGeneralisedSpinClass 1 (α.comp (FundamentalGroup.map OrientedFrameBundle.proj p₀)) := by
  intro p i j h g hg
  rw [MonoidHom.comp_apply, SpinStructureB.map_proj_eq_one hg, map_one]

/-- In dimension at least two the trivial homomorphism is a class exactly for `c = 1`. -/
theorem isGeneralisedSpinClass_one_iff (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    IsGeneralisedSpinClass c (1 : FundamentalGroup (OrientedFrameBundle o) p₀ →* G) ↔ c = 1 := by
  refine ⟨fun hc => ?_, fun hc p k l hkl g _ => hc.symm⟩
  obtain ⟨g, hg⟩ := SpinStructureB.exists_representsLoop_rotationLoop p₀ i j h
  exact (hc p₀ i j h g hg).symm

/-- The product of a class for `c` and a class for `c'` is a class for `c * c'`. -/
theorem isGeneralisedSpinClass_mul {c' : G}
    {ξ ξ' : FundamentalGroup (OrientedFrameBundle o) p₀ →* G} (hξ : IsGeneralisedSpinClass c ξ)
    (hξ' : IsGeneralisedSpinClass c' ξ') : IsGeneralisedSpinClass (c * c') (ξ * ξ') := by
  intro p i j h g hg
  rw [MonoidHom.mul_apply, hξ p i j h g hg, hξ' p i j h g hg]

/-- A homomorphism of the coefficients carries a class for `c` to a class for its image. -/
theorem isGeneralisedSpinClass_map {G' : Type*} [CommGroup G'] (φ : G →* G')
    (σ : GeneralisedSpinStructure o p₀ c) : IsGeneralisedSpinClass (φ c) (φ.comp σ.1) := by
  intro p i j h g hg
  rw [MonoidHom.comp_apply, σ.2 p i j h g hg]

/-- The classes of the manifold act on the structures. -/
theorem isGeneralisedSpinClass_twist (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* G)
    (σ : GeneralisedSpinStructure o p₀ c) :
    IsGeneralisedSpinClass c (σ.1 * α.comp (FundamentalGroup.map OrientedFrameBundle.proj p₀)) := by
  simpa using isGeneralisedSpinClass_mul σ.2 (isGeneralisedSpinClass_comp_proj α)

/-- **A torsor.**  Any two structures with the same value `c` differ by exactly one class of
`H¹(M; G)`: their quotient is trivial on rotation loops, which generate the loops of frames over one
point. -/
theorem existsUnique_twist (σ τ : GeneralisedSpinStructure o p₀ c) :
    ∃! α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* G,
      τ.1 = σ.1 * α.comp (FundamentalGroup.map OrientedFrameBundle.proj p₀) := by
  have hπ := OrientedFrameBundle.surjective_fundamentalGroup_map_proj p₀
  have hk : (FundamentalGroup.map OrientedFrameBundle.proj p₀).ker ≤ (σ.1⁻¹ * τ.1).ker := by
    refine (Published2.OrientedFrames.closure_isFullRotation p₀).ge.trans
      ((Subgroup.closure_le _).2 ?_)
    rintro g ⟨i, j, h, γ, ⟨p, rfl⟩, hg⟩
    exact (congrArg₂ (fun a b => a⁻¹ * b) (σ.2 p i j h g hg) (τ.2 p i j h g hg)).trans
      (inv_mul_cancel c)
  refine ⟨(FundamentalGroup.map OrientedFrameBundle.proj p₀).liftOfSurjective hπ ⟨_, hk⟩,
    MonoidHom.ext fun g => ?_, fun β hβ => MonoidHom.ext fun h => ?_⟩
  · change τ.1 g = σ.1 g * _
    rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]
    exact (mul_inv_cancel_left (σ.1 g) (τ.1 g)).symm
  · obtain ⟨g, rfl⟩ := hπ h
    rw [MonoidHom.liftOfRightInverse_comp_apply]
    exact eq_inv_mul_of_mul_eq (DFunLike.congr_fun hβ g).symm

/-- In dimension at least two a structure takes the value `c` somewhere. -/
theorem exists_apply_eq (σ : GeneralisedSpinStructure o p₀ c) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : ∃ g, σ.1 g = c := by
  obtain ⟨g, hg⟩ := SpinStructureB.exists_representsLoop_rotationLoop p₀ i j h
  exact ⟨g, σ.2 p₀ i j h g hg⟩

/-- In dimension at least two the value `c` has order at most two: the turn of a plane of a frame
from its `j`-th vector towards its `i`-th is the turn from the `i`-th towards the `j`-th run
backwards, and both have the value `c`. -/
theorem mul_self_eq_one (σ : GeneralisedSpinStructure o p₀ c) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : c * c = 1 := by
  obtain ⟨g, hg⟩ := SpinStructureB.exists_representsLoop_rotationLoop p₀ i j h
  have hr : (OrientedFrameBundle.rotationLoop p₀ i j h).comp
      ⟨fun u : Circle => u ^ (-1 : ℤ), continuous_zpow (-1)⟩ =
        OrientedFrameBundle.rotationLoop p₀ j i h.symm := by
    refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    refine congrArg (Bundle.TotalSpace.mk p₀.1.1) ?_
    show OrientedFrameBundle.rotatedVec p₀ i j (z ^ (-1 : ℤ)) k =
      OrientedFrameBundle.rotatedVec p₀ j i z k
    unfold OrientedFrameBundle.rotatedVec
    rw [zpow_neg_one, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, neg_neg]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · exact add_comm _ _
    · exact add_comm _ _
    · rfl
  have h1 := σ.2 p₀ j i h.symm (g ^ (-1 : ℤ)) (hr ▸ FundamentalGroup.representsLoop_zpow hg (-1))
  rw [map_zpow, σ.2 p₀ i j h g hg, zpow_neg_one] at h1
  exact inv_eq_iff_mul_eq_one.1 h1

omit [ConnectedSpace M] in
/-- Outside the source's range `n ≥ 3`: on a manifold of dimension at most one there is no rotation
loop and every homomorphism is a class, whatever `c` is. -/
theorem isGeneralisedSpinClass_of_finrank_le_one (hE : finrank ℝ E ≤ 1)
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* G) : IsGeneralisedSpinClass c ξ :=
  fun _ i j h => absurd (Fin.ext (by omega)) h

/-- The image of a loop of frames under the identity is the loop itself. -/
theorem isImageLoop_id_iff (γ γ' : C(Circle, OrientedFrameBundle o)) :
    OrientedFrameBundle.IsImageLoop id γ γ' ↔ γ' = γ := by
  refine ⟨fun hγ => ContinuousMap.ext fun z => Subtype.ext (Prod.ext (hγ z).1 (funext fun i => ?_)),
    fun hγ z => ?_⟩
  · rw [(hγ z).2 i, tangentMap_id]
    rfl
  · subst hγ
    exact ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩

/-- The pull-back by the identity is equality. -/
theorem isPullback_id_iff (σ σ' : GeneralisedSpinStructure o p₀ c) :
    IsPullback σ id σ' ↔ σ = σ' := by
  constructor
  · intro hσ
    refine Subtype.ext (MonoidHom.ext fun g => ?_)
    obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop_self g
    obtain ⟨γ', hi, hv⟩ := hσ γ
    rw [(isImageLoop_id_iff γ γ').1 hi] at hv
    exact hv g g hγ hγ
  · rintro rfl γ
    exact ⟨γ, (isImageLoop_id_iff γ γ).2 rfl, fun g g' hg hg' => hg.map_eq σ.1 hg'⟩

/-- For `c = 1` the trivial classes at two base frames correspond under the identity, over
whichever points the two frames lie. -/
theorem isPullback_id_trivial {σ : GeneralisedSpinStructure o p₀ c} {p₁ : OrientedFrameBundle o}
    {σ' : GeneralisedSpinStructure o p₁ c} (hσ : σ.1 = 1) (hσ' : σ'.1 = 1) :
    IsPullback σ id σ' := fun γ =>
  ⟨γ, (isImageLoop_id_iff γ γ).2 rfl, fun g g' _ _ => by
    rw [hσ, hσ', MonoidHom.one_apply, MonoidHom.one_apply]⟩

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [ConnectedSpace M']
  {o' : Orientation I' M'} {p₀' : OrientedFrameBundle o'}

/-- A structure has at most one pull-back by a map. -/
theorem eq_of_isPullback {σ σ₁ : GeneralisedSpinStructure o p₀ c}
    {σ' : GeneralisedSpinStructure o' p₀' c} {f : M → M'} (hσ : IsPullback σ f σ')
    (hσ₁ : IsPullback σ₁ f σ') : σ = σ₁ := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop_self g
  obtain ⟨γ', hi, hv⟩ := hσ γ
  obtain ⟨γ'', hi', hv'⟩ := hσ₁ γ
  have he : γ'' = γ' := ContinuousMap.ext fun z =>
    Subtype.ext (Prod.ext ((hi' z).1.trans (hi z).1.symm)
      (funext fun i => ((hi' z).2 i).trans ((hi z).2 i).symm))
  subst he
  haveI : PathConnectedSpace (OrientedFrameBundle o') := ⟨⟨p₀'⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop p₀' γ''
  exact (hv g g' hγ hg').trans (hv' g g' hγ hg').symm

/-- A `C¹` map that preserves orientation everywhere pulls every structure back: every structure
of the target has a pull-back by it. -/
theorem exists_isPullback {f : M → M'} (hc : ContMDiff I I' 1 f) (hf : o.Preserves o' f)
    (σ' : GeneralisedSpinStructure o' p₀' c) :
    ∃ σ : GeneralisedSpinStructure o p₀ c, IsPullback σ f σ' := by
  have hmem : ∀ p : OrientedFrameBundle o,
      IsOrientedFrame o' (f p.1.1, fun i => tangentMap I I' f (p.1.2 i)) := by
    rintro ⟨⟨x, v⟩, b, hb, hv⟩
    obtain ⟨A, hA, ho⟩ := hf x
    refine ⟨b.map A, ?_, fun i => ?_⟩
    · refine Eq.trans ?_ ho
      refine (Basis.orientation_map b A).trans ?_
      show _ = _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq) _
      rw [show o.toFun x = b.orientation from hb.symm,
        show finCongr A.finrank_eq = Equiv.refl (Fin (finrank ℝ E)) from Equiv.ext fun _ => rfl]
      erw [_root_.Orientation.reindex_refl]
      rfl
    · show tangentMap I I' f (v i) = _
      rw [show v i = ⟨x, b i⟩ from hv i, Basis.map_apply, hA]
      rfl
  let F : C(OrientedFrameBundle o, OrientedFrameBundle o') :=
    ⟨fun p => ⟨(f p.1.1, fun i => tangentMap I I' f (p.1.2 i)), hmem p⟩,
      ((hc.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_pi fun i => (hc.continuous_tangentMap le_rfl).comp
          ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩
  have : PathConnectedSpace (OrientedFrameBundle o') := ⟨⟨p₀'⟩, OrientedFrameBundle.joined⟩
  let q : Path (F p₀) p₀' := (PathConnectedSpace.joined (F p₀) p₀').somePath
  let ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* G :=
    σ'.1.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
      (FundamentalGroup.map F p₀))
  have key : ∀ (γ : C(Circle, OrientedFrameBundle o)) (g : FundamentalGroup _ p₀)
      (g' : FundamentalGroup _ p₀'), FundamentalGroup.RepresentsLoop g γ →
      FundamentalGroup.RepresentsLoop g' (F.comp γ) → ξ g = σ'.1 g' := fun γ g g' hg hg' =>
    FundamentalGroup.RepresentsLoop.map_eq σ'.1
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 (hg.map F)) hg'
  refine ⟨⟨ξ, fun p i j h g hg => ?_⟩, fun γ => ⟨F.comp γ, fun z => ⟨rfl, fun _ => rfl⟩, key γ⟩⟩
  have hrot : F.comp (OrientedFrameBundle.rotationLoop p i j h) =
      OrientedFrameBundle.rotationLoop (F p) i j h := by
    refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    have hv : ∀ l, mfderiv I I' f p.1.1 (OrientedFrameBundle.vec p l) =
        OrientedFrameBundle.vec (F p) l := fun l => by
      obtain ⟨b, -, hb⟩ := p.2
      show _ = (tangentMap I I' f (p.1.2 l)).2
      unfold OrientedFrameBundle.vec
      rw [hb l]
      rfl
    show tangentMap I I' f ⟨p.1.1, OrientedFrameBundle.rotatedVec p i j z k⟩ =
      ⟨f p.1.1, OrientedFrameBundle.rotatedVec (F p) i j z k⟩
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    show mfderiv I I' f p.1.1 (OrientedFrameBundle.rotatedVec p i j z k) = _
    unfold OrientedFrameBundle.rotatedVec
    rw [← hv i, ← hv j, ← hv k]
    split_ifs
    · exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
    · exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
    · rfl
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop p₀' (F.comp (OrientedFrameBundle.rotationLoop p i j h))
  rw [key _ g g' hg hg']
  exact σ'.2 (F p) i j h g' (hrot ▸ hg')

variable {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  [ConnectedSpace M''] {o'' : Orientation I'' M''} {p₀'' : OrientedFrameBundle o''}

/-- Pull-backs by differentiable maps compose. -/
theorem isPullback_comp {σ : GeneralisedSpinStructure o p₀ c}
    {σ' : GeneralisedSpinStructure o' p₀' c} {σ'' : GeneralisedSpinStructure o'' p₀'' c}
    {f : M → M'} {f' : M' → M''} (hf : MDifferentiable I I' f) (hf' : MDifferentiable I' I'' f')
    (hσ : IsPullback σ f σ') (hσ' : IsPullback σ' f' σ'') : IsPullback σ (f' ∘ f) σ'' := by
  intro γ
  obtain ⟨γ', hi, hv⟩ := hσ γ
  obtain ⟨γ'', hi', hv'⟩ := hσ' γ'
  refine ⟨γ'', fun z => ⟨(hi' z).1.trans (congrArg f' (hi z).1), fun i => ?_⟩, fun g g'' hg hg'' => ?_⟩
  · rw [(hi' z).2 i, (hi z).2 i, tangentMap_comp_at _ (hf' _) (hf _)]
  · haveI : PathConnectedSpace (OrientedFrameBundle o') := ⟨⟨p₀'⟩, OrientedFrameBundle.joined⟩
    obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop p₀' γ'
    exact (hv g g' hg hg').trans (hv' g' g'' hg' hg'')

end General

/-- Value.  On the plane, where a frame can be turned in two directions that are not homotopic,
there is a `(G, c)`-structure only if `c * c = 1`. -/
theorem mul_self_eq_one_plane : ∀ {G : Type} [CommGroup G] {c : G}
    (p₀ : OrientedFrameBundle (Orientation.euclidean 2)),
      GeneralisedSpinStructure (Orientation.euclidean 2) p₀ c → c * c = 1 := by
  intro G _ c p₀ σ
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  exact mul_self_eq_one σ ⟨0, by rw [hfin]; norm_num⟩ ⟨1, by rw [hfin]; norm_num⟩
    (fun h => absurd (congrArg Fin.val h) (by norm_num))

section SphereThree

attribute [local instance] connectedSpace_sphere

variable {G : Type*} [CommGroup G] {c : G}

/-- The three-sphere has exactly one `(G, c)`-structure when `c * c = 1`. -/
theorem natCard_sphere_three (hc : c * c = 1)
    (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    Nat.card (GeneralisedSpinStructure (sphereOrientation 3) p₀ c) = 1 := by
  classical
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  set i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨0, by rw [hfin]; norm_num⟩
  set j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨1, by rw [hfin]; norm_num⟩
  have hij : i ≠ j := fun h => absurd (congrArg Fin.val h) (by norm_num [i, j])
  obtain ⟨hsub, ⟨σ⟩⟩ :=
    Nat.card_eq_one_iff_unique.1 (SpinStructureB.natCard_sphere_three p₀)
  let φ : ℤˣ →* G :=
    { toFun := fun u => if u = 1 then 1 else c
      map_one' := if_pos rfl
      map_mul' := fun u v => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hc] }
  have hφ : φ (-1) = c := by simp [φ]
  have h2 := ClosedBall.natCard_fundamentalGroup_frameBundle_sphere_three p₀
  obtain ⟨g₀, hg₀⟩ := SpinStructureB.exists_representsLoop_rotationLoop p₀ i j hij
  obtain ⟨g₁, -, hg₁⟩ := (Nat.card_eq_two_iff'
    (1 : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀)).1 h2
  have hne : g₀ ≠ 1 := by
    intro h1
    have h := SpinStructureB.apply_eq_neg_one σ hg₀
    rw [h1, map_one] at h
    exact absurd h (by decide)
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun τ τ' => Subtype.ext (MonoidHom.ext fun g => ?_)⟩,
    ⟨⟨φ.comp σ.1, hφ ▸ isGeneralisedSpinClass_map (c := (-1 : ℤˣ)) φ σ⟩⟩⟩
  by_cases hg : g = 1
  · rw [hg, map_one, map_one]
  · rw [(hg₁ g hg).trans (hg₁ g₀ hne).symm, τ.2 p₀ i j hij g₀ hg₀, τ'.2 p₀ i j hij g₀ hg₀]

/-- The three-sphere has no `(G, c)`-structure when `c * c ≠ 1`. -/
theorem isEmpty_sphere_three (hc : c * c ≠ 1)
    (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    IsEmpty (GeneralisedSpinStructure (sphereOrientation 3) p₀ c) := by
  refine ⟨fun τ => ?_⟩
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨g, hg⟩ := exists_apply_eq τ ⟨0, by rw [hfin]; norm_num⟩ ⟨1, by rw [hfin]; norm_num⟩
    (fun h => absurd (congrArg Fin.val h) (by norm_num))
  have h2 : g ^ 2 = 1 := by
    have h := pow_card_eq_one' (x := g)
    rwa [ClosedBall.natCard_fundamentalGroup_frameBundle_sphere_three p₀] at h
  refine hc ?_
  rw [← hg, ← map_mul, ← pow_two, h2, map_one]

/-- Property.  On space a structure for `c = -1` is not the trivial homomorphism. -/
theorem ne_one_euclidean_three : ∀ (p₀ : OrientedFrameBundle (Orientation.euclidean 3))
      (σ : GeneralisedSpinStructure (Orientation.euclidean 3) p₀ (-1 : ℤˣ)), σ.1 ≠ 1 := by
  intro p₀ σ hσ
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  exact absurd ((isGeneralisedSpinClass_one_iff (p₀ := p₀) (c := (-1 : ℤˣ))
    ⟨0, by rw [hfin]; norm_num⟩ ⟨1, by rw [hfin]; norm_num⟩
    (fun h => absurd (congrArg Fin.val h) (by norm_num))).1 (hσ ▸ σ.2)) (by decide)

/-- Property.  On space the trivial class at any frame is the pull-back, by the identity, of the
trivial class at any other, the two frames over the same point or not. -/
theorem isPullback_id_trivial_euclidean_three :
    ∀ (p₀ p₁ : OrientedFrameBundle (Orientation.euclidean 3))
      (σ : GeneralisedSpinStructure (Orientation.euclidean 3) p₀ (1 : ℤˣ))
      (σ' : GeneralisedSpinStructure (Orientation.euclidean 3) p₁ (1 : ℤˣ)),
      σ.1 = 1 → σ'.1 = 1 → IsPullback σ id σ' :=
  fun _ _ _ _ => isPullback_id_trivial

/-- Value.  On the circle, which has two structures, the pull-back by the identity tells them
apart. -/
theorem eq_of_isPullback_id_circle : ∀ [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      (p₀ : OrientedFrameBundle (sphereOrientation 1))
      (σ σ' : GeneralisedSpinStructure (sphereOrientation 1) p₀ (-1 : ℤˣ)),
      IsPullback σ id σ' → σ = σ' :=
  fun _ σ σ' h => (isPullback_id_iff σ σ').1 h

/-- Value.  On space every structure has a pull-back by every translation, a map other than the
identity. -/
theorem exists_isPullback_translation_euclidean_three :
    ∀ (a : EuclideanSpace ℝ (Fin 3)) (p₀ p₁ : OrientedFrameBundle (Orientation.euclidean 3))
      (σ' : GeneralisedSpinStructure (Orientation.euclidean 3) p₁ (-1 : ℤˣ)),
      ∃ σ : GeneralisedSpinStructure (Orientation.euclidean 3) p₀ (-1 : ℤˣ),
        IsPullback σ (fun x => a + x) σ' := fun a _ _ σ' =>
  exists_isPullback (contDiff_const.add contDiff_id).contMDiff
    (Orientation.euclidean_preserves_add_left a) σ'

/-- Value.  The pull-back of any structure of the circle by the double covering is `1` on the
tangent loop, whose image winds twice. -/
theorem apply_circleClass_eq_one_of_isPullback_circleDouble :
    ∀ [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      (σ σ' : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) (-1 : ℤˣ)),
      IsPullback σ circleDouble σ' →
        σ.1 (FundamentalGroup.circleClass circleTangentLoop) = 1 := by
  intro _ σ σ' h
  rw [apply_circleClass_of_isPullback_circleDouble h, Int.units_mul_self]

/-- Value.  With any coefficients the pull-back by the double covering squares the value on the
tangent loop, and a covering of degree `n` raises it to the power `n`. -/
theorem apply_circleClass_eq_zpow_of_isPullback :
    ∀ [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)] {G : Type} [CommGroup G]
      {c : G} (n : ℤ) (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (∀ z : Circle, f (circlePoint z) = circlePoint (z ^ n)) →
        ∀ σ σ' : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) c,
          IsPullback σ f σ' →
            σ.1 (FundamentalGroup.circleClass circleTangentLoop) =
              σ'.1 (FundamentalGroup.circleClass circleTangentLoop) ^ n := by
  intro _ _ _ _ n f hf σ σ' h
  exact apply_circleClass_of_isPullback hf h

/-- Value.  The double covering changes a value: it pulls every structure back, and the structure
of the circle that is `-1` on the tangent loop, its own pull-back by the identity, is the pull-back
of none. -/
theorem exists_not_isPullback_circleDouble :
    ∀ [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)],
      (∀ σ' : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) (-1 : ℤˣ),
        ∃ σ : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) (-1 : ℤˣ),
          IsPullback σ circleDouble σ') ∧
      ∃ σ : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) (-1 : ℤˣ),
        IsPullback σ id σ ∧
          ∀ σ' : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) (-1 : ℤˣ),
            ¬ IsPullback σ circleDouble σ' := by
  intro _
  refine ⟨fun σ' => exists_isPullback (contMDiff_circleDouble.of_le (by simp)) preserves_circleDouble σ', ?_⟩
  let σ := (SpinStructureB.circleEquiv (circleTangentLoop 1)).symm (-1)
  have hσ : σ.1 (FundamentalGroup.circleClass circleTangentLoop) = -1 := by
    rw [← SpinStructureB.circleEquiv_apply, Equiv.apply_symm_apply]
  refine ⟨σ, (isPullback_id_iff σ σ).2 rfl, fun σ' h => ?_⟩
  exact absurd (hσ.symm.trans (apply_circleClass_eq_one_of_isPullback_circleDouble σ σ' h))
    (by decide)

/-- Non-example.  The reflection `x ↦ -x` of a space of odd dimension, which reverses the
orientation, pulls no structure back: the image of a positive frame is not positive. -/
theorem not_isPullback_neg_euclidean :
    ∀ n : ℕ, Odd n → ∀ (p₀ p₁ : OrientedFrameBundle (Orientation.euclidean n))
      (σ : GeneralisedSpinStructure (Orientation.euclidean n) p₀ (-1 : ℤˣ))
      (σ' : GeneralisedSpinStructure (Orientation.euclidean n) p₁ (-1 : ℤˣ)),
      ¬ IsPullback σ (fun x : EuclideanSpace ℝ (Fin n) => -x) σ' := by
  intro n hn p₀ p₁ σ σ' h
  obtain ⟨γ', hi, -⟩ := h (ContinuousMap.const Circle p₀)
  obtain ⟨b, hb, hv⟩ := p₀.2
  obtain ⟨b', hb', hv'⟩ := (γ' 1).2
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) := b
  let b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) := b'
  have hd : ∀ i, b₁ i = -b₀ i := fun i => by
    have h1 := congrArg Bundle.TotalSpace.snd ((hi 1).2 i)
    rw [hv' i] at h1
    refine h1.trans ?_
    show mfderiv (𝓡 n) (𝓡 n) (fun x : EuclideanSpace ℝ (Fin n) => -x) (p₀.1.2 i).1
      (p₀.1.2 i).2 = _
    rw [hv i, mfderiv_eq_fderiv]
    show fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => -x) p₀.1.1 (b₀ i) = _
    rw [fderiv_fun_neg, fderiv_fun_id]
    rfl
  have hmap : b₀.map (LinearEquiv.neg ℝ) = b₁ :=
    Basis.eq_of_apply_eq fun i => by rw [Basis.map_apply, hd]; rfl
  have ho : b₁.orientation = b₀.orientation := hb'.trans hb.symm
  have hdet : 0 < b₀.det b₁ := (Basis.orientation_eq_iff_det_pos b₀ b₁).1 ho.symm
  have hneg : b₀.det b₁ = -1 := by
    rw [← hmap, show ⇑(b₀.map (LinearEquiv.neg ℝ)) = (LinearEquiv.neg ℝ).toLinearMap ∘ b₀ from rfl,
      Basis.det_comp, Basis.det_self, mul_one,
      show (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] _).toLinearMap =
        (-1 : ℝ) • LinearMap.id from by ext; simp,
      LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, hn.neg_one_pow]
    norm_num
  linarith

end SphereThree

end Manifold.GeneralisedSpinStructure

end
