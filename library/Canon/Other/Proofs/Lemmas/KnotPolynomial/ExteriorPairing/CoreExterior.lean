import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.RadialShift
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.TubePairing
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.MapComp
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# The pairing on the complement of the core of a tube

The complement of the core of a positively embedded solid torus is pushed radially off a thinner
tube. Pairing with the coloured core there is the collar pairing on the shell about the core, and
a meridian of the core nearer to it than the rest of a link multiplies by its eigenvalue.

## Main results

* `Canon.KnotPolynomial.exteriorPairing_coreSkein`
* `Canon.KnotPolynomial.exteriorPairing_meridian`
-/

noncomputable section

open Set Function
open Canon.Skein (thickeningOrientation)
open Canon.Skein.Torus (threaded push)
open Canon.SolidTorus
open scoped Manifold ContDiff Topology

namespace Canon

namespace SkeinModule

variable {R : Type*} [CommRing R] {A : Rˣ}
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {o'' : ManifoldOrientation K P}

/-- Beside the empty link a union is the map of the first embedding. -/
lemma union₂_flip_mk_empty {f : M → P} {g : N → P} (hf : ContMDiff I K ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o o'' f) (hg : ContMDiff J K ∞ g) (hgi : Injective g)
    (hgo : IsOrientationPreserving o' o'' g) (hfg : Disjoint (range f) (range g)) :
    (union₂ R A hf hfi hfo hg hgi hgo hfg).flip (mk o' R A (FramedLink.emptyLink J N)) =
      map R A hf hfi hfo := by
  refine hom_ext fun L => ?_
  rw [LinearMap.flip_apply, union₂_mk, map_mk]
  refine mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have he :
      (FramedLink.emptyLink J N).support = ∅ := by simp [FramedLink.support, FramedLink.emptyLink]
  rw [FramedLink.support_union, FramedLink.support_map _ hg, he, image_empty, union_empty]

end SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}

namespace SolidTorus

/-- The points off the core of a tube. -/
def coreComplement (τ : Circle × ℂ → M) : TopologicalSpace.Opens M :=
  ⟨(closure (range fun z : Circle => τ (z, 0)))ᶜ, isClosed_closure.isOpen_compl⟩

lemma mem_coreComplement [T2Space M] (hτ : Continuous τ) {x : M} :
    x ∈ coreComplement τ ↔ x ∉ range fun z : Circle => τ (z, 0) := by
  show x ∉ closure _ ↔ _
  rw [(isCompact_range (by fun_prop : Continuous fun z : Circle => τ (z, 0))).isClosed.closure_eq]

lemma apply_mem_coreComplement [T2Space M] (hτ : Continuous τ) (hi : Injective τ) {p : Circle × ℂ}
    (hp : p.2 ≠ 0) : τ p ∈ coreComplement τ :=
  (mem_coreComplement hτ).2 fun ⟨_, e⟩ => hp (congrArg Prod.snd (hi e)).symm

/-- The shell moved by a profile and carried into the manifold. -/
def radialShell (τ : Circle × ℂ → M) (ρ : ℝ → ℝ) (q : Torus × openUnitInterval) : M :=
  τ (radialShift ρ (shell q))

variable {b : ℝ} {ρ : ℝ → ℝ} (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ in
lemma contMDiff_radialShell (h : IsRadialProfile b ρ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ (radialShell τ ρ) := fun q =>
  (hτ _).comp q ((contMDiffAt_radialShift h (shell_snd_ne_zero q)).comp q (contMDiff_shell q))

omit [TopologicalSpace M] in
include hi in
lemma radialShell_injective (h : IsRadialProfile b ρ) : Injective (radialShell τ ρ) := fun _ _ e =>
  shell_injective (radialShift_injOn h (shell_snd_ne_zero _) (shell_snd_ne_zero _) (hi e))

omit [I.Boundaryless] in
include hτ ho in
lemma isOrientationPreserving_radialShell (h : IsRadialProfile b ρ) :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation) o (radialShell τ ρ) :=
  fun q => by
    have hs := contMDiffAt_radialShift h (shell_snd_ne_zero q)
    exact PreservesOrientationAt.comp (ho _)
      ((preservesOrientationAt_radialShift h (shell_snd_ne_zero q)).comp
        (isOrientationPreserving_shell q) (hs.mdifferentiableAt (by simp))
        (contMDiff_shell.mdifferentiableAt (by simp)))
      (hτ.mdifferentiableAt (by simp))
      ((hs.comp q (contMDiff_shell q)).mdifferentiableAt (by simp))

/-- The distance of a point of a shifted shell from the core is a value of the profile. -/
lemma exists_norm_radialShift_shell (h : IsRadialProfile b ρ) (q : Torus × openUnitInterval) :
    ∃ r, 0 < r ∧ ‖(radialShift ρ (shell q)).2‖ = ρ r :=
  ⟨_, norm_pos_iff.2 (shell_snd_ne_zero q), norm_radialShift_snd h (shell_snd_ne_zero q)⟩

lemma lt_norm_radialShift_shell (h : IsRadialProfile b ρ) (q : Torus × openUnitInterval) :
    b < ‖(radialShift ρ (shell q)).2‖ := by
  obtain ⟨r, hr, e⟩ := exists_norm_radialShift_shell h q
  exact e ▸ h.lt r hr

open Classical in
/-- The radial push of the manifold off the thin tube about the core. -/
def pushMap (τ : Circle × ℂ → M) (x : M) : M :=
  if x ∈ range τ then τ (radialShift push (invFun τ x)) else x

omit [TopologicalSpace M] in
include hi in
lemma pushMap_apply (p : Circle × ℂ) : pushMap τ (τ p) = τ (radialShift push p) := by
  rw [pushMap, if_pos (mem_range_self p), leftInverse_invFun hi p]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- Off the closed tube of radius `13 / 5` the push is the identity nearby. -/
lemma pushMap_eventuallyEq_id [T2Space M] {x : M} (hx : x ∉ range τ) :
    pushMap τ =ᶠ[𝓝 x] id := by
  have hK : IsClosed (τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) (13 / 5))) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hx ⟨p, e⟩] with y hy
  by_cases hy' : y ∈ range τ
  · obtain ⟨p, rfl⟩ := hy'
    rw [pushMap_apply hi]
    refine congrArg τ (radialShift_eq_self (Skein.Torus.push_of_le ?_))
    by_contra hle
    exact hy ⟨p, ⟨trivial, mem_closedBall_zero_iff.2 (not_le.1 hle).le⟩, rfl⟩
  · rw [pushMap, if_neg hy', id]

include hτ hi ho in
/-- The push is smooth and preserves the orientation off the core. -/
lemma contMDiffAt_pushMap_and_preservesOrientationAt [T2Space M] {x : M}
    (hx : x ∈ coreComplement τ) :
    ContMDiffAt I I ∞ (pushMap τ) x ∧ PreservesOrientationAt o o (pushMap τ) x := by
  by_cases hxr : x ∈ range τ
  swap
  · exact ⟨contMDiffAt_id.congr_of_eventuallyEq (pushMap_eventuallyEq_id hτ hi hxr),
      (preservesOrientationAt_id x).congr (pushMap_eventuallyEq_id hτ hi hxr)⟩
  obtain ⟨p, rfl⟩ := hxr
  have hp : p.2 ≠ 0 := fun h => (mem_coreComplement hτ.continuous).1 hx
    ⟨p.1, by rw [← h]⟩
  obtain ⟨hopen, hinv⟩ := isOpen_range_and_contMDiffOn_invFun hτ hi fun q => (ho q).bijective
  have hinvx : ContMDiffAt I ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun τ) (τ p) :=
    hinv.contMDiffAt (hopen.mem_nhds (mem_range_self p))
  have hl := leftInverse_invFun hi p
  have he : pushMap τ =ᶠ[𝓝 (τ p)] τ ∘ radialShift push ∘ invFun τ := by
    filter_upwards [hopen.mem_nhds (mem_range_self p)] with y hy
    rw [pushMap, if_pos hy, comp_apply, comp_apply]
  have hs : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (radialShift push)
      (invFun τ (τ p)) := hl.symm ▸ contMDiffAt_radialShift isRadialProfile_push hp
  have hinvo : PreservesOrientationAt o orientation (invFun τ) (τ p) := by
    refine PreservesOrientationAt.of_comp_right (ho p) ?_ (hinvx.mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp))
    rw [invFun_comp hi]
    exact preservesOrientationAt_id p
  refine ⟨((hτ _).comp _ (hs.comp _ hinvx)).congr_of_eventuallyEq he,
    (PreservesOrientationAt.comp (ho _) (PreservesOrientationAt.comp ?_ hinvo
      (hs.mdifferentiableAt (by simp)) (hinvx.mdifferentiableAt (by simp)))
      (hτ.mdifferentiableAt (by simp)) ((hs.comp _ hinvx).mdifferentiableAt (by simp))).congr he⟩
  rw [hl]
  exact preservesOrientationAt_radialShift isRadialProfile_push hp

include hτ hi in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A pushed point is off the tube or far from the core. -/
lemma pushMap_cases [T2Space M] {x : M} (hx : x ∈ coreComplement τ) :
    (x ∉ range τ ∧ pushMap τ x = x) ∨
      ∃ p : Circle × ℂ, p.2 ≠ 0 ∧ τ p = x ∧ pushMap τ x = τ (radialShift push p) := by
  by_cases hxr : x ∈ range τ
  · obtain ⟨p, rfl⟩ := hxr
    exact .inr ⟨p, fun h => (mem_coreComplement hτ.continuous).1 hx ⟨p.1, by rw [← h]⟩, rfl,
      pushMap_apply hi p⟩
  · exact .inl ⟨hxr, by rw [pushMap, if_neg hxr]⟩

include hτ hi in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The push is injective off the core. -/
lemma pushMap_injOn [T2Space M] : InjOn (pushMap τ) (coreComplement τ : Set M) := by
  intro x hx y hy e
  rcases pushMap_cases hτ hi hx with ⟨hx', ex⟩ | ⟨p, hp, rfl, ex⟩ <;>
    rcases pushMap_cases hτ hi hy with ⟨hy', ey⟩ | ⟨q, hq, rfl, ey⟩ <;> rw [ex, ey] at e
  · exact e
  · exact absurd ⟨_, e.symm⟩ hx'
  · exact absurd ⟨_, e⟩ hy'
  · rw [radialShift_injOn isRadialProfile_push hp hq (hi e)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- A pushed point lies off the closed thin tube. -/
lemma pushMap_mem_outside [T2Space M] {x : M} (hx : x ∈ coreComplement τ) :
    pushMap τ x ∈ outside (τ ∘ tube) := fun h => by
  obtain ⟨z, ⟨-, hz⟩, e⟩ := KnotPolynomial.closure_range_comp_tube_subset hτ.continuous h
  rw [mem_closedBall_zero_iff] at hz
  rcases pushMap_cases hτ hi hx with ⟨hx', ex⟩ | ⟨p, hp, rfl, ex⟩ <;> rw [ex] at e
  · exact hx' ⟨z, e⟩
  · rw [hi e, norm_radialShift_snd isRadialProfile_push hp] at hz
    linarith [Skein.Torus.lt_push (norm_pos_iff.2 hp)]

/-- The push as a map of the complement of the core into the complement of the thin tube. -/
def pushOutside [T2Space M] (x : coreComplement τ) : outside (τ ∘ tube) :=
  ⟨pushMap τ x, pushMap_mem_outside hτ hi x.2⟩

include ho in
lemma contMDiff_pushOutside [T2Space M] : ContMDiff I I ∞ (pushOutside hτ hi) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 fun x =>
    (contMDiffAt_pushMap_and_preservesOrientationAt hτ hi ho x.2).1.comp x
      contMDiff_subtype_val.contMDiffAt

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
lemma pushOutside_injective [T2Space M] : Injective (pushOutside hτ hi) := fun x y e =>
  Subtype.ext (pushMap_injOn hτ hi x.2 y.2 (congrArg Subtype.val e))

include ho in
lemma isOrientationPreserving_pushOutside [T2Space M] :
    IsOrientationPreserving (o.restrict (coreComplement τ)) (o.restrict (outside (τ ∘ tube)))
      (pushOutside hτ hi) :=
  IsOrientationPreserving.codRestrict
    (fun x => (contMDiffAt_pushMap_and_preservesOrientationAt hτ hi ho x.2).1.comp x
      contMDiff_subtype_val.contMDiffAt)
    (fun x => (contMDiffAt_pushMap_and_preservesOrientationAt hτ hi ho x.2).2.comp
      (o.isOrientationPreserving_restrict _ x)
      ((contMDiffAt_pushMap_and_preservesOrientationAt hτ hi ho x.2).1.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- Points at a distance above `tubeProfile 1` from the core lie off the closed tube of the
tube. -/
lemma apply_mem_outside_tube [T2Space M] {p : Circle × ℂ} (hp : tubeProfile 1 < ‖p.2‖) :
    τ p ∈ outside ((τ ∘ tube) ∘ tube) := fun h => by
  have hsub : range ((τ ∘ tube) ∘ tube) ⊆
      τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) (tubeProfile 1)) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    by_cases hx : (tube x).2 = 0
    · rw [tube, hx, smul_zero, norm_zero]
      exact (isRadialProfile_tubeProfile.pos one_pos).le
    · rw [tube_eq_radialShift hx, norm_radialShift_snd isRadialProfile_tubeProfile hx]
      exact (isRadialProfile_tubeProfile.strictMonoOn (norm_pos_iff.2 hx) (mem_Ioi.2 one_pos)
        (norm_tube_snd_lt_one x)).le
  obtain ⟨z, ⟨-, hz⟩, e⟩ := closure_minimal hsub
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed h
  rw [hi e, mem_closedBall_zero_iff] at hz
  linarith

/-- A shifted shell inside the complement of the thinner tube. -/
def shellInto [T2Space M] (h : IsRadialProfile (tubeProfile 1) ρ) (q : Torus × openUnitInterval) :
    outside ((τ ∘ tube) ∘ tube) :=
  ⟨radialShell τ ρ q, apply_mem_outside_tube hτ hi (lt_norm_radialShift_shell h q)⟩

/-- A shifted shell about the core inside the complement of the core. -/
def coreShift [T2Space M] (h : IsRadialProfile b ρ) (q : Torus × openUnitInterval) :
    coreComplement τ :=
  ⟨radialShell τ ρ q, apply_mem_coreComplement hτ.continuous hi
    (norm_pos_iff.1 (h.nonneg.trans_lt (lt_norm_radialShift_shell h q)))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
lemma contMDiff_shellInto [T2Space M] (h : IsRadialProfile (tubeProfile 1) ρ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ (shellInto hτ hi h) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_radialShell hτ h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
lemma contMDiff_coreShift [T2Space M] (h : IsRadialProfile b ρ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ (coreShift hτ hi h) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_radialShell hτ h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
lemma shellInto_injective [T2Space M] (h : IsRadialProfile (tubeProfile 1) ρ) :
    Injective (shellInto hτ hi h) := fun _ _ e =>
  radialShell_injective hi h (congrArg Subtype.val e)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
lemma coreShift_injective [T2Space M] (h : IsRadialProfile b ρ) :
    Injective (coreShift hτ hi h) := fun _ _ e =>
  radialShell_injective hi h (congrArg Subtype.val e)

omit [I.Boundaryless] in
include ho in
lemma isOrientationPreserving_shellInto [T2Space M] (h : IsRadialProfile (tubeProfile 1) ρ) :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation)
      (o.restrict (outside ((τ ∘ tube) ∘ tube))) (shellInto hτ hi h) :=
  IsOrientationPreserving.codRestrict (contMDiff_radialShell hτ h)
    (isOrientationPreserving_radialShell hτ ho h) _ _

omit [I.Boundaryless] in
include ho in
lemma isOrientationPreserving_coreShift [T2Space M] (h : IsRadialProfile b ρ) :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation)
      (o.restrict (coreComplement τ)) (coreShift hτ hi h) :=
  IsOrientationPreserving.codRestrict (contMDiff_radialShell hτ h)
    (isOrientationPreserving_radialShell hτ ho h) _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- The blend of two profiles gives a smooth family of shifted shells. -/
lemma contMDiff_shellInto_blend [T2Space M] {ρ' : ℝ → ℝ} (h : IsRadialProfile (tubeProfile 1) ρ)
    (h' : IsRadialProfile (tubeProfile 1) ρ') :
    ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) I ∞
      fun z : ℝ × (Torus × openUnitInterval) => shellInto hτ hi (h.blend h' z.1) z.2 := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 fun z => ?_
  exact (hτ _).comp z ((contMDiffAt_radialShift_family (x := (z.1, shell z.2))
    (shell_snd_ne_zero z.2) (contDiffAt_blendProfile h h'
      (norm_pos_iff.2 (shell_snd_ne_zero z.2)))).comp
    (f := fun y : ℝ × (Torus × openUnitInterval) => (y.1, shell y.2)) z
      ((contMDiff_fst.prodMk (contMDiff_shell.comp contMDiff_snd)) z))

end SolidTorus

namespace KnotPolynomial

variable [T2Space M] {R : Type*} [CommRing R] {A : Rˣ}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation o τ) (G : SkeinModule o R A →ₗ[R] R)

/-- The push into the complement of the thinner tube. -/
def pushInto : coreComplement τ → outside ((τ ∘ tube) ∘ tube) :=
  thinInclusion (τ ∘ tube) ∘ pushOutside hτ hi

include ho in
lemma contMDiff_pushInto : ContMDiff I I ∞ (pushInto hτ hi) :=
  (contMDiff_thinInclusion _).comp (contMDiff_pushOutside hτ hi ho)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
lemma pushInto_injective : Injective (pushInto hτ hi) :=
  (thinInclusion_injective _).comp (pushOutside_injective hτ hi)

include ho in
lemma isOrientationPreserving_pushInto :
    IsOrientationPreserving (o.restrict (coreComplement τ))
      (o.restrict (outside ((τ ∘ tube) ∘ tube))) (pushInto hτ hi) := fun x =>
  PreservesOrientationAt.comp (isOrientationPreserving_thinInclusion _ _)
    (isOrientationPreserving_pushOutside hτ hi ho x)
    ((contMDiff_thinInclusion _).mdifferentiableAt (by simp))
    ((contMDiff_pushOutside hτ hi ho).mdifferentiableAt (by simp))

/-- The pairing of the complement of the core with its colours. -/
def exteriorPairing : SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R] ℤ → R :=
  tubePairing (hτ.comp contMDiff_tube) (hi.comp tube_injective)
      (isOrientationPreserving_comp_tube hτ ho) G ∘ₗ
    SkeinModule.map R A (contMDiff_pushInto hτ hi ho) (pushInto_injective hτ hi)
      (isOrientationPreserving_pushInto hτ hi ho)

/-- The skein of the shell about the core in the complement of the core. -/
def coreSkein : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule (o.restrict (coreComplement τ)) R A :=
  SkeinModule.map R A (contMDiff_coreShift hτ hi isRadialProfile_id)
    (coreShift_injective hτ hi isRadialProfile_id)
    (isOrientationPreserving_coreShift hτ hi ho isRadialProfile_id)

/-- The profile of the collar between the tubes. -/
lemma isRadialProfile_collar : IsRadialProfile (tubeProfile 1) (tubeProfile ∘ lowerProfile) := by
  have h := isRadialProfile_tubeProfile.comp isRadialProfile_lowerProfile
  exact ⟨(isRadialProfile_tubeProfile.pos one_pos).le, h.contDiffAt,
    fun r hr => isRadialProfile_tubeProfile.strictMonoOn (mem_Ioi.2 one_pos)
      (isRadialProfile_lowerProfile.pos hr) (isRadialProfile_lowerProfile.lt r hr), h.deriv_pos⟩

lemma collar_lt_one (r : ℝ) : (tubeProfile ∘ lowerProfile) r < 1 := tubeProfile_lt_one _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The collar of the thin tube is a shifted shell. -/
lemma collar_eq_shellInto :
    collar (hτ.comp contMDiff_tube) (hi.comp tube_injective) =
      shellInto hτ hi isRadialProfile_collar := by
  funext q
  refine Subtype.ext (congrArg τ ?_)
  rw [shell_lower_eq_radialShift, tube_eq_radialShift
    (radialShift_snd_ne_zero isRadialProfile_lowerProfile (shell_snd_ne_zero q)),
    radialShift_comp isRadialProfile_lowerProfile _ (shell_snd_ne_zero q)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The push of a shifted shell is a shifted shell. -/
lemma pushInto_coreShift {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ) :
    pushInto hτ hi ∘ coreShift hτ hi h = shellInto hτ hi
      ((isRadialProfile_push.comp h).mono
      (isRadialProfile_tubeProfile.pos one_pos).le ((tubeProfile_lt_one 1).le.trans (by
          norm_num))) := by
  funext q
  refine Subtype.ext ((pushMap_apply hi _).trans (congrArg τ ?_))
  exact radialShift_comp h _ (shell_snd_ne_zero q)

/-- A skein of the collar beside one outside the thin tube, with none of the first, is the second
pushed in. -/
lemma collarUnion_one (L : FramedLink I (coreComplement τ)) :
    collarUnion (hτ.comp contMDiff_tube) (hi.comp tube_injective)
        (isOrientationPreserving_comp_tube hτ ho) (1 : SkeinAlgebra Skein.Torus.orientation R A)
        (SkeinModule.map R A (contMDiff_pushOutside hτ hi ho) (pushOutside_injective hτ hi)
          (isOrientationPreserving_pushOutside hτ hi ho) (SkeinModule.mk _ R A L)) =
      SkeinModule.map R A (contMDiff_pushInto hτ hi ho) (pushInto_injective hτ hi)
        (isOrientationPreserving_pushInto hτ hi ho) (SkeinModule.mk _ R A L) := by
  rw [SkeinModule.map_mk, SkeinModule.map_mk]
  change SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
    (SkeinModule.mk _ R A _) = _
  rw [SkeinModule.union₂_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have he : (FramedLink.emptyLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (Torus × openUnitInterval)).support = ∅ := by simp [FramedLink.support, FramedLink.emptyLink]
  simp only [FramedLink.support_union, FramedLink.support_map, he, image_empty, empty_union,
    image_image]
  exact image_congr fun v _ => (tangentMap_comp_at v
    ((contMDiff_thinInclusion _).mdifferentiableAt (by simp))
    ((contMDiff_pushOutside hτ hi ho).mdifferentiableAt (by simp))).symm

/-- On the shell about the core the pairing is the collar pairing of the tube. -/
theorem exteriorPairing_coreSkein (y : SkeinAlgebra Skein.Torus.orientation R A) :
    exteriorPairing hτ hi ho G (coreSkein hτ hi ho y) =
      collarPairing (G ∘ₗ SkeinModule.map R A (hτ.comp contMDiff_tube) (hi.comp tube_injective)
        (isOrientationPreserving_comp_tube hτ ho)) y := by
  have hp : IsRadialProfile (tubeProfile 1) (push ∘ id) :=
    (isRadialProfile_push.comp isRadialProfile_id).mono
      (isRadialProfile_tubeProfile.pos one_pos).le ((tubeProfile_lt_one 1).le.trans (by norm_num))
  refine (congrArg (tubePairing (hτ.comp contMDiff_tube) (hi.comp tube_injective)
    (isOrientationPreserving_comp_tube hτ ho) G)
    (SkeinModule.map_map_apply (pushInto_coreShift hτ hi isRadialProfile_id).symm
      (contMDiff_coreShift hτ hi isRadialProfile_id) (coreShift_injective hτ hi isRadialProfile_id)
      (isOrientationPreserving_coreShift hτ hi ho isRadialProfile_id)
      (contMDiff_pushInto hτ hi ho) (pushInto_injective hτ hi)
      (isOrientationPreserving_pushInto hτ hi ho)
      (contMDiff_shellInto hτ hi hp) (shellInto_injective hτ hi hp)
      (isOrientationPreserving_shellInto hτ hi ho hp) y)).trans ?_
  have hfam := SkeinModule.map_eq_of_family (R := R) (A := A)
    (o := thickeningOrientation Skein.Torus.orientation)
    (o' := o.restrict (outside ((τ ∘ tube) ∘ tube)))
    (g := fun s => shellInto hτ hi (hp.blend isRadialProfile_collar s))
    (contMDiff_shellInto_blend hτ hi hp isRadialProfile_collar)
    (fun s => shellInto_injective hτ hi _)
    (fun s => (isOrientationPreserving_shellInto hτ hi ho
      (hp.blend isRadialProfile_collar s)).injective_mfderiv)
    (f₀ := shellInto hτ hi hp) (f₁ := collar (hτ.comp contMDiff_tube) (hi.comp tube_injective))
    (funext fun q => Subtype.ext (by simp [shellInto, blendProfile_zero]))
    ((funext fun q => Subtype.ext (by simp [shellInto, blendProfile_one])).trans
      (collar_eq_shellInto hτ hi).symm)
    (contMDiff_shellInto hτ hi hp) (contMDiff_collar _ _) (shellInto_injective hτ hi hp)
    (collar_injective _ _) (isOrientationPreserving_shellInto hτ hi ho hp)
    (isOrientationPreserving_collar _ _ (isOrientationPreserving_comp_tube hτ ho))
  refine (congrArg (tubePairing _ _ _ G) (LinearMap.congr_fun hfam y)).trans ?_
  have hemp : SkeinModule.map R A (contMDiff_collar (hτ.comp contMDiff_tube)
        (hi.comp tube_injective)) (collar_injective _ _)
        (isOrientationPreserving_collar _ _ (isOrientationPreserving_comp_tube hτ ho)) y =
      collarUnion (hτ.comp contMDiff_tube) (hi.comp tube_injective)
        (isOrientationPreserving_comp_tube hτ ho) y
        (SkeinModule.mk _ R A (FramedLink.emptyLink I (outside (τ ∘ tube)))) :=
    (LinearMap.congr_fun (SkeinModule.union₂_flip_mk_empty _ _ _ _ _ _ _) y).symm
  refine (congrArg (tubePairing _ _ _ G) hemp).trans ((tubePairing_collarUnion _ _ _ G y _).trans
      ?_)
  refine congrArg (fun F => collarPairing F y) ?_
  exact congrArg (G.comp ·) (SkeinModule.union₂_flip_mk_empty _ _ _ _ _ _ _)

/-- The meridian curve of the thickened torus with its flat framing. -/
abbrev meridianFlat :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
  (Skein.Torus.curve 1 0 1 isCoprime_one_right).flatLift

/-- The meridian of the core at a distance below `ε`. -/
def coreMeridian {ε : ℝ} (hε : 0 < ε) : FramedLink I (coreComplement τ) :=
  meridianFlat.map (contMDiff_coreShift hτ hi (isRadialProfile_tubeProfile.const_mul hε))
    (coreShift_injective hτ hi _)
    (isOrientationPreserving_coreShift hτ hi ho _).injective_mfderiv

/-- A meridian nearer to the core than a link multiplies its pairing by the eigenvalue. -/
theorem exteriorPairing_meridian {L U : FramedLink I (coreComplement τ)} {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ p : Circle × ℂ, ‖p.2‖ ≤ ε → τ p ∉ Subtype.val '' L.image)
    (hU : (coreMeridian hτ hi ho hε).IsDisjointUnion L U) (n : ℤ) :
    exteriorPairing hτ hi ho G (SkeinModule.mk _ R A U) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) *
        exteriorPairing hτ hi ho G (SkeinModule.mk _ R A L) n := by
  set hτ' := hτ.comp contMDiff_tube
  set hi' := hi.comp tube_injective
  set ho' := isOrientationPreserving_comp_tube hτ ho
  set s := SkeinModule.map R A (contMDiff_pushOutside hτ hi ho) (pushOutside_injective hτ hi)
    (isOrientationPreserving_pushOutside hτ hi ho) (SkeinModule.mk _ R A L)
  have hpe : IsRadialProfile (tubeProfile 1) (push ∘ fun r => ε * tubeProfile r) :=
    (isRadialProfile_push.comp (isRadialProfile_tubeProfile.const_mul hε)).mono
      (isRadialProfile_tubeProfile.pos one_pos).le ((tubeProfile_lt_one 1).le.trans (by norm_num))
  have hkey : SkeinModule.map R A (contMDiff_pushInto hτ hi ho) (pushInto_injective hτ hi)
      (isOrientationPreserving_pushInto hτ hi ho) (SkeinModule.mk _ R A U) =
      collarUnion hτ' hi' ho' (threaded A 0 1) s := by
    have hd : ∀ t, Disjoint (shellInto hτ hi (hpe.blend isRadialProfile_collar t) ''
        meridianFlat.image) (pushInto hτ hi '' L.image) := fun t => by
      refine disjoint_left.2 ?_
      rintro _ ⟨q, -, rfl⟩ ⟨x, hxL, e⟩
      have e' : pushMap τ x = radialShell τ (fun r => blendProfile _ _ (t, r)) q :=
        congrArg Subtype.val e
      obtain ⟨r, hr, hn⟩ := exists_norm_radialShift_shell (hpe.blend isRadialProfile_collar t) q
      have hlt : ‖(radialShift (fun r => blendProfile (push ∘ fun r => ε * tubeProfile r)
          (tubeProfile ∘ lowerProfile) (t, r)) (shell q)).2‖ < push ε := by
        rw [hn]
        have h1 : push (ε * tubeProfile r) < push ε := Skein.Torus.strictMono_push
          ((mul_lt_iff_lt_one_right hε).2 (tubeProfile_lt_one r))
        have h2 : (tubeProfile ∘ lowerProfile) r < push ε :=
          (collar_lt_one r).trans (by linarith [Skein.Torus.lt_push hε])
        have hw0 := Real.smoothTransition.nonneg t
        have hw1 := Real.smoothTransition.le_one t
        refine lt_of_le_of_lt ?_ (max_lt h1 h2)
        simp only [blendProfile, comp_apply]
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left (push (ε * tubeProfile r))
            (tubeProfile (lowerProfile r))) (sub_nonneg.2 hw1),
          mul_le_mul_of_nonneg_left (le_max_right (push (ε * tubeProfile r))
            (tubeProfile (lowerProfile r))) hw0]
      rcases pushMap_cases hτ hi x.2 with ⟨hx', ex⟩ | ⟨p, hp, hpx, ex⟩ <;> rw [ex] at e'
      · exact hx' ⟨_, e'.symm⟩
      · rw [← hi e', norm_radialShift_snd isRadialProfile_push hp,
          Skein.Torus.strictMono_push.lt_iff_lt] at hlt
        exact hL p hlt.le ⟨x, hxL, hpx.symm⟩
    rw [SkeinModule.map_mk, Skein.Torus.threaded_of_isCoprime A 0 1 isCoprime_one_right]
    change _ = SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A meridianFlat)
      (SkeinModule.map R A _ _ _ (SkeinModule.mk _ R A L))
    rw [SkeinModule.map_mk, SkeinModule.union₂_mk]
    have hends : ∀ (f : Torus × openUnitInterval → outside ((τ ∘ tube) ∘ tube))
        (hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ f) (hfi : Injective f)
        (hfd : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f x)) (t : ℝ),
        shellInto hτ hi (hpe.blend isRadialProfile_collar t) = f →
        Disjoint (meridianFlat.map hf hfi hfd).image
          (L.map (contMDiff_pushInto hτ hi ho) (pushInto_injective hτ hi)
            (isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv).image := by
      rintro _ hf hfi hfd t rfl
      rw [FramedLink.image_map, FramedLink.image_map]
      exact hd t
    have e0 : shellInto hτ hi (hpe.blend isRadialProfile_collar 0) = shellInto hτ hi hpe :=
      funext fun q => Subtype.ext (by simp [shellInto, blendProfile_zero])
    have e1 : shellInto hτ hi (hpe.blend isRadialProfile_collar 1) = collar hτ' hi' :=
      (funext fun q => Subtype.ext (by simp [shellInto, blendProfile_one])).trans
        (collar_eq_shellInto hτ hi).symm
    have hiso := FramedLink.isIsotopic_union_families meridianFlat L
      (g := fun t => shellInto hτ hi (hpe.blend isRadialProfile_collar t))
      (g' := fun _ => pushInto hτ hi)
      (contMDiff_shellInto_blend hτ hi hpe isRadialProfile_collar)
      ((contMDiff_pushInto hτ hi ho).comp contMDiff_snd)
      (fun t => shellInto_injective hτ hi _) (fun _ => pushInto_injective hτ hi)
      (fun t => (isOrientationPreserving_shellInto hτ hi ho _).injective_mfderiv)
      (fun _ => (isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv) hd e0 e1 rfl rfl
      (hf₀ := contMDiff_shellInto hτ hi hpe) (hi₀ := shellInto_injective hτ hi hpe)
      (hd₀ := (isOrientationPreserving_shellInto hτ hi ho hpe).injective_mfderiv)
      (hf₁ := contMDiff_collar hτ' hi') (hi₁ := collar_injective hτ' hi')
      (hd₁ := (isOrientationPreserving_collar hτ' hi' ho').injective_mfderiv)
      (hf₀' := contMDiff_pushInto hτ hi ho) (hi₀' := pushInto_injective hτ hi)
      (hd₀' := (isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv)
      (hf₁' := contMDiff_pushInto hτ hi ho) (hi₁' := pushInto_injective hτ hi)
      (hd₁' := (isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv)
      (hends _ _ _ _ 0 e0) (hends _ _ _ _ 1 e1)
    refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
      (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ hiso
        (FramedLink.isIsotopic_of_support_eq ?_)))
    · simp only [FramedLink.support_union, FramedLink.support_map, hU.2, coreMeridian, image_union,
        image_image]
      congr 1
      refine image_congr fun v _ => ?_
      rw [← tangentMap_comp_at v ((contMDiff_pushInto hτ hi ho).mdifferentiableAt (by simp))
        ((contMDiff_coreShift hτ hi _).mdifferentiableAt (by simp)), pushInto_coreShift]
    · simp only [FramedLink.support_union, FramedLink.support_map, image_image]
      congr 1
      exact image_congr fun v _ => tangentMap_comp_at v
        ((contMDiff_thinInclusion _).mdifferentiableAt (by simp))
        ((contMDiff_pushOutside hτ hi ho).mdifferentiableAt (by simp))
  have hone : SkeinModule.map R A (contMDiff_pushInto hτ hi ho) (pushInto_injective hτ hi)
      (isOrientationPreserving_pushInto hτ hi ho) (SkeinModule.mk _ R A L) =
      collarUnion hτ' hi' ho' 1 s := (collarUnion_one hτ hi ho L).symm
  rw [exteriorPairing, LinearMap.comp_apply, LinearMap.comp_apply, hkey, hone]
  exact tubePairing_collarUnion_meridian hτ' hi' ho' G s n

end KnotPolynomial

end Canon

end
