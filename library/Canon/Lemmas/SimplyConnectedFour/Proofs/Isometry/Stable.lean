/-
The Wall group of diffeomorphisms of a stabilised four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Main
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.Planes
import Canon.Lemmas.SimplyConnectedFour.Isometry.WallGroup
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The isometries of diffeomorphisms of a stabilised manifold

Each sum with `S² × S²` adds a hyperbolic pair of exchanged classes, orthogonal to the others.
Two pairs give all transvections and, with the isometries of the last plane, a Wall group; in odd
form the last sum is one with two projective planes, whose conjugations are reflections.

## Main results

* `IntegralForm.exists_exchangedSystem`: the pairs of a stabilisation.
* `IntegralForm.isWallGroup_diffeoIsometries`: the Wall group.
* `IntegralForm.exists_hasReflections`: the reflections in odd form.
-/

open Set Function Manifold
open HandleCalculus HandleCalculus.Wall
open BordismB (IsInteriorSum IsSphereProductSum IsStabilisation)
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff

noncomputable section

namespace IntegralForm

/-- The complex orientation of the projective plane. -/
private abbrev oP : Manifold.Orientation (𝓡 4) ProjectivePlane := ProjectivePlane.orientation

variable {X W : ClosedFour} {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}

/-- **The pairs of a stabilisation**: `n` orthogonal pairs of exchanged classes, and their
orthogonal embeds into the classes of the manifold stabilised. -/
theorem exists_exchangedSystem [SimplyConnectedSpace X.carrier] : ∀ {n : ℕ} {W : ClosedFour}
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}, IsStabilisation n X W →
    IsHomologyIntersectionForm W.orientation Q →
    ∃ (a b : Fin n → Classes W) (f : Classes W →ₗ[ℤ] Classes X),
      IsSystem (classesForm Q) ⊤ a b ∧
      (∀ i, IsExchangedClass W (a i) ∧ IsExchangedClass W (b i)) ∧
      ∀ z ∈ perp (classesForm Q) (range a ∪ range b), f z = 0 → z = 0
  | 0, W, Q, h, hQ => by
    obtain ⟨φ, -, -⟩ := BordismB.exists_boundary_fix (show X.Equiv W from h)
    refine ⟨Fin.elim0, Fin.elim0, (((classesEquiv X).toAddMonoidHom.comp
      (push₂ (⟨φ.symm, φ.symm.continuous⟩ : C(W.carrier, X.carrier))).toAddMonoidHom).comp
        (classesEquiv W).symm.toAddMonoidHom).toIntLinearMap,
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun z _ hz => ?_⟩
    obtain ⟨x, rfl⟩ := (classesEquiv W).surjective z
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, LinearMap.toAddMonoidHom_coe] at hz
    have hx : push₂ (⟨φ.symm, φ.symm.continuous⟩ : C(W.carrier, X.carrier)) x = 0 :=
      (map_eq_zero_iff _ (classesEquiv X).injective).1 hz
    have h' := congrArg (push₂ (⟨φ, φ.continuous⟩ : C(X.carrier, W.carrier))) hx
    rw [push₂_comp, map_zero, show (⟨φ, φ.continuous⟩ : C(X.carrier, W.carrier)).comp
      ⟨φ.symm, φ.symm.continuous⟩ = ContinuousMap.id _ from
        ContinuousMap.ext fun p => φ.apply_symm_apply p, push₂_id] at h'
    rw [h', map_zero]
  | n + 1, W, Q, ⟨V, hV, S, ψ, hψ, hs⟩, hQ => by
    have := simplyConnectedSpace_stabilisation hV
    obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_form V.orientation
    obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
    have := simplyConnectedSpace_of_sphereProduct ψ
    obtain ⟨a, b, f, hab, hexc, hf⟩ := exists_exchangedSystem hV hQ₀
    obtain ⟨o, i₁, i₂, j₁, j₂, hd, Φ, u, w, hΦ, hΦ₁, hp, hu, hw, hgen, -⟩ :=
      exists_lastPlane ψ hψ hs hQ₀ hP hQ
    let ι : Classes V → Classes W := fun c => classesEquiv W (Φ.symm ((classesEquiv V).symm c, 0))
    have hlast : ∀ c, ∀ v : H₂ S.carrier,
        classesForm Q (ι c) (classesEquiv W (Φ.symm (0, v))) = 0 ∧
          classesForm Q (classesEquiv W (Φ.symm (0, v))) (ι c) = 0 := fun c v => by
      simp [ι, hΦ]
    have hι : ∀ c c', classesForm Q (ι c) (ι c') = classesForm Q₀ c c' := fun c c' => by
      obtain ⟨x, rfl⟩ := (classesEquiv V).surjective c
      obtain ⟨y, rfl⟩ := (classesEquiv V).surjective c'
      simp [ι, hΦ]
    let fst' : Classes W →ₗ[ℤ] Classes V := (((classesEquiv V).toAddMonoidHom.comp
      (AddMonoidHom.fst _ _)).comp (Φ.toAddEquiv.toAddMonoidHom.comp
        (classesEquiv W).symm.toAddMonoidHom)).toIntLinearMap
    refine ⟨Fin.snoc (ι ∘ a) (classesEquiv W (Φ.symm (0, u))),
      Fin.snoc (ι ∘ b) (classesEquiv W (Φ.symm (0, w))), f.comp fst', ⟨fun i => ?_,
        fun _ => ⟨trivial, trivial⟩, fun i j hij => ?_⟩, fun i => ?_, fun z hz hfz => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hp
      | cast i =>
        simp only [Fin.snoc_castSucc, comp_apply]
        exact ⟨(hι _ _).trans (hab.pair i).left, (hι _ _).trans (hab.pair i).right,
          (hι _ _).trans (hab.pair i).pairing⟩
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simp [(hlast _ _).2]
      | cast i =>
        induction j using Fin.lastCases with
        | last => simp [(hlast _ _).1]
        | cast j =>
          simpa [hι] using hab.orth i j fun e => hij (congrArg Fin.castSucc e)
    · induction i using Fin.lastCases with
      | last => simpa using ⟨hu, hw⟩
      | cast i =>
        simpa [ι] using ⟨exists_liftedClass ψ hψ hd Φ hΦ₁ (hexc i).1,
          exists_liftedClass ψ hψ hd Φ hΦ₁ (hexc i).2⟩
    · obtain ⟨x, rfl⟩ := (classesEquiv W).surjective z
      have hzp := mem_perp_system.1 hz
      have h2 : (Φ x).2 = 0 := by
        obtain ⟨h₁, h₂⟩ := hzp (Fin.last n)
        simp [hΦ] at h₁ h₂
        refine form_injective hP (LinearMap.ext fun y => ?_)
        obtain ⟨k, l, rfl⟩ := hgen y
        simp [h₁, h₂]
      have h1 : classesEquiv V (Φ x).1 = 0 := by
        refine hf _ (mem_perp_system.2 fun i => ?_) (by simpa [fst'] using hfz)
        obtain ⟨h₁, h₂⟩ := hzp i.castSucc
        obtain ⟨p, hp'⟩ := (classesEquiv V).surjective (a i)
        obtain ⟨q, hq'⟩ := (classesEquiv V).surjective (b i)
        rw [← hp', ← hq']
        simp [ι, hΦ, ← hp', ← hq'] at h₁ h₂ ⊢
        exact ⟨h₁, h₂⟩
      have h1' : (Φ x).1 = 0 := by simpa using h1
      rw [(map_eq_zero_iff _ Φ.injective).1 (Prod.ext h1' h2), map_zero]

/-- The spherical classes of a simply connected manifold. -/
theorem hasSphericalClasses_of_simplyConnected [SimplyConnectedSpace W.carrier] :
    HasSphericalClasses W :=
  (isPlanesStable_of_simplyConnected (X := W)).exists_planes.1

/-- **The isometries of diffeomorphisms of a twice stabilised manifold form a Wall group.** -/
theorem isWallGroup_diffeoIsometries [SimplyConnectedSpace X.carrier] {n : ℕ}
    (h : IsStabilisation (n + 2) X W) (hQ : IsHomologyIntersectionForm W.orientation Q) :
    IsWallGroup (classesForm Q) (diffeoIsometries W) := by
  have := simplyConnectedSpace_stabilisation h
  have hsph := hasSphericalClasses_of_simplyConnected (W := W)
  have hB := classesForm_isSymm hQ
  have hG := diffeoIsometries_le (N := W) hQ
  obtain ⟨a, b, -, hab, hexc, -⟩ := exists_exchangedSystem h hQ
  have htr : ∀ i, HasTransvections (classesForm Q) (diffeoIsometries W) ⊤ (a i) ∧
      HasTransvections (classesForm Q) (diffeoIsometries W) ⊤ (b i) := fun i =>
    ⟨hasTransvections_of_isExchangedClass hsph hQ (hab.pair i) (hexc i).1,
      hasTransvections_of_isExchangedClass hsph hQ ((hab.pair i).symm hB) (hexc i).2⟩
  have hne : (0 : Fin (n + 2)) ≠ 1 := by simp
  have T : TwoPlanes (classesForm Q) (diffeoIsometries W) ⊤ (a 0) (b 0) (a 1) (b 1) :=
    ⟨hab.pair 0, hab.pair 1, (hab.orth 0 1 hne).1, (hab.orth 0 1 hne).2.1, (hab.orth 0 1 hne).2.2.1,
      (hab.orth 0 1 hne).2.2.2, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, htr 0, htr 1⟩
  refine ⟨hG, fun hp => ?_, fun {u w} hp g hg hfix => ?_⟩
  · obtain ⟨k, hk, -, hku, -⟩ := T.exists_map_pair hB hG trivial trivial hp
    exact hasTransvections_of_map hG hk (fun _ _ => trivial) (hku ▸ T.trans.1)
  · obtain ⟨V, hV, S, ψ, hψ, hs⟩ := h
    have := simplyConnectedSpace_stabilisation hV
    obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_form V.orientation
    obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
    obtain ⟨o, i₁, i₂, j₁, j₂, hd, Φ, u₀, w₀, -, -, hp₀, -, -, -, hplane⟩ :=
      exists_lastPlane ψ hψ hs hQ₀ hP hQ
    obtain ⟨k₁, hk₁, -, hk₁u, hk₁w⟩ := T.exists_map_pair hB hG trivial trivial hp
    obtain ⟨k₂, hk₂, -, hk₂u, hk₂w⟩ := T.exists_map_pair hB hG trivial trivial hp₀
    set k := k₂⁻¹ * k₁
    have hk : k ∈ diffeoIsometries W := mul_mem (inv_mem hk₂) hk₁
    have hku : k u = classesEquiv W (Φ.symm (0, u₀)) := by
      show k₂.symm (k₁ u) = _
      rw [hk₁u, ← hk₂u, k₂.symm_apply_apply]
    have hkw : k w = classesEquiv W (Φ.symm (0, w₀)) := by
      show k₂.symm (k₁ w) = _
      rw [hk₁w, ← hk₂w, k₂.symm_apply_apply]
    suffices k * g * k⁻¹ ∈ diffeoIsometries W by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hk) this) hk
    refine hplane _ (mul_mem (mul_mem (hG hk) hg) (inv_mem (hG hk))) fun z hzu hzw => ?_
    obtain ⟨y, rfl⟩ := k.surjective z
    rw [← hku, hG hk] at hzu
    rw [← hkw, hG hk] at hzw
    show k (g (k.symm (k y))) = k y
    rw [k.symm_apply_apply, hfix y hzu hzw]

/-- An isometry fixing the orthogonal of a vector of square `±1` keeps it up to sign. -/
theorem eq_or_eq_neg_of_fixes {V : Type*} [AddCommGroup V] {B : LinearMap.BilinForm ℤ V}
    (hB : B.IsSymm) (hU : Bijective fun x => B x) {q : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hqq : B q q = ε) {g : V ≃ₗ[ℤ] V} (hg : g ∈ isometries B)
    (hfix : ∀ z, B z q = 0 → g z = z) : g q = q ∨ g q = -q := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  set m := ε * B (g q) q with hm
  have hgq : g q = m • q := sub_eq_zero.1 (eq_zero_of_forall hU fun y => by
    have hz : B (y - (ε * B y q) • q) q = 0 := by simp [hqq, mul_right_comm, hεε]
    have hvz : B (g q) (y - (ε * B y q) • q) = 0 := by
      rw [← hfix _ hz, hg, hB.eq]
      exact hz
    simp [hm, hB.eq q y] at hvz ⊢
    linear_combination hvz)
  have hmm : m * m = 1 := by
    have h := hg q q
    rw [hgq] at h
    simp [hqq] at h
    linear_combination ε * h - (m * m - 1) * hεε
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with h | h <;> simp [hgq, h]

/-- **The reflections of an odd stabilised manifold**, in vectors of one square `±1`. -/
theorem exists_hasReflections [SimplyConnectedSpace X.carrier] {n : ℕ}
    (h : IsStabilisation (n + 2) X W) (hQ : IsHomologyIntersectionForm W.orientation Q)
    (hodd : ∃ x, Odd (classesForm Q x x)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ HasReflections (classesForm Q) (diffeoIsometries W) ε := by
  have := simplyConnectedSpace_stabilisation h
  have hW := isWallGroup_diffeoIsometries h hQ
  have hB := classesForm_isSymm hQ
  have hG := diffeoIsometries_le (N := W) hQ
  have hU := classesForm_bijective hQ
  obtain ⟨a, b, -, hab, -, -⟩ := exists_exchangedSystem h hQ
  have T := hW.twoPlanes hB hab (i := 0) (j := 1) (by simp)
  obtain ⟨Y, hY, hs⟩ := h
  have := simplyConnectedSpace_stabilisation hY
  obtain ⟨x₀, hx₀⟩ := hodd
  obtain ⟨x₀', rfl⟩ := (classesEquiv W).surjective x₀
  have hYodd : ¬ HasEvenForm Y := fun hev => by
    have := (hev.sphereProductSum hs) Q hQ x₀'
    simp only [classesForm_apply] at hx₀
    exact (Int.not_even_iff_odd.2 hx₀) this
  -- the last sum is one with two planes
  obtain ⟨U, ⟨U₀, hU₀, hs₁⟩, U', hU', hs₂⟩ :=
    planesSum_of_sphereProductSum hYodd hasSphericalClasses_of_simplyConnected hs
  have := simplyConnectedSpace_projectivePlaneSums hU₀
  have := simplyConnectedSpace_projectivePlaneModel oP
  have := simplyConnectedSpace_projectivePlaneModel (-oP)
  have := simplyConnectedSpace_interiorSum (isProjectivePlaneSum_iff.1 hs₁)
  have hU'odd : ¬ HasEvenForm U' := fun hev =>
    not_hasEvenForm_of_sum (isProjectivePlaneSum_iff.1 hs₁) (Or.inr not_hasEvenForm_plane)
      (hev.congr (FormsIsometric.of_equiv hU').symm)
  have := simplyConnectedSpace_projectivePlaneSums (n := 0) hU'
  obtain ⟨P, q₀, ε, hP, hε, hqq, hgen⟩ :=
    exists_unit_generator (hasDiagForm_plane (-oP) (Or.inr rfl))
  obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_form U'.orientation
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := (isProjectivePlaneSum_iff.1 hs₂).exists_sumData
  obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ :=
    exists_sumData_formEquiv hd hQ₀ hP hQ (form_injective hQ₀) (form_injective hP)
  obtain ⟨ψ, hψ, hψx⟩ := exists_diffeomorph_projectivePlane_neg
    (BordismB.projectivePlaneModelDiffeo (-oP)) (BordismB.preserves_projectivePlaneModelDiffeo _)
  obtain ⟨φ, hφ, hφz⟩ := exists_rightDiffeo hd Φ hΦ₁ hΦ₂ ψ hψ
  obtain ⟨r, hr, hrx⟩ := exists_mem_diffeoIsometries φ hφ
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  set q := classesEquiv W (Φ.symm (0, q₀))
  have hq : classesForm Q q q = ε := by simp [q, hΦ, hqq]
  have hrfix : ∀ z, classesForm Q z q = 0 → r z = z := by
    intro z hz
    obtain ⟨x, rfl⟩ := (classesEquiv W).surjective z
    simp [q, hΦ] at hz
    obtain ⟨k, hk⟩ := hgen (Φ x).2
    have hk0 : k = 0 := by
      rw [hk, map_zsmul, LinearMap.smul_apply, hqq, smul_eq_mul] at hz
      linear_combination ε * hz - k * hεε
    have h2 : (Φ x).2 = 0 := by rw [hk, hk0, zero_smul]
    rw [hrx]
    exact congrArg _ (Φ.injective (by rw [hφz, h2, map_zero]; exact Prod.ext rfl h2.symm))
  have hrq : r q = -q := by
    show r (classesEquiv W (Φ.symm (0, q₀))) = -classesEquiv W (Φ.symm (0, q₀))
    rw [hrx, ← map_neg]
    exact congrArg _ (Φ.injective (by rw [hφz, map_neg]; simp [hψx]))
  -- the witness
  obtain ⟨Q₁, hQ₁, y, hy⟩ : ∃ Q₁, IsHomologyIntersectionForm U'.orientation Q₁ ∧
      ∃ y, ¬ Even (Q₁ y y) := by simpa [HasEvenForm] using hU'odd
  obtain rfl : Q₁ = Q₀ := (existsUnique_form U'.orientation).unique hQ₁ hQ₀
  have hwit : ∃ w, Even (classesForm Q w w) ∧ classesForm Q q w = 1 := by
    refine ⟨classesEquiv W (Φ.symm (y, ε • q₀)), ?_, ?_⟩
    · have : classesForm Q (classesEquiv W (Φ.symm (y, ε • q₀)))
          (classesEquiv W (Φ.symm (y, ε • q₀))) = Q₁ y y + ε * ε * ε := by
        simp [hΦ, hqq, mul_assoc]
      rw [this, hεε, one_mul]
      rw [Int.not_even_iff_odd] at hy
      exact hy.add_odd (by rcases hε with rfl | rfl <;> decide)
    · simp [q, hΦ, hqq, hεε]
  refine ⟨ε, hε, fun v hv ⟨w, hwe, hvw⟩ g hg hfix => ?_⟩
  -- an odd vector orthogonal to the first plane
  set x := classesEquiv W x₀'
  set l := x - classesForm Q x (b 0) • a 0 - classesForm Q x (a 0) • b 0
  have hp := T.pair
  have hle : classesForm Q l (a 0) = 0 := by simp [l, hp.left, (hp.symm hB).pairing]
  have hlf : classesForm Q l (b 0) = 0 := by simp [l, hp.right, hp.pairing]
  have hlo : Odd (classesForm Q l l) := by
    have : classesForm Q l l =
        classesForm Q x x - 2 * (classesForm Q x (a 0) * classesForm Q x (b 0)) := by
      simp [l, hp.left, hp.right, hp.pairing, (hp.symm hB).pairing, hB.eq (a 0) x, hB.eq (b 0) x]
      ring
    rw [this]
    exact hx₀.sub_even (even_two_mul _)
  have hεodd : Odd ε := by rcases hε with rfl | rfl <;> decide
  obtain ⟨w', hw'e, hqw'⟩ := hwit
  obtain ⟨k, hk, -, hkv⟩ := T.reach_of_odd hB hG trivial trivial (hv.trans hq.symm)
    ⟨w, trivial, hwe, hvw⟩ ⟨w', trivial, hw'e, hqw'⟩ trivial hle hlf hlo (hv.symm ▸ hεodd)
  set g' := k * g * k⁻¹
  have hg' : g' ∈ isometries (classesForm Q) := mul_mem (mul_mem (hG hk) hg) (inv_mem (hG hk))
  have hfix' : ∀ z, classesForm Q z q = 0 → g' z = z := by
    intro z hz
    obtain ⟨y, rfl⟩ := k.surjective z
    rw [← hkv, hG hk] at hz
    show k (g (k.symm (k y))) = k y
    rw [k.symm_apply_apply, hfix y hz]
  suffices g' ∈ diffeoIsometries W by
    simpa [g', mul_assoc] using mul_mem (mul_mem (inv_mem hk) this) hk
  have hext : ∀ e : Classes W ≃ₗ[ℤ] Classes W,
      (∀ z, classesForm Q z q = 0 → e z = z) → e q = g' q → g' = e := fun e he heq =>
    LinearEquiv.ext fun z => by
      have hz : classesForm Q (z - (ε * classesForm Q z q) • q) q = 0 := by
        simp [hq, mul_right_comm, hεε]
      have h' := (hfix' _ hz).trans (he _ hz).symm
      rwa [map_sub, map_sub, map_smul, map_smul, heq, sub_left_inj] at h'
  rcases eq_or_eq_neg_of_fixes hB hU hε hq hg' hfix' with h' | h'
  · rw [hext 1 (fun _ _ => rfl) (by simpa using h'.symm)]
    exact one_mem _
  · rw [hext r hrfix (hrq.trans h'.symm)]
    exact hr

end IntegralForm
