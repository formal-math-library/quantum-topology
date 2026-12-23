import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Relation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.KnotLoop
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreTube
import Canon.Other.Proofs.Lemmas.Topology.ChordValue

/-!
# Surgeries on the sphere with all new cores of non-central value

Let a homomorphism of the fundamental group of a connected surgery `N` on the sphere to the units
of `ℂ` take a value other than `±1`. Then `N` is surgery on the sphere along tubes for which every
new core has a value other than `±1`. One knot `K` of such a value `a` is surgered first; in the
result the cores of a surgery to the sphere are moved off the new core, and a finger across it
multiplies the value of a core by `a` or `a⁻¹`.

## Main results

* `Canon.IsSurgeryEquivalent.exists_noncentral_cores`
* `Canon.IsSurgeryEquivalent.exists_avoiding`: tubes on both sides avoiding given finite sets.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- If a unit is `±1`, its product with one that is not, or with the inverse, is not. -/
private theorem central_mul {a v : ℂˣ} (ha : ¬(a = 1 ∨ a = -1)) (hv : v = 1 ∨ v = -1) :
    ¬(v * a = 1 ∨ v * a = -1) ∧ ¬(v * a⁻¹ = 1 ∨ v * a⁻¹ = -1) := by
  have ha' : ¬(a⁻¹ = 1 ∨ a⁻¹ = -1) := by
    rw [inv_eq_one, inv_eq_iff_eq_inv, inv_neg, inv_one]
    exact ha
  rcases hv with rfl | rfl
  · simpa using And.intro ha ha'
  · simpa [neg_eq_iff_eq_neg, or_comm] using And.intro ha ha'

/-- The core of a tube is a smooth curve. -/
theorem IsTubeSystem.contMDiff_core {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {τ : Fin n → ℝ × ℂ → M}
    (h : IsTubeSystem τ) (i : Fin n) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => τ i (t, 0) := fun t =>
  ((h.isLocalDiffeomorph i).contMDiff _).comp t (contMDiffAt_id.prodMk_space contMDiffAt_const)

/-- A surgery on a preconnected three-manifold is preconnected. -/
theorem IsSurgeryExchange.preconnectedSpace {M N : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [PreconnectedSpace M]
    {n : ℕ} {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
    {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}
    (h : IsSurgeryExchange o o' τ σ ψ) : PreconnectedSpace N := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have hsrc : IsPreconnected (tubeCores τ)ᶜ :=
    isPreconnected_compl_of_subset_curves (I := 𝓡 3) (s := fun _ => univ) (by simp)
      (fun i t _ => ((h.source_tubes.contMDiff_core i).of_le (by simp)) t)
      h.source_tubes.isCompact_tubeCores.isClosed (by simp [tubeCores])
  have himg : IsPreconnected (tubeCores σ)ᶜ := h.image_compl ▸ hsrc.image ψ fun x hx =>
    (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hdense : Dense (tubeCores σ)ᶜ := interior_eq_empty_iff_dense_compl.1
    (interior_eq_empty_of_subset_curves (I := 𝓡 3) (s := fun _ => univ) (by simp)
      (fun i t _ => ((h.target_tubes.contMDiff_core i).of_le (by simp)) t) (by simp [tubeCores]))
  exact ⟨hdense.closure_eq ▸ himg.closure⟩

namespace IsSurgeryEquivalent

variable {M N : ClosedOrientedManifold 3}

/-- A surgery can be made along tubes missing a finite set, with new tubes missing another. -/
theorem exists_avoiding (hMN : IsSurgeryEquivalent M N) [Nonempty M.carrier] {X : Set M.carrier}
    (hX : X.Finite) {Y : Set N.carrier} (hY : Y.Finite) :
    ∃ (n : ℕ) (τ : Fin n → ℝ × ℂ → M.carrier) (σ : Fin n → ℝ × ℂ → N.carrier)
      (ψ : M.carrier → N.carrier), IsSurgeryExchange M.orientation N.orientation τ σ ψ ∧
        (∀ i p, τ i p ∉ X) ∧ ∀ i p, σ i p ∉ Y := by
  obtain ⟨n, τ, σ, ψ, g, hτ⟩ := hMN.exists_tubes_avoiding hX
  obtain ⟨f, hfb, hfl, hfo, hfd⟩ := g.target_tubes.exists_displacement_of_avoiding
    N.orientation (g.target_tubes.exists_disc_avoiding_finite hY)
  have g' := g.comp_diffeomorphism hfb hfl hfo
  obtain ⟨δ, hδ, hin⟩ := g'.target_tubes.exists_shrink_subset hY.isClosed.isOpen_compl
    (tubeCores_comp f σ ▸ disjoint_left.1 hfd)
  exact ⟨n, _, _, _, g'.shrink hδ, fun i p => hτ i _, hin⟩

end IsSurgeryEquivalent

variable {N M : ClosedOrientedManifold 3} [PathConnectedSpace N.carrier]
  {x₀ : N.carrier} (h : FundamentalGroup N.carrier x₀ →* ℂˣ)

/-- A tube about a knot of non-central value, off a finite set. -/
theorem exists_isTubeSystem_noncentral (hh : ∃ g, ¬(h g = 1 ∨ h g = -1)) {X : Set N.carrier}
    (hX : X.Finite) :
    ∃ (σ : Fin 1 → ℝ × ℂ → N.carrier) (hσ : IsTubeSystem σ), (∀ i p, σ i p ∉ X) ∧
      ¬(chordValue h ⟨σ 0, (hσ.isLocalDiffeomorph 0).contMDiff.continuous⟩ (0, 0) (1, 0) = 1 ∨
        chordValue h ⟨σ 0, (hσ.isLocalDiffeomorph 0).contMDiff.continuous⟩ (0, 0) (1, 0) = -1) := by
  obtain ⟨g, hg⟩ := hh
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : Nonempty N.carrier := ⟨x₀⟩
  obtain ⟨K, hn, hK⟩ := Skein.exists_knot_loopRepresents (I := 𝓡 3) hE x₀ g
  obtain ⟨T, _, _, _, hTs, hTi, hTo, _, _, _, hTd⟩ :=
    SolidTorus.exists_coreTube hE N.orientation K ⟨0, by omega⟩
  set P : ℝ × ℂ → N.carrier := fun p => T (Link.tubeCover p)
  have hTl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T := fun p =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hTs.contMDiffOn hTi.injOn
      (fun y _ => (hTo y).bijective) (mem_univ p)
  have hP : IsTubeSystem fun _ : Fin 1 => P :=
    { isLocalDiffeomorph := fun _ p =>
        (CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _ (hTl _)
      periodic := fun _ t z => congrArg T (Prod.ext (by
        simp only [Link.tubeCover]
        exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl)
      eq_imp := fun i j p q e => by
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hTi e)
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁
        exact ⟨Subsingleton.elim _ _, h₂, -k, by
          push_cast
          nlinarith [Real.pi_pos, hk]⟩ }
  -- move the centre off the finite set, then shrink
  obtain ⟨w, -, hwX⟩ := hP.exists_disc_avoiding_finite hX 0
  have hP' : IsTubeSystem fun (_ : Fin 1) (p : ℝ × ℂ) => P (p.1, p.2 + w) :=
    { isLocalDiffeomorph := fun i p => by
        let A : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
          { toFun := fun p => (p.1, p.2 + w)
            invFun := fun p => (p.1, p.2 - w)
            left_inv := fun p => by simp
            right_inv := fun p => by simp
            contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff
            contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff }
        exact (A.isLocalDiffeomorph p).comp _ _ (hP.isLocalDiffeomorph i _)
      periodic := fun i t z => hP.periodic i t _
      eq_imp := fun i j p q e => by
        obtain ⟨hij, hz, hk⟩ := hP.eq_imp i j _ _ e
        exact ⟨hij, add_right_cancel hz, hk⟩ }
  obtain ⟨δ, hδ, hin⟩ := hP'.exists_shrink_subset hX.isClosed.isOpen_compl (fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    simpa using hwX t)
  refine ⟨_, hP'.shrink hδ, hin, ?_⟩
  let F : C(ℝ × ℂ, N.carrier) := ⟨P, (hP.isLocalDiffeomorph 0).contMDiff.continuous⟩
  let c : C(ℝ, ℝ × ℂ) := ⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩
  have hper : Function.Periodic F ((1 : ℝ), (0 : ℂ)) := fun p => by
    show P (p.1 + 1, p.2 + 0) = P p
    rw [add_zero]
    exact hP.periodic 0 p.1 p.2
  have hrep : LoopRepresents (F.comp c) g := by
    convert hK ⟨0, by omega⟩ using 1
    funext t
    exact congrArg Bundle.TotalSpace.proj (hTd t 0 0)
  have hval : h g = chordValue h F (0, 0) ((0, 0) + (1, 0)) := by
    rw [hrep.map_eq_chordValue, chordValue_comp]
    simp [c]
  rw [chordValue_period h hper (0, 0) (0, w)] at hval
  rw [chordValue_congr h (f' := F) (y' := (0, w)) (z' := (0, w) + (1, 0)) fun t => ?_, ← hval]
  · exact hg
  simp [F, Path.segment_apply, AffineMap.lineMap_apply_module, squeeze_zero]
  exact congrArg P (Prod.ext rfl (by ring))

variable {σ : Fin 1 → ℝ × ℂ → N.carrier} {σ' : Fin 1 → ℝ × ℂ → M.carrier}
  {ψ : N.carrier → M.carrier}

/-- One step: by an isotopy fixing a closed set covered by curves, a core off it and off the new
core gets a non-central value. -/
theorem exists_isIsotopicToIdIn_noncentral [PreconnectedSpace M.carrier] [Nonempty N.carrier]
    (g : IsSurgeryExchange N.orientation M.orientation σ σ' ψ)
    (ha : ¬(chordValue h ⟨σ 0, (g.source_tubes.isLocalDiffeomorph 0).contMDiff.continuous⟩
        (0, 0) (1, 0) = 1 ∨
      chordValue h ⟨σ 0, (g.source_tubes.isLocalDiffeomorph 0).contMDiff.continuous⟩
        (0, 0) (1, 0) = -1))
    {ι : Type*} [Countable ι] {k : ι → ℝ → M.carrier}
    (hk : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a)) {Z : Set M.carrier} (hZ : IsClosed Z)
    (hZk : Z ⊆ ⋃ a, range (k a)) (hZσ : Disjoint Z (tubeCores σ')) {m : ℕ}
    {τ : Fin m → ℝ × ℂ → M.carrier} (hτ : IsTubeSystem τ) (j : Fin m)
    (hj : ∀ s, τ j (s, 0) ∉ Z ∪ tubeCores σ') :
    ∃ f : M.carrier → M.carrier, IsIsotopicToIdIn (𝓡 3) univ f ∧ (∀ x ∈ Z, f x = x) ∧
      (∀ s, f (τ j (s, 0)) ∉ Z ∪ tubeCores σ') ∧
      ∀ μ : C(ℝ, N.carrier),
        (∀ s, μ s = invFunOn ψ (tubeCores σ)ᶜ (f (τ j (s, 0)))) →
          ¬(chordValue h μ 0 1 = 1 ∨ chordValue h μ 0 1 = -1) := by
  classical
  set Ψ := invFunOn ψ (tubeCores σ)ᶜ
  -- push one point of the core to a point of a small tube
  obtain ⟨δ, hδ, hδZ⟩ := g.target_tubes.exists_shrink_subset hZ.isOpen_compl
    (disjoint_right.1 hZσ)
  set q := σ' 0 ((0 : ℝ), squeeze δ 1)
  have hq : q ∉ Z ∪ tubeCores σ' := fun hm => hm.elim (hδZ 0 (0, 1)) fun hc =>
    one_ne_zero (squeeze_injective ((g.target_tubes.mem_tubeCores_iff.1 hc).trans
      (squeeze_zero δ).symm) : (1 : ℂ) = 0)
  have hUp : IsPreconnected (Z ∪ tubeCores σ')ᶜ :=
    isPreconnected_compl_of_subset_curves (I := 𝓡 3) (ι := ι ⊕ Fin 1) (by simp)
      (γ := Sum.elim k fun a t => σ' a (t, 0)) (s := fun _ => univ)
      (by
        rintro (a | a) t -
        · exact ((hk a).of_le (by simp)) t
        · exact (((g.target_tubes.isLocalDiffeomorph a).contMDiff.of_le (by simp)) _).comp t
            (contMDiffAt_id.prodMk_space contMDiffAt_const))
      (hZ.union g.target_tubes.isCompact_tubeCores.isClosed)
      (union_subset (hZk.trans (iUnion_subset fun a => subset_iUnion_of_subset (.inl a) (by simp)))
        (iUnion_subset fun a => subset_iUnion_of_subset (.inr a) (by simp)))
  obtain ⟨p, hp, hpq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
    (hZ.union g.target_tubes.isCompact_tubeCores.isClosed).isOpen_compl hUp (hj 0) hq
  have hpfix : ∀ x ∈ Z ∪ tubeCores σ', p x = x := fun x hx => hp.apply_of_notMem fun hn => hn hx
  have hpoff : ∀ s, p (τ j (s, 0)) ∉ Z ∪ tubeCores σ' := fun s => hp.mapsTo (hj s)
  by_cases hgood : ∀ μ : C(ℝ, N.carrier), (∀ s, μ s = Ψ (p (τ j (s, 0)))) →
      ¬(chordValue h μ 0 1 = 1 ∨ chordValue h μ 0 1 = -1)
  · exact ⟨p, hp.mono (subset_univ _), fun x hx => hpfix x (.inl hx), hpoff, hgood⟩
  push Not at hgood
  obtain ⟨μ, hμ, hval⟩ := hgood
  -- the finger
  have hτp : IsTubeSystem fun i => p ∘ τ i := by
    obtain ⟨φ, hφ⟩ := hp.exists_diffeomorph
    exact hτ.comp (U := univ) (fun _ _ => mem_univ _)
      (fun x _ => hφ ▸ φ.isLocalDiffeomorph x) hp.bijective.injective.injOn
  have hg := g.shrink hδ
  have hcore : ∀ {x}, x ∉ tubeCores σ' →
      x ∉ tubeCores fun i (v : ℝ × ℂ) => σ' i (v.1, squeeze δ v.2) := fun hx => by
    rwa [tubeCores_squeeze]
  obtain ⟨f, a, b, e, L, L', hf, hfcore, hab, hba, hfix, hL, hL', he, hLa, hLb⟩ :=
    hg.target_tubes.exists_finger hτp 0 j (fun s => hcore fun hm => hpoff s (.inr hm))
      ⟨0, (0, 1), hpq.symm⟩
  have hfZ : ∀ x ∈ Z, f x = x := fun x hx => hf.apply_of_notMem fun ⟨v, hv⟩ =>
    by subst hv; exact hδZ 0 v hx
  have hfoff : ∀ s, f (p (τ j (s, 0))) ∉ Z ∪ tubeCores σ' := fun s hm => hm.elim
    (fun hx => hpoff s (.inl (by
      rwa [← hf.bijective.injective (hfZ _ hx)])))
    fun hx => by
      have := hfcore s
      rw [tubeCores_squeeze] at this
      exact this hx
  refine ⟨f ∘ p, (hf.mono (subset_univ _)).comp (hp.mono (subset_univ _)), fun x hx => ?_, hfoff,
    fun μ' hμ' => ?_⟩
  · show f (p x) = x
    rw [hpfix x (.inl hx), hfZ x hx]
  -- the value
  have hperγ : ∀ s, τ j (s + 1, 0) = τ j (s, 0) := fun s => hτ.periodic j s 0
  have hμp : Function.Periodic μ 1 := fun s => by rw [hμ, hμ, hperγ]
  have hμp' : Function.Periodic μ' 1 := fun s => by rw [hμ', hμ', hperγ]
  let F : C(ℝ × ℂ, N.carrier) := ⟨fun v => σ 0 (v.1, squeeze δ v.2),
    (hg.source_tubes.isLocalDiffeomorph 0).contMDiff.continuous⟩
  have hFp : Function.Periodic F ((1 : ℝ), (0 : ℂ)) := fun v => by
    show σ 0 (v.1 + 1, squeeze δ (v.2 + 0)) = σ 0 (v.1, squeeze δ v.2)
    rw [add_zero]
    exact g.source_tubes.periodic 0 _ _
  have hF : chordValue h F (0, 0) (1, 0) =
      chordValue h ⟨σ 0, (g.source_tubes.isLocalDiffeomorph 0).contMDiff.continuous⟩
        (0, 0) (1, 0) :=
    chordValue_congr h fun t => by
      simp [F, Path.segment_apply, AffineMap.lineMap_apply_module, squeeze_zero]
  have hread : ∀ (L : C(ℝ, ℝ × ℂ)) (y : ℝ → M.carrier),
      (∀ s ∈ Icc a b, ∃ r t : ℝ, 0 < r ∧ (L s).2 = r * unitPoint t ∧
        σ' 0 (t, squeeze δ (r * unitPoint (L s).1)) = y s) →
      ∀ s ∈ Icc a b, Ψ (y s) = F (L s) := by
    intro L y hL s hs
    obtain ⟨r, t, hr, e2, ey⟩ := hL s hs
    rw [← ey, show F (L s) = σ 0 ((L s).1, squeeze δ (L s).2) from rfl, e2]
    have := (hg.symm.exchange 0 (L s).1 t r hr).symm
    rw [tubeCores_squeeze] at this
    exact this
  have hseg : ∀ {c d : ℝ}, c ≤ d → ∀ t : unitInterval, Path.segment c d t ∈ Icc c d :=
    fun {c d} hcd t => by
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul, mem_Icc]
      constructor <;> nlinarith [t.2.1, t.2.2]
  have hmid : ∀ (ν : C(ℝ, N.carrier)) (L : C(ℝ, ℝ × ℂ)), (∀ s ∈ Icc a b, ν s = F (L s)) →
      chordValue h ν a b = chordValue h F (L a) (L b) := fun ν L hν => by
    rw [← chordValue_comp]
    exact chordValue_congr h fun t => hν _ (hseg hab.le t)
  have h₁ : chordValue h μ a b = chordValue h F (L a) (L b) := hmid μ L fun s hs =>
    (hμ s).trans (hread L _ hL s hs)
  have h₂ : chordValue h μ' a b = chordValue h F (L' a) (L' b) := hmid μ' L' fun s hs =>
    (hμ' s).trans (hread L' _ hL' s hs)
  have h₃ : chordValue h μ' b (a + 1) = chordValue h μ b (a + 1) := chordValue_congr h fun t => by
    rw [hμ', hμ]
    exact congrArg Ψ (hfix _ (hseg hba.le t))
  have hμ0 := chordValue_period h hμp 0 a
  have hμ'0 := chordValue_period h hμp' 0 a
  rw [zero_add] at hμ0 hμ'0
  rw [hμ'0, ← chordValue_mul h μ' a b, h₂, h₃, hLa, hLb, ← chordValue_mul h F (L a) (L b),
    ← h₁, mul_right_comm, chordValue_mul, ← hμ0]
  obtain ⟨hbad, hbad'⟩ := central_mul ha hval
  rcases he with rfl | rfl
  · rw [chordValue_period h hFp (L b) (0, 0), Prod.mk_add_mk, zero_add, zero_add, hF]
    exact hbad
  · rw [chordValue_symm h F (L b + ((-1 : ℝ), (0 : ℂ))) (L b)]
    have := chordValue_period h hFp (L b + ((-1 : ℝ), (0 : ℂ))) (0, 0)
    rw [add_assoc, show ((-1 : ℝ), (0 : ℂ)) + (1, 0) = 0 by simp, add_zero,
      show ((0 : ℝ), (0 : ℂ)) + (1, 0) = (1, 0) by simp] at this
    rw [this, hF]
    exact hbad'

variable (N)

/-- A connected surgery on the sphere with a non-central homomorphism is surgery on the sphere
along tubes with all new cores, and their parallels, of non-central value. The tubes avoid given
finite sets. -/
theorem IsSurgeryEquivalent.exists_noncentral_cores
    (hN : IsSurgeryEquivalent orientedSphereThree N) (hh : ∃ g, ¬(h g = 1 ∨ h g = -1))
    {X : Set N.carrier} (hX : X.Finite) {Y : Set orientedSphereThree.carrier} (hY : Y.Finite) :
    ∃ (n : ℕ) (T : Fin n → ℝ × ℂ → orientedSphereThree.carrier)
      (τ : Fin n → ℝ × ℂ → N.carrier) (ψ : orientedSphereThree.carrier → N.carrier),
      IsSurgeryExchange orientedSphereThree.orientation N.orientation T τ ψ ∧
        (∀ i p, T i p ∉ Y) ∧ (∀ i p, τ i p ∉ X) ∧
        ∀ i (z : ℂ) (μ : C(ℝ, N.carrier)), (∀ s, μ s = τ i (s, z)) →
          ¬(chordValue h μ 0 1 = 1 ∨ chordValue h μ 0 1 = -1) := by
  classical
  have : Nonempty N.carrier := ⟨x₀⟩
  have : Nonempty orientedSphereThree.carrier := ⟨SphereThree.northPole⟩
  obtain ⟨σ, hσ, hσX, ha⟩ := exists_isTubeSystem_noncentral h hh hX
  obtain ⟨M, σ', ψ₁, g₁⟩ := hσ.exists_isSurgeryExchange N.orientation
  have : PreconnectedSpace M.carrier := g₁.preconnectedSpace
  have : Nonempty M.carrier := ⟨σ' 0 (0, 0)⟩
  obtain ⟨n, T, τ, ψ₂, g₂, -⟩ :=
    (hN.trans ⟨1, σ, σ', ψ₁, g₁⟩).exists_avoiding hY finite_empty
  -- the cores of the surgery to the sphere, moved off the new core and the exceptional points
  set X' := ψ₁ '' X
  have hX' : X'.Finite := hX.image ψ₁
  have hcσ : ∀ x ∈ X, x ∉ tubeCores σ := fun x hx hm => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
    exact hσX i _ hx
  have hX'σ : Disjoint X' (tubeCores σ') := disjoint_left.2 fun y ⟨x, hx, hy⟩ hm =>
    g₁.notMem_tubeCores (hcσ x hx) (hy ▸ hm)
  have := hX'.to_subtype
  let k : X' ⊕ Fin 1 → ℝ → M.carrier := Sum.elim (fun x _ => x) fun a t => σ' a (t, 0)
  have hk : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a) := by
    rintro (x | a)
    · exact contMDiff_const
    · exact g₁.target_tubes.contMDiff_core a
  obtain ⟨f₀, hf₀, hd₀⟩ := exists_isIsotopicToIdIn_disjoint_curves hk
    (K := X' ∪ tubeCores σ') (hX'.isClosed.union g₁.target_tubes.isCompact_tubeCores.isClosed)
    (union_subset (fun x hx => mem_iUnion.2 ⟨.inl ⟨x, hx⟩, 0, rfl⟩)
      (iUnion_subset fun a => subset_iUnion_of_subset (.inr a) subset_rfl))
    (γ := fun i t => τ i (t, 0)) (S := fun _ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)
    (fun _ => convex_Icc 0 1) (fun i => (g₂.target_tubes.contMDiff_core i).contMDiffOn)
    (B := ∅) isCompact_empty (empty_disjoint _) isOpen_univ (fun _ => subset_univ _)
  have hoff₀ : ∀ i s, f₀ (τ i (s, 0)) ∉ X' ∪ tubeCores σ' := fun i s => by
    rw [← g₂.target_tubes.congr_apply (i := i) (j := i) (p := (Int.fract s, 0)) (q := (s, 0))
      ⟨rfl, rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩]
    exact disjoint_left.1 hd₀ ⟨_, .inr (mem_iUnion.2 ⟨i, _,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩), rfl⟩
  suffices key : ∀ s : Finset (Fin n), ∃ f, IsIsotopicToIdIn (𝓡 3) univ f ∧
      (∀ i t, f (τ i (t, 0)) ∉ X' ∪ tubeCores σ') ∧
      ∀ i ∈ s, ∀ μ : C(ℝ, N.carrier),
        (∀ t, μ t = invFunOn ψ₁ (tubeCores σ)ᶜ (f (τ i (t, 0)))) →
          ¬(chordValue h μ 0 1 = 1 ∨ chordValue h μ 0 1 = -1) by
    obtain ⟨f, hf, hoff, hgood⟩ := key Finset.univ
    obtain ⟨φ, hφ⟩ := hf.exists_diffeomorph
    have g₂' := g₂.comp_diffeomorphism hf.bijective (hφ ▸ φ.isLocalDiffeomorph)
      (hf.isCompactlyIsotopicToId.isOrientationPreserving (o := M.orientation))
    obtain ⟨δ, δ', hδ, hδ', hne⟩ := g₁.target_tubes.exists_shrink_disjoint g₂'.target_tubes
      (disjoint_left.2 fun x hx hx' => by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx'
        exact hoff i t (.inr hx))
    have G := ((g₁.shrink hδ).trans_of_disjoint (g₂'.shrink hδ').symm hne).symm
    obtain ⟨d, hdb, hdl, hdo, hdd⟩ := G.source_tubes.exists_displacement_of_avoiding
      orientedSphereThree.orientation (G.source_tubes.exists_disc_avoiding_finite hY)
    have G' := (G.symm.comp_diffeomorphism hdb hdl hdo).symm
    obtain ⟨η, hη, hηY⟩ := G'.source_tubes.exists_shrink_subset hY.isClosed.isOpen_compl
      (tubeCores_comp d _ ▸ disjoint_left.1 hdd)
    obtain ⟨η', hη', hηX⟩ := (G'.shrink hη).target_tubes.exists_shrink_subset
      hX.isClosed.isOpen_compl (by
        rw [tubeCores_squeeze, tubeCores_append, tubeCores_squeeze]
        refine union_subset (fun x hx hm => hcσ x hm hx) fun x hx => ?_
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        intro hxX
        simp only [comp_apply, squeeze_zero] at hxX
        have hnot : f (τ i (t, 0)) ∉ tubeCores σ' := fun hm => hoff i t (.inr hm)
        refine hoff i t (.inl ⟨_, hxX, ?_⟩)
        exact (g₁.invFunOn_spec hnot).2)
    refine ⟨_, _, _, _, (G'.shrink hη).shrink hη', fun i p => hηY i _, hηX, ?_⟩
    intro i z μ hμ
    -- a parallel has the value of the core
    let R : C(ℝ × ℂ, N.carrier) :=
      ⟨_, (((G'.shrink hη).shrink hη').target_tubes.isLocalDiffeomorph i).contMDiff.continuous⟩
    have hRp : Function.Periodic R ((1 : ℝ), (0 : ℂ)) := fun p => by
      rw [show p + ((1 : ℝ), (0 : ℂ)) = (p.1 + 1, p.2) from Prod.ext rfl (add_zero p.2)]
      exact ((G'.shrink hη).shrink hη').target_tubes.periodic i p.1 p.2
    have hmove : chordValue h μ 0 1 = chordValue h R (0, 0) ((0, 0) + (1, 0)) := by
      rw [chordValue_period h hRp (0, 0) (0, z)]
      exact chordValue_congr h fun t => by
        rw [hμ]
        simp [R, Path.segment_apply, AffineMap.lineMap_apply_module]
        rw [show (1 - ((t : ℝ) : ℂ)) * z + ((t : ℝ) : ℂ) * z = z by ring]
    rw [hmove]
    induction i using Fin.addCases with
    | left a =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      rw [chordValue_congr h
        (f' := ⟨σ 0, (g₁.source_tubes.isLocalDiffeomorph 0).contMDiff.continuous⟩)
        (y' := ((0 : ℝ), (0 : ℂ))) (z' := (1, 0)) fun t => ?_]
      · exact ha
      simp [R, Path.segment_apply, AffineMap.lineMap_apply_module, squeeze_zero]
    | right a =>
      have hcont : Continuous fun t => invFunOn ψ₁ (tubeCores σ)ᶜ (f (τ a (t, 0))) :=
        continuous_iff_continuousAt.2 fun t =>
          (g₁.isLocalDiffeomorphAt_invFunOn fun hm => hoff a t (.inr hm)).contMDiffAt.continuousAt
            |>.comp (f := fun t => f (τ a (t, 0))) (hf.contMDiff.continuous.comp
              (g₂.target_tubes.contMDiff_core a).continuous).continuousAt
      rw [chordValue_congr h (f' := ⟨_, hcont⟩) (y' := (0 : ℝ)) (z' := 1) fun t => ?_]
      · exact hgood a (Finset.mem_univ a) _ fun t => rfl
      simp [R, Path.segment_apply, AffineMap.lineMap_apply_module, squeeze_zero, tubeCores_squeeze]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f₀, hf₀, hoff₀, by simp⟩
  | @insert i s his ih =>
    obtain ⟨f, hf, hoff, hgood⟩ := ih
    have hτ' : IsTubeSystem fun j => f ∘ τ j := by
      obtain ⟨φ, hφ⟩ := hf.exists_diffeomorph
      exact g₂.target_tubes.comp (U := univ) (fun _ _ => mem_univ _)
        (fun x _ => hφ ▸ φ.isLocalDiffeomorph x) hf.bijective.injective.injOn
    set Z := X' ∪ ⋃ j ∈ {j | j ≠ i}, range fun t => f (τ j (t, 0))
    have hZc : IsClosed Z := hX'.isClosed.union ((toFinite _).isClosed_biUnion fun j _ => by
      convert (hτ'.isCompact_image j (isCompact_singleton (x := (0 : ℂ)))).isClosed using 1
      ext x
      simp)
    obtain ⟨p, hp, hpZ, hpoff, hpgood⟩ := exists_isIsotopicToIdIn_noncentral h g₁ ha
      (ι := X' ⊕ Fin n) (k := Sum.elim (fun x _ => x) fun j t => f (τ j (t, 0)))
      (fun a => by
        rcases a with x | j
        · exact contMDiff_const
        · exact hτ'.contMDiff_core j)
      hZc (union_subset (fun x hx => mem_iUnion.2 ⟨.inl ⟨x, hx⟩, 0, rfl⟩)
        (iUnion₂_subset fun j _ => subset_iUnion_of_subset (.inr j) subset_rfl))
      (disjoint_union_left.2 ⟨hX'σ, disjoint_left.2 fun x hx hm => by
        obtain ⟨j, -, t, rfl⟩ := mem_iUnion₂.1 hx
        exact hoff j t (.inr hm)⟩) hτ' i
      (fun t hm => by
        rcases hm with (hm | hm) | hm
        · exact hoff i t (.inl hm)
        · obtain ⟨j, hj, u, e⟩ := mem_iUnion₂.1 hm
          exact hj (hτ'.eq_imp j i _ _ e).1
        · exact hoff i t (.inr hm))
    have hkeep : ∀ j, j ≠ i → ∀ t, p (f (τ j (t, 0))) = f (τ j (t, 0)) := fun j hj t =>
      hpZ _ (.inr (mem_iUnion₂.2 ⟨j, hj, t, rfl⟩))
    refine ⟨p ∘ f, hp.comp hf, fun j t => ?_, fun j hj μ hμ => ?_⟩
    · rcases eq_or_ne j i with rfl | hji
      · exact fun hm => hpoff t (hm.imp_left .inl)
      · simp only [comp_apply, hkeep j hji t]
        exact hoff j t
    · rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact hpgood μ hμ
      · exact hgood j hjs μ fun t => by
          rw [hμ t, comp_apply, hkeep j (ne_of_mem_of_not_mem hjs his) t]

end Canon
