import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CylinderDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart

/-!
# The invariant of a field modulo the linking matrix

On a surgery along a framed link, fields that agree on the open new solid tori and are homotopic
on a set containing them have invariants that differ, on spanning chains in that set, by an
element of the range of the linking matrix. So homologous fields have the same invariant modulo
the linking matrix, and a field carried by a diffeomorphism, read through the moved gluing, has
the same invariant.

## Main definitions

* `Canon.FieldDegree.tubeBoundary`

## Main results

* `Canon.SpatialFramedLink.exists_mulVec_eq_fieldInvariant_sub`
* `Canon.pullVector_pushforwardField`
-/

noncomputable section

open Set Metric Function Matrix
open scoped Manifold ContDiff Topology

namespace Canon

namespace FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

/-- The meridian of radius `r` of a tube, as a chain. -/
def tubeMeridianChain (hτ : L.IsOpenTubeFamily τ) (j : Fin L.numComponents) (r : ℝ) :
    singularChains (EuclideanSpace ℝ (Fin 3)) 1 :=
  (curveEdge (fun t => τ j (0, r * unitPoint t)) ((hτ.smooth j).continuous.comp
    (continuous_const.prodMk (continuous_const.mul (by unfold unitPoint; fun_prop))))).toChain

/-- The longitude of radius `r` of a tube, as a chain. -/
def tubeLongitudeChain (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (r : ℝ) :
    singularChains (EuclideanSpace ℝ (Fin 3)) 1 :=
  (curveEdge (fun t => τ i (t, r)) ((hτ.smooth i).continuous.comp (by fun_prop))).toChain

/-- The longitude of a tube with multiples of the meridians, the shape of the boundary of a
spanning chain in the complement of the link. -/
def tubeBoundary (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (c : Fin L.numComponents → ℤ) (r : ℝ) : singularChains (EuclideanSpace ℝ (Fin 3)) 1 :=
  tubeLongitudeChain hτ i r + ∑ j, c j • tubeMeridianChain hτ j r

variable (τ) in
/-- The punctured open unit tubes. -/
def tubeCollars : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ j p, p.2 ≠ 0 ∧ ‖p.2‖ < 1 ∧ τ j p = x}

theorem singularBoundary_chainRestriction {A : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hc : c ∈ chainsWithin A (n + 1)) :
    singularBoundary A n (chainRestriction A (n + 1) c) =
      chainRestriction A n (singularBoundary (EuclideanSpace ℝ (Fin 3)) n c) := by
  conv_rhs => rw [← pushChain_chainRestriction hc, ← pushChain_singularBoundary,
    chainRestriction_pushChain]

end FieldDegree

open FieldDegree

namespace Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A point of a punctured open unit tube is off the link and lies in the new open unit tube. -/
theorem exists_eq_solid_of_mem_tubeCollars (g : L.IsSurgeryGluing o τ ψ σ)
    {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : x ∈ tubeCollars τ) :
    x ∉ L.image ∧ ∃ j p, ‖p.2‖ < 1 ∧ σ j p = ψ (toSphereThree x) := by
  obtain ⟨j, ⟨u, z⟩, hz, hz1, rfl⟩ := hx
  refine ⟨g.tubes.apply_notMem_image u hz, j,
    (Complex.arg z / (2 * Real.pi), ‖z‖ * unitPoint u), ?_, ?_⟩
  · rwa [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  · rw [g.gluing j _ u ‖z‖ (norm_pos_iff.2 hz)]
    refine congrArg (fun w => ψ (toSphereThree (τ j (u, w)))) ?_
    rw [unitPoint, show 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z by
      field_simp, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- The points of space placed in a set of the surgery. -/
def spaceDomain (_g : L.IsSurgeryGluing o τ ψ σ) (A : Set M) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∉ L.image ∧ ψ (toSphereThree x) ∈ A}

theorem tubeCollars_subset_spaceDomain (g : L.IsSurgeryGluing o τ ψ σ) {A : Set M}
    (hA : ∀ j p, ‖p.2‖ < 1 → σ j p ∈ A) : tubeCollars τ ⊆ g.spaceDomain A := fun x hx => by
  obtain ⟨hL, j, p, hp, e⟩ := g.exists_eq_solid_of_mem_tubeCollars hx
  exact ⟨hL, e ▸ hA j p hp⟩

theorem exists_familyMap (g : L.IsSurgeryGluing o τ ψ σ) {A : Set M}
    {u v : ∀ x : M, TangentSpace (𝓡 3) x} (h : AreHomotopicOn A u v) :
    ∃ (H : unitInterval → A → EuclideanSpace ℝ (Fin 3))
      (G : C(↥(g.spaceDomain A) × ℝ, (EuclideanSpace ℝ (Fin 3)))),
      (Continuous fun q : unitInterval × A =>
        (⟨q.2, H q.1 q.2⟩ : TangentBundle (𝓡 3) M)) ∧ (∀ s x, H s x ≠ 0) ∧
      (∀ x : A, H 0 x = (u x : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ x : A, H 1 x = (v x : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ x t, G (x, t) = (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x.1).inverse
        (H (projIcc 0 1 zero_le_one t) ⟨_, x.2.2⟩) := by
  obtain ⟨H, hc, hne, h0, h1⟩ := h
  refine ⟨H, ⟨fun q => (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) q.1.1).inverse
      (H (projIcc 0 1 zero_le_one q.2) ⟨_, q.1.2.2⟩), continuous_iff_continuousAt.2 fun q => ?_⟩,
    hc, hne, h0, h1,
    fun x t => rfl⟩
  have hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) q.1.1 :=
    g.isLocalDiffeomorphAt_exterior q.1.2.1
  have hψ : Continuous fun p : ↥(g.spaceDomain A) × ℝ =>
      (⟨ψ (toSphereThree p.1.1), p.1.2.2⟩ : A) :=
    (continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := ψ ∘ toSphereThree)
        (g.isLocalDiffeomorphAt_exterior p.1.2.1).contMDiffAt.continuousAt
        (continuous_subtype_val.comp continuous_fst).continuousAt).subtype_mk _
  exact continuousAt_inverse_differential (f := ψ ∘ toSphereThree)
    (W := fun p : ↥(g.spaceDomain A) × ℝ =>
      (⟨ψ (toSphereThree p.1.1), H (projIcc 0 1 zero_le_one p.2) ⟨_, p.1.2.2⟩⟩ :
        TangentBundle (𝓡 3) M))
    (continuous_subtype_val.comp continuous_fst).continuousAt
    (hc.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd).prodMk
      hψ)).continuousAt
    (fun p => rfl) hf

/-- The homotopy has degree zero on the cylinder over a longitude, as this bounds a meridian disc
of the new solid torus. -/
theorem cylinderDegree_longitude (g : L.IsSurgeryGluing o τ ψ σ) {A : Set M}
    (hA : ∀ j p, ‖p.2‖ < 1 → σ j p ∈ A) {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (huv : ∀ j p, ‖p.2‖ < 1 →
      (u (σ j p) : EuclideanSpace ℝ (Fin 3)) = (v (σ j p) : EuclideanSpace ℝ (Fin 3)))
    {H : unitInterval → A → EuclideanSpace ℝ (Fin 3)}
        {G : C(↥(g.spaceDomain A) × ℝ, (EuclideanSpace ℝ (Fin 3)))}
    (hc : Continuous fun q : unitInterval × A => (⟨q.2, H q.1 q.2⟩ : TangentBundle (𝓡 3) M))
    (hne : ∀ s x, H s x ≠ 0) (h0 : ∀ x : A, H 0 x = (u x : EuclideanSpace ℝ (Fin 3)))
    (h1 : ∀ x : A, H 1 x = (v x : EuclideanSpace ℝ (Fin 3)))
    (hG : ∀ x t, G (x, t) = (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x.1).inverse
      (H (projIcc 0 1 zero_le_one t) ⟨_, x.2.2⟩))
    (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    cylinderDegree G (chainRestriction (g.spaceDomain A) 1 (tubeLongitudeChain g.tubes i r)) =
      0 := by
  let e : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ℝ × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Complex.finrank_real_complex])
  let f : (EuclideanSpace ℝ (Fin 3)) → M := σ i ∘ e
  have hf : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x =>
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M) (e.toDiffeomorph.isLocalDiffeomorph x)
      (g.solid_localDiffeomorph i (e x))
  have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := fun x => (hf x).contMDiffAt
  -- the longitude, parametrised by the circle
  let y : Circle → (EuclideanSpace ℝ (Fin 3)) := fun a => onSolidTorus (τ i) (a, (r : ℂ))
  have hy : Continuous y :=
    (continuous_onSolidTorus (g.tubes.periodic i) (g.tubes.smooth i).continuous).comp
      (continuous_id.prodMk continuous_const)
  have hr' : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hyc : ∀ a, y a ∈ tubeCollars τ := fun a =>
    ⟨i, _, Complex.ofReal_ne_zero.2 hr.ne', hr', rfl⟩
  have hyD : ∀ a, y a ∈ g.spaceDomain A := fun a =>
    g.tubeCollars_subset_spaceDomain hA (hyc a)
  let j : C(Circle, ↥(g.spaceDomain A)) := ⟨fun a => ⟨y a, hyD a⟩, hy.subtype_mk _⟩
  have hψy : ∀ a : Circle, ψ (toSphereThree (y a)) = σ i (0, (r : ℂ) * a) := fun a => by
    have h := g.onSolidTorus_eq i 1 a hr
    rw [Circle.coe_one, mul_one] at h
    refine h.symm.trans ?_
    simp [onSolidTorus]
  let c := (Canon.pathSimplex circlePath.toContinuousMap).toChain
  have hc0 : singularBoundary Circle 0 c = 0 :=
    by rw [singularBoundary_pathSimplex]; simp
  have hl : chainRestriction (g.spaceDomain A) 1 (tubeLongitudeChain g.tubes i r) =
      pushChain j 1 c := by
    rw [← chainRestriction_pushChain (A := g.spaceDomain A) (pushChain j 1 c), ← pushChain_comp]
    refine congrArg (chainRestriction _ 1) ?_
    rw [pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    exact (onSolidTorus_tubeCover (g.tubes.periodic i)
      (((stdSimplexHomeomorphUnitInterval t : unitInterval) : ℝ), (r : ℂ))).symm
  -- the homotopy read on the new solid torus
  let Q : Set ℂ := closedBall 0 r
  have hQ : ∀ w : Q, ‖(w : ℂ)‖ < 1 := fun w =>
    (mem_closedBall_zero_iff.1 w.2).trans_lt hr1
  let pt : Q → A := fun w => ⟨σ i (0, (w : ℂ)), hA i _ (hQ w)⟩
  have hσi : Continuous (σ i) := continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  have hpt : Continuous pt :=
    (hσi.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  let x : Q → (EuclideanSpace ℝ (Fin 3)) := fun w => e.symm (0, (w : ℂ))
  have hx : Continuous x := e.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hfx : ∀ w, f (x w) = σ i (0, (w : ℂ)) := fun w => congrArg (σ i) (e.apply_symm_apply _)
  let W : unitInterval × Q → (EuclideanSpace ℝ (Fin 3)) := fun q =>
    (differential (𝓡 3) (𝓡 3) f (x q.2)).inverse (H q.1 (pt q.2))
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun q =>
    continuousAt_inverse_differential (f := f) (y := fun q : unitInterval × Q => x q.2)
      (W := fun q : unitInterval × Q =>
        (⟨pt q.2, H q.1 (pt q.2)⟩ : TangentBundle (𝓡 3) M))
      (hx.comp continuous_snd).continuousAt
      (hc.comp (continuous_fst.prodMk (hpt.comp continuous_snd))).continuousAt
      (fun q => (hfx q.2).symm) (hf _)
  have hWd : ∀ q, differential (𝓡 3) (𝓡 3) f (x q.2) (W q) = H q.1 (pt q.2) := fun q =>
    differential_pullVector (s := fun _ => H q.1 (pt q.2)) (hf _)
  have hW0 : ∀ q, W q ≠ 0 := fun q hq => hne q.1 (pt q.2) (by rw [← hWd, hq, map_zero])
  have hW01 : ∀ w, W (1, w) = W (0, w) := fun w =>
    congrArg (differential (𝓡 3) (𝓡 3) f (x w)).inverse
      ((h1 (pt w)).trans ((huv i _ (hQ w)).symm.trans (h0 (pt w)).symm))
  -- vectors at the torus read at the longitude
  let rim : Circle → Q := fun a => ⟨(r : ℂ) * a, by simp [Q, abs_of_pos hr, Circle.norm_coe]⟩
  have hrim : Continuous rim := (continuous_const.mul continuous_subtype_val).subtype_mk _
  let T : C(Circle × (EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun q => (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (y q.1)).inverse
        (differential (𝓡 3) (𝓡 3) f (x (rim q.1)) q.2),
      continuous_iff_continuousAt.2 fun q =>
        continuousAt_inverse_differential (f := ψ ∘ toSphereThree)
          (y := fun q : Circle × (EuclideanSpace ℝ (Fin 3)) => y q.1)
          (W := fun q : Circle × (EuclideanSpace ℝ (Fin 3)) => tangentMap (𝓡 3) (𝓡 3) f
            ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (x (rim q.1), q.2)))
          (hy.comp continuous_fst).continuousAt
          ((hfs.continuous_tangentMap (by simp)).comp
            ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
              (((hx.comp hrim).comp continuous_fst).prodMk continuous_snd))).continuousAt
          (fun q => (hfx _).trans (hψy q.1).symm)
          (g.isLocalDiffeomorphAt_exterior (hyD _).1)⟩
  have hT : ∀ a v, v ≠ 0 → T (a, v) ≠ 0 := fun a v hv h => hv
    ((bijective_differential (hf (x (rim a))) (by simp)).1 (by
      have h' := differential_pullVector (s := fun _ => differential (𝓡 3) (𝓡 3) f (x (rim a)) v)
        (g.isLocalDiffeomorphAt_exterior (hyD a).1)
      rw [map_zero, ← map_zero (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (y a)), ← h]
      exact h'.symm))
  have hodd : ∀ a v, T (a, -v) = -T (a, v) := fun a v =>
    (congrArg (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (y a)).inverse
      (map_neg (differential (𝓡 3) (𝓡 3) f (x (rim a))) v)).trans (map_neg _ _)
  -- shrink the meridian disc to its centre, where the family is a loop of vectors
  let shrink : unitInterval × Circle → Q := fun q =>
    ⟨(((1 - (q.1 : ℝ)) * r : ℝ) : ℂ) * q.2, by
      simp only [Q, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      rw [Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2), Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_left hr.le (by linarith [q.1.2.1])⟩
  have hshrink : Continuous shrink := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_subtype_val.comp continuous_snd)
  have hproj : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  let center : Q := ⟨0, mem_closedBall_self hr.le⟩
  let G' : C(Circle × ℝ, (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun q => T (q.1, W (projIcc 0 1 zero_le_one q.2, center)),
      T.continuous.comp (continuous_fst.prodMk (hWc.comp
        ((hproj.comp continuous_snd).prodMk continuous_const)))⟩
  rw [hl, cylinderDegree_pushChain, cylinderDegree_eq_of_homotopy (G' := G')
    ⟨fun q => T (q.1.2, W (projIcc 0 1 zero_le_one q.2, shrink q.1)),
      T.continuous.comp ((continuous_snd.comp continuous_fst).prodMk (hWc.comp
        ((hproj.comp continuous_snd).prodMk (hshrink.comp continuous_fst))))⟩
    (fun q => hT _ _ (hW0 _)) (fun q => by simp [hW01]) (fun a t => ?_) (fun a t => ?_) hc0]
  · exact cylinderDegree_eq_zero_of_loop T hT hodd
      ⟨fun t => W (t, center), hWc.comp (continuous_id.prodMk continuous_const)⟩
      (fun t => hW0 _) (hW01 center).symm (fun a t => rfl) hc0
  · have e0 : shrink (0, a) = rim a := Subtype.ext (by simp [shrink, rim])
    show T (a, W (projIcc 0 1 zero_le_one t, shrink (0, a))) = G (j a, t)
    rw [e0, hG]
    refine congrArg (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (y a)).inverse ?_
    exact (hWd (_, rim a)).trans (congrArg (H _) (Subtype.ext (hψy a).symm))
  · have e1 : shrink (1, a) = center := Subtype.ext (by simp [shrink, center])
    show T (a, W (projIcc 0 1 zero_le_one t, shrink (1, a))) = _
    rw [e1]
    rfl

end Link.IsSurgeryGluing

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- Fields that agree on the open new solid tori and are homotopic on a set containing them have
invariants that differ by a vector in the range of the linking matrix, for spanning chains in the
set whose boundaries are, up to boundaries in the collars, longitudes with multiples of the
meridians given by signs and the linking matrix. -/
theorem exists_mulVec_eq_fieldInvariant_sub (g : F.toLink.IsSurgeryGluing o τ ψ σ) {A : Set M}
    {u v : ∀ x : M, TangentSpace (𝓡 3) x} (h : AreHomotopicOn A u v)
    (hA : ∀ j p, ‖p.2‖ < 1 → σ j p ∈ A)
    (huv : ∀ j p, ‖p.2‖ < 1 →
      (u (σ j p) : EuclideanSpace ℝ (Fin 3)) = (v (σ j p) : EuclideanSpace ℝ (Fin 3)))
    (ε : Fin F.numComponents → ℤ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ d : Fin F.numComponents → ℤ, ∀ i (S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2)
        (η : singularChains (EuclideanSpace ℝ (Fin 3)) 1),
      S ∈ chainsWithin (g.spaceDomain A) 2 →
      (∃ w ∈ chainsWithin (tubeCollars τ) 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
        tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r + singularBoundary
            (EuclideanSpace ℝ (Fin 3)) 1 w) →
      cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 →
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb =
        fieldPush (pullVector (ψ ∘ toSphereThree) u) 1
            (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) →
      fieldInvariant (pullVector (ψ ∘ toSphereThree) v) S cb η -
        fieldInvariant (pullVector (ψ ∘ toSphereThree) u) S cb η = (F.linkingMatrix *ᵥ d) i := by
  classical
  obtain ⟨H, G, hc, hne, h0, h1, hG⟩ := g.exists_familyMap h
  let K : Set ↥(g.spaceDomain A) := Subtype.val ⁻¹' tubeCollars τ
  have hT : tubeCollars τ ⊆ (g.spaceDomain A) := g.tubeCollars_subset_spaceDomain hA
  have hG0 : ∀ q, G q ≠ 0 := fun q hq => by
    refine hne (projIcc 0 1 zero_le_one q.2) ⟨_, q.1.2.2⟩ ?_
    have e : differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) q.1.1 (G (q.1, q.2)) =
        H (projIcc 0 1 zero_le_one q.2) ⟨_, q.1.2.2⟩ := by
      rw [hG]
      exact differential_pullVector (s := fun _ => H (projIcc 0 1 zero_le_one q.2) ⟨_, q.1.2.2⟩)
        (g.isLocalDiffeomorphAt_exterior q.1.2.1)
    exact e.symm.trans (by rw [Prod.mk.eta, hq, map_zero])
  have hK : ∀ x ∈ K, G (x, 1) = G (x, 0) := fun x hx => by
    obtain ⟨-, j, p, hp, e⟩ := g.exists_eq_solid_of_mem_tubeCollars hx
    have huv' := huv j p hp
    rw [e] at huv'
    rw [hG, hG, projIcc_right, projIcc_left]
    exact congrArg _ ((h1 ⟨_, x.2.2⟩).trans (huv'.symm.trans (h0 ⟨_, x.2.2⟩).symm))
  have hμm : ∀ j, tubeMeridianChain g.tubes j r ∈ chainsWithin (tubeCollars τ) 1 := fun j =>
    chainsWithin_mono (B := tubeCollars τ) (range_subset_iff.2 fun t => ⟨j, (0, r * unitPoint t),
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _),
      by rwa [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le], rfl⟩) (curveEdge_mem _)
  have hlm : ∀ i, tubeLongitudeChain g.tubes i r ∈ chainsWithin (tubeCollars τ) 1 := fun i =>
    chainsWithin_mono (B := tubeCollars τ) (range_subset_iff.2 fun t => ⟨i, (t, (r : ℂ)),
      Complex.ofReal_ne_zero.2 hr.ne',
      by simpa [abs_of_pos hr] using hr1, rfl⟩) (curveEdge_mem _)
  have hμ0 : ∀ j, singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (tubeMeridianChain g.tubes j r) = 0
      := fun j =>
    singularBoundary_curveEdge _ fun t => by
      simp only [unitPoint, mul_add, mul_one, Circle.periodic_exp _]
  have hl0 : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (tubeLongitudeChain g.tubes i r) =
      0 := fun i =>
    singularBoundary_curveEdge _ fun t => g.tubes.periodic i t _
  -- cycles of the collars, read in the domain
  have hres : ∀ {n : ℕ} {c : singularChains (EuclideanSpace ℝ (Fin 3)) n}, c ∈ chainsWithin
      (tubeCollars τ) n →
      chainRestriction (g.spaceDomain A) n c ∈ chainsWithin K n := fun {n c} hc => by
    refine map_mem_of_mem_chainsOf _ (fun s hs => ?_) hc
    rw [chainRestriction, evalChain_toChain, dif_pos (show range s ⊆ (g.spaceDomain A) from
      hs.trans hT)]
    refine toChain_mem_chainsOf ?_
    rintro _ ⟨t, rfl⟩
    exact hs ⟨t, rfl⟩
  have hcyc : ∀ {z : singularChains (EuclideanSpace ℝ (Fin 3)) 1}, z ∈ chainsWithin (tubeCollars τ)
      1 →
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 z = 0 → chainRestriction (g.spaceDomain A) 1 z
          ∈ cyclesWithin K :=
    fun hz hz0 =>
    ⟨hres hz, show singularBoundary (g.spaceDomain A) 0
        (chainRestriction (g.spaceDomain A) 1 _) = 0 by
      rw [singularBoundary_chainRestriction (chainsWithin_mono hT hz), hz0, map_zero]⟩
  let μ : Fin F.numComponents → cyclesWithin K := fun j => ⟨_, hcyc (hμm j) (hμ0 j)⟩
  refine ⟨fun j => ε j * cylinderHom hG0 hK (μ j), fun i S cb η hS hw hcb hb => ?_⟩
  obtain ⟨w, hw, hSw⟩ := hw
  let S' := chainRestriction (g.spaceDomain A) 2 S
  have hS' : pushChain (subtypeInclusion (g.spaceDomain A)) 2 S' = S :=
    pushChain_chainRestriction hS
  have hSb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (tubeCollars τ) 1 := by
    rw [hSw]
    exact add_mem (add_mem (hlm i) (sum_mem fun j _ => zsmul_mem (hμm j) _))
      (singularBoundary_mem_chainsWithin hw)
  have hbd : singularBoundary (g.spaceDomain A) 1 S' =
      chainRestriction (g.spaceDomain A) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) :=
    singularBoundary_chainRestriction hS
  have hcont : ∀ {s : ∀ x : M, TangentSpace (𝓡 3) x} {t : ℝ},
      (∀ x, timeSlice G t x = pullVector (ψ ∘ toSphereThree) s x) → ∀ {n : ℕ}
        {c : singularChains (g.spaceDomain A) n}, fieldPush (pullVector (ψ ∘ toSphereThree) s) n
          (pushChain (subtypeInclusion (g.spaceDomain A)) n c) = pushChain (timeSlice G t) n c :=
    fun {s t} hs {n c} => by
      have hon : ContinuousOn (pullVector (ψ ∘ toSphereThree) s) (g.spaceDomain A) :=
        continuousOn_iff_continuous_domRestrict.2 ((timeSlice G t).continuous.congr hs)
      rw [fieldPush_eq_pushChain hon]
      exact congrArg (fun f => pushChain f n c) (ContinuousMap.ext fun x => (hs x).symm)
  have hu : ∀ x, timeSlice G 0 x = pullVector (ψ ∘ toSphereThree) u x := fun x => by
    simp [timeSlice, hG, projIcc_left, h0, pullVector]
  have hv : ∀ x, timeSlice G 1 x = pullVector (ψ ∘ toSphereThree) v x := fun x => by
    simp [timeSlice, hG, projIcc_right, h1, pullVector]
  have key : fieldInvariant (pullVector (ψ ∘ toSphereThree) v) S cb η -
      fieldInvariant (pullVector (ψ ∘ toSphereThree) u) S cb η =
        cylinderDegree G (singularBoundary (g.spaceDomain A) 1 S') := by
    rw [← sphereDegree_sub_eq_cylinderDegree hG0 hK (S := S') (hbd ▸ hres hSb) hcb
      (by rw [hb, ← hS', ← pushChain_singularBoundary, hcont hu])]
    simp only [fieldInvariant, ← hcont hu, ← hcont hv, hS']
    ring
  have hsum : singularBoundary (g.spaceDomain A) 1 S' =
      ((⟨_, hcyc (hlm i) (hl0 i)⟩ : cyclesWithin K) +
        ∑ j, (ε j * F.linkingMatrix i j) • μ j : cyclesWithin K) +
      singularBoundary (g.spaceDomain A) 1 (chainRestriction (g.spaceDomain A) 2 w) := by
    rw [hbd, hSw, singularBoundary_chainRestriction (chainsWithin_mono hT hw)]
    simp [tubeBoundary, μ, map_sum, map_zsmul]
  have hwc : singularBoundary (g.spaceDomain A) 1 (chainRestriction (g.spaceDomain A) 2 w) ∈
      cyclesWithin K :=
    ⟨singularBoundary_mem_chainsWithin (hres hw), singularBoundary_boundary _⟩
  have hadd := map_add (cylinderHom hG0 hK)
    ((⟨_, hcyc (hlm i) (hl0 i)⟩ : cyclesWithin K) + ∑ j, (ε j * F.linkingMatrix i j) • μ j)
    ⟨_, hwc⟩
  have h2 : cylinderHom hG0 hK ⟨_, hwc⟩ = 0 := cylinderDegree_boundary hG0 hK (hres hw)
  have h3 : cylinderHom hG0 hK ⟨_, hcyc (hlm i) (hl0 i)⟩ = 0 :=
    g.cylinderDegree_longitude hA huv hc hne h0 h1 hG i hr hr1
  rw [key, hsum]
  refine hadd.trans ?_
  rw [h2, map_add, h3, zero_add, add_zero, map_sum, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, smul_eq_mul]; ring

end SpatialFramedLink

/-- A field carried by a diffeomorphism reads in space through the moved map as the field does. -/
theorem pullVector_pushforwardField {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    {f : (EuclideanSpace ℝ (Fin 3)) → M} (s : ∀ x : M, TangentSpace (𝓡 3) x)
        {x : (EuclideanSpace ℝ (Fin 3))}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) :
    pullVector (φ ∘ f) (pushforwardField φ s) x = pullVector f s x := by
  refine pullVector_eq_of_differential (hf.comp (P := M) (K := 𝓡 3) (φ.isLocalDiffeomorph _)) ?_
  show _ = (pushforwardField φ s (φ (f x)) : EuclideanSpace ℝ (Fin 3))
  rw [pushforwardField_apply]
  have hc : differential (𝓡 3) (𝓡 3) (φ ∘ f) x =
      (differential (𝓡 3) (𝓡 3) φ (f x)).comp (differential (𝓡 3) (𝓡 3) f x) :=
    mfderiv_comp x (φ.mdifferentiable (by simp) _) (hf.contMDiffAt.mdifferentiableAt (by simp))
  rw [hc]
  exact congrArg (differential (𝓡 3) (𝓡 3) φ (f x)) (differential_pullVector hf)

end Canon

end
