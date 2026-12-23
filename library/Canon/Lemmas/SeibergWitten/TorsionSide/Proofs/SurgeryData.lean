/-
The classes of the exterior of a surgery link in the homology of the surgered manifold.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevExterior
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SurgeryEquation
import Canon.Lemmas.SingularHomology.LoopClassCongr

/-!
# The surgery equation in the classes of the exterior

Let `X` be surgery on a link in the 3-sphere and `X ≃ M`.  The homology of the exterior of the
tube twisted once is free on the meridians; `π` reads them as the unit vectors, `incl` sends them
to their classes `μ` in `M`, and every class of `M` to the integers has on a parallel the value it
has on the meridian.  The identity of the parallels with the Alexander–Conway function, its
centre class `m` with `k = π m + 2 d`, gives the surgery equation with translate from `-d`.

* `SeibergWitten.TorsionSide.exists_twist_exterior_hom`: `π` and `incl`.
* `SeibergWitten.TorsionSide.exists_surgery_data`: the equation.
-/

open CategoryTheory AlgebraicTopology Topology Set Metric Complex SingularHomology GroupRing
open AddMonoidAlgebra Knot
open scoped Manifold ContDiff
open Manifold3.EightResolution (torusAxisFst)

noncomputable section

universe u

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **The exterior of the tube twisted once over the homology of the manifold**: its classes are
read in the meridians, and a class to the integers has on each parallel its value on the
meridian. -/
theorem exists_twist_exterior_hom {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X]
    (o : Manifold.Orientation (𝓡 3) X) {n : ℕ} [NeZero n] {L : Link (𝓡 3) S3 n} {T : Tube L}
    {g : S3 → X} (hg : Manifold3.IsSurgeryMap o3 T 0 1 o g) (γ : Fin n → C(Circle, X))
    (hγ : ∀ i (z : Circle), γ i z = g (T i (0, (z : ℂ))))
    {M : Type u} [TopologicalSpace M] (h : X ≃ₜ M)
    (μ : Fin n → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hμ : ∀ i,
      singularHomologyCongr ℤ h 1 (integralH1.map (γ i) integralH1.circleGenerator) = μ i) :
    (T.twist fun _ => 1).PreservesOrientation o3 ∧
    ∃ (π : (linkPiece (T.twist fun _ => 1) o3).H →+ Fin n → ℤ)
      (incl : (linkPiece (T.twist fun _ => 1) o3).H →+
        ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      (∀ i, π ((T.twist fun _ => 1).pieceMeridian i) = Pi.single i 1) ∧
      (∀ c, incl c = ∑ i, π c i • μ i) ∧
      ∀ (p : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ) (i : Fin n),
        p (incl ((linkPiece (T.twist fun _ => 1) o3).classMap (integralH1.map
          ((linkPiece (T.twist fun _ => 1) o3).torus i)
          (integralH1.map torusAxisFst integralH1.circleGenerator)))) =
        p (μ i) := by
  classical
  obtain ⟨incl₀, hincl₀⟩ := (T.twist fun _ => 1).exists_hom_pieceMeridian
    fun i => integralH1.map (γ i) integralH1.circleGenerator
  obtain ⟨π, hπ⟩ := (T.twist fun _ => 1).exists_hom_pieceMeridian
    fun i => (Pi.single i 1 : Fin n → ℤ)
  let F := (singularHomologyCongr ℤ h 1).toAddEquiv.toAddMonoidHom
  refine ⟨(sum_linkingMatrix_twist_mul_eq o hg γ hγ 0).1, π, F.comp incl₀, hπ, fun c => ?_,
    fun p i => ?_⟩
  · have hid : AddMonoidHom.id (linkPiece (T.twist fun _ => 1) o3).H =
        ∑ i, ((zmultiplesHom _) ((T.twist fun _ => 1).pieceMeridian i)).comp
          ((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp π) :=
      (T.twist fun _ => 1).hom_ext_pieceMeridian fun j => by
        simp [AddMonoidHom.finsetSum_apply, hπ, Pi.single_apply, ite_smul]
    have hc := DFunLike.congr_fun hid c
    simp only [AddMonoidHom.id_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      zmultiplesHom_apply, Pi.evalAddMonoidHom_apply] at hc
    refine (congrArg (F.comp incl₀) hc).trans ?_
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    exact (congrArg F (hincl₀ i)).trans (hμ i)
  · exact (MengTaubes.apply_parallel_eq_apply_meridian o hg γ hγ incl₀ hincl₀ (p.comp F) i).trans
      (congrArg p (hμ i))

/-- The Alexander–Conway function of a link of period one is that of its form of period `2π`. -/
private theorem isConway_toPeriodOne {M : Canon.Link} {f : (Fin M.numComponents → ℂ) → ℂ}
    (h : M.IsAlexanderConwayFunction f) :
    (Link.ofPeriodOne M (Equiv.refl _)).toPeriodOne.IsAlexanderConwayFunction f := by
  have key : ∀ A : Canon.Link, A = M → ∀ g : (Fin A.numComponents → ℂ) → ℂ, HEq g f →
      A.IsAlexanderConwayFunction g := by
    rintro A rfl g hg
    obtain rfl := eq_of_heq hg
    exact h
  exact key _ (Link.toPeriodOne_ofPeriodOne M) f HEq.rfl

/-- The identity of the parallels, read at the translate from `-d`. -/
private theorem eval_translate {n : ℕ} {G κ : Type*} [AddCommGroup G] [Fintype κ]
    (π : G →+ Fin n → ℤ) (cl : κ → G) {F : (Fin n → ℂ) → ℂ} (k d : Fin n → ℤ) (m : G)
    (hk : ∀ i, k i = π m i + 2 * d i) (σ : ℤˣ) (z : AddMonoidAlgebra ℤ G) (s : Fin n → ℂ)
    (h : (∏ j, (exp (-(2 * ∑ i, (π (cl j) i : ℂ) * s i)) - 1)) *
        (exp (∑ i, (π m i : ℂ) * s i) * F s) =
      ((σ : ℤ) : ℂ) * z.coeff.sum fun c r =>
        (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i))) :
    (∏ j, (exp (-(2 * ∑ i, (π (cl j) i : ℂ) * s i)) - 1)) *
        ((∏ i, exp ((k i : ℂ) * s i)) * F s) =
      ((σ : ℤ) • z).coeff.sum fun c r =>
        (r : ℂ) * exp (-(2 * ∑ i, ((-d i + π c i : ℤ) : ℂ) * s i)) := by
  have hd : (∏ i, exp ((k i : ℂ) * s i)) =
      exp (∑ i, (π m i : ℂ) * s i) * exp (2 * ∑ i, (d i : ℂ) * s i) := by
    rw [← exp_sum, ← exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by rw [hk i]; push_cast; ring)
  rw [hd, mul_right_comm (exp _) (exp _), ← mul_assoc, h, AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun c _ => ?_
  have he : exp (-(2 * ∑ i, (π c i : ℂ) * s i)) * exp (2 * ∑ i, (d i : ℂ) * s i) =
      exp (-(2 * ∑ i, ((-d i + π c i : ℤ) : ℂ) * s i)) := by
    rw [← exp_add]
    congr 1
    push_cast
    simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  rw [Int.cast_mul]
  linear_combination ((σ : ℤ) : ℂ) * (z.coeff c : ℂ) * he

/-- **The surgery data of Turaev's theorems.**  One link presents `M`; `π` and `incl` read the
exterior of its tube twisted once, every structure has a field with a charge, and a field of
charge `k` has the surgery equation of its structure for every identity of the parallels whose
centre class `m` has `k = π m + 2 d`.  Through a torsor `δ` all charged fields have one
translate. -/
theorem exists_surgery_data {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (w : AlgebraicTopology.HomologyOrientation M)
    (p : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ) (hp : p ≠ 0) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace X.carrier)
      (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M) (L : Canon.SpatialFramedLink)
      (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
      (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
      (γ : Fin L.numComponents → C(Circle, X.carrier))
      (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
      (fA : (Fin L.numComponents → ℂ) → ℂ)
      (π : (linkPiece ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.twist fun _ => 1)
        o3).H →+ Fin L.numComponents → ℤ)
      (incl : (linkPiece ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.twist fun _ => 1)
        o3).H →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      L.numComponents ≠ 0 ∧
      (Manifold.Orientation.ofOther X.orientation).Preserves o e ∧
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      Manifold3.IsSurgeryMap o3 (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere 0 1
        (Manifold.Orientation.ofOther X.orientation) ψ ∧
      (∀ i (z : Circle),
        γ i z = ψ ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere i (0, (z : ℂ)))) ∧
      ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.twist fun _ => 1).PreservesOrientation
        o3 ∧
      (Link.ofPeriodOne L.toLink (Equiv.refl _)).toPeriodOne.IsAlexanderConwayFunction fA ∧
      (∀ i, π (((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.twist fun _ => 1).pieceMeridian
        i) = Pi.single i 1) ∧
      (∀ i, singularHomologyCongr ℤ e.toHomeomorph 1
          (integralH1.map (γ i) integralH1.circleGenerator) = μ i) ∧
      (∀ c, incl c = ∑ i, π c i • μ i) ∧
      (∀ i, p (μ i) ≠ 0) ∧
      (∀ (q : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ) i,
        q (incl ((linkPiece ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.twist fun _ => 1)
          o3).classMap (integralH1.map ((linkPiece ((Tube.ofPeriodOne hg.tubes
            (Equiv.refl _)).toSphere.twist fun _ => 1) o3).torus i)
            (integralH1.map torusAxisFst integralH1.circleGenerator)))) =
        q (μ i)) ∧
      (∀ S : SmoothEulerStructure (𝓡∂ 3) M, ∃ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
        (k : Fin L.numComponents → ℤ), SmoothEulerStructure.mk v hv = S ∧
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv)) k) ∧
      (∀ {T : TriangulationB M} [Topology.CWComplex (univ : Set M)]
          [Topology.CWComplex.Finite (univ : Set M)] {e₀ : Topology.CWComplex.EulerStructure M}
          (δ : SmoothEulerStructure (𝓡∂ 3) M → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
        (∀ S, SmoothEulerStructure.IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S) →
        ∀ (v v' : ∀ x : M, TangentSpace (𝓡∂ 3) x)
          (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
          (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v')
          (k k' : Fin L.numComponents → ℤ),
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv)) k →
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv')) k' →
        ∀ c d d' : Fin L.numComponents → ℤ, (∀ j, k j = c j + 2 * d j) →
          (∀ j, k' j = c j + 2 * d' j) →
          δ (SmoothEulerStructure.mk v hv) - ∑ j, d j • μ j =
            δ (SmoothEulerStructure.mk v' hv') - ∑ j, d' j • μ j) ∧
      ∀ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
        (k : Fin L.numComponents → ℤ),
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv)) k →
        ∀ (η : Fin L.numComponents → ℤˣ) (σ' : ℤˣ) (z : AddMonoidAlgebra ℤ
            (linkPiece ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.twist fun _ => 1)
              o3).H) (m : (linkPiece ((Tube.ofPeriodOne hg.tubes
                (Equiv.refl _)).toSphere.twist fun _ => 1) o3).H)
          (d : Fin L.numComponents → ℤ) (_ : ∀ i, k i = π m i + 2 * d i)
          (_ : ∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
            (∏ j, (exp (-(2 * ∑ i, (π ((linkPiece ((Tube.ofPeriodOne hg.tubes
              (Equiv.refl _)).toSphere.twist fun _ => 1) o3).classMap (integralH1.map
                ((linkPiece ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.twist fun _ => 1)
                  o3).torus j) (integralH1.map torusAxisFst integralH1.circleGenerator))) i : ℂ) *
                    s i)) - 1)) * (exp (∑ i, (π m i : ℂ) * s i) * fA s) =
              ((σ' : ℤ) : ℂ) * z.coeff.sum fun c r =>
                (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i))),
          ∃ ν' : ℤˣ, ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3)
              (SmoothEulerStructure.mk v hv) w q₀ →
            q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
                (∏ b : Fin L.numComponents ⊕ Fin L.numComponents,
                  (single (-(Sum.elim (fun i => (η i : ℤ) • μ i)
                    (incl ∘ fun j => (linkPiece ((Tube.ofPeriodOne hg.tubes
                      (Equiv.refl _)).toSphere.twist fun _ => 1) o3).classMap (integralH1.map
                        ((linkPiece ((Tube.ofPeriodOne hg.tubes
                          (Equiv.refl _)).toSphere.twist fun _ => 1) o3).torus j)
                        (integralH1.map torusAxisFst integralH1.circleGenerator))) b)) 1 - 1))) =
              algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
                ((ν' : ℤ) • mapDomain (fun c =>
                  -((∑ i, (-d i + if η i = 1 then 1 else 0) • μ i) + incl c)) z)) := by
  obtain ⟨X, hX, e, L, τ, ψ, σ, hg, μ, fA, hn, he, hτ, hmap, hcirc, hpμ, hfA, hS, htr, heq⟩ :=
    exists_surgery_equation o w p hp
  choose γ₀ γ hγ₀ hγ hμ using hcirc
  have hμ' : ∀ i, singularHomologyCongr ℤ e.toHomeomorph 1
      (integralH1.map (γ i) integralH1.circleGenerator) = μ i := fun i =>
    (singularHomologyCongr_map_circleGenerator e.toHomeomorph (γ i)).trans (hμ i).symm
  have : NeZero L.numComponents := ⟨hn⟩
  obtain ⟨hR, π, incl, hπ, hincl, hpar⟩ := exists_twist_exterior_hom
    (Manifold.Orientation.ofOther X.orientation) hmap γ hγ e.toHomeomorph μ hμ'
  refine ⟨X, hX, e, L, τ, ψ, σ, hg, γ, μ, fA, π, incl, hn, he, hτ, hmap, hγ, hR,
    isConway_toPeriodOne hfA, hπ, hμ', hincl, hpμ, hpar, hS, @htr,
    fun v hv k hk η σ' z m d hd hid => ?_⟩
  obtain ⟨ν', hν'⟩ := heq v hv k hk π incl hincl η _ (fun i => -d i)
    ((σ' : ℤ) • z) fun s hs => eval_translate π _ k d m hd σ' z s (hid s hs)
  refine ⟨ν' * σ', fun q₀ hq₀ => (hν' q₀ hq₀).trans ?_⟩
  refine congrArg _ (congrArg _ ?_)
  rw [Units.val_mul, mul_smul]
  exact congrArg _ (map_zsmul (AddMonoidHom.mk' (mapDomain _) (mapDomain_add _)) _ z)

end SeibergWitten.TorsionSide

end
