import Canon.Bridge.Proofs.QuantumRep.SurfaceGroupImage
import Canon.Lemmas.Links3.Proofs.QuantumRep.QuantumRepresentation

/-!
# Quantum representations of surface groups

The proofs say by a relation, `Canon.QuantumRep.IsSurfaceGroupImage`, which operators are the images
of a loop class under the quantum representations of a surface group.  Officially these images are
the values of the representation `QuantumRep.surfaceGroupRep`.  On a connected closed surface, at a
primitive `4r`-th root of unity with `2 ≤ r`, the relation says that the operators are these values,
under an isomorphism of the operator spaces for each colour.

## Main results

* `Published3.Links.SurfaceGroupImage.isPointPush_iff`: the two notions of a point push agree.
* `Published3.Links.SurfaceGroupImage.exists_equiv_isSurfaceGroupImage_iff`: the operators related
  to a loop class are the values of the official representation.
-/

open Function Module Set
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace Published3.Links.SurfaceGroupImage

section PointPush

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Every stage of a smooth family of diffeomorphisms from the identity preserves orientation. -/
theorem isOrientationPreserving_of_family (o : Canon.ManifoldOrientation I S)
    {Φ : ℝ → (S ≃ₘ⟮I, I⟯ S)} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun z : ℝ × S => Φ z.1 z.2)
    (h0 : ∀ x, Φ 0 x = x) (t : ℝ) : Canon.IsOrientationPreserving o o (Φ t) := by
  intro w
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hΦt : ContMDiff (𝓘(ℝ).prod I) I ∞ fun z : ℝ × S => Φ (t * z.1) z.2 :=
    hΦ.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have h := Canon.preservesOrientation_family (f := fun z : ℝ × S => Φ (t * z.1) z.2)
    (fun _ => (hΦt.of_le (by simp)).contMDiffAt)
    (fun s => Canon.bijective_differential_of_leftInverse
      ((Φ (t * s)).contMDiff.mdifferentiableAt (by simp))
      ((Φ (t * s)).symm.contMDiff.mdifferentiableAt (by simp)) (Φ (t * s)).symm_apply_apply)
    (o.orient w) o (by
      simp only [mul_zero]
      rw [show (fun v => Φ 0 v) = id from funext h0, h0]
      exact Canon.isOrientationPreserving_id o w)
  simpa only [mul_one] using h

/-- On a manifold without boundary, the diffeomorphisms that push a point along a loop class in the
proofs are those that push it along the class officially. -/
theorem isPointPush_iff [BoundarylessManifold I S] (o : Manifold.Orientation I S) {x₀ : S}
    {γ : FundamentalGroup S x₀} {φ : S ≃ₘ⟮I, I⟯ S} {f : Surface.diffeoGroup o {x₀}}
    (hf : ∀ x, (f : S ≃ₜ S) x = φ x) :
    Canon.IsPointPush x₀ γ φ ↔ Surface.IsPushAlong o x₀ γ f := by
  constructor
  · rintro ⟨Φ, hΦ, h0, h1, -, hp⟩
    refine ⟨fun t => (Φ t).toHomeomorph, fun t => ?_, hΦ, Homeomorph.ext h0,
      Homeomorph.ext fun x => (h1 x).trans (hf x).symm, hp⟩
    refine (Surface.mem_diffeoGroup_iff_other o ∅).2 ⟨⟨(Φ t).contMDiff, (Φ t).symm.contMDiff⟩,
      isOrientationPreserving_of_family o.toOther hΦ h0 t, by simp⟩
  · rintro ⟨F, hF, hFs, hF0, hF1, hp⟩
    refine ⟨fun t =>
      { toEquiv := (F t).toEquiv
        contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hF t)
        contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hF t) }, hFs,
      fun x => DFunLike.congr_fun hF0 x, fun x => (DFunLike.congr_fun hF1 x).trans (hf x),
      fun t x hx => ?_, hp⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

end PointPush

/-- At a primitive `4r`-th root of unity the colours of the proofs are the numbers below `r - 1`. -/
theorem coe_lt {r : ℕ} (hr : 2 ≤ r) (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)})
    (n : Canon.QuantumRep.suTwoColours (orderOf ((A : ℂˣ) ^ 4))) : (n : ℕ) < r - 1 := by
  have h : (n : ℕ) < orderOf ((A : ℂˣ) ^ 4) - 1 := Finset.mem_range.1 n.2
  have hord : orderOf ((A : ℂˣ) ^ 4) = r := (A.2.pow (by omega) rfl).eq_orderOf.symm
  omega

variable (S : BordismB.ClosedOrientedManifold 2) [ConnectedSpace S.carrier]

/-- The coloured quantum representation, for a set of marked points that is known to be finite. -/
theorem exists_equiv_of_eq_coe {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
    {P' : Set S.carrier} {P : Finset S.carrier} (hP : P' = P)
    (c : ConnectedComponents ((𝓡 2).boundary S.carrier) → ℕ)
    (n : Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))) :
    ∃ Ψ : OperatorSpace S.orientation P' A c (fun _ => (n : ℕ)) ≃ₗ[ℂ]
        Canon.QuantumRep.ColouredOperatorAlgebra S.orientation.toOther ℂ A (P := P) fun _ => n,
      ∀ (f : Surface.diffeoGroup S.orientation P')
        (g : Canon.markedDiffeomorphismGroup S.orientation.toOther (P : Set S.carrier)),
        (g : S.carrier ≃ₜ S.carrier) = f → ∀ hf hg x,
          Ψ (rep S.orientation P' A c (fun _ => (n : ℕ)) (QuotientGroup.mk f) hf x) =
            Canon.colouredQuantumRepresentation S.orientation.toOther ℂ A (fun _ => n)
              ⟨Canon.MappingClassGroup.mk S.orientation.toOther _ g, hg⟩ (Ψ x) := by
  subst hP
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨Ψ, -, hΨ⟩ := QuantumRepresentation.exists_equiv_colouredOperatorAlgebra hp hA S P c
    (d := fun _ => (n : ℕ)) fun _ => n.2
  refine ⟨Ψ, fun f g hfg hf hg x => ?_⟩
  obtain rfl : g = Surface.diffeoGroupEquivOther S.orientation _ f := Subtype.ext hfg
  exact (hΨ f hf).2 x

/-- **The quantum representation of a surface group.**  On a connected closed surface, at a
primitive `4r`-th root of unity `A` with `2 ≤ r`, there is for each colour an isomorphism of the
official operator space and the operator algebra of the proofs, such that in the proofs operators
are the image of a loop class exactly when the isomorphisms carry to them the values of the official
representation at the class. -/
theorem exists_equiv_isSurfaceGroupImage_iff {r : ℕ} (hr : 2 ≤ r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) (x₀ : S.carrier) :
    ∃ Ψ : ∀ n : Canon.QuantumRep.suTwoColours (orderOf ((A : ℂˣ) ^ 4)),
        OperatorSpace S.orientation {x₀} (A : ℂˣ) 0 (fun _ => (n : ℕ)) ≃ₗ[ℂ]
          Canon.QuantumRep.ColouredOperatorAlgebra S.orientation.toOther ℂ (A : ℂˣ)
            (P := {x₀}) fun _ => n,
      ∀ γ ρ, Canon.QuantumRep.IsSurfaceGroupImage S.orientation.toOther x₀ (A : ℂˣ) γ ρ ↔
        ∀ n x, ρ n (Ψ n x) =
          Ψ n (surfaceGroupRep S.orientation x₀ r A γ ⟨n, coe_lt hr A n⟩ x) := by
  have hord : orderOf ((A : ℂˣ) ^ 4) = r := (A.2.pow (by omega) rfl).eq_orderOf.symm
  have hx₀ : (𝓡 2).IsInteriorPoint x₀ := BoundarylessManifold.isInteriorPoint
  choose Ψ hΨ using exists_equiv_of_eq_coe S (p := 2 * r) (by omega)
    (A.2.eq_orderOf.symm.trans (by ring)) (P' := {x₀}) (P := {x₀}) (Finset.coe_singleton x₀).symm 0
  have key (γ : FundamentalGroup S.carrier x₀) (f : Surface.diffeoGroup S.orientation {x₀})
      (hf : Surface.IsPushAlong S.orientation x₀ γ f)
      (g : Canon.markedDiffeomorphismGroup S.orientation.toOther
        (({x₀} : Finset S.carrier) : Set _))
      (hgf : (g : S.carrier ≃ₜ S.carrier) = f)
      (n : Canon.QuantumRep.suTwoColours (orderOf ((A : ℂˣ) ^ 4))) (hg) (x) :
      Ψ n (surfaceGroupRep S.orientation x₀ r A γ ⟨n, coe_lt hr A n⟩ x) =
        Canon.colouredQuantumRepresentation S.orientation.toOther ℂ (A : ℂˣ) (fun _ => n)
          ⟨Canon.MappingClassGroup.mk S.orientation.toOther _ g, hg⟩ (Ψ n x) := by
    rw [surfaceGroupRep]
    simp only [← hf.mk_eq_pointPush hx₀]
    exact hΨ n f g hgf _ hg x
  refine ⟨Ψ, fun γ ρ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨-, -, φ, g, hφ, hg, h⟩ n x
    obtain ⟨hgn, hρ⟩ := h n
    let f : Surface.diffeoGroup S.orientation {x₀} := ⟨(g : S.carrier ≃ₜ S.carrier),
      (Surface.mem_diffeoGroup_iff_other _ _).2 (Finset.coe_singleton x₀ ▸ g.2)⟩
    rw [hρ, key γ f ((isPointPush_iff S.orientation hg).1 hφ) g rfl n hgn]
  · obtain ⟨f, hf⟩ := Surface.exists_isPushAlong S.orientation hx₀ γ
    obtain ⟨k, hk⟩ := FurtherNotions.PointAction.exists_isOfType S
    let φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.carrier :=
      { toEquiv := (f : S.carrier ≃ₜ S.carrier).toEquiv
        contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
        contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2 }
    let g : Canon.markedDiffeomorphismGroup S.orientation.toOther
        (({x₀} : Finset S.carrier) : Set _) :=
      ⟨f, (Finset.coe_singleton x₀).symm ▸ (Surface.mem_diffeoGroup_iff_other _ _).1 f.2⟩
    refine ⟨⟨k, hk.isSurfaceOfType⟩, hr.trans_eq hord.symm, φ, g,
      (isPointPush_iff S.orientation fun _ => rfl).2 hf, fun _ => rfl, fun n => ⟨fun _ => rfl,
        AlgEquiv.ext fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := (Ψ n).surjective y
    exact (h n x).trans (key γ f hf g rfl n _ x)

end Published3.Links.SurfaceGroupImage
