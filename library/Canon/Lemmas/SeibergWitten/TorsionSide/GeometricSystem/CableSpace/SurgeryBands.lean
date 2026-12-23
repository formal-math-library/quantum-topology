/-
The centred bands of the cable of a surgery presentation.
-/
import Canon.Lemmas.Kirby.BraidExterior.SameExteriorTrans
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.Chain
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.MultiplicativeMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Value
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.TwistReparam
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings

/-!
# The bands of a surgery presentation

Let an integral surgery along a link of the 3-sphere be given with a class positive on the
meridians whose numbers are also the values on the parallels of the tube twisted once.  Centred
bands lead from the complement of the link, in coordinates of its tori which respect the product,
to the complement of a link with the exterior of the cable.  That is matched along linear changes
of the tori with the exterior of the closed braid, so its centred value is that of the braid up
to a sign.

## Main results

* `SeibergWitten.TorsionSide.exists_value_eq_closure`: the exterior of a closed braid.
* `SeibergWitten.TorsionSide.BraidExteriors.exists_surgeryBands`: the bands.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Metric Knot SingularHomology GroupRing AddMonoidAlgebra
open Manifold3.EightResolution (torusAxisFst torusAxisSnd)

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Comparison} {J : Valuation (geometricSystem K)}
  {Z : Centring (geometricSystem K)}

/-- A decoration and the chains from it in coordinates which give the same piece. -/
private theorem exists_transport {E E' : TorusManifold} (h : E' = E) (c : E.H →+ ℤ)
    (c' : E'.H →+ ℤ) (hc : HEq c' c) (b : K.Base E) :
    ∃ b' : K.Base E', ∀ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ)
      (ks : List ℤ) (q : CablePath J (K.piece E' b') c' N cN ks), q.IsCentred Z →
        ∃ q' : CablePath J (K.piece E b) c N cN ks, q'.IsCentred Z := by
  subst h
  obtain rfl := eq_of_heq hc
  exact ⟨b, fun N cN ks q hq => ⟨q, hq⟩⟩

/-- The centred value at the exterior of a closure which is matched with a piece. -/
private theorem exists_value_eq_of_matching {E N : TorusManifold}
    (hinv : IsEndMatchingInvariant J Z E N) (F : EndMatching E N) (hF : ∃ L, F.IsLinear L)
    (b : K.Base E) (b' : K.Base N) (α : N.H →+ ℤ) (hα : N.IsAdmissible α) :
    ∃ σ : ℤˣ, Z.value J (K.piece N b') α = HahnSeries.single 0 (σ : ℤ) *
      Z.value J (K.piece E b) (α.comp (TorusManifold.mapH F.map)) := by
  obtain ⟨s, σ, hv, hc⟩ := hinv F hF b b' α hα
  refine ⟨σ, ?_⟩
  erw [Centring.value, Centring.value, hv,
    doubledSeries_seriesAction (J.isFiniteBelow_valueAlong
      (show (geometricSystem K).IsAdmissible (K.piece E b) _ from
        (F.isAdmissible_comp_iff α).2 hα)), doubleHom_single]
  rw [← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul,
    mul_one, zero_add]
  erw [hc]
  rfl

/-- The complement in the coordinates of the tube twisted once, with the values of the class on
the meridians and, by the linking numbers, on the parallels. -/
private theorem exists_twistStart {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (R : Tube L)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ)))) (a : Fin n → ℕ)
    (c : (closedPiece oM).H →+ ℤ)
    (hca : ∀ i, c ((closedPiece oM).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) = (a i : ℤ))
    (hT : (R.twist fun _ => 1).PreservesOrientation o3)
    (hl : ∀ i, ∑ j, L.linkingMatrix
      (fun l => ((R.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) =
        (a i : ℤ))
    (φ : Fin n → TorusDiffeomorph) (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    (i₀ : C(((linkPiece R o3).reparam φ).carrier, M)) (hi₀ : ∀ y, i₀ y = g y.1)
    (b₀ : K.Base ((linkPiece R o3).reparam φ)) :
    ∃ (φ' : Fin n → TorusDiffeomorph) (_ : ∀ i x y, φ' i (x * y) = φ' i x * φ' i y)
      (c' : (linkPiece (R.twist fun _ => 1) o3).H →+ ℤ)
      (b' : K.Base ((linkPiece (R.twist fun _ => 1) o3).reparam φ')),
      (∀ i, c' ((R.twist fun _ => 1).pieceMeridian i) = (a i : ℤ)) ∧
      (∀ i, c' ((linkPiece (R.twist fun _ => 1) o3).classMap (integralH1.map
        ((linkPiece (R.twist fun _ => 1) o3).torus i)
        (integralH1.map torusAxisFst integralH1.circleGenerator))) = (a i : ℤ)) ∧
      ∀ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ) (ks : List ℤ)
        (q : CablePath J (K.piece ((linkPiece (R.twist fun _ => 1) o3).reparam φ') b') c' N cN ks),
        q.IsCentred Z → ∃ q' : CablePath J (K.piece ((linkPiece R o3).reparam φ) b₀)
          (c.comp (TorusManifold.mapH i₀)) N cN ks, q'.IsCentred Z := by
  let T := R.twist fun _ => 1
  let sh : TorusDiffeomorph := slopeDiffeomorph 1 0 1 1 (by simp)
  let φ' : Fin n → TorusDiffeomorph := fun i => (φ i).trans sh.symm
  have hφ' : ∀ i x y, φ' i (x * y) = φ' i x * φ' i y := fun i x y => by
    show sh.symm (φ i (x * y)) = sh.symm (φ i x) * sh.symm (φ i y)
    rw [hφ, TorusDiffeomorph.symm_map_mul (slopeDiffeomorph_mul _ _ _ _ _)]
  have hE : (linkPiece T o3).reparam φ' = (linkPiece R o3).reparam φ :=
    TorusManifold.reparam_eq_of_eq (linkPiece_twist R o3 _) φ φ' HEq.rfl
  let c' : (linkPiece T o3).H →+ ℤ := c.comp (TorusManifold.mapH i₀)
  have hval : ∀ i, c' ((linkPiece T o3).classMap (integralH1.map ((linkPiece T o3).torus i)
      (integralH1.map torusAxisSnd integralH1.circleGenerator))) = (a i : ℤ) := fun i => by
    rw [← hca i, ← integralH1.map_comp_apply]
    show c ((closedPiece oM).classMap (integralH1.map i₀
      (integralH1.map (((linkPiece T o3).torus i).comp torusAxisSnd)
        integralH1.circleGenerator))) = _
    refine (congrArg (fun v => c ((closedPiece oM).classMap v)) (integralH1.map_comp_apply i₀
      (((linkPiece T o3).torus i).comp torusAxisSnd) _).symm).trans ?_
    refine congrArg (fun f => c ((closedPiece oM).classMap
      (integralH1.map f integralH1.circleGenerator))) (ContinuousMap.ext fun z => ?_)
    refine (hi₀ _).trans (Eq.trans ?_ (hμ i z).symm)
    show g (punctMap T i (((1 : Circle), z), 0)) = _
    refine congrArg g ?_
    simp [punctMap, T]
    exact R.twist_apply_zero _ _ _
  obtain ⟨d, hdm, hdp⟩ := exists_linkPiece_hom (o := o3) T hT fun i => (a i : ℤ)
  have hcd : c' = d := linkPiece_hom_ext (o := o3) T fun i => (hval i).trans (hdm i).symm
  obtain ⟨b', hback⟩ := exists_transport (J := J) (Z := Z) hE (c.comp (TorusManifold.mapH i₀)) c'
    HEq.rfl b₀
  refine ⟨φ', hφ', c', b', fun i => (congrArg c' (T.pieceMeridian_eq i)).trans (hval i),
    fun i => ?_, hback⟩
  rw [hcd]
  refine (hdp i).trans ?_
  simp only [smul_eq_mul]
  exact hl i

/-- A piece with the exterior of a closure, in coordinates of its tori which respect the product,
is matched with that exterior, so with the classes one on the meridians it has its centred
value. -/
theorem exists_value_eq_closure {m : ℕ}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (S : Tube L')
    (hinv : ∀ E M, IsEndMatchingInvariant J Z E M) (d : Σ x, BraidClosure x)
    (hS : S.SameExterior d.2.tube) (ψ : Fin m → TorusDiffeomorph)
    (hψ : ∀ i x y, ψ i (x * y) = ψ i x * ψ i y) (bS : K.Base ((linkPiece S o3).reparam ψ))
    (bC : K.Base (BraidClosure.exterior d)) (cS : (linkPiece S o3).H →+ ℤ)
    (hcS : ∀ i, cS (S.pieceMeridian i) = 1) :
    ∃ σ : ℤˣ, Z.value J (K.piece (BraidClosure.exterior d) bC) (BraidClosure.meridianClass d) =
      HahnSeries.single 0 (σ : ℤ) *
        Z.value J (K.piece ((linkPiece S o3).reparam ψ) bS) cS := by
  obtain ⟨e, k, F, ho, hend, -, -, -, hcls⟩ := hS.exists_piece_diffeomorph
  let F' : EndMatching ((linkPiece S o3).reparam ψ) (BraidClosure.exterior d) :=
    { diffeo := F
      preserves := ho
      ends := e
      torusMap := fun i => (slopeDiffeomorph 1 0 (k (e i)) 1 (by simp)).trans (ψ (e i)).symm
      diffeo_torusEnd := fun i q s hs => by
        show F (punctEnd S (e i) (ψ (e i) ((ψ (e i)).symm (slopeDiffeomorph 1 0 (k (e i)) 1
          (by simp) q)), s)) = _
        rw [(ψ (e i)).apply_symm_apply]
        have hq : slopeDiffeomorph 1 0 (k (e i)) 1 (by simp) q =
            (q.1, q.1 ^ k (e i) * q.2) := by
          show ((q.1 ^ (1 : ℤ) * q.2 ^ (0 : ℤ), q.1 ^ k (e i) * q.2 ^ (1 : ℤ)) : Torus) = _
          simp
        rw [hq]
        exact hend i q.1 q.2 s hs }
  have hF' : ∃ R, F'.IsLinear R := F'.exists_isLinear_of_mul fun i x y => by
    show (ψ (e i)).symm (slopeDiffeomorph _ _ _ _ _ (x * y)) = _
    rw [slopeDiffeomorph_mul, TorusDiffeomorph.symm_map_mul (hψ _)]
    rfl
  have hclass : (BraidClosure.meridianClass d).comp (TorusManifold.mapH F'.map) = cS :=
    hcls (fun _ => 1) cS _ hcS (BraidClosure.meridianClass_pieceMeridian d)
  obtain ⟨σ, hσ⟩ := exists_value_eq_of_matching (hinv _ _) F' hF' bS bC
    (BraidClosure.meridianClass d) (BraidClosure.isAdmissible_meridianClass d)
  exact ⟨σ, hclass ▸ hσ⟩

/-- **The bands of a surgery presentation.**  From the complement of the link, in coordinates of
its tori which respect the product, centred bands lead to a piece with the centred value of the
exterior of the closed braid, up to a sign. -/
theorem BraidExteriors.exists_surgeryBands (B : BraidExteriors J)
    (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
      [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
        ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
          K.IsGlueComparison b b₂ bM f s σ)
    (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
      (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
        φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
        ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
          ⇑(single e (ε : ℤ) *
            (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
            AddMonoidAlgebra ℤ ℤ).coeff ∧
          Z.centre (K.piece P b) φ +
            (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0)
    (hinv : ∀ E M, IsEndMatchingInvariant J Z E M)
    (hexterior : ∀ (x : Σ n, Braid.BraidGroup n) (C : BraidClosure x),
      ∃ (bC : K.Base (BraidClosure.exterior ⟨x, C⟩)) (ν : ℤˣ),
        Z.value J (B.piece x) (B.cls x) = HahnSeries.single 0 (ν : ℤ) *
          Z.value J (K.piece (BraidClosure.exterior ⟨x, C⟩) bC)
            (BraidClosure.meridianClass ⟨x, C⟩))
    {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (R : Tube L)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ)))) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i)
    (c : (closedPiece oM).H →+ ℤ)
    (hca : ∀ i, c ((closedPiece oM).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) = (a i : ℤ))
    (hT : (R.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3))
    (hl : ∀ i, ∑ j, L.linkingMatrix
      (fun l => ((R.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) =
        (a i : ℤ))
    {r : ℕ} (β : Braid.BraidGroup (r + 1)) (C : Braid.ClosureTube β)
    (hsame : ((R.twist fun _ => 1).cableTube a).SameExterior C.tube)
    (φ : Fin n → TorusDiffeomorph) (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    (i₀ : C(((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).carrier, M))
    (hi₀ : ∀ y, i₀ y = g y.1)
    (b₀ : K.Base ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ)) :
    ∃ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ)
      (q : CablePath J (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b₀)
        (c.comp (TorusManifold.mapH i₀)) N cN
        (List.ofFn fun i => List.replicate (a i - 1) (a i : ℤ)).flatten),
      q.IsCentred Z ∧ ∃ ν : ℤˣ, Z.value J (B.piece ⟨r + 1, β⟩) (B.cls ⟨r + 1, β⟩) =
        HahnSeries.single 0 (ν : ℤ) * Z.value J N cN := by
  obtain ⟨φ', hφ', c', b', hcm, hcp, hback⟩ :=
    exists_twistStart (J := J) (Z := Z) R g μ hμ a c hca hT hl φ hφ i₀ hi₀ b₀
  obtain ⟨L', S, ψ, bS, cS, q, hq, hS, hcS, hψ⟩ := exists_cablePath hglue hpants
    (a := a) (l := fun i => (a i : ℤ)) (fun i => by exact_mod_cast Nat.one_le_iff_ne_zero.1 (ha i))
    hT ha φ' hφ' b' c' hcm hcp
  obtain ⟨q', hq'⟩ := hback (K.piece ((linkPiece S o3).reparam ψ) bS) cS
    (List.ofFn fun i => List.replicate (a i - 1) (a i : ℤ)).flatten q hq
  obtain ⟨bC, ν, hν⟩ := hexterior ⟨r + 1, β⟩ C
  obtain ⟨σ, hσ⟩ := exists_value_eq_closure S hinv ⟨⟨r + 1, β⟩, C⟩ (hS.trans hsame) ψ hψ bS bC cS
    hcS
  refine ⟨K.piece ((linkPiece S o3).reparam ψ) bS, cS, q', hq', ν * σ, ?_⟩
  rw [hν, hσ, ← mul_assoc, HahnSeries.single_mul_single, zero_add, Units.val_mul]

end SeibergWitten.TorsionSide

end
