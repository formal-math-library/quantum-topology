/-
Surgeries as drillings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Reparam
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Manifold3.SurgeryMap

/-!
# A surgery, drilled along its cores

A smooth surgery along a tube is drilled along its new solid tori by the complement of the old
link, whose torus coordinates are changed by the matrices of the coefficients.

## Main definitions

* `SeibergWitten.TorsionSide.slopeDiffeomorph`: an integral matrix of determinant one acting on
  the torus.

## Main results

* `SeibergWitten.TorsionSide.Drilling.exists_of_isSurgeryMap`: the drilling.
* `SeibergWitten.TorsionSide.exists_drilling_core_eq_neg`: with coefficients `0 / 1` the
  cores are the meridians, reversed.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The map of the torus of an integral matrix, monomial in both coordinates. -/
private def monomialMap (s q r p : ℤ) (x : Torus) : Torus :=
  (x.1 ^ s * x.2 ^ q, x.1 ^ r * x.2 ^ p)

private theorem contMDiff_circle_zpow (k : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ fun a : Circle => a ^ k := by
  cases k with
  | ofNat m => simpa using contMDiff_pow m
  | negSucc m => simpa [zpow_negSucc] using (contMDiff_pow (G := Circle) (m + 1)).inv

private theorem contMDiff_monomialMap (s q r p : ℤ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (monomialMap s q r p) :=
  (((contMDiff_circle_zpow s).comp contMDiff_fst).mul
      ((contMDiff_circle_zpow q).comp contMDiff_snd)).prodMk
    (((contMDiff_circle_zpow r).comp contMDiff_fst).mul
      ((contMDiff_circle_zpow p).comp contMDiff_snd))

private theorem monomialMap_monomialMap (s q r p s' q' r' p' : ℤ) (x : Torus) :
    monomialMap s q r p (monomialMap s' q' r' p' x) =
      monomialMap (s * s' + q * r') (s * q' + q * p') (r * s' + p * r') (r * q' + p * p') x := by
  simp only [monomialMap, mul_zpow, ← zpow_mul, zpow_add]
  refine Prod.ext ?_ ?_ <;>
    · rw [mul_comm s' _, mul_comm q' _, mul_comm r' _, mul_comm p' _]
      ac_rfl

/-- An integral matrix of determinant one acting on the torus. -/
def slopeDiffeomorph (p q r s : ℤ) (h : s * p - q * r = 1) : TorusDiffeomorph where
  toFun := monomialMap s q r p
  invFun := monomialMap p (-q) (-r) s
  left_inv x := by
    rw [monomialMap_monomialMap, show p * s + -q * r = 1 by linarith,
      show p * q + -q * p = 0 by ring, show -r * s + s * r = 0 by ring,
      show -r * q + s * p = 1 by linarith]
    simp [monomialMap]
  right_inv x := by
    rw [monomialMap_monomialMap, show s * p + q * -r = 1 by linarith,
      show s * -q + q * s = 0 by ring, show r * p + p * -r = 0 by ring,
      show r * -q + p * s = 1 by linarith]
    simp [monomialMap]
  contMDiff_toFun := contMDiff_monomialMap s q r p
  contMDiff_invFun := contMDiff_monomialMap p (-q) (-r) s

theorem slopeDiffeomorph_exp (p q r s : ℤ) (h : s * p - q * r = 1) (t θ : ℝ) :
    slopeDiffeomorph p q r s h (Circle.exp t, Circle.exp θ) =
      (Circle.exp (q * θ + s * t), Circle.exp (p * θ + r * t)) := by
  show monomialMap s q r p _ = _
  simp only [monomialMap, Circle.exp_add, Circle.exp_intCast_mul]
  exact Prod.ext (mul_comm _ _) (mul_comm _ _)

/-- An integral change of coordinates respects the product of the torus. -/
theorem slopeDiffeomorph_mul (p q r s : ℤ) (h : s * p - q * r = 1) (x y : Torus) :
    slopeDiffeomorph p q r s h (x * y) =
      slopeDiffeomorph p q r s h x * slopeDiffeomorph p q r s h y :=
  Prod.ext (show (x.1 * y.1) ^ s * (x.2 * y.2) ^ q = x.1 ^ s * x.2 ^ q * (y.1 ^ s * y.2 ^ q) by
      rw [mul_zpow, mul_zpow]; ac_rfl)
    (show (x.1 * y.1) ^ r * (x.2 * y.2) ^ p = x.1 ^ r * x.2 ^ p * (y.1 ^ r * y.2 ^ p) by
      rw [mul_zpow, mul_zpow]; ac_rfl)

namespace Drilling

variable {M E : TorusManifold} {n : ℕ} {T : TorusTubes M n} (d : Drilling T E)

/-- The core of a tube is the loop along the first coordinate of its torus, in the homology of
the manifold with its torsion. -/
theorem map_core_tube (i : Fin n) :
    integralH1.map ((T.tube i).comp (zeroSection Circle ℂ)) integralH1.circleGenerator =
      integralH1.map d.incl (integralH1.map (E.torus (d.endEquiv (Sum.inl i)))
        (integralH1.map ⟨fun z => (z, 1), by fun_prop⟩ integralH1.circleGenerator)) := by
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  have h : (T.tube i).comp (zeroSection Circle ℂ) =
      (T.tube i).comp ((zeroSection Circle ℂ).comp (ContinuousMap.fst.comp
        (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × ℂ)))) := rfl
  rw [h, integralH1.map_eq_of_homotopic ((ContinuousMap.Homotopic.refl (T.tube i)).comp
    (homotopic_zeroSection (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × ℂ))).symm)]
  refine congrArg (fun f => integralH1.map f integralH1.circleGenerator)
    (ContinuousMap.ext fun z => ?_)
  show T.tube i (z, 1) = d.incl (E.torusEnd (d.endEquiv (Sum.inl i)) ((z, 1), 0))
  rw [d.incl_torusEnd]
  show _ = T.tube i (coreCoordinates ((z, 1), 0))
  congr 1
  simp [coreCoordinates]

/-- The meridian of a tube dies in the homology of the manifold. -/
theorem map_meridian (i : Fin n) :
    integralH1.map d.incl (integralH1.map (E.torus (d.endEquiv (Sum.inl i)))
      (integralH1.map ⟨fun z => (1, z), by fun_prop⟩ integralH1.circleGenerator)) = 0 := by
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  let γ : C(Circle, Circle × ℂ) := ⟨fun z => (1, z), by fun_prop⟩
  have h : d.incl.comp ((E.torus (d.endEquiv (Sum.inl i))).comp
      ⟨fun z => (1, z), by fun_prop⟩) = (T.tube i).comp γ := ContinuousMap.ext fun z => by
    show d.incl (E.torusEnd (d.endEquiv (Sum.inl i)) ((1, z), 0)) = _
    rw [d.incl_torusEnd]
    show T.tube i (coreCoordinates ((1, z), 0)) = T.tube i (1, (z : ℂ))
    congr 1
    simp [coreCoordinates]
  rw [ContinuousMap.comp_assoc, h, integralH1.map_eq_of_homotopic
    ((ContinuousMap.Homotopic.refl (T.tube i)).comp (homotopic_zeroSection γ)),
    show (T.tube i).comp ((zeroSection Circle ℂ).comp (ContinuousMap.fst.comp γ)) =
      ContinuousMap.const Circle (T.tube i (1, 0)) from rfl, integralH1.map_const,
    LinearMap.zero_apply]

/-- The core of a tube modulo torsion. -/
theorem coreClass_tube (i : Fin n) :
    TorusManifold.coreClass (T.tube i) = TorusManifold.mapH d.incl (E.classMap
      (integralH1.map (E.torus (d.endEquiv (Sum.inl i)))
        (integralH1.map ⟨fun z => (z, 1), by fun_prop⟩ integralH1.circleGenerator))) := by
  rw [TorusManifold.coreClass, TorusManifold.mapH_classMap, d.map_core_tube i]

/-- The meridian of a tube dies in the manifold. -/
theorem mapH_meridian (i : Fin n) :
    TorusManifold.mapH d.incl (E.classMap (integralH1.map (E.torus (d.endEquiv (Sum.inl i)))
      (integralH1.map ⟨fun z => (1, z), by fun_prop⟩ integralH1.circleGenerator))) = 0 := by
  rw [TorusManifold.mapH_classMap, d.map_meridian i, map_zero]

end Drilling

/-- A monomial loop on the torus in the two coordinate loops. -/
theorem map_monomialLoop (s r : ℤ) :
    integralH1.map (⟨fun z => (z ^ s, z ^ r), by fun_prop⟩ : C(Circle, Torus))
        integralH1.circleGenerator =
      s • integralH1.map ⟨fun z => (z, 1), by fun_prop⟩ integralH1.circleGenerator +
        r • integralH1.map ⟨fun z => (1, z), by fun_prop⟩ integralH1.circleGenerator := by
  rw [← map_zsmul, ← map_zsmul, ← integralH1.map_zpowMap_circleGenerator,
    ← integralH1.map_zpowMap_circleGenerator,
    ← integralH1.map_fst_add_map_snd (integralH1.map _ integralH1.circleGenerator)]
  simp only [← integralH1.map_comp_apply]
  rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Link (𝓡 3) Y n} {T : Tube L} {p q : Fin n → ℤ} {g : Y → M}

/-- **A surgery is drilled by the complement of the old link.** -/
theorem Drilling.exists_of_isSurgeryMap (hg : Manifold3.IsSurgeryMap oY T p q oM g) :
    ∃ (K : Link (𝓡 3) M n) (T' : Tube K) (r s : Fin n → ℤ)
      (hdet : ∀ i, s i * p i - q i * r i = 1)
      (d : Drilling (TorusTubes.ofTube T' oM) ((SeibergWitten.TorsionSide.linkPiece T oY).reparam
        fun i => slopeDiffeomorph (p i) (q i) (r i) (s i) (hdet i))),
      (∀ y, d.incl y = g y.1) ∧ ∀ i, d.endEquiv (Sum.inl i) = i := by
  obtain ⟨-, -, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  have hr := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hhs i).continuous) hcov hglue
    (fun i t => show K i t = h i (t, 0) by rw [← T'.core, hT'])
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y : L.complement => g y := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun _ => hes.contMDiffAt)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hoe y))
  let d : Drilling (TorusTubes.ofTube T' oM) ((SeibergWitten.TorsionSide.linkPiece T oY).reparam
      fun i => slopeDiffeomorph (p i) (q i) (r i) (s i) (hdet i)) :=
    { incl := ⟨fun y => g y.1, he.continuous⟩
      isOpenEmbedding_incl := he
      isLocalDiffeomorph_incl := hloc
      preserves_incl := by
        rw [Manifold.Orientation.eq_restrictOpens_of_preserves hoU] at hoe
        exact hoe
      range_incl := hr.trans (congrArg compl (TorusTubes.coreSet_ofTube T' oM).symm)
      endEquiv := Equiv.sumEmpty (Fin n) (Fin 0)
      incl_torusEnd := fun x ⟨⟨a, b⟩, u⟩ => by
        obtain i | j := x
        swap
        · exact j.elim0
        obtain ⟨t, rfl⟩ := (⟨Complex.arg a, Circle.exp_arg a⟩ : ∃ t, Circle.exp t = a)
        obtain ⟨θ, rfl⟩ := (⟨Complex.arg b, Circle.exp_arg b⟩ : ∃ θ, Circle.exp θ = b)
        have key := hglue i ⟨punctMap T i (slopeDiffeomorph (p i) (q i) (r i) (s i) (hdet i)
          (Circle.exp t, Circle.exp θ), u), punctMap_mem_complement T i _⟩ t (-u) θ (by
            rw [slopeDiffeomorph_exp]
            show punctMap T i ((Circle.exp _, Circle.exp _), u) = _
            rw [punctMap_exp]
            congr 2
            push_cast
            ring_nf)
        refine key.trans ?_
        show _ = T' i (Complex.arg (Circle.exp t : ℂ),
          Real.exp (-u) • (Circle.exp θ : ℂ))
        rw [T'.apply_arg_exp, hT', Complex.exp_add, ← Complex.ofReal_exp, Circle.coe_exp,
          Complex.real_smul] }
  exact ⟨K, T', r, s, hdet, d, fun _ => rfl, fun _ => rfl⟩

/-- **The cores of an integral surgery are the reversed meridians**, in the homology of the
manifold with its torsion. -/
theorem exists_drilling_core_eq_neg (hg : Manifold3.IsSurgeryMap oY T 0 1 oM g) :
    ∃ (K : Link (𝓡 3) M n) (T' : Tube K) (φ : Fin n → TorusDiffeomorph)
      (d : Drilling (TorusTubes.ofTube T' oM)
        ((SeibergWitten.TorsionSide.linkPiece T oY).reparam φ)),
      (∀ y, d.incl y = g y.1) ∧ (∀ i x y, φ i (x * y) = φ i x * φ i y) ∧
      (∀ i, ∃ s : ℤ, ∀ (t θ u : ℝ), (TorusTubes.ofTube T' oM).tube i
          (Circle.exp t, Real.exp (-u) • (Circle.exp θ : ℂ)) =
        g (T i (s * t + θ, Real.exp (-u) • (Circle.exp (-t) : ℂ)))) ∧
      ∀ (i : Fin n) (μ : C(Circle, M)),
        (∀ z : Circle, μ z = g (T i (0, (z : ℂ)))) →
          integralH1.map (((TorusTubes.ofTube T' oM).tube i).comp (zeroSection Circle ℂ))
              integralH1.circleGenerator =
            -integralH1.map μ integralH1.circleGenerator := by
  obtain ⟨K, T', r, s, hdet, d, hd, hend⟩ := Drilling.exists_of_isSurgeryMap hg
  have hr' : ∀ i, r i = -1 := fun i => by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul] at this
    omega
  refine ⟨K, T', _, d, hd, fun i x y => slopeDiffeomorph_mul _ _ _ _ _ x y,
    fun i => ⟨s i, fun t θ u => ?_⟩, fun i μ hμ => ?_⟩
  · refine (d.incl_torusEnd (Sum.inl i) ((Circle.exp t, Circle.exp θ), u)).symm.trans ?_
    rw [hend]
    refine (hd _).trans ?_
    show g (punctMap T i (slopeDiffeomorph _ _ (r i) (s i) (hdet i)
      (Circle.exp t, Circle.exp θ), u)) = _
    rw [slopeDiffeomorph_exp, punctMap_exp, hr', Complex.exp_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Circle.coe_exp, Complex.real_smul]
    simp only [Pi.zero_apply, Pi.one_apply]
    push_cast
    ring_nf
  set E := linkPiece T oY
  have hr : r i = -1 := hr' i
  -- the old coordinate loops of the torus, in the manifold
  let F : integralH1 Torus →+ integralH1 M :=
    (integralH1.map d.incl).toAddMonoidHom.comp (integralH1.map (E.torus i)).toAddMonoidHom
  let lam := integralH1.map (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Torus))
    integralH1.circleGenerator
  let mu := integralH1.map (⟨fun z => (1, z), by fun_prop⟩ : C(Circle, Torus))
    integralH1.circleGenerator
  have hnew : ∀ c : integralH1 Torus, integralH1.map d.incl
      (integralH1.map ((E.reparam fun i => slopeDiffeomorph ((0 : Fin n → ℤ) i)
        ((1 : Fin n → ℤ) i) (r i) (s i) (hdet i)).torus (d.endEquiv (Sum.inl i))) c) =
      F (integralH1.map ⟨monomialMap (s i) 1 (r i) 0, (contMDiff_monomialMap _ _ _ _).continuous⟩
        c) := fun c => by
    rw [hend]
    show _ = integralH1.map d.incl (integralH1.map (E.torus i) _)
    refine congrArg (integralH1.map d.incl) ?_
    rw [← integralH1.map_comp_apply]
    rfl
  have hmono : ∀ (a b : ℤ) (γ : C(Circle, Torus)),
      (∀ z, monomialMap (s i) 1 (r i) 0 (γ z) = (z ^ a, z ^ b)) →
      integralH1.map ⟨monomialMap (s i) 1 (r i) 0, (contMDiff_monomialMap _ _ _ _).continuous⟩
        (integralH1.map γ integralH1.circleGenerator) = a • lam + b • mu := fun a b γ hγ => by
    rw [← integralH1.map_comp_apply, ← map_monomialLoop a b]
    exact congrArg (fun f => integralH1.map f integralH1.circleGenerator) (ContinuousMap.ext hγ)
  have hlam : F lam = 0 := by
    have h := d.map_meridian i
    rw [hnew, hmono 1 0 _ fun z => by simp [monomialMap], one_zsmul, zero_zsmul, add_zero] at h
    exact h
  rw [d.map_core_tube i, hnew, hmono (s i) (r i) _ fun z => by simp [monomialMap]]
  refine Eq.trans (?_ : F (s i • lam + r i • mu) = -F mu) (congrArg Neg.neg ?_)
  · rw [map_add, map_zsmul, map_zsmul, hlam, hr, zsmul_zero, zero_add, neg_one_zsmul]
  show integralH1.map d.incl (integralH1.map (E.torus i) mu) = _
  rw [← integralH1.map_comp_apply (E.torus i)]
  refine (integralH1.map_comp_apply d.incl _ _).symm.trans ?_
  refine congrArg (fun f => integralH1.map f integralH1.circleGenerator)
    (ContinuousMap.ext fun z => ?_)
  show d.incl (E.torusEnd i ((1, z), 0)) = μ z
  refine (hd _).trans (Eq.trans ?_ (hμ z).symm)
  show g (punctMap T i ((1, z), 0)) = g (T i (0, (z : ℂ)))
  simp [punctMap]

end SeibergWitten.TorsionSide

end
