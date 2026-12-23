import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryTubeLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeRepresentatives
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Linking numbers in a manifold presented by a framed link

The linking matrix `A` presents the first homology. When a multiple `k γ` of a curve off the
core of an oriented tube is homologous there to `m` meridians, and the two curves have the
classes of `x` and `y` with `A w = l y`, the number `m / k` is `-(x · w) / l` modulo `1`.

## Main results

* `Canon.ClosedOrientedManifold.IsPresentedBy.exists_linkingValue`
-/

noncomputable section

open Set Topology Function Matrix
open scoped Manifold ContDiff

namespace Canon

namespace AbelianizedFundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Equal curves have corresponding classes. -/
theorem conj_curveClass_congr {c c' : C(Circle, X)} (h : c = c') {y : X} (a : Path (c 1) y)
    (b : Path (c' 1) y) :
    conj a (abelianizedClass (curveClass c)) = conj b (abelianizedClass (curveClass c')) := by
  subst h
  rw [conj_eq a b]

/-- A map carries the class of a closed curve, moved to a base point, to that of its image. -/
theorem conj_map_curveClass (f : C(X, Y)) (c : C(Circle, X)) {c' : C(Circle, Y)}
    (h : f.comp c = c') {y : Y} (a : Path (f (c 1)) y) (b : Path (c' 1) y) :
    conj a (map f (c 1) (abelianizedClass (curveClass c))) =
      conj b (abelianizedClass (curveClass c')) :=
  (congrArg (conj a) (map_curveClass f c)).trans (conj_curveClass_congr h a b)

/-- The homomorphism of a composite is the composite of the homomorphisms. -/
private theorem map_map {Z : Type*} [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) {x : X}
    (d : AbelianizedFundamentalGroup X x) : map g (f x) (map f x d) = map (g.comp f) x d := by
  obtain ⟨l, hl⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul d)
  obtain rfl : abelianizedClass l = d := congrArg Additive.ofMul hl
  refine congrArg abelianizedClass ?_
  induction l using Quotient.inductionOn
  rfl

/-- A map that is the identity induces the change of base point. -/
private theorem conj_map_of_eq_id {h : C(X, X)} (hh : h = ContinuousMap.id X) {x : X}
    (r : Path (h x) x) (d : AbelianizedFundamentalGroup X x) : conj r (map h x d) = d := by
  subst hh
  obtain ⟨l, hl⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul d)
  obtain rfl : abelianizedClass l = d := congrArg Additive.ofMul hl
  have hmap : map (ContinuousMap.id X) x (abelianizedClass l) = abelianizedClass l := by
    refine congrArg abelianizedClass ?_
    induction l using Quotient.inductionOn
    rfl
  rw [conj_eq r (Path.refl x)]
  exact (congrArg _ hmap).trans (conj_refl _)

/-- A homeomorphism induces an isomorphism on first homology. -/
theorem bijective_map_homeomorph (e : X ≃ₜ Y) (x : X) :
    Bijective (map (e : C(X, Y)) x) := by
  let f : C(X, Y) := e
  let g : C(Y, X) := e.symm
  have hxx : g.comp f = ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
  have hyy : f.comp g = ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
  let r : Path (g (f x)) x := (Path.refl x).cast (e.symm_apply_apply x) rfl
  have hleft : ∀ d, conj r (map g (f x) (map f x d)) = d := fun d => by
    rw [map_map f g d]
    exact conj_map_of_eq_id hxx r d
  refine ⟨fun c c' h => ?_, fun d => ⟨conj r (map g (f x) d), ?_⟩⟩
  · rw [← hleft c, ← hleft c']
    exact congrArg (fun z => conj r (map g (f x) z)) h
  · refine (map_conj f r _).trans ?_
    rw [map_map g f d]
    exact conj_map_of_eq_id hyy _ d

end AbelianizedFundamentalGroup

open AbelianizedFundamentalGroup

/-- Renumbering and changing signs of a basis carries a symmetric presentation along. -/
theorem exists_presentationChange {n n' : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {A' : Matrix (Fin n') (Fin n') ℤ} (eq : Fin n ≃ Fin n') (s : Fin n → ℤˣ)
    (hs : ∀ i k, A' (eq i) (eq k) = ((s i * s k : ℤˣ) : ℤ) * A i k) :
    ∃ P : (Fin n → ℤ) →+ (Fin n' → ℤ), Bijective P ∧
      (∀ x, A' *ᵥ P x = P (A *ᵥ x)) ∧ ∀ x y, P x ⬝ᵥ P y = x ⬝ᵥ y := by
  let P : (Fin n → ℤ) →+ (Fin n' → ℤ) :=
    AddMonoidHom.mk' (fun x j => (s (eq.symm j) : ℤ) * x (eq.symm j))
      fun x y => funext fun j => mul_add _ _ _
  have hP : ∀ x i, P x (eq i) = (s i : ℤ) * x i := fun x i => by simp [P]
  have hu : ∀ i, (s i : ℤ) * s i = 1 := fun i => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine ⟨P, ⟨fun x y h => funext fun i => ?_, fun z => ⟨fun i => (s i : ℤ) * z (eq i), ?_⟩⟩,
    fun x => ?_, fun x y => ?_⟩
  · have h1 := congrFun h (eq i)
    rw [hP, hP] at h1
    exact mul_left_cancel₀ (left_ne_zero_of_mul (hu i ▸ one_ne_zero)) h1
  · funext j
    obtain ⟨i, rfl⟩ := eq.surjective j
    rw [hP, ← mul_assoc, hu, one_mul]
  · funext j
    obtain ⟨i, rfl⟩ := eq.surjective j
    simp only [mulVec, dotProduct, hP, Finset.mul_sum, ← eq.sum_comp, hs, Units.val_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination (s i : ℤ) * A i k * x k * hu k
  · simp only [dotProduct, ← eq.sum_comp, hP]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination x k * y k * hu k

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L : SpatialFramedLink}

/-- The linking matrix of a framed link that presents an oriented manifold presents its first
homology and gives the ratios that define the linking of torsion classes. -/
theorem IsPresentedBy.exists_linkingValue (h : M.IsPresentedBy L) (x₀ : M.carrier) :
    ∃ φ : (Fin L.numComponents → ℤ) →+ AbelianizedFundamentalGroup M.carrier x₀,
      Surjective φ ∧ (∀ x, φ x = 0 ↔ ∃ u, L.linkingMatrix *ᵥ u = x) ∧
      ∀ {K : Set M.carrier} {τ : Circle × ℂ → M.carrier} (hτ : IsOrientedTube M.orientation K τ)
        (μ : C(Circle, ↥Kᶜ)), (∀ z : Circle, (μ z : M.carrier) = τ (1, (z : ℂ))) →
      ∀ (γ : C(Circle, ↥Kᶜ)) (p : Path (γ 1 : M.carrier) x₀) (q : Path (τ (1, 0)) x₀)
        (r : Path (γ 1) (μ 1)) (k m : ℤ) (x y w : Fin L.numComponents → ℤ) (l : ℤ),
        k • conj r (abelianizedClass (curveClass γ)) = m • abelianizedClass (curveClass μ) →
        φ x = conj p (abelianizedClass (curveClass
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M.carrier)).comp γ))) →
        φ y = conj q (abelianizedClass (curveClass (⟨fun z => τ (z, 0),
          hτ.isOpenEmbedding.continuous.comp (by fun_prop)⟩ : C(Circle, M.carrier)))) →
        k ≠ 0 → l ≠ 0 → L.linkingMatrix *ᵥ w = l • y →
        ((m / k : ℚ) : AddCircle (1 : ℚ)) = ((-(x ⬝ᵥ w : ℤ) / l : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨N, ⟨L', hiso, τs, ψ, σ, hτs, g⟩, e, he⟩ := h
  have := g.connectedSpace
  have : ConnectedSpace M.carrier := e.surjective.connectedSpace e.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : PathConnectedSpace N.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := L'.toLink.pathConnectedSpace_compl_sphereImage
  obtain ⟨w₀⟩ : Nonempty ↥(L'.toLink.sphereImage)ᶜ := inferInstance
  obtain ⟨φ', hsurj', hker', hfac⟩ := L'.exists_homologyPresentation hτs g w₀
  obtain ⟨eq, s, hs⟩ := hiso.exists_linkingMatrix_eq
  obtain ⟨P, hPb, hAP, hdot⟩ := exists_presentationChange eq s hs
  let eC : C(N.carrier, M.carrier) := (e : C(N.carrier, M.carrier))
  let v : Path (eC (g.exteriorMap w₀)) x₀ := PathConnectedSpace.somePath _ _
  let Φ : AbelianizedFundamentalGroup N.carrier (g.exteriorMap w₀) →+
      AbelianizedFundamentalGroup M.carrier x₀ :=
    (conj v).toAddMonoidHom.comp (AbelianizedFundamentalGroup.map eC (g.exteriorMap w₀))
  have hΦ : Bijective Φ :=
    (conj v).bijective.comp (bijective_map_homeomorph e (g.exteriorMap w₀))
  refine ⟨Φ.comp (φ'.comp P), hΦ.2.comp (hsurj'.comp hPb.2), fun x => ?_, ?_⟩
  · show Φ (φ' (P x)) = 0 ↔ _
    rw [map_eq_zero_iff Φ hΦ.1, hker']
    refine ⟨fun ⟨u', hu'⟩ => ?_, fun ⟨u, hu⟩ => ⟨P u, by rw [hAP, hu]⟩⟩
    obtain ⟨u, rfl⟩ := hPb.2 u'
    exact ⟨u, hPb.1 ((hAP u).symm.trans hu')⟩
  intro K τ hτ μ hμ γ p q r k m x y w l hrel hx hy hk hl hw
  let T : Circle × ℂ → N.carrier := e.symm ∘ τ
  let K' : Set N.carrier := range fun z : Circle => T (z, 0)
  have hmem : ∀ a : ↥Kᶜ, e.symm a ∈ K'ᶜ := by
    rintro a ⟨z, hz⟩
    exact a.2 (hτ.range_core.subset ⟨z, e.symm.injective hz⟩)
  let ι : C(↥Kᶜ, ↥K'ᶜ) := ⟨fun a => ⟨e.symm a, hmem a⟩,
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  let incl' : C(↥K'ᶜ, N.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let core' : C(Circle, N.carrier) := ⟨fun z => T (z, 0),
    (e.symm.continuous.comp hτ.isOpenEmbedding.continuous).comp (by fun_prop)⟩
  let q' : Path (T (1, 0)) (g.exteriorMap w₀) := PathConnectedSpace.somePath _ _
  have hy' : φ' (P y) = conj q' (abelianizedClass (curveClass core')) := by
    refine hΦ.1 (hy.trans ?_)
    refine Eq.trans ?_ (congrArg (conj v) (map_conj eC q' _)).symm
    rw [← conj_trans]
    let core : C(Circle, M.carrier) :=
      ⟨fun z => τ (z, 0), hτ.isOpenEmbedding.continuous.comp (by fun_prop)⟩
    have hcomp : eC.comp core' = core :=
      ContinuousMap.ext fun z => e.apply_symm_apply (τ (z, 0))
    exact (conj_map_curveClass eC core' hcomp ((q'.map eC.continuous).trans v) q).symm
  obtain ⟨χ, hχμ, hχ⟩ := L'.exists_tubeCharacter hτs g w₀ hker' hfac
    (T := T) (e.symm.isOpenEmbedding.comp hτ.isOpenEmbedding)
    (he.homeomorph_symm.homeomorph_comp
      (isTopologicallyOrientationPreserving_of_mdifferentiable
        (hτ.contMDiff_comp_coord.mdifferentiable (by simp)) hτ.preservesOrientationAt_coord))
    (K := K') rfl (ι.comp μ) (fun z => congrArg e.symm (hμ z)) (y := P y) (w := P w) (n := l)
    q' hy' (by rw [hAP, hw, map_zsmul])
  let c' := conj (r.map ι.continuous) (abelianizedClass (curveClass (ι.comp γ)))
  have hrel' : k • χ c' = m * l := by
    have h1 : k • c' = m • abelianizedClass (curveClass (ι.comp μ)) := by
      have h2 := congrArg (AbelianizedFundamentalGroup.map ι (μ 1)) hrel
      rw [map_zsmul, map_zsmul, map_conj, map_curveClass, map_curveClass] at h2
      exact h2
    rw [← map_zsmul, h1, map_zsmul, hχμ, zsmul_eq_mul, Int.cast_id]
  let p' : Path ((ι.comp μ) 1 : N.carrier) (g.exteriorMap w₀) := PathConnectedSpace.somePath _ _
  obtain ⟨j, hj⟩ := hχ c' (P x) p' (by
    refine hΦ.1 (hx.trans ?_)
    refine Eq.trans ?_ (congrArg (conj v) (map_conj eC p' _)).symm
    refine Eq.trans ?_ (congrArg (fun z => conj v (conj (p'.map eC.continuous)
      (AbelianizedFundamentalGroup.map eC _ z))) ((map_conj incl' (r.map ι.continuous) _).trans
        (congrArg _ (map_curveClass incl' (ι.comp γ))))).symm
    rw [map_conj eC, ← conj_trans, ← conj_trans]
    have hcomp : eC.comp (incl'.comp (ι.comp γ)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M.carrier)).comp γ :=
      ContinuousMap.ext fun z => e.apply_symm_apply _
    exact (conj_map_curveClass eC (incl'.comp (ι.comp γ)) hcomp _ p).symm)
  rw [hdot, dotProduct_comm w x] at hj
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨j, ?_⟩
  have hkQ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hlQ : (l : ℚ) ≠ 0 := Int.cast_ne_zero.2 hl
  have h1 : (k : ℚ) * (χ c' : ℤ) = m * l := by exact_mod_cast (by simpa using hrel')
  have h2 : ((χ c' : ℤ) : ℚ) + (x ⬝ᵥ w : ℤ) = l * j := by exact_mod_cast hj
  rw [zsmul_eq_mul, mul_one]
  field_simp
  linear_combination (-(k : ℚ)) * h2 + h1

end ClosedOrientedManifold

end Canon

end
