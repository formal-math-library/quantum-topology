import Canon.Lemmas.Manifold3.SeifertFibred.MirrorTube
import Canon.Published3.Seifert.MarkedPresentation

/-!
# Reflected fibred solid tori

A fibred solid torus of type `(p, α)` with its disc reflected is one of type `(-p, α)`, which is
positive for the other orientation and has the inverse meridian.  Generators marked at the reflected
tube are read at the tube itself.

## Main definitions

* `reflect`: a fibred solid torus with its disc reflected.
* `reflectGroup`: the group of the complement of the core, for a tube and the reflected one.

## Main results

* `isMarkedPresentation_reflect_iff`: official marked generators at a reflected tube.
-/

open Manifold3
open scoped ComplexConjugate Manifold unitInterval

noncomputable section

namespace Published3.Links.ReflectedTube

open Seifert FundamentalGroup

/-! ### The reflection -/

section Reflect

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} (V : S.FibredTube)

/-- The reflection of the solid torus that conjugates the disc. -/
def reflectTorus : Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
  (Complex.conjCLE.toHomeomorph.subtype fun z => by simp).prodCongr (Homeomorph.refl Circle)

/-- The reflection conjugates the disc. -/
theorem coe_reflectTorus_fst (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ((reflectTorus x).1 : ℂ) = conj (x.1 : ℂ) :=
  rfl

/-- The reflection keeps the core. -/
theorem image_reflectTorus_core :
    reflectTorus '' {x | (x.1 : ℂ) = 0} = {x | (x.1 : ℂ) = 0} := by
  refine Set.Subset.antisymm ?_ fun x hx => ⟨reflectTorus x, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (congrArg conj hx).trans (map_zero _)
  · exact (congrArg conj hx).trans (map_zero _)
  · exact Prod.ext (Subtype.ext (Complex.conj_conj _)) rfl

/-- The **reflected tube**: a fibred solid torus of type `(p, α)` with its disc reflected is one of
type `(-p, α)`. -/
def reflect : S.FibredTube where
  toFun := V.toFun ∘ reflectTorus
  p := -V.p
  α := V.α
  isClosedEmbedding := V.isClosedEmbedding.comp reflectTorus.isClosedEmbedding
  isCoprime := V.isCoprime.neg_left
  α_pos := V.α_pos
  comap_fibres := by
    refine Setoid.ext fun x y => (V.rel_toFun_iff _ _).trans ?_
    rw [fibredSolidTorus_rel_iff]
    refine exists_congr fun θ => ?_
    rw [Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff, coe_reflectTorus_fst,
      solidTorusAct_fst, solidTorusAct_fst, solidTorusAct_snd, solidTorusAct_snd]
    refine and_congr ?_ Iff.rfl
    rw [coe_reflectTorus_fst, ← (starRingEnd ℂ).injective.eq_iff, map_mul, Complex.conj_conj,
      Complex.conj_conj, ← Circle.coe_inv_eq_conj, zpow_neg]
  mem_range_of_rel := by
    rw [reflectTorus.surjective.range_comp]
    exact V.mem_range_of_rel
  range_mem_nhdsSet := by
    rw [reflectTorus.surjective.range_comp, Set.image_comp, image_reflectTorus_core]
    exact V.range_mem_nhdsSet

/-- Reflecting twice gives the tube back. -/
theorem reflect_reflect : reflect (reflect V) = V := by
  obtain ⟨f, p, α, h1, h2, h3, h4, h5, h6⟩ := V
  have h : (f ∘ reflectTorus) ∘ reflectTorus = f := funext fun x =>
    congrArg f (Prod.ext (Subtype.ext (Complex.conj_conj _)) rfl)
  simp only [reflect, h, neg_neg]

/-- The core of the reflected tube. -/
theorem core_reflect : (reflect V).core = V.core :=
  (Set.image_comp V.toFun reflectTorus _).trans (congrArg _ image_reflectTorus_core)

/-- The boundary torus of the reflected tube. -/
theorem boundaryPoint_reflect (x : Circle × Circle) :
    (reflect V).boundaryPoint x = V.boundaryPoint (x.1⁻¹, x.2) :=
  congrArg V.toFun (Prod.ext (Subtype.ext (Circle.coe_inv_eq_conj x.1).symm) rfl)

/-- The reflected tube is positive for the given orientation exactly when the tube is positive for
the reversed one. -/
theorem isPositive_reflect_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} : (reflect V).IsPositive o ↔ V.IsPositive (-o) := by
  rw [← SeifertFibration.FibredTube.isPositiveAt_openTube_iff,
    ← SeifertFibration.FibredTube.isPositiveAt_openTube_iff, isPositiveAt_neg_iff_conj]
  have h : (reflect V).openTube = V.openTube ∘ conjTorus := funext fun a =>
    congrArg V.toFun (Prod.ext (Subtype.ext (by
      simp [SeifertFibration.FibredTube.discCoord, coe_reflectTorus_fst, conjTorus, discMap])) rfl)
  rw [h]
  simp [conjTorus]

end Reflect

/-! ### Equal subspaces -/

section Congr

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {a : A} {b : B}

/-- The fundamental groups of equal subspaces at equal points. -/
def congrSubspace (h : A = B) (hab : (a : X) = b) :
    FundamentalGroup A a ≃* FundamentalGroup B b := by
  subst h
  obtain rfl : a = b := Subtype.ext hab
  exact MulEquiv.refl _

/-- The class of a loop in an equal subspace. -/
theorem congrSubspace_fromPath (h : A = B) (hab : (a : X) = b) {γ : Path a a} {δ : Path b b}
    (hγ : ∀ t, (γ t : X) = δ t) :
    congrSubspace h hab (fromPath (Path.Homotopic.Quotient.mk γ)) =
      fromPath (Path.Homotopic.Quotient.mk δ) := by
  subst h
  obtain rfl : a = b := Subtype.ext hab
  obtain rfl : γ = δ := Path.ext (funext fun t => Subtype.ext (hγ t))
  rfl

/-- The images of the groups of equal subspaces in the group of the whole space. -/
theorem exists_map_congrSubspace (h : A = B) (hab : (a : X) = b) :
    ∃ e : FundamentalGroup X (a : X) ≃* FundamentalGroup X (b : X), ∀ g,
      e (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a g) =
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ b (congrSubspace h hab g) := by
  subst h
  obtain rfl : a = b := Subtype.ext hab
  exact ⟨MulEquiv.refl _, fun _ => rfl⟩

end Congr

/-! ### Generators at a reflected tube -/

section Marks

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} (V : S.FibredTube)

/-- The base point on the boundary torus of the reflected tube. -/
theorem boundaryTorus_reflect_one : (boundaryTorus V 1 : M) = boundaryTorus (reflect V) 1 := by
  refine Eq.symm ((boundaryPoint_reflect V 1).trans (congrArg V.boundaryPoint ?_))
  exact Prod.ext inv_one rfl

/-- The group of the complement of the core, at the point `(1, 1)` of the boundary torus, for a tube
and the reflected one. -/
def reflectGroup : FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1) ≃*
    FundamentalGroup ↥(reflect V).coreᶜ (boundaryTorus (reflect V) 1) :=
  congrSubspace (congrArg compl (core_reflect V).symm) (boundaryTorus_reflect_one V)

/-- The classes of the boundary torus of the reflected tube. -/
theorem reflectGroup_torusClass (m n : ℤ) :
    reflectGroup V (torusClass V m n) = torusClass (reflect V) (-m) n := by
  refine congrSubspace_fromPath _ _ (γ := (torusLoop m n).map (boundaryTorus V).continuous)
    (δ := (torusLoop (-m) n).map (boundaryTorus (reflect V)).continuous) fun t => ?_
  refine Eq.symm ((boundaryPoint_reflect V _).trans (congrArg V.boundaryPoint (Prod.ext ?_ rfl)))
  change (Circle.exp _)⁻¹ = Circle.exp _
  rw [← Circle.exp_neg]
  push_cast
  ring_nf

/-- The meridian of the reflected tube runs backwards. -/
theorem reflectGroup_meridian :
    reflectGroup V (torusClass V 1 0)⁻¹ = torusClass (reflect V) 1 0 := by
  have h : (torusLoop 1 0).symm = torusLoop (-1) 0 := Path.ext (funext fun t => Prod.ext (by
    simp [torusLoop, mul_sub, Circle.exp_sub, Circle.exp_neg]) (by simp [torusLoop]))
  refine Eq.trans (congrArg (fun γ : Path (1 : Circle × Circle) 1 => reflectGroup V
    (FundamentalGroup.map (boundaryTorus V) 1 (fromPath (Path.Homotopic.Quotient.mk γ)))) h) ?_
  exact reflectGroup_torusClass V (-1) 0

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {ε : Bool} {g r : ℕ} {b : ℤ} {p : Fin r → ℕ × ℤ}

/-- Official marked generators at the reflected tube, read at the tube itself: its meridian is the
inverse of that of the reflected tube. -/
theorem isMarkedPresentation_reflect_iff {V : S.FibredTube}
    {y : Generator g r ε → FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1)} :
    IsMarkedPresentation o (reflect V) b p (fun x => reflectGroup V (y x)) ↔
      S.HasInvariants o ⟨b, ε, g, Finset.univ.val.map p⟩ ∧ V.IsPositive (-o) ∧ V.α = 1 ∧
      (∀ x, (y x)⁻¹ * torusClass V V.p V.α * y x = torusClass V V.p V.α ^ (x.sign : ℤ)) ∧
      (∀ i, y (.a i) ^ (p i).1 * torusClass V V.p V.α ^ (p i).2 = 1) ∧
      FreeGroup.lift y (orbifoldWord g r ε) = torusClass V 1 0 * torusClass V V.p V.α ^ b ∧
      ∃ e : SeifertGroup ε g b p ≃* FundamentalGroup M (boundaryTorus V 1 : M),
        ∀ x, e (PresentedGroup.of x) = FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩
          (boundaryTorus V 1) (x.elim (torusClass V V.p V.α) y) := by
  have hh : torusClass (reflect V) (reflect V).p (reflect V).α =
      reflectGroup V (torusClass V V.p V.α) := (reflectGroup_torusClass V _ _).symm
  have hl (w : FreeGroup (Generator g r ε)) :
      FreeGroup.lift (fun x => reflectGroup V (y x)) w = reflectGroup V (FreeGroup.lift y w) :=
    (FreeGroup.lift_unique ((reflectGroup V).toMonoidHom.comp (FreeGroup.lift y)) (by simp)).symm
  obtain ⟨E, hE⟩ := exists_map_congrSubspace (congrArg compl (core_reflect V).symm)
    (boundaryTorus_reflect_one V)
  have he (x : Option (Generator g r ε)) : E (FundamentalGroup.map
      ⟨Subtype.val, continuous_subtype_val⟩ (boundaryTorus V 1)
        (x.elim (torusClass V V.p V.α) y)) = FundamentalGroup.map
      ⟨Subtype.val, continuous_subtype_val⟩ (boundaryTorus (reflect V) 1)
        (x.elim (torusClass (reflect V) (reflect V).p (reflect V).α)
          fun x => reflectGroup V (y x)) := by
    rw [hE, hh]
    cases x <;> rfl
  have h3 (x : Generator g r ε) : (reflectGroup V (y x))⁻¹ *
        torusClass (reflect V) (reflect V).p (reflect V).α * reflectGroup V (y x) =
          torusClass (reflect V) (reflect V).p (reflect V).α ^ (x.sign : ℤ) ↔
      (y x)⁻¹ * torusClass V V.p V.α * y x = torusClass V V.p V.α ^ (x.sign : ℤ) := by
    rw [hh, ← map_inv, ← map_mul, ← map_mul, ← map_zpow, (reflectGroup V).injective.eq_iff]
  have h4 (i : Fin r) : reflectGroup V (y (.a i)) ^ (p i).1 *
        torusClass (reflect V) (reflect V).p (reflect V).α ^ (p i).2 = 1 ↔
      y (.a i) ^ (p i).1 * torusClass V V.p V.α ^ (p i).2 = 1 := by
    rw [hh, ← map_pow, ← map_zpow, ← map_mul, MulEquiv.map_eq_one_iff]
  have h5 : FreeGroup.lift (fun x => reflectGroup V (y x)) (orbifoldWord g r ε) =
        (torusClass (reflect V) 1 0)⁻¹ * torusClass (reflect V) (reflect V).p (reflect V).α ^ b ↔
      FreeGroup.lift y (orbifoldWord g r ε) = torusClass V 1 0 * torusClass V V.p V.α ^ b := by
    rw [hl, ← reflectGroup_meridian, hh, ← map_inv, inv_inv, ← map_zpow, ← map_mul,
      (reflectGroup V).injective.eq_iff]
  constructor
  · rintro ⟨k, k2, k1, k3, k4, k5, e, k6⟩
    refine ⟨k, (isPositive_reflect_iff V).1 k2, k1, fun x => (h3 x).1 (k3 x),
      fun i => (h4 i).1 (k4 i), h5.1 k5, e.trans E.symm, fun x => ?_⟩
    rw [MulEquiv.trans_apply, k6, ← he, MulEquiv.symm_apply_apply]
  · rintro ⟨k, k2, k1, k3, k4, k5, e, k6⟩
    refine ⟨k, (isPositive_reflect_iff V).2 k2, k1, fun x => (h3 x).2 (k3 x),
      fun i => (h4 i).2 (k4 i), h5.2 k5, e.trans E, fun x => ?_⟩
    rw [MulEquiv.trans_apply, k6, he]

end Marks

end Published3.Links.ReflectedTube
