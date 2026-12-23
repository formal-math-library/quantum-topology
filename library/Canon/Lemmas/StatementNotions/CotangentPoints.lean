/-
Values at points of functions on the cotangent bundle of a group, and the exchange of the two copies
of the group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Functions
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.GeneratorSymmetry
import Canon.StatementNotions.ChevalleyTwist

/-!
# The cotangent bundle of a group at its points

The functions on `T*G ≅ G × 𝔤*` are determined by their values at the points `(g, ν)`.  Here are the
values of translates and of the comoment maps.  An involution `θ` of `G` gives the Poisson involution
`(g, ν) ↦ (θ(g)⁻¹, -(Ad*_g ν) ∘ θ)`.

## Main results

* `StatementNotions.exists_exchange`: the involution, which exchanges the left and the right copy of
  the group.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv ComplexAlgebraicGroup HamiltonianAlgebra
open FurtherTheory.GinzburgKazhdan GarsideBaxter.MooreTachikawa

namespace StatementNotions

variable {G : ComplexAlgebraicGroup} {θ : G.functions →ₐc[ℂ] G.functions}

/-- A homomorphism of groups intertwines the adjoint actions. -/
theorem map_adjoint (θ : G.functions →ₐc[ℂ] G.functions) (g : G.Point) (ξ : G.LieAlg) :
    PointDerivation.map θ (PointDerivation.adjoint g ξ) =
      PointDerivation.adjoint (g.comp (θ : G.functions →ₐ[ℂ] G.functions))
        (PointDerivation.map θ ξ) :=
  PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ)
    (StatementNotions.apply_pointConjugation θ g f).symm

section Trivialization

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
  {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier}

/-- The value at a point of `T*G` of a function translated on the left. -/
theorem cotangentEval_act_left (he : T.IsCotangentTrivialization e) (h g : G.Point)
    (ν : Module.Dual ℂ G.LieAlg) (x : T.carrier) :
    cotangentEval g ν (e.symm ((T.action (.inl ())).act h x)) =
      cotangentEval ((toConv h)⁻¹ * toConv g).ofConv ν (e.symm x) := by
  let a : HamiltonianAction T.poisson G := T.action (.inl ())
  have : (cotangentEval g ν).comp (e.symm.toAlgHom.comp ((a.act h).comp e.toAlgHom)) =
      cotangentEval ((toConv h)⁻¹ * toConv g).ofConv ν := by
    refine cotangentFunctions_algHom_ext (fun f ↦ ?_) fun η ↦ ?_
    · show cotangentEval g ν (e.symm (a.act h (e (baseFunction f)))) = _
      rw [show a.act h (e (baseFunction f)) = _ from he.act_left_base h f, e.symm_apply_apply,
        cotangentEval_baseFunction, cotangentEval_baseFunction, apply_leftShift_pointInv]
    · show cotangentEval g ν (e.symm (a.act h (e (fibreFunction η)))) = _
      rw [show a.act h (e (fibreFunction η)) = _ from he.act_left_fibre h η, e.symm_apply_apply,
        cotangentEval_fibreFunction, cotangentEval_fibreFunction]
  have h1 := DFunLike.congr_fun this (e.symm x)
  simpa [a] using h1

/-- The value at a point of `T*G` of a function translated on the right. -/
theorem cotangentEval_act_right (he : T.IsCotangentTrivialization e) (h g : G.Point)
    (ν : Module.Dual ℂ G.LieAlg) (x : T.carrier) :
    cotangentEval g ν (e.symm ((T.action (.inr ())).act h x)) =
      cotangentEval (toConv g * toConv h).ofConv (ν ∘ₗ PointDerivation.adjoint h) (e.symm x) := by
  let a : HamiltonianAction T.poisson G := T.action (.inr ())
  have : (cotangentEval g ν).comp (e.symm.toAlgHom.comp ((a.act h).comp e.toAlgHom)) =
      cotangentEval (toConv g * toConv h).ofConv (ν ∘ₗ PointDerivation.adjoint h) := by
    refine cotangentFunctions_algHom_ext (fun f ↦ ?_) fun η ↦ ?_
    · show cotangentEval g ν (e.symm (a.act h (e (baseFunction f)))) = _
      rw [show a.act h (e (baseFunction f)) = _ from he.act_right_base h f, e.symm_apply_apply,
        cotangentEval_baseFunction, cotangentEval_baseFunction, apply_rightShift]
    · show cotangentEval g ν (e.symm (a.act h (e (fibreFunction η)))) = _
      rw [show a.act h (e (fibreFunction η)) = _ from he.act_right_fibre h η, e.symm_apply_apply,
        cotangentEval_fibreFunction, cotangentEval_fibreFunction]
      rfl
  have h1 := DFunLike.congr_fun this (e.symm x)
  simpa [a] using h1

/-- The value at a point of `T*G` of the comoment map of the left copy. -/
theorem cotangentEval_comoment_left (he : T.IsCotangentTrivialization e) (g : G.Point)
    (ν : Module.Dual ℂ G.LieAlg) (ξ : G.LieAlg) :
    cotangentEval g ν (e.symm ((T.action (.inl ())).comoment ξ)) =
      ν (PointDerivation.adjoint (pointInv g) ξ) := by
  show SymmetricAlgebra.lift ν (restrictFibre g (e.symm ((T.action (.inl ())).comoment ξ))) = _
  rw [he.comoment_left g ξ, SymmetricAlgebra.lift_ι_apply]

/-- The value at a point of `T*G` of the comoment map of the right copy. -/
theorem cotangentEval_comoment_right (he : T.IsCotangentTrivialization e) (g : G.Point)
    (ν : Module.Dual ℂ G.LieAlg) (ξ : G.LieAlg) :
    cotangentEval g ν (e.symm ((T.action (.inr ())).comoment ξ)) = -ν ξ := by
  rw [he.comoment_right ξ, map_neg, e.symm_apply_apply, map_neg, cotangentEval_fibreFunction]

/-- Let `θ` be an involution of the group.  The map `(g, ν) ↦ (θ(g)⁻¹, -(Ad*_g ν) ∘ θ)` is a
Poisson involution of `T*G`; it takes the action of `g` on one side to that of `θ(g)` on the other.
-/
theorem exists_exchange [Algebra.Smooth ℂ G.functions] (hθ : Function.Involutive θ)
    (he : T.IsCotangentTrivialization e) :
    ∃ ι : T.carrier ≃ₐ[ℂ] T.carrier, (∀ x, ι (ι x) = x) ∧
      (∀ a b, ι (T.poisson.bracket a b) = T.poisson.bracket (ι a) (ι b)) ∧
      (∀ (g : G.Point) x, ι ((T.action (.inl ())).act g x) =
        (T.action (.inr ())).act (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) (ι x)) ∧
      (∀ (g : G.Point) x, ι ((T.action (.inr ())).act g x) =
        (T.action (.inl ())).act (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) (ι x)) ∧
      (∀ ξ : G.LieAlg, ι ((T.action (.inl ())).comoment ξ) =
        (T.action (.inr ())).comoment (PointDerivation.map θ ξ)) ∧
      (∀ ξ : G.LieAlg, ι ((T.action (.inr ())).comoment ξ) =
        (T.action (.inl ())).comoment (PointDerivation.map θ ξ)) ∧
      ∀ (g : G.Point) (ν : Module.Dual ℂ G.LieAlg) x, cotangentEval g ν (e.symm (ι x)) =
        cotangentEval (pointInv (g.comp (θ : G.functions →ₐ[ℂ] G.functions)))
          (-(ν ∘ₗ PointDerivation.adjoint (pointInv g) ∘ₗ (PointDerivation.map θ).toLinearMap))
          (e.symm x) := by
  let aL : HamiltonianAction T.poisson G := T.action (.inl ())
  let aR : HamiltonianAction T.poisson G := T.action (.inr ())
  let t : G.Point → G.Point := fun g ↦ g.comp (θ : G.functions →ₐ[ℂ] G.functions)
  have ht : ∀ g, t (t g) = g := fun g ↦ AlgHom.ext fun f ↦ congrArg g (hθ f)
  have htinv : ∀ g, t (pointInv g) = pointInv (t g) := fun g ↦ (pointInv_comp θ g).symm
  have hinv : ∀ g : G.Point, pointInv (pointInv g) = g := fun g ↦
    congrArg ofConv (inv_inv (toConv g))
  have htmul : ∀ g h : G.Point, toConv (t (toConv g * toConv h).ofConv) =
      toConv (t g) * toConv (t h) := fun g h ↦
    congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib (toConv g) (toConv h) θ)
  have hmap : ∀ ξ, PointDerivation.map θ (PointDerivation.map θ ξ) = ξ := fun ξ ↦
    PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (hθ f)
  let N : G.Point → Module.Dual ℂ G.LieAlg → Module.Dual ℂ G.LieAlg := fun g ν ↦
    -(ν ∘ₗ PointDerivation.adjoint (pointInv g) ∘ₗ (PointDerivation.map θ).toLinearMap)
  have hN : ∀ g ν η, N g ν η = -ν (PointDerivation.adjoint (pointInv g) (PointDerivation.map θ η)) :=
    fun _ _ _ ↦ rfl
  have hext : ∀ {x y : T.carrier},
      (∀ g ν, cotangentEval g ν (e.symm x) = cotangentEval g ν (e.symm y)) → x = y :=
    fun h ↦ e.symm.injective (ext_cotangentEval h)
  let b : G.functions →ₐ[ℂ] T.carrier := e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let F : G.CotangentFunctions →ₐ[ℂ] T.carrier := Algebra.TensorProduct.productMap
    (b.comp ((θ : G.functions →ₐ[ℂ] G.functions).comp (antipodeAlgHom ℂ G.functions)))
    (SymmetricAlgebra.lift (-(aL.comoment ∘ₗ (PointDerivation.map θ).toLinearMap)))
  have hF : ∀ g ν x, cotangentEval g ν (e.symm (F x)) = cotangentEval (pointInv (t g)) (N g ν) x :=
    fun g ν ↦ DFunLike.congr_fun <| show (cotangentEval g ν).comp (e.symm.toAlgHom.comp F) = _ from
      cotangentFunctions_algHom_ext (fun f ↦ by
        have h1 : F (baseFunction f) = e (baseFunction (θ (antipodeAlgHom ℂ G.functions f))) := by
          simp [F, baseFunction, b]
        show cotangentEval g ν (e.symm (F (baseFunction f))) = _
        rw [h1, e.symm_apply_apply, cotangentEval_baseFunction, cotangentEval_baseFunction]
        rfl) fun η ↦ by
        have h1 : F (fibreFunction η) = -aL.comoment (PointDerivation.map θ η) := by
          simp [F, fibreFunction]
        show cotangentEval g ν (e.symm (F (fibreFunction η))) = _
        rw [h1, map_neg, map_neg, cotangentEval_fibreFunction, hN,
          show cotangentEval g ν (e.symm (aL.comoment (PointDerivation.map θ η))) = _ from
            cotangentEval_comoment_left he g ν _]
  let ι : T.carrier →ₐ[ℂ] T.carrier := F.comp e.symm.toAlgHom
  have hι : ∀ g ν x, cotangentEval g ν (e.symm (ι x)) =
      cotangentEval (pointInv (t g)) (N g ν) (e.symm x) := fun g ν x ↦ hF g ν (e.symm x)
  have hιι : ∀ x, ι (ι x) = x := fun x ↦ hext fun g ν ↦ by
    have h1 : pointInv (t (pointInv (t g))) = g := by rw [htinv, ht, hinv]
    have h2 : N (pointInv (t g)) (N g ν) = ν := LinearMap.ext fun η ↦ by
      rw [hN, hN, neg_neg, hinv, map_adjoint, hmap, show (t g).comp _ = g from ht g,
        adjoint_pointInv_adjoint]
    rw [hι, hι, h1, h2]
  have hL : ∀ (g : G.Point) x, ι (aL.act g x) = aR.act (t g) (ι x) := fun h x ↦ hext fun g ν ↦ by
    rw [hι, show cotangentEval _ _ (e.symm (aL.act h x)) = _ from cotangentEval_act_left he h _ _ x,
      show cotangentEval g ν (e.symm (aR.act (t h) (ι x))) = _ from
        cotangentEval_act_right he _ _ _ _, hι]
    have h1 : ((toConv h)⁻¹ * toConv (pointInv (t g))).ofConv =
        pointInv (t (toConv g * toConv (t h)).ofConv) := toConv_injective <| by
      rw [toConv_ofConv, toConv_pointInv, toConv_pointInv, htmul, ht, mul_inv_rev]
    have h2 : N (toConv g * toConv (t h)).ofConv (ν ∘ₗ PointDerivation.adjoint (t h)) = N g ν :=
      LinearMap.ext fun η ↦ by
        rw [hN, hN, LinearMap.comp_apply, PointDerivation.adjoint_adjoint, toConv_pointInv,
          toConv_ofConv, mul_inv_rev, mul_inv_cancel_left, ← toConv_pointInv, ofConv_toConv]
    rw [h1, h2]
  have hR : ∀ (g : G.Point) x, ι (aR.act g x) = aL.act (t g) (ι x) := fun g x ↦ by
    conv_lhs => rw [← hιι x, ← ht g, ← hL, hιι]
  have hLc : ∀ ξ, ι (aL.comoment ξ) = aR.comoment (PointDerivation.map θ ξ) := fun ξ ↦
    hext fun g ν ↦ by
      rw [hι, show cotangentEval _ _ (e.symm (aL.comoment ξ)) = _ from
        cotangentEval_comoment_left he _ _ ξ, hN, hinv, map_adjoint,
        show cotangentEval g ν (e.symm (aR.comoment _)) = _ from
          cotangentEval_comoment_right he g ν _, show (t g).comp _ = g from ht g,
        adjoint_pointInv_adjoint]
  have hRc : ∀ ξ, ι (aR.comoment ξ) = aL.comoment (PointDerivation.map θ ξ) := fun ξ ↦ by
    conv_lhs => rw [← hmap ξ, ← hLc, hιι]
  have hgen : Algebra.adjoin ℂ (Set.range b ∪ Set.range aR.comoment) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨c, rfl⟩ := e.surjective x
    have hc : c ∈ (Algebra.adjoin ℂ (Set.range b ∪ Set.range aR.comoment)).comap e.toAlgHom := by
      refine (eq_top_iff.1 adjoin_cotangentFunctions).trans (Algebra.adjoin_le ?_) Algebra.mem_top
      rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨f, rfl⟩)
      · show e (fibreFunction η) ∈ Algebra.adjoin ℂ (Set.range b ∪ Set.range aR.comoment)
        rw [← neg_mem_iff, ← show aR.comoment η = _ from he.comoment_right η]
        exact Algebra.subset_adjoin (Or.inr ⟨η, rfl⟩)
    exact hc
  have hcom : ∀ ξ y, ι (T.poisson.bracket (aR.comoment ξ) y) =
      T.poisson.bracket (ι (aR.comoment ξ)) (ι y) := fun ξ y ↦
    map_bracket_comoment aR (throughAction θ aL)
      (fun g x ↦ (hR g x).trans (DFunLike.congr_fun (act_throughAction θ aL g) (ι x)).symm)
      (hRc ξ) y
  have hιb : ∀ f, ι (b f) = b (θ (antipodeAlgHom ℂ G.functions f)) := fun f ↦ by
    simp [ι, F, b]
  have hbr : ∀ x y, ι (T.poisson.bracket x y) = T.poisson.bracket (ι x) (ι y) := by
    refine map_bracket_of_adjoin_eq_top _ _ ι hgen ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩) y hy
    · rcases hy with ⟨f', rfl⟩ | ⟨η', rfl⟩
      · have hb : ∀ f f', T.poisson.bracket (b f) (b f') = 0 := he.bracket_base
        rw [hιb, hιb, hb, hb, map_zero]
      · rw [T.poisson.bracket_swap (b f), map_neg, hcom, ← T.poisson.bracket_swap]
    · exact hcom η y
  exact ⟨AlgEquiv.ofAlgHom ι ι (AlgHom.ext hιι) (AlgHom.ext hιι), hιι, hbr, hL, hR, hLc, hRc, hι⟩

end Trivialization

end StatementNotions
