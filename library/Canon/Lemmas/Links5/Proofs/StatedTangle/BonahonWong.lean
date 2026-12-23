/-
The stated skein algebra of Bonahon and Wong and the algebra without states.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Algebra
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Relators
import Canon.Lemmas.Links5.Proofs.StatedTangle.Relabel
import Canon.Skein.BonahonWongSkeinAlgebra

/-!
# The stated skein algebra of Bonahon and Wong

The algebra of stated tangles of framed curves, modulo the Kauffman relations alone, is the skein
algebra of tangles of bands with the two signs as labels.  Its product is the opposite one, with
the first factor below.  Forgetting the states maps it onto `Skein.BonahonWongSkeinAlgebra`, whose
tangles have no states; the kernel is spanned by the differences of the classes of one tangle with
two states.

## Main definitions and results

* `Links5.bwStatedSkeinEquiv`: the isomorphism with the skein algebra of tangles of bands.
* `Links5.forgetStates`: the map onto the algebra without states, with
  `Links5.surjective_forgetStates` and `Links5.ker_forgetStates`.
-/

noncomputable section

open Set Skein
open Canon.Skein (BWStatedSkein)
open scoped Manifold ContDiff

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {A : Rˣ} {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

/-- The class of a combination of tangles of bands in the algebra of framed curves. -/
def toCurveAlgebra (o : Manifold.Orientation (𝓡∂ 2) F) (A : Rˣ) :
    (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) →ₗ[R]
      Canon.Skein.TangleModule F R ⧸
        Canon.Skein.relatorIdeal (Canon.Skein.isStackClosed_kauffmanRelators o.toOther A) :=
  (Ideal.Quotient.mkₐ R (Canon.Skein.relatorIdeal
    (Canon.Skein.isStackClosed_kauffmanRelators o.toOther A))).toLinearMap ∘ₗ
      (tangleModuleEquiv o R).toLinearMap

/-- The relations of tangles of bands are those of tangles of framed curves. -/
theorem ker_toCurveAlgebra : LinearMap.ker (toCurveAlgebra (R := R) o A) =
    TangleSkein.relSubmodule o ((𝓡∂ 2).boundary F) ℤˣ R A := by
  have h : (TangleSkein.relSubmodule o ((𝓡∂ 2).boundary F) ℤˣ R A).map
      (tangleModuleEquiv o R).toLinearMap =
        Submodule.span R (Canon.Skein.kauffmanRelators o.toOther A) :=
    (Submodule.map_span _ _).trans (congrArg _ (image_tangleSkeinRelators o R A
      (tangleModuleEquiv o R) fun x =>
        MonoidAlgebra.domCongr_single (R := R) (tangleClassEquiv o) x (1 : R)))
  ext x
  rw [LinearMap.mem_ker]
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  change tangleModuleEquiv o R x ∈ Submodule.span R _ ↔ _
  rw [← h]
  exact (tangleModuleEquiv o R).injective.mem_set_image

/-- The skein algebra of tangles of bands with the two signs as labels is that of framed curves. -/
def curveAlgebraEquiv (o : Manifold.Orientation (𝓡∂ 2) F) (A : Rˣ) :
    TangleSkein o ((𝓡∂ 2).boundary F) ℤˣ R A ≃ₐ[R] Canon.Skein.TangleModule F R ⧸
      Canon.Skein.relatorIdeal (Canon.Skein.isStackClosed_kauffmanRelators o.toOther A) :=
  AlgEquiv.ofLinearEquiv
    ((Submodule.quotEquivOfEq _ _ ker_toCurveAlgebra.symm).trans
      ((toCurveAlgebra o A).quotKerEquivOfSurjective
        ((Ideal.Quotient.mkₐ_surjective R _).comp (tangleModuleEquiv o R).surjective)))
    ((congrArg (Ideal.Quotient.mk _) (map_one
      (MonoidAlgebra.domCongr R R (tangleClassEquiv o)))).trans (map_one (Ideal.Quotient.mk _)))
    fun x y => by
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
      refine (congrArg (Ideal.Quotient.mk _) ?_).trans (map_mul (Ideal.Quotient.mk _) _ _)
      exact map_mul (MonoidAlgebra.domCongr R R (tangleClassEquiv o)) _ _

variable (o R A) in
/-- **The stated skein algebra of Bonahon and Wong** is the skein algebra of tangles of bands with
the two signs as labels, with the opposite product. -/
def bwStatedSkeinEquiv : BWStatedSkein o.toOther A ≃ₐ[R]
    (TangleSkein o ((𝓡∂ 2).boundary F) ℤˣ R A)ᵐᵒᵖ :=
  AlgEquiv.op (curveAlgebraEquiv o A).symm

/-- The class of a tangle of framed curves is that of its thickenings. -/
theorem bwStatedSkeinEquiv_mk (h : Thickens α T) :
    bwStatedSkeinEquiv o R A (BWStatedSkein.mk o.toOther A α) =
      MulOpposite.op (TangleSkein.mk o ((𝓡∂ 2).boundary F) ℤˣ R A T) :=
  congrArg MulOpposite.op ((AlgEquiv.symm_apply_eq (curveAlgebraEquiv o A)).2
    (congrArg (Ideal.Quotient.mk _) (tangleModuleEquiv_single o R h)).symm)

variable (o R A) in
/-- **Forgetting the states** maps the algebra of Bonahon and Wong to the skein algebra of tangles
without states. -/
def forgetStates : BWStatedSkein o.toOther A →ₐ[R] BonahonWongSkeinAlgebra o R A :=
  (AlgHom.op (relabelSkein fun _ => ())).comp (bwStatedSkeinEquiv o R A).toAlgHom

/-- The class of a stated tangle goes to that of its thickenings without states. -/
theorem forgetStates_mk (h : Thickens α T) : forgetStates o R A (BWStatedSkein.mk o.toOther A α) =
    BonahonWongSkeinAlgebra.mk o R A (relabelTangle (fun _ => ()) T) :=
  (congrArg (AlgHom.op (relabelSkein fun _ => ())) (bwStatedSkeinEquiv_mk h)).trans
    (congrArg MulOpposite.op (relabelSkein_mk _ T))

/-- Every tangle without states comes from a stated one. -/
theorem surjective_forgetStates : Function.Surjective (forgetStates o R A) := fun x => by
  refine ⟨(bwStatedSkeinEquiv o R A).symm (.op (relabelSkein (fun _ => 1) x.unop)), ?_⟩
  refine (congrArg (AlgHom.op (relabelSkein fun _ => ()))
    ((bwStatedSkeinEquiv o R A).apply_symm_apply _)).trans (congrArg MulOpposite.op ?_)
  exact (relabelSkein_relabelSkein _ _ _).trans (relabelSkein_id x.unop)

omit [T2Space F] in
/-- With other states on the ends the bands still run along the same curves. -/
theorem Thickens.relabel (h : Thickens α T) (f : ℤˣ → ℤˣ) :
    Thickens ⟨α.toTangle, fun p => f (α.state p)⟩ (relabelTangle f T) := by
  obtain ⟨c, a, hp, hal, hT⟩ := h
  exact ⟨c, a, hp, hal, relabelTangle_val hT⟩

/-- **The kernel of forgetting the states** is spanned by the differences of the classes of one
tangle with two states. -/
theorem ker_forgetStates : LinearMap.ker (forgetStates o R A).toLinearMap =
    Submodule.span R {x | ∃ (K : Canon.Skein.Tangle F) (s s' : K.End → ℤˣ),
      x = BWStatedSkein.mk o.toOther A ⟨K, s⟩ - BWStatedSkein.mk o.toOther A ⟨K, s'⟩} := by
  set e := bwStatedSkeinEquiv o R A
  set N := Submodule.span R {x | ∃ (K : Canon.Skein.Tangle F) (s s' : K.End → ℤˣ),
    x = BWStatedSkein.mk o.toOther A ⟨K, s⟩ - BWStatedSkein.mk o.toOther A ⟨K, s'⟩}
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have h (y : TangleSkein o ((𝓡∂ 2).boundary F) ℤˣ R A) :
        e.symm (.op y) - e.symm (.op (relabelSkein (fun _ => 1) y)) ∈ N := by
      induction y using TangleSkein.induction_on with
      | hmk T =>
        obtain ⟨α, T', hT', hT⟩ := exists_thickens_isotopicB T
        have hmk : TangleSkein.mk o ((𝓡∂ 2).boundary F) ℤˣ R A T = TangleSkein.mk o _ ℤˣ R A T' :=
          congrArg (Submodule.Quotient.mk <| Finsupp.single · 1) (Quot.sound hT)
        rw [hmk, relabelSkein_mk, ← bwStatedSkeinEquiv_mk hT',
          ← bwStatedSkeinEquiv_mk (hT'.relabel fun _ => 1), e.symm_apply_apply,
          e.symm_apply_apply]
        exact Submodule.subset_span ⟨α.toTangle, α.state, fun _ => 1, rfl⟩
      | hzero => simp
      | hadd x y hx hy =>
        rw [map_add, MulOpposite.op_add, MulOpposite.op_add, map_add, map_add, add_sub_add_comm]
        exact N.add_mem hx hy
      | hsmul c x hx =>
        rw [map_smul, MulOpposite.op_smul, MulOpposite.op_smul, map_smul, map_smul, ← smul_sub]
        exact N.smul_mem c hx
    have h0 : relabelSkein (fun _ => ()) (e x).unop = 0 := congrArg MulOpposite.unop hx
    have h1 : relabelSkein (fun _ => (1 : ℤˣ)) (e x).unop = 0 :=
      (relabelSkein_relabelSkein (fun _ => ()) (fun _ => 1) _).symm.trans
        ((congrArg _ h0).trans (map_zero _))
    simpa [h1] using h (e x).unop
  · have h (K : Canon.Skein.Tangle F) (s : K.End → ℤˣ) :
        forgetStates o R A (BWStatedSkein.mk o.toOther A ⟨K, s⟩) =
          forgetStates o R A (BWStatedSkein.mk o.toOther A ⟨K, fun _ => 1⟩) := by
      obtain ⟨T, hT⟩ := exists_thickens ⟨K, s⟩
      rw [forgetStates_mk hT, forgetStates_mk (hT.relabel fun _ => 1), relabelTangle_relabelTangle]
    rintro _ ⟨K, s, s', rfl⟩
    exact (map_sub (forgetStates o R A) _ _).trans (sub_eq_zero.2 ((h K s).trans (h K s').symm))

end Links5
