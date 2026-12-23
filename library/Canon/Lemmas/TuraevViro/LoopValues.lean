import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TuraevViro.LabelNatural
import Canon.Lemmas.TuraevViro.SmallManifolds

/-!
# The invariants of the manifolds glued from balls cut by a loop

## Main results

* `TuraevViro.unit_hom_signed_eq_zero`: only the unit label has colours on a 2-cell with one side.
* `TuraevViro.stateSumInvariant_twoBalls`, `TuraevViro.stateSumInvariant_loopBall`.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct DirectSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- A simple object that is not the unit object has no morphism from the unit object, and neither
has its dual. -/
theorem unit_hom_signed_eq_zero {a : SimpleClass C} (ha : a ≠ SimpleClass.unit k C) :
    ∀ (s : Bool) (f : 𝟙_ C ⟶ signed s a.out ⊗ 𝟙_ C), f = 0 := by
  have := IsLocallyFinite.hasKernels k C
  have := IsFusion.simple_unit k C
  have h : ∀ g : 𝟙_ C ⟶ a.out, g = 0 := fun g => by
    by_contra hg
    have : IsIso g := isIso_of_hom_simple hg
    exact ha ((Quotient.out_eq a).symm.trans (Quotient.sound ⟨(asIso g).symm⟩))
  have h' : ∀ g : 𝟙_ C ⟶ (a.outᘁ : C), g = 0 := fun g => by
    obtain ⟨e, -⟩ := exists_linearEquiv_dual_unit_hom (k := k) a.out (a.outᘁ : C)
    refine e.injective (LinearMap.ext fun ψ => ?_)
    rw [h ψ, map_zero, map_zero]
  intro s f
  have hf : f ≫ (ρ_ (signed s a.out)).hom = 0 := by
    cases s
    · exact h' _
    · exact h _
  exact (cancel_mono (ρ_ (signed s a.out)).hom).1 (hf.trans Limits.zero_comp.symm)

variable {k}

/-- A walk on the loop on the sphere has one dart. -/
theorem walk_loopSphere (d : Fin 2) : walk loopSphere d = [d] := by
  rw [walk_eq_iterate (n := 1) loopSphere (by norm_num)]
  · rfl
  · revert d; decide
  · intro m hm hm0
    omega

/-- A product over factors one of which has only zero is zero. -/
theorem piTensorProduct_eq_zero {ι : Type} {V : ι → Type v} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (i : ι) (h : ∀ x : V i, x = 0) (z : ⨂[k] i, V i) : z = 0 := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r u => rw [(PiTensorProduct.tprod k).map_coord_zero i (h (u i)), smul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end TuraevViro

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct DirectSum

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The representative of the unit class. -/
noncomputable def unitOutIso : (𝟙_ C) ≅ (SimpleClass.unit k C).out :=
  (Quotient.exact (Quotient.out_eq (SimpleClass.unit k C))).some.symm

/-- Only unit labels contribute to a manifold with a cell bounded by a loop. -/
theorem labelledInvariant_loopBall_eq_zero (o : loopBall.EdgeOrientation)
    (b : loopBall.FirstSides) (l : loopBall.toCellGluing.MEdge → SimpleClass C)
    (h : l (loopBall.toCellGluing.edgeOf ⟨(), (0 : Fin 2)⟩) ≠ SimpleClass.unit k C) :
    loopBall.labelledInvariant k o b (fun e => (l e).out) = 0 := by
  refine piTensorProduct_eq_zero ⟨⟨(), (0 : Fin 2)⟩, fun _ _ h => h rfl⟩ (fun x => ?_) _
  have hw : boundaryWord loopSphere (o.onCell ()) (b.1 ()).1
      (loopBall.cellLabel (fun e => (l e).out) ()) (0 : Fin 2) =
      signed ((o.onCell ()).1 ((b.1 ()).1 (0 : Fin 2)))
        (l (loopBall.toCellGluing.edgeOf ⟨(), (b.1 ()).1 (0 : Fin 2)⟩)).out ⊗ 𝟙_ C :=
    congrArg (listObj _) (walk_loopSphere ((b.1 ()).1 (0 : Fin 2)))
  have hl : l (loopBall.toCellGluing.edgeOf ⟨(), (b.1 ()).1 (0 : Fin 2)⟩) ≠
      SimpleClass.unit k C := by
    intro h'
    refine h (Eq.trans (congrArg l (congrArg (Quot.mk _) ?_)) h')
    exact Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _))
  have h0 := unit_hom_signed_eq_zero k hl _ (x ≫ eqToHom hw)
  exact (cancel_mono (eqToHom hw)).1 (h0.trans Limits.zero_comp.symm)

/-- Only unit labels contribute to the sphere glued from two balls. -/
theorem labelledInvariant_twoBalls_eq_zero (o : twoBalls.EdgeOrientation)
    (b : twoBalls.FirstSides) (l : twoBalls.toCellGluing.MEdge → SimpleClass C)
    (hedge : ∀ e e' : twoBalls.toCellGluing.MEdge, e = e')
    (h : l (twoBalls.toCellGluing.edgeOf ⟨true, (0 : Fin 2)⟩) ≠ SimpleClass.unit k C) :
    twoBalls.labelledInvariant k o b (fun e => (l e).out) = 0 := by
  have hz : ∀ z : ⨂[k] i : Σ p, twoBalls.Face p,
      twoBalls.faceColours o b (fun e => (l e).out) i, z = 0 := by
    refine piTensorProduct_eq_zero ⟨true, (0 : Fin 2)⟩ fun x => ?_
    have hw : boundaryWord loopSphere (o.onCell true) (b.1 true).1
        (twoBalls.cellLabel (fun e => (l e).out) true) (0 : Fin 2) =
        signed ((o.onCell true).1 ((b.1 true).1 (0 : Fin 2)))
          (l (twoBalls.toCellGluing.edgeOf ⟨true, (b.1 true).1 (0 : Fin 2)⟩)).out ⊗ 𝟙_ C :=
      congrArg (listObj _) (walk_loopSphere ((b.1 true).1 (0 : Fin 2)))
    have hl : l (twoBalls.toCellGluing.edgeOf ⟨true, (b.1 true).1 (0 : Fin 2)⟩) ≠
        SimpleClass.unit k C := fun h' => h ((congrArg l (hedge _ _)).trans h')
    have h0 := unit_hom_signed_eq_zero k hl _ (x ≫ eqToHom hw)
    exact (cancel_mono (eqToHom hw)).1 (h0.trans Limits.zero_comp.symm)
  unfold CombinatorialThreeManifold.labelledInvariant
  exact (congrArg _ (hz _)).trans (map_zero _)

/-- The vector of a manifold whose labels are all in the class of the unit object. -/
theorem labelledInvariant_unitClass (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) :
    M.labelledInvariant k o b (fun _ => (SimpleClass.unit k C).out) =
      ⨂ₜ[k] t : M.BoundaryFace,
        M.colourMap o b (fun _ => unitOutIso k) k t.1 (M.unitColour o b t.1) := by
  rw [← M.labelledInvariant_iso k o b (fun _ => unitOutIso k (C := C)),
    M.labelledInvariant_unit k o b, PiTensorProduct.map_tprod]

end TuraevViro
