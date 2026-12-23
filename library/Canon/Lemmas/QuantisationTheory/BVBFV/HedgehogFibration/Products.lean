/-
Products of odd symplectic manifolds over open subsets of a factor.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Basic

/-!
# Products of odd symplectic manifolds

A product of odd symplectic manifolds is one over every open subset of a factor.  So its projections
are hedgehog fibrations.

## Main results

* `QuantisationTheory.BVBFV.IsProduct.isHedgehogFibration`
-/

open TopologicalSpace Supermanifold Topology

noncomputable section

namespace QuantisationTheory.BVBFV

variable {M N F : Supermanifold.{0}} {s : OddSymplecticStructure M} {s' : OddSymplecticStructure N}
  {t : OddSymplecticStructure F} {f : Hom M N} {g : Hom M F}

theorem subImage_comap_overOpen_le (f : Hom M N) (U : Opens N.space) (V : Opens U) :
    subImage (Opens.comap (overOpen f U).toContinuousMap V) ≤
      Opens.comap f.toContinuousMap (subImage V) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hx, rfl⟩

theorem pullback_overOpen (f : Hom M N) (U : Opens N.space) (V : Opens U)
    (a : N.functions (subImage V)) : (overOpen f U).pullback V a =
      M.restrict (subImage_comap_overOpen_le f U V) (f.pullback (subImage V) a) :=
  M.restrict_restrict _ _ _

theorem incl_comp_overOpen (f : Hom M N) (U : Opens N.space) :
    (N.incl U).comp (overOpen f U) = f.comp (M.incl _) :=
  incl_comp_lift (f.comp (M.incl _)) fun x => x.2

/-- Morphisms that keep degrees and brackets do so over open subsets. -/
theorem IsCompatible.overOpen (h : IsCompatible s s' f) (U : Opens N.space) :
    IsCompatible (s.sub _) (s'.sub U) (overOpen f U) where
  euler V a := by
    rw [pullback_overOpen, pullback_overOpen]
    exact (s.euler_restrict _ _).trans (congrArg _ (h.euler _ a))
  bracket V a b := by
    rw [pullback_overOpen, pullback_overOpen, pullback_overOpen]
    exact (s.bracket_restrict _ _ _).trans (congrArg _ (h.bracket _ a b))

theorem IsCompatible.comp_incl (h : IsCompatible s t g) (O : Opens M.space) :
    IsCompatible (s.sub O) t (g.comp (M.incl O)) where
  euler V a := (s.euler_restrict _ _).trans (congrArg _ (h.euler V a))
  bracket V a b := (s.bracket_restrict _ _ _).trans (congrArg _ (h.bracket V a b))

/-- A product is one over every open subset of a factor. -/
theorem IsProduct.overOpen (h : IsProduct s s' t f g) (U : Opens N.space) :
    IsProduct (s.sub _) (s'.sub U) t (overOpen f U) (g.comp (M.incl _)) where
  existsUnique {T} a b := by
    obtain ⟨c, ⟨hf, hg⟩, hc⟩ := h.existsUnique ((N.incl U).comp a) b
    have hc' : ∀ x, c x ∈ Opens.comap f.toContinuousMap U := fun x => by
      have : f (c x) = (a x).1 := congrArg (fun k : Hom T N => k x) hf
      show f (c x) ∈ U
      rw [this]
      exact (a x).2
    refine ⟨c.lift hc', ⟨incl_comp_injective ?_, ?_⟩, ?_⟩
    · exact (congrArg (fun k => Hom.comp k (c.lift hc')) (incl_comp_overOpen f U)).trans
        ((congrArg f.comp (incl_comp_lift c hc')).trans hf)
    · exact (congrArg g.comp (incl_comp_lift c hc')).trans hg
    · rintro c' ⟨rfl, hg'⟩
      exact incl_comp_injective ((hc ((M.incl _).comp c') ⟨(congrArg (fun k => Hom.comp k c')
        (incl_comp_overOpen f U)).symm, hg'⟩).trans (incl_comp_lift c hc').symm)
  left := h.left.overOpen U
  right := h.right.comp_incl _
  bracket_eq_zero {O V W} hV hW a b := by
    rw [pullback_overOpen]
    refine (congrArg₂ (fun x y => s.bracket (subImage O) x y) (M.restrict_restrict _ _ _)
      (M.restrict_restrict _ _ _)).trans (h.bracket_eq_zero _ _ a b)

/-- The projection of a product to a factor is onto if the other factor has a point. -/
theorem IsProduct.surjective (h : IsProduct s s' t f g) (z : F.space) :
    Function.Surjective f.toContinuousMap := fun y => by
  obtain ⟨c, ⟨hc, -⟩, -⟩ := h.existsUnique (Hom.id N) (Hom.const N z)
  exact ⟨c y, congrArg (fun k : Hom N N => k y) hc⟩

/-- **The projection of a product is a hedgehog fibration.** -/
theorem IsProduct.isHedgehogFibration (h : IsProduct s s' t f g) (z : F.space) :
    IsHedgehogFibration s s' f := by
  have e {O O' : Opens M.space} (hO : O ≤ O') :
      (g.comp (M.incl O)).comp (Hom.id _) = (g.comp (M.incl O')).comp (M.inclusion hO) :=
    (congrArg g.comp (incl_comp_inclusion hO)).symm
  exact ⟨h.surjective z, F, t, Unit, fun _ => ⊤, fun _ => g.comp (M.incl _),
    fun y => ⟨(), trivial⟩, fun _ => h.overOpen ⊤, fun _ _ =>
      ⟨⟨fun x _ => (g.comp (M.incl _)).comp x, fun _ _ _ => rfl⟩, e _, e _, fun _ => h.overOpen _⟩⟩

end QuantisationTheory.BVBFV
