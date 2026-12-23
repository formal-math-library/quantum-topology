/-
The first cohomology of a compact surface with boundary and its Euler characteristic.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.SimplyConnected
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Positive
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Singular

/-!
# The first cohomology of a surface

The first cohomology of a path connected space consists of the homomorphisms from its fundamental
group to the integers. So the Euler characteristic of a compact connected surface with boundary is
one minus the rank of its first cohomology.

## Main results

* `StatementNotions.OpenModuli.nonempty_relH1Equiv`: the first cohomology.
* `StatementNotions.OpenModuli.eulerCharacteristic_eq_one_sub_finrank`
-/

open AlgebraicTopology CategoryTheory Function Manifold Module Set Topology
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Loops

variable {S : Type u} [TopologicalSpace S]

/-- The values of a cocycle on loops. -/
def loopValues (x : S) : relCocycles (∅ : Set S) →ₗ[ℤ] (Additive (FundamentalGroup S x) →+ ℤ) where
  toFun c :=
    { toFun γ := Quotient.lift (c.1 x x) (fun _ _ h => c.2.homotopic h) γ.toMul
      map_zero' := by
        have h := c.2.trans (Path.refl x) (Path.refl x)
        rw [c.2.homotopic ⟨Path.Homotopy.reflTrans (Path.refl x)⟩] at h
        exact left_eq_add.1 h
      map_add' γ δ := by
        induction γ with | _ γ
        induction δ with | _ δ
        induction γ using Quotient.inductionOn with | _ p
        induction δ using Quotient.inductionOn with | _ q
        exact (c.2.trans q p).trans (add_comm _ _) }
  map_add' c e := by
    ext γ
    induction γ using Quotient.inductionOn
    rfl
  map_smul' r c := by
    ext γ
    induction γ using Quotient.inductionOn
    rfl

variable [PathConnectedSpace S] (x : S)

/-- Cocycles that vanish on loops are coboundaries. -/
theorem ker_loopValues : LinearMap.ker (loopValues x) = LinearMap.range (relCoboundary ∅) := by
  ext c
  constructor
  · intro h
    have h0 (p : Path x x) : c.1 x x p = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.1 h) (.ofMul (Path.Homotopic.Quotient.mk p))
    let f : relFunctions (∅ : Set S) :=
      ⟨fun y => c.1 x y (PathConnectedSpace.somePath x y), fun _ h => h.elim⟩
    refine ⟨f, Subtype.ext (funext fun y => funext fun z => funext fun p => ?_)⟩
    have h1 := h0 ((PathConnectedSpace.somePath x y).trans
      (p.trans (PathConnectedSpace.somePath x z).symm))
    have h2 := c.2.trans (PathConnectedSpace.somePath x z) (PathConnectedSpace.somePath x z).symm
    rw [h0] at h2
    rw [c.2.trans, c.2.trans] at h1
    show c.1 x z _ - c.1 x y _ = c.1 y z p
    linarith
  · rintro ⟨f, rfl⟩
    refine LinearMap.mem_ker.2 (AddMonoidHom.ext fun γ => ?_)
    induction γ with | _ γ
    induction γ using Quotient.inductionOn
    exact sub_self _

/-- Every homomorphism from the fundamental group to the integers comes from a cocycle. -/
theorem surjective_loopValues : Surjective (loopValues x) := by
  intro h
  let e (y : S) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  let m {y z : S} (p : Path y z) : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z :=
    Path.Homotopic.Quotient.mk p
  have hm {a b : FundamentalGroup S x} : h (.ofMul (a ≫ b : FundamentalGroup S x)) =
      h (.ofMul a) + h (.ofMul b) := (map_add h (.ofMul b) (.ofMul a)).trans (add_comm _ _)
  let c : relCocycles (∅ : Set S) := ⟨fun y z p => h (.ofMul (e y ≫ m p ≫ Groupoid.inv (e z))),
    fun {y z w} p q => by
      rw [← hm]
      refine congrArg (fun a => h (.ofMul a)) ?_
      rw [show m (p.trans q) = m p ≫ m q from rfl]
      simp, fun {y z p q} hpq => congrArg (fun a => h (.ofMul (e y ≫ a ≫ Groupoid.inv (e z))))
        (Quotient.sound hpq), fun p hp => (hp 0).elim⟩
  refine ⟨c, AddMonoidHom.ext fun γ => ?_⟩
  induction γ with | _ γ
  induction γ using Quotient.inductionOn with | _ p
  show h (.ofMul (e x ≫ m p ≫ Groupoid.inv (e x) : FundamentalGroup S x)) = h (.ofMul (m p))
  have h1 := hm (a := e x) (b := Groupoid.inv (e x))
  rw [Groupoid.comp_inv] at h1
  rw [hm, hm, ← add_assoc, add_right_comm, ← h1]
  exact add_eq_right.2 (map_zero h)

/-- **The first cohomology** of a path connected space. -/
theorem nonempty_relH1Equiv :
    Nonempty (relativeCohomology ℤ S ℤ ∅ 1 ≃ₗ[ℤ] (Additive (FundamentalGroup S x) →+ ℤ)) :=
  ⟨(relH1Equiv ∅).trans ((Submodule.quotEquivOfEq _ _ (ker_loopValues x).symm).trans
    ((loopValues x).quotKerEquivOfSurjective (surjective_loopValues x)))⟩

/-- The cohomology in degree `0` of a path connected space. -/
theorem finrank_relativeCohomology_zero : finrank ℤ (relativeCohomology ℤ S ℤ ∅ 0) = 1 := by
  let x : S := Classical.arbitrary S
  let E : LinearMap.ker (relCoboundary (∅ : Set S)) →ₗ[ℤ] ℤ :=
    { toFun c := c.1.1 x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hE : Bijective E := by
    refine ⟨fun c c' h => Subtype.ext (Subtype.ext (funext fun y => ?_)), fun r =>
      ⟨⟨⟨fun _ => r, fun _ h => h.elim⟩, Subtype.ext (funext fun _ => funext fun _ =>
        funext fun _ => sub_self r)⟩, rfl⟩⟩
    have p := PathConnectedSpace.somePath x y
    exact (eq_of_relCoboundary_eq_zero c.2 p.symm).symm.trans
      (h.trans (eq_of_relCoboundary_eq_zero c'.2 p.symm))
  rw [(relH0Equiv ∅).finrank_eq, (LinearEquiv.ofBijective E hE).finrank_eq, finrank_self]

end Loops

/-- Homomorphisms to the integers from a group with free abelianisation. -/
theorem finrank_addMonoidHom {G : Type*} [Group G] {k : ℕ}
    (e : Additive (Abelianization G) ≃+ (Fin k → ℤ)) : finrank ℤ (Additive G →+ ℤ) = k := by
  let r : Additive G →+ (Fin k → ℤ) := e.toAddMonoidHom.comp Abelianization.of.toAdditive
  have hr : Surjective r := e.surjective.comp (QuotientGroup.mk_surjective (s := commutator G))
  let T : ((Fin k → ℤ) →ₗ[ℤ] ℤ) →ₗ[ℤ] (Additive G →+ ℤ) :=
    { toFun f := f.toAddMonoidHom.comp r
      map_add' f g := rfl
      map_smul' r f := rfl }
  have hT : Bijective T := by
    refine ⟨fun f g h => LinearMap.ext fun v => ?_, fun h => ?_⟩
    · obtain ⟨γ, rfl⟩ := hr v
      exact DFunLike.congr_fun h γ
    · let l : Abelianization G →* Multiplicative ℤ := Abelianization.lift h.toMultiplicativeRight
      refine ⟨(l.toAdditiveLeft.comp e.symm.toAddMonoidHom).toIntLinearMap,
        AddMonoidHom.ext fun γ => ?_⟩
      show l.toAdditiveLeft (e.symm (e _)) = _
      rw [e.symm_apply_apply]
      rfl
  rw [← (LinearEquiv.ofBijective T hT).finrank_eq]
  exact (finrank_linearMap ℤ ℤ _ _).trans (by simp)

/-- **The Euler characteristic of a compact connected surface with boundary** is one minus the rank
of its first cohomology. -/
theorem eulerCharacteristic_eq_one_sub_finrank {S : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [PathConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : ((𝓡∂ 2).boundary S).Nonempty) :
    eulerCharacteristic S = 1 - finrank ℤ (relativeCohomology ℤ S ℤ ∅ 1) := by
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  have := finite_connectedComponents_boundary (S := S)
  have : Nonempty (_root_.ConnectedComponents ((𝓡∂ 2).boundary S)) := hS.to_subtype.map (↑)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.card_pos (α := _root_.ConnectedComponents ((𝓡∂ 2).boundary S))).ne'
  rw [hm] at hg
  obtain ⟨x, -⟩ := hS
  obtain ⟨e⟩ := hg.nonempty_addEquiv_abelianization x
  obtain ⟨E⟩ := nonempty_relH1Equiv x
  rw [hg.eulerCharacteristic_eq_of_compact.2, E.finrank_eq, finrank_addMonoidHom e]
  push_cast
  ring

end StatementNotions.OpenModuli
