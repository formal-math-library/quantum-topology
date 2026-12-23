/-
The action of the fundamental group on the classes of paths with a moving start.
-/
import Canon.Topology.MovingStartPath
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# The augmentation of a quandle of paths with a moving start

For a path connected subspace `T` of a space `X`, a point `q₀` of `T` and a path from it to the
end point `p`, the fundamental group of `X` at `q₀` acts transitively on the classes of paths
from `T` to `p`; the stabiliser of the class of the chosen path is the image of the fundamental
group of `T`, and a continuous family of loops of `T` gives an equivariant map to the group, for
conjugation, through which the quandle operation is the action
(`MovingStart.exists_augmentation`).
-/

open unitInterval

noncomputable section

namespace MovingStart

variable {X : Type*} [TopologicalSpace X] {T : Set X} {p : X} (m : C(T × I, T))
  (h₀ : ∀ q, m (q, 0) = q) (h₁ : ∀ q, m (q, 1) = q)

/-- Following by a composite loop is following by the one and then by the other. -/
theorem followedBy_followedBy (L L' : Path.Homotopic.Quotient p p) (x : Class T p) :
    followedBy L' (followedBy L x) = followedBy (L.trans L') x := by
  obtain ⟨q, A, rfl⟩ := exists_eq_ofQuotient x
  simp only [followedBy_ofQuotient, Path.Homotopic.Quotient.trans_assoc]

/-- The lasso of a class followed by a loop is conjugated by the loop. -/
theorem classLasso_followedBy (L : Path.Homotopic.Quotient p p) (x : Class T p) :
    classLasso m h₀ h₁ (followedBy L x) = L.symm.trans ((classLasso m h₀ h₁ x).trans L) := by
  obtain ⟨q, A, rfl⟩ := exists_eq_ofQuotient x
  simp only [followedBy_ofQuotient, classLasso_ofQuotient, lasso, symm_trans_distrib,
    Path.Homotopic.Quotient.trans_assoc]

/-- The classes of paths with a start moving in a path connected subspace carry a transitive
action of the fundamental group at a point of the subspace and an equivariant map to it, through
which a family of loops gives the quandle operation. -/
theorem exists_augmentation [PathConnectedSpace T] (q₀ : T)
    (A₀ : Path.Homotopic.Quotient (q₀ : X) p) :
    ∃ (_ : MulAction (FundamentalGroup X q₀) (Class T p))
      (c : Class T p → FundamentalGroup X q₀) (x₀ : Class T p),
      MulAction.IsPretransitive (FundamentalGroup X q₀) (Class T p) ∧
      (∀ (a b : Class T p), followedBy (classLasso m h₀ h₁ a) b = c a • b) ∧
      (∀ (g : FundamentalGroup X q₀) (a : Class T p), c (g • a) = g * c a * g⁻¹) ∧
      c x₀ = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((loop m h₀ h₁ q₀).map continuous_subtype_val)) ∧
      ∀ g : FundamentalGroup X q₀, g • x₀ = x₀ ↔
        g ∈ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)) q₀).range := by
  let φ : FundamentalGroup X q₀ → Path.Homotopic.Quotient p p :=
    fun g => A₀.symm.trans ((FundamentalGroup.toPath g).trans A₀)
  have hcancel : ∀ {z : X} (B : Path.Homotopic.Quotient (q₀ : X) z),
      A₀.trans (A₀.symm.trans B) = B := fun B => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hcancel' : ∀ {z : X} (B : Path.Homotopic.Quotient p z),
      A₀.symm.trans (A₀.trans B) = B := fun B => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  let act : MulAction (FundamentalGroup X q₀) (Class T p) :=
    { smul := fun g x => followedBy (φ g) x
      one_smul := fun x => by
        change followedBy (φ 1) x = x
        obtain ⟨q, A, rfl⟩ := exists_eq_ofQuotient x
        change followedBy (A₀.symm.trans ((Path.Homotopic.Quotient.refl _).trans A₀))
          (ofQuotient q A) = ofQuotient q A
        simp [followedBy_ofQuotient]
      mul_smul := fun g h x => by
        change followedBy (φ (g * h)) x = followedBy (φ g) (followedBy (φ h) x)
        rw [followedBy_followedBy]
        congr 1
        change A₀.symm.trans (((FundamentalGroup.toPath h).trans (FundamentalGroup.toPath g)).trans
          A₀) = (φ h).trans (φ g)
        simp only [φ, Path.Homotopic.Quotient.trans_assoc, hcancel] }
  refine ⟨act, fun x => FundamentalGroup.fromPath
    (A₀.trans ((classLasso m h₀ h₁ x).trans A₀.symm)), ofQuotient q₀ A₀, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ∀ x, ∃ g : FundamentalGroup X q₀,
        followedBy (φ g) (ofQuotient q₀ A₀) = x := fun x => by
      obtain ⟨q, A, rfl⟩ := exists_eq_ofQuotient x
      let δ := PathConnectedSpace.somePath q₀ q
      refine ⟨FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk
        (δ.map continuous_subtype_val)).trans A).trans A₀.symm), ?_⟩
      rw [followedBy_ofQuotient, ← ofQuotient_slide δ A]
      simp [φ, FundamentalGroup.toPath, Path.Homotopic.Quotient.trans_assoc, hcancel]
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, hg⟩ := key x
    obtain ⟨h, hh⟩ := key y
    refine ⟨h * g⁻¹, ?_⟩
    rw [mul_smul, inv_smul_eq_iff.2 hg.symm]
    exact hh
  · intro a b
    change followedBy _ b = followedBy (φ _) b
    simp [φ, FundamentalGroup.toPath, Path.Homotopic.Quotient.trans_assoc, hcancel']
  · intro g a
    change FundamentalGroup.fromPath
      (A₀.trans ((classLasso m h₀ h₁ (followedBy (φ g) a)).trans A₀.symm)) = _
    rw [classLasso_followedBy]
    change A₀.trans (((φ g).symm.trans ((classLasso m h₀ h₁ a).trans (φ g))).trans A₀.symm) =
      (FundamentalGroup.toPath g).symm.trans
        ((A₀.trans ((classLasso m h₀ h₁ a).trans A₀.symm)).trans (FundamentalGroup.toPath g))
    have hsymm : A₀.symm.symm = A₀ := by
      induction A₀ using Path.Homotopic.Quotient.ind with | mk a => ?_
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
    simp only [φ, symm_trans_distrib, hsymm, Path.Homotopic.Quotient.trans_assoc, hcancel,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  · simp [classLasso_ofQuotient, lasso, Path.Homotopic.Quotient.trans_assoc, hcancel]
  · intro g
    change followedBy (φ g) (ofQuotient q₀ A₀) = ofQuotient q₀ A₀ ↔ _
    rw [followedBy_ofQuotient]
    simp only [φ, hcancel]
    constructor
    · intro h
      -- representatives in one class differ by a path of `T` between their starting points
      induction hB : (FundamentalGroup.toPath g).trans A₀ using Path.Homotopic.Quotient.ind with
      | mk b => ?_
      induction hA : A₀ using Path.Homotopic.Quotient.ind with | mk a => ?_
      rw [hB] at h
      rw [hA] at h
      obtain ⟨γ, hγ⟩ := exists_path_of_equiv (Quotient.exact h)
      let γ' : Path q₀ q₀ := γ.cast (Subtype.ext b.source.symm) (Subtype.ext a.source.symm)
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'), ?_⟩
      have h1 : Path.Homotopic.Quotient.mk b =
          (Path.Homotopic.Quotient.mk (γ'.map continuous_subtype_val)).trans (.mk a) := by
        have h2 := congrArg (fun Q => Path.Homotopic.Quotient.cast Q
          (show (q₀ : X) = _ from b.source.symm) (rfl : p = p)) hγ
        exact h2
      rw [← hB, hA] at h1
      have h3 := congrArg (fun Q => Path.Homotopic.Quotient.trans Q A₀.symm) h1
      rw [← hA] at h3
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at h3
      exact h3.symm
    · rintro ⟨l, rfl⟩
      induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact ofQuotient_slide l A₀

end MovingStart
