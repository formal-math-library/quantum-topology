import Canon.Lemmas.Topology.FormalSuspension
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableEquivalence

/-!
# Stable homotopy equivalence of formal suspensions

A proof of the library keeps a finite spectrum as a based space `X` with the number `d` of its
desuspensions, `Canon.LinkHomology.DesuspendedSpace`; officially it is the formal suspension
`(X, -d)`, `Topology.FormalSuspension`. The `N`-fold reduced suspension is a quotient of
`X × [0, 1]^N` in the first case and the `N`-th iterate of the reduced suspension in the second.
The two spaces are homeomorphic, so that the two notions of stable homotopy equivalence agree.

## Main results

* `Published3.Links.StableEquivalence.exists_homeomorph_iteratedSuspension`: the suspensions.
* `Published3.Links.StableEquivalence.areBasedHomotopyEquivalent_iff`: homotopy equivalence of
  based spaces.
* `Published3.Links.StableEquivalence.areStablyEquivalent_iff`: stable homotopy equivalence.
-/

noncomputable section

open CategoryTheory unitInterval Canon.LinkHomology

namespace Published3.Links.StableEquivalence

/-- A based space with `d` desuspensions, as the formal suspension of degree `-d`. -/
def toFormalSuspension (P : DesuspendedSpace) : Topology.FormalSuspension.{0} :=
  ⟨PointedTopCat.of P.space P.base, -P.shift⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Homotopy equivalence of based spaces.** Based maps both ways, inverse to each other up to
homotopies that fix the base points, are a pointed homotopy equivalence. -/
theorem areBasedHomotopyEquivalent_iff {x₀ : X} {y₀ : Y} :
    AreBasedHomotopyEquivalent x₀ y₀ ↔ Nonempty (ContinuousMap.BasedHomotopyEquiv x₀ y₀) := by
  have key : ∀ {Z : Type} [TopologicalSpace Z] {z₀ : Z} {f : C(Z, Z)}, f z₀ = z₀ →
      (f.HomotopicRel (ContinuousMap.id Z) {z₀} ↔
        ContinuousMap.BasedHomotopic f (ContinuousMap.id Z) z₀ z₀) := by
    intro Z _ z₀ f hf
    constructor
    · rintro ⟨H⟩
      refine ⟨⟨H.toHomotopy, fun t z hz => ?_⟩⟩
      obtain rfl : z = z₀ := hz
      exact (H.prop' t z rfl).trans hf
    · rintro ⟨H⟩
      refine ⟨⟨H.toHomotopy, fun t z hz => ?_⟩⟩
      obtain rfl : z = z₀ := hz
      exact (H.prop' t rfl).trans hf.symm
  constructor
  · rintro ⟨f, g, hf, hg, hl, hr⟩
    exact ⟨⟨⟨f, hf⟩, ⟨g, hg⟩, (key (by simp [hf, hg])).1 hl, (key (by simp [hf, hg])).1 hr⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩, hl, hr⟩
    exact ⟨f, g, hf, hg, (key (by simp [hf, hg])).2 hl, (key (by simp [hf, hg])).2 hr⟩

/-- The suspension by one coordinate of a cube is the reduced suspension. -/
theorem exists_homeomorph_suspension (Z : PointedTopCat.{0}) (y₀ : Y) (e : Y ≃ₜ Z.right)
    (he : e y₀ = Z.pt) :
    ∃ f : IteratedSuspension 1 Y y₀ ≃ₜ (PointedTopCat.suspension.obj Z).right,
      f (IteratedSuspension.base 1 Y y₀) = (PointedTopCat.suspension.obj Z).pt := by
  have he' : ∀ y, e y = Z.pt ↔ y = y₀ := fun y => by rw [← he, e.injective.eq_iff]
  have hpt : (PointedTopCat.suspension.obj Z).pt = Quot.mk _ (Z.pt, 0) := rfl
  let F : (Y × (Fin 1 → I)) ⊕ PUnit.{1} → (PointedTopCat.suspension.obj Z).right :=
    Sum.elim (fun z => Quot.mk _ (e z.1, z.2 0)) fun _ => (PointedTopCat.suspension.obj Z).pt
  let G : Z.right × I → IteratedSuspension 1 Y y₀ := fun p =>
    Quot.mk _ (.inl (e.symm p.1, fun _ => p.2))
  have hF : ∀ a b, suspensionRel 1 Y y₀ a b → F a = F b := by
    rintro _ _ ⟨z, rfl, rfl, h⟩
    refine (PointedTopCat.suspension_mk_eq_pt_iff Z _).2 (h.imp (he' _).2 ?_)
    rintro ⟨i, hi⟩
    rwa [Subsingleton.elim i 0] at hi
  have hG : ∀ p, PointedTopCat.SuspensionCollapsed Z.pt p →
      G p = IteratedSuspension.base 1 Y y₀ := fun p hp =>
    Quot.sound ⟨_, rfl, rfl, hp.imp (fun h => (he' _).1 ((e.apply_symm_apply _).trans h))
      fun h => ⟨0, h⟩⟩
  refine ⟨{ toFun := Quot.lift F hF
            invFun := Quot.lift G fun p q h => (hG p h.1).trans (hG q h.2).symm
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, rfl⟩
  · intro a
    induction a using Quot.ind with | mk a => ?_
    rcases a with ⟨y, u⟩ | u
    · refine congrArg (fun z => (Quot.mk _ (.inl z) : IteratedSuspension 1 Y y₀))
        (Prod.ext (e.symm_apply_apply y) (funext fun i => ?_))
      rw [Subsingleton.elim i 0]
    · exact hG _ (Or.inl rfl)
  · intro b
    induction b using Quot.ind with | mk b => ?_
    exact congrArg (fun z => (Quot.mk _ (z, b.2) : (PointedTopCat.suspension.obj Z).right))
      (e.apply_symm_apply b.1)
  · refine continuous_quot_lift _ (continuous_sumElim.2 ⟨continuous_quot_mk.comp ?_,
      continuous_const⟩)
    fun_prop
  · refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_inl.comp ?_))
    fun_prop

/-- **Iterated suspensions.** The quotient of `X × [0, 1]^N` is the `N`-fold iterate of the reduced
suspension: there is a homeomorphism that keeps the base point. -/
theorem exists_homeomorph_iteratedSuspension (x₀ : X) (N : ℕ) :
    ∃ f : IteratedSuspension N X x₀ ≃ₜ
        ((PointedTopCat.iteratedSuspension N).obj (PointedTopCat.of X x₀)).right,
      f (IteratedSuspension.base N X x₀) =
        ((PointedTopCat.iteratedSuspension N).obj (PointedTopCat.of X x₀)).pt := by
  induction N with
  | zero =>
    refine ⟨{ toFun := Quot.lift (Sum.elim (fun z => z.1) fun _ => x₀) ?_
              invFun := fun x => Quot.mk _ (.inl (x, isEmptyElim))
              left_inv := ?_
              right_inv := fun _ => rfl
              continuous_toFun := continuous_quot_lift _
                (continuous_sumElim.2 ⟨continuous_fst, continuous_const⟩)
              continuous_invFun := continuous_quot_mk.comp (continuous_inl.comp
                (continuous_id.prodMk continuous_const)) }, rfl⟩
    · rintro _ _ ⟨z, rfl, rfl, h | ⟨i, -⟩⟩
      exacts [h, i.elim0]
    · intro a
      induction a using Quot.ind with | mk a => ?_
      rcases a with ⟨x, u⟩ | u
      · exact congrArg (fun u => (Quot.mk _ (.inl (x, u)) : IteratedSuspension 0 X x₀))
          (Subsingleton.elim _ _)
      · exact Quot.sound ⟨_, rfl, rfl, Or.inl rfl⟩
  | succ N ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨f, hf⟩ := exists_homeomorph_suspension _ _ e he
    exact ⟨(IteratedSuspension.suspensionSuspension 1 N x₀).symm.trans f, hf⟩

/-- **Stable homotopy equivalence.** Two based spaces with numbers of desuspensions are stably
equivalent exactly when the formal suspensions that they are, are. -/
theorem areStablyEquivalent_iff (P Q : DesuspendedSpace) :
    AreStablyEquivalent P Q ↔ (toFormalSuspension P).StablyEquivalent (toFormalSuspension Q) := by
  have key : ∀ N M : ℕ, AreBasedHomotopyEquivalent (IteratedSuspension.base N P.space P.base)
      (IteratedSuspension.base M Q.space Q.base) ↔ Nonempty (ContinuousMap.BasedHomotopyEquiv
        ((PointedTopCat.iteratedSuspension N).obj (toFormalSuspension P).space).pt
        ((PointedTopCat.iteratedSuspension M).obj (toFormalSuspension Q).space).pt) := by
    intro N M
    obtain ⟨e, he⟩ := exists_homeomorph_iteratedSuspension P.base N
    obtain ⟨f, hf⟩ := exists_homeomorph_iteratedSuspension Q.base M
    have h₁ := AreBasedHomotopyEquivalent.of_homeomorph e he
    have h₂ := AreBasedHomotopyEquivalent.of_homeomorph f hf
    exact Iff.trans ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩
      areBasedHomotopyEquivalent_iff
  constructor
  · rintro ⟨m, N, M, hN, hM, h⟩
    exact ⟨N, M, by change -P.shift - N = -Q.shift - M; omega, (key N M).1 h⟩
  · rintro ⟨N, M, hd, h⟩
    change -P.shift - N = -Q.shift - M at hd
    exact ⟨N + P.shift, N, M, by omega, by omega, (key N M).2 h⟩

end Published3.Links.StableEquivalence
