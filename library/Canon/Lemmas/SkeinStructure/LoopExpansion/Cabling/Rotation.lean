import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.Jacobi.Wheeling.LegsOnly
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Lift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse

/-!
# What closing one strand forgets

Two classes on strands close to the same class, with one strand made a circle, exactly when they
differ by rotations of the legs on that strand. These differences survive lifting the legs of the
other strands, multiplying by diagrams away from the strand and reversing other strands, and
joining kills them when the strand alone becomes a circle.

## Main definitions and results

* `SkeinStructure.LoopExpansion.rotationDefects`: the rotation differences.
* `SkeinStructure.LoopExpansion.sub_mem_rotationDefects`: equal closures.
* `SkeinStructure.LoopExpansion.join_eq_zero_of_mem_rotationDefects`: joining kills them.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind)

/-- The differences between a diagram and the diagram with the legs at `x` rotated. -/
def rotationDefects (x : S) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {z | ∃ (D : TangleDiagram S) (l : List D.L),
    l.IsRotated (D.legs x) ∧ z = of k κ D - of k κ (D.setLegs x l)}

variable {k κ} {x : S}

/-- A linear map that sends every rotation difference into a submodule sends all of them there. -/
theorem map_mem_of_mem_rotationDefects {M : Type*} [AddCommGroup M] [Module k M]
    (φ : TangleSpace k κ →ₗ[k] M) (N : Submodule k M)
    (h : ∀ (D : TangleDiagram S) (l : List D.L), l.IsRotated (D.legs x) →
      φ (of k κ D) - φ (of k κ (D.setLegs x l)) ∈ N)
    {z : TangleSpace k κ} (hz : z ∈ rotationDefects k κ x) : φ z ∈ N := by
  refine (Submodule.span_le (p := N.comap φ)).2 ?_ hz
  rintro _ ⟨D, l, hl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
  exact h D l hl

/-- **Equal closures differ by rotations.** -/
theorem sub_mem_rotationDefects {κ' : S → SiteKind}
    (h : ∀ s, κ' s = κ s ∨ (κ s = SiteKind.interval ∧ κ' s = SiteKind.circle))
    (hx : κ x = SiteKind.interval) (hne : ∀ s, s ≠ x → κ' s = κ s)
    (hlink : ∀ s, κ' s ≠ SiteKind.circledAsterisk) {a b : TangleSpace k κ}
    (hab : closeStrands k κ κ' h a = closeStrands k κ κ' h b) :
    a - b ∈ rotationDefects k κ x := by
  set R := rotationDefects k κ x
  let back : TangleSpace k κ' →ₗ[k] TangleSpace k κ ⧸ R :=
    lift (fun D => R.mkQ (of k κ D))
      (fun D E hDE => by
        obtain ⟨f, g, hgraph, hlegs⟩ := hDE
        set l := (E.legs x).map g.symm with hl
        have hg : l.map g = E.legs x := by
          rw [hl, List.map_map, g.self_comp_symm, List.map_id]
        have hrot : l.IsRotated (D.legs x) := by
          have hx' := hlegs x
          rcases h x with e | ⟨-, e⟩
          · rw [e, hx] at hx'
            have e' : E.legs x = (D.legs x).map g := hx'
            refine List.IsRotated.trans ?_ (List.IsRotated.refl _)
            rw [hl, e', List.map_map, g.symm_comp_self, List.map_id]
          · rw [e] at hx'
            have := (show (E.legs x).IsRotated ((D.legs x).map g) from hx').map g.symm
            rwa [List.map_map, g.symm_comp_self, List.map_id] at this
        have hiso : Iso κ (D.setLegs x l) E := by
          refine ⟨f, g, hgraph, fun s => ?_⟩
          by_cases hs : s = x
          · subst hs
            rw [setLegs_legs_self D hrot.perm]
            exact SiteKind.SameLegs.of_eq _ hg.symm
          · rw [setLegs_legs_of_ne D _ hs, ← hne s hs]
            exact hlegs s
        rw [of_iso hiso]
        refine ((Submodule.Quotient.eq R).2 ?_).symm
        exact Submodule.subset_span ⟨D, l, hrot, rfl⟩)
      (fun D v i j hij => by rw [of_swapSlots D v hij, map_neg])
      (fun D v w hD hvw => by rw [← map_add, ← of_ihx D hD hvw])
      (fun D s l₁ l₂ p q hpq hs hl => by
        rw [← map_sub, ← of_stu D hpq ?_ hl]
        rcases h s with e | ⟨e, -⟩
        · exact e ▸ hs
        · exact Or.inl e)
      (fun _ s _ hs _ => absurd hs (hlink s))
  have hback : ∀ y, back (closeStrands k κ κ' h y) = R.mkQ y := fun y => by
    refine LinearMap.congr_fun (hom_ext (f := back ∘ₗ closeStrands k κ κ' h) (g := R.mkQ)
      fun D => ?_) y
    rw [LinearMap.comp_apply, closeStrands_of]
    exact lift_of _ _ _ _ _ _ D
  refine (Submodule.Quotient.eq R).1 ?_
  show R.mkQ a = R.mkQ b
  rw [← hback, ← hback, hab]

/-- Lifting the legs of other sites keeps the rotation differences. -/
theorem liftSites_mem_rotationDefects {T : Type} [Fintype T] [DecidableEq T] {f : T → Option S}
    {x' : T} {κ' : T → SiteKind} (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hf : ∀ t s, f t = some s → κ' t = κ s) (hfx : f x' = some x)
    (hux : ∀ t, f t = some x → t = x') {z : TangleSpace k κ} (hz : z ∈ rotationDefects k κ x) :
    liftSites k κ κ' f hκ hf z ∈ rotationDefects k κ' x' := by
  classical
  refine map_mem_of_mem_rotationDefects _ _ (fun D l hl => ?_) hz
  rw [liftSites_of, liftSites_of, liftSum, liftSum]
  show (∑ g : D.L → T, if h : IsSiteLift f D g then of k κ' (liftDiagram f D g h) else 0) -
    (∑ g : D.L → T, if h : IsSiteLift f (D.setLegs x l) g then
      of k κ' (liftDiagram f (D.setLegs x l) g h) else 0) ∈ _
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun g _ => ?_
  have hmem : ∀ s (a : D.L), a ∈ (D.setLegs x l).legs s ↔ a ∈ D.legs s := fun s a => by
    by_cases hs : s = x
    · subst hs
      rw [setLegs_legs_self D hl.perm]
      exact hl.perm.mem_iff
    · rw [setLegs_legs_of_ne D _ hs]
      exact Iff.rfl
  by_cases hg : IsSiteLift f D g
  · have hg' : IsSiteLift f (D.setLegs x l) g := fun s a ha => hg s a ((hmem s a).1 ha)
    rw [dif_pos hg, dif_pos hg']
    have hone : ∀ m : List D.L, (∀ a ∈ m, a ∈ D.legs x) → (m.filter fun a => g a = x') = m :=
      fun m hm => List.filter_eq_self.2 fun a ha => by simpa using hux _ (hg x a (hm a ha))
    have hrot : l.IsRotated ((liftDiagram f D g hg).legs x') := by
      show l.IsRotated (liftedLegs f D g x')
      rw [liftedLegs, hfx]
      exact (hone _ fun a ha => ha).symm ▸ hl
    refine Submodule.subset_span ⟨liftDiagram f D g hg, l, hrot, ?_⟩
    refine congrArg (of k κ' (liftDiagram f D g hg) - ·) (congrArg (of k κ') ?_)
    refine (mk_legs_congr _ (funext fun t => ?_) ..).symm
    show Function.update (liftedLegs f D g) x' _ t = liftedLegs f (D.setLegs x l) g t
    by_cases ht : t = x'
    · subst ht
      refine (Function.update_self ..).trans ((reorder_of_perm _ hrot.perm).trans ?_)
      unfold liftedLegs
      rw [hfx]
      show l = ((D.setLegs x l).legs x).filter _
      rw [setLegs_legs_self D hl.perm]
      exact (hone l fun a ha => hl.perm.mem_iff.1 ha).symm
    · refine (Function.update_of_ne ht ..).trans ?_
      unfold liftedLegs
      rcases hft : f t with _ | s
      · rfl
      · show (D.legs s).filter _ = ((D.setLegs x l).legs s).filter _
        rw [setLegs_legs_of_ne D _ fun e => ht (hux t (by rw [hft, e]))]
        rfl
  · rw [dif_neg hg, dif_neg fun h' => hg fun s a ha => h' s a ((hmem s a).2 ha), sub_zero]
    exact Submodule.zero_mem _

section mul

variable [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- Multiplying by diagrams away from the strand keeps the rotation differences. -/
theorem mul_mem_rotationDefects {A : Set S} (hA : x ∉ A) {a : TangleSpace k κ}
    (ha : a ∈ legsOnly k κ A) {z : TangleSpace k κ} (hz : z ∈ rotationDefects k κ x) :
    a * z ∈ rotationDefects k κ x := by
  refine map_mem_of_mem_legSpan (LinearMap.mulRight k z) (rotationDefects k κ x) (fun C hC => ?_) ha
  have hC' : C.legs x = [] := List.length_eq_zero_iff.1 (hC x hA)
  refine map_mem_of_mem_rotationDefects (LinearMap.mulLeft k (of k κ C)) _ (fun D l hl => ?_) hz
  simp only [LinearMap.mulLeft_apply, of_mul_of]
  refine Submodule.subset_span ⟨C.stack D, l.map Sum.inr, ?_, ?_⟩
  · show (l.map Sum.inr).IsRotated ((C.legs x).map Sum.inl ++ (D.legs x).map Sum.inr)
    rw [hC', List.map_nil, List.nil_append]
    exact hl.map _
  · rw [setLegs_stack_right C D hC' hl.perm]

/-- The same on the other side. -/
theorem mul_mem_rotationDefects_right {A : Set S} (hA : x ∉ A) {a : TangleSpace k κ}
    (ha : a ∈ legsOnly k κ A) {z : TangleSpace k κ} (hz : z ∈ rotationDefects k κ x) :
    z * a ∈ rotationDefects k κ x := by
  refine map_mem_of_mem_legSpan (LinearMap.mulLeft k z) (rotationDefects k κ x) (fun C hC => ?_) ha
  have hC' : C.legs x = [] := List.length_eq_zero_iff.1 (hC x hA)
  refine map_mem_of_mem_rotationDefects (LinearMap.mulRight k (of k κ C)) _ (fun D l hl => ?_) hz
  simp only [LinearMap.mulRight_apply, of_mul_of]
  refine Submodule.subset_span ⟨D.stack C, l.map Sum.inl, ?_, ?_⟩
  · show (l.map Sum.inl).IsRotated ((D.legs x).map Sum.inl ++ (C.legs x).map Sum.inr)
    rw [hC', List.map_nil, List.append_nil]
    exact hl.map _
  · rw [setLegs_stack_left D C hC' hl.perm]

end mul

/-- Reversing other sites keeps the rotation differences. -/
theorem reverseSites_mem_rotationDefects [Fintype S] {r : S → Bool}
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (hrx : r x = false) {z : TangleSpace k κ} (hz : z ∈ rotationDefects k κ x) :
    reverseSites k κ r hκ z ∈ rotationDefects k κ x := by
  refine map_mem_of_mem_rotationDefects _ _ (fun D l hl => ?_) hz
  have hn : reversedLegs r (D.setLegs x l) = reversedLegs r D :=
    Finset.sum_congr rfl fun s _ => by
      by_cases hs : s = x
      · subst hs
        rw [hrx]
        rfl
      · rw [setLegs_legs_of_ne D _ hs]
        rfl
  rw [reverseSites_of, reverseSites_of, hn, ← smul_sub]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨reverseDiagram r D, l, ?_, ?_⟩)
  · show l.IsRotated (if r x then (D.legs x).reverse else D.legs x)
    rw [hrx]
    exact hl
  · refine congrArg (of k κ (reverseDiagram r D) - ·) (congrArg (of k κ) ?_)
    have hp : l.Perm ((reverseDiagram r D).legs x) := by
      show l.Perm (if r x then (D.legs x).reverse else D.legs x)
      rw [hrx]
      exact hl.perm
    refine mk_legs_congr _ (funext fun s => ?_) ..
    show (if r s then ((D.setLegs x l).legs s).reverse else (D.setLegs x l).legs s) =
      Function.update (reverseDiagram r D).legs x ((reverseDiagram r D).reorder x l) s
    by_cases hs : s = x
    · subst hs
      symm
      refine (Function.update_self ..).trans ((reorder_of_perm _ hp).trans ?_)
      rw [hrx, setLegs_legs_self D hl.perm]
      rfl
    · symm
      refine (Function.update_of_ne hs ..).trans ?_
      rw [setLegs_legs_of_ne D _ hs]
      rfl

/-- **Joining kills the rotation differences** when the strand alone becomes a circle. -/
theorem join_eq_zero_of_mem_rotationDefects {U : Type} {κU : U → SiteKind} {c : U → List S}
    (hc : IsJoining κ κU c) {u : U} (hu : c u = [x]) (hcirc : κU u = SiteKind.circle)
    {z : TangleSpace k κ} (hz : z ∈ rotationDefects k κ x) :
    TangleSpace.join k κ κU c hc z = 0 := by
  refine (Submodule.mem_bot k).1 (map_mem_of_mem_rotationDefects _ ⊥ (fun D l hl => ?_) hz)
  rw [Submodule.mem_bot, sub_eq_zero, TangleSpace.join_of, TangleSpace.join_of]
  refine of_iso (Iso.of_pair (Equiv.refl D.V) (Equiv.refl D.L)
    (fun a => ?_) fun s => ?_)
  · show D.graph.pair (halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) a) =
      halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) (D.graph.pair a)
    rw [halfEdgeEquiv_refl]
    rfl
  show (κU s).SameLegs ((c s).flatMap D.legs) (((c s).flatMap (D.setLegs x l).legs).map id)
  refine (?_ : (κU s).SameLegs ((c s).flatMap D.legs) ((c s).flatMap (D.setLegs x l).legs)).trans
    (SiteKind.SameLegs.of_eq _ (List.map_id _).symm)
  by_cases hs : s = u
  · subst hs
    rw [hu, hcirc]
    show ([x].flatMap D.legs).IsRotated _
    rw [List.flatMap_singleton]
    have e : [x].flatMap (D.setLegs x l).legs = l :=
      (List.flatMap_singleton ..).trans (setLegs_legs_self D hl.perm)
    exact hl.symm.trans (e.symm ▸ List.IsRotated.refl l)
  · refine SiteKind.SameLegs.of_eq _ (List.flatMap_congr fun t ht => ?_)
    exact (setLegs_legs_of_ne D _ fun e =>
      hc.toIsCutting.disjoint s u hs ht (by rw [hu, e]; simp)).symm

end SkeinStructure.LoopExpansion
